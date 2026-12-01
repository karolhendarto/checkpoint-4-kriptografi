"""
CP4 Kriptografi - Audit WhatsApp (Signal Protocol)

Yang diuji: pengelolaan state Double Ratchet, tempat klaim forward secrecy
dan post-compromise security diputuskan. Ada satu bagian tambahan untuk
memeriksa bundle kunci (H5).

Ini kode kecil untuk membuktikan argumen laporan, bukan implementasi WhatsApp.

Cara menjalankan:
    pip install cryptography
    python audit_whatsapp.py
"""
import copy
import hashlib
import hmac
import os

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import hashes, padding, serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes
from cryptography.hazmat.primitives.kdf.hkdf import HKDF

RAW_PUB = dict(encoding=serialization.Encoding.Raw, format=serialization.PublicFormat.Raw)
AD = b"alice|bob"      # associated data: ikut dicakup MAC
MAX_SKIP = 100         # batas pesan terlewat yang kuncinya boleh disimpan


# =====================================================================
# 1. Primitive dasar
# =====================================================================
def gen():
    """Buat kunci privat X25519 baru (32 byte)."""
    key = X25519PrivateKey.generate()
    return key.private_bytes(
        serialization.Encoding.Raw,
        serialization.PrivateFormat.Raw,
        serialization.NoEncryption(),
    )


def pub_of(priv):
    """Kunci publik dari sebuah kunci privat X25519."""
    return X25519PrivateKey.from_private_bytes(priv).public_key().public_bytes(**RAW_PUB)


def dh(priv, pub):
    """Diffie-Hellman X25519: rahasia bersama dari kunci privat sendiri + publik lawan."""
    return X25519PrivateKey.from_private_bytes(priv).exchange(X25519PublicKey.from_public_bytes(pub))


def hkdf(ikm, salt, panjang, info):
    return HKDF(hashes.SHA256(), panjang, salt, info).derive(ikm)


def kdf_rk(root_key, dh_out):
    """Ratchet DH: (root key, hasil DH) -> (root key baru, chain key baru)."""
    out = hkdf(dh_out, root_key, 64, b"rk")
    return out[:32], out[32:]


def kdf_ck(chain_key):
    """Ratchet simetris: chain key -> (chain key baru, message key).
    HMAC bersifat satu arah, jadi chain key lama tidak bisa dipulihkan dari yang baru."""
    chain_baru = hmac.new(chain_key, b"\x02", hashlib.sha256).digest()
    message_key = hmac.new(chain_key, b"\x01", hashlib.sha256).digest()
    return chain_baru, message_key


def _turunkan_kunci(message_key):
    """Dari satu message key diturunkan kunci enkripsi, kunci MAC, dan IV."""
    k = hkdf(message_key, b"\0" * 32, 80, b"msg")
    return k[:32], k[32:64], k[64:]


def encrypt(message_key, plaintext, ad):
    """AES-256-CBC lalu HMAC-SHA256 atas (ad + ciphertext)."""
    k_enc, k_mac, iv = _turunkan_kunci(message_key)
    padder = padding.PKCS7(128).padder()
    enc = Cipher(algorithms.AES(k_enc), modes.CBC(iv)).encryptor()
    ciphertext = enc.update(padder.update(plaintext) + padder.finalize()) + enc.finalize()
    tag = hmac.new(k_mac, ad + ciphertext, hashlib.sha256).digest()
    return ciphertext + tag


def decrypt(message_key, blob, ad):
    """Cek MAC dulu; kalau tidak cocok, tolak sebelum mendekripsi."""
    k_enc, k_mac, iv = _turunkan_kunci(message_key)
    ciphertext, tag = blob[:-32], blob[-32:]
    tag_seharusnya = hmac.new(k_mac, ad + ciphertext, hashlib.sha256).digest()
    if not hmac.compare_digest(tag, tag_seharusnya):
        raise ValueError("MAC tidak cocok")
    dec = Cipher(algorithms.AES(k_enc), modes.CBC(iv)).decryptor()
    unpadder = padding.PKCS7(128).unpadder()
    return unpadder.update(dec.update(ciphertext) + dec.finalize()) + unpadder.finalize()


# =====================================================================
# 2. Double Ratchet (disederhanakan dari spesifikasi Signal)
# =====================================================================
class Party:
    def __init__(self, rk, dhs, dhr=None):
        self.RK = rk          # root key
        self.DHs = dhs        # kunci privat DH milik sendiri
        self.DHr = dhr        # kunci publik DH terakhir dari lawan bicara
        self.CKs = None       # chain key kirim
        self.CKr = None       # chain key terima
        self.Ns = 0           # nomor pesan kirim
        self.Nr = 0           # nomor pesan terima berikutnya
        self.PN = 0           # jumlah pesan di rantai kirim sebelumnya
        self.skipped = {}     # cache kunci pesan terlewat: (kunci DH, nomor) -> message key

    @classmethod
    def alice(cls, sk, bob_spk_pub):
        """Pengirim pertama: langsung punya rantai kirim."""
        p = cls(sk, gen(), bob_spk_pub)
        p.RK, p.CKs = kdf_rk(p.RK, dh(p.DHs, bob_spk_pub))
        return p

    @classmethod
    def bob(cls, sk, spk_priv):
        """Penerima pertama: menunggu pesan pertama Alice."""
        return cls(sk, spk_priv)

    def send(self, plaintext):
        self.CKs, mk = kdf_ck(self.CKs)
        header = pub_of(self.DHs) + self.PN.to_bytes(4, "big") + self.Ns.to_bytes(4, "big")
        self.Ns += 1
        # mk tidak disimpan di mana pun, jadi otomatis terbuang setelah ini
        return header, encrypt(mk, plaintext, AD + header)

    def receive(self, header, blob):
        """Atomik: state asli hanya berubah kalau pesan sah.
        Pesan palsu diproses di salinan, lalu salinan dibuang bila gagal."""
        salinan = copy.deepcopy(self)
        plaintext = salinan._receive(header, blob)
        self.__dict__ = salinan.__dict__
        return plaintext

    def _skip(self, sampai):
        """Simpan kunci pesan yang terlewat ke cache (ini sumber celah H3)."""
        if self.CKr is None:
            return
        if sampai - self.Nr > MAX_SKIP:
            raise ValueError("terlalu banyak pesan terlewat")
        while self.Nr < sampai:
            self.CKr, mk = kdf_ck(self.CKr)
            self.skipped[(self.DHr, self.Nr)] = mk
            self.Nr += 1

    def _receive(self, header, blob):
        dh_pub = header[:32]
        pn = int.from_bytes(header[32:36], "big")
        n = int.from_bytes(header[36:], "big")

        # Pesan terlambat: kuncinya sudah ada di cache
        if (dh_pub, n) in self.skipped:
            mk = self.skipped.pop((dh_pub, n))
            return decrypt(mk, blob, AD + header)

        # Lawan bicara memakai kunci DH baru -> jalankan ratchet DH
        if dh_pub != self.DHr:
            self._skip(pn)
            self.PN, self.Ns, self.Nr, self.DHr = self.Ns, 0, 0, dh_pub
            self.RK, self.CKr = kdf_rk(self.RK, dh(self.DHs, dh_pub))
            self.DHs = gen()
            self.RK, self.CKs = kdf_rk(self.RK, dh(self.DHs, dh_pub))

        if n < self.Nr:
            raise ValueError("pesan lama / replay")
        self._skip(n)
        self.CKr, mk = kdf_ck(self.CKr)
        self.Nr += 1
        return decrypt(mk, blob, AD + header)


# =====================================================================
# 3. Skenario percakapan
# =====================================================================
def run(a4_setelah_pencurian):
    """Jalankan percakapan Alice-Bob. Pesan a4 sengaja terlambat.
    True  = skenario S1 (a4 tiba setelah state Bob dicuri)
    False = skenario S2, kontrol (a4 tiba sebelum pencurian)"""
    spk = gen()
    sk = os.urandom(32)   # rahasia awal disederhanakan (lihat Batasan Audit)
    alice = Party.alice(sk, pub_of(spk))
    bob = Party.bob(sk, spk)

    wire = {}   # rekaman jaringan: label -> (header, blob)
    ok = []     # hasil cek apakah tiap pesan terdekripsi benar

    def kirim(pengirim, label):
        wire[label] = pengirim.send(label.encode())

    def terima(penerima, label):
        ok.append(penerima.receive(*wire[label]) == label.encode())

    for label in ("a0", "a1", "a2"):
        kirim(alice, label)
        terima(bob, label)

    kirim(bob, "b0")
    terima(alice, "b0")

    for label in ("a3", "a4", "a5"):
        kirim(alice, label)
    terima(bob, "a3")
    terima(bob, "a5")            # a4 belum tiba: kuncinya masuk cache Bob

    if not a4_setelah_pencurian:
        terima(bob, "a4")        # S2: a4 sudah diterima sebelum pencurian

    stolen = copy.deepcopy(bob)  # >>> Charlie menyalin state Bob <<<

    if a4_setelah_pencurian:
        terima(bob, "a4")        # S1: a4 baru tiba setelah pencurian

    kirim(bob, "b1")
    terima(alice, "b1")
    for label in ("a6", "a7"):
        kirim(alice, label)
        terima(bob, label)
    kirim(bob, "b2")
    terima(alice, "b2")
    kirim(alice, "a8")
    terima(bob, "a8")
    kirim(bob, "b3")
    terima(alice, "b3")
    kirim(alice, "a9")
    terima(bob, "a9")

    return wire, ok, stolen, bob


def terbaca(stolen, wire, labels, berurutan=False):
    """Charlie menjalankan salinan state curian sebagai 'ponsel Bob' pada pesan rekaman.
    Terbaca = lolos MAC dan terdekripsi. Charlie pasif: tidak mengubah apa pun.

    berurutan=False: tiap pesan dicoba pada salinan baru dari state curian.
    berurutan=True : satu ponsel dipakai untuk semua pesan, sesuai urutan."""
    clone = copy.deepcopy(stolen)
    hasil = {}
    for label in labels:
        ponsel = clone if berurutan else copy.deepcopy(stolen)
        try:
            ponsel.receive(*wire[label])
            hasil[label] = True
        except ValueError:
            hasil[label] = False
    return hasil


# =====================================================================
# 4. Handshake dan pemeriksaan bundle kunci (untuk H5)
# =====================================================================
def bundle_bob():
    """Bundle kunci publik milik satu pengguna: identity key, signed prekey, tanda tangan."""
    ik = Ed25519PrivateKey.generate()
    spk = gen()
    bundle = dict(
        ik=ik.public_key().public_bytes(**RAW_PUB),
        spk=pub_of(spk),
        sig=ik.sign(pub_of(spk)),
    )
    return bundle, spk


def fingerprint(ik_pub):
    """Sidik jari identity key (mirip kode keamanan yang dibandingkan pengguna)."""
    return hashlib.sha256(ik_pub).hexdigest()[:16]


def alice_handshake(bundle, fp_diharapkan=None):
    # 1) tanda tangan signed prekey harus cocok dengan identity key di bundle
    Ed25519PublicKey.from_public_bytes(bundle["ik"]).verify(bundle["sig"], bundle["spk"])
    # 2) bila pengguna membandingkan sidik jari di luar server, cocokkan juga
    if fp_diharapkan and fingerprint(bundle["ik"]) != fp_diharapkan:
        raise ValueError("sidik jari beda")
    ek = gen()
    sk = hkdf(dh(ek, bundle["spk"]), b"\0" * 32, 32, b"sk")
    return sk, pub_of(ek)


def coba_kirim(bundle_dari_server, penerima_spk_priv, fp=None):
    """Alice mengirim 'rahasia' memakai bundle dari server.
    Penerima = pemilik kunci privat SPK pada bundle itu."""
    try:
        sk, ek_pub = alice_handshake(bundle_dari_server, fp)
    except (InvalidSignature, ValueError):
        return "ditolak/terdeteksi"
    header, blob = Party.alice(sk, bundle_dari_server["spk"]).send(b"rahasia")
    sk_penerima = hkdf(dh(penerima_spk_priv, ek_pub), b"\0" * 32, 32, b"sk")
    penerima = Party.bob(sk_penerima, penerima_spk_priv)
    return penerima.receive(header, blob).decode()


# =====================================================================
# 5. Pengujian: bandingkan hasil dengan prediksi di laporan
# =====================================================================
jumlah_sesuai = 0
jumlah_cek = 0


def cek(nama, hasil, harapan):
    global jumlah_sesuai, jumlah_cek
    jumlah_cek += 1
    sesuai = hasil == harapan
    jumlah_sesuai += sesuai
    print(f"  {nama:<58} hasil={hasil!s:<14} harapan={harapan!s:<14} {'OK' if sesuai else 'BEDA'}")


if __name__ == "__main__":
    # ---------- H1: protokol berjalan benar ----------
    print("== H1: protokol berjalan benar ==")
    for nama, terlambat in (("S1", True), ("S2", False)):
        wire, ok, stolen, bob = run(terlambat)
        cek(f"{nama}: {len(ok)} pesan terdekripsi benar", all(ok), True)

    wire, ok, stolen, bob = run(True)
    ditolak_replay = sum(not terbaca(bob, wire, [l])[l] for l in ("a0", "a6", "a9"))
    cek("replay a0, a6, a9 ditolak", ditolak_replay, 3)

    # pesan diubah: 1 bit ciphertext, lalu 1 bit header
    kunci_awal, spk_uji = os.urandom(32), gen()
    a = Party.alice(kunci_awal, pub_of(spk_uji))
    b = Party.bob(kunci_awal, spk_uji)
    header, blob = a.send(b"halo")
    blob_rusak = bytearray(blob)
    blob_rusak[0] ^= 1
    header_rusak = bytearray(header)
    header_rusak[-1] ^= 1

    ditolak = 0
    for h, bl in ((header, bytes(blob_rusak)), (bytes(header_rusak), blob)):
        try:
            b.receive(h, bl)
        except ValueError:
            ditolak += 1
    cek("ciphertext diubah 1 bit / header diubah ditolak", ditolak, 2)
    cek("pesan asli tetap terbaca setelah itu", b.receive(header, blob), b"halo")

    # ---------- S1: H2, H3, H4 ----------
    print("== S1: Charlie menyalin state Bob SETELAH a5, a4 tiba sesudahnya ==")
    wire, ok, stolen, _ = run(True)

    r = terbaca(stolen, wire, ["a0", "a1", "a2", "a3", "a5"])
    cek("H2 pesan lama a0,a1,a2,a3,a5 terbaca", sum(r.values()), 0)

    r = terbaca(stolen, wire, ["a4"])
    cek("H3 a4 (terlambat, kunci di cache) terbaca", sum(r.values()), 1)

    r = terbaca(stolen, wire, ["a6", "a7", "a8", "a9"], berurutan=True)
    cek("H4 a6, a7 (sebelum Bob membuat kunci DH baru) terbaca", r["a6"] + r["a7"], 2)
    cek("H4 a8, a9 (sesudah putaran penuh) terbaca", r["a8"] + r["a9"], 0)

    # ---------- S2: kontrol ----------
    print("== S2 (kontrol): a4 sudah diterima Bob SEBELUM pencurian ==")
    wire, ok, stolen, _ = run(False)
    cek("H3 kontrol: a4 terbaca", sum(terbaca(stolen, wire, ["a4"]).values()), 0)

    r = terbaca(stolen, wire, ["a6", "a7", "a8", "a9"], berurutan=True)
    cek("H4 a6, a7 terbaca / a8, a9 terbaca", f"{r['a6'] + r['a7']}/{r['a8'] + r['a9']}", "2/0")

    # ---------- H5: server mengganti bundle ----------
    print("== H5: server mengganti bundle kunci Bob ==")
    bundle_asli, _ = bundle_bob()
    fp_bob = fingerprint(bundle_asli["ik"])
    bundle_mallory, spk_mallory = bundle_bob()

    cek("M1 seluruh bundle ditukar, sidik jari TIDAK dicek",
        coba_kirim(bundle_mallory, spk_mallory), "rahasia")
    cek("M2 seluruh bundle ditukar, sidik jari dicek",
        coba_kirim(bundle_mallory, spk_mallory, fp_bob), "ditolak/terdeteksi")
    cek("M3 hanya SPK ditukar (tanda tangan tidak cocok)",
        coba_kirim(dict(bundle_asli, spk=bundle_mallory["spk"]), spk_mallory, fp_bob),
        "ditolak/terdeteksi")

    bundle_jujur, spk_jujur = bundle_bob()
    cek("M4 kontrol: server jujur, sidik jari dicek",
        coba_kirim(bundle_jujur, spk_jujur, fingerprint(bundle_jujur["ik"])), "rahasia")

    print(f"\nRingkasan: {jumlah_sesuai} dari {jumlah_cek} pemeriksaan sesuai harapan")

# task2_aes.py
from typing import List
from copy import deepcopy

Nb = 4
Nk = 4
Nr = 10

# ---------- GF(2^8) arithmetic ----------
def gf_mul(a: int, b: int) -> int:
    """Multiply two bytes in GF(2^8) with AES polynomial 0x11b."""
    a &= 0xFF
    b &= 0xFF
    res = 0
    while b:
        if b & 1:
            res ^= a
        b >>= 1
        high = a & 0x80
        a = (a << 1) & 0xFF
        if high:
            a ^= 0x1B
    return res & 0xFF

def xtime(a: int) -> int:
    """Multiply a by x (0x02) in GF(2^8)."""
    return gf_mul(a, 0x02)

# ---------- S-box generation (algorithmic) ----------
def multiplicative_inverse_in_gf256(x: int) -> int:
    """Compute multiplicative inverse in GF(2^8), using exponentiation x^254 (0->0)."""
    if x == 0:
        return 0
    # fast exponentiation: x^(254)
    result = 1
    base = x
    exp = 254
    while exp:
        if exp & 1:
            result = gf_mul(result, base)
        base = gf_mul(base, base)
        exp >>= 1
    return result

def generate_sboxes():
    s = [0] * 256
    inv = [0] * 256
    for i in range(256):
        inv_i = multiplicative_inverse_in_gf256(i)
        # affine transformation
        y = inv_i
        transformed = y
        for shift in (1, 2, 3, 4):
            rotated = ((y << shift) | (y >> (8 - shift))) & 0xFF
            transformed ^= rotated
        transformed ^= 0x63
        s[i] = transformed & 0xFF
        inv[s[i]] = i
    return s, inv

def generate_rcon(n: int = 30):
    r = []
    cur = 0x01
    for _ in range(n):
        r.append(cur)
        cur = gf_mul(cur, 0x02)
    return r

s_box, inv_s_box = generate_sboxes()
r_con = generate_rcon(30)

# ---------- State / conversion helpers ----------
def bytes_to_state(block: bytes) -> List[List[int]]:
    if len(block) < 16:
        block = block.ljust(16, b'\x00')
    state = [[0 for _ in range(Nb)] for _ in range(4)]
    for r in range(4):
        for c in range(Nb):
            state[r][c] = block[r + 4 * c]
    return state

def state_to_bytes(state: List[List[int]]) -> bytes:
    out = bytearray(16)
    for r in range(4):
        for c in range(Nb):
            out[r + 4 * c] = state[r][c] & 0xFF
    return bytes(out)

# ---------- AES transformations ----------
def sub_bytes(state: List[List[int]]) -> List[List[int]]:
    for r in range(4):
        for c in range(Nb):
            state[r][c] = s_box[state[r][c] & 0xFF]
    return state

def inv_sub_bytes(state: List[List[int]]) -> List[List[int]]:
    for r in range(4):
        for c in range(Nb):
            state[r][c] = inv_s_box[state[r][c] & 0xFF]
    return state

def shift_rows(state: List[List[int]]) -> List[List[int]]:
    for r in range(1, 4):
        state[r] = state[r][r:] + state[r][:r]
    return state

def inv_shift_rows(state: List[List[int]]) -> List[List[int]]:
    for r in range(1, 4):
        state[r] = state[r][-r:] + state[r][:-r]
    return state

def mix_columns(state: List[List[int]]) -> List[List[int]]:
    for c in range(Nb):
        s0 = state[0][c] & 0xFF
        s1 = state[1][c] & 0xFF
        s2 = state[2][c] & 0xFF
        s3 = state[3][c] & 0xFF
        state[0][c] = (gf_mul(0x02, s0) ^ gf_mul(0x03, s1) ^ s2 ^ s3) & 0xFF
        state[1][c] = (s0 ^ gf_mul(0x02, s1) ^ gf_mul(0x03, s2) ^ s3) & 0xFF
        state[2][c] = (s0 ^ s1 ^ gf_mul(0x02, s2) ^ gf_mul(0x03, s3)) & 0xFF
        state[3][c] = (gf_mul(0x03, s0) ^ s1 ^ s2 ^ gf_mul(0x02, s3)) & 0xFF
    return state

def inv_mix_columns(state: List[List[int]]) -> List[List[int]]:
    for c in range(Nb):
        s0 = state[0][c] & 0xFF
        s1 = state[1][c] & 0xFF
        s2 = state[2][c] & 0xFF
        s3 = state[3][c] & 0xFF
        state[0][c] = (gf_mul(0x0e, s0) ^ gf_mul(0x0b, s1) ^ gf_mul(0x0d, s2) ^ gf_mul(0x09, s3)) & 0xFF
        state[1][c] = (gf_mul(0x09, s0) ^ gf_mul(0x0e, s1) ^ gf_mul(0x0b, s2) ^ gf_mul(0x0d, s3)) & 0xFF
        state[2][c] = (gf_mul(0x0d, s0) ^ gf_mul(0x09, s1) ^ gf_mul(0x0e, s2) ^ gf_mul(0x0b, s3)) & 0xFF
        state[3][c] = (gf_mul(0x0b, s0) ^ gf_mul(0x0d, s1) ^ gf_mul(0x09, s2) ^ gf_mul(0x0e, s3)) & 0xFF
    return state

def add_round_key(state: List[List[int]], round_key: List[List[int]]) -> List[List[int]]:
    for r in range(4):
        for c in range(Nb):
            state[r][c] ^= round_key[r][c]
    return state

# ---------- Key expansion ----------
def key_expansion(key: bytes) -> List[List[List[int]]]:
    if len(key) != 16:
        raise ValueError("Key must be 16 bytes for AES-128")
    # initial key matrix (4x4) column-major
    key_matrix = [[0 for _ in range(Nk)] for _ in range(4)]
    for r in range(4):
        for c in range(Nk):
            key_matrix[r][c] = key[r + 4 * c]
    round_keys = [deepcopy(key_matrix)]
    for rnd in range(1, Nr + 1):
        prev = round_keys[-1]
        new = [[0 for _ in range(Nk)] for _ in range(4)]
        # temp = RotWord of last column
        temp = [prev[(i + 1) % 4][Nk - 1] for i in range(4)]
        # SubWord
        temp = [s_box[b] for b in temp]
        # Rcon
        temp[0] ^= r_con[rnd - 1]
        # first column
        for r in range(4):
            new[r][0] = prev[r][0] ^ temp[r]
        # remaining columns
        for col in range(1, Nk):
            for r in range(4):
                new[r][col] = prev[r][col] ^ new[r][col - 1]
        round_keys.append(new)
    return round_keys

# ---------- padding and helpers ----------
def pad(data: bytes) -> bytes:
    pad_len = 16 - (len(data) % 16)
    return data + bytes([pad_len] * pad_len)

def unpad(data: bytes) -> bytes:
    if not data:
        return data
    pad_len = data[-1]
    if pad_len < 1 or pad_len > 16:
        # Invalid padding — return raw data (caller may handle)
        return data
    if data[-pad_len:] != bytes([pad_len] * pad_len):
        # Invalid padding
        return data
    return data[:-pad_len]

def xor_bytes(a: bytes, b: bytes) -> bytes:
    return bytes(x ^ y for x, y in zip(a, b))

# ---------- block encrypt/decrypt ----------
def aes_encrypt_block(plaintext: bytes, round_keys: List[List[List[int]]]) -> bytes:
    state = bytes_to_state(plaintext)
    state = add_round_key(state, round_keys[0])
    for rnd in range(1, Nr):
        state = sub_bytes(state)
        state = shift_rows(state)
        state = mix_columns(state)
        state = add_round_key(state, round_keys[rnd])
    # final
    state = sub_bytes(state)
    state = shift_rows(state)
    state = add_round_key(state, round_keys[Nr])
    return state_to_bytes(state)

def aes_decrypt_block(ciphertext: bytes, round_keys: List[List[List[int]]]) -> bytes:
    state = bytes_to_state(ciphertext)
    state = add_round_key(state, round_keys[Nr])
    state = inv_shift_rows(state)
    state = inv_sub_bytes(state)
    for rnd in range(Nr - 1, 0, -1):
        state = add_round_key(state, round_keys[rnd])
        state = inv_mix_columns(state)
        state = inv_shift_rows(state)
        state = inv_sub_bytes(state)
    state = add_round_key(state, round_keys[0])
    return state_to_bytes(state)

# ---------- CBC mode ----------
def aes_cbc_encrypt(plaintext: bytes, key: bytes, iv: bytes) -> bytes:
    if len(iv) != 16:
        raise ValueError("IV must be 16 bytes")
    if len(plaintext) % 16 != 0:
        raise ValueError("Plaintext length must be multiple of 16 bytes (no padding supported)")

    round_keys = key_expansion(key)

    ciphertext = bytearray()
    prev = iv
    for i in range(0, len(plaintext), 16):
        block = plaintext[i:i+16]
        x = xor_bytes(block, prev)
        enc = aes_encrypt_block(x, round_keys)
        ciphertext.extend(enc)
        prev = enc
    return bytes(ciphertext)


def aes_cbc_decrypt(ciphertext: bytes, key: bytes, iv: bytes) -> bytes:
    if len(iv) != 16:
        raise ValueError("IV must be 16 bytes")
    if len(ciphertext) % 16 != 0:
        raise ValueError("Ciphertext length must be multiple of 16 bytes (no padding supported)")

    round_keys = key_expansion(key)

    plaintext = bytearray()
    prev = iv
    for i in range(0, len(ciphertext), 16):
        block = ciphertext[i:i+16]
        dec = aes_decrypt_block(block, round_keys)
        x = xor_bytes(dec, prev)
        plaintext.extend(x)
        prev = block
    return bytes(plaintext)

# End of module

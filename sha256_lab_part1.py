"""Reduced-round SHA-256 lab (Steps 1 and 2): Avalanche test, algebraic invert, and Z3 benchmarks."""

import hashlib
import math
import random
import struct
import time
import z3

MASK32 = 0xFFFFFFFF


def first_primes(count: int) -> list[int]:
    primes: list[int] = []
    candidate = 2
    while len(primes) < count:
        limit = math.isqrt(candidate)
        if all(candidate % p != 0 for p in primes if p <= limit):
            primes.append(candidate)
        candidate += 1
    return primes


def int_cbrt(n: int) -> int:
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


# Derive FIPS 180-4 constants directly from prime square and cube roots
INIT_STATE = tuple(math.isqrt(p << 64) & MASK32 for p in first_primes(8))
ROUND_CONSTS = tuple(int_cbrt(p << 96) & MASK32 for p in first_primes(64))


def ror32(val: int, shift: int) -> int:
    return ((val >> shift) | ((val << (32 - shift)) & MASK32)) & MASK32


def pad_message(data: bytes) -> bytes:
    bit_len = len(data) * 8
    padded = bytearray(data)
    padded.append(0x80)
    while (len(padded) % 64) != 56:
        padded.append(0)
    padded.extend(struct.pack(">Q", bit_len))
    return bytes(padded)


def expand_words(block: bytes, rounds: int) -> list[int]:
    words = list(struct.unpack(">16I", block))
    for i in range(16, rounds):
        s0 = ror32(words[i - 15], 7) ^ ror32(words[i - 15], 18) ^ (words[i - 15] >> 3)
        s1 = ror32(words[i - 2], 17) ^ ror32(words[i - 2], 19) ^ (words[i - 2] >> 10)
        words.append((words[i - 16] + s0 + words[i - 7] + s1) & MASK32)
    return words[:rounds]


def compress_reduced(
    block: bytes,
    rounds: int = 64,
    iv: tuple[int, ...] = INIT_STATE,
    feed_forward: bool = True,
) -> tuple[int, ...]:
    if not (1 <= rounds <= 64):
        raise ValueError("rounds must be between 1 and 64")
    words = expand_words(block, rounds)
    a, b, c, d, e, f, g, h = iv
    for r in range(rounds):
        big_s1 = ror32(e, 6) ^ ror32(e, 11) ^ ror32(e, 25)
        choose = (e & f) ^ ((~e & MASK32) & g)
        t1 = (h + big_s1 + choose + ROUND_CONSTS[r] + words[r]) & MASK32
        big_s0 = ror32(a, 2) ^ ror32(a, 13) ^ ror32(a, 22)
        majority = (a & b) ^ (a & c) ^ (b & c)
        t2 = (big_s0 + majority) & MASK32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & MASK32, c, b, a, (t1 + t2) & MASK32
    if feed_forward:
        return tuple((iv[i] + st) & MASK32 for i, st in enumerate((a, b, c, d, e, f, g, h)))
    return (a, b, c, d, e, f, g, h)


def sha256_reduced(data: bytes, rounds: int = 64, feed_forward: bool = True) -> bytes:
    padded = pad_message(data)
    state = INIT_STATE
    for offset in range(0, len(padded), 64):
        state = compress_reduced(padded[offset : offset + 64], rounds=rounds, iv=state, feed_forward=feed_forward)
    return struct.pack(">8I", *state)


def hamming_words(s1: tuple[int, ...], s2: tuple[int, ...]) -> int:
    return sum((x ^ y).bit_count() for x, y in zip(s1, s2))


def verify_standard_vectors() -> None:
    samples = [b"", b"abc", b"reduced-round-sha256-lab-verification-2026" * 3]
    for msg in samples:
        got = sha256_reduced(msg, rounds=64).hex()
        exp = hashlib.sha256(msg).hexdigest()
        assert got == exp, f"Mismatch on {msg!r}: {got} != {exp}"
    print("[VERIFY] 64-round implementation matches hashlib.sha256 on all 3 test vectors.")


def run_avalanche(trials: int = 500, seed: int = 42) -> None:
    rng = random.Random(seed)
    base_blocks = [rng.randbytes(64) for _ in range(trials)]

    def flip_bit(buf: bytes, bit_pos: int) -> bytes:
        arr = bytearray(buf)
        arr[bit_pos // 8] ^= 1 << (7 - (bit_pos % 8))
        return bytes(arr)

    flipped_w0 = [flip_bit(b, rng.randrange(0, 32)) for b in base_blocks]
    flipped_any = [flip_bit(b, rng.randrange(0, 512)) for b in base_blocks]

    print(f"\n[STEP 1] Avalanche Effect ({trials} random 512-bit blocks, ideal = 128.0 bits / 50.0%)")
    print(f"{'Round':>5} | {'Flip in W0 (bits)':>18} | {'%':>6} | {'Min-Max':>9} | {'Flip any bit (bits)':>19} | {'%':>6}")
    print("-" * 78)
    for r in list(range(1, 17)) + [20, 24, 32, 48, 64]:
        d_w0 = [hamming_words(compress_reduced(b1, r), compress_reduced(b2, r)) for b1, b2 in zip(base_blocks, flipped_w0)]
        d_any = [hamming_words(compress_reduced(b1, r), compress_reduced(b2, r)) for b1, b2 in zip(base_blocks, flipped_any)]
        m_w0 = sum(d_w0) / trials
        m_any = sum(d_any) / trials
        print(f"{r:>5} | {m_w0:>18.2f} | {m_w0/2.56:>5.1f}% | {min(d_w0):>3}-{max(d_w0):<5} | {m_any:>19.2f} | {m_any/2.56:>5.1f}%")


def invert_round1_algebraic(digest_words: tuple[int, ...], iv: tuple[int, ...] = INIT_STATE) -> int:
    a0, b0, c0, d0, e0, f0, g0, h0 = iv
    e1 = (digest_words[4] - e0) & MASK32
    t1 = (e1 - d0) & MASK32
    big_s1 = ror32(e0, 6) ^ ror32(e0, 11) ^ ror32(e0, 25)
    choose = (e0 & f0) ^ ((~e0 & MASK32) & g0)
    return (t1 - h0 - big_s1 - choose - ROUND_CONSTS[0]) & MASK32


def z3_compress(words_bv: list[z3.BitVecRef], rounds: int, iv: tuple[int, ...] = INIT_STATE) -> list[z3.BitVecRef]:
    w = list(words_bv)
    for i in range(16, rounds):
        s0 = z3.RotateRight(w[i - 15], 7) ^ z3.RotateRight(w[i - 15], 18) ^ z3.LShR(w[i - 15], 3)
        s1 = z3.RotateRight(w[i - 2], 17) ^ z3.RotateRight(w[i - 2], 19) ^ z3.LShR(w[i - 2], 10)
        w.append(w[i - 16] + s0 + w[i - 7] + s1)
    a, b, c, d, e, f, g, h = [z3.BitVecVal(v, 32) for v in iv]
    for r in range(rounds):
        big_s1 = z3.RotateRight(e, 6) ^ z3.RotateRight(e, 11) ^ z3.RotateRight(e, 25)
        choose = (e & f) ^ (~e & g)
        t1 = h + big_s1 + choose + z3.BitVecVal(ROUND_CONSTS[r], 32) + w[r]
        big_s0 = z3.RotateRight(a, 2) ^ z3.RotateRight(a, 13) ^ z3.RotateRight(a, 22)
        majority = (a & b) ^ (a & c) ^ (b & c)
        t2 = big_s0 + majority
        h, g, f, e, d, c, b, a = g, f, e, d + t1, c, b, a, t1 + t2
    return [z3.BitVecVal(iv[i], 32) + st for i, st in enumerate((a, b, c, d, e, f, g, h))]


def bench_z3_free_words(rounds: int, secret_words: list[int], timeout_ms: int = 15000) -> tuple[str, float, bool]:
    """Full 256-bit target; W[0..min(rounds,16)-1] are unknown 32-bit BitVecs."""
    block = struct.pack(">16I", *secret_words)
    target = compress_reduced(block, rounds=rounds)

    t0 = time.perf_counter()
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    num_unknown = min(rounds, 16)
    unknowns = [z3.BitVec(f"w_{i}", 32) for i in range(num_unknown)]
    words_bv = unknowns + [z3.BitVecVal(secret_words[i], 32) for i in range(num_unknown, 16)]
    out_bv = z3_compress(words_bv, rounds=rounds)
    for i in range(8):
        solver.add(out_bv[i] == z3.BitVecVal(target[i], 32))
    status = solver.check()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if status == z3.sat:
        model = solver.model()
        found = [model.eval(u, model_completion=True).as_long() for u in unknowns]
        full = found + secret_words[num_unknown:]
        ok = compress_reduced(struct.pack(">16I", *full), rounds=rounds) == target
        exact = found == secret_words[:num_unknown]
        return f"sat (exact={exact})", elapsed_ms, ok
    return str(status), elapsed_ms, False


def bench_z3_pow_or_schedule(rounds: int, secret_words: list[int], num_unknown: int, timeout_ms: int = 15000) -> tuple[str, float, bool]:
    """Full 256-bit target with fixed padding words and `num_unknown` secret words (tests message-schedule nonlinearity)."""
    block = struct.pack(">16I", *secret_words)
    target = compress_reduced(block, rounds=rounds)

    t0 = time.perf_counter()
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    unknowns = [z3.BitVec(f"w_{i}", 32) for i in range(num_unknown)]
    words_bv = unknowns + [z3.BitVecVal(secret_words[i], 32) for i in range(num_unknown, 16)]
    out_bv = z3_compress(words_bv, rounds=rounds)
    for i in range(8):
        solver.add(out_bv[i] == z3.BitVecVal(target[i], 32))
    status = solver.check()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if status == z3.sat:
        model = solver.model()
        found = [model.eval(u, model_completion=True).as_long() for u in unknowns]
        full = found + secret_words[num_unknown:]
        ok = compress_reduced(struct.pack(">16I", *full), rounds=rounds) == target
        exact = found == secret_words[:num_unknown]
        return f"sat (exact={exact})", elapsed_ms, ok
    return str(status), elapsed_ms, False


def bench_z3_truncated_w0(rounds: int, secret_words: list[int], observed_words: int = 1, timeout_ms: int = 15000) -> tuple[str, float, bool]:
    """Only W[0] is unknown (32-bit secret with fixed rest of block), matching only `a_R` (first 32 bits)."""
    block = struct.pack(">16I", *secret_words)
    target = compress_reduced(block, rounds=rounds)

    t0 = time.perf_counter()
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    w0 = z3.BitVec("w_0", 32)
    words_bv = [w0] + [z3.BitVecVal(secret_words[i], 32) for i in range(1, 16)]
    out_bv = z3_compress(words_bv, rounds=rounds)
    for i in range(observed_words):
        solver.add(out_bv[i] == z3.BitVecVal(target[i], 32))
    status = solver.check()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if status == z3.sat:
        model = solver.model()
        val = model.eval(w0, model_completion=True).as_long()
        full = [val] + secret_words[1:]
        ok = compress_reduced(struct.pack(">16I", *full), rounds=rounds)[:observed_words] == target[:observed_words]
        return f"sat (exact={val == secret_words[0]})", elapsed_ms, ok
    return str(status), elapsed_ms, False


def main() -> None:
    verify_standard_vectors()
    run_avalanche(trials=500, seed=42)

    # Fixed secret 512-bit block for reproducible Step 2 tests
    rng = random.Random(1337)
    secret = [rng.getrandbits(32) for _ in range(16)]
    secret_w0_bytes = b"LAB!"
    secret[0] = struct.unpack(">I", secret_w0_bytes)[0]
    block = struct.pack(">16I", *secret)

    # Step 2.1: 1-round direct algebraic inversion
    d1 = compress_reduced(block, rounds=1)
    t0 = time.perf_counter()
    for _ in range(10000):
        rec_w0 = invert_round1_algebraic(d1)
    avg_us = (time.perf_counter() - t0) * 1e6 / 10000.0
    print("\n[STEP 2A] 1-Round Direct Algebraic Inversion")
    print(f"  Secret W0   : 0x{secret[0]:08x} ({secret_w0_bytes!r})")
    print(f"  Recovered W0: 0x{rec_w0:08x} ({struct.pack('>I', rec_w0)!r})")
    print(f"  Match       : {rec_w0 == secret[0]} | Avg latency: {avg_us:.2f} us/op")

    # Step 2.2: Z3 full 256-bit state recovery (W[0..min(R,16)-1] unknown)
    print("\n[STEP 2B] Z3 Full 256-bit Preimage (W[0..min(R,16)-1] free, timeout=15s)")
    for r in [1, 2, 3, 4, 5, 6, 8, 12, 16, 17, 18, 19, 20]:
        st, ms, ok = bench_z3_free_words(r, secret, timeout_ms=15000)
        print(f"  R={r:>2} (unknown={min(r,16):>2} words) | {st:<20} | {ms:>9.2f} ms | verified={ok}")
        if st == "unknown":
            break

    # Step 2.3: Z3 single unknown 32-bit word W[0] matching ONLY first 32-bit word a_R (shows bit-blasting blowup on low rounds!)
    print("\n[STEP 2C] Z3 Single-Word Secret W[0] with 32-bit Truncated Digest a_R (timeout=15s)")
    for r in [1, 2, 3, 4, 5, 6]:
        st, ms, ok = bench_z3_truncated_w0(r, secret, observed_words=1, timeout_ms=15000)
        print(f"  R={r:>2} | {st:<20} | {ms:>9.2f} ms | verified={ok}")
        if st == "unknown":
            break


if __name__ == "__main__":
    main()

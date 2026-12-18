"""Reduced-round SHA-256 lab (Step 5): Exact Boolean Absorption (Ch/Maj neutralization) for R=18 second preimage."""

import os
import random
import struct
import sys
import time
import z3

sys.path.insert(0, os.path.dirname(__file__))
import sha256_lab_part1 as p1
import sha256_lab_part3_proof as p3

M, K, IV, ror = p3.M, p3.K, p3.IV, p3.ror


def sig0(x: int) -> int:
    return ror(x, 7) ^ ror(x, 18) ^ (x >> 3)


def sig1(x: int) -> int:
    return ror(x, 17) ^ ror(x, 19) ^ (x >> 10)


def step_back(state: tuple[int, ...], w_r: int, r: int) -> tuple[int, ...]:
    a1, b1, c1, d1, e1, f1, g1, h1 = state
    a, b, c = b1, c1, d1
    e, f, g = f1, g1, h1
    t2 = (p3.s0_big(a) + p3.maj(a, b, c)) & M
    t1 = (a1 - t2) & M
    d = (e1 - t1) & M
    h = (t1 - p3.s1_big(e) - p3.ch(e, f, g) - K[r] - w_r) & M
    return (a, b, c, d, e, f, g, h)


def solve_w_minus_sig0(rhs: int) -> tuple[int | None, float]:
    t0 = time.perf_counter()
    sol = z3.Solver()
    w = z3.BitVec("w", 32)
    zs0 = z3.RotateRight(w, 7) ^ z3.RotateRight(w, 18) ^ z3.LShR(w, 3)
    sol.add(w - zs0 == z3.BitVecVal(rhs, 32))
    st = sol.check()
    ms = (time.perf_counter() - t0) * 1000.0
    if st == z3.sat:
        return sol.model()[w].as_long(), ms
    return None, ms


def rest_round(state: tuple[int, ...], r: int) -> int:
    a, b, c, d, e, f, g, h = state
    t1_no_w = (h + p3.s1_big(e) + p3.ch(e, f, g) + K[r]) & M
    t2 = (p3.s0_big(a) + p3.maj(a, b, c)) & M
    return (t1_no_w + t2) & M


def main() -> None:
    # Warm up Z3 once
    solve_w_minus_sig0(0x12345678)

    rng = random.Random(1337)
    secret = [rng.getrandbits(32) for _ in range(16)]
    secret[0] = struct.unpack(">I", b"LAB!")[0]
    target18 = p1.compress_reduced(struct.pack(">16I", *secret), rounds=18, feed_forward=True)
    end18 = tuple((target18[i] - IV[i]) & M for i in range(8))

    # Fix W[13..17] = 0 (outside the s=3 bridge W[3..10]); walk backward S_18 -> S_13
    w_hi = {13: 0, 14: 0, 15: 0, 16: 0, 17: 0}
    st13 = end18
    for r in range(17, 12, -1):
        st13 = step_back(st13, w_hi[r], r)

    # Choose W[12] to force e_9 = 0xFFFFFFFF -> absorbs Ch(e_9, e_8, a_3 + t_{1,6}) == e_8!
    a12, b12, c12, d12, e12, f12, g12 = st13[1], st13[2], st13[3], (st13[4] - ((st13[0] - (p3.s0_big(st13[1]) + p3.maj(st13[1], st13[2], st13[3]))) & M)) & M, st13[5], st13[6], st13[7]
    t2_12 = (p3.s0_big(a12) + p3.maj(a12, b12, c12)) & M
    t1_12 = (st13[0] - t2_12) & M
    e9_target = 0xFFFFFFFF
    w12 = (t1_12 - p3.s1_big(e12) - p3.ch(e12, f12, g12) - K[12] - e9_target) & M
    st12 = step_back(st13, w12, 12)
    assert st12[7] == e9_target

    # Inspect a11, a10, a9, a8, e11, e10, e9 to compute a5 and t1_7, then pick W[11] to force e_8 = a_5 + t1_7 -> a_4 == a_5 -> absorbs Maj(a_5, a_4, a_3) == a_5!
    st11_tmp = step_back(st12, 0, 11)
    a11, a10, a9, a8, e11, e10, e9, _ = st11_tmp
    assert e9 == 0xFFFFFFFF
    t1_10 = (a11 - (p3.s0_big(a10) + p3.maj(a10, a9, a8))) & M
    a7 = (e11 - t1_10) & M
    t1_9 = (a10 - (p3.s0_big(a9) + p3.maj(a9, a8, a7))) & M
    a6 = (e10 - t1_9) & M
    t1_8 = (a9 - (p3.s0_big(a8) + p3.maj(a8, a7, a6))) & M
    a5 = (e9 - t1_8) & M
    t1_7 = (a8 - (p3.s0_big(a7) + p3.maj(a7, a6, a5))) & M
    e8_target = (a5 + t1_7) & M

    t2_11 = (p3.s0_big(st12[1]) + p3.maj(st12[1], st12[2], st12[3])) & M
    t1_11 = (st12[0] - t2_11) & M
    w11 = (t1_11 - p3.s1_big(st12[5]) - p3.ch(st12[5], st12[6], st12[7]) - K[11] - e8_target) & M
    st11 = step_back(st12, w11, 11)
    assert st11[6] == 0xFFFFFFFF and st11[7] == e8_target

    # Verify BOTH (W[9] + a_2) and (W[10] + a_3) are now simultaneously invariant across 50 random S_3!
    c9_set, c10_set = set(), set()
    trng = random.Random(77)
    for _ in range(50):
        s3_rand = tuple(trng.getrandbits(32) for _ in range(8))
        wb = p3.solve_8round_window(s3_rand, st11, start_round=3)
        c9_set.add((wb[6] + s3_rand[1]) & M)   # W[9] + b_3 (= a_2)
        c10_set.add((wb[7] + s3_rand[0]) & M)  # W[10] + a_3
    assert len(c9_set) == 1 and len(c10_set) == 1
    C9, C10 = next(iter(c9_set)), next(iter(c10_set))
    print(f"[ABSORPTION VERIFIED] W[12]=0x{w12:08x} (e_9=0xffffffff), W[11]=0x{w11:08x} (a_4==a_5=0x{a5:08x})")
    print(f"  Simultaneous invariants (50/50 random S_3): W[9]+a_2 = 0x{C9:08x}, W[10]+a_3 = 0x{C10:08x}")

    # Solve W_1 then W_2 independently in sequence, incrementing W_0 until both are sat
    total_ms = 0.0
    z3_calls = 0
    for w0 in range(50):
        s1 = p3.step_forward(IV, [w0], start_round=0)
        r1 = rest_round(s1, 1)
        rhs1 = (w0 - r1 + C9 + sig1(w_hi[14]) - w_hi[16]) & M
        w1, ms1 = solve_w_minus_sig0(rhs1)
        total_ms += ms1
        z3_calls += 1
        if w1 is None:
            continue
        s2 = p3.step_forward(s1, [w1], start_round=1)
        r2 = rest_round(s2, 2)
        rhs2 = (w1 - r2 + C10 + sig1(w_hi[15]) - w_hi[17]) & M
        w2, ms2 = solve_w_minus_sig0(rhs2)
        total_ms += ms2
        z3_calls += 1
        if w2 is None:
            continue

        s3 = p3.step_forward(s2, [w2], start_round=2)
        t_b = time.perf_counter()
        w3_10 = p3.solve_8round_window(s3, st11, start_round=3)
        bridge_us = (time.perf_counter() - t_b) * 1e6
        full16 = [w0, w1, w2] + w3_10 + [w11, w12, w_hi[13], w_hi[14], w_hi[15]]
        exp_w = p1.expand_words(struct.pack(">16I", *full16), 18)
        forged18 = p1.compress_reduced(struct.pack(">16I", *full16), rounds=18, feed_forward=True)
        assert exp_w[16] == w_hi[16] and exp_w[17] == w_hi[17]
        assert forged18 == target18 and full16 != secret
        print(f"\n[R=18 SECOND PREIMAGE FOUND] w0={w0} (attempts={w0+1}, z3_calls={z3_calls}, total_z3={total_ms:.2f} ms, bridge={bridge_us:.2f} us)")
        print(f"  w1=0x{w1:08x} ({ms1:.2f} ms) | w2=0x{w2:08x} ({ms2:.2f} ms)")
        print(f"  target18: {struct.pack('>8I', *target18).hex()}")
        print(f"  forged18: {struct.pack('>8I', *forged18).hex()}")
        print(f"  full16  : {[f'0x{x:08x}' for x in full16]}")
        break


if __name__ == "__main__":
    main()

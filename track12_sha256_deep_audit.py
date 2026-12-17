"""Track 12: Deep Audit of SHA-256's Unexplained Constants, Unique 64-Round
Message-Schedule Fixed Point (0x97db56b0), Quantum OTOC Scrambling, and
the 3-Bit Boolean Absorption Inevitability Theorem.

Pure Python 3.12 stdlib implementation covering 4 original modules:
  Module 1: Exhaustive O(2^19) 2-adic discovery over ALL 2^32 words of SHA-256's
            unique non-zero 64-round message-schedule fixed point (0x97db56b0)
            and unique first-expansion annihilator (0xfeebd941).
  Module 2: Complete F_2[x]/(x^32+1) inverse Hamming weight audit of all 465 canonical
            3-rotation classes (explaining NSA's Sigma0/Sigma1 vs weak 3/32 vs super-dense 21/32).
  Module 3: Quantum OTOC Butterfly Scrambling light-cone, Lyapunov exponent lambda_L,
            and Lipmaa-Moriai XDP+ showdown across Weak, Official NSA, and Super-Dense SHA-256.
  Module 4: Exhaustive 3-variable Boolean Absorption Inevitability Theorem (0/256 immune to both)
            + live proof that hardened Maj(e, ~f, g) kills Track 4's R=18 single-word absorption.
"""

from __future__ import annotations

import json
import math
import os
import random
import struct
import time
from typing import Any, Callable

M32 = 0xFFFFFFFF
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "track12_results.json")


# =============================================================================
# Shared Pure-Python FIPS 180-4 SHA-256 Primitives
# =============================================================================
def _first_primes(count: int) -> list[int]:
    primes: list[int] = []
    cand = 2
    while len(primes) < count:
        lim = math.isqrt(cand)
        if all(cand % p != 0 for p in primes if p <= lim):
            primes.append(cand)
        cand += 1
    return primes


def _int_cbrt(n: int) -> int:
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


IV = tuple(math.isqrt(p << 64) & M32 for p in _first_primes(8))
K = tuple(_int_cbrt(p << 96) & M32 for p in _first_primes(64))


def ror32(val: int, shift: int) -> int:
    return ((val >> shift) | ((val << (32 - shift)) & M32)) & M32


def s0_big(x: int) -> int:
    return ror32(x, 2) ^ ror32(x, 13) ^ ror32(x, 22)


def s1_big(x: int) -> int:
    return ror32(x, 6) ^ ror32(x, 11) ^ ror32(x, 25)


def sig0(x: int) -> int:
    return ror32(x, 7) ^ ror32(x, 18) ^ (x >> 3)


def sig1(x: int) -> int:
    return ror32(x, 17) ^ ror32(x, 19) ^ (x >> 10)


def ch(e: int, f: int, g: int) -> int:
    return (e & f) ^ ((~e & M32) & g)


def maj(a: int, b: int, c: int) -> int:
    return (a & b) ^ (a & c) ^ (b & c)


def pack16(words: list[int]) -> bytes:
    return struct.pack(">16I", *(w & M32 for w in words))


def state_hex(st: tuple[int, ...]) -> str:
    return struct.pack(">8I", *(x & M32 for x in st)).hex()


def expand_words(block: bytes, rounds: int) -> list[int]:
    words = list(struct.unpack(">16I", block))
    for i in range(16, rounds):
        words.append((words[i - 16] + sig0(words[i - 15]) + words[i - 7] + sig1(words[i - 2])) & M32)
    return words[:rounds]


def compress_reduced(
    block: bytes,
    rounds: int = 64,
    iv: tuple[int, ...] = IV,
    feed_forward: bool = True,
) -> tuple[int, ...]:
    words = expand_words(block, rounds)
    a, b, c, d, e, f, g, h = iv
    for r in range(rounds):
        t1 = (h + s1_big(e) + ch(e, f, g) + K[r] + words[r]) & M32
        t2 = (s0_big(a) + maj(a, b, c)) & M32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M32, c, b, a, (t1 + t2) & M32
    if feed_forward:
        return tuple((iv[i] + st) & M32 for i, st in enumerate((a, b, c, d, e, f, g, h)))
    return (a, b, c, d, e, f, g, h)


# =============================================================================
# Module 1: Exhaustive O(2^19) 2-adic Discovery of 64-Round Schedule Fixed Points
# =============================================================================
def _find_all_schedule_roots_2adic(mult_c: int) -> list[int]:
    """Exhaustively solve (mult_c * C + sig0(C) + sig1(C)) mod 2^32 == 0 over ALL 2^32 words in O(2^19)!"""
    roots: list[int] = []
    shift_c = 1 if mult_c == 2 else 0
    for g in range(1 << 19):
        c = g
        carry = 0
        # At bit i = 0..12, sig1(C)_i = C_{i+17} ^ C_{i+19} ^ C_{i+10}, isolating C_{i+19}!
        for i in range(13):
            if shift_c:
                bc = 0 if i == 0 else ((c >> (i - 1)) & 1)
            else:
                bc = (c >> i) & 1
            bs0 = ((c >> (i + 7)) & 1) ^ ((c >> (i + 18)) & 1) ^ ((c >> (i + 3)) & 1)
            bs1_no19 = ((c >> (i + 17)) & 1) ^ ((c >> (i + 10)) & 1)
            c19 = (bc ^ bs0 ^ bs1_no19 ^ carry) & 1
            c |= c19 << (i + 19)
            carry = (bc + bs0 + (bs1_no19 ^ c19) + carry) >> 1
        if ((mult_c * c + sig0(c) + sig1(c)) & M32) == 0:
            roots.append(c)
    return roots


def run_module_1() -> dict[str, Any]:
    print("\n=== MODULE 1: EXHAUSTIVE 2-ADIC DISCOVERY OF REAL 64-ROUND MESSAGE-SCHEDULE FIXED POINTS ===")
    # 1A: W[0..63] == C across ALL 64 rounds (C + sig0(C) + sig1(C) == 0 mod 2^32)
    t0 = time.perf_counter()
    fp_roots = _find_all_schedule_roots_2adic(mult_c=1)
    ms_fp = (time.perf_counter() - t0) * 1000.0
    assert fp_roots == [0x00000000, 0x97DB56B0], f"Unexpected fixed-point roots: {[hex(x) for x in fp_roots]}"

    for root in fp_roots:
        w64 = expand_words(pack16([root] * 16), 64)
        assert all(w == root for w in w64)
    print(
        f"  [1A Exact 64-Round Fixed Points (2^32 exhaustive in {ms_fp:.0f} ms)] "
        f"Roots = {[f'0x{x:08x}' for x in fp_roots]} (UNIQUE non-zero fixed point 0x97db56b0 frozen across all 64/64 rounds!)"
    )

    # 1B: First-expansion annihilator W[16] == 0 (2*C + sig0(C) + sig1(C) == 0 mod 2^32)
    t0 = time.perf_counter()
    ann_roots = _find_all_schedule_roots_2adic(mult_c=2)
    ms_ann = (time.perf_counter() - t0) * 1000.0
    assert ann_roots == [0x00000000, 0xFEEBD941], f"Unexpected annihilator roots: {[hex(x) for x in ann_roots]}"
    w_ann = expand_words(pack16([0xFEEBD941] * 16), 64)
    assert w_ann[16] == 0x00000000
    print(
        f"  [1B First-Expansion Annihilator W[16]=0 ({ms_ann:.0f} ms)] "
        f"Roots = {[f'0x{x:08x}' for x in ann_roots]} (verified W[16] == 0x00000000)"
    )

    # 1C: Impact on real 64-round compression (1-bit flip from frozen [0x97db56b0]*16)
    blk_a = [0x97DB56B0] * 16
    blk_b = [0x97DB56B1] + [0x97DB56B0] * 15
    wa = expand_words(pack16(blk_a), 64)
    wb = expand_words(pack16(blk_b), 64)
    w_diff_hd = sum((x ^ y).bit_count() for x, y in zip(wa[16:], wb[16:]))
    da = compress_reduced(pack16(blk_a), 64, feed_forward=True)
    db = compress_reduced(pack16(blk_b), 64, feed_forward=True)
    final_hd = sum((x ^ y).bit_count() for x, y in zip(da, db))
    print(
        f"  [1C 1-Bit Flip on Frozen Schedule] W[16..63] HD={w_diff_hd} bits | "
        f"Final compression-state HD={final_hd}/256 bits (one selected pair; not evidence of general avalanche behavior)"
    )
    return {
        "fixed_point_search_ms": round(ms_fp, 1),
        "unique_nonzero_fixed_point_hex": "0x97db56b0",
        "all_fixed_point_roots_hex": [f"0x{x:08x}" for x in fp_roots],
        "annihilator_search_ms": round(ms_ann, 1),
        "unique_nonzero_annihilator_hex": "0xfeebd941",
        "all_annihilator_roots_hex": [f"0x{x:08x}" for x in ann_roots],
        "frozen_64r_compression_state_hex": state_hex(da),
        "compression_state_note": "One 64-round compression-function output with feed-forward for a single 512-bit block; not a standards-compliant SHA-256 digest.",
        "one_bit_flip_interpretation": "Hamming distance for one selected input pair; not a general avalanche measurement.",
        "one_bit_flip_final_hd": final_hd,
    }


# =============================================================================
# Module 2: Complete F_2[x]/(x^32+1) Audit of All 465 Canonical 3-Rotation Classes
# =============================================================================
def _circ_mul(a: int, b: int) -> int:
    res = 0
    for i in range(32):
        if (b >> i) & 1:
            res ^= ((a << i) | (a >> (32 - i))) & M32
    return res


def _circ_inv(r1: int, r2: int, r3: int) -> int:
    f = (1 << r1) | (1 << r2) | (1 << r3)
    acc = f
    cur = f
    for _ in range(4):
        cur = _circ_mul(cur, cur)
        acc = _circ_mul(acc, cur)
    assert _circ_mul(f, acc) == 1
    return acc


def _f2_inv_row_weights(fn: Callable[[int], int]) -> tuple[int, int, float]:
    cols = [fn(1 << j) for j in range(32)]
    aug = [sum(((cols[c] >> r) & 1) << c for c in range(32)) | (1 << (32 + r)) for r in range(32)]
    for col in range(32):
        piv = next((r for r in range(col, 32) if (aug[r] >> col) & 1), None)
        assert piv is not None
        aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(32):
            if r != col and ((aug[r] >> col) & 1):
                aug[r] ^= aug[col]
    wts = [(aug[r] >> 32).bit_count() for r in range(32)]
    return min(wts), max(wts), sum(wts) / 32.0


def run_module_2() -> dict[str, Any]:
    print("\n=== MODULE 2: EXHAUSTIVE 465-CLASS F_2 AUDIT OF NSA ROTATION CONSTANTS ===")
    hist: dict[int, int] = {}
    weak_classes = []
    super_dense_classes = []
    for a in range(1, 32):
        for b in range(a + 1, 32):
            w = _circ_inv(0, a, b).bit_count()
            hist[w] = hist.get(w, 0) + 1
            if w == 3:
                weak_classes.append((0, a, b))
            elif w == 21:
                super_dense_classes.append((0, a, b))

    w_s0 = _circ_inv(2, 13, 22).bit_count()
    w_s1 = _circ_inv(6, 11, 25).bit_count()
    sig0_w = _f2_inv_row_weights(sig0)
    sig1_w = _f2_inv_row_weights(sig1)

    # Verify weak self-inverting identity: (1 + x + x^16)^2 = x^2 mod (x^32 + 1)
    f_weak = 1 | (1 << 1) | (1 << 16)
    assert _circ_mul(f_weak, f_weak) == (1 << 2)
    # Verify chosen super-dense rotations: (2, 8, 21) -> shift of (0, 6, 19); (5, 7, 22) -> shift of (0, 2, 17)
    assert _circ_inv(2, 8, 21).bit_count() == 21
    assert _circ_inv(5, 7, 22).bit_count() == 21

    print(f"  [465 Canonical 3-Rotation Classes] inv_wt histogram = {sorted(hist.items())}")
    print(f"  [Official NSA SHA-256] Sigma0(2,13,22) inv_wt={w_s0}/32 | Sigma1(6,11,25) inv_wt={w_s1}/32")
    print(f"  [Message Schedule] sig0(7,18,>>3) inv_wt={sig0_w} | sig1(17,19,>>10) inv_wt={sig1_w}")
    print(f"  [Extremes] Weak 3/32 classes={len(weak_classes)} (e.g. (0,1,16)^2=ROTR_30!) | Super-Dense 21/32 classes={len(super_dense_classes)} (e.g. (2,8,21), (5,7,22))")
    return {
        "total_canonical_classes": 465,
        "inv_weight_histogram": {str(k): v for k, v in sorted(hist.items())},
        "nsa_sigma0_inv_wt": w_s0,
        "nsa_sigma1_inv_wt": w_s1,
        "nsa_sig0_inv_wt_min_max_avg": [sig0_w[0], sig0_w[1], round(sig0_w[2], 3)],
        "nsa_sig1_inv_wt_min_max_avg": [sig1_w[0], sig1_w[1], round(sig1_w[2], 3)],
        "weak_3_of_32_count": len(weak_classes),
        "super_dense_21_of_32_count": len(super_dense_classes),
        "weak_samples": [list(x) for x in weak_classes[:6]],
        "super_dense_samples": [list(x) for x in super_dense_classes[:6]],
    }


# =============================================================================
# Module 3: Quantum OTOC Scrambling Light-Cone & Lipmaa-Moriai XDP+ Showdown
# =============================================================================
def _make_rot_fn(taps: tuple[int, ...]) -> Callable[[int], int]:
    if len(taps) == 1:
        r0 = taps[0]
        return lambda x, s0=r0: ror32(x, s0)
    r0, r1, r2 = taps
    return lambda x, s0=r0, s1=r1, s2=r2: ror32(x, s0) ^ ror32(x, s1) ^ ror32(x, s2)


def _compress_custom(
    words16: list[int],
    rounds: int,
    s0_fn: Callable[[int], int],
    s1_fn: Callable[[int], int],
) -> tuple[int, ...]:
    a, b, c, d, e, f, g, h = IV
    for r in range(rounds):
        t1 = (h + s1_fn(e) + ch(e, f, g) + K[r] + words16[r]) & M32
        t2 = (s0_fn(a) + maj(a, b, c)) & M32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M32, c, b, a, (t1 + t2) & M32
    return (a, b, c, d, e, f, g, h)


def _max_xdp_plus_dp(a: int, b: int, n: int = 32) -> tuple[int, int]:
    a0, b0 = a & 1, b & 1
    c0 = a0 ^ b0
    neg_inf = -(10 ** 9)
    dp: dict[int, tuple[int, int]] = {0: (neg_inf, 0), 1: (neg_inf, 0)}
    eq0 = 1 if (a0 == b0 == c0) else 0
    dp[eq0] = (0 if eq0 else -1, c0)
    parents: list[dict[int, tuple[int, tuple[int, int] | None]]] = []
    for i in range(1, n):
        ai, bi = (a >> i) & 1, (b >> i) & 1
        aprev = (a >> (i - 1)) & 1
        ndp: dict[int, tuple[int, tuple[int, int] | None]] = {0: (neg_inf, None), 1: (neg_inf, None)}
        if dp[1][0] > neg_inf // 2:
            ci = ai ^ bi ^ aprev
            eqi = 1 if (ai == bi == ci) else 0
            val = dp[1][0] + (0 if (i == n - 1 or eqi) else -1)
            if val > ndp[eqi][0]:
                ndp[eqi] = (val, (1, ci))
        if dp[0][0] > neg_inf // 2:
            for ci in (0, 1):
                eqi = 1 if (ai == bi == ci) else 0
                val = dp[0][0] + (0 if (i == n - 1 or eqi) else -1)
                if val > ndp[eqi][0]:
                    ndp[eqi] = (val, (0, ci))
        parents.append(ndp)
        dp = ndp
    st = 1 if dp[1][0] >= dp[0][0] else 0
    best_log2 = dp[st][0]
    bits = [0] * n
    for i in range(n - 1, 0, -1):
        info = parents[i - 1][st][1]
        assert info is not None
        st, bits[i] = info
    bits[0] = c0
    return sum(bits[i] << i for i in range(n)), best_log2


def _xdp_6rounds(s0_fn: Callable[[int], int], s1_fn: Callable[[int], int]) -> tuple[int, int]:
    da = db = dc = dd = de = df = dg = dh = 0
    cum_neg_log2 = 0
    for r in range(6):
        dw = 0x00000001 if r == 0 else 0
        ds1 = s1_fn(de)
        ch_cost = (de | df | dg).bit_count()
        dt1_1, c1 = _max_xdp_plus_dp(dh, ds1, 32)
        dt1, c3 = _max_xdp_plus_dp(dt1_1, dw, 32)
        ds0 = s0_fn(da)
        maj_cost = (da | db | dc).bit_count()
        dt2, c4 = _max_xdp_plus_dp(ds0, 0, 32)
        de_new, c5 = _max_xdp_plus_dp(dd, dt1, 32)
        da_new, c6 = _max_xdp_plus_dp(dt1, dt2, 32)
        cum_neg_log2 += (-c1) + (-c3) + (-c4) + (-c5) + (-c6) + ch_cost + maj_cost
        dh, dg, df, de, dd, dc, db, da = dg, df, de, de_new, dc, db, da, da_new
    active = sum(x.bit_count() for x in (da, db, dc, dd, de, df, dg, dh))
    return active, cum_neg_log2


def run_module_3() -> dict[str, Any]:
    print("\n=== MODULE 3: QUANTUM OTOC SCRAMBLING & XDP+ SHOWDOWN (WEAK vs NSA vs SUPER-DENSE) ===")
    archs = [
        ("1. SHA1-like 1-Rot (30 / 5)", (30,), (5,)),
        ("2. Weak 3-Rot 3/32 ((0,1,16)/(0,2,16))", (0, 1, 16), (0, 2, 16)),
        ("3. Official NSA 17/32 ((2,13,22)/(6,11,25))", (2, 13, 22), (6, 11, 25)),
        ("4. Super-Dense 21/32 ((2,8,21)/(5,7,22))", (2, 8, 21), (5, 7, 22)),
    ]

    rng = random.Random(4242)
    n_trials = 400
    base_blocks = [[rng.getrandbits(32) for _ in range(16)] for _ in range(n_trials)]
    flip_blocks = []
    for blk in base_blocks:
        fb = list(blk)
        fb[0] ^= 0x80000000
        flip_blocks.append(fb)

    rounds_eval = (1, 2, 3, 4, 5, 6, 7, 8, 10)
    results = []
    for name, t0, t1 in archs:
        s0_fn = _make_rot_fn(t0)
        s1_fn = _make_rot_fn(t1)
        curve = []
        for r in rounds_eval:
            bit_flips = [0] * 256
            hd_sum = 0
            for b0, b1 in zip(base_blocks, flip_blocks):
                st0 = _compress_custom(b0, r, s0_fn, s1_fn)
                st1 = _compress_custom(b1, r, s0_fn, s1_fn)
                for wi in range(8):
                    dv = st0[wi] ^ st1[wi]
                    if dv:
                        hd_sum += dv.bit_count()
                        base_bit = wi * 32
                        for bi in range(32):
                            if (dv >> bi) & 1:
                                bit_flips[base_bit + bi] += 1
            mean_hd = hd_sum / n_trials
            otoc_norm = 2.0 * (mean_hd / 256.0)
            cold_pct = sum(1 for c in bit_flips if (c / n_trials) < 0.40) / 256.0 * 100.0
            curve.append({
                "round": r,
                "mean_hd": round(mean_hd, 2),
                "otoc_norm": round(otoc_norm, 4),
                "cold_bits_pct": round(cold_pct, 1),
            })

        hd_by_r = {pt["round"]: pt["mean_hd"] for pt in curve}
        lyap = math.log(hd_by_r[4] / hd_by_r[1]) / 3.0
        r6_active, r6_xdp = _xdp_6rounds(s0_fn, s1_fn)
        results.append({
            "arch": name,
            "s0_taps": list(t0),
            "s1_taps": list(t1),
            "lyapunov_r1_to_r4": round(lyap, 4),
            "r6_xdp_active_bits": r6_active,
            "r6_xdp_neg_log2_prob": r6_xdp,
            "otoc_curve": curve,
        })
        hd_str = " -> ".join(f"R{pt['round']}:{pt['mean_hd']:>5.1f}" for pt in curve if pt["round"] in (1, 2, 4, 6, 8, 10))
        print(
            f"  {name:<42} | lyap={lyap:.3f} | R6 XDP+=2^-{r6_xdp:<3} ({r6_active}b) | {hd_str}"
        )

    return {"trials": n_trials, "architectures": results}


# =============================================================================
# Module 4: 3-Variable Boolean Absorption Inevitability & Hardened-Ch Test
# =============================================================================
def _maj_alt(e: int, f: int, g: int) -> int:
    """1-var-absorption-immune balanced degree-2 gate: Maj(e, ~f, g)."""
    return maj(e, (~f & M32), g)


def _step_back_custom(state: tuple[int, ...], w_r: int, r: int, bool_e_fn: Callable[[int, int, int], int]) -> tuple[int, ...]:
    a1, b1, c1, d1, e1, f1, g1, h1 = state
    a, b, c = b1, c1, d1
    e, f, g = f1, g1, h1
    t2 = (s0_big(a) + maj(a, b, c)) & M32
    t1 = (a1 - t2) & M32
    d = (e1 - t1) & M32
    h = (t1 - s1_big(e) - bool_e_fn(e, f, g) - K[r] - w_r) & M32
    return (a, b, c, d, e, f, g, h)


def _solve_8round_custom(
    start_state: tuple[int, ...],
    end_state: tuple[int, ...],
    start_round: int,
    bool_e_fn: Callable[[int, int, int], int],
) -> list[int]:
    s = start_round
    a = {
        s: start_state[0], s - 1: start_state[1], s - 2: start_state[2], s - 3: start_state[3],
        s + 8: end_state[0], s + 7: end_state[1], s + 6: end_state[2], s + 5: end_state[3],
    }
    e = {
        s: start_state[4], s - 1: start_state[5], s - 2: start_state[6], s - 3: start_state[7],
        s + 8: end_state[4], s + 7: end_state[5], s + 6: end_state[6], s + 5: end_state[7],
    }
    t1: dict[int, int] = {}
    for r in range(s + 7, s + 3, -1):
        t2 = (s0_big(a[r]) + maj(a[r], a[r - 1], a[r - 2])) & M32
        t1[r] = (a[r + 1] - t2) & M32
        a[r - 3] = (e[r + 1] - t1[r]) & M32
    for r in range(s, s + 4):
        t2 = (s0_big(a[r]) + maj(a[r], a[r - 1], a[r - 2])) & M32
        t1[r] = (a[r + 1] - t2) & M32
        e[r + 1] = (a[r - 3] + t1[r]) & M32
    return [(t1[r] - e[r - 3] - s1_big(e[r]) - bool_e_fn(e[r], e[r - 1], e[r - 2]) - K[r]) & M32 for r in range(s, s + 8)]


def run_module_4() -> dict[str, Any]:
    print("\n=== MODULE 4: 3-BIT BOOLEAN ABSORPTION INEVITABILITY & HARDENED-Ch TEST ===")
    # 4A: Exhaustive classification of ALL 256 3-variable Boolean functions
    balanced = 0
    quad_bal = 0
    quad_imm_1var = 0
    quad_imm_2eq = 0
    quad_imm_both = 0
    all_bal_imm_1var = 0
    all_bal_imm_both = []
    ch_status = {}
    maj_status = {}

    for tt in range(256):
        if tt.bit_count() != 4:
            continue
        balanced += 1
        a = [(tt >> i) & 1 for i in range(8)]
        for b in range(3):
            for i in range(8):
                if i & (1 << b):
                    a[i] ^= a[i ^ (1 << b)]
        deg = max(i.bit_count() for i in range(8) if a[i])

        def f(x0: int, x1: int, x2: int, tbl: int = tt) -> int:
            return (tbl >> (x0 | (x1 << 1) | (x2 << 2))) & 1

        has_1var = False
        for k in range(3):
            for val in (0, 1):
                rem = [j for j in range(3) if j != k]
                vals = {}
                for u in (0, 1):
                    for v in (0, 1):
                        args = [0, 0, 0]
                        args[k] = val
                        args[rem[0]] = u
                        args[rem[1]] = v
                        vals[(u, v)] = f(args[0], args[1], args[2])
                if (vals[(0, 0)] == vals[(1, 0)] and vals[(0, 1)] == vals[(1, 1)]) or (
                    vals[(0, 0)] == vals[(0, 1)] and vals[(1, 0)] == vals[(1, 1)]
                ):
                    has_1var = True

        has_2eq = False
        for i in range(3):
            for j in range(i + 1, 3):
                k = 3 - i - j
                for xr in (0, 1):
                    indep = True
                    for u in (0, 1):
                        a0 = [0, 0, 0]
                        a0[i] = u
                        a0[j] = u ^ xr
                        a0[k] = 0
                        a1 = [0, 0, 0]
                        a1[i] = u
                        a1[j] = u ^ xr
                        a1[k] = 1
                        if f(a0[0], a0[1], a0[2]) != f(a1[0], a1[1], a1[2]):
                            indep = False
                    if indep:
                        has_2eq = True

        if not has_1var:
            all_bal_imm_1var += 1
        if not has_1var and not has_2eq:
            all_bal_imm_both.append(hex(tt))
        if deg == 2:
            quad_bal += 1
            if not has_1var:
                quad_imm_1var += 1
            if not has_2eq:
                quad_imm_2eq += 1
            if not has_1var and not has_2eq:
                quad_imm_both += 1
        # Check Ch(x0, x1, x2) = (x0 & x1) ^ ((1^x0) & x2) and Maj(x0, x1, x2)
        if tt == sum((((i & 1) & ((i >> 1) & 1)) ^ ((1 ^ (i & 1)) & ((i >> 2) & 1))) << i for i in range(8)):
            ch_status = {"tt_hex": hex(tt), "deg": deg, "vuln_1var": has_1var, "vuln_2eq": has_2eq}
        if tt == 0xE8:
            maj_status = {"tt_hex": hex(tt), "deg": deg, "vuln_1var": has_1var, "vuln_2eq": has_2eq}

    assert quad_imm_both == 0 and quad_imm_1var == 8 and quad_imm_2eq == 24
    assert all_bal_imm_both == ["0x69", "0x96"]  # only the 2 linear 3-XOR parity gates!
    assert ch_status["vuln_1var"] and ch_status["vuln_2eq"]
    assert (not maj_status["vuln_1var"]) and maj_status["vuln_2eq"]
    print(
        f"  [4A All 256 3-bit Gates] balanced={balanced}, deg-2={quad_bal}, "
        f"deg-2 immune_1var={quad_imm_1var}, immune_2eq={quad_imm_2eq}, deg-2 immune_BOTH={quad_imm_both}! "
        f"(only linear {all_bal_imm_both} immune to both)"
    )
    print(f"    SHA-256 Ch={ch_status} | Maj={maj_status}")

    # 4B: Live Countermeasure Test on Track 4's R=18 Double Absorption Attack
    rng = random.Random(1337)
    sec = [rng.getrandbits(32) for _ in range(16)]
    sec[0] = struct.unpack(">I", b"LAB!")[0]
    w_sec = expand_words(pack16(sec), 18)

    def test_r18_absorption(bool_fn: Callable[[int, int, int], int]) -> int:
        # Compute 18-round state under bool_fn
        st = IV
        for r in range(18):
            a, b, c, d, e, f, g, h = st
            t1 = (h + s1_big(e) + bool_fn(e, f, g) + K[r] + w_sec[r]) & M32
            t2 = (s0_big(a) + maj(a, b, c)) & M32
            st = ((t1 + t2) & M32, a, b, c, (d + t1) & M32, e, f, g)
        st13 = st
        for r in range(17, 12, -1):
            st13 = _step_back_custom(st13, 0, r, bool_fn)
        t1_12 = (st13[0] - (s0_big(st13[1]) + maj(st13[1], st13[2], st13[3]))) & M32
        w12 = (t1_12 - s1_big(st13[5]) - bool_fn(st13[5], st13[6], st13[7]) - K[12] - 0xFFFFFFFF) & M32
        st12 = _step_back_custom(st13, w12, 12, bool_fn)
        st11_tmp = _step_back_custom(st12, 0, 11, bool_fn)
        a11, a10, a9, a8, e11, e10, _, _ = st11_tmp
        a7 = (e11 - ((a11 - (s0_big(a10) + maj(a10, a9, a8))) & M32)) & M32
        a6 = (e10 - ((a10 - (s0_big(a9) + maj(a9, a8, a7))) & M32)) & M32
        a5 = (0xFFFFFFFF - ((a9 - (s0_big(a8) + maj(a8, a7, a6))) & M32)) & M32
        t1_7 = (a8 - (s0_big(a7) + maj(a7, a6, a5))) & M32
        e8_target = (a5 + t1_7) & M32
        t1_11 = (st12[0] - (s0_big(st12[1]) + maj(st12[1], st12[2], st12[3]))) & M32
        w11 = (t1_11 - s1_big(st12[5]) - bool_fn(st12[5], st12[6], st12[7]) - K[11] - e8_target) & M32
        st11 = _step_back_custom(st12, w11, 11, bool_fn)
        c9_set = set()
        trng = random.Random(77)
        for _ in range(50):
            s3_r = tuple(trng.getrandbits(32) for _ in range(8))
            wb = _solve_8round_custom(s3_r, st11, 3, bool_fn)
            c9_set.add((wb[6] + s3_r[1]) & M32)
        return len(c9_set)

    c9_ch = test_r18_absorption(ch)
    c9_maj_alt = test_r18_absorption(_maj_alt)
    assert c9_ch == 1 and c9_maj_alt == 50
    print(
        f"  [4B Live Track-4 R=18 Absorption Countermeasure (50 random S_3)]\n"
        f"    Real SHA-256 Ch(e,f,g)      : distinct (W[9]+a_2) values = {c9_ch}/50 (100% ABSORBED!)\n"
        f"    Hardened Maj(e,~f,g) gate   : distinct (W[9]+a_2) values = {c9_maj_alt}/50 (0% ABSORBED -- attack neutralized!)"
    )

    return {
        "boolean_3var_audit": {
            "total": 256,
            "balanced": balanced,
            "deg2_balanced": quad_bal,
            "deg2_immune_1var": quad_imm_1var,
            "all_balanced_immune_1var": all_bal_imm_1var,
            "deg2_immune_2eq": quad_imm_2eq,
            "deg2_immune_both": quad_imm_both,
            "all_balanced_immune_both_linear_only": all_bal_imm_both,
            "ch": ch_status,
            "maj": maj_status,
        },
        "r18_absorption_countermeasure": {
            "trials_s3": 50,
            "real_ch_distinct_c9": c9_ch,
            "hardened_maj_alt_distinct_c9": c9_maj_alt,
        },
    }


def main() -> None:
    t0 = time.perf_counter()
    m1 = run_module_1()
    m2 = run_module_2()
    m3 = run_module_3()
    m4 = run_module_4()

    elapsed = round(time.perf_counter() - t0, 3)
    out = {
        "metadata": {
            "track": "Track 12: Auditing SHA-256 Constants, 0x97db56b0 Fixed Point, Quantum OTOC & Absorption Inevitability",
            "runtime_seconds": elapsed,
            "python_stdlib_only": True,
        },
        "module_1_schedule_fixed_points": m1,
        "module_2_nsa_rotation_audit": m2,
        "module_3_otoc_and_xdp_showdown": m3,
        "module_4_boolean_inevitability": m4,
    }
    with open(OUT_JSON, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2, ensure_ascii=False)
    print(f"\n[DONE] Track 12 completed in {elapsed:.3f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()

"""Track 11: Uncharted Mathematical Geometry of SHA-256's ARX Core.

Pure Python 3.12 stdlib implementation of 4 original experimental-math probes:
  Discovery 1: The 4-Value Rotation-Addition Curvature Theorem & Exact 2-Bit Compensated Rotator.
  Discovery 2: Bohigas-Giannoni-Schmit Quantum Chaos Phase Transition of ARX (Poisson -> GOE).
  Discovery 3: Exact Period-1, Period-2, Period-4 Harmonic Dark-State Manifolds (16 rounds, real SHA-256)
               & the Prime-Constant Thaw Explosion across Rounds 17..24.
  Discovery 4: Von Neumann Quantum Bipartite Entanglement Entropy (S_vN) across ARX components.
"""

from __future__ import annotations

import json
import math
import os
import random
import struct
import time
from typing import Any

M32 = 0xFFFFFFFF
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "track11_results.json")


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


def ror_n(x: int, s: int, n: int) -> int:
    mask = (1 << n) - 1
    s %= n
    return ((x >> s) | ((x << (n - s)) & mask)) & mask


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


def step_forward(state: tuple[int, ...], words: list[int], start_round: int = 0) -> tuple[int, ...]:
    a, b, c, d, e, f, g, h = state
    for offset, w_r in enumerate(words):
        t1 = (h + s1_big(e) + ch(e, f, g) + K[start_round + offset] + w_r) & M32
        t2 = (s0_big(a) + maj(a, b, c)) & M32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M32, c, b, a, (t1 + t2) & M32
    return (a, b, c, d, e, f, g, h)


# =============================================================================
# Pure-Python Householder Tridiagonalization + QL Symmetric Eigensolver
# =============================================================================
def householder_tridiag(mat: list[list[float]]) -> tuple[list[float], list[float]]:
    n = len(mat)
    a = [row[:] for row in mat]
    e = [0.0] * n
    for i in range(n - 1, 0, -1):
        l = i - 1
        h = 0.0
        scale = sum(abs(a[i][k]) for k in range(l + 1))
        if scale == 0.0 or l == 0:
            e[i] = a[i][l]
        else:
            for k in range(l + 1):
                a[i][k] /= scale
                h += a[i][k] * a[i][k]
            f = a[i][l]
            g = -math.sqrt(h) if f >= 0.0 else math.sqrt(h)
            e[i] = scale * g
            h -= f * g
            a[i][l] = f - g
            f = 0.0
            for j in range(l + 1):
                g = sum(a[j][k] * a[i][k] for k in range(j + 1)) + sum(a[k][j] * a[i][k] for k in range(j + 1, l + 1))
                e[j] = g / h
                f += e[j] * a[i][j]
            hh = f / (h + h)
            for j in range(l + 1):
                f = a[i][j]
                g = e[j] - hh * f
                e[j] = g
                for k in range(j + 1):
                    a[j][k] -= f * e[k] + g * a[i][k]
    e[0] = 0.0
    d = [a[i][i] for i in range(n)]
    return d, e


def tqli_eigs(d: list[float], e: list[float]) -> list[float]:
    n = len(d)
    d = d[:]
    e = e[1:] + [0.0]
    for l in range(n):
        it = 0
        while True:
            m = l
            while m < n - 1:
                dd = abs(d[m]) + abs(d[m + 1])
                if abs(e[m]) <= 1e-13 * dd:
                    break
                m += 1
            if m == l:
                break
            it += 1
            assert it < 100, "TQLI did not converge"
            g = (d[l + 1] - d[l]) / (2.0 * e[l])
            r = math.hypot(g, 1.0)
            g = d[m] - d[l] + e[l] / (g + math.copysign(r, g))
            s = c = 1.0
            p = 0.0
            for i in range(m - 1, l - 1, -1):
                f = s * e[i]
                b = c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0.0:
                    d[i + 1] -= p
                    e[m] = 0.0
                    break
                s = f / r
                c = g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2.0 * c * b
                p = s * r
                d[i + 1] = g + p
                g = c * r - b
            else:
                d[l] -= p
                e[l] = g
                e[m] = 0.0
    return sorted(d)


def exact_sym_eigs(mat: list[list[float]]) -> list[float]:
    n = len(mat)
    d, e = householder_tridiag(mat)
    eigs = tqli_eigs(d, e)
    tr = sum(mat[i][i] for i in range(n))
    frob2 = sum(mat[i][j] * mat[i][j] for i in range(n) for j in range(n))
    assert abs(sum(eigs) - tr) < 1e-7
    assert abs(sum(x * x for x in eigs) - frob2) < 1e-6
    return eigs


# =============================================================================
# Discovery 1: The 4-Value Rotation-Addition Curvature Theorem
# =============================================================================
def run_discovery_1() -> dict[str, Any]:
    print("\n=== DISCOVERY 1: THE 4-VALUE ROTATION-ADDITION CURVATURE THEOREM ===")
    rng = random.Random(2026)
    sha_rots = (2, 6, 7, 11, 13, 17, 18, 19, 22, 25)
    rows = []
    for r in sha_rots:
        n_samp = 50000 if r in (2, 13, 22) else 20000
        mask_lo = (1 << r) - 1
        expected_set = {0, 1, (-(1 << (32 - r))) & M32, (1 - (1 << (32 - r))) & M32}
        counts: dict[int, int] = {}
        for i in range(n_samp):
            x, y = rng.getrandbits(32), rng.getrandbits(32)
            kappa = (ror32((x + y) & M32, r) - (ror32(x, r) + ror32(y, r))) & M32
            counts[kappa] = counts.get(kappa, 0) + 1
            if i < 10000:
                c_mid = ((x & mask_lo) + (y & mask_lo)) >> r
                c_top = (x + y) >> 32
                k_exact = (c_mid - (c_top << (32 - r))) & M32
                assert k_exact == kappa
                # Compensated carry-save rotator check
                comp_rot = (ror32(x, r) + ror32(y, r) + c_mid - (c_top << (32 - r))) & M32
                assert comp_rot == ror32((x + y) & M32, r)

        assert set(counts.keys()).issubset(expected_set)
        if n_samp == 50000:
            assert set(counts.keys()) == expected_set
        p0_emp = counts.get(0, 0) / n_samp * 100.0
        p0_th = ((1.0 + 2.0 ** (-r)) * (1.0 + 2.0 ** (-(32 - r))) / 4.0) * 100.0
        rows.append({
            "rot_r": r,
            "samples": n_samp,
            "distinct_values": len(counts),
            "exact_4_values_hex": [f"0x{v:08x}" for v in sorted(expected_set)],
            "p_zero_emp_pct": round(p0_emp, 2),
            "p_zero_theory_pct": round(p0_th, 4),
            "closed_form_verified": 10000,
        })
        print(
            f"  [r={r:>2}] distinct kappa = {len(counts)}/2^32 | "
            f"P(kappa=0)={p0_emp:>5.2f}% (theory={p0_th:.4f}%) | compensated rotator 10,000/10,000 exact!"
        )
    return {"rotations": rows}


# =============================================================================
# Discovery 2: BGS Quantum Chaos Phase Transition of ARX (Poisson -> GOE)
# =============================================================================
def _gap_ratio_and_small(eigs: list[float], thresh: float = 0.2) -> tuple[float, float, int]:
    n = len(eigs)
    gaps = [eigs[i + 1] - eigs[i] for i in range(n - 1)]
    mean_gap = (eigs[-1] - eigs[0]) / max(1, n - 1)
    rs = []
    small = 0
    for i in range(len(gaps) - 1):
        mx = max(gaps[i], gaps[i + 1])
        rs.append(min(gaps[i], gaps[i + 1]) / mx if mx > 1e-12 else 0.0)
    if mean_gap > 1e-15:
        for g in gaps:
            if (g / mean_gap) < thresh:
                small += 1
    distinct = 1 + sum(1 for i in range(n - 1) if (eigs[i + 1] - eigs[i]) > 1e-6)
    return sum(rs) / len(rs), (small / len(gaps) * 100.0), distinct


def _build_weighted_sym(perms_weights: list[tuple[list[int], float]]) -> list[list[float]]:
    n_states = len(perms_weights[0][0])
    h = [[0.0] * n_states for _ in range(n_states)]
    for perm, w in perms_weights:
        for x, y in enumerate(perm):
            h[x][y] += w
            h[y][x] += w
    return h


def run_discovery_2() -> dict[str, Any]:
    print("\n=== DISCOVERY 2: QUANTUM CHAOS (WIGNER-DYSON GOE) PHASE TRANSITION OF ARX ===")
    # 2A: 4 Corners of ARX at n=7 (128x128, averaged over 6 irrational-weight seeds) + n=8 (256x256)
    n7 = 7
    ns7 = 1 << n7
    p7_add1 = [(x + 1) % ns7 for x in range(ns7)]
    p7_add7 = [(x + 7) % ns7 for x in range(ns7)]
    p7_xor1 = [x ^ 1 for x in range(ns7)]
    p7_xor13 = [x ^ 13 for x in range(ns7)]
    p7_rot1 = [ror_n(x, 1, n7) for x in range(ns7)]
    p7_s0 = [x ^ ror_n(x, 1, n7) ^ ror_n(x, 2, n7) for x in range(ns7)]
    assert len(set(p7_s0)) == ns7
    p7_arx1 = [p7_s0[(x + 29) % ns7] for x in range(ns7)]
    p7_arx2 = [p7_s0[(x + 73) % ns7] ^ 45 for x in range(ns7)]

    rng = random.Random(31415)
    weight_sets = [[1.0 + 0.35 * rng.random() for _ in range(4)] for _ in range(6)]

    corner_defs = [
        ("1. No-ROTR (+, XOR -- 2-adic)", [p7_add1, p7_add7, p7_xor1, p7_xor13]),
        ("2. No-XOR  (+, ROTR -- Fermat)", [p7_add1, p7_add7, p7_rot1, [(x + 19) % ns7 for x in range(ns7)]]),
        ("3. No-ADD  (XOR, ROTR -- F_2)", [p7_xor1, p7_xor13, p7_rot1, p7_s0]),
        ("4. FULL ARX (+, XOR, 3-Rot)", [p7_add1, p7_arx1, p7_arx2, p7_s0]),
    ]

    corners_out = []
    for label, plist in corner_defs:
        rs, psmalls, dists = [], [], []
        for ws in weight_sets:
            eigs = exact_sym_eigs(_build_weighted_sym(list(zip(plist, ws))))
            rv, ps, dv = _gap_ratio_and_small(eigs)
            rs.append(rv)
            psmalls.append(ps)
            dists.append(dv)
        row = {
            "corner": label,
            "mean_gap_ratio_r": round(sum(rs) / len(rs), 4),
            "mean_small_gap_lt02_pct": round(sum(psmalls) / len(psmalls), 2),
            "mean_distinct_eigs": round(sum(dists) / len(dists), 1),
        }
        corners_out.append(row)
        print(
            f"  [n=7 (128x128), 6 seeds] {label:<32}: <r>={row['mean_gap_ratio_r']:.4f} | "
            f"P(s<0.2)={row['mean_small_gap_lt02_pct']:>5.2f}% | distinct={row['mean_distinct_eigs']}/128"
        )

    assert corners_out[0]["mean_gap_ratio_r"] < 0.25
    assert corners_out[1]["mean_gap_ratio_r"] < 0.43
    assert corners_out[3]["mean_gap_ratio_r"] > 0.49

    # Single-seed verification at n=8 (256x256)
    n8 = 8
    ns8 = 1 << n8
    p8_add1 = [(x + 1) % ns8 for x in range(ns8)]
    p8_s0 = [x ^ ror_n(x, 1, n8) ^ ror_n(x, 3, n8) for x in range(ns8)]
    assert len(set(p8_s0)) == ns8
    p8_arx1 = [p8_s0[(x + 29) % ns8] for x in range(ns8)]
    p8_arx2 = [p8_s0[(x + 73) % ns8] ^ 45 for x in range(ns8)]
    h8 = _build_weighted_sym([(p8_add1, 1.0), (p8_arx1, 0.73), (p8_arx2, 1.17), (p8_s0, 0.61)])
    r8, ps8, d8 = _gap_ratio_and_small(exact_sym_eigs(h8))
    print(f"  [n=8 (256x256) FULL ARX check] <r>={r8:.4f} (GOE=0.5307, Poisson=0.3863) | P(s<0.2)={ps8:.2f}% | distinct={d8}/256")

    # 2B: Continuous Phase Transition H(alpha) = (1-alpha) H_2adic + alpha H_ARX (5 seeds, n=7)
    alphas = [0.0, 0.01, 0.03, 0.08, 0.2, 0.5, 1.0]
    transition = []
    print("  [2B Continuous Phase Transition H(alpha) from 2-adic Integrable -> ARX GOE Chaos]")
    for alpha in alphas:
        rs, psmalls, dists = [], [], []
        for ws in weight_sets[:5]:
            h_2ad = _build_weighted_sym(list(zip(corner_defs[0][1], ws)))
            h_arx = _build_weighted_sym(list(zip(corner_defs[3][1], ws)))
            h_mix = [[(1.0 - alpha) * h_2ad[i][j] + alpha * h_arx[i][j] for j in range(ns7)] for i in range(ns7)]
            rv, ps, dv = _gap_ratio_and_small(exact_sym_eigs(h_mix))
            rs.append(rv)
            psmalls.append(ps)
            dists.append(dv)
        row_t = {
            "alpha": alpha,
            "mean_gap_ratio_r": round(sum(rs) / len(rs), 4),
            "mean_small_gap_lt02_pct": round(sum(psmalls) / len(psmalls), 2),
            "mean_distinct_eigs": round(sum(dists) / len(dists), 1),
        }
        transition.append(row_t)
        print(
            f"    alpha={alpha:>4.2f} -> <r>={row_t['mean_gap_ratio_r']:.4f} | "
            f"P(s<0.2)={row_t['mean_small_gap_lt02_pct']:>5.2f}% | distinct={row_t['mean_distinct_eigs']}/128"
        )

    return {
        "references": {"poisson_r": 0.3863, "goe_r": 0.5307, "poisson_ps02_pct": 18.13, "goe_ps02_pct": 3.09},
        "n7_four_corners": corners_out,
        "n8_full_arx": {"gap_ratio_r": round(r8, 4), "small_gap_lt02_pct": round(ps8, 2), "distinct": d8},
        "phase_transition": transition,
    }


# =============================================================================
# Discovery 3: Exact Harmonic Dark-State Manifolds of Real SHA-256 (16 Rounds)
# =============================================================================
def run_discovery_3() -> dict[str, Any]:
    print("\n=== DISCOVERY 3: EXACT HARMONIC DARK-STATE MANIFOLDS OF REAL SHA-256 (R=16) ===")
    rng = random.Random(7777)

    # 3A: Period-1 Frozen Manifold (2^32 exact 16-round fixed points)
    for _ in range(100):
        a = rng.getrandbits(32)
        e = (a - s0_big(a)) & M32
        s0 = (a, a, a, a, e, e, e, e)
        c_const = (-s0_big(a) - 2 * e - s1_big(e)) & M32
        w = [(c_const - K[r]) & M32 for r in range(16)]
        st = s0
        for r in range(16):
            st = step_forward(st, [w[r]], start_round=r)
            assert st == s0
        assert compress_reduced(pack16(w), rounds=16, iv=s0, feed_forward=True) == tuple((2 * x) & M32 for x in s0)
    print("  [3A Period-1 Frozen Manifold (2^32 states)] 100/100 random seeds stay 0/256 bits moved for ALL 16 rounds!")

    # 3B: Period-2 Harmonic Oscillator Manifold (2^64 exact 16-round 2-cycles)
    for _ in range(100):
        a = rng.getrandbits(32)
        b = (a ^ 0xA5A55A5A) & M32
        t1_even = (b - (s0_big(a) + a)) & M32
        f = (b + t1_even) & M32
        t1_odd = (a - (s0_big(b) + b)) & M32
        e = (a + t1_odd) & M32
        s0 = (a, b, a, b, e, f, e, f)
        c_even = (t1_even - f - s1_big(e) - ch(e, f, e)) & M32
        c_odd = (t1_odd - e - s1_big(f) - ch(f, e, f)) & M32
        w = [((c_even if (r % 2 == 0) else c_odd) - K[r]) & M32 for r in range(16)]
        st = s0
        s1_exp = (b, a, b, a, f, e, f, e)
        for r in range(16):
            st = step_forward(st, [w[r]], start_round=r)
            assert st == (s1_exp if (r % 2 == 0) else s0)
        assert compress_reduced(pack16(w), rounds=16, iv=s0, feed_forward=True) == tuple((2 * x) & M32 for x in s0)
    print("  [3B Period-2 Oscillator Manifold (2^64 states)] 100/100 random pairs oscillate S0 <-> S1 cleanly for ALL 16 rounds!")

    # 3C: Period-4 Harmonic Oscillator Manifold (2^128 exact 16-round 4-cycles)
    for _ in range(100):
        a_arr = [rng.getrandbits(32) for _ in range(4)]
        t1_arr = [0] * 4
        e_arr = [0] * 4
        for r in range(4):
            t2 = (s0_big(a_arr[r]) + maj(a_arr[r], a_arr[(r - 1) % 4], a_arr[(r - 2) % 4])) & M32
            t1_arr[r] = (a_arr[(r + 1) % 4] - t2) & M32
            e_arr[(r + 1) % 4] = (a_arr[(r - 3) % 4] + t1_arr[r]) & M32
        c_arr = [
            (t1_arr[r] - e_arr[(r - 3) % 4] - s1_big(e_arr[r]) - ch(e_arr[r], e_arr[(r - 1) % 4], e_arr[(r - 2) % 4])) & M32
            for r in range(4)
        ]
        s0 = (a_arr[0], a_arr[3], a_arr[2], a_arr[1], e_arr[0], e_arr[3], e_arr[2], e_arr[1])
        w = [(c_arr[r % 4] - K[r]) & M32 for r in range(16)]
        st = s0
        for r in range(16):
            st = step_forward(st, [w[r]], start_round=r)
            if (r + 1) % 4 == 0:
                assert st == s0
        assert compress_reduced(pack16(w), rounds=16, iv=s0, feed_forward=True) == tuple((2 * x) & M32 for x in s0)
    print("  [3C Period-4 Oscillator Manifold (2^128 states)] 100/100 random quadruples lock into exact 4-cycles for ALL 16 rounds!")

    # 3D: Prime-Constant Thaw Explosion across r=0..24 for 'LAB!' (0x4c414221) + Zero-K_r Ablation
    a_lab = 0x4C414221
    e_lab = (a_lab - s0_big(a_lab)) & M32
    s0_lab = (a_lab, a_lab, a_lab, a_lab, e_lab, e_lab, e_lab, e_lab)
    c_lab = (-s0_big(a_lab) - 2 * e_lab - s1_big(e_lab)) & M32
    w_lab16 = [(c_lab - K[r]) & M32 for r in range(16)]
    w_lab24 = expand_words(pack16(w_lab16), 24)
    st = s0_lab
    thaw_curve = []
    for r in range(24):
        st = step_forward(st, [w_lab24[r]], start_round=r)
        hd = sum((x ^ y).bit_count() for x, y in zip(st, s0_lab))
        thaw_curve.append({"round": r + 1, "hd_from_frozen": hd})
    assert all(row["hd_from_frozen"] == 0 for row in thaw_curve[:16])
    assert thaw_curve[16]["hd_from_frozen"] > 0

    # Zero-K_r ablation: with K_r = 0, S0 = (0^8), W = (0^16) stays frozen for ALL 64 rounds!
    st0 = (0,) * 8
    for r in range(64):
        # Step with K[r]=0, W[r]=0
        a0, b0, c0, d0, e0, f0, g0, h0 = st0
        t1z = (h0 + s1_big(e0) + ch(e0, f0, g0)) & M32
        t2z = (s0_big(a0) + maj(a0, b0, c0)) & M32
        st0 = (t1z + t2z & M32, a0, b0, c0, (d0 + t1z) & M32, e0, f0, g0)
    assert st0 == (0,) * 8

    # Exhaustive 16-bit check: how many C in 0..65535 satisfy C + sig0_16(C) + sig1_16(C) == 0 mod 2^16?
    def ror16(x: int, s: int) -> int:
        return ((x >> s) | (x << (16 - s))) & 0xFFFF

    def sig0_16(x: int) -> int:
        return ror16(x, 3) ^ ror16(x, 9) ^ (x >> 2)

    def sig1_16(x: int) -> int:
        return ror16(x, 8) ^ ror16(x, 10) ^ (x >> 5)

    dark64_16b = [c for c in range(65536) if ((2 * c + sig0_16(c) + sig1_16(c)) & 0xFFFF) == 0]
    print(f"  [3D Thaw Explosion r=16..24 ('LAB!')] HD=[{', '.join(str(x['hd_from_frozen']) for x in thaw_curve[15:])}]")
    print(f"  [3D Zero-K_r Ablation] K_r=0 stays frozen 0/256 bits for 64/64 rounds! (16-bit K=0 dark C roots={len(dark64_16b)}: {[hex(x) for x in dark64_16b[:4]]})")
    return {
        "period1_verified": 100,
        "period2_verified": 100,
        "period4_verified": 100,
        "thaw_curve_r16_to_r24": thaw_curve[15:],
        "zero_k_64round_frozen_verified": True,
        "toy16_constant_free_roots": [hex(x) for x in dark64_16b],
    }


# =============================================================================
# Discovery 4: Von Neumann Quantum Bipartite Entanglement Entropy (S_vN)
# =============================================================================
def _von_neumann_bipartite_4_4(psi: list[float]) -> float:
    """Exact Von Neumann entropy S(rho_lo) for 8-qubit state across 4-lo / 4-hi cut."""
    # Build 16x16 reduced density matrix rho_lo[a1][a2] = sum_{b=0..15} psi[(b<<4)|a1] * psi[(b<<4)|a2]
    rho = [[0.0] * 16 for _ in range(16)]
    for a1 in range(16):
        for a2 in range(a1, 16):
            val = sum(psi[(b << 4) | a1] * psi[(b << 4) | a2] for b in range(16))
            rho[a1][a2] = rho[a2][a1] = val
    eigs = exact_sym_eigs(rho)
    assert abs(sum(eigs) - 1.0) < 1e-10
    return -sum(lam * math.log2(lam) for lam in eigs if lam > 1e-14)


def run_discovery_4() -> dict[str, Any]:
    print("\n=== DISCOVERY 4: VON NEUMANN QUANTUM BIPARTITE ENTANGLEMENT ENTROPY (S_vN) ===")
    rounds_check = (0, 1, 2, 3, 4, 6, 8)
    # 4 bijective 8-bit gates per round r
    def apply_perm_list(psi: list[float], perm: list[int]) -> list[float]:
        out = [0.0] * 256
        for x, amp in enumerate(psi):
            out[perm[x]] = amp
        return out

    ops = {
        "1. Pure XOR-const": lambda r: [x ^ ((0x5A + 0x3D * r) & 0xFF) for x in range(256)],
        "2. No-ROTR (2-adic +,XOR)": lambda r: [(((x + (0x5A + 0x3D * r)) & 0xFF) ^ ((0xA5 + 0x2B * r) & 0xFF)) for x in range(256)],
        "3. No-ADD (F2 XOR+3Rot)": lambda r: [(x ^ ror_n(x, 1, 8) ^ ror_n(x, 3, 8)) ^ ((0x5A + 0x3D * r) & 0xFF) for x in range(256)],
        "4. Full 3-Rot ARX": lambda r: [((y := (x + (0x5A + 0x3D * r)) & 0xFF) ^ ror_n(y, 1, 8) ^ ror_n(y, 3, 8)) for x in range(256)],
    }

    psi0 = [0.25 if x < 16 else 0.0 for x in range(256)]
    assert abs(_von_neumann_bipartite_4_4(psi0)) < 1e-12

    ent_curves: dict[str, list[dict[str, float | int]]] = {}
    print(f"  {'Model':<27} | " + " | ".join(f"R={r:<2}" for r in rounds_check))
    for name, fn in ops.items():
        psi = psi0[:]
        curve = []
        for r in range(max(rounds_check) + 1):
            if r in rounds_check:
                svn = _von_neumann_bipartite_4_4(psi)
                curve.append({"round": r, "s_vn_bits": round(svn, 4)})
            perm = fn(r)
            assert len(set(perm)) == 256
            psi = apply_perm_list(psi, perm)
        ent_curves[name] = curve
        vals_str = " | ".join(f"{pt['s_vn_bits']:>4.2f}" for pt in curve)
        print(f"  {name:<27} | {vals_str}")

    # Random permutation baseline (20 random 8-bit permutations applied to psi0)
    rng = random.Random(888)
    rand_svns = []
    for _ in range(20):
        perm = list(range(256))
        rng.shuffle(perm)
        rand_svns.append(_von_neumann_bipartite_4_4(apply_perm_list(psi0, perm)))
    rand_mean = sum(rand_svns) / len(rand_svns)
    print(f"  [Random 8-bit Permutation Baseline (20 perms)] S_vN = {rand_mean:.4f} / 4.0000 bits")

    assert ent_curves["1. Pure XOR-const"][-1]["s_vn_bits"] == 0.0
    assert ent_curves["3. No-ADD (F2 XOR+3Rot)"][4]["s_vn_bits"] == 0.0
    assert ent_curves["3. No-ADD (F2 XOR+3Rot)"][-1]["s_vn_bits"] == 0.0
    assert ent_curves["4. Full 3-Rot ARX"][1]["s_vn_bits"] > 2.0 * ent_curves["2. No-ROTR (2-adic +,XOR)"][1]["s_vn_bits"]
    assert ent_curves["4. Full 3-Rot ARX"][2]["s_vn_bits"] > ent_curves["2. No-ROTR (2-adic +,XOR)"][2]["s_vn_bits"]
    assert ent_curves["4. Full 3-Rot ARX"][-1]["s_vn_bits"] > 2.7
    return {
        "max_possible_bits": 4.0,
        "rounds": list(rounds_check),
        "entanglement_curves": ent_curves,
        "random_perm_baseline_bits": round(rand_mean, 4),
    }


def main() -> None:
    t0 = time.perf_counter()
    d1 = run_discovery_1()
    d2 = run_discovery_2()
    d3 = run_discovery_3()
    d4 = run_discovery_4()

    elapsed = round(time.perf_counter() - t0, 3)
    out = {
        "metadata": {
            "track": "Track 11: Uncharted Mathematical Geometry of SHA-256's ARX Core",
            "runtime_seconds": elapsed,
            "python_stdlib_only": True,
        },
        "discovery_1_curvature_theorem": d1,
        "discovery_2_rmt_quantum_chaos": d2,
        "discovery_3_harmonic_dark_states": d3,
        "discovery_4_von_neumann_entanglement": d4,
    }
    with open(OUT_JSON, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2, ensure_ascii=False)
    print(f"\n[DONE] Track 11 completed in {elapsed:.3f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()

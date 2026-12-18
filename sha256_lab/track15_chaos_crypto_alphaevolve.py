"""Track 15: Dual-Pillar Frontier Investigation --
Pillar 1: Chaos vs. Cryptographic Hardness Phase Separation & Spectral Form Factor K_c(t)
Pillar 2: Million-Program C99 AlphaEvolve Lab (Carry-Free Bitwise Circuits & 6-Round SHA-256 Local Collisions)

Pure Python 3.12 stdlib + on-the-fly C99/gcc -O3 kernels across 4 modules:
  Module 1: Exact 8-bit Cryptographic Hardness Audit (DDT, Walsh-Hadamard LAT,
            ANF degree, 2-adic quotient closure across 4-round & 8-round ARX)
            paired directly against n=8 Quantum Chaos <r> across Carry Depth,
            Rotation Window, and Single-Bit MSB-LSB Bridge axes.
  Module 2: Connected Spectral Form Factor K_c(t / t_H) across 240 realizations
            at n=7 (integrable c=0 & k=5 vs chaotic c=2, swap(0<->6), Full ARX)
            compared against exact Wigner-Dyson GOE analytical RMT theory.
  Module 3: 1,200,000-Program C99 Pareto-Fusion AlphaEvolve Bitwise Engine
            (strictly ZERO +/-, evaluated on 50,000 unseen 32-bit pairs against
            Human Order-0/1/2 and 4-bit Kogge-Stone lookahead + Py verification).
  Module 4: 500,000-Program Curriculum C99 Local-Collision Hunter across R=2..6
            of real Official SHA-256 vs Track 13 SHA-256X (20,000 unseen blocks
            + bit-exact C-vs-Python cross-verification).
"""

from __future__ import annotations

import json
import math
import os
import random
import struct
import subprocess
import tempfile
import time
from typing import Any

M32 = 0xFFFFFFFF
M64 = 0xFFFFFFFFFFFFFFFF
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "track15_results.json")


# =============================================================================
# Shared Constants, Official SHA-256 & SHA-256X Primitives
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
    shift &= 31
    if shift == 0:
        return val & M32
    return ((val >> shift) | ((val << (32 - shift)) & M32)) & M32


def ror_n(val: int, shift: int, width: int) -> int:
    mask = (1 << width) - 1
    shift %= width
    if shift == 0:
        return val & mask
    return ((val >> shift) | ((val << (width - shift)) & mask)) & mask


def s0_big(x: int) -> int:
    return ror32(x, 2) ^ ror32(x, 13) ^ ror32(x, 22)


def s1_big(x: int) -> int:
    return ror32(x, 6) ^ ror32(x, 11) ^ ror32(x, 25)


def ch(e: int, f: int, g: int) -> int:
    return (e & f) ^ ((~e & M32) & g)


def maj(a: int, b: int, c: int) -> int:
    return (a & b) ^ (a & c) ^ (b & c)


# SHA-256X primitives from Track 13
def g4_star(w: int, x: int, y: int, z: int) -> int:
    return (w ^ (x & (y ^ z)) ^ ((w & z) & (x ^ y))) & M32


def s0_star(x: int) -> int:
    return ror32(x, 2) ^ ror32(x, 8) ^ ror32(x, 15)


def s1_star(x: int) -> int:
    return ror32(x, 5) ^ ror32(x, 10) ^ ror32(x, 19)


def compress_6r_nsa(w6: list[int], rounds: int) -> tuple[int, ...]:
    a, b, c, d, e, f, g, h = IV
    for r in range(rounds):
        t1 = (h + s1_big(e) + ch(e, f, g) + K[r] + w6[r]) & M32
        t2 = (s0_big(a) + maj(a, b, c)) & M32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M32, c, b, a, (t1 + t2) & M32
    return (a, b, c, d, e, f, g, h)


def compress_6r_sha256x(w6: list[int], rounds: int) -> tuple[int, ...]:
    a, b, c, d, e, f, g, h = IV
    for r in range(rounds):
        t1 = (h + s1_star(e) + g4_star(e, f, g, d) + K[r] + w6[r]) & M32
        t2 = (s0_star(a) + g4_star(a, b, c, g)) & M32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M32, c, b, a, (t1 + t2) & M32
    return (a, b, c, d, e, f, g, h)


# =============================================================================
# Bijective n=8 ARX Control Knobs & Exact 8-Bit Cryptographic Auditor
# =============================================================================
def _add_carry_c(x: int, k: int, n: int, c: int) -> int:
    out = carry = 0
    for i in range(n):
        xi = (x >> i) & 1
        ki = (k >> i) & 1
        out |= (xi ^ ki ^ carry) << i
        carry = ((xi & ki) | (xi & carry) | (ki & carry)) if i < c else 0
    return out


def _ror_window(x: int, s: int, n: int, k: int) -> int:
    if k <= 1:
        return x
    lm = (1 << k) - 1
    return (x & (~lm)) | ror_n(x & lm, s % k, k)


def _swap_0_b(x: int, b: int) -> int:
    b0 = x & 1
    bb = (x >> b) & 1
    return x ^ ((b0 ^ bb) * (1 | (1 << b)))


def _crypto_audit_8bit(perm: list[int]) -> dict[str, int]:
    assert len(set(perm)) == 256
    # 1. Exact non-trivial max_DDT over all 255 non-zero input XOR differences
    max_ddt = 0
    for dx in range(1, 256):
        cnt = [0] * 256
        for x in range(256):
            dy = perm[x ^ dx] ^ perm[x]
            c = cnt[dy] + 1
            cnt[dy] = c
            if c > max_ddt:
                max_ddt = c

    # 2. Exact non-trivial max_LAT bias via fast Walsh-Hadamard transform over all beta=1..255
    max_lat = 0
    for beta in range(1, 256):
        a = [1 if ((perm[x] & beta).bit_count() & 1) == 0 else -1 for x in range(256)]
        for b in range(8):
            step = 1 << b
            for i in range(0, 256, step * 2):
                for j in range(step):
                    u, v = a[i + j], a[i + j + step]
                    a[i + j] = u + v
                    a[i + j + step] = u - v
        m = max(abs(v) for v in a[1:]) // 2
        if m > max_lat:
            max_lat = m

    # 3. Exact ANF algebraic degree across all 8 output bits via Mobius transform
    degs = []
    for bit in range(8):
        f = [(perm[x] >> bit) & 1 for x in range(256)]
        for b in range(8):
            step = 1 << b
            for i in range(256):
                if i & step:
                    f[i] ^= f[i ^ step]
        degs.append(max(i.bit_count() for i in range(256) if f[i]))

    # 4. Exact 2-adic quotient closure: largest m in 1..7 where perm(x) mod 2^m depends ONLY on x mod 2^m
    max_q = 0
    for m in range(1, 8):
        mask = (1 << m) - 1
        ok = True
        for lo in range(1 << m):
            ref = perm[lo] & mask
            for hi in range(1, 1 << (8 - m)):
                if (perm[(hi << m) | lo] & mask) != ref:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            max_q = m

    return {
        "max_ddt": max_ddt,
        "max_lat": max_lat,
        "anf_min_deg": min(degs),
        "anf_max_deg": max(degs),
        "max_2adic_quotient": max_q,
    }


def _c_eig_batch_runner() -> str:
    return r"""
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>

static int cmp_dbl(const void* a, const void* b) {
    double da = *(const double*)a, db = *(const double*)b;
    return (da > db) - (da < db);
}

static void householder_tqli(int n, double* mat, double* d, double* e) {
    for (int i = n - 1; i > 0; i--) {
        int l = i - 1;
        double h = 0.0, scale = 0.0;
        if (l > 0) {
            for (int k = 0; k <= l; k++) scale += fabs(mat[i * n + k]);
            if (scale == 0.0) {
                e[i] = mat[i * n + l];
            } else {
                for (int k = 0; k <= l; k++) {
                    mat[i * n + k] /= scale;
                    h += mat[i * n + k] * mat[i * n + k];
                }
                double f = mat[i * n + l];
                double g = (f >= 0.0) ? -sqrt(h) : sqrt(h);
                e[i] = scale * g;
                h -= f * g;
                mat[i * n + l] = f - g;
                f = 0.0;
                for (int j = 0; j <= l; j++) {
                    double gj = 0.0;
                    for (int k = 0; k <= j; k++) gj += mat[j * n + k] * mat[i * n + k];
                    for (int k = j + 1; k <= l; k++) gj += mat[k * n + j] * mat[i * n + k];
                    e[j] = gj / h;
                    f += e[j] * mat[i * n + j];
                }
                double hh = f / (h + h);
                for (int j = 0; j <= l; j++) {
                    f = mat[i * n + j];
                    double g = e[j] - hh * f;
                    e[j] = g;
                    for (int k = 0; k <= j; k++) {
                        mat[j * n + k] -= f * e[k] + g * mat[i * n + k];
                    }
                }
            }
        } else {
            e[i] = mat[i * n + l];
        }
        d[i] = h;
    }
    e[0] = 0.0;
    for (int i = 0; i < n; i++) d[i] = mat[i * n + i];
    for (int i = 0; i < n - 1; i++) e[i] = e[i + 1];
    e[n - 1] = 0.0;

    for (int l = 0; l < n; l++) {
        int it = 0;
        for (;;) {
            int m = l;
            while (m < n - 1) {
                double dd = fabs(d[m]) + fabs(d[m + 1]);
                if (fabs(e[m]) <= 1e-13 * dd) break;
                m++;
            }
            if (m == l) break;
            if (++it >= 100) { fprintf(stderr, "TQLI failed\n"); exit(2); }
            double g = (d[l + 1] - d[l]) / (2.0 * e[l]);
            double r = hypot(g, 1.0);
            g = d[m] - d[l] + e[l] / (g + copysign(r, g));
            double s = 1.0, c = 1.0, p = 0.0;
            int broken = 0;
            for (int i = m - 1; i >= l; i--) {
                double f = s * e[i];
                double b = c * e[i];
                r = hypot(f, g);
                e[i + 1] = r;
                if (r == 0.0) {
                    d[i + 1] -= p;
                    e[m] = 0.0;
                    broken = 1;
                    break;
                }
                s = f / r;
                c = g / r;
                g = d[i + 1] - p;
                r = (d[i] - g) * s + 2.0 * c * b;
                p = s * r;
                d[i + 1] = g + p;
                g = c * r - b;
            }
            if (!broken) {
                d[l] -= p;
                e[l] = g;
                e[m] = 0.0;
            }
        }
    }
    qsort(d, n, sizeof(double), cmp_dbl);
}

int main(void) {
    int n_jobs = 0;
    if (fread(&n_jobs, sizeof(int), 1, stdin) != 1) return 1;
    double mat[256 * 256], d[256], e[256];
    int perms[4 * 256];
    double weights[8 * 4];
    for (int job = 0; job < n_jobs; job++) {
        int ns = 0, n_seeds = 0;
        if (fread(&ns, sizeof(int), 1, stdin) != 1) return 1;
        if (fread(&n_seeds, sizeof(int), 1, stdin) != 1) return 1;
        if (fread(perms, sizeof(int), 4 * ns, stdin) != (size_t)(4 * ns)) return 1;
        if (fread(weights, sizeof(double), 4 * n_seeds, stdin) != (size_t)(4 * n_seeds)) return 1;

        double sum_r = 0.0, sum_ps = 0.0, sum_dist = 0.0;
        for (int s = 0; s < n_seeds; s++) {
            memset(mat, 0, sizeof(double) * ns * ns);
            for (int k = 0; k < 4; k++) {
                double w = weights[s * 4 + k];
                for (int x = 0; x < ns; x++) {
                    int y = perms[k * ns + x];
                    mat[x * ns + y] += w;
                    mat[y * ns + x] += w;
                }
            }
            double tr = 0.0, frob2 = 0.0;
            for (int i = 0; i < ns; i++) {
                tr += mat[i * ns + i];
                for (int j = 0; j < ns; j++) frob2 += mat[i * ns + j] * mat[i * ns + j];
            }
            householder_tqli(ns, mat, d, e);
            double sum_e = 0.0, sum_e2 = 0.0;
            for (int i = 0; i < ns; i++) { sum_e += d[i]; sum_e2 += d[i] * d[i]; }
            if (fabs(sum_e - tr) > 1e-6 || fabs(sum_e2 - frob2) > 1e-5) return 3;
            double mean_gap = (d[ns - 1] - d[0]) / (double)(ns - 1);
            double rs_acc = 0.0;
            int small = 0, dist = 1;
            for (int i = 0; i < ns - 2; i++) {
                double g1 = d[i + 1] - d[i], g2 = d[i + 2] - d[i + 1];
                double mx = (g1 > g2) ? g1 : g2;
                rs_acc += (mx > 1e-12) ? (((g1 < g2) ? g1 : g2) / mx) : 0.0;
            }
            for (int i = 0; i < ns - 1; i++) {
                double g = d[i + 1] - d[i];
                if (mean_gap > 1e-15 && (g / mean_gap) < 0.2) small++;
                if (g > 1e-6) dist++;
            }
            sum_r += rs_acc / (double)(ns - 2);
            sum_ps += 100.0 * (double)small / (double)(ns - 1);
            sum_dist += (double)dist;
        }
        double out_row[3] = {sum_r / n_seeds, sum_ps / n_seeds, sum_dist / n_seeds};
        fwrite(out_row, sizeof(double), 3, stdout);
    }
    return 0;
}
"""


# =============================================================================
# Module 1: Chaos vs. Cryptographic Hardness Phase Separation (n = 8)
# =============================================================================
def run_module_1() -> dict[str, Any]:
    print("\n=== MODULE 1: QUANTUM CHAOS vs. CRYPTOGRAPHIC HARDNESS PHASE SEPARATION (n=8) ===")
    t0 = time.perf_counter()

    s0_8 = [x ^ ror_n(x, 1, 8) ^ ror_n(x, 3, 8) for x in range(256)]
    assert len(set(s0_8)) == 256
    keys4 = [(0x5A, 0xA5), (0x97, 0xD3), (0x3D, 0x6B), (0xE1, 0x4F)]
    keys8 = keys4 + [(0x73, 0x29), (0xB5, 0x8E), (0x1F, 0xC7), (0x63, 0x9A)]

    rng = random.Random(31415)
    weight_sets_6 = [[1.0 + 0.35 * rng.random() for _ in range(4)] for _ in range(6)]

    eig_jobs: list[list[list[int]]] = []
    entries: list[tuple[str, int, list[int], list[int]]] = []

    def compose_perm(keys_list: list[tuple[int, int]], step_fn: Any) -> list[int]:
        p = list(range(256))
        for k1, k2 in keys_list:
            p = [step_fn(x, k1) ^ k2 for x in p]
        assert len(set(p)) == 256
        return p

    # 1A: Carry-Depth c = 0..7
    for c in range(8):
        p1 = [_add_carry_c(x, 1, 8, c) for x in range(256)]
        p2 = [s0_8[_add_carry_c(x, 29, 8, c)] for x in range(256)]
        p3 = [s0_8[_add_carry_c(x, 73, 8, c)] ^ 45 for x in range(256)]
        eig_jobs.append([p1, p2, p3, s0_8])
        r4 = compose_perm(keys4, lambda x, k1, cc=c: s0_8[_add_carry_c(x, k1, 8, cc)])
        r8 = compose_perm(keys8, lambda x, k1, cc=c: s0_8[_add_carry_c(x, k1, 8, cc)])
        entries.append(("carry_c", c, r4, r8))

    # 1B: Rotation-Window k = 1..8
    for k in range(1, 9):
        rk1 = [_ror_window(x, 1, 8, k) for x in range(256)]
        rk2 = [_ror_window(x, 3, 8, k) for x in range(256)]
        p1 = [(x + 1) & 0xFF for x in range(256)]
        p2 = [rk1[(x + 29) & 0xFF] ^ 13 for x in range(256)]
        p3 = [rk2[(x + 73) & 0xFF] ^ 45 for x in range(256)]
        p4 = [((rk1[x] ^ 19) + 7) & 0xFF for x in range(256)]
        eig_jobs.append([p1, p2, p3, p4])
        r4 = compose_perm(keys4, lambda x, k1, kk=k: _ror_window((x + k1) & 0xFF, 1, 8, kk))
        r8 = compose_perm(keys8, lambda x, k1, kk=k: _ror_window((x + k1) & 0xFF, 1, 8, kk))
        entries.append(("rot_k", k, r4, r8))

    # 1C: Single-Bit Topological Bridge swap(0 <-> b), b = 1..7
    for b in range(1, 8):
        sw = [_swap_0_b(x, b) for x in range(256)]
        p1 = [(x + 1) & 0xFF for x in range(256)]
        p2 = [sw[(x + 29) & 0xFF] ^ 13 for x in range(256)]
        p3 = [sw[(x + 73) & 0xFF] ^ 45 for x in range(256)]
        p4 = [((sw[x] ^ 19) + 7) & 0xFF for x in range(256)]
        eig_jobs.append([p1, p2, p3, p4])
        r4 = compose_perm(keys4, lambda x, k1, bb=b: _swap_0_b((x + k1) & 0xFF, bb))
        r8 = compose_perm(keys8, lambda x, k1, bb=b: _swap_0_b((x + k1) & 0xFF, bb))
        entries.append(("bridge_b", b, r4, r8))

    # Compute exact n=8 spectral gap ratio <r> via C Householder+TQLI
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "m1_eig.c")
        exe = os.path.join(td, "m1_eig")
        with open(src, "w", encoding="utf-8") as fh:
            fh.write(_c_eig_batch_runner())
        subprocess.run(["gcc", "-O3", "-march=native", src, "-o", exe, "-lm"], check=True)
        payload = bytearray(struct.pack("<i", len(eig_jobs)))
        for plist in eig_jobs:
            payload += struct.pack("<ii", 256, 6)
            for pp in plist:
                payload += struct.pack("<256i", *pp)
            for ws in weight_sets_6:
                payload += struct.pack("<4d", *ws)
        proc = subprocess.run([exe], input=bytes(payload), capture_output=True, check=True)

    eig_vals = struct.unpack(f"<{len(eig_jobs) * 3}d", proc.stdout)
    grouped: dict[str, list[dict[str, Any]]] = {"carry_c": [], "rot_k": [], "bridge_b": []}

    for idx, (axis, pval, r4_perm, r8_perm) in enumerate(entries):
        r_mean, ps_mean, dist_mean = eig_vals[idx * 3 : idx * 3 + 3]
        c4 = _crypto_audit_8bit(r4_perm)
        c8 = _crypto_audit_8bit(r8_perm)
        grouped[axis].append({
            "param": pval,
            "quantum_chaos_r": round(r_mean, 4),
            "small_gap_lt02_pct": round(ps_mean, 2),
            "distinct_eigs": round(dist_mean, 1),
            "arx_4r": c4,
            "arx_8r": c8,
        })

    # Verify the Chaos-Crypto Phase Separation Theorem!
    c_rows = grouped["carry_c"]
    b_rows = grouped["bridge_b"]
    # At c=2: Quantum Chaos already boils (<r> > 0.49, 2-adic quotient = 0) YET 4r & 8r DDT/LAT stay broken!
    assert c_rows[2]["quantum_chaos_r"] > 0.49 and c_rows[2]["arx_4r"]["max_2adic_quotient"] == 0
    assert c_rows[2]["arx_4r"]["max_ddt"] == 256 and c_rows[2]["arx_4r"]["max_lat"] == 128
    # At c=7: full cryptographic diffusion sets in (4r max_ddt <= 24, max_lat <= 60, ANF deg 7..7)
    assert c_rows[7]["arx_4r"]["max_ddt"] <= 24 and c_rows[7]["arx_4r"]["max_lat"] <= 60
    assert c_rows[7]["arx_4r"]["anf_min_deg"] == 7
    # At bridge b=7 (swap 0<->7): Quantum Chaos jumps to GOE (<r> > 0.50), quotient breaks (7 -> 0), yet DDT/LAT stay weak!
    assert b_rows[6]["quantum_chaos_r"] > 0.50 and b_rows[6]["arx_4r"]["max_2adic_quotient"] == 0
    assert all(r["arx_4r"]["max_2adic_quotient"] == 7 for r in b_rows[:6])
    assert b_rows[6]["arx_4r"]["max_ddt"] >= 64 and b_rows[6]["arx_4r"]["max_lat"] >= 80

    dt = time.perf_counter() - t0
    print(f"  [Completed in {dt:.2f}s | Exact 256-input DDT/LAT/ANF + n=8 6-seed GOE <r>]")
    print("  [1A Carry Depth c=0..7 (3-Rot + ADD_c)]:")
    for row in c_rows:
        c4, c8 = row["arx_4r"], row["arx_8r"]
        print(
            f"    c={row['param']}: <r>={row['quantum_chaos_r']:.4f} | "
            f"4r[DDT={c4['max_ddt']:>3}, LAT={c4['max_lat']:>3}, deg={c4['anf_min_deg']}..{c4['anf_max_deg']}, q={c4['max_2adic_quotient']}] | "
            f"8r[DDT={c8['max_ddt']:>3}, LAT={c8['max_lat']:>3}]"
        )
    print("  [1B Rotation Window k=1..8 (1-Rot_k + Full ADD)]:")
    for row in grouped["rot_k"]:
        c4, c8 = row["arx_4r"], row["arx_8r"]
        print(
            f"    k={row['param']}: <r>={row['quantum_chaos_r']:.4f} | "
            f"4r[DDT={c4['max_ddt']:>3}, LAT={c4['max_lat']:>3}, deg={c4['anf_min_deg']}..{c4['anf_max_deg']}, q={c4['max_2adic_quotient']}] | "
            f"8r[DDT={c8['max_ddt']:>3}, LAT={c8['max_lat']:>3}]"
        )
    print("  [1C Single-Bit Bridge swap(0 <-> b), b=1..7]:")
    for row in b_rows:
        c4, c8 = row["arx_4r"], row["arx_8r"]
        print(
            f"    b={row['param']}: <r>={row['quantum_chaos_r']:.4f} | "
            f"4r[DDT={c4['max_ddt']:>3}, LAT={c4['max_lat']:>3}, deg={c4['anf_min_deg']}..{c4['anf_max_deg']}, q={c4['max_2adic_quotient']}] | "
            f"8r[DDT={c8['max_ddt']:>3}, LAT={c8['max_lat']:>3}]"
        )

    return {
        "runtime_seconds": round(dt, 3),
        "n_bits": 8,
        "states": 256,
        "carry_depth_audit": grouped["carry_c"],
        "rot_window_audit": grouped["rot_k"],
        "single_bit_bridge_audit": grouped["bridge_b"],
    }


# =============================================================================
# Module 2: Connected Spectral Form Factor K_c(t/t_H) (n = 7, 240 Realizations)
# =============================================================================
def run_module_2() -> dict[str, Any]:
    print("\n=== MODULE 2: CONNECTED QUANTUM SPECTRAL FORM FACTOR K_c(t/t_H) (n=7, 240 REALIZATIONS) ===")
    t0 = time.perf_counter()

    c_sff_src = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

static uint64_t rng_s = 314159265ULL;
static inline double urand(void) {
    uint64_t x = rng_s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; rng_s = x;
    return (double)(x >> 11) * (1.0 / 9007199254740992.0);
}
static int cmp_dbl(const void* a, const void* b) {
    double da = *(const double*)a, db = *(const double*)b;
    return (da > db) - (da < db);
}
static void hh_tqli(int n, double* mat, double* d, double* e) {
    for (int i = n - 1; i > 0; i--) {
        int l = i - 1; double h = 0.0, scale = 0.0;
        if (l > 0) {
            for (int k = 0; k <= l; k++) scale += fabs(mat[i * n + k]);
            if (scale == 0.0) e[i] = mat[i * n + l];
            else {
                for (int k = 0; k <= l; k++) { mat[i * n + k] /= scale; h += mat[i * n + k] * mat[i * n + k]; }
                double f = mat[i * n + l], g = (f >= 0.0) ? -sqrt(h) : sqrt(h);
                e[i] = scale * g; h -= f * g; mat[i * n + l] = f - g; f = 0.0;
                for (int j = 0; j <= l; j++) {
                    double gj = 0.0;
                    for (int k = 0; k <= j; k++) gj += mat[j * n + k] * mat[i * n + k];
                    for (int k = j + 1; k <= l; k++) gj += mat[k * n + j] * mat[i * n + k];
                    e[j] = gj / h; f += e[j] * mat[i * n + j];
                }
                double hh = f / (h + h);
                for (int j = 0; j <= l; j++) {
                    f = mat[i * n + j]; double g = e[j] - hh * f; e[j] = g;
                    for (int k = 0; k <= j; k++) mat[j * n + k] -= f * e[k] + g * mat[i * n + k];
                }
            }
        } else e[i] = mat[i * n + l];
        d[i] = h;
    }
    e[0] = 0.0;
    for (int i = 0; i < n; i++) d[i] = mat[i * n + i];
    for (int i = 0; i < n - 1; i++) e[i] = e[i + 1];
    e[n - 1] = 0.0;
    for (int l = 0; l < n; l++) {
        for (;;) {
            int m = l;
            while (m < n - 1 && fabs(e[m]) > 1e-13 * (fabs(d[m]) + fabs(d[m + 1]))) m++;
            if (m == l) break;
            double g = (d[l + 1] - d[l]) / (2.0 * e[l]), r = hypot(g, 1.0);
            g = d[m] - d[l] + e[l] / (g + copysign(r, g));
            double s = 1.0, c = 1.0, p = 0.0; int br = 0;
            for (int i = m - 1; i >= l; i--) {
                double f = s * e[i], b = c * e[i]; r = hypot(f, g); e[i + 1] = r;
                if (r == 0.0) { d[i + 1] -= p; e[m] = 0.0; br = 1; break; }
                s = f / r; c = g / r; g = d[i + 1] - p; r = (d[i] - g) * s + 2.0 * c * b;
                p = s * r; d[i + 1] = g + p; g = c * r - b;
            }
            if (!br) { d[l] -= p; e[l] = g; e[m] = 0.0; }
        }
    }
    qsort(d, n, sizeof(double), cmp_dbl);
}

static inline int ror7(int x, int s) { return ((x >> s) | ((x << (7 - s)) & 127)) & 127; }
static inline int ror_k5(int x, int s) {
    int lo = x & 31, hi = x & (~31);
    s %= 5;
    return hi | (s == 0 ? lo : (((lo >> s) | ((lo << (5 - s)) & 31)) & 31));
}
static int add_c7(int x, int k, int c) {
    int out = 0, cy = 0;
    for (int i = 0; i < 7; i++) {
        int xi = (x >> i) & 1, ki = (k >> i) & 1;
        out |= (xi ^ ki ^ cy) << i;
        cy = (i < c) ? ((xi & ki) | (xi & cy) | (ki & cy)) : 0;
    }
    return out;
}
static int sw0b(int x, int b) {
    int b0 = x & 1, bb = (x >> b) & 1;
    return x ^ ((b0 ^ bb) * (1 | (1 << b)));
}

int main(void) {
    const int N = 128, NR = 240;
    int s0[128];
    for (int x = 0; x < 128; x++) s0[x] = x ^ ror7(x, 1) ^ ror7(x, 2);

    const char* names[5] = {
        "1. c=0 (Integrable F2)",
        "2. k=5 (Sub-Critical Rot)",
        "3. c=2 (Chaotic-but-Broken)",
        "4. swap(0<->6) Bridge",
        "5. Full ARX (c=6, 3-Rot)"
    };
    int perms[5][4][128];
    for (int x = 0; x < 128; x++) {
        // 0: c=0
        perms[0][0][x] = add_c7(x, 1, 0); perms[0][1][x] = s0[add_c7(x, 29, 0)];
        perms[0][2][x] = s0[add_c7(x, 73, 0)] ^ 45; perms[0][3][x] = s0[x];
        // 1: k=5 sub-critical rotation window
        int r1 = ror_k5((x + 29) & 127, 1) ^ 13;
        int r2 = ror_k5((x + 73) & 127, 2) ^ 45;
        perms[1][0][x] = (x + 1) & 127; perms[1][1][x] = r1;
        perms[1][2][x] = r2; perms[1][3][x] = ((ror_k5(x, 1) ^ 19) + 7) & 127;
        // 2: c=2
        perms[2][0][x] = add_c7(x, 1, 2); perms[2][1][x] = s0[add_c7(x, 29, 2)];
        perms[2][2][x] = s0[add_c7(x, 73, 2)] ^ 45; perms[2][3][x] = s0[x];
        // 3: swap(0<->6)
        perms[3][0][x] = (x + 1) & 127; perms[3][1][x] = sw0b((x + 29) & 127, 6) ^ 13;
        perms[3][2][x] = sw0b((x + 73) & 127, 6) ^ 45; perms[3][3][x] = ((sw0b(x, 6) ^ 19) + 7) & 127;
        // 4: Full ARX
        perms[4][0][x] = (x + 1) & 127; perms[4][1][x] = s0[(x + 29) & 127];
        perms[4][2][x] = s0[(x + 73) & 127] ^ 45; perms[4][3][x] = s0[x];
    }

    const int NT = 10;
    double taus[10] = {0.04, 0.08, 0.15, 0.25, 0.35, 0.50, 0.75, 1.00, 1.50, 2.00};
    double goe_th[10];
    for (int ti = 0; ti < NT; ti++) {
        double t = taus[ti];
        goe_th[ti] = (t <= 1.0) ? (2.0 * t - t * log(1.0 + 2.0 * t)) : (2.0 - t * log((2.0 * t + 1.0) / (2.0 * t - 1.0)));
    }

    double mat[128 * 128], d[128], e[128];
    printf("{\n  \"realizations\": %d,\n  \"taus\": [", NR);
    for (int ti = 0; ti < NT; ti++) printf("%.2f%s", taus[ti], ti + 1 < NT ? "," : "");
    printf("],\n  \"goe_theory\": [");
    for (int ti = 0; ti < NT; ti++) printf("%.5f%s", goe_th[ti], ti + 1 < NT ? "," : "");
    printf("],\n  \"regimes\": [\n");

    const int LO = 16, HI = 112, M = HI - LO;
    for (int m = 0; m < 5; m++) {
        double sum_re[10] = {0}, sum_im[10] = {0}, sum_sq[10] = {0};
        for (int r = 0; r < NR; r++) {
            double ws[4];
            for (int k = 0; k < 4; k++) ws[k] = 0.8 + 0.7 * urand();
            memset(mat, 0, sizeof(mat));
            for (int k = 0; k < 4; k++) for (int x = 0; x < N; x++) {
                int y = perms[m][k][x];
                mat[x * N + y] += ws[k]; mat[y * N + x] += ws[k];
            }
            hh_tqli(N, mat, d, e);
            double span = d[HI - 1] - d[LO];
            for (int ti = 0; ti < NT; ti++) {
                double omega = 2.0 * M_PI * taus[ti];
                double re = 0.0, im = 0.0;
                for (int i = 0; i < M; i++) {
                    double u = (d[LO + i] - d[LO]) / span * (double)(M - 1);
                    double ang = omega * u;
                    re += cos(ang); im -= sin(ang);
                }
                sum_re[ti] += re; sum_im[ti] += im; sum_sq[ti] += re * re + im * im;
            }
        }
        double kc[10], rmse_acc = 0.0;
        for (int ti = 0; ti < NT; ti++) {
            double mr = sum_re[ti] / NR, mi = sum_im[ti] / NR;
            kc[ti] = (sum_sq[ti] / NR - (mr * mr + mi * mi)) / (double)M;
            if (taus[ti] <= 1.001) {
                double diff = kc[ti] - goe_th[ti];
                rmse_acc += diff * diff;
            }
        }
        double rmse = sqrt(rmse_acc / 8.0);
        printf("    {\"regime\": \"%s\", \"goe_ramp_rmse\": %.4f, \"kc\": [", names[m], rmse);
        for (int ti = 0; ti < NT; ti++) printf("%.4f%s", kc[ti], ti + 1 < NT ? "," : "");
        printf("]}%s\n", m + 1 < 5 ? "," : "");
    }
    printf("  ]\n}\n");
    return 0;
}
"""
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "m2_sff.c")
        exe = os.path.join(td, "m2_sff")
        with open(src, "w", encoding="utf-8") as fh:
            fh.write(c_sff_src)
        subprocess.run(["gcc", "-O3", "-march=native", src, "-o", exe, "-lm"], check=True)
        proc = subprocess.run([exe], capture_output=True, text=True, check=True)

    res = json.loads(proc.stdout)
    regs = res["regimes"]
    # Verify integrable vs universal RMT dip-ramp-plateau assertions
    assert regs[0]["kc"][1] > 0.75 and regs[0]["goe_ramp_rmse"] > 0.35
    assert regs[1]["goe_ramp_rmse"] > 0.14
    for idx in (2, 3, 4):
        assert regs[idx]["kc"][1] < 0.30, f"Expected correlation hole dip for {regs[idx]['regime']}"
        assert regs[idx]["kc"][8] > 0.75, f"Expected plateau at t=1.50 for {regs[idx]['regime']}"
        assert regs[idx]["goe_ramp_rmse"] < 0.14, f"Expected GOE ramp match for {regs[idx]['regime']}"

    dt = time.perf_counter() - t0
    print(f"  [Completed 5 regimes x 240 realizations in {dt:.2f}s | RMSE vs GOE ramp t in [0.04..1.00]]")
    hdr = " | ".join(f"t={t:4.2f}" for t in res["taus"])
    print(f"  {'Regime':<28} | RMSE   | {hdr}")
    for r in regs:
        vals = " | ".join(f"{v:6.3f}" for v in r["kc"])
        print(f"  {r['regime']:<28} | {r['goe_ramp_rmse']:6.4f} | {vals}")
    gvals = " | ".join(f"{v:6.3f}" for v in res["goe_theory"])
    print(f"  {'GOE Exact RMT Theory':<28} | 0.0000 | {gvals}")
    res["runtime_seconds"] = round(dt, 3)
    return res


# =============================================================================
# Module 3: 1,200,000-Program C99 AlphaEvolve Carry-Free Bitwise Engine
# =============================================================================
def _xorshift32_py(state: int) -> tuple[int, int]:
    x = state & M64
    x = (x ^ (x << 13)) & M64
    x = (x ^ (x >> 7)) & M64
    x = (x ^ (x << 17)) & M64
    return (x >> 16) & M32, x


def _eval_ir_py(ir: list[list[Any]], x: int, y: int) -> int:
    regs = [x, y]
    for op, a, b in ir:
        va = regs[a]
        if op == "&":
            v = va & regs[b]
        elif op == "|":
            v = va | regs[b]
        elif op == "^":
            v = va ^ regs[b]
        elif op == "<<":
            v = (va << b) & M32
        elif op == ">>":
            v = va >> b
        else:
            v = (~va) & M32
        regs.append(v)
    return regs[-1]


def _ir_to_symbolic(ir: list[list[Any]]) -> str:
    names = ["x", "y"]
    lines = []
    for idx, (op, a, b) in enumerate(ir):
        rn = f"r{idx + 2}"
        sa = names[a]
        if op == "~":
            expr = f"(~{sa})"
        elif op in ("<<", ">>"):
            expr = f"({sa} {op} {b})"
        else:
            expr = f"({sa} {op} {names[b]})"
        names.append(rn)
        lines.append(f"{rn}={expr}")
    return "; ".join(lines)


def run_module_3() -> dict[str, Any]:
    print("\n=== MODULE 3: 1,200,000-PROGRAM C99 ALPHAEVOLVE BITWISE CARRY-LOOKAHEAD LAB ===")
    c_ae_src = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static uint64_t rng_s = 202615ULL;
static inline uint32_t xorshift32(void) {
    uint64_t x = rng_s;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_s = x;
    return (uint32_t)(x >> 16);
}
static inline uint32_t ror32(uint32_t x, int s) { return (x >> s) | (x << (32 - s)); }
static inline uint32_t s0_big(uint32_t x) { return ror32(x, 2) ^ ror32(x, 13) ^ ror32(x, 22); }

typedef struct { uint8_t op, a, b; } Inst;
#define MAX_P 26
#define MAX_ARCH 20
#define NTR 128

static uint32_t TX[NTR], TY[NTR], TC[NTR];
static int arch_ok[MAX_ARCH + 1];
static double arch_hd[MAX_ARCH + 1];
static Inst arch_prog[MAX_ARCH + 1][MAX_P];

static const char* OP_NAMES[6] = {"&", "|", "^", "<<", ">>", "~"};

static int eval_and_prune(const Inst* prog, int len, Inst* out_p, double* out_hd) {
    uint32_t regs[MAX_P + 2];
    int errs[MAX_P + 2];
    memset(errs, 0, sizeof(int) * (len + 2));
    for (int t = 0; t < NTR; t++) {
        regs[0] = TX[t]; regs[1] = TY[t];
        uint32_t tc = TC[t];
        for (int i = 0; i < len; i++) {
            uint32_t va = regs[prog[i].a];
            uint32_t v;
            switch (prog[i].op) {
                case 0: v = va & regs[prog[i].b]; break;
                case 1: v = va | regs[prog[i].b]; break;
                case 2: v = va ^ regs[prog[i].b]; break;
                case 3: v = va << prog[i].b; break;
                case 4: v = va >> prog[i].b; break;
                default: v = ~va; break;
            }
            regs[2 + i] = v;
            errs[2 + i] += __builtin_popcount(v ^ tc);
        }
    }
    int best_k = 2;
    for (int k = 3; k < len + 2; k++) if (errs[k] < errs[best_k]) best_k = k;
    *out_hd = (double)errs[best_k] / (double)NTR;

    uint8_t used[MAX_P + 2] = {0};
    used[best_k] = 1;
    for (int i = len - 1; i >= 0; i--) {
        if (used[2 + i]) {
            used[prog[i].a] = 1;
            if (prog[i].op < 3) used[prog[i].b] = 1;
        }
    }
    int remap[MAX_P + 2];
    remap[0] = 0; remap[1] = 1;
    int nlen = 0;
    for (int i = 0; i < len; i++) {
        if (used[2 + i]) {
            Inst ins = prog[i];
            ins.a = (uint8_t)remap[ins.a];
            if (ins.op < 3) ins.b = (uint8_t)remap[ins.b];
            remap[2 + i] = 2 + nlen;
            out_p[nlen++] = ins;
        }
    }
    return nlen;
}

static const uint8_t SHIFTS[5] = {1, 2, 3, 4, 8};
static inline Inst rand_op(int nreg) {
    Inst ins;
    uint32_t r = xorshift32();
    uint32_t m = r % 20;
    ins.op = (m < 5) ? 0 : (m < 10) ? 1 : (m < 14) ? 2 : (m < 19) ? 3 : (m == 19 ? 4 : 5);
    ins.a = (uint8_t)((r >> 8) % nreg);
    ins.b = (ins.op >= 3) ? SHIFTS[(r >> 16) % 5] : (uint8_t)((r >> 16) % nreg);
    return ins;
}

static int total_evals = 0;
static double best_ever = 999.0;
typedef struct { int evals; int ops; double train_hd; } Milestone;
static Milestone miles[64];
static int n_miles = 0;

static void consider(const Inst* p, int len) {
    if (len <= 0 || len > MAX_P) return;
    Inst pp[MAX_P]; double hd = 99.0;
    int ao = eval_and_prune(p, len, pp, &hd);
    total_evals++;
    if (ao >= 1 && ao <= MAX_ARCH) {
        if (!arch_ok[ao] || hd < arch_hd[ao]) {
            arch_ok[ao] = 1; arch_hd[ao] = hd;
            memcpy(arch_prog[ao], pp, sizeof(Inst) * ao);
            if (hd < best_ever - 0.12 && n_miles < 64) {
                best_ever = hd;
                miles[n_miles++] = (Milestone){total_evals, ao, hd};
            }
        }
    }
}

static void eval_unseen_50k(const Inst* prog, int len, double* out_hc, double* out_hs0) {
    const int NTE = 50000;
    rng_s = 9999991ULL; // Completely separate test seed!
    uint64_t hc = 0, hs0 = 0;
    uint32_t regs[MAX_P + 2];
    for (int t = 0; t < NTE; t++) {
        uint32_t x = xorshift32(), y = xorshift32();
        uint32_t pr = 0;
        if (len > 0) {
            regs[0] = x; regs[1] = y;
            for (int i = 0; i < len; i++) {
                Inst ins = prog[i];
                uint32_t va = regs[ins.a];
                uint32_t v = (ins.op == 0) ? (va & regs[ins.b]) :
                             (ins.op == 1) ? (va | regs[ins.b]) :
                             (ins.op == 2) ? (va ^ regs[ins.b]) :
                             (ins.op == 3) ? (va << ins.b) :
                             (ins.op == 4) ? (va >> ins.b) : (~va);
                regs[2 + i] = v;
            }
            pr = regs[2 + len - 1];
        }
        hc += __builtin_popcount(pr ^ ((x + y) ^ x ^ y));
        hs0 += __builtin_popcount(s0_big(pr) ^ s0_big(x + y) ^ s0_big(x) ^ s0_big(y));
    }
    *out_hc = (double)hc / (double)NTE;
    *out_hs0 = (double)hs0 / (double)NTE;
}

static void print_ir_json(const Inst* p, int len) {
    printf("[");
    for (int i = 0; i < len; i++) {
        printf("[\"%s\",%u,%u]%s", OP_NAMES[p[i].op], p[i].a, p[i].b, i + 1 < len ? "," : "");
    }
    printf("]");
}

int main(void) {
    for (int i = 0; i < NTR; i++) {
        TX[i] = xorshift32(); TY[i] = xorshift32();
        TC[i] = (TX[i] + TY[i]) ^ TX[i] ^ TY[i];
    }
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);

    for (int s = 0; s < 500; s++) {
        int l = 2 + (xorshift32() % 5);
        Inst p[MAX_P];
        for (int i = 0; i < l; i++) p[i] = rand_op(2 + i);
        consider(p, l);
    }

    const int N_STEPS = 1199500;
    for (int step = 0; step < N_STEPS; step++) {
        int pks[MAX_ARCH + 1], np = 0;
        double bsf = 999.0;
        for (int k = 1; k <= MAX_ARCH; k++) {
            if (arch_ok[k] && arch_hd[k] < bsf - 1e-9) { bsf = arch_hd[k]; pks[np++] = k; }
        }
        uint32_t r = xorshift32();
        int k1 = (r % 100 < 50) ? pks[np - 1] : pks[(r >> 8) % np];
        Inst child[MAX_P];
        int clen = k1;
        memcpy(child, arch_prog[k1], sizeof(Inst) * clen);
        int mode = (r >> 16) % 100;
        if (mode < 45) {
            int nadd = 1 + (xorshift32() % 3);
            for (int a = 0; a < nadd && clen < MAX_P; a++) {
                Inst ins = rand_op(2 + clen);
                if (xorshift32() % 2 == 0 && clen > 0) ins.a = (uint8_t)(2 + clen - 1);
                child[clen++] = ins;
            }
        } else if (mode < 75 && np >= 2) {
            int k2 = pks[xorshift32() % np];
            int off = clen;
            for (int i = 0; i < k2 && clen < MAX_P - 2; i++) {
                Inst ins = arch_prog[k2][i];
                if (ins.a >= 2) ins.a = (uint8_t)(ins.a + off);
                if (ins.op < 3 && ins.b >= 2) ins.b = (uint8_t)(ins.b + off);
                child[clen++] = ins;
            }
            int nadd = 1 + (xorshift32() % 2);
            for (int a = 0; a < nadd && clen < MAX_P; a++) child[clen++] = rand_op(2 + clen);
        } else if (mode < 95) {
            int nm = 1 + (xorshift32() % 2);
            for (int m = 0; m < nm; m++) {
                int idx = xorshift32() % clen;
                child[idx] = rand_op(2 + idx);
            }
            if (xorshift32() % 2 == 0 && clen < MAX_P) child[clen++] = rand_op(2 + clen);
        } else {
            clen = 3 + (xorshift32() % 6);
            for (int i = 0; i < clen; i++) child[i] = rand_op(2 + i);
        }
        consider(child, clen);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);

    // Exact Human Baselines on the SAME 50,000 unseen test pairs
    const Inst h_ord1[2] = {{0,0,1}, {3,2,1}};
    const Inst h_ord2[6] = {{0,0,1}, {3,2,1}, {2,0,1}, {0,4,3}, {1,2,5}, {3,6,1}}; // ((x&y) | ((x^y) & ((x&y)<<1))) << 1
    // Kogge-Stone 4-bit: g=x&y(2), p=x^y(3), g_sh=g<<1(4), t1=p&g_sh(5), g1=g|t1(6), p_sh=p<<1(7), p1=p&p_sh(8), g1_sh=g1<<2(9), t2=p1&g1_sh(10), g2=g1|t2(11), out=g2<<1(12)
    const Inst h_ks4[11] = {{0,0,1}, {2,0,1}, {3,2,1}, {0,3,4}, {1,2,5}, {3,3,1}, {0,3,7}, {3,6,2}, {0,8,9}, {1,6,10}, {3,11,1}};

    printf("{\n  \"evals\": %d,\n  \"search_seconds\": %.3f,\n  \"milestones\": [", total_evals, dt);
    for (int i = 0; i < n_miles; i++) {
        printf("{\"evals\":%d,\"ops\":%d,\"train_hd\":%.4f}%s",
               miles[i].evals, miles[i].ops, miles[i].train_hd, i + 1 < n_miles ? "," : "");
    }
    printf("],\n  \"human_baselines\": [\n");
    double hc, hs0;
    eval_unseen_50k(NULL, 0, &hc, &hs0);
    printf("    {\"label\":\"Human Order-0 (pure F2 linear)\",\"ops\":0,\"test_carry_hd\":%.4f,\"test_carry_acc_pct\":%.2f,\"test_s0_comm_hd\":%.4f,\"test_s0_comm_acc_pct\":%.2f},\n",
           hc, (1.0 - hc/32.0)*100.0, hs0, (1.0 - hs0/32.0)*100.0);
    eval_unseen_50k(h_ord1, 2, &hc, &hs0);
    printf("    {\"label\":\"Human Order-1 ((x & y) << 1)\",\"ops\":2,\"test_carry_hd\":%.4f,\"test_carry_acc_pct\":%.2f,\"test_s0_comm_hd\":%.4f,\"test_s0_comm_acc_pct\":%.2f},\n",
           hc, (1.0 - hc/32.0)*100.0, hs0, (1.0 - hs0/32.0)*100.0);
    eval_unseen_50k(h_ord2, 6, &hc, &hs0);
    printf("    {\"label\":\"Human Order-2 (Lipmaa-Moriai 2010)\",\"ops\":6,\"test_carry_hd\":%.4f,\"test_carry_acc_pct\":%.2f,\"test_s0_comm_hd\":%.4f,\"test_s0_comm_acc_pct\":%.2f},\n",
           hc, (1.0 - hc/32.0)*100.0, hs0, (1.0 - hs0/32.0)*100.0);
    eval_unseen_50k(h_ks4, 11, &hc, &hs0);
    printf("    {\"label\":\"Human Kogge-Stone 4-bit Prefix\",\"ops\":11,\"test_carry_hd\":%.4f,\"test_carry_acc_pct\":%.2f,\"test_s0_comm_hd\":%.4f,\"test_s0_comm_acc_pct\":%.2f}\n",
           hc, (1.0 - hc/32.0)*100.0, hs0, (1.0 - hs0/32.0)*100.0);
    printf("  ],\n  \"evolved_pareto\": [\n");

    int pks[MAX_ARCH + 1], np = 0;
    double bsf = 999.0;
    for (int k = 1; k <= MAX_ARCH; k++) {
        if (arch_ok[k] && arch_hd[k] < bsf - 1e-9) { bsf = arch_hd[k]; pks[np++] = k; }
    }
    for (int idx = 0; idx < np; idx++) {
        int k = pks[idx];
        eval_unseen_50k(arch_prog[k], k, &hc, &hs0);
        printf("    {\"ops\":%d,\"train_carry_hd\":%.4f,\"test_carry_hd\":%.4f,\"test_carry_acc_pct\":%.2f,\"test_s0_comm_hd\":%.4f,\"test_s0_comm_acc_pct\":%.2f,\"ir\":",
               k, arch_hd[k], hc, (1.0 - hc/32.0)*100.0, hs0, (1.0 - hs0/32.0)*100.0);
        print_ir_json(arch_prog[k], k);
        printf("}%s\n", idx + 1 < np ? "," : "");
    }
    printf("  ]\n}\n");
    return 0;
}
"""
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "m3_ae.c")
        exe = os.path.join(td, "m3_ae")
        with open(src, "w", encoding="utf-8") as fh:
            fh.write(c_ae_src)
        subprocess.run(["gcc", "-O3", "-march=native", src, "-o", exe], check=True)
        proc = subprocess.run([exe], capture_output=True, text=True, check=True)

    res = json.loads(proc.stdout)
    for row in res["evolved_pareto"]:
        row["formula"] = _ir_to_symbolic(row["ir"])

    # Independent pure-Python verification of best evolved circuit on the EXACT 50,000 C xorshift32 test pairs!
    best = min(res["evolved_pareto"], key=lambda d: d["test_s0_comm_hd"])
    st = 9999991
    hc_py = hs0_py = 0
    for _ in range(50000):
        x, st = _xorshift32_py(st)
        y, st = _xorshift32_py(st)
        pr = _eval_ir_py(best["ir"], x, y)
        hc_py += (pr ^ ((x + y) & M32) ^ x ^ y).bit_count()
        hs0_py += (s0_big(pr) ^ s0_big((x + y) & M32) ^ s0_big(x) ^ s0_big(y)).bit_count()
    py_c = round(hc_py / 50000.0, 4)
    py_s0 = round(hs0_py / 50000.0, 4)
    assert abs(py_c - best["test_carry_hd"]) < 1e-4
    assert abs(py_s0 - best["test_s0_comm_hd"]) < 1e-4
    assert best["test_carry_hd"] < 0.55 and best["test_s0_comm_hd"] < 1.60

    print(f"  [Evolved {res['evals']:,} candidate bitwise programs in {res['search_seconds']:.2f}s | 50,000 unseen test pairs]")
    print(f"  [C-vs-Python exact 50,000-pair cross-check] Carry={py_c:.4f}, Sigma0={py_s0:.4f} (EXACT match!)")
    for hb in res["human_baselines"]:
        print(
            f"    {hb['label']:<42}: Carry={hb['test_carry_hd']:6.4f} ({hb['test_carry_acc_pct']:5.2f}%) | "
            f"Sigma0={hb['test_s0_comm_hd']:6.4f} ({hb['test_s0_comm_acc_pct']:5.2f}%)"
        )
    for row in res["evolved_pareto"]:
        print(
            f"    Evolved ops={row['ops']:>2}: Carry={row['test_carry_hd']:6.4f} ({row['test_carry_acc_pct']:5.2f}%) | "
            f"Sigma0={row['test_s0_comm_hd']:6.4f} ({row['test_s0_comm_acc_pct']:5.2f}%) | {row['formula']}"
        )

    res["unseen_test_pairs"] = 50000
    res["py_exact_crosscheck_best"] = {"carry_hd": py_c, "s0_comm_hd": py_s0}
    return res


# =============================================================================
# Module 4: Curriculum C-AlphaEvolve 6-Round Local-Collision Hunter (SHA-256 vs SHA-256X)
# =============================================================================
def run_module_4() -> dict[str, Any]:
    print("\n=== MODULE 4: CURRICULUM C-ALPHAEVOLVE 6-ROUND LOCAL-COLLISION HUNTER (SHA-256 vs SHA-256X) ===")
    t0 = time.perf_counter()

    c_lc_src = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static uint64_t rng_s = 20261599ULL;
static inline uint32_t xorshift32(void) {
    uint64_t x = rng_s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; rng_s = x;
    return (uint32_t)(x >> 16);
}
static inline uint32_t ror32(uint32_t x, int s) { return (x >> s) | (x << (32 - s)); }

// Official FIPS 180-4 SHA-256
static inline uint32_t s0(uint32_t x) { return ror32(x, 2) ^ ror32(x, 13) ^ ror32(x, 22); }
static inline uint32_t s1(uint32_t x) { return ror32(x, 6) ^ ror32(x, 11) ^ ror32(x, 25); }
static inline uint32_t ch(uint32_t e, uint32_t f, uint32_t g) { return (e & f) ^ ((~e) & g); }
static inline uint32_t maj(uint32_t a, uint32_t b, uint32_t c) { return (a & b) ^ (a & c) ^ (b & c); }

// Track 13 SHA-256X
static inline uint32_t s0x(uint32_t x) { return ror32(x, 2) ^ ror32(x, 8) ^ ror32(x, 15); }
static inline uint32_t s1x(uint32_t x) { return ror32(x, 5) ^ ror32(x, 10) ^ ror32(x, 19); }
static inline uint32_t g4x(uint32_t w, uint32_t x, uint32_t y, uint32_t z) {
    return w ^ (x & (y ^ z)) ^ ((w & z) & (x ^ y));
}

static const uint32_t IV[8] = {
    0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
    0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
};
static const uint32_t K[6] = {
    0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U
};

#define NTR 64
static uint32_t BW[NTR][6];
static uint32_t BST_NSA[NTR][6][8];
static uint32_t BST_X[NTR][6][8];

static void trace_cipher(const uint32_t w[6], int rounds, int is_x, uint32_t tr[6][8]) {
    uint32_t a=IV[0], b=IV[1], c=IV[2], d=IV[3], e=IV[4], f=IV[5], g=IV[6], h=IV[7];
    for (int r = 0; r < rounds; r++) {
        uint32_t t1, t2;
        if (is_x) {
            t1 = h + s1x(e) + g4x(e, f, g, d) + K[r] + w[r];
            t2 = s0x(a) + g4x(a, b, c, g);
        } else {
            t1 = h + s1(e) + ch(e, f, g) + K[r] + w[r];
            t2 = s0(a) + maj(a, b, c);
        }
        h=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
        tr[r][0]=a; tr[r][1]=b; tr[r][2]=c; tr[r][3]=d;
        tr[r][4]=e; tr[r][5]=f; tr[r][6]=g; tr[r][7]=h;
    }
}

static double score_curriculum(const uint32_t dw[6], int rounds, int is_x) {
    uint64_t tot = 0;
    uint32_t w2[6], tr2[6][8];
    uint32_t (*ref)[6][8] = is_x ? BST_X : BST_NSA;
    for (int t = 0; t < NTR; t++) {
        for (int r = 0; r < rounds; r++) w2[r] = BW[t][r] + dw[r];
        trace_cipher(w2, rounds, is_x, tr2);
        for (int r = 0; r < rounds - 1; r++) {
            tot += 2ULL * (__builtin_popcount(tr2[r][0] ^ ref[t][r][0]) + __builtin_popcount(tr2[r][4] ^ ref[t][r][4]));
        }
        for (int i = 0; i < 8; i++) tot += 3ULL * __builtin_popcount(tr2[rounds - 1][i] ^ ref[t][rounds - 1][i]);
    }
    return (double)tot / (double)NTR;
}

static void run_cipher_hunt(const char* cname, int is_x) {
    uint32_t best[6] = {0x80000000U, 0, 0, 0, 0, 0};
    printf("    \"%s\": {\n      \"stages\": [\n", cname);
    for (int R = 2; R <= 6; R++) {
        uint32_t pop[16][6]; double sc[16];
        for (int i = 0; i < 16; i++) {
            memcpy(pop[i], best, sizeof(best));
            if (i > 0) pop[i][R - 1] ^= (1U << (xorshift32() & 31));
            sc[i] = score_curriculum(pop[i], R, is_x);
        }
        const int STEPS = 50000;
        for (int step = 0; step < STEPS; step++) {
            int bi = 0; for (int i = 1; i < 16; i++) if (sc[i] < sc[bi]) bi = i;
            int pi = (xorshift32() % 100 < 65) ? bi : (xorshift32() & 15);
            uint32_t cand[6]; memcpy(cand, pop[pi], sizeof(cand));
            int mode = xorshift32() % 100;
            if (mode < 55) {
                int r = 1 + (xorshift32() % (R - 1));
                cand[r] ^= (1U << (xorshift32() & 31));
                if (xorshift32() % 3 == 0) cand[r] ^= (1U << (xorshift32() & 31));
            } else if (mode < 85) {
                int r = 1 + (xorshift32() % (R - 1));
                uint32_t d = 1U << (xorshift32() & 31);
                cand[r] = (xorshift32() & 1) ? (cand[r] + d) : (cand[r] - d);
            } else {
                int r = 1 + (xorshift32() % (R - 1));
                uint32_t bit = 1U << (xorshift32() & 31);
                uint32_t pat = is_x ? ((xorshift32() & 1) ? s0x(bit) : s1x(bit)) : ((xorshift32() & 1) ? s0(bit) : s1(bit));
                cand[r] = (xorshift32() & 1) ? (cand[r] - pat) : (cand[r] + pat);
            }
            double csc = score_curriculum(cand, R, is_x);
            int wi = 0; for (int i = 1; i < 16; i++) if (sc[i] > sc[wi]) wi = i;
            if (csc < sc[wi]) { memcpy(pop[wi], cand, sizeof(cand)); sc[wi] = csc; }
        }
        int bi = 0; for (int i = 1; i < 16; i++) if (sc[i] < sc[bi]) bi = i;
        memcpy(best, pop[bi], sizeof(best));

        // Evaluate on 20,000 completely unseen random 6-word blocks!
        const int NTE = 20000;
        uint64_t saved_rng = rng_s;
        rng_s = 8888888ULL;
        uint64_t hb_tot = 0, he_tot = 0;
        int min_hd = 256, hits_le16 = 0;
        for (int t = 0; t < NTE; t++) {
            uint32_t w0[6], wb[6], we[6], tr0[6][8], trb[6][8], tre[6][8];
            for (int r = 0; r < 6; r++) {
                w0[r] = xorshift32();
                wb[r] = w0[r] + (r == 0 ? 0x80000000U : 0U);
                we[r] = w0[r] + best[r];
            }
            trace_cipher(w0, R, is_x, tr0);
            trace_cipher(wb, R, is_x, trb);
            trace_cipher(we, R, is_x, tre);
            int hb = 0, he = 0;
            for (int i = 0; i < 8; i++) {
                hb += __builtin_popcount(tr0[R-1][i] ^ trb[R-1][i]);
                he += __builtin_popcount(tr0[R-1][i] ^ tre[R-1][i]);
            }
            hb_tot += hb; he_tot += he;
            if (he < min_hd) min_hd = he;
            if (he <= 16) hits_le16++;
        }
        rng_s = saved_rng;
        printf("        {\"rounds\":%d,\"baseline_hd\":%.2f,\"evolved_hd\":%.2f,\"delta_hd\":%.2f,\"min_hd\":%d,\"hits_le16\":%d,\"dw_r_hex\":\"0x%08x\"}%s\n",
               R, (double)hb_tot / NTE, (double)he_tot / NTE, (double)(hb_tot - he_tot) / NTE,
               min_hd, hits_le16, best[R - 1], R < 6 ? "," : "");
    }
    printf("      ],\n      \"final_dw_hex\": [");
    for (int r = 0; r < 6; r++) printf("\"0x%08x\"%s", best[r], r < 5 ? "," : "");
    printf("]\n    }");
}

int main(void) {
    for (int t = 0; t < NTR; t++) {
        for (int r = 0; r < 6; r++) BW[t][r] = xorshift32();
        trace_cipher(BW[t], 6, 0, BST_NSA[t]);
        trace_cipher(BW[t], 6, 1, BST_X[t]);
    }
    printf("{\n  \"evals_per_stage\": 50000,\n  \"unseen_blocks_per_stage\": 20000,\n  \"ciphers\": {\n");
    run_cipher_hunt("official_sha256", 0);
    printf(",\n");
    rng_s = 20261599ULL + 777ULL;
    run_cipher_hunt("sha256x", 1);
    printf("\n  }\n}\n");
    return 0;
}
"""
    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "m4_lc.c")
        exe = os.path.join(td, "m4_lc")
        with open(src, "w", encoding="utf-8") as fh:
            fh.write(c_lc_src)
        subprocess.run(["gcc", "-O3", "-march=native", src, "-o", exe], check=True)
        proc = subprocess.run([exe], capture_output=True, text=True, check=True)

    res = json.loads(proc.stdout)
    nsa_stages = res["ciphers"]["official_sha256"]["stages"]
    x_stages = res["ciphers"]["sha256x"]["stages"]

    # Independent pure-Python verification of BOTH ciphers across 500 unseen random blocks at R=6!
    dw_nsa = [int(h, 16) for h in res["ciphers"]["official_sha256"]["final_dw_hex"]]
    dw_x = [int(h, 16) for h in res["ciphers"]["sha256x"]["final_dw_hex"]]
    rng = random.Random(202655)
    py_nsa_hd = py_x_hd = 0
    n_py = 500
    for _ in range(n_py):
        w = [rng.getrandbits(32) for _ in range(6)]
        w_n = [(w[r] + dw_nsa[r]) & M32 for r in range(6)]
        w_x = [(w[r] + dw_x[r]) & M32 for r in range(6)]
        st0_n = compress_6r_nsa(w, 6)
        st1_n = compress_6r_nsa(w_n, 6)
        st0_x = compress_6r_sha256x(w, 6)
        st1_x = compress_6r_sha256x(w_x, 6)
        py_nsa_hd += sum((a ^ b).bit_count() for a, b in zip(st0_n, st1_n))
        py_x_hd += sum((a ^ b).bit_count() for a, b in zip(st0_x, st1_x))
    py_nsa_mean = round(py_nsa_hd / n_py, 2)
    py_x_mean = round(py_x_hd / n_py, 2)

    assert abs(py_nsa_mean - nsa_stages[-1]["evolved_hd"]) < 2.0
    assert abs(py_x_mean - x_stages[-1]["evolved_hd"]) < 2.0

    # Assert AI rediscovered significant local-collision suppression on Official SHA-256
    assert nsa_stages[0]["delta_hd"] >= 4.5  # R=2
    assert nsa_stages[2]["delta_hd"] >= 10.0  # R=4
    assert nsa_stages[4]["evolved_hd"] < nsa_stages[4]["baseline_hd"]

    # Quantify overlap between AI-discovered dW[1] and exact Sigma1(0x80000000) = 0x02100040
    s1_msb = s1_big(0x80000000)
    dw1_nsa = dw_nsa[1]
    overlap_low31 = ((dw1_nsa & 0x7FFFFFFF) ^ (s1_msb & 0x7FFFFFFF)).bit_count()
    overlap_neg_low31 = (((-dw1_nsa) & 0x7FFFFFFF) ^ (s1_msb & 0x7FFFFFFF)).bit_count()
    best_s1_dist = min(overlap_low31, overlap_neg_low31)

    dt = time.perf_counter() - t0
    print(f"  [Completed 500,000 curriculum evaluations in {dt:.2f}s | 20,000 unseen blocks/stage]")
    print(f"  [Official SHA-256] AI dW[1]=0x{dw1_nsa:08x} vs Sigma1(0x80000000)=0x{s1_msb:08x} (low-31 Hamming dist = {best_s1_dist})")
    print("  R | Official SHA-256 (base -> evolved, min) | Track-13 SHA-256X (base -> evolved, min)")
    for sn, sx in zip(nsa_stages, x_stages):
        print(
            f"  {sn['rounds']} | {sn['baseline_hd']:6.2f} -> {sn['evolved_hd']:6.2f} (delta=-{sn['delta_hd']:5.2f}, min={sn['min_hd']:2d}) | "
            f"{sx['baseline_hd']:6.2f} -> {sx['evolved_hd']:6.2f} (delta=-{sx['delta_hd']:5.2f}, min={sx['min_hd']:2d})"
        )
    print(f"  [Pure-Python 500-block R=6 Cross-Check] SHA-256={py_nsa_mean:.2f} bits | SHA-256X={py_x_mean:.2f} bits (verified!)")

    res["runtime_seconds"] = round(dt, 3)
    res["nsa_s1_msb_hex"] = f"0x{s1_msb:08x}"
    res["nsa_dw1_vs_s1_low31_dist"] = best_s1_dist
    res["py_crosscheck_500_r6"] = {"official_sha256": py_nsa_mean, "sha256x": py_x_mean}
    return res


def main() -> None:
    t0 = time.perf_counter()
    m1 = run_module_1()
    m2 = run_module_2()
    m3 = run_module_3()
    m4 = run_module_4()
    elapsed = round(time.perf_counter() - t0, 3)

    out = {
        "metadata": {
            "track": "Track 15: Chaos-Crypto Phase Separation & Million-Program C-AlphaEvolve Lab",
            "runtime_seconds": elapsed,
            "methodology": "Pure Python 3.12 + compiled C99 exact auditors & 1.7M total evolutionary evaluations",
        },
        "module_1_chaos_vs_crypto_audit": m1,
        "module_2_spectral_form_factor": m2,
        "module_3_c_alphaevolve_bitwise": m3,
        "module_4_local_collision_hunter": m4,
    }
    with open(OUT_JSON, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2, ensure_ascii=False)
    print(f"\n[DONE] Track 15 completed in {elapsed:.3f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()

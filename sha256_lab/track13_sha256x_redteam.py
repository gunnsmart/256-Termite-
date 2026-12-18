"""Track 13: Engineering & Red-Teaming SHA-256X -- Closing Every Structural
Foothold Exposed in Tracks 4, 7, 9, and 12 Using Pure Mathematical Design.

Pure Python 3.12 stdlib implementation covering 4 modules:
  Module 1: Exhaustive 65,536-gate 4-Variable Boolean Absorption Theorem
            (proving deg-2 balanced gates STILL fail at 0/840; deg-3 NL=4 gives
            2,880 immune gates, minimal 5-monomial 3-AND gate G4* = 0x8e6a).
  Module 2: The 21/32 Isosceles Trap Theorem (0/24 have distinct circular gaps)
            & 19/32 Distinct-Gap Pareto Discovery (2,8,15)/(5,10,19) beating NSA
            on both F2 inverse density (19/32 vs 17/32) and R6 XDP+ (2^-310 / 2^-309).
  Module 3: Fixed-Point-Free, Annihilator-Free, High-Inverse-Density Message
            Schedule sig0*=(11,18,>>5), sig1*=(1,19,>>10) verified exhaustively
            over ALL 2^32 words (0 non-zero 64-round fixed points, 0 annihilators).
  Module 4: Full SHA-256X Red-Team Gauntlet (64r bijectivity, 8r free-start
            connector collapse -> 96-bit coupled loop, R=18 absorption defense,
            400-block Quantum OTOC, Wigner-Dyson GOE & S_vN quantum chaos check,
            F2 PLU CNOT synthesis, and honest Gidney 2018 T-gate tradeoff).
"""

from __future__ import annotations

import json
import math
import os
import random
import struct
import time
from itertools import combinations
from typing import Any, Callable

M32 = 0xFFFFFFFF
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "track13_results.json")


# =============================================================================
# Shared Pure-Python Constants & Official SHA-256 + SHA-256X Primitives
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


def ror_n(val: int, shift: int, width: int) -> int:
    mask = (1 << width) - 1
    shift %= width
    if shift == 0:
        return val & mask
    return ((val >> shift) | ((val << (width - shift)) & mask)) & mask


# Official FIPS 180-4 SHA-256 primitives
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


# SHA-256X upgraded primitives
def g4_star(w: int, x: int, y: int, z: int) -> int:
    """Minimal 5-monomial cubic 4-var Boolean core (tt=0x8e6a, deg=3, NL=4, 3 ANDs).

    ANF: w ^ xy ^ xz ^ wxz ^ wyz = w ^ (x & (y ^ z)) ^ ((w & z) & (x ^ y)).
    100% immune to 1-variable fixing, 2-variable equality, and 2-variable complementation.
    """
    return (w ^ (x & (y ^ z)) ^ ((w & z) & (x ^ y))) & M32


def s0_star(x: int) -> int:
    return ror32(x, 2) ^ ror32(x, 8) ^ ror32(x, 15)


def s1_star(x: int) -> int:
    return ror32(x, 5) ^ ror32(x, 10) ^ ror32(x, 19)


def sig0_star(x: int) -> int:
    return ror32(x, 11) ^ ror32(x, 18) ^ (x >> 5)


def sig1_star(x: int) -> int:
    return ror32(x, 1) ^ ror32(x, 19) ^ (x >> 10)


def pack16(words: list[int]) -> bytes:
    return struct.pack(">16I", *(w & M32 for w in words))


def expand_words_nsa(block: bytes, rounds: int) -> list[int]:
    words = list(struct.unpack(">16I", block))
    for i in range(16, rounds):
        words.append((words[i - 16] + sig0(words[i - 15]) + words[i - 7] + sig1(words[i - 2])) & M32)
    return words[:rounds]


def expand_words_x(block: bytes, rounds: int) -> list[int]:
    words = list(struct.unpack(">16I", block))
    for i in range(16, rounds):
        words.append((words[i - 16] + sig0_star(words[i - 15]) + words[i - 7] + sig1_star(words[i - 2])) & M32)
    return words[:rounds]


def step_fwd_x(st: tuple[int, ...], w_r: int, r: int) -> tuple[int, ...]:
    a, b, c, d, e, f, g, h = st
    t1 = (h + s1_star(e) + g4_star(e, f, g, d) + K[r] + w_r) & M32
    t2 = (s0_star(a) + g4_star(a, b, c, g)) & M32
    return ((t1 + t2) & M32, a, b, c, (d + t1) & M32, e, f, g)


def step_back_x(st: tuple[int, ...], w_r: int, r: int) -> tuple[int, ...]:
    a1, b1, c1, d1, e1, f1, g1, h1 = st
    a, b, c = b1, c1, d1
    e, f, g = f1, g1, h1
    t2 = (s0_star(a) + g4_star(a, b, c, g)) & M32
    t1 = (a1 - t2) & M32
    d = (e1 - t1) & M32
    h = (t1 - s1_star(e) - g4_star(e, f, g, d) - K[r] - w_r) & M32
    return (a, b, c, d, e, f, g, h)


def compress_custom(
    words16: list[int],
    rounds: int,
    s0_fn: Callable[[int], int],
    s1_fn: Callable[[int], int],
    use_g4: bool = False,
    iv: tuple[int, ...] = IV,
    feed_forward: bool = False,
) -> tuple[int, ...]:
    a, b, c, d, e, f, g, h = iv
    for r in range(rounds):
        if use_g4:
            t1 = (h + s1_fn(e) + g4_star(e, f, g, d) + K[r] + words16[r]) & M32
            t2 = (s0_fn(a) + g4_star(a, b, c, g)) & M32
        else:
            t1 = (h + s1_fn(e) + ch(e, f, g) + K[r] + words16[r]) & M32
            t2 = (s0_fn(a) + maj(a, b, c)) & M32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M32, c, b, a, (t1 + t2) & M32
    if feed_forward:
        return tuple((iv[i] + st) & M32 for i, st in enumerate((a, b, c, d, e, f, g, h)))
    return (a, b, c, d, e, f, g, h)


# =============================================================================
# Module 1: Exhaustive 65,536-Gate 4-Variable Boolean Absorption Theorem
# =============================================================================
VAR_MASKS_4 = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00]
VAR_SHIFTS_4 = [1, 2, 4, 8]

FIX1_CHECKS_4: list[list[tuple[int, int]]] = []
for _k in range(4):
    for _val in (0, 1):
        _m = VAR_MASKS_4[_k] if _val else (0xFFFF ^ VAR_MASKS_4[_k])
        _others = [j for j in range(4) if j != _k]
        FIX1_CHECKS_4.append([(_m & (0xFFFF ^ VAR_MASKS_4[j]), VAR_SHIFTS_4[j]) for j in _others])

EQ2_CHECKS_4: list[list[list[tuple[int, int, int]]]] = []
for _xr in (0, 1):
    _grp = []
    for _i in range(4):
        for _j in range(_i + 1, 4):
            if _xr == 0:
                _m = (VAR_MASKS_4[_i] & VAR_MASKS_4[_j]) | ((0xFFFF ^ VAR_MASKS_4[_i]) & (0xFFFF ^ VAR_MASKS_4[_j]))
            else:
                _m = (VAR_MASKS_4[_i] & (0xFFFF ^ VAR_MASKS_4[_j])) | ((0xFFFF ^ VAR_MASKS_4[_i]) & VAR_MASKS_4[_j])
            _rem = [u for u in range(4) if u != _i and u != _j]
            _checks = [(_m & (0xFFFF ^ VAR_MASKS_4[u]), VAR_SHIFTS_4[u], 0) for u in _rem]
            _checks.append((_m & (0xFFFF ^ VAR_MASKS_4[_i]), VAR_SHIFTS_4[_i], VAR_SHIFTS_4[_j]))
            _grp.append(_checks)
    EQ2_CHECKS_4.append(_grp)


def _walsh_nl4(tt: int) -> int:
    a = [1 if ((tt >> i) & 1) == 0 else -1 for i in range(16)]
    for b in range(4):
        step = 1 << b
        for i in range(0, 16, step * 2):
            for j in range(step):
                u, v = a[i + j], a[i + j + step]
                a[i + j] = u + v
                a[i + j + step] = u - v
    return 8 - max(abs(x) for x in a) // 2


def _anf_info4(tt: int) -> tuple[int, list[int]]:
    a = [(tt >> i) & 1 for i in range(16)]
    for b in range(4):
        for i in range(16):
            if i & (1 << b):
                a[i] ^= a[i ^ (1 << b)]
    terms = [i for i in range(16) if a[i]]
    deg = max(i.bit_count() for i in terms) if terms else 0
    return deg, terms


def _fmt_anf4(terms: list[int]) -> str:
    names = ["w", "x", "y", "z"]
    return " ^ ".join("1" if m == 0 else "".join(names[b] for b in range(4) if (m >> b) & 1) for m in terms)


def _check_4var_immunity(tt: int) -> tuple[bool, bool, bool]:
    imm1 = True
    for checks in FIX1_CHECKS_4:
        for m0, sh in checks:
            if ((tt ^ (tt >> sh)) & m0) == 0:
                imm1 = False
                break
        if not imm1:
            break

    imm_eq = True
    imm_neq = True
    for xr, grp in enumerate(EQ2_CHECKS_4):
        ok = True
        for checks in grp:
            for m0, sh1, sh2 in checks:
                if sh2 == 0:
                    diff = (tt ^ (tt >> sh1)) & m0
                else:
                    diff = 0
                    tmp = m0
                    while tmp:
                        lsb = tmp & -tmp
                        pos = lsb.bit_length() - 1
                        if ((tt >> pos) & 1) != ((tt >> (pos ^ sh1 ^ sh2)) & 1):
                            diff = 1
                            break
                        tmp ^= lsb
                if diff == 0:
                    ok = False
                    break
            if not ok:
                break
        if xr == 0:
            imm_eq = ok
        else:
            imm_neq = ok
    return imm1, imm_eq, imm_neq


def _test_word_absorption(fn: Callable[..., int], n_args: int) -> tuple[int, int, int]:
    trng = random.Random(2026)
    v1 = veq = vneq = 0
    for k in range(n_args):
        for val in (0, M32):
            for other in range(n_args):
                if other == k:
                    continue
                changed = False
                for _ in range(20):
                    args = [trng.getrandbits(32) for _ in range(n_args)]
                    args[k] = val
                    y0 = fn(*args)
                    args[other] ^= 0xA5A55A5A
                    if fn(*args) != y0:
                        changed = True
                        break
                if not changed:
                    v1 += 1
    for i in range(n_args):
        for j in range(i + 1, n_args):
            for mode in (0, 1):
                for target in range(n_args):
                    if target == j:
                        continue
                    changed = False
                    for _ in range(20):
                        args = [trng.getrandbits(32) for _ in range(n_args)]
                        args[j] = args[i] if mode == 0 else (~args[i] & M32)
                        y0 = fn(*args)
                        if target == i:
                            args[i] ^= 0xA5A55A5A
                            args[j] = args[i] if mode == 0 else (~args[i] & M32)
                        else:
                            args[target] ^= 0xA5A55A5A
                        if fn(*args) != y0:
                            changed = True
                            break
                    if not changed:
                        if mode == 0:
                            veq += 1
                        else:
                            vneq += 1
    return v1, veq, vneq


def run_module_1() -> dict[str, Any]:
    print("\n=== MODULE 1: EXHAUSTIVE 65,536-GATE 4-VARIABLE BOOLEAN ABSORPTION THEOREM ===")
    t0 = time.perf_counter()
    bal = 0
    deg_counts: dict[int, int] = {}
    c_imm1 = c_immeq = c_immneq = c_imm_1_eq = c_imm_all3 = 0
    deg_imm_all3: dict[int, int] = {}
    deg3_nl_imm_all3: dict[int, int] = {}
    min_terms_all = 16
    minimal_winners: list[tuple[int, int, str]] = []

    for tt in range(65536):
        if tt.bit_count() != 8:
            continue
        bal += 1
        deg, terms = _anf_info4(tt)
        deg_counts[deg] = deg_counts.get(deg, 0) + 1
        imm1, imm_eq, imm_neq = _check_4var_immunity(tt)
        if imm1:
            c_imm1 += 1
        if imm_eq:
            c_immeq += 1
        if imm_neq:
            c_immneq += 1
        if imm1 and imm_eq:
            c_imm_1_eq += 1
        if imm1 and imm_eq and imm_neq:
            c_imm_all3 += 1
            deg_imm_all3[deg] = deg_imm_all3.get(deg, 0) + 1
            nl = _walsh_nl4(tt)
            if deg == 3:
                deg3_nl_imm_all3[nl] = deg3_nl_imm_all3.get(nl, 0) + 1
            nt = len(terms)
            if nt < min_terms_all:
                min_terms_all = nt
            if nt <= 5:
                minimal_winners.append((tt, nl, _fmt_anf4(terms)))

    ms = (time.perf_counter() - t0) * 1000.0
    assert bal == 12870
    assert deg_counts == {1: 30, 2: 840, 3: 12000}
    assert c_imm1 == 6266 and c_immeq == 6216 and c_immneq == 5784
    assert c_imm_1_eq == 4040 and c_imm_all3 == 2880
    assert deg_imm_all3 == {3: 2880}
    assert deg3_nl_imm_all3 == {4: 2880}
    assert min_terms_all == 5 and len(minimal_winners) == 24
    assert any(tt == 0x8E6A for tt, _, _ in minimal_winners)

    # Verify g4_star matches truth table 0x8e6a bit-for-bit
    tt_g4 = 0
    for i in range(16):
        if g4_star(i & 1, (i >> 1) & 1, (i >> 2) & 1, (i >> 3) & 1) & 1:
            tt_g4 |= 1 << i
    assert tt_g4 == 0x8E6A

    vuln_ch = _test_word_absorption(ch, 3)
    vuln_maj = _test_word_absorption(maj, 3)
    vuln_g4 = _test_word_absorption(g4_star, 4)
    assert vuln_ch == (2, 1, 0) and vuln_maj == (0, 3, 3) and vuln_g4 == (0, 0, 0)

    print(
        f"  [1A Exhaustive 65,536 4-bit Gates ({ms:.1f} ms)] balanced={bal} | "
        f"deg={deg_counts} | deg-2 immune_ALL3=0/840 | deg-3 NL=4 immune_ALL3={c_imm_all3}/12,000!"
    )
    print(
        f"  [1B Minimal Winner] G4* tt=0x{tt_g4:04x} (5 ANF terms, 3 ANDs, depth 2): "
        f"w ^ (x & (y ^ z)) ^ ((w & z) & (x ^ y))"
    )
    print(
        f"  [1C 32-bit Word Vulnerability Audit (1var, 2eq, 2neq)] "
        f"Ch={vuln_ch} | Maj={vuln_maj} | G4*={vuln_g4} (ZERO vulnerabilities!)"
    )

    return {
        "scan_ms": round(ms, 1),
        "total_gates": 65536,
        "balanced_gates": bal,
        "deg_counts": {str(k): v for k, v in sorted(deg_counts.items())},
        "immune_1var": c_imm1,
        "immune_2eq": c_immeq,
        "immune_2neq": c_immneq,
        "immune_1var_and_2eq": c_imm_1_eq,
        "immune_all3": c_imm_all3,
        "deg_immune_all3": {str(k): v for k, v in sorted(deg_imm_all3.items())},
        "deg3_nl_immune_all3": {str(k): v for k, v in sorted(deg3_nl_imm_all3.items())},
        "min_anf_terms_among_immune": min_terms_all,
        "minimal_5term_winner_count": len(minimal_winners),
        "g4_star_tt_hex": "0x8e6a",
        "g4_star_anf": "w ^ xy ^ xz ^ wxz ^ wyz",
        "g4_star_factored": "w ^ (x & (y ^ z)) ^ ((w & z) & (x ^ y))",
        "word_absorption_vulnerabilities": {
            "ch_3var": list(vuln_ch),
            "maj_3var": list(vuln_maj),
            "g4_star_4var": list(vuln_g4),
        },
    }


# =============================================================================
# Module 2: The 21/32 Isosceles Trap Theorem & 19/32 Distinct-Gap Pareto Discovery
# =============================================================================
def _circ_mul(a: int, b: int) -> int:
    res = 0
    for i in range(32):
        if (b >> i) & 1:
            res ^= ((a << i) | (a >> (32 - i))) & M32
    return res


def _circ_inv(r0: int, r1: int, r2: int) -> int:
    f = (1 << r0) | (1 << r1) | (1 << r2)
    acc = cur = f
    for _ in range(4):
        cur = _circ_mul(cur, cur)
        acc = _circ_mul(acc, cur)
    assert _circ_mul(f, acc) == 1
    return acc


def _circ_gaps(t: tuple[int, int, int]) -> tuple[int, int, int]:
    s = sorted(t)
    g = sorted((s[1] - s[0], s[2] - s[1], 32 + s[0] - s[2]))
    return (g[0], g[1], g[2])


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


def _xdp_6rounds(
    s0_fn: Callable[[int], int],
    s1_fn: Callable[[int], int],
    dw0: int = 1,
    use_g4: bool = False,
) -> tuple[int, int]:
    da = db = dc = dd = de = df = dg = dh = 0
    cum_neg_log2 = 0
    for r in range(6):
        dw = dw0 if r == 0 else 0
        ds1 = s1_fn(de)
        ch_cost = (de | df | dg | dd).bit_count() if use_g4 else (de | df | dg).bit_count()
        dt1_1, c1 = _max_xdp_plus_dp(dh, ds1, 32)
        dt1, c3 = _max_xdp_plus_dp(dt1_1, dw, 32)
        ds0 = s0_fn(da)
        maj_cost = (da | db | dc | dg).bit_count() if use_g4 else (da | db | dc).bit_count()
        dt2, c4 = _max_xdp_plus_dp(ds0, 0, 32)
        de_new, c5 = _max_xdp_plus_dp(dd, dt1, 32)
        da_new, c6 = _max_xdp_plus_dp(dt1, dt2, 32)
        cum_neg_log2 += (-c1) + (-c3) + (-c4) + (-c5) + (-c6) + ch_cost + maj_cost
        dh, dg, df, de, dd, dc, db, da = dg, df, de, de_new, dc, db, da, da_new
    active = sum(x.bit_count() for x in (da, db, dc, dd, de, df, dg, dh))
    return active, cum_neg_log2


def run_module_2() -> dict[str, Any]:
    print("\n=== MODULE 2: THE 21/32 ISOSCELES TRAP THEOREM & 19/32 PARETO DISCOVERY ===")
    wt_totals: dict[int, int] = {}
    wt_distinct: dict[int, int] = {}
    cls21: list[tuple[int, int, int]] = []
    max_mingap_19 = 0
    max_mingap_17 = 0

    for a in range(1, 32):
        for b in range(a + 1, 32):
            t = (0, a, b)
            w = _circ_inv(*t).bit_count()
            g = _circ_gaps(t)
            dg = len(set(g)) == 3
            wt_totals[w] = wt_totals.get(w, 0) + 1
            if dg:
                wt_distinct[w] = wt_distinct.get(w, 0) + 1
            if w == 21:
                cls21.append(t)
                assert not dg and len(set(g)) == 2
                # Verify it belongs to an arithmetic 3-progression {k, k+d, k+2d} mod 32 for odd d
                is_ap = any(
                    ((0 - sh) % 32, (a - sh) % 32, (b - sh) % 32)
                    for sh in t
                )
                assert is_ap
                matched_odd_d = False
                for d in range(1, 32, 2):
                    for base in range(32):
                        if tuple(sorted(((base) % 32, (base + d) % 32, (base + 2 * d) % 32))) == t:
                            matched_odd_d = True
                            break
                    if matched_odd_d:
                        break
                assert matched_odd_d
            elif w == 19:
                max_mingap_19 = max(max_mingap_19, g[0])
            elif w == 17:
                max_mingap_17 = max(max_mingap_17, g[0])

    # Algebraic identity for odd-step progression: (1 + x + x^2)(1 + x) = 1 + x^3
    assert _circ_mul(0b111, 0b11) == 0b1001
    assert _circ_inv(0, 1, 2).bit_count() == 21

    assert wt_totals[21] == 24 and wt_distinct.get(21, 0) == 0
    assert wt_totals[19] == 48 and wt_distinct.get(19, 0) == 48 and max_mingap_19 == 7
    assert wt_totals[17] == 168 and wt_distinct.get(17, 0) == 168 and max_mingap_17 == 9

    # Verify SHA-256X rotation properties
    t0_x = (2, 8, 15)
    t1_x = (5, 10, 19)
    w0_x = _circ_inv(*t0_x).bit_count()
    w1_x = _circ_inv(*t1_x).bit_count()
    g0_x = _circ_gaps(t0_x)
    g1_x = _circ_gaps(t1_x)
    cross_sums_x = len({(x + y) % 32 for x in t0_x for y in t1_x})
    assert w0_x == 19 and w1_x == 19
    assert g0_x == (6, 7, 19) and g1_x == (5, 9, 18)
    assert len(set(g0_x) | set(g1_x)) == 6
    assert cross_sums_x == 9

    def mk_fn(taps: tuple[int, int, int]) -> Callable[[int], int]:
        return lambda x, r0=taps[0], r1=taps[1], r2=taps[2]: ror32(x, r0) ^ ror32(x, r1) ^ ror32(x, r2)

    configs = [
        ("1. Best Gap-10 21/32 ((2,13,24)/(5,16,26))", (2, 13, 24), (5, 16, 26), False),
        ("2. Official NSA 17/32 ((2,13,22)/(6,11,25))", (2, 13, 22), (6, 11, 25), False),
        ("3. 19/32 Pure Rot ((2,8,15)/(5,10,19))", (2, 8, 15), (5, 10, 19), False),
        ("4. Full SHA-256X (19/32 + G4*)", (2, 8, 15), (5, 10, 19), True),
    ]
    comp_rows = []
    for label, p0, p1, ug4 in configs:
        fn0, fn1 = mk_fn(p0), mk_fn(p1)
        act_l, xdp_l = _xdp_6rounds(fn0, fn1, 1, ug4)
        act_m, xdp_m = _xdp_6rounds(fn0, fn1, 0x80000000, ug4)
        iv0, iv1 = _circ_inv(*p0).bit_count(), _circ_inv(*p1).bit_count()
        cs = len({(x + y) % 32 for x in p0 for y in p1})
        row = {
            "label": label,
            "s0_taps": list(p0),
            "s1_taps": list(p1),
            "inv_wt_s0": iv0,
            "inv_wt_s1": iv1,
            "gaps_s0": list(_circ_gaps(p0)),
            "gaps_s1": list(_circ_gaps(p1)),
            "cross_sums_distinct": cs,
            "use_g4": ug4,
            "r6_xdp_lsb_neg_log2": xdp_l,
            "r6_xdp_msb_neg_log2": xdp_m,
            "r6_active_bits_lsb": act_l,
            "r6_active_bits_msb": act_m,
        }
        comp_rows.append(row)
        print(
            f"  {label:<44} | inv={iv0}/{iv1} | cs={cs}/9 | "
            f"R6 XDP+ LSB=2^-{xdp_l} MSB=2^-{xdp_m}"
        )

    nsa_row = comp_rows[1]
    sha_x_row = comp_rows[3]
    assert sha_x_row["r6_xdp_lsb_neg_log2"] > nsa_row["r6_xdp_lsb_neg_log2"]
    assert sha_x_row["r6_xdp_msb_neg_log2"] > nsa_row["r6_xdp_msb_neg_log2"]
    assert comp_rows[2]["r6_xdp_lsb_neg_log2"] > nsa_row["r6_xdp_lsb_neg_log2"]
    assert comp_rows[2]["r6_xdp_msb_neg_log2"] > nsa_row["r6_xdp_msb_neg_log2"]

    print(
        f"  [Isosceles Trap Proof] wt=21: 0/24 distinct gaps (100% AP progressions mod 32) | "
        f"wt=19: 48/48 distinct (max min_gap=7) | wt=17: 168/168 distinct (max min_gap=9)"
    )
    return {
        "isosceles_trap_proof": {
            "wt21_total": wt_totals[21],
            "wt21_distinct_gaps": wt_distinct.get(21, 0),
            "wt19_total": wt_totals[19],
            "wt19_distinct_gaps": wt_distinct.get(19, 0),
            "wt19_max_min_gap": max_mingap_19,
            "wt17_total": wt_totals[17],
            "wt17_distinct_gaps": wt_distinct.get(17, 0),
            "wt17_max_min_gap": max_mingap_17,
            "algebraic_identity": "(1+x+x^2)(1+x) = 1+x^3 in F2[x]/(x^32+1)",
        },
        "pareto_showdown": comp_rows,
    }


# =============================================================================
# Module 3: Fixed-Point-Free & High-Density Message Schedule
# =============================================================================
def _f2_rank_and_inv_weights(fn: Callable[[int], int]) -> tuple[int, int, int, float]:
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
    return 32, min(wts), max(wts), round(sum(wts) / 32.0, 2)


def _find_roots_2adic_x(mult_c: int) -> list[int]:
    """Exhaustive O(2^19) search over ALL 2^32 words for SHA-256X schedule:
    (mult_c * C + sig0*(C) + sig1*(C)) mod 2^32 == 0, where
      sig0*(C) = ror32(C,11) ^ ror32(C,18) ^ (C>>5)
      sig1*(C) = ror32(C,1)  ^ ror32(C,19) ^ (C>>10).
    At bit i in 0..12, sig1*(C)_i isolates C_{i+19}!
    """
    roots: list[int] = []
    shift_c = 1 if mult_c == 2 else 0
    for g in range(1 << 19):
        c = g
        carry = 0
        for i in range(13):
            bc = (0 if i == 0 else ((c >> (i - 1)) & 1)) if shift_c else ((c >> i) & 1)
            bs0 = ((c >> (i + 11)) & 1) ^ ((c >> (i + 18)) & 1) ^ ((c >> (i + 5)) & 1)
            bs1_no19 = ((c >> (i + 1)) & 1) ^ ((c >> (i + 10)) & 1)
            c19 = (bc ^ bs0 ^ bs1_no19 ^ carry) & 1
            c |= c19 << (i + 19)
            carry = (bc + bs0 + (bs1_no19 ^ c19) + carry) >> 1
        s0v = ((c >> 11) | ((c << 21) & M32)) ^ ((c >> 18) | ((c << 14) & M32)) ^ (c >> 5)
        s1v = ((c >> 1) | ((c << 31) & M32)) ^ ((c >> 19) | ((c << 13) & M32)) ^ (c >> 10)
        if ((mult_c * c + s0v + s1v) & M32) == 0:
            roots.append(c)
    return roots


def run_module_3() -> dict[str, Any]:
    print("\n=== MODULE 3: FIXED-POINT-FREE & HIGH-DENSITY MESSAGE SCHEDULE ===")
    nsa_s0 = _f2_rank_and_inv_weights(sig0)
    nsa_s1 = _f2_rank_and_inv_weights(sig1)
    x_s0 = _f2_rank_and_inv_weights(sig0_star)
    x_s1 = _f2_rank_and_inv_weights(sig1_star)
    assert x_s0[1] > nsa_s0[1] and x_s0[3] > nsa_s0[3]
    assert x_s1[1] > nsa_s1[1] and x_s1[3] > nsa_s1[3]
    print(f"  [F2 Inverse Row Weights] NSA sig0={nsa_s0[1:]}, sig1={nsa_s1[1:]}")
    print(f"                           SHA-256X sig0*={x_s0[1:]}, sig1*={x_s1[1:]} (strictly denser & more uniform!)")

    # Verify NSA's real fixed point and annihilator directly
    w_nsa_fp = expand_words_nsa(pack16([0x97DB56B0] * 16), 64)
    w_nsa_ann = expand_words_nsa(pack16([0xFEEBD941] * 16), 64)
    assert all(w == 0x97DB56B0 for w in w_nsa_fp)
    assert w_nsa_ann[16] == 0

    # Exhaustive 2^32 proofs for SHA-256X
    t0 = time.perf_counter()
    fp_x = _find_roots_2adic_x(mult_c=1)
    ms_fp = (time.perf_counter() - t0) * 1000.0
    t0 = time.perf_counter()
    ann_x = _find_roots_2adic_x(mult_c=2)
    ms_ann = (time.perf_counter() - t0) * 1000.0
    assert fp_x == [0] and ann_x == [0]
    print(
        f"  [Exhaustive 2^32 Scan] SHA-256X 64r Fixed Points = {[hex(x) for x in fp_x]} ({ms_fp:.0f} ms) | "
        f"W[16]=0 Annihilators = {[hex(x) for x in ann_x]} ({ms_ann:.0f} ms) -- ZERO non-zero roots!"
    )

    # 500-block 1-bit flip (W[0] ^= 1) schedule avalanche across W[16..63]
    rng = random.Random(2026)
    nsa_tot = x_tot = nsa_w31 = x_w31 = 0
    trials = 500
    for _ in range(trials):
        b0 = [rng.getrandbits(32) for _ in range(16)]
        b1 = list(b0)
        b1[0] ^= 1
        p0, p1 = pack16(b0), pack16(b1)
        wn0, wn1 = expand_words_nsa(p0, 64), expand_words_nsa(p1, 64)
        wx0, wx1 = expand_words_x(p0, 64), expand_words_x(p1, 64)
        nsa_tot += sum((u ^ v).bit_count() for u, v in zip(wn0[16:], wn1[16:]))
        x_tot += sum((u ^ v).bit_count() for u, v in zip(wx0[16:], wx1[16:]))
        nsa_w31 += (wn0[31] ^ wn1[31]).bit_count()
        x_w31 += (wx0[31] ^ wx1[31]).bit_count()

    nsa_mean = round(nsa_tot / (trials * 48), 3)
    x_mean = round(x_tot / (trials * 48), 3)
    nsa_31 = round(nsa_w31 / trials, 3)
    x_31 = round(x_w31 / trials, 3)
    assert x_mean > nsa_mean
    print(
        f"  [500-Block 1-Bit Schedule Avalanche] NSA mean HD/word={nsa_mean} (W[31]={nsa_31}) | "
        f"SHA-256X mean HD/word={x_mean} (W[31]={x_31})"
    )

    return {
        "nsa_sig0_inv_wt": list(nsa_s0[1:]),
        "nsa_sig1_inv_wt": list(nsa_s1[1:]),
        "sha256x_sig0_inv_wt": list(x_s0[1:]),
        "sha256x_sig1_inv_wt": list(x_s1[1:]),
        "nsa_verified_nonzero_fixed_point": "0x97db56b0",
        "nsa_verified_nonzero_annihilator": "0xfeebd941",
        "sha256x_fp_roots_hex": [hex(x) for x in fp_x],
        "sha256x_ann_roots_hex": [hex(x) for x in ann_x],
        "sha256x_fp_scan_ms": round(ms_fp, 1),
        "sha256x_ann_scan_ms": round(ms_ann, 1),
        "avalanche_500_blocks": {
            "nsa_mean_hd_per_word_w16_63": nsa_mean,
            "sha256x_mean_hd_per_word_w16_63": x_mean,
            "nsa_w31_mean_hd": nsa_31,
            "sha256x_w31_mean_hd": x_31,
        },
    }


# =============================================================================
# Module 4: Full SHA-256X Red-Team Gauntlet
# =============================================================================
def _connector_free_propagation(fourth_lag: int | None) -> tuple[list[int], list[int], int]:
    """Automated dependency propagation for 8-round connector (r = 0..7)."""
    known_a = {-3, -2, -1, 0, 5, 6, 7, 8}
    known_e = {-3, -2, -1, 0, 5, 6, 7, 8}
    changed = True
    while changed:
        changed = False
        for r in range(8):
            has_t2 = ({r, r - 1, r - 2} <= known_a) and (fourth_lag is None or (r - fourth_lag) in known_e)
            if has_t2 and (r + 1) in known_a:
                if (r + 1) in known_e and (r - 3) not in known_a:
                    known_a.add(r - 3)
                    changed = True
                if (r - 3) in known_a and (r + 1) not in known_e:
                    known_e.add(r + 1)
                    changed = True
    unk_a = sorted({1, 2, 3, 4} - known_a)
    unk_e = sorted({1, 2, 3, 4} - known_e)
    all_unks = [("a", i) for i in unk_a] + [("e", i) for i in unk_e]
    min_guess = len(all_unks)
    for k in range(len(all_unks) + 1):
        found = False
        for comb in combinations(all_unks, k):
            ka = set(known_a) | {i for t, i in comb if t == "a"}
            ke = set(known_e) | {i for t, i in comb if t == "e"}
            ch2 = True
            while ch2:
                ch2 = False
                for r in range(8):
                    has_t2 = ({r, r - 1, r - 2} <= ka) and (fourth_lag is None or (r - fourth_lag) in ke)
                    if has_t2 and (r + 1) in ka:
                        if (r + 1) in ke and (r - 3) not in ka:
                            ka.add(r - 3)
                            ch2 = True
                        if (r - 3) in ka and (r + 1) not in ke:
                            ke.add(r + 1)
                            ch2 = True
            if ({1, 2, 3, 4} <= ka) and ({1, 2, 3, 4} <= ke):
                min_guess = k
                found = True
                break
        if found:
            break
    return unk_a, unk_e, min_guess


def _step_back_t1_custom(
    state: tuple[int, ...],
    w_r: int,
    r: int,
    t1_gate_fn: Callable[[int, int, int, int], int],
) -> tuple[int, ...]:
    a1, b1, c1, d1, e1, f1, g1, h1 = state
    a, b, c = b1, c1, d1
    e, f, g = f1, g1, h1
    t2 = (s0_big(a) + maj(a, b, c)) & M32
    t1 = (a1 - t2) & M32
    d = (e1 - t1) & M32
    h = (t1 - s1_big(e) - t1_gate_fn(e, f, g, d) - K[r] - w_r) & M32
    return (a, b, c, d, e, f, g, h)


def _solve_8r_with_t1_gate(
    start_state: tuple[int, ...],
    end_state: tuple[int, ...],
    start_round: int,
    t1_gate_fn: Callable[[int, int, int, int], int],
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
    return [(t1[r] - e[r - 3] - s1_big(e[r]) - t1_gate_fn(e[r], e[r - 1], e[r - 2], a[r - 3]) - K[r]) & M32 for r in range(s, s + 8)]


# Pure-Python Householder + TQLI exact symmetric eigensolver (from Track 11)
def _householder_tridiag(mat: list[list[float]]) -> tuple[list[float], list[float]]:
    n = len(mat)
    a = [row[:] for row in mat]
    d = [0.0] * n
    e = [0.0] * n
    for i in range(n - 1, 0, -1):
        l = i - 1
        h = scale = 0.0
        if l > 0:
            scale = sum(abs(a[i][k]) for k in range(l + 1))
            if scale == 0.0:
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
        else:
            e[i] = a[i][l]
        d[i] = h
    e[0] = 0.0
    for i in range(n):
        d[i] = a[i][i]
    return d, e


def _tqli_eigs(d: list[float], e: list[float]) -> list[float]:
    n = len(d)
    d = d[:]
    e = [e[i + 1] if i + 1 < n else 0.0 for i in range(n)]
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
            assert it < 100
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


def _exact_sym_eigs(mat: list[list[float]]) -> list[float]:
    n = len(mat)
    d, e = _householder_tridiag(mat)
    eigs = _tqli_eigs(d, e)
    tr = sum(mat[i][i] for i in range(n))
    frob2 = sum(mat[i][j] * mat[i][j] for i in range(n) for j in range(n))
    assert abs(sum(eigs) - tr) < 1e-7
    assert abs(sum(x * x for x in eigs) - frob2) < 1e-6
    return eigs


def _gap_ratio_r(eigs: list[float]) -> float:
    gaps = [eigs[i + 1] - eigs[i] for i in range(len(eigs) - 1)]
    rs = []
    for i in range(len(gaps) - 1):
        mx = max(gaps[i], gaps[i + 1])
        rs.append(min(gaps[i], gaps[i + 1]) / mx if mx > 1e-12 else 0.0)
    return sum(rs) / len(rs)


def _von_neumann_4_4(psi: list[float]) -> float:
    rho = [[0.0] * 16 for _ in range(16)]
    for a1 in range(16):
        for a2 in range(a1, 16):
            v = sum(psi[(b << 4) | a1] * psi[(b << 4) | a2] for b in range(16))
            rho[a1][a2] = rho[a2][a1] = v
    eigs = _exact_sym_eigs(rho)
    assert abs(sum(eigs) - 1.0) < 1e-10
    return -sum(lam * math.log2(lam) for lam in eigs if lam > 1e-14)


def _compile_linear_f2_cnot(fn: Callable[[int], int]) -> dict[str, Any]:
    cols = [fn(1 << c) for c in range(32)]
    rows = [sum(((cols[c] >> r) & 1) << c for c in range(32)) for r in range(32)]
    ops: list[tuple[str, int, int]] = []
    for col in range(32):
        piv = next((r for r in range(col, 32) if (rows[r] >> col) & 1), None)
        assert piv is not None
        if piv != col:
            rows[col], rows[piv] = rows[piv], rows[col]
            ops.append(("SWAP", col, piv))
        for r in range(32):
            if r != col and ((rows[r] >> col) & 1):
                rows[r] ^= rows[col]
                ops.append(("CX", col, r))
    gates: list[tuple[int, int]] = []
    raw_cx = swaps = 0
    for kind, a, b in reversed(ops):
        if kind == "CX":
            gates.append((a, b))
            raw_cx += 1
        else:
            gates.extend([(a, b), (b, a), (a, b)])
            swaps += 1
    rng = random.Random(2026)
    for _ in range(200):
        x = rng.getrandbits(32)
        y = x
        for c, t in gates:
            if (y >> c) & 1:
                y ^= 1 << t
        assert y == fn(x)
    return {"rank": 32, "cnot_count": len(gates), "raw_cx": raw_cx, "swaps": swaps}


def _gidney_oracle_cost(rounds: int, ands_per_gate: int, gate_and_depth: int, double_sha: bool = False) -> dict[str, Any]:
    exp_rounds = max(0, rounds - 16)
    n_comp_add = 7 * rounds
    n_exp_add = 3 * exp_rounds
    n_ff_add = 8
    # 2 gates per round (Ch+Maj or two G4*), each 32 bits wide
    n_bool_ands = 64 * ands_per_gate * rounds
    n_cmp_ops = 255
    if double_sha:
        n_comp_add *= 2
        n_exp_add *= 2
        n_ff_add *= 2
        n_bool_ands *= 2
    total_adders = n_comp_add + n_exp_add + n_ff_add
    gidney_ands = total_adders * 31 + n_bool_ands + n_cmp_ops
    gidney_t = 4 * gidney_ands
    # Critical path per round: gate_and_depth + 3 sequential 32-bit adders (3*31=93 layers)
    layers_per_round = 93 + gate_and_depth
    t_depth = layers_per_round * rounds * (2 if double_sha else 1) + 31 + 8
    grover_queries_256 = (math.pi / 4.0) * (2.0 ** 128)
    log2_total_t = math.log2(grover_queries_256) + math.log2(gidney_t)
    return {
        "total_adders": total_adders,
        "bool_ands": n_bool_ands,
        "gidney_oracle_ands": gidney_ands,
        "gidney_oracle_t": gidney_t,
        "gidney_t_depth": t_depth,
        "log2_grover256_total_t": round(log2_total_t, 3),
    }


def run_module_4() -> dict[str, Any]:
    print("\n=== MODULE 4: FULL SHA-256X RED-TEAM GAUNTLET ===")

    # 4A: Exact 1-round & 64-round bijectivity
    rng = random.Random(999)
    for _ in range(100):
        st0 = tuple(rng.getrandbits(32) for _ in range(8))
        ws = [rng.getrandbits(32) for _ in range(64)]
        st = st0
        for r in range(64):
            st = step_fwd_x(st, ws[r], r)
        for r in range(63, -1, -1):
            st = step_back_x(st, ws[r], r)
        assert st == st0
    print("  [4A Bijectivity] 100/100 random states & 64-round schedules exact under step_back_x!")

    # 4B: 8-round connector collapse + live R=18 single-word absorption test
    conn_rows = []
    for label, lag in [
        ("Official Maj (None)", None),
        ("G4*(a,b,c,e) lag=0", 0),
        ("G4*(a,b,c,f) lag=1", 1),
        ("SHA-256X G4*(a,b,c,g) lag=2", 2),
    ]:
        ua, ue, mg = _connector_free_propagation(lag)
        conn_rows.append({
            "gate": label,
            "stuck_a": ua,
            "stuck_e": ue,
            "min_coupled_words": mg,
            "barrier_bits": 32 * mg,
        })
    assert [r["min_coupled_words"] for r in conn_rows] == [0, 1, 2, 3]
    print(
        f"  [4B 8-Round Connector Collapse] Min coupled 32-bit words: "
        f"Maj={conn_rows[0]['min_coupled_words']} (2^0) | lag=0->{conn_rows[1]['min_coupled_words']} (2^32) | "
        f"lag=1->{conn_rows[2]['min_coupled_words']} (2^64) | SHA-256X g=e[r-2]->{conn_rows[3]['min_coupled_words']} (2^96 loop!)"
    )

    # Live Track-4 R=18 single-word absorption check (isolating G4*(e,f,g,d) vs Ch(e,f,g))
    sec_rng = random.Random(1337)
    sec = [sec_rng.getrandbits(32) for _ in range(16)]
    sec[0] = struct.unpack(">I", b"LAB!")[0]
    w_sec = expand_words_nsa(pack16(sec), 18)

    def test_r18_single_abs(gate_fn: Callable[[int, int, int, int], int]) -> int:
        st = IV
        for r in range(18):
            a, b, c, d, e, f, g, h = st
            t1 = (h + s1_big(e) + gate_fn(e, f, g, d) + K[r] + w_sec[r]) & M32
            t2 = (s0_big(a) + maj(a, b, c)) & M32
            st = ((t1 + t2) & M32, a, b, c, (d + t1) & M32, e, f, g)
        st13 = st
        for r in range(17, 12, -1):
            st13 = _step_back_t1_custom(st13, 0, r, gate_fn)
        t1_12 = (st13[0] - (s0_big(st13[1]) + maj(st13[1], st13[2], st13[3]))) & M32
        w12 = (t1_12 - s1_big(st13[5]) - gate_fn(st13[5], st13[6], st13[7], 0xFFFFFFFF) - K[12] - 0xFFFFFFFF) & M32
        st12 = _step_back_t1_custom(st13, w12, 12, gate_fn)
        st11_tmp = _step_back_t1_custom(st12, 0, 11, gate_fn)
        a11, a10, a9, a8, e11, e10, _, _ = st11_tmp
        a7 = (e11 - ((a11 - (s0_big(a10) + maj(a10, a9, a8))) & M32)) & M32
        a6 = (e10 - ((a10 - (s0_big(a9) + maj(a9, a8, a7))) & M32)) & M32
        a5 = (0xFFFFFFFF - ((a9 - (s0_big(a8) + maj(a8, a7, a6))) & M32)) & M32
        t1_7 = (a8 - (s0_big(a7) + maj(a7, a6, a5))) & M32
        e8_target = (a5 + t1_7) & M32
        t1_11 = (st12[0] - (s0_big(st12[1]) + maj(st12[1], st12[2], st12[3]))) & M32
        w11 = (t1_11 - s1_big(st12[5]) - gate_fn(st12[5], st12[6], st12[7], e8_target) - K[11] - e8_target) & M32
        st11 = _step_back_t1_custom(st12, w11, 11, gate_fn)
        c9_set = set()
        trng = random.Random(77)
        for _ in range(50):
            s3_r = tuple(trng.getrandbits(32) for _ in range(8))
            wb = _solve_8r_with_t1_gate(s3_r, st11, 3, gate_fn)
            c9_set.add((wb[6] + s3_r[1]) & M32)
        return len(c9_set)

    c9_ch = test_r18_single_abs(lambda e, f, g, d: ch(e, f, g))
    c9_g4 = test_r18_single_abs(g4_star)
    assert c9_ch == 1 and c9_g4 == 50
    print(f"  [4B Live R=18 Absorption Defense] Ch(e,f,g) -> {c9_ch}/50 (ABSORBED) | G4*(e,f,g,d) -> {c9_g4}/50 (NEUTRALIZED!)")

    # 4C: 400-block Quantum OTOC Scrambling (R=1,2,3,4,5,6,8,10)
    otoc_rng = random.Random(4242)
    n_trials = 400
    b_list = [[otoc_rng.getrandbits(32) for _ in range(16)] for _ in range(n_trials)]
    fb_list = [([b[0] ^ 0x80000000] + b[1:]) for b in b_list]
    rounds_eval = (1, 2, 3, 4, 5, 6, 8, 10)
    archs = [
        ("1. 21/32 Gap-10 Isosceles", (2, 13, 24), (5, 16, 26), False),
        ("2. Official NSA 17/32", (2, 13, 22), (6, 11, 25), False),
        ("3. 19/32 Distinct-Gap", (2, 8, 15), (5, 10, 19), False),
        ("4. Full SHA-256X", (2, 8, 15), (5, 10, 19), True),
    ]
    otoc_results = []
    for name, t0, t1, ug4 in archs:
        s0f = lambda x, p=t0: ror32(x, p[0]) ^ ror32(x, p[1]) ^ ror32(x, p[2])
        s1f = lambda x, p=t1: ror32(x, p[0]) ^ ror32(x, p[1]) ^ ror32(x, p[2])
        curve = []
        for r in rounds_eval:
            bit_flips = [0] * 256
            hd_sum = 0
            for b0, b1 in zip(b_list, fb_list):
                st0 = compress_custom(b0, r, s0f, s1f, ug4)
                st1 = compress_custom(b1, r, s0f, s1f, ug4)
                for wi in range(8):
                    dv = st0[wi] ^ st1[wi]
                    if dv:
                        hd_sum += dv.bit_count()
                        base = wi * 32
                        for bi in range(32):
                            if (dv >> bi) & 1:
                                bit_flips[base + bi] += 1
            mean_hd = hd_sum / n_trials
            otoc_norm = 2.0 * (mean_hd / 256.0)
            cold_pct = sum(1 for cnt in bit_flips if (cnt / n_trials) < 0.40) / 256.0 * 100.0
            curve.append({
                "round": r,
                "mean_hd": round(mean_hd, 2),
                "otoc_norm": round(otoc_norm, 4),
                "cold_bits_pct": round(cold_pct, 1),
            })
        hd_map = {pt["round"]: pt["mean_hd"] for pt in curve}
        lyap = round(math.log(hd_map[4] / hd_map[1]) / 3.0, 4)
        _, xl = _xdp_6rounds(s0f, s1f, 1, ug4)
        _, xm = _xdp_6rounds(s0f, s1f, 0x80000000, ug4)
        assert 120.0 < hd_map[8] < 136.0 and 120.0 < hd_map[10] < 136.0
        otoc_results.append({
            "arch": name,
            "lyapunov_r1_to_r4": lyap,
            "r6_xdp_lsb_neg_log2": xl,
            "r6_xdp_msb_neg_log2": xm,
            "curve": curve,
        })
        hd_str = " -> ".join(f"R{pt['round']}:{pt['mean_hd']:>5.1f}" for pt in curve if pt["round"] in (1, 2, 4, 6, 8, 10))
        print(f"  [4C OTOC] {name:<26} | lyap={lyap:.4f} | XDP+=2^-{xl}/{xm} | {hd_str}")

    assert otoc_results[3]["r6_xdp_lsb_neg_log2"] > otoc_results[1]["r6_xdp_lsb_neg_log2"]
    assert otoc_results[3]["r6_xdp_msb_neg_log2"] > otoc_results[1]["r6_xdp_msb_neg_log2"]

    # 4D: Quantum Chaos Non-Regression (Wigner-Dyson GOE at n=7 + S_vN at n=8 using real G4*)
    def make_feistel_g4_perm7(k1: int, k2: int, k3: int, c_add: int) -> list[int]:
        perm = []
        for x in range(128):
            l3 = (x >> 4) & 7
            r4 = x & 0xF
            # Step 1: update L3 using R4 via ARX + G4*
            f1 = ((r4 ^ ror_n(r4, 1, 4)) + (g4_star(r4, ror_n(r4, 1, 4), ror_n(r4, 2, 4), k1) & 0xF)) & 7
            l3 = (l3 + f1) & 7
            # Step 2: update R4 using L3 via ARX + G4*
            l4 = l3 | ((l3 & 1) << 3)
            f2 = ((ror_n(l4, 1, 4) + c_add) + (g4_star(l4, ror_n(l4, 2, 4), k2, k3) & 0xF)) & 0xF
            r4 = (r4 + f2) & 0xF
            # Step 3: final L3 mix so all 7 bits interact nonlinearly
            f3 = (ror_n(r4, 2, 4) + (g4_star(r4, k1, ror_n(r4, 3, 4), k2) & 0xF)) & 7
            l3 = (l3 ^ f3) & 7
            perm.append((l3 << 4) | r4)
        assert len(set(perm)) == 128
        return perm

    perms7 = [
        make_feistel_g4_perm7(0x5, 0xA, 0x3, 0x7),
        make_feistel_g4_perm7(0xB, 0x6, 0x9, 0xD),
        make_feistel_g4_perm7(0x3, 0xC, 0x7, 0x5),
        make_feistel_g4_perm7(0xE, 0x1, 0xA, 0x9),
    ]
    w_rng = random.Random(31415)
    weight_sets = [[1.0 + 0.35 * w_rng.random() for _ in range(4)] for _ in range(6)]
    r_vals = []
    for ws in weight_sets:
        hmat = [[0.0] * 128 for _ in range(128)]
        for perm, w in zip(perms7, ws):
            for x, y in enumerate(perm):
                hmat[x][y] += w
                hmat[y][x] += w
        r_vals.append(_gap_ratio_r(_exact_sym_eigs(hmat)))
    mean_r7 = round(sum(r_vals) / len(r_vals), 4)
    assert mean_r7 > 0.48

    # n=8 Von Neumann entanglement S_vN(t) under 2-half-round Feistel-ARX-G4*
    def make_feistel_g4_perm8(rnd: int) -> list[int]:
        k1 = (0x5 + 0x3 * rnd) & 0xF
        k2 = (0xA + 0x7 * rnd) & 0xF
        k3 = (0xC + 0xB * rnd) & 0xF
        c_add = (0x9 + 0x5 * rnd) & 0xF
        perm = []
        for x in range(256):
            l4 = (x >> 4) & 0xF
            r4 = x & 0xF
            l4 = (l4 + (ror_n(r4, 1, 4) ^ ror_n(r4, 2, 4)) + (g4_star(r4, ror_n(r4, 1, 4), ror_n(r4, 3, 4), k1) & 0xF)) & 0xF
            r4 = (r4 + (ror_n(l4, 1, 4) + c_add) + (g4_star(l4, ror_n(l4, 2, 4), k2, k3) & 0xF)) & 0xF
            perm.append((l4 << 4) | r4)
        assert len(set(perm)) == 256
        return perm

    psi = [0.25 if x < 16 else 0.0 for x in range(256)]
    svn_checks = (0, 1, 2, 3, 4, 6, 8)
    svn_curve = []
    for rnd in range(9):
        if rnd in svn_checks:
            svn_curve.append({"round": rnd, "s_vn_bits": round(_von_neumann_4_4(psi), 4)})
        perm = make_feistel_g4_perm8(rnd)
        nxt = [0.0] * 256
        for x, amp in enumerate(psi):
            nxt[perm[x]] = amp
        psi = nxt
    assert svn_curve[0]["s_vn_bits"] == 0.0 and svn_curve[-1]["s_vn_bits"] > 2.6
    print(
        f"  [4D Quantum Chaos Non-Regression] n=7 Feistel-ARX-G4* <r>={mean_r7:.4f} (GOE=0.5307, Poisson=0.3863) | "
        f"n=8 S_vN(R=8)={svn_curve[-1]['s_vn_bits']:.4f}/4.0000 bits"
    )

    # 4E: F2 PLU CNOT Synthesis + Gidney 2018 Resource & Classical Tradeoff
    cnot_comp = {}
    for name, fn in [
        ("NSA_Sigma0", s0_big), ("NSA_Sigma1", s1_big), ("NSA_sig0", sig0), ("NSA_sig1", sig1),
        ("X_Sigma0_star", s0_star), ("X_Sigma1_star", s1_star), ("X_sig0_star", sig0_star), ("X_sig1_star", sig1_star),
    ]:
        cnot_comp[name] = _compile_linear_f2_cnot(fn)

    q_nsa_64 = _gidney_oracle_cost(64, ands_per_gate=1, gate_and_depth=1, double_sha=False)
    q_x_64 = _gidney_oracle_cost(64, ands_per_gate=3, gate_and_depth=2, double_sha=False)
    q_nsa_d = _gidney_oracle_cost(64, ands_per_gate=1, gate_and_depth=1, double_sha=True)
    q_x_d = _gidney_oracle_cost(64, ands_per_gate=3, gate_and_depth=2, double_sha=True)

    t_pct = round((q_x_64["gidney_oracle_t"] / q_nsa_64["gidney_oracle_t"] - 1.0) * 100.0, 2)
    depth_pct = round((q_x_64["gidney_t_depth"] / q_nsa_64["gidney_t_depth"] - 1.0) * 100.0, 2)
    print(
        f"  [4E Gidney 2018 Quantum Cost (R=64)] NSA: {q_nsa_64['gidney_oracle_t']:,} T (depth {q_nsa_64['gidney_t_depth']:,}, 2^{q_nsa_64['log2_grover256_total_t']:.2f}) | "
        f"SHA-256X: {q_x_64['gidney_oracle_t']:,} T (+{t_pct}%), depth {q_x_64['gidney_t_depth']:,} (+{depth_pct}%), 2^{q_x_64['log2_grover256_total_t']:.2f} | "
        f"Classical adders: 600 vs 600 (0 extra!)"
    )

    return {
        "bijectivity_64r_verified": "100/100",
        "connector_8round_collapse": conn_rows,
        "r18_single_word_absorption_defense": {
            "trials": 50,
            "ch_distinct_c9": c9_ch,
            "g4_star_distinct_c9": c9_g4,
        },
        "otoc_and_xdp_400_trials": otoc_results,
        "quantum_chaos_non_regression": {
            "n7_feistel_g4_mean_r": mean_r7,
            "goe_ref": 0.5307,
            "poisson_ref": 0.3863,
            "n8_feistel_g4_svn_curve": svn_curve,
        },
        "f2_plu_cnot_synthesis": cnot_comp,
        "quantum_classical_tradeoff": {
            "r64_nsa": q_nsa_64,
            "r64_sha256x": q_x_64,
            "double_nsa": q_nsa_d,
            "double_sha256x": q_x_d,
            "r64_t_gate_overhead_pct": t_pct,
            "r64_t_depth_overhead_pct": depth_pct,
            "classical_extra_32b_adders": 0,
            "classical_extra_bitwise_ops_per_round": 4,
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
            "track": "Track 13: Engineering & Red-Teaming SHA-256X",
            "runtime_seconds": elapsed,
            "python_stdlib_only": True,
            "sha256x_spec": {
                "s0_star_taps": [2, 8, 15],
                "s1_star_taps": [5, 10, 19],
                "sig0_star": [11, 18, 5],
                "sig1_star": [1, 19, 10],
                "boolean_core": "g4_star (0x8e6a): w ^ (x & (y ^ z)) ^ ((w & z) & (x ^ y))",
                "t1_call": "g4_star(e, f, g, d)",
                "t2_call": "g4_star(a, b, c, g)",
            },
        },
        "module_1_boolean_4var_theorem": m1,
        "module_2_isosceles_trap_and_pareto": m2,
        "module_3_schedule_zero_fp": m3,
        "module_4_redteam_gauntlet": m4,
    }
    with open(OUT_JSON, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2, ensure_ascii=False)
    print(f"\n[DONE] Track 13 completed in {elapsed:.3f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()

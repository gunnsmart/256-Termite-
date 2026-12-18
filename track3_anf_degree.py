"""Track 3: Algebraic Normal Form (ANF) degree & carry-chain analysis for reduced-round SHA-256.

Imports verified SHA-256 constants and vectorized feed-forward-free compression directly
from sha256_lab_part1.py and sha256_lab_part2.py (no hardcoded FIPS 180-4 constant arrays).
"""

from __future__ import annotations

import json
import math
import os
import sys
import time
from typing import Any

import numpy as np
from sympy import symbols
from sympy.logic.boolalg import ANFform

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from sha256_lab_part1 import INIT_STATE, ROUND_CONSTS  # noqa: E402
from sha256_lab_part2 import compress_trace_no_ff, words_to_bits  # noqa: E402

REG_NAMES = ("a", "b", "c", "d", "e", "f", "g", "h")
MASK32 = 0xFFFFFFFF


def ror32(val: int, shift: int) -> int:
    return ((val >> shift) | ((val << (32 - shift)) & MASK32)) & MASK32


def fast_mobius_transform(truth_table: np.ndarray) -> np.ndarray:
    """Vectorized butterfly XOR Fast Mobius Transform over GF(2).

    Parameters
    ----------
    truth_table : np.ndarray
        Array of shape (2^m, K) with binary values in uint8 (bit b of row index i
        gives the assignment to input variable x_b).

    Returns
    -------
    np.ndarray
        Array of shape (2^m, K) in uint8 where entry [u, k] is the GF(2) ANF
        coefficient of monomial prod_{b: (u >> b) & 1} x_b for output column k.
    """
    anf = np.array(truth_table, dtype=np.uint8, copy=True) & np.uint8(1)
    if anf.ndim != 2:
        raise ValueError(f"Expected 2D truth table of shape (2^m, K), got {anf.shape}")
    n_rows, n_cols = anf.shape
    if n_rows == 0 or (n_rows & (n_rows - 1)) != 0:
        raise ValueError(f"Number of rows must be a power of 2, got {n_rows}")
    m = n_rows.bit_length() - 1
    for bit in range(m):
        step = 1 << bit
        view = anf.reshape(-1, 2, step, n_cols)
        view[:, 1, :, :] ^= view[:, 0, :, :]
    return anf


def popcount_indices(n_rows: int) -> np.ndarray:
    """Return Hamming weights for integers 0 .. n_rows - 1 as int16."""
    idx = np.arange(n_rows, dtype=np.uint32)
    weights = np.zeros(n_rows, dtype=np.int16)
    while idx.any():
        weights += (idx & np.uint32(1)).astype(np.int16)
        idx >>= np.uint32(1)
    return weights


def format_anf_expr(coeff_col: np.ndarray, var_names: list[str]) -> str:
    """Format a single binary ANF coefficient vector in canonical deg-revlex/lex order."""
    m = len(var_names)
    active = np.flatnonzero(coeff_col)
    if active.size == 0:
        return "0"
    terms: list[tuple[int, tuple[int, ...], str]] = []
    for mask in active:
        bits = tuple(b for b in range(m) if (int(mask) >> b) & 1)
        label = "1" if not bits else "".join(var_names[b] for b in bits)
        terms.append((-len(bits), bits, label))
    terms.sort()
    return " ^ ".join(t[2] for t in terms)


def analyze_anf_columns(
    anf: np.ndarray, weights: np.ndarray, m: int
) -> tuple[np.ndarray, np.ndarray]:
    """Return (raw_degrees, monomial_counts) per output column.

    raw_degrees convention:
      -1  -> identically zero polynomial (formal degree -infinity)
       0  -> nonzero constant polynomial 1
      1..m -> exact algebraic degree over GF(2)
    """
    n_cols = anf.shape[1]
    monomial_counts = anf.sum(axis=0, dtype=np.int32)
    raw_degrees = np.full(n_cols, -1, dtype=np.int16)
    nonzero_mask = anf.astype(bool)
    weighted = np.where(nonzero_mask, weights[:, None], np.int16(-1))
    raw_degrees[:] = weighted.max(axis=0)
    return raw_degrees, monomial_counts


def summarize_bit_group(
    raw_deg: np.ndarray, mono: np.ndarray, m: int
) -> dict[str, Any]:
    """Summarize algebraic degrees and monomial counts for a subset of output bits."""
    # Clamp -1 (constant 0) to 0 for aggregate 0..m degree stats while recording exact const breakdown
    deg_nonneg = np.maximum(raw_deg, 0).astype(np.float64)
    ideal_mean = float(1 << (m - 1))
    ideal_std = float(2.0 ** ((m - 2) / 2.0))
    const_zero = int((raw_deg == -1).sum())
    const_one = int((raw_deg == 0).sum())
    nonconst = int((raw_deg >= 1).sum())
    hist_raw: dict[str, int] = {"const_0": const_zero}
    for d in range(m + 1):
        c = int((raw_deg == d).sum())
        if c > 0:
            hist_raw[str(d)] = c

    return {
        "num_bits": int(raw_deg.size),
        "const_zero_bits": const_zero,
        "const_one_bits": const_one,
        "nonconst_bits": nonconst,
        "max_deg": int(deg_nonneg.max()),
        "min_deg": int(deg_nonneg.min()),
        "min_deg_raw": int(raw_deg.min()),
        "max_deg_raw": int(raw_deg.max()),
        "mean_deg": round(float(deg_nonneg.mean()), 4),
        "median_deg": float(np.median(deg_nonneg)),
        "mean_deg_nonconst": (
            round(float(raw_deg[raw_deg >= 1].mean()), 4) if nonconst > 0 else None
        ),
        "count_deg_m": int((raw_deg == m).sum()),
        "count_deg_m_minus_1": int((raw_deg == m - 1).sum()),
        "count_deg_ge_m_minus_1": int((raw_deg >= m - 1).sum()),
        "mean_monomials": round(float(mono.mean()), 2),
        "std_monomials": round(float(mono.std(ddof=0)), 2),
        "min_monomials": int(mono.min()),
        "max_monomials": int(mono.max()),
        "ideal_mean_monomials": ideal_mean,
        "ideal_std_monomials": ideal_std,
        "monomial_density_vs_ideal": round(float(mono.mean()) / ideal_mean, 4),
        "degree_histogram": hist_raw,
    }


def sympy_anf_check_3var(tt_col: np.ndarray, names: list[str]) -> str:
    """Cross-check a 3-variable truth table (bit 0 = names[0]) against SymPy's ANFform."""
    syms = symbols(" ".join(names))
    # SymPy ANFform expects truth table ordered with names[0] as MSB
    reordered = []
    for s_idx in range(8):
        v0 = (s_idx >> 2) & 1
        v1 = (s_idx >> 1) & 1
        v2 = s_idx & 1
        our_idx = v0 | (v1 << 1) | (v2 << 2)
        reordered.append(int(tt_col[our_idx]))
    return str(ANFform(syms, reordered))


def run_task1_atomic_verification() -> dict[str, Any]:
    """Task 1: Verify Fast Mobius Transform and atomic SHA-256 operations."""
    idx3 = np.arange(8, dtype=np.uint8)
    v0 = idx3 & 1
    v1 = (idx3 >> 1) & 1
    v2 = (idx3 >> 2) & 1
    w3 = popcount_indices(8)

    ch_tt = ((v0 & v1) ^ ((v0 ^ 1) & v2)).reshape(8, 1)
    maj_tt = ((v0 & v1) ^ (v0 & v2) ^ (v1 & v2)).reshape(8, 1)
    ch_anf = fast_mobius_transform(ch_tt)
    maj_anf = fast_mobius_transform(maj_tt)

    # Involution check (FMT is self-inverse over GF(2))
    assert np.array_equal(fast_mobius_transform(ch_anf), ch_tt)
    assert np.array_equal(fast_mobius_transform(maj_anf), maj_tt)

    ch_expr = format_anf_expr(ch_anf[:, 0], ["e", "f", "g"])
    maj_expr = format_anf_expr(maj_anf[:, 0], ["a", "b", "c"])
    ch_deg, ch_mono = analyze_anf_columns(ch_anf, w3, 3)
    maj_deg, maj_mono = analyze_anf_columns(maj_anf, w3, 3)

    assert ch_expr == "ef ^ eg ^ g", f"Unexpected Ch ANF: {ch_expr}"
    assert maj_expr == "ab ^ ac ^ bc", f"Unexpected Maj ANF: {maj_expr}"
    assert int(ch_deg[0]) == 2 and int(ch_mono[0]) == 3
    assert int(maj_deg[0]) == 2 and int(maj_mono[0]) == 3

    ch_sympy = sympy_anf_check_3var(ch_tt[:, 0], ["e", "f", "g"])
    maj_sympy = sympy_anf_check_3var(maj_tt[:, 0], ["a", "b", "c"])

    # 6-bit modular addition: s = (x + y) mod 2^6, m = 12 (x = bits 0..5, y = bits 6..11)
    m_add6 = 12
    idx12 = np.arange(1 << m_add6, dtype=np.uint16)
    x6 = idx12 & 0x3F
    y6 = (idx12 >> 6) & 0x3F
    s6 = (x6 + y6) & 0x3F
    tt_add6 = np.stack([(s6 >> k) & 1 for k in range(6)], axis=1).astype(np.uint8)
    anf_add6 = fast_mobius_transform(tt_add6)
    assert np.array_equal(fast_mobius_transform(anf_add6), tt_add6)
    w12 = popcount_indices(1 << m_add6)
    deg_add6, mono_add6 = analyze_anf_columns(anf_add6, w12, m_add6)
    var_names_add6 = [f"x{i}" for i in range(6)] + [f"y{i}" for i in range(6)]

    add6_rows = []
    for k in range(6):
        d = int(deg_add6[k])
        cnt = int(mono_add6[k])
        assert d == k + 1, f"Expected deg(s_{k}) = {k + 1}, got {d}"
        assert cnt == (1 << k) + 1, f"Expected mono(s_{k}) = {(1 << k) + 1}, got {cnt}"
        terms_by_deg = {}
        active_w = w12[anf_add6[:, k] == 1]
        for deg_val in range(d + 1):
            c_deg = int((active_w == deg_val).sum())
            if c_deg:
                terms_by_deg[str(deg_val)] = c_deg
        row = {
            "bit": k,
            "degree": d,
            "expected_degree": k + 1,
            "monomial_count": cnt,
            "closed_form_monomials": (1 << k) + 1,
            "terms_by_degree": terms_by_deg,
        }
        if k <= 2:
            row["anf_expr"] = format_anf_expr(anf_add6[:, k], var_names_add6)
        add6_rows.append(row)

    # 8-bit modular addition with constant: s = (x + c) mod 2^8, m = 8, for all c in 0..255
    x8 = np.arange(256, dtype=np.uint16)[:, None]
    c8 = np.arange(256, dtype=np.uint16)[None, :]
    s8 = (x8 + c8) & 0xFF  # shape (256, 256)
    # Build (256, 256 * 8) truth table and transform all 2,048 Boolean functions at once
    tt_const8 = np.empty((256, 256 * 8), dtype=np.uint8)
    for k in range(8):
        tt_const8[:, k::8] = (s8 >> k) & 1
    anf_const8 = fast_mobius_transform(tt_const8)
    assert np.array_equal(fast_mobius_transform(anf_const8), tt_const8)
    w8 = popcount_indices(256)
    deg_const8, mono_const8 = analyze_anf_columns(anf_const8, w8, 8)
    deg_const8 = deg_const8.reshape(256, 8)
    mono_const8 = mono_const8.reshape(256, 8)

    # Verify worst-case c = 0xFF and sparse odd c = 0x01
    expected_odd_deg = [1, 1, 2, 3, 4, 5, 6, 7]
    assert deg_const8[0xFF].tolist() == expected_odd_deg
    assert deg_const8[0x01].tolist() == expected_odd_deg
    assert deg_const8[0x00].tolist() == [1] * 8

    # Verify exact trailing-zero formula: for c > 0 with t = ctz(c), deg(s_k) = max(1, k - t)
    for c_val in range(1, 256):
        t = (c_val & -c_val).bit_length() - 1
        exp_vec = [max(1, k - t) for k in range(8)]
        assert deg_const8[c_val].tolist() == exp_vec, f"Mismatch for c={c_val:#04x}"

    per_bit_avg_deg = [round(float(deg_const8[:, k].mean()), 6) for k in range(8)]
    per_bit_avg_mono = [round(float(mono_const8[:, k].mean()), 4) for k in range(8)]
    per_bit_max_deg = [int(deg_const8[:, k].max()) for k in range(8)]
    word_max_degs = deg_const8.max(axis=1)
    word_mean_degs = deg_const8.mean(axis=1)
    word_total_monos = mono_const8.sum(axis=1)

    max_deg_dist = {
        str(d): int((word_max_degs == d).sum()) for d in range(1, 8)
    }

    # Find constant(s) achieving maximum total monomials and maximum degree
    max_total_mono = int(word_total_monos.max())
    densest_consts = [f"0x{i:02x}" for i in range(256) if int(word_total_monos[i]) == max_total_mono]

    return {
        "fmt_involution_verified": True,
        "ch": {
            "anf": ch_expr,
            "sympy_anf": ch_sympy,
            "degree": int(ch_deg[0]),
            "monomial_count": int(ch_mono[0]),
        },
        "maj": {
            "anf": maj_expr,
            "sympy_anf": maj_sympy,
            "degree": int(maj_deg[0]),
            "monomial_count": int(maj_mono[0]),
        },
        "add6_var_var": {
            "m": m_add6,
            "truth_table_rows": 1 << m_add6,
            "bits": add6_rows,
            "formula_verified": "deg(s_k) = k + 1, monomials(s_k) = 2^k + 1 for k = 0..5",
        },
        "add8_var_const": {
            "m": 8,
            "num_constants": 256,
            "trailing_zero_theorem_verified": "For c = 0: deg(s_k) = 1; for c > 0 with t = ctz(c): deg(s_k) = max(1, k - t)",
            "c_0xFF": {
                "degrees_lsb0": deg_const8[0xFF].tolist(),
                "monomials_lsb0": mono_const8[0xFF].tolist(),
                "max_deg": int(word_max_degs[0xFF]),
                "mean_deg": round(float(word_mean_degs[0xFF]), 4),
                "total_monomials": int(word_total_monos[0xFF]),
            },
            "c_0x01": {
                "degrees_lsb0": deg_const8[0x01].tolist(),
                "monomials_lsb0": mono_const8[0x01].tolist(),
                "max_deg": int(word_max_degs[0x01]),
                "mean_deg": round(float(word_mean_degs[0x01]), 4),
                "total_monomials": int(word_total_monos[0x01]),
            },
            "c_0x00": {
                "degrees_lsb0": deg_const8[0x00].tolist(),
                "monomials_lsb0": mono_const8[0x00].tolist(),
                "max_deg": int(word_max_degs[0x00]),
                "mean_deg": round(float(word_mean_degs[0x00]), 4),
                "total_monomials": int(word_total_monos[0x00]),
            },
            "c_0x80": {
                "degrees_lsb0": deg_const8[0x80].tolist(),
                "monomials_lsb0": mono_const8[0x80].tolist(),
                "max_deg": int(word_max_degs[0x80]),
                "mean_deg": round(float(word_mean_degs[0x80]), 4),
                "total_monomials": int(word_total_monos[0x80]),
            },
            "all_256_constants": {
                "per_bit_mean_deg_lsb0": per_bit_avg_deg,
                "per_bit_max_deg_lsb0": per_bit_max_deg,
                "per_bit_mean_monomials_lsb0": per_bit_avg_mono,
                "overall_mean_bit_deg": round(float(deg_const8.mean()), 6),
                "overall_mean_word_max_deg": round(float(word_max_degs.mean()), 6),
                "overall_mean_bit_monomials": round(float(mono_const8.mean()), 4),
                "overall_mean_word_total_monomials": round(float(word_total_monos.mean()), 4),
                "word_max_deg_distribution": max_deg_dist,
                "densest_constant_total_monomials": max_total_mono,
                "densest_constants": densest_consts,
            },
        },
    }


def round1_effective_constants(base_w0: int, bit_offset: int, m: int) -> dict[str, str | int]:
    """Compute exact constant addends added to W[0] inside Round 1 for e_1 and a_1."""
    a0, b0, c0, d0, e0, f0, g0, h0 = INIT_STATE
    big_s1 = ror32(e0, 6) ^ ror32(e0, 11) ^ ror32(e0, 25)
    choose = (e0 & f0) ^ ((~e0 & MASK32) & g0)
    t1_const = (h0 + big_s1 + choose + ROUND_CONSTS[0]) & MASK32
    big_s0 = ror32(a0, 2) ^ ror32(a0, 13) ^ ror32(a0, 22)
    majority = (a0 & b0) ^ (a0 & c0) ^ (b0 & c0)
    t2_0 = (big_s0 + majority) & MASK32

    c_e1 = (d0 + t1_const) & MASK32
    c_a1 = (t1_const + t2_0) & MASK32
    mask_slice = ((1 << m) - 1) << bit_offset
    w0_fixed = base_w0 & (~mask_slice & MASK32)
    w0_low = w0_fixed & ((1 << bit_offset) - 1) if bit_offset > 0 else 0

    sum_e1_fixed = (c_e1 + w0_fixed) & MASK32
    sum_a1_fixed = (c_a1 + w0_fixed) & MASK32
    slice_val_mask = (1 << m) - 1
    eff_e1_slice = (sum_e1_fixed >> bit_offset) & slice_val_mask
    eff_a1_slice = (sum_a1_fixed >> bit_offset) & slice_val_mask
    hi_shift = bit_offset + m
    upper_e1 = (sum_e1_fixed >> hi_shift) if hi_shift < 32 else 0
    upper_a1 = (sum_a1_fixed >> hi_shift) if hi_shift < 32 else 0

    def ctz(v: int, width: int) -> int:
        return width if v == 0 else (v & -v).bit_length() - 1

    def cto(v: int, width: int) -> int:
        inv = (~v) & ((1 << width) - 1)
        return ctz(inv, width)

    upper_w = max(0, 32 - hi_shift)
    return {
        "t1_fixed_const_hex": f"0x{t1_const:08x}",
        "t2_round1_const_hex": f"0x{t2_0:08x}",
        "c_e1_hex": f"0x{c_e1:08x}",
        "c_a1_hex": f"0x{c_a1:08x}",
        "w0_fixed_outside_slice_hex": f"0x{w0_fixed:08x}",
        "effective_e1_from_offset_hex": f"0x{eff_e1_slice:0{(m + 3) // 4}x}",
        "effective_a1_from_offset_hex": f"0x{eff_a1_slice:0{(m + 3) // 4}x}",
        "effective_e1_ctz": ctz(eff_e1_slice, m),
        "effective_a1_ctz": ctz(eff_a1_slice, m),
        "upper_e1_hex": f"0x{upper_e1:x}",
        "upper_a1_hex": f"0x{upper_a1:x}",
        "upper_e1_trailing_ones": cto(upper_e1, upper_w),
        "upper_a1_trailing_ones": cto(upper_a1, upper_w),
    }


def run_sha256_slice_anf(
    base_words: np.ndarray,
    bit_offset: int,
    m: int,
    max_rounds: int,
    include_per_bit_regs: tuple[str, ...] = ("a", "e", "h"),
) -> dict[str, Any]:
    """Run exact ANF extraction across all 2^m assignments to W[0][bit_offset .. bit_offset+m-1]."""
    t0 = time.perf_counter()
    n_inputs = 1 << m
    blocks = np.repeat(base_words[None, :], n_inputs, axis=0)
    slice_mask = np.uint32(((1 << m) - 1) << bit_offset)
    vals = np.arange(n_inputs, dtype=np.uint32) << np.uint32(bit_offset)
    blocks[:, 0] = (blocks[:, 0] & (~slice_mask)) | vals

    t_comp0 = time.perf_counter()
    traces = compress_trace_no_ff(blocks, max_rounds=max_rounds)
    comp_s = time.perf_counter() - t_comp0

    weights = popcount_indices(n_inputs)
    # Build index map converting words_to_bits (MSB-first per word) to LSB=0 per register
    lsb_cols_by_reg = {
        reg: np.array([reg_i * 32 + (31 - k) for k in range(32)], dtype=np.int32)
        for reg_i, reg in enumerate(REG_NAMES)
    }

    # Verify MSB-first -> LSB=0 alignment against direct shift on Round 1
    bits_r1_check = words_to_bits(traces[0])
    for reg_i, reg in enumerate(REG_NAMES):
        for k in (0, 1, 15, 31):
            direct = ((traces[0][:, reg_i] >> np.uint32(k)) & np.uint32(1)).astype(np.uint8)
            assert np.array_equal(bits_r1_check[:, lsb_cols_by_reg[reg][k]], direct)

    fmt_s = 0.0
    rounds_out: list[dict[str, Any]] = []
    saved_anf_e: dict[int, np.ndarray] = {}
    saved_anf_a: dict[int, np.ndarray] = {}

    for r in range(1, max_rounds + 1):
        bits = words_to_bits(traces[r - 1])
        tf0 = time.perf_counter()
        anf = fast_mobius_transform(bits)
        fmt_s += time.perf_counter() - tf0

        # Verify FMT involution on Round 1 and final round
        if r in (1, max_rounds):
            assert np.array_equal(fast_mobius_transform(anf), bits)

        # Verify Feistel 3-round shift invariants: h_r == e_{r-3} and d_r == a_{r-3}
        saved_anf_e[r] = anf[:, lsb_cols_by_reg["e"]]
        saved_anf_a[r] = anf[:, lsb_cols_by_reg["a"]]
        if r >= 4:
            assert np.array_equal(anf[:, lsb_cols_by_reg["h"]], saved_anf_e[r - 3])
            assert np.array_equal(anf[:, lsb_cols_by_reg["d"]], saved_anf_a[r - 3])

        raw_deg, mono = analyze_anf_columns(anf, weights, m)

        regs_summary: dict[str, Any] = {}
        for reg in REG_NAMES:
            cols = lsb_cols_by_reg[reg]
            entry = summarize_bit_group(raw_deg[cols], mono[cols], m)
            if reg in include_per_bit_regs:
                entry["bit_degrees_raw_lsb0"] = [int(v) for v in raw_deg[cols]]
                entry["bit_degrees_nonneg_lsb0"] = [int(max(v, 0)) for v in raw_deg[cols]]
                entry["bit_monomials_lsb0"] = [int(v) for v in mono[cols]]
            regs_summary[reg] = entry

        frontier_cols = np.concatenate([lsb_cols_by_reg["a"], lsb_cols_by_reg["e"]])
        frontier_summary = summarize_bit_group(raw_deg[frontier_cols], mono[frontier_cols], m)
        full_state_summary = summarize_bit_group(raw_deg, mono, m)

        rounds_out.append({
            "round": r,
            "registers": regs_summary,
            "active_frontier_a_e": frontier_summary,
            "full_state_256b": full_state_summary,
        })

    # Verify Round-1 exact constant-addition degree theorem on e_1 and a_1
    eff = round1_effective_constants(int(base_words[0]), bit_offset, m)
    for reg_key, ctz_key, cto_key in (
        ("e", "effective_e1_ctz", "upper_e1_trailing_ones"),
        ("a", "effective_a1_ctz", "upper_a1_trailing_ones"),
    ):
        t = int(eff[ctz_key])
        q = int(eff[cto_key])
        got_degs = rounds_out[0]["registers"][reg_key]["bit_degrees_nonneg_lsb0"]
        for k in range(32):
            if k < bit_offset:
                assert got_degs[k] == 0, f"Expected bit {k} of {reg_key}_1 constant"
            else:
                rel = k - bit_offset
                if t >= m:
                    exp_d = 1 if rel < m else 0
                elif rel < t:
                    exp_d = 1
                elif rel < m:
                    exp_d = max(1, rel - t)
                elif rel <= m + q:
                    # Single carry-out bit of degree (m - t) ripples through q trailing 1s and stops at first 0
                    exp_d = m - t
                else:
                    exp_d = 0
                assert got_degs[k] == exp_d, (
                    f"R1 {reg_key}[{k}] mismatch (offset={bit_offset}, m={m}, t={t}, q={q}): "
                    f"got {got_degs[k]}, expected {exp_d}"
                )

    total_s = time.perf_counter() - t0
    return {
        "m": m,
        "num_inputs": n_inputs,
        "w0_bit_range_lsb0": [bit_offset, bit_offset + m - 1],
        "max_rounds": max_rounds,
        "ideal_random_boolean": {
            "expected_monomials": float(1 << (m - 1)),
            "std_monomials": float(2.0 ** ((m - 2) / 2.0)),
            "prob_deg_m": 0.5,
            "prob_deg_m_minus_1": round(0.5 * (1.0 - 2.0 ** (-m)), 8),
            "prob_deg_le_m_minus_2": float(2.0 ** (-(m + 1))),
        },
        "round1_constants": eff,
        "round1_degree_formula_verified": True,
        "feistel_shift_invariants_verified": max_rounds >= 4,
        "timing_s": {
            "compression": round(comp_s, 4),
            "fmt_total": round(fmt_s, 4),
            "total": round(total_s, 4),
        },
        "rounds": rounds_out,
    }


def run_task3_linearization_table(n: int = 256) -> dict[str, Any]:
    """Task 3: Exact monomial count and linearization Gaussian elimination complexity."""
    degrees = [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 64, 128]
    omega_classical = 3.0
    omega_strassen = 2.807
    omega_strassen_exact = math.log2(7.0)

    rows = []
    for d in degrees:
        m_exact = sum(math.comb(n, i) for i in range(d + 1))
        log2_m = math.log2(m_exact)
        rows.append({
            "degree": d,
            "monomials_exact": str(m_exact),
            "monomials_sci": f"{m_exact:.4e}",
            "log2_M": round(log2_m, 4),
            "gauss_omega_3_log2": round(omega_classical * log2_m, 4),
            "gauss_omega_2_807_log2": round(omega_strassen * log2_m, 4),
            "gauss_log2_7_log2": round(omega_strassen_exact * log2_m, 4),
            "exceeds_2_128_vars": log2_m >= 128.0,
            "exceeds_2_256_omega3": omega_classical * log2_m >= 256.0,
            "exceeds_2_256_omega2_807": omega_strassen * log2_m >= 256.0,
        })

    # Find exact crossover degrees
    cross_omega3_256 = None
    cross_omega2807_256 = None
    cross_vars_128 = None
    cross_omega3_128 = None
    running = 0
    for d in range(n + 1):
        running += math.comb(n, d)
        l2 = math.log2(running)
        if cross_omega3_128 is None and omega_classical * l2 >= 128.0:
            cross_omega3_128 = {"degree": d, "log2_M": round(l2, 4), "gauss_omega_3_log2": round(omega_classical * l2, 4)}
        if cross_omega3_256 is None and omega_classical * l2 >= 256.0:
            cross_omega3_256 = {"degree": d, "log2_M": round(l2, 4), "gauss_omega_3_log2": round(omega_classical * l2, 4)}
        if cross_omega2807_256 is None and omega_strassen * l2 >= 256.0:
            cross_omega2807_256 = {"degree": d, "log2_M": round(l2, 4), "gauss_omega_2_807_log2": round(omega_strassen * l2, 4)}
        if cross_vars_128 is None and l2 >= 128.0:
            cross_vars_128 = {"degree": d, "log2_M": round(l2, 4)}

    m_255 = (1 << n) - 1
    m_256 = 1 << n

    return {
        "n_variables": n,
        "omega_classical": omega_classical,
        "omega_strassen": omega_strassen,
        "omega_strassen_exact_log2_7": round(omega_strassen_exact, 6),
        "rows": rows,
        "saturation_reference": {
            "d_255_log2_M": round(math.log2(m_255), 10),
            "d_255_exact_note": "2^256 - 1 (maximum algebraic degree of any balanced 256-variable Boolean function / bijection)",
            "d_256_log2_M": float(math.log2(m_256)),
            "d_256_exact_note": "2^256 (absolute upper bound; full truth table over GF(2)^256)",
            "unrestricted_random_bit_deg": "P(deg=256) = 1/2, P(deg=255) = 1/2 * (1 - 2^-256), E[deg] ≈ 255.5",
            "balanced_random_bit_deg": "P(deg=256) = 0, P(deg=255) ≈ 1 - 2^-256 (max degree 255)",
        },
        "crossovers": {
            "gauss_omega_3_exceeds_2_128": cross_omega3_128,
            "gauss_omega_3_exceeds_2_256": cross_omega3_256,
            "gauss_omega_2_807_exceeds_2_256": cross_omega2807_256,
            "monomials_M_exceeds_2_128": cross_vars_128,
        },
    }


def print_slice_summary(title: str, data: dict[str, Any]) -> None:
    m = data["m"]
    lo, hi = data["w0_bit_range_lsb0"]
    ideal = data["ideal_random_boolean"]["expected_monomials"]
    eff = data["round1_constants"]
    print(f"\n=== {title} (m={m}, W[0] bits {lo}..{hi}, N={data['num_inputs']:,}, ideal mono={ideal:,.0f}) ===")
    print(
        f"  R1 effective consts: e1_eff={eff['effective_e1_from_offset_hex']} (ctz={eff['effective_e1_ctz']}), "
        f"a1_eff={eff['effective_a1_from_offset_hex']} (ctz={eff['effective_a1_ctz']}) | "
        f"time={data['timing_s']['total']:.3f}s (comp={data['timing_s']['compression']:.3f}s, fmt={data['timing_s']['fmt_total']:.3f}s)"
    )
    print(
        f"  {'Rnd':>3} | {'a max/med/mean':>16} | {'a=m':>4} | {'a mono (ratio)':>15} | "
        f"{'e max/med/mean':>16} | {'e=m':>4} | {'e mono (ratio)':>15} | "
        f"{'h max/med/mean':>16} | {'aUe max/med/mono':>19}"
    )
    print("  " + "-" * 138)
    for row in data["rounds"]:
        r = row["round"]
        a = row["registers"]["a"]
        e = row["registers"]["e"]
        h = row["registers"]["h"]
        fr = row["active_frontier_a_e"]
        print(
            f"  R{r:<2} | {a['max_deg']:>2}/{a['median_deg']:>4.1f}/{a['mean_deg']:>6.2f}   | "
            f"{a['count_deg_m']:>2}/32 | {a['mean_monomials']:>7.1f} ({a['monomial_density_vs_ideal']:.3f}) | "
            f"{e['max_deg']:>2}/{e['median_deg']:>4.1f}/{e['mean_deg']:>6.2f}   | "
            f"{e['count_deg_m']:>2}/32 | {e['mean_monomials']:>7.1f} ({e['monomial_density_vs_ideal']:.3f}) | "
            f"{h['max_deg']:>2}/{h['median_deg']:>4.1f}/{h['mean_deg']:>6.2f}   | "
            f"{fr['max_deg']:>2}/{fr['median_deg']:>4.1f}/{fr['mean_monomials']:>7.1f} ({fr['monomial_density_vs_ideal']:.3f})"
        )
    print("  R1 bit degrees (LSB=0 -> MSB=31):")
    for reg in ("e", "a"):
        print(f"    {reg}_1: {data['rounds'][0]['registers'][reg]['bit_degrees_nonneg_lsb0']}")
    print("  R2 bit degrees (LSB=0 -> MSB=31):")
    for reg in ("e", "a"):
        print(f"    {reg}_2: {data['rounds'][1]['registers'][reg]['bit_degrees_nonneg_lsb0']}")


def main() -> None:
    t_all = time.perf_counter()

    # Verify imported constants match length expectations without hardcoding values
    assert len(INIT_STATE) == 8 and len(ROUND_CONSTS) == 64

    # Task 1
    task1 = run_task1_atomic_verification()
    print("[TASK 1] Atomic SHA-256 Operations (FMT over GF(2) + SymPy cross-check)")
    print(f"  Ch(e,f,g)  : {task1['ch']['anf']}  (SymPy: {task1['ch']['sympy_anf']}) | deg={task1['ch']['degree']} | mono={task1['ch']['monomial_count']}")
    print(f"  Maj(a,b,c) : {task1['maj']['anf']} (SymPy: {task1['maj']['sympy_anf']}) | deg={task1['maj']['degree']} | mono={task1['maj']['monomial_count']}")
    print("  6-bit addition s = (x + y) mod 2^6 (m=12, N=4,096):")
    for row in task1["add6_var_var"]["bits"]:
        extra = f" | ANF: {row['anf_expr']}" if "anf_expr" in row else ""
        print(f"    s_{row['bit']}: deg={row['degree']} | monomials={row['monomial_count']:>2} | by_deg={row['terms_by_degree']}{extra}")
    c8 = task1["add8_var_const"]
    print("  8-bit add-const s = (x + c) mod 2^8 (m=8, all 256 constants):")
    for label in ("c_0xFF", "c_0x01", "c_0x80", "c_0x00"):
        info = c8[label]
        print(f"    {label}: deg={info['degrees_lsb0']} (max={info['max_deg']}, mean={info['mean_deg']:.4f}) | mono={info['monomials_lsb0']} (sum={info['total_monomials']})")
    all256 = c8["all_256_constants"]
    print(f"    Avg (256): per-bit deg={all256['per_bit_mean_deg_lsb0']}")
    print(f"    Avg (256): per-bit mono={all256['per_bit_mean_monomials_lsb0']}")
    print(f"    Overall mean bit deg={all256['overall_mean_bit_deg']:.6f} | mean word max deg={all256['overall_mean_word_max_deg']:.6f} | max-deg dist={all256['word_max_deg_distribution']}")
    print(f"    Densest constant(s): {all256['densest_constants']} (total monomials={all256['densest_constant_total_monomials']})")

    # Task 2
    seed = 1337
    rng = np.random.default_rng(seed)
    base_words = rng.integers(0, 1 << 32, size=16, dtype=np.uint64).astype(np.uint32)
    print(f"\n[TASK 2] Base block (np.random.default_rng({seed})) W[0..15]:")
    print("  " + " ".join(f"{int(w):08x}" for w in base_words))

    slice_a_m12 = run_sha256_slice_anf(base_words, bit_offset=0, m=12, max_rounds=6)
    slice_b_m12 = run_sha256_slice_anf(base_words, bit_offset=20, m=12, max_rounds=6)
    slice_a_m14 = run_sha256_slice_anf(base_words, bit_offset=0, m=14, max_rounds=5)

    print_slice_summary("Slice A — Low bits", slice_a_m12)
    print_slice_summary("Slice B — High bits", slice_b_m12)
    print_slice_summary("Higher-ceiling check — Low bits", slice_a_m14)

    # Task 3
    task3 = run_task3_linearization_table(n=256)
    print("\n[TASK 3] Linearization Complexity Blowup (n = 256 variables)")
    print(f"  {'d':>3} | {'M = sum C(256,i)':>14} | {'log2(M)':>9} | {'3*log2(M)':>10} | {'2.807*log2(M)':>13} | {'log2(7)*log2(M)':>15}")
    print("  " + "-" * 78)
    for row in task3["rows"]:
        print(
            f"  {row['degree']:>3} | {row['monomials_sci']:>14} | {row['log2_M']:>9.4f} | "
            f"{row['gauss_omega_3_log2']:>10.4f} | {row['gauss_omega_2_807_log2']:>13.4f} | {row['gauss_log2_7_log2']:>15.4f}"
        )
    print(f"  Crossovers: {task3['crossovers']}")

    out_path = os.path.join(SCRIPT_DIR, "track3_results.json")
    payload = {
        "metadata": {
            "script": "track3_anf_degree.py",
            "feed_forward": False,
            "base_block_rng": f"numpy.random.default_rng({seed}).integers(0, 1<<32, size=16, dtype=uint64).astype(uint32)",
            "seed": seed,
            "base_block_words_hex": [f"0x{int(w):08x}" for w in base_words],
            "total_runtime_s": round(time.perf_counter() - t_all, 4),
            "degree_convention": "raw_degrees uses -1 for identically zero polynomial (-inf), 0 for constant 1, 1..m otherwise; aggregate summary stats clamp -1 to 0 while reporting exact const_zero_bits and const_one_bits.",
        },
        "task1_atomic_verification": task1,
        "task2_sha256_anf_growth": {
            "slice_a_m12_bits_0_11": slice_a_m12,
            "slice_b_m12_bits_20_31": slice_b_m12,
            "slice_a_m14_bits_0_13": slice_a_m14,
        },
        "task3_linearization_n256": task3,
    }
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2)
    print(f"\n[SAVED] {out_path} (total runtime: {payload['metadata']['total_runtime_s']:.3f}s)")


if __name__ == "__main__":
    main()

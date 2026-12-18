"""Track 2: Differential Cryptanalysis Proof for Reduced-Round SHA-256 (feed_forward=False).

Conventions:
- Bit numbering for EVERY 32-bit register word (a, b, c, d, e, f, g, h): LSB = 0, MSB = 31.
- Mapping from part2.words_to_bits (shape (N, 256), MSB-first per word) to (word_idx, lsb_bit):
    flat_idx = word_idx * 32 + (31 - lsb_bit),  word_idx in 0..7 -> (a, b, c, d, e, f, g, h).
- State indexing:
    State 0 = (a_0, ..., h_0) = IV (INIT_STATE unless randomized).
    Round index r in {0, ..., R-1} (1-based round R_num = r + 1) transforms state r -> state r + 1
    using round constant K[r] and message word W[r]:
        Sigma1_r = ROR(e_r, 6) ^ ROR(e_r, 11) ^ ROR(e_r, 25)
        Ch_r     = (e_r & f_r) ^ (~e_r & g_r)
        t1_r     = (h_r + Sigma1_r + Ch_r + K[r] + W[r]) mod 2^32
        Sigma0_r = ROR(a_r, 2) ^ ROR(a_r, 13) ^ ROR(a_r, 22)
        Maj_r    = (a_r & b_r) ^ (a_r & c_r) ^ (b_r & c_r)
        t2_r     = (Sigma0_r + Maj_r) mod 2^32
        (a_{r+1}, b_{r+1}, c_{r+1}, d_{r+1}, e_{r+1}, f_{r+1}, g_{r+1}, h_{r+1})
            = (t1_r + t2_r, a_r, b_r, c_r, d_r + t1_r, e_r, f_r, g_r).
- Input difference: DELTA_W0 = 0x80000000 (MSB of W[0], bit 31 in LSB=0 numbering), all other W[i] equal.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
import os
import sys
import time
import numpy as np

INTERMEDIATE_DIR = os.path.dirname(os.path.abspath(__file__))
if INTERMEDIATE_DIR not in sys.path:
    sys.path.insert(0, INTERMEDIATE_DIR)

from sha256_lab_part1 import INIT_STATE, ROUND_CONSTS  # noqa: E402
from sha256_lab_part2 import (  # noqa: E402
    CONST_U32,
    DELTA_W0,
    INIT_U32,
    compress_trace_no_ff,
    ror_vec,
    words_to_bits,
)

REG_NAMES = ("a", "b", "c", "d", "e", "f", "g", "h")
N_PAIRS = 200_000
MAX_ROUNDS = 8
SEED = 202604
OUT_JSON = os.path.join(INTERMEDIATE_DIR, "track2_results.json")


def sigma0_vec(x: np.ndarray) -> np.ndarray:
    return ror_vec(x, 2) ^ ror_vec(x, 13) ^ ror_vec(x, 22)


def sigma1_vec(x: np.ndarray) -> np.ndarray:
    return ror_vec(x, 6) ^ ror_vec(x, 11) ^ ror_vec(x, 25)


def ch_vec(e: np.ndarray, f: np.ndarray, g: np.ndarray) -> np.ndarray:
    return (e & f) ^ ((~e) & g)


def maj_vec(a: np.ndarray, b: np.ndarray, c: np.ndarray) -> np.ndarray:
    return (a & b) ^ (a & c) ^ (b & c)


def bit_probs_lsb(word_diff: np.ndarray) -> np.ndarray:
    """Return shape (32,) float64 array of flip probabilities indexed by LSB=0..MSB=31."""
    n = word_diff.shape[0]
    shifts = np.arange(32, dtype=np.uint32)
    # Process in chunks to keep peak memory small
    counts = np.zeros(32, dtype=np.int64)
    chunk = 50_000
    for start in range(0, n, chunk):
        sl = word_diff[start : start + chunk, None]
        counts += ((sl >> shifts) & np.uint32(1)).sum(axis=0, dtype=np.int64)
    return counts / float(n)


def state_bit_probs_lsb(state_diff: np.ndarray) -> np.ndarray:
    """Return shape (8, 32) flip probabilities [reg_idx, lsb_bit] using words_to_bits."""
    n = state_diff.shape[0]
    counts = np.zeros((8, 32), dtype=np.int64)
    chunk = 50_000
    for start in range(0, n, chunk):
        bits_msb = words_to_bits(state_diff[start : start + chunk]).reshape(-1, 8, 32)
        counts += bits_msb[:, :, ::-1].sum(axis=0, dtype=np.int64)
    return counts / float(n)


def get_bit(arr: np.ndarray, bit_lsb: int) -> np.ndarray:
    return ((arr >> np.uint32(bit_lsb)) & np.uint32(1)).astype(np.uint8)


def compress_trace_custom_iv(
    blocks_u32: np.ndarray,
    iv_u32: np.ndarray,
    max_rounds: int,
    capture_intermediates: bool = False,
) -> tuple[list[np.ndarray], list[dict[str, np.ndarray]]]:
    """Vectorized SHA-256 compression (feed_forward=False) supporting per-pair IVs."""
    n = blocks_u32.shape[0]
    assert iv_u32.shape == (n, 8) and iv_u32.dtype == np.uint32
    assert len(CONST_U32) == len(ROUND_CONSTS) == 64
    with np.errstate(over="ignore"):
        w = [blocks_u32[:, i].copy() for i in range(16)]
        for i in range(16, max_rounds):
            s0 = ror_vec(w[i - 15], 7) ^ ror_vec(w[i - 15], 18) ^ (w[i - 15] >> np.uint32(3))
            s1 = ror_vec(w[i - 2], 17) ^ ror_vec(w[i - 2], 19) ^ (w[i - 2] >> np.uint32(10))
            w.append(w[i - 16] + s0 + w[i - 7] + s1)

        a = iv_u32[:, 0].copy()
        b = iv_u32[:, 1].copy()
        c = iv_u32[:, 2].copy()
        d = iv_u32[:, 3].copy()
        e = iv_u32[:, 4].copy()
        f = iv_u32[:, 5].copy()
        g = iv_u32[:, 6].copy()
        h = iv_u32[:, 7].copy()

        traces: list[np.ndarray] = []
        inters: list[dict[str, np.ndarray]] = []
        for r in range(max_rounds):
            s1 = sigma1_vec(e)
            ch = ch_vec(e, f, g)
            t1 = h + s1 + ch + CONST_U32[r] + w[r]
            s0 = sigma0_vec(a)
            mj = maj_vec(a, b, c)
            t2 = s0 + mj
            if capture_intermediates:
                inters.append(
                    {
                        "a_in": a.copy(),
                        "b_in": b.copy(),
                        "c_in": c.copy(),
                        "d_in": d.copy(),
                        "e_in": e.copy(),
                        "f_in": f.copy(),
                        "g_in": g.copy(),
                        "h_in": h.copy(),
                        "w_r": w[r].copy(),
                        "sigma1": s1,
                        "ch": ch,
                        "t1": t1,
                        "sigma0": s0,
                        "maj": mj,
                        "t2": t2,
                    }
                )
            h, g, f, e, d, c, b, a = g, f, e, d + t1, c, b, a, t1 + t2
            traces.append(np.stack((a, b, c, d, e, f, g, h), axis=1))
    return traces, inters


def piling_up_prob(probs: list[float]) -> float:
    """Predict P(XOR X_i = 1) assuming independent Bernoulli(p_i) terms."""
    corr = 1.0
    for p in probs:
        corr *= 1.0 - 2.0 * p
    return 0.5 * (1.0 - corr)


def exact_uniform_add_bit_probs(deltas: list[int]) -> list[Fraction]:
    """Exact P(((V + delta) ^ V)[k] = 1) averaged over equiprobable 32-bit modular deltas."""
    mod32 = 1 << 32
    m = len(deltas)
    out: list[Fraction] = []
    for k in range(32):
        pow_k = 1 << k
        total = Fraction(0, 1)
        for d in deltas:
            dm = d % mod32
            low = dm & (pow_k - 1)
            dk = (dm >> k) & 1
            carry_p = Fraction(low, pow_k)
            total += carry_p if dk == 0 else (1 - carry_p)
        out.append(total / m)
    return out


def exact_e3_bit0_prob(msb_flip: int) -> dict:
    """Exact analytical P(Delta e_3[0] = 1) over uniform V in [0, 2^25) and 8 equiprobable signs.

    Delta e_2 modular diff is delta = s6*2^6 + s20*2^20 + s25*2^25 + msb_flip*2^31 (mod 2^32).
    Delta e_3[0] = Delta e_2[6] ^ Delta e_2[11] ^ Delta e_2[25]
                 = ((V + delta) ^ V)[6] ^ ((V + delta) ^ V)[11] ^ ((V + delta) ^ V)[25].
    Depends only on V mod 2^25. For each delta, compute exact count of V in [0, 2^25) where
    the carry parities c_6 ^ c_11 ^ c_25 differ from 0 (since d_6 ^ d_11 ^ d_25 adds a fixed bit).
    """
    mod25 = 1 << 25
    mod11 = 1 << 11
    n_blocks = mod25 // mod11  # 2^14 = 16384 blocks of length 2^11
    mod32 = 1 << 32
    total_e3_b0 = Fraction(0, 1)
    total_b11 = Fraction(0, 1)
    total_b25_eq0 = Fraction(0, 1)
    total_both = Fraction(0, 1)  # P(Delta e_2[11] = 1 AND Delta e_2[25] = 0)
    signs = (-1, 1)
    for s6 in signs:
        for s20 in signs:
            for s25 in signs:
                d = (s6 * (1 << 6) + s20 * (1 << 20) + s25 * (1 << 25) + msb_flip * (1 << 31)) % mod32
                d11 = d % mod11
                d25 = d % mod25
                dk6 = (d >> 6) & 1
                dk11 = (d >> 11) & 1
                dk25 = (d >> 25) & 1
                # c_6 is always 0 since d is divisible by 2^6
                assert (d & ((1 << 6) - 1)) == 0 and dk6 == 1
                # Count V in [0, 2^25) classified by (c_11, c_25)
                # c_11 = 1 iff (V mod 2^11) >= 2^11 - d11
                # c_25 = 1 iff V >= 2^25 - d25
                thresh11 = mod11 - d11
                thresh25 = mod25 - d25
                full_blocks_low = thresh25 // mod11
                rem = thresh25 % mod11
                # In [0, thresh25): c_25 = 0
                c25_0_c11_0 = full_blocks_low * thresh11 + min(rem, thresh11)
                c25_0_c11_1 = full_blocks_low * d11 + max(0, rem - thresh11)
                # In [thresh25, 2^25): c_25 = 1
                rem_blocks_hi = n_blocks - full_blocks_low - (1 if rem > 0 else 0)
                if rem > 0:
                    part_c11_0 = max(0, thresh11 - rem)
                    part_c11_1 = min(d11, mod11 - rem)
                else:
                    part_c11_0 = 0
                    part_c11_1 = 0
                c25_1_c11_0 = rem_blocks_hi * thresh11 + part_c11_0
                c25_1_c11_1 = rem_blocks_hi * d11 + part_c11_1
                assert c25_0_c11_0 + c25_0_c11_1 + c25_1_c11_0 + c25_1_c11_1 == mod25

                counts = {
                    (0, 0): c25_0_c11_0,
                    (1, 0): c25_0_c11_1,
                    (0, 1): c25_1_c11_0,
                    (1, 1): c25_1_c11_1,
                }
                for (c11, c25), cnt in counts.items():
                    de11 = dk11 ^ c11
                    de25 = dk25 ^ c25
                    de3_0 = 1 ^ de11 ^ de25
                    frac = Fraction(cnt, 8 * mod25)
                    if de3_0 == 1:
                        total_e3_b0 += frac
                    if de11 == 1:
                        total_b11 += frac
                    if de25 == 0:
                        total_b25_eq0 += frac
                    if de11 == 1 and de25 == 0:
                        total_both += frac

    cov = total_both - total_b11 * total_b25_eq0
    return {
        "p_de2_11_exact": str(total_b11),
        "p_de2_11_float": float(total_b11),
        "p_de2_25_eq1_exact": str(1 - total_b25_eq0),
        "p_de2_25_eq1_float": float(1 - total_b25_eq0),
        "p_de2_25_eq0_exact": str(total_b25_eq0),
        "p_de2_25_eq0_float": float(total_b25_eq0),
        "p_joint_11eq1_25eq0_exact": str(total_both),
        "p_joint_11eq1_25eq0_float": float(total_both),
        "p_indep_prod_float": float(total_b11 * total_b25_eq0),
        "covariance_exact": str(cov),
        "covariance_float": float(cov),
        "p_e3_bit0_exact": str(total_e3_b0),
        "p_e3_bit0_float": float(total_e3_b0),
        "bias_e3_bit0_pp": abs(float(total_e3_b0) - 0.5) * 100.0,
    }


def phi_corr(x: np.ndarray, y: np.ndarray) -> float:
    xf = x.astype(np.float64)
    yf = y.astype(np.float64)
    sx = xf.std()
    sy = yf.std()
    if sx == 0.0 or sy == 0.0:
        return 0.0
    return float(np.mean((xf - xf.mean()) * (yf - yf.mean())) / (sx * sy))


def active_register_mask(round_num: int) -> list[bool]:
    """Registers that structurally depend on W[0] at 1-based round_num (a..h)."""
    if round_num == 1:
        return [True, False, False, False, True, False, False, False]
    if round_num == 2:
        return [True, True, False, False, True, True, False, False]
    if round_num == 3:
        return [True, True, True, False, True, True, True, False]
    return [True] * 8


def popcount_words_u32(arr_u32: np.ndarray) -> np.ndarray:
    lut = np.array([bin(i).count("1") for i in range(256)], dtype=np.uint8)
    raw = arr_u32.view(np.uint8).reshape(arr_u32.shape[0], -1)
    return lut[raw].sum(axis=1)


def main() -> None:
    t_start = time.perf_counter()
    rng = np.random.default_rng(SEED)
    se_pp = 50.0 / math.sqrt(N_PAIRS)
    results: dict = {
        "config": {
            "bit_numbering": "LSB = 0, MSB = 31 per 32-bit register word (a, b, c, d, e, f, g, h)",
            "flat_msb_to_lsb_formula": "flat_idx = word_idx * 32 + (31 - lsb_bit)",
            "delta_w0_hex": f"0x{int(DELTA_W0):08x}",
            "feed_forward": False,
            "n_pairs": N_PAIRS,
            "max_rounds": MAX_ROUNDS,
            "seed": SEED,
            "bernoulli_1sigma_pp": round(se_pp, 6),
            "bernoulli_3sigma_pp": round(3.0 * se_pp, 6),
        }
    }

    print("=" * 88)
    print("TRACK 2: DIFFERENTIAL CRYPTANALYSIS PROOF (REDUCED-ROUND SHA-256, feed_forward=False)")
    print(f"Bit numbering: LSB = 0, MSB = 31 | DELTA_W0 = 0x{int(DELTA_W0):08x} | N = {N_PAIRS:,} | 1σ = {se_pp:.4f} pp")
    print("=" * 88)

    # ------------------------------------------------------------------
    # TASK 1: MSB Modular-Addition Zero-Carry Lemma
    # ------------------------------------------------------------------
    xs8 = np.arange(256, dtype=np.uint16)[:, None]
    ys8 = np.arange(256, dtype=np.uint16)[None, :]
    lhs8 = ((xs8 ^ 0x80) + ys8) & 0xFF
    rhs8 = ((xs8 + ys8) & 0xFF) ^ 0x80
    exc8 = int(np.count_nonzero(lhs8 != rhs8))
    assert exc8 == 0, f"8-bit lemma failed with {exc8} exceptions"

    x32 = rng.integers(0, 1 << 32, size=N_PAIRS, dtype=np.uint64).astype(np.uint32)
    y32 = rng.integers(0, 1 << 32, size=N_PAIRS, dtype=np.uint64).astype(np.uint32)
    with np.errstate(over="ignore"):
        lhs32 = (x32 ^ DELTA_W0) + y32
        rhs32 = (x32 + y32) ^ DELTA_W0
    exc32 = int(np.count_nonzero(lhs32 != rhs32))
    assert exc32 == 0, f"32-bit lemma failed with {exc32} exceptions"

    # Also test modular subtraction equivalence: (x ^ 2^31) == (x + 2^31) mod 2^32
    with np.errstate(over="ignore"):
        xor_add_exc32 = int(np.count_nonzero((x32 ^ DELTA_W0) != (x32 + DELTA_W0)))
    assert xor_add_exc32 == 0

    results["task1_msb_zero_carry_lemma"] = {
        "exhaustive_8bit_pairs": 256 * 256,
        "exhaustive_8bit_exceptions": exc8,
        "random_32bit_pairs": N_PAIRS,
        "random_32bit_exceptions": exc32,
        "xor_equals_add_2p31_exceptions": xor_add_exc32,
        "verified": True,
    }
    print("\n[TASK 1] MSB Modular-Addition Zero-Carry Lemma")
    print(f"  8-bit exhaustive (256 x 256 = 65,536 pairs): {exc8} exceptions  [PASS]")
    print(f"  32-bit random ({N_PAIRS:,} pairs, 0x80000000):  {exc32} exceptions  [PASS]")
    print(f"  32-bit (x ^ 2^31) == (x + 2^31) mod 2^32:    {xor_add_exc32} exceptions  [PASS]")

    # ------------------------------------------------------------------
    # Generate N_PAIRS random 512-bit blocks and run traces (Fixed IV)
    # ------------------------------------------------------------------
    x1 = rng.integers(0, 1 << 32, size=(N_PAIRS, 16), dtype=np.uint64).astype(np.uint32)
    x2 = x1.copy()
    x2[:, 0] ^= DELTA_W0

    # Reference trace from part2.compress_trace_no_ff
    traces1_ref = compress_trace_no_ff(x1, MAX_ROUNDS)
    traces2_ref = compress_trace_no_ff(x2, MAX_ROUNDS)

    # Custom-IV instrumented trace for rounds 1..4 to capture internals (verified identical to ref)
    fixed_iv_mat = np.broadcast_to(INIT_U32[None, :], (N_PAIRS, 8)).copy()
    traces1_inst, inter1 = compress_trace_custom_iv(x1, fixed_iv_mat, 4, capture_intermediates=True)
    traces2_inst, inter2 = compress_trace_custom_iv(x2, fixed_iv_mat, 4, capture_intermediates=True)
    for r in range(4):
        assert np.array_equal(traces1_inst[r], traces1_ref[r]), f"Mismatch traces1 at R={r+1}"
        assert np.array_equal(traces2_inst[r], traces2_ref[r]), f"Mismatch traces2 at R={r+1}"

    # Verify words_to_bits MSB-first -> LSB-first reversal on slice
    sample_diff = traces1_ref[5][:1000] ^ traces2_ref[5][:1000]
    bits_msb = words_to_bits(sample_diff).reshape(1000, 8, 32)
    for wi in range(8):
        for b in (0, 6, 12, 24, 30, 31):
            assert np.array_equal(bits_msb[:, wi, 31 - b], get_bit(sample_diff[:, wi], b))

    # ------------------------------------------------------------------
    # TASK 2: Exact Deterministic & Probabilistic Trace for R1 and R2
    # ------------------------------------------------------------------
    iv_msbs = {REG_NAMES[i]: int((INIT_STATE[i] >> 31) & 1) for i in range(8)}
    iv_hex = {REG_NAMES[i]: f"0x{INIT_STATE[i]:08x}" for i in range(8)}
    # Round 2 (r=1) actual inputs are f_1 = e_0, g_1 = f_0, b_1 = a_0, c_1 = b_0
    f1_xor_g1_msb = iv_msbs["e"] ^ iv_msbs["f"]
    b1_xor_c1_msb = iv_msbs["a"] ^ iv_msbs["b"]
    # Also compute INIT_STATE raw f_0^g_0 and b_0^c_0 to document the subscript distinction clearly
    f0_xor_g0_msb = iv_msbs["f"] ^ iv_msbs["g"]
    b0_xor_c0_msb = iv_msbs["b"] ^ iv_msbs["c"]

    assert np.all(inter1[1]["f_in"] == INIT_U32[4]) and np.all(inter1[1]["g_in"] == INIT_U32[5])
    assert np.all(inter1[1]["b_in"] == INIT_U32[0]) and np.all(inter1[1]["c_in"] == INIT_U32[1])

    def summarize_word_diff(name: str, w1: np.ndarray, w2: np.ndarray) -> dict:
        probs = bit_probs_lsb(w1 ^ w2)
        always_1 = [int(b) for b in range(32) if probs[b] == 1.0]
        always_0 = [int(b) for b in range(32) if probs[b] == 0.0]
        prob_bits = {int(b): round(float(probs[b]), 6) for b in range(32) if 0.0 < probs[b] < 1.0}
        return {
            "name": name,
            "always_1_bits_lsb": always_1,
            "always_0_bits_lsb": always_0,
            "nonzero_flip_bits_lsb": [int(b) for b in range(32) if probs[b] > 0.0],
            "probabilistic_bits": prob_bits,
            "all_probs_lsb": [round(float(p), 6) for p in probs],
        }

    r1_r2_terms = [
        ("t1_0", inter1[0]["t1"], inter2[0]["t1"]),
        ("t2_0", inter1[0]["t2"], inter2[0]["t2"]),
        ("e_1", traces1_ref[0][:, 4], traces2_ref[0][:, 4]),
        ("a_1", traces1_ref[0][:, 0], traces2_ref[0][:, 0]),
        ("Sigma1(e_1)", inter1[1]["sigma1"], inter2[1]["sigma1"]),
        ("Ch(e_1,f_1,g_1)=Ch(e_1,e_0,f_0)", inter1[1]["ch"], inter2[1]["ch"]),
        ("t1_1", inter1[1]["t1"], inter2[1]["t1"]),
        ("Sigma0(a_1)", inter1[1]["sigma0"], inter2[1]["sigma0"]),
        ("Maj(a_1,b_1,c_1)=Maj(a_1,a_0,b_0)", inter1[1]["maj"], inter2[1]["maj"]),
        ("t2_1", inter1[1]["t2"], inter2[1]["t2"]),
        ("e_2", traces1_ref[1][:, 4], traces2_ref[1][:, 4]),
        ("a_2", traces1_ref[1][:, 0], traces2_ref[1][:, 0]),
    ]
    r1_r2_summary = {name: summarize_word_diff(name, w1, w2) for name, w1, w2 in r1_r2_terms}

    # Exact modular difference verification for t1_1 and e_2
    with np.errstate(over="ignore"):
        mod_diff_t1_1 = inter2[1]["t1"] - inter1[1]["t1"]
        mod_diff_e_2 = traces2_ref[1][:, 4] - traces1_ref[1][:, 4]
    assert np.array_equal(mod_diff_t1_1, mod_diff_e_2)
    unique_mod_diffs_e2 = sorted(int(v) for v in np.unique(mod_diff_e_2))
    expected_deltas_e2 = sorted(
        (s6 * (1 << 6) + s20 * (1 << 20) + s25 * (1 << 25) + f1_xor_g1_msb * (1 << 31)) % (1 << 32)
        for s6 in (-1, 1)
        for s20 in (-1, 1)
        for s25 in (-1, 1)
    )
    assert unique_mod_diffs_e2 == expected_deltas_e2

    exact_e2_fracs = exact_uniform_add_bit_probs(expected_deltas_e2)
    emp_e2_probs = bit_probs_lsb(traces1_ref[1][:, 4] ^ traces2_ref[1][:, 4])
    emp_t1_1_probs = bit_probs_lsb(inter1[1]["t1"] ^ inter2[1]["t1"])
    emp_a2_probs = bit_probs_lsb(traces1_ref[1][:, 0] ^ traces2_ref[1][:, 0])
    emp_t2_1_probs = bit_probs_lsb(inter1[1]["t2"] ^ inter2[1]["t2"])

    expected_deltas_t2_1 = sorted(
        (r9 * (1 << 9) + r18 * (1 << 18) + r29 * (1 << 29) + b1_xor_c1_msb * (1 << 31)) % (1 << 32)
        for r9 in (-1, 1)
        for r18 in (-1, 1)
        for r29 in (-1, 1)
    )
    # Exact a_2 under independence of (s6, s20, s25) and (r9, r18, r29) (check empirically too)
    with np.errstate(over="ignore"):
        mod_diff_a2 = traces2_ref[1][:, 0] - traces1_ref[1][:, 0]
        t2_const_offset = int((inter1[0]["t2"][0] - INIT_U32[3]) & np.uint32(0xFFFFFFFF))
    assert np.all(((traces1_ref[0][:, 0] - traces1_ref[0][:, 4]) & np.uint32(0xFFFFFFFF)) == np.uint32(t2_const_offset))
    deltas_a2_64 = [(de + dt) % (1 << 32) for de in expected_deltas_e2 for dt in expected_deltas_t2_1]
    exact_a2_indep_fracs = exact_uniform_add_bit_probs(deltas_a2_64)
    # Also compute exact a_2 conditioned on empirical joint frequencies of the 64 (s, r) sign states
    vals_a2, cnts_a2 = np.unique(mod_diff_a2, return_counts=True)

    # Check empirical distribution of the 3 sign bits of Sigma1(e_1) and 3 sign bits of Sigma0(a_1)
    s6_bit = get_bit(inter1[1]["sigma1"], 6)
    s20_bit = get_bit(inter1[1]["sigma1"], 20)
    s25_bit = get_bit(inter1[1]["sigma1"], 25)
    r9_bit = get_bit(inter1[1]["sigma0"], 9)
    r18_bit = get_bit(inter1[1]["sigma0"], 18)
    r29_bit = get_bit(inter1[1]["sigma0"], 29)
    sign_corrs_sr = {}
    for sn, sv in (("s6", s6_bit), ("s20", s20_bit), ("s25", s25_bit)):
        for rn, rv in (("r9", r9_bit), ("r18", r18_bit), ("r29", r29_bit)):
            sign_corrs_sr[f"{sn}_{rn}"] = round(phi_corr(sv, rv), 5)

    e2_table = []
    for k in range(32):
        pe = float(exact_e2_fracs[k])
        po = float(emp_e2_probs[k])
        se_k = math.sqrt(pe * (1.0 - pe) / N_PAIRS) if 0.0 < pe < 1.0 else 0.0
        z_k = (po - pe) / se_k if se_k > 0 else 0.0
        e2_table.append(
            {
                "bit_lsb": k,
                "exact_fraction": str(exact_e2_fracs[k]),
                "exact_prob": round(pe, 6),
                "emp_e2_prob": round(po, 6),
                "emp_t1_1_prob": round(float(emp_t1_1_probs[k]), 6),
                "z_score": round(z_k, 2),
                "bias_pp_exact": round(abs(pe - 0.5) * 100.0, 4),
            }
        )

    a2_table = []
    for k in range(32):
        pe = float(exact_a2_indep_fracs[k])
        po = float(emp_a2_probs[k])
        se_k = math.sqrt(pe * (1.0 - pe) / N_PAIRS) if 0.0 < pe < 1.0 else 0.0
        z_k = (po - pe) / se_k if se_k > 0 else 0.0
        a2_table.append(
            {
                "bit_lsb": k,
                "indep_exact_prob": round(pe, 6),
                "emp_a2_prob": round(po, 6),
                "emp_t2_1_prob": round(float(emp_t2_1_probs[k]), 6),
                "z_score_vs_indep": round(z_k, 2),
            }
        )

    results["task2_r1_r2_trace"] = {
        "init_state_hex": iv_hex,
        "init_state_msb_bit31": iv_msbs,
        "round2_actual_ch_msb_f1_xor_g1_eq_e0_xor_f0": f1_xor_g1_msb,
        "round2_actual_maj_msb_b1_xor_c1_eq_a0_xor_b0": b1_xor_c1_msb,
        "init_raw_f0_xor_g0_msb": f0_xor_g0_msb,
        "init_raw_b0_xor_c0_msb": b0_xor_c0_msb,
        "subscript_note": (
            "In Round 2 (loop index r=1), SHA-256 reads the shifted state (a_1, b_1, c_1, d_1, e_1, f_1, g_1, h_1) "
            "where b_1=a_0, c_1=b_0, f_1=e_0, g_1=f_0. Thus Delta Ch_1[31] = e_0[31]^f_0[31] = 1 and "
            "Delta Maj_1[31] = a_0[31]^b_0[31] = 1 (raw INIT_STATE f_0[31]^g_0[31]=1 and b_0[31]^c_0[31]=1 happen "
            "to match numerically, though they are shifted registers in r=1)."
        ),
        "terms": r1_r2_summary,
        "e2_unique_mod_deltas_count": len(unique_mod_diffs_e2),
        "e2_exact_vs_empirical": e2_table,
        "a2_unique_mod_deltas_count": int(len(vals_a2)),
        "a1_minus_e1_fixed_const_hex": f"0x{t2_const_offset:08x}",
        "sign_bit_phi_sigma1_vs_sigma0": sign_corrs_sr,
        "a2_exact_indep_vs_empirical": a2_table,
    }

    print("\n[TASK 2] Exact Deterministic Trace for R1 and R2 (Standard Fixed IV, LSB=0)")
    print("  INIT_STATE words & MSB (bit 31):", ", ".join(f"{k}_0={iv_hex[k]}[b31={iv_msbs[k]}]" for k in REG_NAMES))
    print(f"  Actual Round 2 Ch(e_1, f_1, g_1) = Ch(e_1, e_0, f_0): f_1[31]^g_1[31] = e_0[31]^f_0[31] = {iv_msbs['e']}^{iv_msbs['f']} = {f1_xor_g1_msb}")
    print(f"  Actual Round 2 Maj(a_1, b_1, c_1) = Maj(a_1, a_0, b_0): b_1[31]^c_1[31] = a_0[31]^b_0[31] = {iv_msbs['a']}^{iv_msbs['b']} = {b1_xor_c1_msb}")
    print(f"  (Raw INIT_STATE f_0[31]^g_0[31] = {iv_msbs['f']}^{iv_msbs['g']} = {f0_xor_g0_msb}; b_0[31]^c_0[31] = {iv_msbs['b']}^{iv_msbs['c']} = {b0_xor_c0_msb})")
    for name, _, _ in r1_r2_terms:
        s = r1_r2_summary[name]
        print(f"  Delta {name:<33} | p=1 bits: {s['always_1_bits_lsb']} | #prob bits: {len(s['probabilistic_bits'])} | #p=0 bits: {len(s['always_0_bits_lsb'])}")
    print("\n  Selected R2 Bit Flip Probabilities (e_2 exact modular-addition formula vs empirical, N=200,000):")
    print(f"  {'Bit':>3} | {'Exact e_2':>14} | {'Exact p':>9} | {'Emp e_2':>9} | {'Emp t1_1':>9} | {'z':>6} | {'Emp t2_1':>9} | {'Emp a_2':>9}")
    print("  " + "-" * 80)
    for k in range(32):
        et = e2_table[k]
        at = a2_table[k]
        frac_str = et["exact_fraction"] if len(et["exact_fraction"]) <= 14 else f"~{et['exact_prob']:.6f}"
        print(
            f"  {k:>3} | {frac_str:>14} | {et['exact_prob']:>9.6f} | {et['emp_e2_prob']:>9.6f} | "
            f"{et['emp_t1_1_prob']:>9.6f} | {et['z_score']:>6.2f} | {at['emp_t2_1_prob']:>9.6f} | {at['emp_a2_prob']:>9.6f}"
        )
    print("  Sign-bit correlations phi(Sigma1(e_1)[b], Sigma0(a_1)[c]):", sign_corrs_sr)

    # ------------------------------------------------------------------
    # TASK 3: Exact Theoretical vs. Empirical Explanation of h_6[0]=e_3[0] and h_7[12]=e_4[12]
    # ------------------------------------------------------------------
    # 3A. Verify 3-round untouched delay registers across all 200,000 pairs
    for r in range(1, MAX_ROUNDS + 1):
        st = traces1_ref[r - 1]
        for reg_idx, src_idx in ((1, 0), (2, 1), (3, 2), (5, 4), (6, 5), (7, 6)):
            prev = fixed_iv_mat[:, src_idx] if r == 1 else traces1_ref[r - 2][:, src_idx]
            assert np.array_equal(st[:, reg_idx], prev), f"Shift mismatch at R={r}, reg={reg_idx}"
        if r >= 4:
            # d_r == a_{r-3}, h_r == e_{r-3}
            assert np.array_equal(st[:, 3], traces1_ref[r - 4][:, 0])
            assert np.array_equal(st[:, 7], traces1_ref[r - 4][:, 4])
            assert np.array_equal(traces2_ref[r - 1][:, 3], traces2_ref[r - 4][:, 0])
            assert np.array_equal(traces2_ref[r - 1][:, 7], traces2_ref[r - 4][:, 4])
    # r=3 corresponds to state 0 (IV)
    assert np.array_equal(traces1_ref[2][:, 3], fixed_iv_mat[:, 0])
    assert np.array_equal(traces1_ref[2][:, 7], fixed_iv_mat[:, 4])
    assert np.array_equal(traces1_ref[5][:, 7], traces1_ref[2][:, 4])  # h_6 == e_3
    assert np.array_equal(traces1_ref[6][:, 7], traces1_ref[3][:, 4])  # h_7 == e_4
    assert np.array_equal(traces2_ref[5][:, 7], traces2_ref[2][:, 4])
    assert np.array_equal(traces2_ref[6][:, 7], traces2_ref[3][:, 4])

    # 3B. Bit 0 of e_3 (= h_6[0]) in Round 3 (loop index r = 2)
    de3_0 = get_bit(traces1_ref[2][:, 4] ^ traces2_ref[2][:, 4], 0)
    dh6_0 = get_bit(traces1_ref[5][:, 7] ^ traces2_ref[5][:, 7], 0)
    assert np.array_equal(de3_0, dh6_0)

    dd2_0 = get_bit(inter1[2]["d_in"] ^ inter2[2]["d_in"], 0)
    dh2_0 = get_bit(inter1[2]["h_in"] ^ inter2[2]["h_in"], 0)
    de2_6 = get_bit(inter1[2]["e_in"] ^ inter2[2]["e_in"], 6)
    de2_11 = get_bit(inter1[2]["e_in"] ^ inter2[2]["e_in"], 11)
    de2_25 = get_bit(inter1[2]["e_in"] ^ inter2[2]["e_in"], 25)
    dch2_0 = get_bit(inter1[2]["ch"] ^ inter2[2]["ch"], 0)
    de2_0 = get_bit(inter1[2]["e_in"] ^ inter2[2]["e_in"], 0)

    eq_e3_0_exc = int(np.count_nonzero(de3_0 != (dd2_0 ^ dh2_0 ^ de2_6 ^ de2_11 ^ de2_25 ^ dch2_0)))
    assert eq_e3_0_exc == 0
    assert int(de2_0.sum()) == 0 and int(dch2_0.sum()) == 0
    assert int(dd2_0.sum()) == 0 and int(dh2_0.sum()) == 0

    e3_0_parents = {
        "Delta_d2[0]": dd2_0,
        "Delta_h2[0]": dh2_0,
        "Delta_e2[6]": de2_6,
        "Delta_e2[11]": de2_11,
        "Delta_e2[25]": de2_25,
        "Delta_Ch2[0]": dch2_0,
    }
    e3_0_parent_stats = {}
    for pname, arr in e3_0_parents.items():
        p_val = float(arr.mean())
        e3_0_parent_stats[pname] = {
            "count_1": int(arr.sum()),
            "p_flip": round(p_val, 6),
            "signed_bias_eps": round(p_val - 0.5, 6),
            "abs_bias_pp": round(abs(p_val - 0.5) * 100.0, 4),
            "corr_1_minus_2p": round(1.0 - 2.0 * p_val, 6),
        }

    # Joint independence table of (Delta_e2[11], Delta_e2[25])
    c00 = int(np.count_nonzero((de2_11 == 0) & (de2_25 == 0)))
    c01 = int(np.count_nonzero((de2_11 == 0) & (de2_25 == 1)))
    c10 = int(np.count_nonzero((de2_11 == 1) & (de2_25 == 0)))
    c11 = int(np.count_nonzero((de2_11 == 1) & (de2_25 == 1)))
    p11_emp = float(de2_11.mean())
    p25_emp = float(de2_25.mean())
    exp_counts = {
        "00": N_PAIRS * (1 - p11_emp) * (1 - p25_emp),
        "01": N_PAIRS * (1 - p11_emp) * p25_emp,
        "10": N_PAIRS * p11_emp * (1 - p25_emp),
        "11": N_PAIRS * p11_emp * p25_emp,
    }
    obs_counts = {"00": c00, "01": c01, "10": c10, "11": c11}
    chi2_11_25 = sum((obs_counts[k] - exp_counts[k]) ** 2 / exp_counts[k] for k in obs_counts)
    phi_11_25 = phi_corr(de2_11, de2_25)

    p_e3_0_emp = float(de3_0.mean())
    p_e3_0_pu_emp_marg = piling_up_prob([float(arr.mean()) for arr in e3_0_parents.values()])
    p_e3_0_pu_ideal = float(Fraction(31, 512))  # 1/2 * (1 - (-1)*(15/16)*(-15/16))
    p_e3_0_pu_exact_marg = piling_up_prob([0.0, 0.0, float(exact_e2_fracs[6]), float(exact_e2_fracs[11]), float(exact_e2_fracs[25]), 0.0])
    e3_0_exact_joint = exact_e3_bit0_prob(f1_xor_g1_msb)
    se_e3_0 = math.sqrt(e3_0_exact_joint["p_e3_bit0_float"] * (1.0 - e3_0_exact_joint["p_e3_bit0_float"]) / N_PAIRS)
    z_e3_0 = (p_e3_0_emp - e3_0_exact_joint["p_e3_bit0_float"]) / se_e3_0

    # All 32 bits of e_3 (= h_6)
    e3_probs = bit_probs_lsb(traces1_ref[2][:, 4] ^ traces2_ref[2][:, 4])
    e3_ranked = sorted(
        [
            {
                "bit_lsb": k,
                "flat_msb_h6_idx": 224 + (31 - k),
                "p_flip": round(float(e3_probs[k]), 6),
                "abs_bias_pp": round(abs(float(e3_probs[k]) - 0.5) * 100.0, 4),
            }
            for k in range(32)
        ],
        key=lambda d: d["abs_bias_pp"],
        reverse=True,
    )

    # 3C. Top biased bits of e_4 (= h_7) in Round 4 (loop index r = 3)
    de4_word = traces1_ref[3][:, 4] ^ traces2_ref[3][:, 4]
    dh7_word = traces1_ref[6][:, 7] ^ traces2_ref[6][:, 7]
    assert np.array_equal(de4_word, dh7_word)
    e4_probs = bit_probs_lsb(de4_word)
    e4_ranked = sorted(
        [
            {
                "bit_lsb": k,
                "flat_msb_h7_idx": 224 + (31 - k),
                "p_flip": round(float(e4_probs[k]), 6),
                "abs_bias_pp": round(abs(float(e4_probs[k]) - 0.5) * 100.0, 4),
                "z_vs_0.5": round((float(e4_probs[k]) - 0.5) * 100.0 / se_pp, 2),
            }
            for k in range(32)
        ],
        key=lambda d: d["abs_bias_pp"],
        reverse=True,
    )

    # Round 4 (r=3) inputs
    d3_1, d3_2 = inter1[3]["d_in"], inter2[3]["d_in"]
    h3_1, h3_2 = inter1[3]["h_in"], inter2[3]["h_in"]
    e3_1, e3_2 = inter1[3]["e_in"], inter2[3]["e_in"]
    f3_1, f3_2 = inter1[3]["f_in"], inter2[3]["f_in"]
    g3_1, g3_2 = inter1[3]["g_in"], inter2[3]["g_in"]
    s1_3_1, s1_3_2 = inter1[3]["sigma1"], inter2[3]["sigma1"]
    ch3_1, ch3_2 = inter1[3]["ch"], inter2[3]["ch"]
    w3_1, w3_2 = inter1[3]["w_r"], inter2[3]["w_r"]
    assert np.array_equal(d3_1, d3_2) and np.all(d3_1 == INIT_U32[0])
    assert np.array_equal(h3_1, h3_2) and np.all(h3_1 == INIT_U32[4])
    assert np.array_equal(w3_1, w3_2)
    assert np.array_equal(f3_1, traces1_ref[1][:, 4]) and np.array_equal(g3_1, traces1_ref[0][:, 4])

    with np.errstate(over="ignore"):
        z3_1 = s1_3_1 + ch3_1
        z3_2 = s1_3_2 + ch3_2
        u3_const = d3_1 + h3_1 + CONST_U32[3] + w3_1
        assert np.array_equal(traces1_ref[3][:, 4], z3_1 + u3_const)
        assert np.array_equal(traces2_ref[3][:, 4], z3_2 + u3_const)
    dz3_word = z3_1 ^ z3_2
    z3_probs = bit_probs_lsb(dz3_word)

    # Full 6-operand carry parity at every bit k = 0..31 using uint64 sums
    e4_decomp_all = {}
    k3_u64 = np.uint64(int(CONST_U32[3]))
    for k in range(32):
        mask = np.uint64((1 << k) - 1)
        sum_low_1 = (
            (d3_1.astype(np.uint64) & mask)
            + (h3_1.astype(np.uint64) & mask)
            + (s1_3_1.astype(np.uint64) & mask)
            + (ch3_1.astype(np.uint64) & mask)
            + (k3_u64 & mask)
            + (w3_1.astype(np.uint64) & mask)
        )
        sum_low_2 = (
            (d3_2.astype(np.uint64) & mask)
            + (h3_2.astype(np.uint64) & mask)
            + (s1_3_2.astype(np.uint64) & mask)
            + (ch3_2.astype(np.uint64) & mask)
            + (k3_u64 & mask)
            + (w3_2.astype(np.uint64) & mask)
        )
        dcarry_in = (((sum_low_1 >> np.uint64(k)) ^ (sum_low_2 >> np.uint64(k))) & np.uint64(1)).astype(np.uint8)

        # Also split into internal carry of (Sigma1 + Ch) and outer carry of (Z_3 + U_3)
        c_int_1 = (((s1_3_1.astype(np.uint64) & mask) + (ch3_1.astype(np.uint64) & mask)) >> np.uint64(k)) & np.uint64(1)
        c_int_2 = (((s1_3_2.astype(np.uint64) & mask) + (ch3_2.astype(np.uint64) & mask)) >> np.uint64(k)) & np.uint64(1)
        dc_int = (c_int_1 ^ c_int_2).astype(np.uint8)

        c_out_1 = (((z3_1.astype(np.uint64) & mask) + (u3_const.astype(np.uint64) & mask)) >> np.uint64(k)) & np.uint64(1)
        c_out_2 = (((z3_2.astype(np.uint64) & mask) + (u3_const.astype(np.uint64) & mask)) >> np.uint64(k)) & np.uint64(1)
        dc_out = (c_out_1 ^ c_out_2).astype(np.uint8)

        t6_idx, t11_idx, t25_idx = (k + 6) % 32, (k + 11) % 32, (k + 25) % 32
        t6 = get_bit(e3_1 ^ e3_2, t6_idx)
        t11 = get_bit(e3_1 ^ e3_2, t11_idx)
        t25 = get_bit(e3_1 ^ e3_2, t25_idx)
        ds1_k = get_bit(s1_3_1 ^ s1_3_2, k)
        dch_k = get_bit(ch3_1 ^ ch3_2, k)
        dz_k = get_bit(dz3_word, k)
        dxor_nc = ds1_k ^ dch_k
        de4_k = get_bit(de4_word, k)

        assert np.array_equal(ds1_k, t6 ^ t11 ^ t25)
        assert np.array_equal(dz_k, dxor_nc ^ dc_int)
        assert np.array_equal(de4_k, dxor_nc ^ dcarry_in)
        assert np.array_equal(de4_k, dz_k ^ dc_out)

        p_t6, p_t11, p_t25 = float(t6.mean()), float(t11.mean()), float(t25.mean())
        p_s1 = float(ds1_k.mean())
        p_ch = float(dch_k.mean())
        p_nc = float(dxor_nc.mean())
        p_dz = float(dz_k.mean())
        p_cin = float(dcarry_in.mean())
        p_cint = float(dc_int.mean())
        p_cout = float(dc_out.mean())
        p_e4 = float(de4_k.mean())

        e4_decomp_all[str(k)] = {
            "bit_lsb": k,
            "flat_msb_h7_idx": 224 + (31 - k),
            "tap_indices_e3_lsb": {"ror6": t6_idx, "ror11": t11_idx, "ror25": t25_idx},
            "p_d3": 0.0,
            "p_h3": 0.0,
            "p_e3_ror6": round(p_t6, 6),
            "p_e3_ror11": round(p_t11, 6),
            "p_e3_ror25": round(p_t25, 6),
            "p_sigma1": round(p_s1, 6),
            "p_sigma1_piling_up": round(piling_up_prob([p_t6, p_t11, p_t25]), 6),
            "p_ch3": round(p_ch, 6),
            "p_xor_no_carry": round(p_nc, 6),
            "p_dc_internal_s1_plus_ch": round(p_cint, 6),
            "p_dz3_s1_plus_ch": round(p_dz, 6),
            "p_dc_outer_z3_plus_u3": round(p_cout, 6),
            "p_dcarry_in_total": round(p_cin, 6),
            "p_e4_piling_up_5term": round(piling_up_prob([p_t6, p_t11, p_t25, p_ch, p_cin]), 6),
            "p_e4_piling_up_nc_cin": round(piling_up_prob([p_nc, p_cin]), 6),
            "p_e4_piling_up_dz_cout": round(piling_up_prob([p_dz, p_cout]), 6),
            "phi_nc_dcarry_in": round(phi_corr(dxor_nc, dcarry_in), 5),
            "phi_dz_dcout": round(phi_corr(dz_k, dc_out), 5),
            "p_e2_k": round(float(emp_e2_probs[k]), 6),
            "p_dcout_given_dz0": round(float(dc_out[dz_k == 0].mean()), 6) if np.any(dz_k == 0) else 0.0,
            "p_dcout_given_dz1": round(float(dc_out[dz_k == 1].mean()), 6) if np.any(dz_k == 1) else 0.0,
            "p_e4_emp": round(p_e4, 6),
            "bias_e4_pp": round(abs(p_e4 - 0.5) * 100.0, 4),
            "z_vs_0.5": round((p_e4 - 0.5) * 100.0 / se_pp, 2),
        }

    # Check modular diff Z3 = (Sigma1(e_3) + Ch_3) mod 2^32 for key bits (especially 0, 12, 24, 30, 7, 21, 26)
    e4_focus_bits = []
    for k in [d["bit_lsb"] for d in e4_ranked[:8]] + [12, 30, 24, 0, 7, 21, 26]:
        if k not in e4_focus_bits:
            e4_focus_bits.append(k)

    # Also check e_3[0] and the two secondary big biases in e_3 -> where they rotate in e_4
    e3_top5_targets = []
    for d in e3_ranked[:5]:
        b = d["bit_lsb"]
        e3_top5_targets.append(
            {
                "e3_bit_lsb": b,
                "e3_p_flip": d["p_flip"],
                "e3_bias_pp": d["abs_bias_pp"],
                "e4_ror6_target": (b - 6) % 32,
                "e4_ror11_target": (b - 11) % 32,
                "e4_ror25_target": (b - 25) % 32,
            }
        )

    results["task3_e3_bit0_and_e4_decomp"] = {
        "delay_register_identities_verified": True,
        "e3_top_bits_lsb": e3_ranked[:12],
        "e3_all_bits_lsb": e3_ranked,
        "e3_bit0_h6_bit0": {
            "equation": "Delta e_3[0] = Delta d_2[0] ^ Delta h_2[0] ^ Delta e_2[6] ^ Delta e_2[11] ^ Delta e_2[25] ^ Delta Ch_2[0]",
            "equation_exceptions": eq_e3_0_exc,
            "parents": e3_0_parent_stats,
            "joint_de2_11_de2_25": {
                "observed_counts": obs_counts,
                "expected_indep_counts": {k: round(v, 2) for k, v in exp_counts.items()},
                "phi_corr": round(phi_11_25, 6),
                "chi2_df1": round(chi2_11_25, 4),
            },
            "p_emp": round(p_e3_0_emp, 6),
            "bias_emp_pp": round(abs(p_e3_0_emp - 0.5) * 100.0, 4),
            "p_piling_up_ideal_31_over_512": round(p_e3_0_pu_ideal, 6),
            "bias_piling_up_ideal_pp": round(abs(p_e3_0_pu_ideal - 0.5) * 100.0, 4),
            "p_piling_up_exact_marginals": round(p_e3_0_pu_exact_marg, 6),
            "p_piling_up_emp_marginals": round(p_e3_0_pu_emp_marg, 6),
            "bias_piling_up_emp_marginals_pp": round(abs(p_e3_0_pu_emp_marg - 0.5) * 100.0, 4),
            "exact_joint_analytical": e3_0_exact_joint,
            "z_emp_vs_exact": round(z_e3_0, 2),
        },
        "e3_top5_rotation_targets_in_e4": e3_top5_targets,
        "e4_top_bits_lsb": e4_ranked[:12],
        "e4_all_bits_lsb": e4_ranked,
        "e4_z3_probs_lsb": [round(float(p), 6) for p in z3_probs],
        "e4_parent_decomposition_all": e4_decomp_all,
    }

    print("\n[TASK 3] Delay-Register Identities, e_3[0] (= h_6[0]), and e_4 (= h_7) Decomposition")
    print("  Delay identities (b..d = prev a..c, f..h = prev e..g, d_r = a_{r-3}, h_r = e_{r-3}): 0 exceptions [PASS]")
    print(f"  e_3[0] == h_6[0] identity & 6-term XOR identity: {eq_e3_0_exc} exceptions [PASS]")
    print("\n  e_3[0] (= h_6[0]) Parent Terms (N=200,000):")
    for pname, st in e3_0_parent_stats.items():
        print(f"    {pname:<14}: count={st['count_1']:>7,} | p={st['p_flip']:.6f} | eps={st['signed_bias_eps']:+.6f} | corr={st['corr_1_minus_2p']:+.6f}")
    print(f"  Joint (Delta e_2[11], Delta e_2[25]): obs={obs_counts} | exp={ {k: round(v, 1) for k, v in exp_counts.items()} }")
    print(f"    phi = {phi_11_25:+.6f}, chi2(df=1) = {chi2_11_25:.4f} (exact theoretical cov = {e3_0_exact_joint['covariance_exact']} = {e3_0_exact_joint['covariance_float']:.3e})")
    print(f"  Ideal Piling-Up (31/512):      p = {p_e3_0_pu_ideal:.6f} (bias = {abs(p_e3_0_pu_ideal - 0.5)*100:.4f} pp)")
    print(f"  Exact-marginal Piling-Up:      p = {p_e3_0_pu_exact_marg:.6f} (bias = {abs(p_e3_0_pu_exact_marg - 0.5)*100:.4f} pp)")
    print(f"  Exact joint analytical:        p = {e3_0_exact_joint['p_e3_bit0_float']:.6f} ({e3_0_exact_joint['p_e3_bit0_exact']}, bias = {e3_0_exact_joint['bias_e3_bit0_pp']:.4f} pp)")
    print(f"  Empirical-marginal Piling-Up:  p = {p_e3_0_pu_emp_marg:.6f} (bias = {abs(p_e3_0_pu_emp_marg - 0.5)*100:.4f} pp)")
    print(f"  Empirical e_3[0] (= h_6[0]):   p = {p_e3_0_emp:.6f} (bias = {abs(p_e3_0_emp - 0.5)*100:.4f} pp, z vs exact = {z_e3_0:+.2f})")

    print("\n  Top 12 Biased Bits of e_3 (= h_6) [LSB=0]:")
    for d in e3_ranked[:12]:
        b = d["bit_lsb"]
        print(f"    e_3[{b:>2}] (h_6 flat {d['flat_msb_h6_idx']:>3}): p={d['p_flip']:.6f} | bias={d['abs_bias_pp']:>7.4f} pp | ROR(6,11,25)->e_4[{(b-6)%32:>2},{(b-11)%32:>2},{(b-25)%32:>2}]")

    print("\n  Top 12 Biased Bits of e_4 (= h_7) [LSB=0]:")
    for d in e4_ranked[:12]:
        print(f"    e_4[{d['bit_lsb']:>2}] (h_7 flat {d['flat_msb_h7_idx']:>3}): p={d['p_flip']:.6f} | bias={d['abs_bias_pp']:>7.4f} pp | z={d['z_vs_0.5']:>+7.2f}")

    print("\n  Round 4 (r=3) Parent Decomposition for Focus Bits of e_4 (= h_7) [LSB=0]:")
    hdr = (
        f"  {'k':>2} | {'taps(6,11,25)':>13} | {'p(t6)':>6} {'p(t11)':>6} {'p(t25)':>6} | "
        f"{'p(S1)':>6} {'p(Ch)':>6} {'p(S1^Ch)':>8} {'p(cin)':>6} | {'phi':>7} | {'PU(2)':>6} {'p(e4)':>6} | {'bias pp':>7}"
    )
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))
    for k in e4_focus_bits:
        dc = e4_decomp_all[str(k)]
        tp = dc["tap_indices_e3_lsb"]
        tstr = f"({tp['ror6']:>2},{tp['ror11']:>2},{tp['ror25']:>2})"
        print(
            f"  {k:>2} | {tstr:>13} | {dc['p_e3_ror6']:>6.4f} {dc['p_e3_ror11']:>6.4f} {dc['p_e3_ror25']:>6.4f} | "
            f"{dc['p_sigma1']:>6.4f} {dc['p_ch3']:>6.4f} {dc['p_xor_no_carry']:>8.4f} {dc['p_dcarry_in_total']:>6.4f} | "
            f"{dc['phi_nc_dcarry_in']:>+7.4f} | {dc['p_e4_piling_up_nc_cin']:>6.4f} {dc['p_e4_emp']:>6.4f} | {dc['bias_e4_pp']:>7.4f}"
        )
    print("\n  Two-Stage Split e_4 = Z_3 + U_3 (where Z_3 = Sigma1(e_3) + Ch_3, U_3 = d_3+h_3+K[3]+W[3] uniform):")
    print(f"  {'k':>2} | {'p(S1^Ch)':>8} | {'p(c_int)':>8} | {'p(Z_3[k])':>9} | {'p(Z_3[k-1])':>11} | {'p(c_out)':>8} | {'phi(Z,co)':>9} | {'PU(Z,co)':>8} | {'p(e4[k])':>8}")
    print("  " + "-" * 96)
    for k in e4_focus_bits:
        dc = e4_decomp_all[str(k)]
        pz_prev = float(z3_probs[k - 1]) if k > 0 else 0.0
        print(
            f"  {k:>2} | {dc['p_xor_no_carry']:>8.4f} | {dc['p_dc_internal_s1_plus_ch']:>8.4f} | {dc['p_dz3_s1_plus_ch']:>9.4f} | "
            f"{pz_prev:>11.4f} | {dc['p_dc_outer_z3_plus_u3']:>8.4f} | {dc['phi_dz_dcout']:>+9.4f} | {dc['p_e4_piling_up_dz_cout']:>8.4f} | {dc['p_e4_emp']:>8.4f}"
        )

    # ------------------------------------------------------------------
    # TASK 4: Max Single-Bit Bias per Register (a..h) for R1..R8 (Fixed IV)
    # ------------------------------------------------------------------
    task4_rows = []
    print(f"\n[TASK 4] Max Single-Bit Bias |p - 0.5| (pp) per Register for R1–R8 (Fixed IV, N={N_PAIRS:,}, 1σ={se_pp:.3f} pp)")
    print(f"  {'R':>2} | " + " | ".join(f"{rn:>11}" for rn in REG_NAMES) + f" | {'ActMax':>7} | {'MeanHD':>6}")
    print("  " + "-" * 127)
    for r in range(1, MAX_ROUNDS + 1):
        diff = traces1_ref[r - 1] ^ traces2_ref[r - 1]
        probs_mat = state_bit_probs_lsb(diff)  # (8, 32)
        bias_mat = np.abs(probs_mat - 0.5) * 100.0
        act_regs = active_register_mask(r)
        reg_info = {}
        cells = []
        act_biases = []
        best_act = (-1.0, "", -1, 0.5)
        for wi, rn in enumerate(REG_NAMES):
            b_idx = int(np.argmax(bias_mat[wi]))
            mb = float(bias_mat[wi, b_idx])
            pb = float(probs_mat[wi, b_idx])
            is_act = act_regs[wi]
            is_zero = bool(np.all(probs_mat[wi] == 0.0))
            reg_info[rn] = {
                "active": is_act,
                "identically_zero": is_zero,
                "max_bias_pp": round(mb, 4),
                "best_bit_lsb": b_idx,
                "p_flip": round(pb, 6),
                "mean_bias_pp": round(float(bias_mat[wi].mean()), 4),
            }
            if is_act:
                cells.append(f"{mb:>5.2f}[{b_idx:>2}]")
                act_biases.append(bias_mat[wi])
                if mb > best_act[0]:
                    best_act = (mb, rn, b_idx, pb)
            else:
                assert is_zero, f"Expected inactive reg {rn}_{r} to be identically zero"
                cells.append("  0-diff   ")
        act_arr = np.concatenate(act_biases)
        hd_mean = float(popcount_words_u32(diff).mean())
        print(f"  R{r} | " + " | ".join(f"{c:>11}" for c in cells) + f" | {best_act[0]:>7.3f} | {hd_mean:>6.2f}")
        task4_rows.append(
            {
                "round": r,
                "active_bits": int(act_arr.size),
                "mean_hd": round(hd_mean, 4),
                "active_max_bias_pp": round(best_act[0], 4),
                "active_worst_reg": best_act[1],
                "active_worst_bit_lsb": best_act[2],
                "active_worst_p": round(best_act[3], 6),
                "active_mean_bias_pp": round(float(act_arr.mean()), 4),
                "registers": reg_info,
            }
        )
    results["task4_per_register_max_bias_fixed_iv"] = task4_rows

    # ------------------------------------------------------------------
    # TASK 5: Fixed Standard IV vs. Random IV Control (R1..R8, N=200,000)
    # ------------------------------------------------------------------
    # Paired common random numbers: same x1, x2 blocks; freshly sampled random IV shared by (x1, x2)
    rand_iv = rng.integers(0, 1 << 32, size=(N_PAIRS, 8), dtype=np.uint64).astype(np.uint32)
    rtr1, _ = compress_trace_custom_iv(x1, rand_iv, MAX_ROUNDS, capture_intermediates=False)
    rtr2, _ = compress_trace_custom_iv(x2, rand_iv, MAX_ROUNDS, capture_intermediates=False)

    task5_rows = []
    rand_e4_probs = None
    rand_e3_probs = None
    rand_a4_probs = None
    rand_a3_probs = None
    rand_e2_probs = None
    rand_a2_probs = None
    for r in range(1, MAX_ROUNDS + 1):
        diff = rtr1[r - 1] ^ rtr2[r - 1]
        probs_mat = state_bit_probs_lsb(diff)
        bias_mat = np.abs(probs_mat - 0.5) * 100.0
        if r == 2:
            rand_a2_probs = probs_mat[0]
            rand_e2_probs = probs_mat[4]
        elif r == 3:
            rand_a3_probs = probs_mat[0]
            rand_e3_probs = probs_mat[4]
        elif r == 4:
            rand_a4_probs = probs_mat[0]
            rand_e4_probs = probs_mat[4]
        act_regs = active_register_mask(r)
        act_biases = []
        best_act = (-1.0, "", -1, 0.5)
        reg_max = {}
        for wi, rn in enumerate(REG_NAMES):
            b_idx = int(np.argmax(bias_mat[wi]))
            mb = float(bias_mat[wi, b_idx])
            pb = float(probs_mat[wi, b_idx])
            reg_max[rn] = {"max_bias_pp": round(mb, 4), "best_bit_lsb": b_idx, "p_flip": round(pb, 6)}
            if act_regs[wi]:
                act_biases.append(bias_mat[wi])
                if mb > best_act[0]:
                    best_act = (mb, rn, b_idx, pb)
            else:
                assert np.all(probs_mat[wi] == 0.0)
        act_arr = np.concatenate(act_biases)
        hd_mean = float(popcount_words_u32(diff).mean())
        fx = task4_rows[r - 1]
        task5_rows.append(
            {
                "round": r,
                "fixed_iv_max_bias_pp": fx["active_max_bias_pp"],
                "fixed_iv_worst": f"{fx['active_worst_reg']}_{r}[{fx['active_worst_bit_lsb']}]",
                "fixed_iv_worst_p": fx["active_worst_p"],
                "fixed_iv_mean_bias_pp": fx["active_mean_bias_pp"],
                "fixed_iv_mean_hd": fx["mean_hd"],
                "random_iv_max_bias_pp": round(best_act[0], 4),
                "random_iv_worst": f"{best_act[1]}_{r}[{best_act[2]}]",
                "random_iv_worst_p": round(best_act[3], 6),
                "random_iv_mean_bias_pp": round(float(act_arr.mean()), 4),
                "random_iv_mean_hd": round(hd_mean, 4),
                "delta_max_bias_pp_rand_minus_fixed": round(best_act[0] - fx["active_max_bias_pp"], 4),
                "random_iv_registers": reg_max,
            }
        )

    # Compare key individual bits Fixed IV vs Random IV
    fx_a3_probs = bit_probs_lsb(traces1_ref[2][:, 0] ^ traces2_ref[2][:, 0])
    fx_a4_probs = bit_probs_lsb(traces1_ref[3][:, 0] ^ traces2_ref[3][:, 0])
    key_bit_cmp = {}
    cmp_specs = [
        ("e_2[31]", float(emp_e2_probs[31]), float(rand_e2_probs[31])),
        ("a_2[31]", float(emp_a2_probs[31]), float(rand_a2_probs[31])),
        ("e_3[0] (=h_6[0])", float(e3_probs[0]), float(rand_e3_probs[0])),
        ("e_3[6] (=h_6[6])", float(e3_probs[6]), float(rand_e3_probs[6])),
        ("e_3[20] (=h_6[20])", float(e3_probs[20]), float(rand_e3_probs[20])),
        ("e_3[25] (=h_6[25])", float(e3_probs[25]), float(rand_e3_probs[25])),
        ("e_3[31] (=h_6[31])", float(e3_probs[31]), float(rand_e3_probs[31])),
        ("e_4[0] (=h_7[0])", float(e4_probs[0]), float(rand_e4_probs[0])),
        ("e_4[12] (=h_7[12])", float(e4_probs[12]), float(rand_e4_probs[12])),
        ("e_4[24] (=h_7[24])", float(e4_probs[24]), float(rand_e4_probs[24])),
        ("e_4[30] (=h_7[30])", float(e4_probs[30]), float(rand_e4_probs[30])),
    ]
    for d in e4_ranked[:5]:
        label = f"e_4[{d['bit_lsb']}] (=h_7[{d['bit_lsb']}])"
        if all(s[0] != label for s in cmp_specs):
            cmp_specs.append((label, float(e4_probs[d["bit_lsb"]]), float(rand_e4_probs[d["bit_lsb"]])))
    # Also include top random-IV e_4 bit
    rand_e4_best_b = int(np.argmax(np.abs(rand_e4_probs - 0.5)))
    lbl_rb = f"e_4[{rand_e4_best_b}] (=h_7[{rand_e4_best_b}])"
    if all(s[0] != lbl_rb for s in cmp_specs):
        cmp_specs.append((lbl_rb, float(e4_probs[rand_e4_best_b]), float(rand_e4_probs[rand_e4_best_b])))

    for label, pf, pr in cmp_specs:
        bf = abs(pf - 0.5) * 100.0
        br = abs(pr - 0.5) * 100.0
        key_bit_cmp[label] = {
            "fixed_p": round(pf, 6),
            "fixed_bias_pp": round(bf, 4),
            "random_p": round(pr, 6),
            "random_bias_pp": round(br, 4),
            "diff_bias_pp_rand_minus_fixed": round(br - bf, 4),
        }

    # Top 8 e_3 and e_4 bits under Random IV
    rand_e3_top8 = sorted(
        [{"bit_lsb": k, "p_flip": round(float(rand_e3_probs[k]), 6), "abs_bias_pp": round(abs(float(rand_e3_probs[k]) - 0.5) * 100.0, 4)} for k in range(32)],
        key=lambda d: d["abs_bias_pp"],
        reverse=True,
    )[:8]
    rand_e4_top8 = sorted(
        [{"bit_lsb": k, "p_flip": round(float(rand_e4_probs[k]), 6), "abs_bias_pp": round(abs(float(rand_e4_probs[k]) - 0.5) * 100.0, 4)} for k in range(32)],
        key=lambda d: d["abs_bias_pp"],
        reverse=True,
    )[:8]

    # Also compare max bias of a_3 (=d_6) and a_4 (=d_7)
    fx_a3_b = int(np.argmax(np.abs(fx_a3_probs - 0.5)))
    rd_a3_b = int(np.argmax(np.abs(rand_a3_probs - 0.5)))
    fx_a4_b = int(np.argmax(np.abs(fx_a4_probs - 0.5)))
    rd_a4_b = int(np.argmax(np.abs(rand_a4_probs - 0.5)))
    a_frontier_cmp = {
        "a_3 (=d_6)": {
            "fixed": {"bit_lsb": fx_a3_b, "bias_pp": round(abs(float(fx_a3_probs[fx_a3_b]) - 0.5) * 100.0, 4), "p": round(float(fx_a3_probs[fx_a3_b]), 6)},
            "random": {"bit_lsb": rd_a3_b, "bias_pp": round(abs(float(rand_a3_probs[rd_a3_b]) - 0.5) * 100.0, 4), "p": round(float(rand_a3_probs[rd_a3_b]), 6)},
        },
        "a_4 (=d_7)": {
            "fixed": {"bit_lsb": fx_a4_b, "bias_pp": round(abs(float(fx_a4_probs[fx_a4_b]) - 0.5) * 100.0, 4), "p": round(float(fx_a4_probs[fx_a4_b]), 6)},
            "random": {"bit_lsb": rd_a4_b, "bias_pp": round(abs(float(rand_a4_probs[rd_a4_b]) - 0.5) * 100.0, 4), "p": round(float(rand_a4_probs[rd_a4_b]), 6)},
        },
    }

    ef31 = ((rand_iv[:, 4] ^ rand_iv[:, 5]) >> np.uint32(31)) & np.uint32(1)
    r_de3 = rtr1[2][:, 4] ^ rtr2[2][:, 4]
    r_de4 = rtr1[3][:, 4] ^ rtr2[3][:, 4]
    ef31_split = {}
    for lbl, arr_w, b_lsb in (
        ("e_3[0]", r_de3, 0), ("e_3[9]", r_de3, 9), ("e_3[24]", r_de3, 24), ("e_3[25]", r_de3, 25),
        ("e_4[2]", r_de4, 2), ("e_4[12]", r_de4, 12), ("e_4[24]", r_de4, 24), ("e_4[26]", r_de4, 26), ("e_4[30]", r_de4, 30),
    ):
        bv = get_bit(arr_w, b_lsb)
        ef31_split[lbl] = {
            "p_when_ef31_eq_0": round(float(bv[ef31 == 0].mean()), 6),
            "p_when_ef31_eq_1": round(float(bv[ef31 == 1].mean()), 6),
            "p_overall": round(float(bv.mean()), 6),
        }

    results["task5_fixed_vs_random_iv"] = {
        "ef31_conditioned_random_iv": ef31_split,
        "pairing": "common random (x1, x2) blocks; fresh uniform 256-bit IV shared within each pair",
        "rounds": task5_rows,
        "key_bits_comparison": key_bit_cmp,
        "a_frontier_comparison": a_frontier_cmp,
        "random_iv_e3_top8": rand_e3_top8,
        "random_iv_e4_top8": rand_e4_top8,
    }

    print(f"\n[TASK 5] Fixed Standard IV vs. Random IV Control (R1–R8, N={N_PAIRS:,} pairs, active bits)")
    print(f"  {'R':>2} | {'Fixed Max (pp)':>14} {'Worst':>8} {'Mean':>6} {'HD':>6} | {'Rand Max (pp)':>13} {'Worst':>8} {'Mean':>6} {'HD':>6} | {'Diff':>7}")
    print("  " + "-" * 96)
    for row in task5_rows:
        print(
            f"  R{row['round']} | {row['fixed_iv_max_bias_pp']:>14.3f} {row['fixed_iv_worst']:>8} {row['fixed_iv_mean_bias_pp']:>6.2f} {row['fixed_iv_mean_hd']:>6.2f} | "
            f"{row['random_iv_max_bias_pp']:>13.3f} {row['random_iv_worst']:>8} {row['random_iv_mean_bias_pp']:>6.2f} {row['random_iv_mean_hd']:>6.2f} | "
            f"{row['delta_max_bias_pp_rand_minus_fixed']:>+7.3f}"
        )

    print("\n  Key Bit Comparison (Fixed IV vs Random IV):")
    for label, info in key_bit_cmp.items():
        print(
            f"    {label:<20}: Fixed p={info['fixed_p']:.5f} ({info['fixed_bias_pp']:>6.3f} pp) | "
            f"Rand p={info['random_p']:.5f} ({info['random_bias_pp']:>6.3f} pp) | diff={info['diff_bias_pp_rand_minus_fixed']:>+7.3f} pp"
        )
    print("  a-frontier comparison:", a_frontier_cmp)
    print("  Random IV e_3 top 8:", [(d["bit_lsb"], d["abs_bias_pp"]) for d in rand_e3_top8])
    print("  Random IV e_4 top 8:", [(d["bit_lsb"], d["abs_bias_pp"]) for d in rand_e4_top8])

    elapsed = time.perf_counter() - t_start
    results["runtime_seconds"] = round(elapsed, 3)

    print("  Random IV conditioned on (e_0[31] ^ f_0[31]):", ef31_split)

    with open(OUT_JSON, "w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2)
    print(f"\n[SAVED] {OUT_JSON} (elapsed: {elapsed:.2f}s)")


if __name__ == "__main__":
    main()

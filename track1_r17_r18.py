"""Track 1: Reduced-round SHA-256 algebraic preimage specialist analysis (R=17, R=18, R=19).

Imports all FIPS 180-4 constants and core helpers from sha256_lab_part1.py and
sha256_lab_part3_proof.py without modifying them or hardcoding constant arrays.
All compression checks use feed_forward=True.
"""

import json
import os
import random
import statistics
import struct
import sys
import time
import z3

INTERMEDIATE_DIR = os.path.dirname(os.path.abspath(__file__))
if INTERMEDIATE_DIR not in sys.path:
    sys.path.insert(0, INTERMEDIATE_DIR)

from sha256_lab_part1 import INIT_STATE, ROUND_CONSTS, compress_reduced, ror32
from sha256_lab_part3_proof import (
    IV,
    K,
    M,
    ch,
    maj,
    s0_big,
    s1_big,
    solve_8round_window,
    step_forward,
)

# Confirm imported constants align cleanly
assert IV == INIT_STATE and K == ROUND_CONSTS


# ---------------------------------------------------------------------------
# Scalar & Z3 BitVec helpers
# ---------------------------------------------------------------------------
def sigma0(x: int) -> int:
    return (ror32(x, 7) ^ ror32(x, 18) ^ (x >> 3)) & M


def sigma1(x: int) -> int:
    return (ror32(x, 17) ^ ror32(x, 19) ^ (x >> 10)) & M


def zs0_big(x: z3.BitVecRef) -> z3.BitVecRef:
    return z3.RotateRight(x, 2) ^ z3.RotateRight(x, 13) ^ z3.RotateRight(x, 22)


def zs1_big(x: z3.BitVecRef) -> z3.BitVecRef:
    return z3.RotateRight(x, 6) ^ z3.RotateRight(x, 11) ^ z3.RotateRight(x, 25)


def zsigma0(x: z3.BitVecRef) -> z3.BitVecRef:
    return z3.RotateRight(x, 7) ^ z3.RotateRight(x, 18) ^ z3.LShR(x, 3)


def zsigma1(x: z3.BitVecRef) -> z3.BitVecRef:
    return z3.RotateRight(x, 17) ^ z3.RotateRight(x, 19) ^ z3.LShR(x, 10)


def zch(e: z3.BitVecRef, f: z3.BitVecRef, g: z3.BitVecRef) -> z3.BitVecRef:
    return (e & f) ^ (~e & g)


def zmaj(a: z3.BitVecRef, b: z3.BitVecRef, c: z3.BitVecRef) -> z3.BitVecRef:
    return (a & b) ^ (a & c) ^ (b & c)


def step_backward_one(state_next: tuple[int, ...], w_r: int, r: int) -> tuple[int, ...]:
    """Invert a single SHA-256 compression round given S_{r+1} and W_r."""
    a1, b1, c1, d1, e1, f1, g1, h1 = state_next
    a, b, c = b1, c1, d1
    e, f, g = f1, g1, h1
    t2 = (s0_big(a) + maj(a, b, c)) & M
    t1 = (a1 - t2) & M
    d = (e1 - t1) & M
    h = (t1 - s1_big(e) - ch(e, f, g) - K[r] - w_r) & M
    return (a, b, c, d, e, f, g, h)


def step_backward(
    end_state: tuple[int, ...],
    words_asc: list[int],
    start_round: int,
) -> tuple[int, ...]:
    """Invert rounds start_round + len(words_asc) - 1 down to start_round.

    words_asc holds [W[start_round], W[start_round + 1], ...].
    """
    st = end_state
    for offset in range(len(words_asc) - 1, -1, -1):
        st = step_backward_one(st, words_asc[offset], start_round + offset)
    return st


def remove_feed_forward(digest: tuple[int, ...], iv: tuple[int, ...] = IV) -> tuple[int, ...]:
    return tuple((digest[i] - iv[i]) & M for i in range(8))


def round_rest(state: tuple[int, ...], r: int) -> int:
    """Return a_{r+1} - W_r (mod 2^32), which is independent of W_r."""
    a, b, c, _d, e, f, g, h = state
    t1_no_w = (h + s1_big(e) + ch(e, f, g) + K[r]) & M
    t2 = (s0_big(a) + maj(a, b, c)) & M
    return (t1_no_w + t2) & M


def z3_round_rest(state_bv: tuple[z3.BitVecRef, ...], r: int) -> z3.BitVecRef:
    a, b, c, _d, e, f, g, h = state_bv
    t1_no_w = h + zs1_big(e) + zch(e, f, g) + z3.BitVecVal(K[r], 32)
    t2 = zs0_big(a) + zmaj(a, b, c)
    return t1_no_w + t2


def z3_step_one(
    state_bv: tuple[z3.BitVecRef, ...],
    w_bv: z3.BitVecRef,
    r: int,
) -> tuple[z3.BitVecRef, ...]:
    a, b, c, d, e, f, g, h = state_bv
    t1 = h + zs1_big(e) + zch(e, f, g) + z3.BitVecVal(K[r], 32) + w_bv
    t2 = zs0_big(a) + zmaj(a, b, c)
    return (t1 + t2, a, b, c, d + t1, e, f, g)


def backward_tail_constants(end_state: tuple[int, ...], s: int) -> dict[str, int]:
    """Compute all S_{s+8}-only quantities produced inside solve_8round_window(S_s, S_{s+8}, s)."""
    a = {
        s + 8: end_state[0],
        s + 7: end_state[1],
        s + 6: end_state[2],
        s + 5: end_state[3],
    }
    e = {
        s + 8: end_state[4],
        s + 7: end_state[5],
        s + 6: end_state[6],
        s + 5: end_state[7],
    }
    t1: dict[int, int] = {}
    for r in range(s + 7, s + 3, -1):
        t2 = (s0_big(a[r]) + maj(a[r], a[r - 1], a[r - 2])) & M
        t1[r] = (a[r + 1] - t2) & M
        a[r - 3] = (e[r + 1] - t1[r]) & M

    # Forward step r = s + 3 only touches a[s+3], a[s+2], a[s+1], a[s+4] -> pure S_{s+8}
    t2_sp3 = (s0_big(a[s + 3]) + maj(a[s + 3], a[s + 2], a[s + 1])) & M
    t1_sp3 = (a[s + 4] - t2_sp3) & M

    # Invariant constant for the final bridge word: W[s+7] + a[s] == C_s (mod 2^32)
    c_last = (t1[s + 7] - t1_sp3 - s1_big(e[s + 7]) - ch(e[s + 7], e[s + 6], e[s + 5]) - K[s + 7]) & M

    # Base constant for the penultimate bridge word W[s+6]:
    # W[s+6] = D_s - a[s-1] + maj(a[s+2], a[s+1], a[s]) - ch(e[s+6], e[s+5], (a[s] + t1_sp3) & M) (mod 2^32)
    d_penult = (
        t1[s + 6]
        - a[s + 3]
        + s0_big(a[s + 2])
        - s1_big(e[s + 6])
        - K[s + 6]
    ) & M

    return {
        "a_sp1": a[s + 1],
        "a_sp2": a[s + 2],
        "a_sp3": a[s + 3],
        "a_sp4": a[s + 4],
        "e_sp5": e[s + 5],
        "e_sp6": e[s + 6],
        "e_sp7": e[s + 7],
        "t1_sp3": t1_sp3,
        "t1_sp4": t1[s + 4],
        "t1_sp5": t1[s + 5],
        "t1_sp6": t1[s + 6],
        "t1_sp7": t1[s + 7],
        "C_last": c_last,
        "D_penult": d_penult,
    }


def z3_solve_8round_window(
    start_bv: tuple[z3.BitVecRef, ...],
    end_bv: tuple[z3.BitVecRef, ...],
    s: int,
) -> list[z3.BitVecRef]:
    a = {
        s: start_bv[0],
        s - 1: start_bv[1],
        s - 2: start_bv[2],
        s - 3: start_bv[3],
        s + 8: end_bv[0],
        s + 7: end_bv[1],
        s + 6: end_bv[2],
        s + 5: end_bv[3],
    }
    e = {
        s: start_bv[4],
        s - 1: start_bv[5],
        s - 2: start_bv[6],
        s - 3: start_bv[7],
        s + 8: end_bv[4],
        s + 7: end_bv[5],
        s + 6: end_bv[6],
        s + 5: end_bv[7],
    }
    t1: dict[int, z3.BitVecRef] = {}
    for r in range(s + 7, s + 3, -1):
        t2 = zs0_big(a[r]) + zmaj(a[r], a[r - 1], a[r - 2])
        t1[r] = a[r + 1] - t2
        a[r - 3] = e[r + 1] - t1[r]
    for r in range(s, s + 4):
        t2 = zs0_big(a[r]) + zmaj(a[r], a[r - 1], a[r - 2])
        t1[r] = a[r + 1] - t2
        e[r + 1] = a[r - 3] + t1[r]
    return [
        t1[r] - e[r - 3] - zs1_big(e[r]) - zch(e[r], e[r - 1], e[r - 2]) - z3.BitVecVal(K[r], 32)
        for r in range(s, s + 8)
    ]


def z3_prove_valid(claim: z3.BoolRef, timeout_ms: int = 10_000) -> tuple[bool, str, float]:
    """Prove claim is universally valid over all BitVec assignments (check negation is unsat)."""
    t0 = time.perf_counter()
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    solver.add(z3.Not(claim))
    st = solver.check()
    ms = (time.perf_counter() - t0) * 1000.0
    return (st == z3.unsat), str(st), ms


def solve_w1_minus_sigma0(rhs: int, timeout_ms: int = 5000) -> tuple[str, int | None, float]:
    """Solve (w - sigma0(w)) == rhs (mod 2^32) in Z3."""
    t0 = time.perf_counter()
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)
    w = z3.BitVec("w_1", 32)
    solver.add(w - zsigma0(w) == z3.BitVecVal(rhs & M, 32))
    st = solver.check()
    ms = (time.perf_counter() - t0) * 1000.0
    if st == z3.sat:
        val = solver.model().eval(w, model_completion=True).as_long()
        return "sat", val, ms
    return str(st), None, ms


def words_to_hex(words: tuple[int, ...] | list[int]) -> str:
    return struct.pack(f">{len(words)}I", *words).hex()


def make_standard_secret() -> tuple[list[int], bytes]:
    rng = random.Random(1337)
    secret = [rng.getrandbits(32) for _ in range(16)]
    secret[0] = struct.unpack(">I", b"LAB!")[0]
    return secret, struct.pack(">16I", *secret)


# ---------------------------------------------------------------------------
# Task 1: R17 Exact Variable Separation Proof & Verification
# ---------------------------------------------------------------------------
def run_task1(secret_block: bytes) -> dict:
    rng = random.Random(101)
    trials = 200

    # 1a. Verify step_backward is exact inverse of step_forward
    for _ in range(trials):
        st = tuple(rng.getrandbits(32) for _ in range(8))
        r = rng.randrange(0, 64)
        w = rng.getrandbits(32)
        fwd = step_forward(st, [w], start_round=r)
        bwd = step_backward_one(fwd, w, r)
        assert bwd == st

    # 1b. Empirical test of W_9 + a_2 == C (mod 2^32) for s = 2 across random S_2 and S_10
    target17 = compress_reduced(secret_block, rounds=17, feed_forward=True)
    s17 = remove_feed_forward(target17, IV)
    w_tail_zero = [0] * 7  # W[10..16]
    s10_fixed = step_backward(s17, w_tail_zero, start_round=10)
    c_fixed = backward_tail_constants(s10_fixed, s=2)["C_last"]

    invariance_matches = 0
    for _ in range(trials):
        s2_rand = tuple(rng.getrandbits(32) for _ in range(8))
        bridge = solve_8round_window(s2_rand, s10_fixed, start_round=2)
        assert step_forward(s2_rand, bridge, start_round=2) == s10_fixed
        w9 = bridge[7]
        if ((w9 + s2_rand[0]) & M) == c_fixed:
            invariance_matches += 1
    assert invariance_matches == trials

    # Also test across random S_10 values paired with random S_2 values
    random_s10_matches = 0
    for _ in range(trials):
        s2_rand = tuple(rng.getrandbits(32) for _ in range(8))
        s10_rand = tuple(rng.getrandbits(32) for _ in range(8))
        c_val = backward_tail_constants(s10_rand, s=2)["C_last"]
        w9 = solve_8round_window(s2_rand, s10_rand, start_round=2)[7]
        if ((w9 + s2_rand[0]) & M) == c_val:
            random_s10_matches += 1
    assert random_s10_matches == trials

    # 1c. Empirical test of a_2 == W_1 + rest(IV, W_0) (mod 2^32)
    a2_linear_matches = 0
    for _ in range(trials):
        w0 = rng.getrandbits(32)
        s1 = step_forward(IV, [w0], start_round=0)
        rest = round_rest(s1, r=1)
        assert rest == step_forward(s1, [0], start_round=1)[0]
        w1 = rng.getrandbits(32)
        s2 = step_forward(s1, [w1], start_round=1)
        if s2[0] == ((w1 + rest) & M):
            a2_linear_matches += 1
    assert a2_linear_matches == trials

    # 1d. Empirical test of isolated schedule equation equivalence
    sched_equiv_matches = 0
    for _ in range(trials):
        w0 = rng.getrandbits(32)
        w1 = rng.getrandbits(32)
        w_tail = [rng.getrandbits(32) for _ in range(7)]  # W[10..16]
        s10 = step_backward(s17, w_tail, start_round=10)
        c_val = backward_tail_constants(s10, s=2)["C_last"]
        s1 = step_forward(IV, [w0], start_round=0)
        rest = round_rest(s1, r=1)
        s2 = step_forward(s1, [w1], start_round=1)
        w9 = solve_8round_window(s2, s10, start_round=2)[7]
        lhs_orig = (w_tail[6] - (w0 + sigma0(w1) + w9 + sigma1(w_tail[4]))) & M
        lhs_iso = ((w1 - sigma0(w1)) - (w0 - rest + c_val + sigma1(w_tail[4]) - w_tail[6])) & M
        if lhs_orig == lhs_iso:
            sched_equiv_matches += 1
    assert sched_equiv_matches == trials

    # 1e. Exact universal Z3 bitvector proofs (over ALL 2^256 S_2, 2^256 S_10, 2^32 words)
    s2_bv = tuple(z3.BitVec(f"s2_{i}", 32) for i in range(8))
    s10_bv = tuple(z3.BitVec(f"s10_{i}", 32) for i in range(8))
    w_bridge_bv = z3_solve_8round_window(s2_bv, s10_bv, s=2)
    w9_bv = w_bridge_bv[7]

    # Build symbolic C(S_10) directly from S_10 only
    am = {10: s10_bv[0], 9: s10_bv[1], 8: s10_bv[2], 7: s10_bv[3]}
    em = {10: s10_bv[4], 9: s10_bv[5], 8: s10_bv[6], 7: s10_bv[7]}
    t1m = {}
    for r in (9, 8, 7, 6):
        t2 = zs0_big(am[r]) + zmaj(am[r], am[r - 1], am[r - 2])
        t1m[r] = am[r + 1] - t2
        am[r - 3] = em[r + 1] - t1m[r]
    t1_5_bv = am[6] - (zs0_big(am[5]) + zmaj(am[5], am[4], am[3]))
    c_bv = t1m[9] - t1_5_bv - zs1_big(em[9]) - zch(em[9], em[8], em[7]) - z3.BitVecVal(K[9], 32)

    p1_ok, p1_st, p1_ms = z3_prove_valid((w9_bv + s2_bv[0]) == c_bv)
    assert p1_ok, f"Proof 1 failed: {p1_st}"

    # Proof 2: a_2 == W_1 + rest(IV, W_0) for all (IV_sym, W_0, W_1)
    s1_bv = tuple(z3.BitVec(f"s1_{i}", 32) for i in range(8))
    w1_bv = z3.BitVec("w1_sym", 32)
    s2_from_s1 = z3_step_one(s1_bv, w1_bv, r=1)
    rest_bv = z3_round_rest(s1_bv, r=1)
    p2_ok, p2_st, p2_ms = z3_prove_valid(s2_from_s1[0] == w1_bv + rest_bv)
    assert p2_ok, f"Proof 2 failed: {p2_st}"

    # Proof 3: W_16 - (W_0 + sigma0(W_1) + W_9 + sigma1(W_14)) == (W_1 - sigma0(W_1)) - (W_0 - rest + C + sigma1(W_14) - W_16)
    w0_bv, w14_bv, w16_bv = z3.BitVecs("w0_sym w14_sym w16_sym", 32)
    w9_sub_bv = c_bv - (w1_bv + rest_bv)
    sched_eq = w16_bv == (w0_bv + zsigma0(w1_bv) + w9_sub_bv + zsigma1(w14_bv))
    iso_eq = (w1_bv - zsigma0(w1_bv)) == (w0_bv - rest_bv + c_bv + zsigma1(w14_bv) - w16_bv)
    p3_ok, p3_st, p3_ms = z3_prove_valid(sched_eq == iso_eq)
    assert p3_ok, f"Proof 3 failed: {p3_st}"

    # Also verify end-to-end equivalence plugging symbolic round-1 output into symbolic 8-round window
    w_bridge_e2e = z3_solve_8round_window(s2_from_s1, s10_bv, s=2)
    sched_e2e = w16_bv == (w0_bv + zsigma0(w1_bv) + w_bridge_e2e[7] + zsigma1(w14_bv))
    p4_ok, p4_st, p4_ms = z3_prove_valid(sched_e2e == iso_eq)
    assert p4_ok, f"Proof 4 failed: {p4_st}"

    print("[TASK 1] R17 Exact Variable Separation Proof (s=2, W[2..9], feed_forward=True)")
    print(f"  step_backward inverse check           : {trials}/{trials} PASS")
    print(f"  Empirical W_9 + a_2 == C (fixed S_10) : {invariance_matches}/{trials} PASS (C = 0x{c_fixed:08x})")
    print(f"  Empirical W_9 + a_2 == C (random S_10): {random_s10_matches}/{trials} PASS")
    print(f"  Empirical a_2 == W_1 + rest(IV, W_0)  : {a2_linear_matches}/{trials} PASS")
    print(f"  Empirical schedule residue identity   : {sched_equiv_matches}/{trials} PASS")
    print(f"  Z3 universal proof (W_9 + a_2 == C)   : {p1_ok} (negation={p1_st}, {p1_ms:.2f} ms)")
    print(f"  Z3 universal proof (a_2 == W_1 + rest): {p2_ok} (negation={p2_st}, {p2_ms:.2f} ms)")
    print(f"  Z3 universal proof (algebraic sub)    : {p3_ok} (negation={p3_st}, {p3_ms:.2f} ms)")
    print(f"  Z3 universal proof (end-to-end bridge): {p4_ok} (negation={p4_st}, {p4_ms:.2f} ms)")

    return {
        "bridge_start": 2,
        "bridge_words": "W[2..9]",
        "formulas": {
            "bridge_invariant": "(W_9 + a_2) mod 2^32 = C(S_10)",
            "C_formula": "(t1_9 - t1_5 - Sigma1(e_9) - Ch(e_9, e_8, e_7) - K[9]) mod 2^32",
            "a2_decomposition": "a_2 = (W_1 + rest(IV, W_0)) mod 2^32",
            "rest_formula": "(h_1 + Sigma1(e_1) + Ch(e_1, f_1, g_1) + K[1] + Sigma0(a_1) + Maj(a_1, b_1, c_1)) mod 2^32, where S_1 = step_forward(IV, [W_0], 0)",
            "isolated_equation": "(W_1 - sigma_0(W_1)) mod 2^32 = (W_0 - rest(IV, W_0) + C + sigma_1(W_14) - W_16) mod 2^32",
        },
        "empirical_trials": trials,
        "step_backward_inverse_verified": True,
        "w9_plus_a2_eq_C_fixed_s10_matches": invariance_matches,
        "w9_plus_a2_eq_C_random_s10_matches": random_s10_matches,
        "a2_linear_in_w1_matches": a2_linear_matches,
        "schedule_residue_identity_matches": sched_equiv_matches,
        "z3_universal_proofs": {
            "w9_plus_a2_eq_C": {"proved": p1_ok, "negation_status": p1_st, "elapsed_ms": round(p1_ms, 3)},
            "a2_eq_w1_plus_rest": {"proved": p2_ok, "negation_status": p2_st, "elapsed_ms": round(p2_ms, 3)},
            "isolated_eq_algebraic": {"proved": p3_ok, "negation_status": p3_st, "elapsed_ms": round(p3_ms, 3)},
            "isolated_eq_end_to_end_bridge": {"proved": p4_ok, "negation_status": p4_st, "elapsed_ms": round(p4_ms, 3)},
        },
        "standard_target_s17_hex": [f"0x{x:08x}" for x in s17],
        "standard_target_s10_for_zero_tail_hex": [f"0x{x:08x}" for x in s10_fixed],
        "standard_target_C_for_zero_tail_hex": f"0x{c_fixed:08x}",
    }


# ---------------------------------------------------------------------------
# Task 2: Z3 Benchmark of W_1 - sigma_0(W_1) == rhs & Genuine R17 2nd Preimage
# ---------------------------------------------------------------------------
def run_task2(secret: list[int], secret_block: bytes) -> dict:
    # Warm up Z3 once before timed benchmark
    warm_st, warm_val, warm_ms = solve_w1_minus_sigma0(0x12345678, timeout_ms=5000)
    if warm_st == "sat":
        assert warm_val is not None and ((warm_val - sigma0(warm_val)) & M) == 0x12345678

    bench_rng = random.Random(2026)
    rhs_list = [bench_rng.getrandbits(32) for _ in range(20)]
    bench_records = []
    for idx, rhs in enumerate(rhs_list):
        st, val, ms = solve_w1_minus_sigma0(rhs, timeout_ms=5000)
        verified = False
        if st == "sat" and val is not None:
            verified = ((val - sigma0(val)) & M) == rhs
            assert verified
        bench_records.append(
            {
                "index": idx,
                "rhs_hex": f"0x{rhs:08x}",
                "status": st,
                "w1_hex": f"0x{val:08x}" if val is not None else None,
                "solve_ms": round(ms, 3),
                "verified": verified,
            }
        )

    times_all = [r["solve_ms"] for r in bench_records]
    times_sat = [r["solve_ms"] for r in bench_records if r["status"] == "sat"]
    times_unsat = [r["solve_ms"] for r in bench_records if r["status"] == "unsat"]
    sat_count = sum(1 for r in bench_records if r["status"] == "sat")
    unsat_count = sum(1 for r in bench_records if r["status"] == "unsat")
    unknown_count = sum(1 for r in bench_records if r["status"] == "unknown")

    print("\n[TASK 2A] Z3 Benchmark: (W_1 - sigma_0(W_1)) == rhs (mod 2^32), 20 random rhs (seed=2026, timeout=5000ms)")
    print(f"  Warmup (0x12345678): {warm_st} in {warm_ms:.2f} ms")
    print(
        f"  SAT: {sat_count}/20 ({sat_count * 5.0:.1f}%) | UNSAT: {unsat_count}/20 | UNKNOWN: {unknown_count}/20"
    )
    print(
        f"  All ms   : min={min(times_all):.2f}, median={statistics.median(times_all):.2f}, "
        f"mean={statistics.mean(times_all):.2f}, max={max(times_all):.2f}"
    )
    if times_sat:
        print(f"  SAT ms   : mean={statistics.mean(times_sat):.2f}, median={statistics.median(times_sat):.2f}")
    if times_unsat:
        print(f"  UNSAT ms : mean={statistics.mean(times_unsat):.2f}, median={statistics.median(times_unsat):.2f}")

    # Forge genuine 17-round second preimage for standard target block
    target17 = compress_reduced(secret_block, rounds=17, feed_forward=True)
    s17 = remove_feed_forward(target17, IV)
    w_tail = [0] * 7  # W[10..16] = 0
    s10 = step_backward(s17, w_tail, start_round=10)
    c_val = backward_tail_constants(s10, s=2)["C_last"]
    w14 = w_tail[4]
    w16 = w_tail[6]

    attempts = []
    found_data = None
    for attempt_idx, w0 in enumerate(range(15), start=1):
        s1 = step_forward(IV, [w0], start_round=0)
        rest = round_rest(s1, r=1)
        rhs = (w0 - rest + c_val + sigma1(w14) - w16) & M
        st, w1, solve_ms = solve_w1_minus_sigma0(rhs, timeout_ms=5000)
        attempts.append(
            {
                "attempt": attempt_idx,
                "w0": w0,
                "w0_hex": f"0x{w0:08x}",
                "rest_hex": f"0x{rest:08x}",
                "rhs_hex": f"0x{rhs:08x}",
                "status": st,
                "w1_hex": f"0x{w1:08x}" if w1 is not None else None,
                "solve_ms": round(solve_ms, 3),
            }
        )
        if st == "sat" and w1 is not None:
            t_bridge0 = time.perf_counter()
            s2 = step_forward(s1, [w1], start_round=1)
            w_bridge = solve_8round_window(s2, s10, start_round=2)
            bridge_us = (time.perf_counter() - t_bridge0) * 1e6
            full16 = [w0, w1] + w_bridge + w_tail[:6]
            full16_bytes = struct.pack(">16I", *full16)
            w16_check = (full16[0] + sigma0(full16[1]) + full16[9] + sigma1(full16[14])) & M
            forged17 = compress_reduced(full16_bytes, rounds=17, feed_forward=True)
            digest_match = forged17 == target17
            is_different = full16 != secret
            assert w16_check == w16, f"W_16 mismatch: {w16_check:#x} != {w16:#x}"
            assert digest_match, "Forged R17 digest mismatch!"
            assert is_different, "Forged block equals secret block!"
            found_data = {
                "success": True,
                "attempts_needed": attempt_idx,
                "winning_z3_solve_ms": round(solve_ms, 3),
                "total_z3_solve_ms": round(sum(a["solve_ms"] for a in attempts), 3),
                "bridge_reconstruct_us": round(bridge_us, 3),
                "fixed_w10_to_w16": w_tail,
                "C_hex": f"0x{c_val:08x}",
                "rest_hex": f"0x{rest:08x}",
                "rhs_hex": f"0x{rhs:08x}",
                "w0": w0,
                "w0_hex": f"0x{w0:08x}",
                "w1": w1,
                "w1_hex": f"0x{w1:08x}",
                "a2_hex": f"0x{s2[0]:08x}",
                "w9_hex": f"0x{full16[9]:08x}",
                "w9_plus_a2_hex": f"0x{(full16[9] + s2[0]) & M:08x}",
                "w16_expanded_hex": f"0x{w16_check:08x}",
                "target17_hex": words_to_hex(target17),
                "forged17_hex": words_to_hex(forged17),
                "digest_match": digest_match,
                "different_from_secret": is_different,
                "secret_hex": [f"0x{x:08x}" for x in secret],
                "full16_hex": [f"0x{x:08x}" for x in full16],
            }
            break

    assert found_data is not None, "No SAT candidate found in W_0 = 0..14!"

    print("\n[TASK 2B] Genuine 17-Round Second Preimage (feed_forward=True, W[10..16]=0)")
    print(f"  Attempts needed : {found_data['attempts_needed']} (winning W_0 = {found_data['w0_hex']})")
    print(f"  Winning W_1     : {found_data['w1_hex']}")
    print(f"  Z3 solve time   : {found_data['winning_z3_solve_ms']:.3f} ms (total across attempts: {found_data['total_z3_solve_ms']:.3f} ms)")
    print(f"  Bridge time     : {found_data['bridge_reconstruct_us']:.2f} us")
    print(f"  W_16 check      : {found_data['w16_expanded_hex']} (expected 0x00000000)")
    print(f"  target17        : {found_data['target17_hex']}")
    print(f"  forged17        : {found_data['forged17_hex']}")
    print(f"  Match / Distinct: {found_data['digest_match']} / {found_data['different_from_secret']}")
    print(f"  full16 hex      : {found_data['full16_hex']}")

    return {
        "benchmark_seed": 2026,
        "benchmark_count": 20,
        "timeout_ms": 5000,
        "warmup": {
            "rhs_hex": "0x12345678",
            "status": warm_st,
            "w1_hex": f"0x{warm_val:08x}" if warm_val is not None else None,
            "solve_ms": round(warm_ms, 3),
        },
        "summary": {
            "sat_count": sat_count,
            "unsat_count": unsat_count,
            "unknown_count": unknown_count,
            "sat_rate": sat_count / 20.0,
            "min_ms": round(min(times_all), 3),
            "median_ms": round(statistics.median(times_all), 3),
            "mean_ms": round(statistics.mean(times_all), 3),
            "max_ms": round(max(times_all), 3),
            "sat_mean_ms": round(statistics.mean(times_sat), 3) if times_sat else None,
            "sat_median_ms": round(statistics.median(times_sat), 3) if times_sat else None,
            "unsat_mean_ms": round(statistics.mean(times_unsat), 3) if times_unsat else None,
            "unsat_median_ms": round(statistics.median(times_unsat), 3) if times_unsat else None,
        },
        "benchmark_trials": bench_records,
        "r17_second_preimage": found_data,
        "r17_attempts": attempts,
    }


# ---------------------------------------------------------------------------
# Task 3: R17 / R18 / R19 Message Schedule Coupling Analysis & R18 Z3 Tests
# ---------------------------------------------------------------------------
def analyze_bridge_taps(rounds: int) -> dict:
    eqs = {
        f"W_{k}": {k - 16, k - 15, k - 7, k - 2, k}
        for k in range(16, rounds)
    }
    union_taps = set().union(*eqs.values()) if eqs else set()
    placements = []
    for s in range(0, rounds - 7):
        window = set(range(s, s + 8))
        per_eq = {name: sorted(window & taps) for name, taps in eqs.items()}
        total_incidences = sum(len(v) for v in per_eq.values())
        unique_hits = sorted(window & union_taps)
        eqs_hit = sum(1 for v in per_eq.values() if v)
        placements.append(
            {
                "s": s,
                "window": f"W[{s}..{s + 7}]",
                "per_eq_hits": per_eq,
                "total_tap_incidences": total_incidences,
                "unique_tap_count": len(unique_hits),
                "unique_taps": unique_hits,
                "equations_hit": eqs_hit,
            }
        )
    min_inc = min(p["total_tap_incidences"] for p in placements)
    min_uniq = min(p["unique_tap_count"] for p in placements)
    min_eqs = min(p["equations_hit"] for p in placements)
    return {
        "rounds": rounds,
        "equations": {name: sorted(taps) for name, taps in eqs.items()},
        "num_placements": len(placements),
        "min_total_tap_incidences": min_inc,
        "best_s_by_total_incidences": [p["s"] for p in placements if p["total_tap_incidences"] == min_inc],
        "min_unique_taps": min_uniq,
        "best_s_by_unique_taps": [p["s"] for p in placements if p["unique_tap_count"] == min_uniq],
        "min_equations_hit": min_eqs,
        "placements": placements,
    }


def empirical_state_word_sensitivity(s: int, target_word_idx: int, trials: int = 30, seed: int = 303) -> list[str]:
    """Return names of state words in S_s = (a_s, b_s, c_s, d_s, e_s, f_s, g_s, h_s) that change W[target_word_idx]."""
    names = ["a_s", "b_s", "c_s", "d_s", "e_s", "f_s", "g_s", "h_s"]
    offset = target_word_idx - s
    rng = random.Random(seed)
    sensitive = []
    for wi, wname in enumerate(names):
        changed = False
        for _ in range(trials):
            st1 = [rng.getrandbits(32) for _ in range(8)]
            st2 = list(st1)
            st2[wi] ^= rng.randint(1, M)
            end_st = tuple(rng.getrandbits(32) for _ in range(8))
            w1 = solve_8round_window(tuple(st1), end_st, start_round=s)[offset]
            w2 = solve_8round_window(tuple(st2), end_st, start_round=s)[offset]
            if w1 != w2:
                changed = True
                break
        if changed:
            sensitive.append(wname)
    return sensitive


def run_r18_z3_s3(
    target18: tuple[int, ...],
    w0_fixed: int | None,
    timeout_ms: int = 12_000,
) -> dict:
    """Collapsed R=18 formulation using bridge at s=3 (W[3..10]) and W[11..17]=0."""
    s18 = remove_feed_forward(target18, IV)
    w_tail = [0] * 7  # W[11..17]
    s11 = step_backward(s18, w_tail, start_round=11)
    tc = backward_tail_constants(s11, s=3)
    a4 = z3.BitVecVal(tc["a_sp1"], 32)
    a5 = z3.BitVecVal(tc["a_sp2"], 32)
    e8 = z3.BitVecVal(tc["e_sp5"], 32)
    e9 = z3.BitVecVal(tc["e_sp6"], 32)
    t1_6 = z3.BitVecVal(tc["t1_sp3"], 32)
    c3 = z3.BitVecVal(tc["C_last"], 32)
    d3 = z3.BitVecVal(tc["D_penult"], 32)
    w14_bv = z3.BitVecVal(w_tail[3], 32)
    w15_bv = z3.BitVecVal(w_tail[4], 32)
    w16_bv = z3.BitVecVal(w_tail[5], 32)
    w17_bv = z3.BitVecVal(w_tail[6], 32)

    t0 = time.perf_counter()
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)

    iv_bv = tuple(z3.BitVecVal(v, 32) for v in IV)
    if w0_fixed is None:
        w0_bv = z3.BitVec("w_0", 32)
        s1_bv = z3_step_one(iv_bv, w0_bv, r=0)
    else:
        w0_bv = z3.BitVecVal(w0_fixed, 32)
        s1_int = step_forward(IV, [w0_fixed], start_round=0)
        s1_bv = tuple(z3.BitVecVal(v, 32) for v in s1_int)

    w1_bv = z3.BitVec("w_1", 32)
    w2_bv = z3.BitVec("w_2", 32)
    s2_bv = z3_step_one(s1_bv, w1_bv, r=1)
    a2_bv = s2_bv[0]
    a3_bv = w2_bv + z3_round_rest(s2_bv, r=2)

    w10_bv = c3 - a3_bv
    w9_bv = d3 - a2_bv + zmaj(a5, a4, a3_bv) - zch(e9, e8, a3_bv + t1_6)

    solver.add(w16_bv == w0_bv + zsigma0(w1_bv) + w9_bv + zsigma1(w14_bv))
    solver.add(w17_bv == w1_bv + zsigma0(w2_bv) + w10_bv + zsigma1(w15_bv))

    st = solver.check()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    result = {
        "placement": "s=3 (W[3..10])",
        "free_words": ["W_1", "W_2"] if w0_fixed is not None else ["W_0", "W_1", "W_2"],
        "fixed_words": f"W_0=0x{w0_fixed:08x}, W[11..17]=0" if w0_fixed is not None else "W[11..17]=0",
        "timeout_ms": timeout_ms,
        "status": str(st),
        "elapsed_ms": round(elapsed_ms, 3),
        "verified": False,
    }
    if st == z3.sat:
        m = solver.model()
        w0_val = w0_fixed if w0_fixed is not None else m.eval(w0_bv, model_completion=True).as_long()
        w1_val = m.eval(w1_bv, model_completion=True).as_long()
        w2_val = m.eval(w2_bv, model_completion=True).as_long()
        s3_int = step_forward(IV, [w0_val, w1_val, w2_val], start_round=0)
        bridge = solve_8round_window(s3_int, s11, start_round=3)
        full16 = [w0_val, w1_val, w2_val] + bridge + w_tail[:5]
        forged18 = compress_reduced(struct.pack(">16I", *full16), rounds=18, feed_forward=True)
        result["verified"] = forged18 == target18
        result["full16_hex"] = [f"0x{x:08x}" for x in full16]
        result["forged18_hex"] = words_to_hex(forged18)
    return result


def run_r18_z3_s2(target18: tuple[int, ...], timeout_ms: int = 12_000) -> dict:
    """Collapsed R=18 formulation using bridge at s=2 (W[2..9]) and W[10..17]=0, with (W_0, W_1) free."""
    s18 = remove_feed_forward(target18, IV)
    w_tail = [0] * 8  # W[10..17]
    s10 = step_backward(s18, w_tail, start_round=10)
    tc = backward_tail_constants(s10, s=2)
    a3_const = z3.BitVecVal(tc["a_sp1"], 32)
    c2_const = z3.BitVecVal(tc["C_last"], 32)
    w10_bv = z3.BitVecVal(w_tail[0], 32)
    w14_bv = z3.BitVecVal(w_tail[4], 32)
    w15_bv = z3.BitVecVal(w_tail[5], 32)
    w16_bv = z3.BitVecVal(w_tail[6], 32)
    w17_bv = z3.BitVecVal(w_tail[7], 32)

    t0 = time.perf_counter()
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)

    iv_bv = tuple(z3.BitVecVal(v, 32) for v in IV)
    w0_bv, w1_bv = z3.BitVecs("w_0 w_1", 32)
    s1_bv = z3_step_one(iv_bv, w0_bv, r=0)
    rest1_bv = z3_round_rest(s1_bv, r=1)
    s2_bv = z3_step_one(s1_bv, w1_bv, r=1)
    w2_bv = a3_const - z3_round_rest(s2_bv, r=2)

    # Separated W_16 + coupled W_17
    solver.add((w1_bv - zsigma0(w1_bv)) == (w0_bv - rest1_bv + c2_const + zsigma1(w14_bv) - w16_bv))
    solver.add(w17_bv == w1_bv + zsigma0(w2_bv) + w10_bv + zsigma1(w15_bv))

    st = solver.check()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    result = {
        "placement": "s=2 (W[2..9])",
        "free_words": ["W_0", "W_1"],
        "fixed_words": "W[10..17]=0",
        "timeout_ms": timeout_ms,
        "status": str(st),
        "elapsed_ms": round(elapsed_ms, 3),
        "verified": False,
    }
    if st == z3.sat:
        m = solver.model()
        w0_val = m.eval(w0_bv, model_completion=True).as_long()
        w1_val = m.eval(w1_bv, model_completion=True).as_long()
        s2_int = step_forward(IV, [w0_val, w1_val], start_round=0)
        bridge = solve_8round_window(s2_int, s10, start_round=2)
        full16 = [w0_val, w1_val] + bridge + w_tail[:6]
        forged18 = compress_reduced(struct.pack(">16I", *full16), rounds=18, feed_forward=True)
        result["verified"] = forged18 == target18
        result["full16_hex"] = [f"0x{x:08x}" for x in full16]
        result["forged18_hex"] = words_to_hex(forged18)
    return result


def run_task3(secret_block: bytes) -> dict:
    tap_analysis = {
        "R17": analyze_bridge_taps(17),
        "R18": analyze_bridge_taps(18),
        "R19": analyze_bridge_taps(19),
    }

    print("\n[TASK 3A] Contiguous 8-Round Bridge Tap-Coverage Enumeration")
    for label, info in tap_analysis.items():
        print(
            f"  {label}: {info['num_placements']} placements | "
            f"min total tap incidences = {info['min_total_tap_incidences']} (s in {info['best_s_by_total_incidences']}) | "
            f"min unique taps = {info['min_unique_taps']} (s in {info['best_s_by_unique_taps']}) | "
            f"min eqs hit = {info['min_equations_hit']}"
        )
        for p in info["placements"]:
            print(
                f"    s={p['s']:>2} {p['window']:<9} | total={p['total_tap_incidences']} | "
                f"unique={p['unique_tap_count']} {str(p['unique_taps']):<20} | eqs={p['equations_hit']} | {p['per_eq_hits']}"
            )

    # Algebraic + Z3 symbolic + empirical inspection for R=18 cleanest placements
    rng = random.Random(304)
    trials = 200

    # --- s = 3 (W[3..10]): hits W_9 (index 6) and W_10 (index 7) ---
    s3_w10_matches = 0
    s3_w9_formula_matches = 0
    s3_w9_plus_a2_fixed_a3_matches = 0
    s3_w9_plus_a2_varied_a3_changes = 0
    for _ in range(trials):
        s11 = tuple(rng.getrandbits(32) for _ in range(8))
        tc = backward_tail_constants(s11, s=3)
        s3 = tuple(rng.getrandbits(32) for _ in range(8))
        bridge = solve_8round_window(s3, s11, start_round=3)
        w9, w10 = bridge[6], bridge[7]
        a3, a2 = s3[0], s3[1]
        if ((w10 + a3) & M) == tc["C_last"]:
            s3_w10_matches += 1
        w9_pred = (
            tc["D_penult"]
            - a2
            + maj(tc["a_sp2"], tc["a_sp1"], a3)
            - ch(tc["e_sp6"], tc["e_sp5"], (a3 + tc["t1_sp3"]) & M)
        ) & M
        if w9 == w9_pred:
            s3_w9_formula_matches += 1

        # Hold a_3 fixed, randomize all other 7 words of S_3 (including a_2 = b_3)
        s3_same_a3 = (a3,) + tuple(rng.getrandbits(32) for _ in range(7))
        w9_b = solve_8round_window(s3_same_a3, s11, start_round=3)[6]
        if ((w9 + a2) & M) == ((w9_b + s3_same_a3[1]) & M):
            s3_w9_plus_a2_fixed_a3_matches += 1

        # Vary a_3 only
        s3_diff_a3 = (a3 ^ rng.randint(1, M),) + s3[1:]
        w9_c = solve_8round_window(s3_diff_a3, s11, start_round=3)[6]
        if ((w9 + a2) & M) != ((w9_c + a2) & M):
            s3_w9_plus_a2_varied_a3_changes += 1

    assert s3_w10_matches == trials
    assert s3_w9_formula_matches == trials
    assert s3_w9_plus_a2_fixed_a3_matches == trials

    # Universal Z3 proofs for s = 3
    s3_bv = tuple(z3.BitVec(f"s3_{i}", 32) for i in range(8))
    s11_bv = tuple(z3.BitVec(f"s11_{i}", 32) for i in range(8))
    br3_bv = z3_solve_8round_window(s3_bv, s11_bv, s=3)
    am3 = {11: s11_bv[0], 10: s11_bv[1], 9: s11_bv[2], 8: s11_bv[3]}
    em3 = {11: s11_bv[4], 10: s11_bv[5], 9: s11_bv[6], 8: s11_bv[7]}
    t1m3 = {}
    for r in (10, 9, 8, 7):
        t2 = zs0_big(am3[r]) + zmaj(am3[r], am3[r - 1], am3[r - 2])
        t1m3[r] = am3[r + 1] - t2
        am3[r - 3] = em3[r + 1] - t1m3[r]
    t1_6_bv = am3[7] - (zs0_big(am3[6]) + zmaj(am3[6], am3[5], am3[4]))
    c3_bv = t1m3[10] - t1_6_bv - zs1_big(em3[10]) - zch(em3[10], em3[9], em3[8]) - z3.BitVecVal(K[10], 32)
    d3_bv = t1m3[9] - am3[6] + zs0_big(am3[5]) - zs1_big(em3[9]) - z3.BitVecVal(K[9], 32)
    w9_exact_bv = d3_bv - s3_bv[1] + zmaj(am3[5], am3[4], s3_bv[0]) - zch(em3[9], em3[8], s3_bv[0] + t1_6_bv)

    ps3_w10_ok, ps3_w10_st, ps3_w10_ms = z3_prove_valid((br3_bv[7] + s3_bv[0]) == c3_bv)
    ps3_w9_ok, ps3_w9_st, ps3_w9_ms = z3_prove_valid(br3_bv[6] == w9_exact_bv)
    assert ps3_w10_ok and ps3_w9_ok

    # --- s = 2 (W[2..9]): hits W_2 (index 0) and W_9 (index 7) ---
    s2_bv = tuple(z3.BitVec(f"s2r18_{i}", 32) for i in range(8))
    s10_bv = tuple(z3.BitVec(f"s10r18_{i}", 32) for i in range(8))
    br2_bv = z3_solve_8round_window(s2_bv, s10_bv, s=2)
    am2 = {10: s10_bv[0], 9: s10_bv[1], 8: s10_bv[2], 7: s10_bv[3]}
    em2 = {10: s10_bv[4], 9: s10_bv[5], 8: s10_bv[6], 7: s10_bv[7]}
    for r in (9, 8, 7, 6):
        t2 = zs0_big(am2[r]) + zmaj(am2[r], am2[r - 1], am2[r - 2])
        t1_r = am2[r + 1] - t2
        am2[r - 3] = em2[r + 1] - t1_r
    ps2_w2_ok, ps2_w2_st, ps2_w2_ms = z3_prove_valid((br2_bv[0] + z3_round_rest(s2_bv, r=2)) == am2[3])
    assert ps2_w2_ok

    # Word-sensitivity map across all 5 tied-minimum R=18 placements (s = 2..6)
    min_placement_sensitivities = {}
    for s_val in (2, 3, 4, 5, 6):
        hits = [2, 9] if s_val == 2 else [9, 10]
        min_placement_sensitivities[f"s={s_val}"] = {
            f"W_{w}": empirical_state_word_sensitivity(s_val, w, trials=30, seed=400 + s_val * 20 + w)
            for w in hits
        }

    print("\n[TASK 3B] R=18 Algebraic Separation Inspection")
    print(f"  s=3 (W[3..10]): (W_10 + a_3) == C_3(S_11) -> empirical {s3_w10_matches}/{trials}, Z3 proved={ps3_w10_ok} ({ps3_w10_ms:.2f} ms)")
    print(f"  s=3 (W[3..10]): exact W_9 closed form     -> empirical {s3_w9_formula_matches}/{trials}, Z3 proved={ps3_w9_ok} ({ps3_w9_ms:.2f} ms)")
    print(f"  s=3 (W[3..10]): W_9 + a_2 const (fix a_3) -> {s3_w9_plus_a2_fixed_a3_matches}/{trials}")
    print(f"  s=3 (W[3..10]): W_9 + a_2 varies (var a_3)-> {s3_w9_plus_a2_varied_a3_changes}/{trials}")
    print(f"  s=2 (W[2..9]) : (W_2 + rest_2(S_2)) == a_3(S_10) -> Z3 proved={ps2_w2_ok} ({ps2_w2_ms:.2f} ms)")
    print("  S_s word sensitivities for all tied-minimum R=18 placements:")
    for k_name, smap in min_placement_sensitivities.items():
        print(f"    {k_name}: {smap}")

    # Timed Z3 runs on R=18 (timeout = 12,000 ms)
    target18 = compress_reduced(secret_block, rounds=18, feed_forward=True)
    print(f"\n[TASK 3C] Timed Z3 Tests on Reduced R=18 (target18={words_to_hex(target18)}, timeout=12000ms)")
    z3_tests = [
        run_r18_z3_s3(target18, w0_fixed=0, timeout_ms=12_000),
        run_r18_z3_s2(target18, timeout_ms=12_000),
        run_r18_z3_s3(target18, w0_fixed=None, timeout_ms=12_000),
    ]
    for res in z3_tests:
        print(
            f"  {res['placement']:<14} | free={','.join(res['free_words']):<11} | "
            f"{res['fixed_words']:<24} | status={res['status']:<7} | "
            f"{res['elapsed_ms']:>9.2f} ms | verified={res['verified']}"
        )

    return {
        "tap_coverage": tap_analysis,
        "r18_algebraic_inspection": {
            "s3_W3_to_W10": {
                "hit_words": ["W_9", "W_10"],
                "w10_plus_a3_eq_C3_empirical": f"{s3_w10_matches}/{trials}",
                "w10_plus_a3_eq_C3_z3_proved": ps3_w10_ok,
                "w10_plus_a3_eq_C3_z3_ms": round(ps3_w10_ms, 3),
                "w9_closed_form": "W_9 = (D_3(S_11) - a_2 + Maj(a_5, a_4, a_3) - Ch(e_9, e_8, (a_3 + t1_6) mod 2^32)) mod 2^32",
                "D3_formula": "(t1_9 - a_6 + Sigma0(a_5) - Sigma1(e_9) - K[9]) mod 2^32",
                "w9_depends_on_S3_words": min_placement_sensitivities["s=3"]["W_9"],
                "w10_depends_on_S3_words": min_placement_sensitivities["s=3"]["W_10"],
                "w9_closed_form_empirical": f"{s3_w9_formula_matches}/{trials}",
                "w9_closed_form_z3_proved": ps3_w9_ok,
                "w9_closed_form_z3_ms": round(ps3_w9_ms, 3),
                "w9_plus_a2_invariant_when_a3_fixed": f"{s3_w9_plus_a2_fixed_a3_matches}/{trials}",
                "w9_plus_a2_changed_when_a3_varied": f"{s3_w9_plus_a2_varied_a3_changes}/{trials}",
                "separable": False,
                "coupling_reason": (
                    "W_10 + a_3 = C_3(S_11) is strictly invariant, and W_9 drops 6 of 8 S_3 words "
                    "(only a_3 and b_3 = a_2 remain, with no Sigma0/Sigma1 on a_3). However, "
                    "Maj(a_5, a_4, a_3) and Ch(e_9, e_8, a_3 + t1_6) tie W_16 to a_3 = W_2 + rest_2(IV, W_0, W_1), "
                    "while W_17 ties W_2 - sigma_0(W_2) back to W_1 and rest_2(IV, W_0, W_1), creating bidirectional coupling."
                ),
            },
            "s2_W2_to_W9": {
                "hit_words": ["W_2", "W_9"],
                "w9_plus_a2_eq_C2_z3_proved": True,
                "w2_closed_form": "W_2 = (a_3(S_10) - rest_2(S_2)) mod 2^32",
                "w2_plus_rest2_eq_a3_z3_proved": ps2_w2_ok,
                "w2_plus_rest2_eq_a3_z3_ms": round(ps2_w2_ms, 3),
                "w2_depends_on_S2_words": min_placement_sensitivities["s=2"]["W_2"],
                "w9_depends_on_S2_words": min_placement_sensitivities["s=2"]["W_9"],
                "separable": False,
                "coupling_reason": (
                    "W_16 still isolates W_1 - sigma_0(W_1) = rhs(W_0, S_10, W_14, W_16) cleanly, "
                    "so fixing W_0 and W[10..17] pins W_1 down (~1 solution), leaving W_17 "
                    "(W_1 + sigma_0(a_3(S_10) - rest_2(IV, W_0, W_1)) + W_10 + sigma_1(W_15) = W_17) "
                    "as an overdetermined 32-bit check (~2^-32 pass probability per candidate W_0). "
                    "Freeing W_0 couples both equations through round 0 (S_1) and round 1 (rest_2)."
                ),
            },
            "all_tied_min_placements_state_sensitivity": min_placement_sensitivities,
        },
        "target18_hex": words_to_hex(target18),
        "r18_z3_tests": z3_tests,
    }


def main() -> None:
    secret, secret_block = make_standard_secret()
    out = {
        "metadata": {
            "z3_version": z3.get_version_string(),
            "feed_forward": True,
            "standard_secret_seed": 1337,
            "standard_secret_w0_ascii": "LAB!",
        },
        "task1_r17_separation": run_task1(secret_block),
        "task2_r17_benchmark_and_preimage": run_task2(secret, secret_block),
        "task3_r18_r19_coupling": run_task3(secret_block),
    }
    out_path = os.path.join(INTERMEDIATE_DIR, "track1_results.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=2)
    print(f"\n[DONE] Wrote machine-readable summary to {out_path}")


if __name__ == "__main__":
    main()

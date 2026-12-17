"""Compare 4 models on 64-round SHA-256 truncated preimage: Brute Force, Grover, Lloyd P-CTC, and Deutsch D-CTC."""

import hashlib
import json
import math
import os
import struct
import sys
import time
import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
import track5_dctc_sim as dctc


def grover_trajectory(n: int, solutions: set[int], max_steps: int) -> list[float]:
    """Exact statevector simulation of Grover's algorithm starting from |+>^k."""
    psi = np.full(n, 1.0 / math.sqrt(n), dtype=np.float64)
    oracle = np.ones(n, dtype=np.float64)
    for s in solutions:
        oracle[s] = -1.0
    probs = []
    sol_idx = sorted(solutions)
    for _ in range(max_steps + 1):
        probs.append(float(np.sum(psi[sol_idx] ** 2)) if sol_idx else 0.0)
        # Oracle phase flip
        psi = psi * oracle
        # Diffusion operator: 2|s><s| - I
        psi = 2.0 * float(np.mean(psi)) - psi
    return probs


def lloyd_pctc_sim(n: int, solutions: set[int], mode: str = "increment") -> dict:
    """Exact Lloyd et al. Bell-pair teleportation P-CTC simulation.

    Prepare |Phi+>_{AB} x |0>_R where A enters the CTC loop with output register R,
    apply unitary V_{AR}: |x>_A |0>_R -> |C'(x)>_A |x>_R (if x in S) else |C'(x)>_A |N>_R (fail slot),
    then postselect (A, B) onto <Phi+|_{AB}.
    For output state |psi_tilde>_R = (1/N) sum_{x: C'(x) == x} |out(x)>_R:
      - If no x satisfies C'(x) == x (e.g. m=0 on increment/flip_lsb), ||psi_tilde||^2 = 0 (undefined / forbidden).
      - Otherwise renormalize |psi_out> = |psi_tilde> / ||psi_tilde||.
    """
    nxt = dctc.build_transition(n, solutions, mode=mode)
    fixed_points = [x for x in range(n) if nxt[x] == x]
    # Direct PostBQP (single uniform register |+>^k, postselect on flag=1 without Bell loop)
    p_post_bqp = len(solutions) / n

    # Exact Bell-state P-CTC unnormalized amplitude vector over R (dim n + 1; index n is 'not-solution' tag)
    psi_tilde = np.zeros(n + 1, dtype=np.complex128)
    for x in fixed_points:
        out_slot = x if x in solutions else n
        psi_tilde[out_slot] += 1.0 / n
    p_post_bell = float(np.real(np.vdot(psi_tilde, psi_tilde)))
    if p_post_bell == 0.0:
        return {
            "defined": False,
            "fixed_points": fixed_points,
            "p_post_bell": 0.0,
            "p_post_bqp": p_post_bqp,
            "p_solution_pct": None,
            "note": "0/0 undefined (paradox forbidden)",
        }
    psi_out = psi_tilde / math.sqrt(p_post_bell)
    p_sol = float(sum(np.abs(psi_out[s]) ** 2 for s in solutions))
    # Also compute coherent flag-only Bell postselection (|x>_A |0>_F -> |C'(x)>_A |1>_F) -> (m/N)^2
    p_post_bell_flag_only = (len(fixed_points) / n) ** 2
    return {
        "defined": True,
        "fixed_points": fixed_points,
        "p_post_bell": p_post_bell,
        "p_post_bell_flag_only": p_post_bell_flag_only,
        "p_post_bqp": p_post_bqp,
        "p_solution_pct": round(p_sol * 100.0, 2),
        "p_each_sol": {s: round(float(np.abs(psi_out[s]) ** 2) * 100.0, 2) for s in solutions},
    }


def find_m_target(k: int, target_m: int) -> tuple[int, list[int]]:
    for salt in range(30):
        prefix = f"DCTCLAB:{salt}:".encode() if salt else b"DCTCLAB:"
        n = 1 << k
        buckets: dict[int, list[int]] = {}
        for x in range(n):
            y = dctc.h64_trunc(x, k, prefix)
            buckets.setdefault(y, []).append(x)
        for y in range(n):
            if len(buckets.get(y, [])) == target_m:
                return y, buckets.get(y, [])
    raise RuntimeError(f"No bucket with m={target_m} found for k={k}")


def main() -> None:
    print("=== 1. k=4 (N=16, 64-round SHA-256) Trajectory: Grover vs D-CTC iter vs Brute Force (y*=0x0, x*=9) ===")
    n4 = 16
    targets4 = dctc.find_targets_by_multiplicity(4)
    y1, sols1 = targets4["m1"]
    g_traj = grover_trajectory(n4, set(sols1), max_steps=15)
    theta = math.asin(1.0 / math.sqrt(n4))
    traj_rows = []
    print(f"  theta = arcsin(1/4) = {theta:.6f} rad | optimal t* = floor(pi/(4*theta)) = {int(math.pi / (4 * theta))}")
    print(f"  {'t':>2} | {'Grover %':>9} | {'sin²((2t+1)θ)':>13} | {'D-CTC iter %':>12} | {'Brute worst %':>13}")
    for t in range(16):
        g_th = math.sin((2 * t + 1) * theta) ** 2 * 100.0
        g_sim = g_traj[t] * 100.0
        assert abs(g_sim - g_th) < 1e-11
        lin = (t + 1) / n4 * 100.0
        print(f"  {t:>2} | {g_sim:>8.2f}% | {g_th:>12.2f}% | {lin:>11.2f}% | {lin:>12.2f}%")
        traj_rows.append({"t": t, "grover_pct": round(g_sim, 2), "linear_pct": round(lin, 2)})

    # Grover souffle overshoot when m=2 but stopping at m=1's t*=3
    y2, sols2 = targets4["m2"]
    g_m2 = grover_trajectory(n4, set(sols2), max_steps=6)
    print(f"\n  [Overshoot demo] Same k=4 with m=2 collision sols={sols2} (y*=0x{y2:x}):")
    print(f"    t=0..6: {[round(p*100, 2) for p in g_m2]}% (peaks at t=2: {g_m2[2]*100:.2f}%, drops at t=3: {g_m2[3]*100:.2f}%!)")

    print("\n=== 2. Lloyd P-CTC vs Deutsch D-CTC Behavior Matrix (k=4, N=16, 64-round SHA-256) ===")
    pctc_rows = {}
    for label, mode in [("m1", "increment"), ("m0", "increment"), ("m2", "increment"), ("m1", "flip_lsb")]:
        yt, sl = targets4[label]
        res = lloyd_pctc_sim(n4, set(sl), mode=mode)
        key = f"{label}_{mode}"
        pctc_rows[key] = res
        p_str = f"{res['p_solution_pct']:.2f}%" if res["defined"] else "UNDEFINED (0/0)"
        print(f"  {key:<14} | sols={str(sl):<8} | P-CTC={p_str:<16} | p_post(Bell)={res['p_post_bell']:.6f} | p_post(PostBQP)={res['p_post_bqp']:.4f}")

    # Verify flip_lsb with a 2-cycle is immune in P-CTC because C'(x) != x for every wrong x!
    # Also test what happens in P-CTC if a circuit accidentally has a WRONG 1-cycle (C'(x_bad) = x_bad) -> pollutes 50/50

    print("\n=== 3. Scaling Table: k = 4, 5, 6, 7, 8, 9, 10, 12 (m = 1, 64-round SHA-256) ===")
    scaling = []
    for k in [4, 5, 6, 7, 8, 9, 10, 12]:
        n = 1 << k
        yt, sl = find_m_target(k, 1)
        t_opt = int(round((math.pi / 4.0) * math.sqrt(n) - 0.5))
        t0 = time.perf_counter()
        gp = grover_trajectory(n, set(sl), max_steps=t_opt)
        g_ms = (time.perf_counter() - t0) * 1000.0
        peak_p = gp[t_opt] * 100.0
        # Also evaluate worst-case classical D-CTC/brute steps = n - 1
        bf_avg = (n + 1) / 2.0
        p_bell_log2 = -2 * k
        speedup = (n - 1) / t_opt
        print(
            f"  k={k:>2} (N={n:>4}) | BF avg={bf_avg:>6.1f} | D-CTC steps={n-1:>4} | "
            f"Grover t*={t_opt:>2} (peak={peak_p:>6.2f}%, {g_ms:>5.2f}ms, {speedup:>5.1f}x) | "
            f"P-CTC p_bell=2^{p_bell_log2}"
        )
        scaling.append({
            "k": k,
            "n": n,
            "bf_avg": bf_avg,
            "dctc_sim_steps": n - 1,
            "grover_t_opt": t_opt,
            "grover_peak_pct": round(peak_p, 2),
            "grover_sim_ms": round(g_ms, 2),
            "grover_speedup_vs_worst": round(speedup, 1),
            "pctc_bell_log2": p_bell_log2,
        })

    # Verify exact k=256 Grover optimal queries
    log2_g256 = math.log2(math.pi / 4.0) + 128.0
    print(f"\n=== 4. Exact k=256 Reference ===")
    print(f"  Brute force worst = 2^256 (avg ~ 2^255)")
    print(f"  Grover optimal t* = floor((pi/4) * 2^128) ~ 2^{log2_g256:.2f} sequential oracle queries")
    print(f"  P-CTC (Bell) survival prob (m=1) = 2^-512 | PostBQP direct = 2^-256")
    print(f"  D-CTC superoperator dim = 2^512 x 2^512 (2^1024 entries), sim steps = 2^256 - 1")

    out = os.path.join(os.path.dirname(__file__), "track6_quantum_showdown.json")
    with open(out, "w", encoding="utf-8") as fh:
        json.dump({"k4_traj": traj_rows, "k4_grover_m2": [round(p*100, 2) for p in g_m2], "pctc_k4": pctc_rows, "scaling": scaling}, fh, indent=2)
    print(f"\n[SAVED] {out}")


if __name__ == "__main__":
    main()

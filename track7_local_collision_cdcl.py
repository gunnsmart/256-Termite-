"""Reduced-round SHA-256 lab (Track 7):
1. 100% cancelling Local Collisions (disturbance-correction bubbles) for R=16, R=17, R=18 (feed_forward=True).
2. Apples-to-apples solver shootout: Z3 5.5.0 (native BV & DIMACS SAT) vs CaDiCaL 1.9.5 vs Kissat on identical bit-blasted CNFs.
3. Pushing R=19 (s=4 bridge W[4..11]) with Double and Triple Boolean Absorption.
"""

from __future__ import annotations

import json
import multiprocessing as mp
import os
import random
import struct
import sys
import tempfile
import time
from typing import Any

import z3

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
import sha256_lab_part1 as p1
import sha256_lab_part3_proof as p3
import track4_r18_absorption as t4

M, K, IV = p3.M, p3.K, p3.IV
OUT_JSON = os.path.join(SCRIPT_DIR, "track7_results.json")


def pack16(words: list[int]) -> bytes:
    return struct.pack(">16I", *(w & M for w in words))


def state_hex(st: tuple[int, ...]) -> str:
    return struct.pack(">8I", *(x & M for x in st)).hex()


def make_secret_block() -> list[int]:
    rng = random.Random(1337)
    sec = [rng.getrandbits(32) for _ in range(16)]
    sec[0] = struct.unpack(">I", b"LAB!")[0]
    return sec


def trace_pair(m1: list[int], m2: list[int], max_round: int = 20) -> dict[str, Any]:
    w1 = p1.expand_words(pack16(m1), max_round)
    w2 = p1.expand_words(pack16(m2), max_round)
    s1, s2 = IV, IV
    state_hd = [0]
    for r in range(max_round):
        s1 = p3.step_forward(s1, [w1[r]], start_round=r)
        s2 = p3.step_forward(s2, [w2[r]], start_round=r)
        state_hd.append(p1.hamming_words(s1, s2))
    word_hd = [(a ^ b).bit_count() for a, b in zip(w1, w2)]
    return {"state_hd": state_hd, "word_hd": word_hd}


# ---------------------------------------------------------------------------
# Z3 symbolic SHA-256 primitives
# ---------------------------------------------------------------------------
def zs0(x: z3.BitVecRef) -> z3.BitVecRef:
    return z3.RotateRight(x, 2) ^ z3.RotateRight(x, 13) ^ z3.RotateRight(x, 22)


def zs1(x: z3.BitVecRef) -> z3.BitVecRef:
    return z3.RotateRight(x, 6) ^ z3.RotateRight(x, 11) ^ z3.RotateRight(x, 25)


def zsig0(x: z3.BitVecRef) -> z3.BitVecRef:
    return z3.RotateRight(x, 7) ^ z3.RotateRight(x, 18) ^ z3.LShR(x, 3)


def zsig1(x: z3.BitVecRef) -> z3.BitVecRef:
    return z3.RotateRight(x, 17) ^ z3.RotateRight(x, 19) ^ z3.LShR(x, 10)


def zch(e: z3.BitVecRef, f: z3.BitVecRef, g: z3.BitVecRef) -> z3.BitVecRef:
    return (e & f) ^ (~e & g)


def zmaj(a: z3.BitVecRef, b: z3.BitVecRef, c: z3.BitVecRef) -> z3.BitVecRef:
    return (a & b) ^ (a & c) ^ (b & c)


def z_step_forward(state: list[z3.BitVecRef], w_r: z3.BitVecRef, r: int) -> list[z3.BitVecRef]:
    a, b, c, d, e, f, g, h = state
    t1 = h + zs1(e) + zch(e, f, g) + z3.BitVecVal(K[r], 32) + w_r
    t2 = zs0(a) + zmaj(a, b, c)
    return [t1 + t2, a, b, c, d + t1, e, f, g]


def z_step_back(state: list[z3.BitVecRef], w_r: z3.BitVecRef, r: int) -> list[z3.BitVecRef]:
    a1, b1, c1, d1, e1, f1, g1, h1 = state
    a, b, c = b1, c1, d1
    e, f, g = f1, g1, h1
    t2 = zs0(a) + zmaj(a, b, c)
    t1 = a1 - t2
    d = e1 - t1
    h = t1 - zs1(e) - zch(e, f, g) - z3.BitVecVal(K[r], 32) - w_r
    return [a, b, c, d, e, f, g, h]


def z_solve_8round_window(
    start_state: list[z3.BitVecRef],
    end_state: list[z3.BitVecRef],
    start_round: int,
) -> list[z3.BitVecRef]:
    s = start_round
    a = {
        s: start_state[0],
        s - 1: start_state[1],
        s - 2: start_state[2],
        s - 3: start_state[3],
        s + 8: end_state[0],
        s + 7: end_state[1],
        s + 6: end_state[2],
        s + 5: end_state[3],
    }
    e = {
        s: start_state[4],
        s - 1: start_state[5],
        s - 2: start_state[6],
        s - 3: start_state[7],
        s + 8: end_state[4],
        s + 7: end_state[5],
        s + 6: end_state[6],
        s + 5: end_state[7],
    }
    t1: dict[int, z3.BitVecRef] = {}
    for r in range(s + 7, s + 3, -1):
        t2 = zs0(a[r]) + zmaj(a[r], a[r - 1], a[r - 2])
        t1[r] = a[r + 1] - t2
        a[r - 3] = e[r + 1] - t1[r]
    for r in range(s, s + 4):
        t2 = zs0(a[r]) + zmaj(a[r], a[r - 1], a[r - 2])
        t1[r] = a[r + 1] - t2
        e[r + 1] = a[r - 3] + t1[r]
    words = []
    for r in range(s, s + 8):
        w_r = t1[r] - e[r - 3] - zs1(e[r]) - zch(e[r], e[r - 1], e[r - 2]) - z3.BitVecVal(K[r], 32)
        words.append(w_r)
    return words


def add_bv_probes(goal: z3.Goal, var_map: dict[str, z3.BitVecRef]) -> None:
    one1 = z3.BitVecVal(1, 1)
    for name, bv in var_map.items():
        for bit in range(32):
            b = z3.Bool(f"pr__{name}__{bit}")
            goal.add(b == (z3.Extract(bit, bit, bv) == one1))


def export_goal_cnf(
    goal: z3.Goal,
    cnf_path: str,
    use_solve_eqs: bool = False,
) -> dict[str, Any]:
    t0 = time.perf_counter()
    if use_solve_eqs:
        tactic = z3.Then("simplify", "solve-eqs", "bit-blast", "tseitin-cnf")
    else:
        tactic = z3.Then("simplify", "bit-blast", "tseitin-cnf")
    res = tactic(goal)
    assert len(res) == 1
    sub = res[0]
    if sub.inconsistent():
        return {"trivial": "unsat", "vars": 0, "clauses": 0, "export_ms": (time.perf_counter() - t0) * 1000.0, "name_to_var": {}}
    if len(sub) == 0:
        return {"trivial": "sat", "vars": 0, "clauses": 0, "export_ms": (time.perf_counter() - t0) * 1000.0, "name_to_var": {}}
    dimacs = sub.dimacs(include_names=True)
    export_ms = (time.perf_counter() - t0) * 1000.0
    n_vars = 0
    n_clauses = 0
    name_to_var: dict[str, int] = {}
    with open(cnf_path, "w", encoding="utf-8") as f:
        f.write(dimacs)
    for line in dimacs.splitlines():
        if line.startswith("p cnf "):
            parts = line.split()
            n_vars, n_clauses = int(parts[2]), int(parts[3])
        elif line.startswith("c "):
            parts = line.split(None, 2)
            if len(parts) == 3 and parts[1].isdigit() and parts[2].startswith("pr__"):
                name_to_var[parts[2].strip()] = int(parts[1])
    return {
        "trivial": None,
        "vars": n_vars,
        "clauses": n_clauses,
        "export_ms": export_ms,
        "name_to_var": name_to_var,
    }


def _pysat_worker(solver_name: str, cnf_path: str, name_to_var: dict[str, int], var_names: list[str], out_q: mp.Queue) -> None:
    try:
        from pysat.formula import CNF
        from pysat.solvers import Solver as SatSolver

        t_load = time.perf_counter()
        cnf = CNF(from_file=cnf_path)
        load_ms = (time.perf_counter() - t_load) * 1000.0
        with SatSolver(name=solver_name, bootstrap_with=cnf.clauses) as sat:
            t0 = time.perf_counter()
            ok = sat.solve()
            solve_ms = (time.perf_counter() - t0) * 1000.0
            decoded = None
            if ok:
                model = sat.get_model()
                if model is not None and name_to_var:
                    pos = {lit for lit in model if lit > 0}
                    decoded = {}
                    for nm in var_names:
                        val = 0
                        for bit in range(32):
                            vid = name_to_var.get(f"pr__{nm}__{bit}")
                            if vid is not None and vid in pos:
                                val |= 1 << bit
                        decoded[nm] = val
            out_q.put({"status": "sat" if ok else "unsat", "solve_ms": solve_ms, "load_ms": load_ms, "values": decoded})
    except Exception as exc:
        out_q.put({"status": f"error:{type(exc).__name__}", "error": str(exc), "solve_ms": 0.0, "load_ms": 0.0, "values": None})


def _z3_dimacs_worker(cnf_path: str, timeout_s: float, name_to_var: dict[str, int], var_names: list[str], out_q: mp.Queue) -> None:
    try:
        import z3 as _z3

        t_load = time.perf_counter()
        s = _z3.Solver()
        s.from_file(cnf_path)
        s.set("timeout", int(timeout_s * 1000))
        load_ms = (time.perf_counter() - t_load) * 1000.0
        t0 = time.perf_counter()
        st = s.check()
        solve_ms = (time.perf_counter() - t0) * 1000.0
        decoded = None
        if st == _z3.sat and name_to_var:
            m = s.model()
            bmap = {d.name(): _z3.is_true(m[d]) for d in m.decls()}
            decoded = {}
            for nm in var_names:
                val = 0
                for bit in range(32):
                    if bmap.get(f"k!{name_to_var.get(f'pr__{nm}__{bit}', -1)}", False):
                        val |= 1 << bit
                decoded[nm] = val
        st_str = "sat" if st == _z3.sat else ("unsat" if st == _z3.unsat else "timeout")
        out_q.put({"status": st_str, "solve_ms": solve_ms, "load_ms": load_ms, "values": decoded})
    except Exception as exc:
        out_q.put({"status": f"error:{type(exc).__name__}", "error": str(exc), "solve_ms": 0.0, "load_ms": 0.0, "values": None})


def run_dimacs_solver(
    engine: str,
    cnf_path: str,
    timeout_s: float,
    name_to_var: dict[str, int],
    var_names: list[str],
    ctx: mp.context.BaseContext,
) -> dict[str, Any]:
    q = ctx.Queue()
    if engine == "z3_dimacs":
        proc = ctx.Process(target=_z3_dimacs_worker, args=(cnf_path, timeout_s, name_to_var, var_names, q))
    else:
        proc = ctx.Process(target=_pysat_worker, args=(engine, cnf_path, name_to_var, var_names, q))
    t_wall = time.perf_counter()
    proc.start()
    proc.join(timeout=timeout_s + 2.0)
    if proc.is_alive():
        proc.terminate()
        proc.join(timeout=2.0)
        if proc.is_alive():
            proc.kill()
            proc.join()
        return {"status": "timeout", "solve_ms": round(timeout_s * 1000.0, 2), "load_ms": None, "values": None, "killed": True}
    if not q.empty():
        res = q.get_nowait()
        if res["status"] == "sat" or res["status"] == "unsat":
            if res["solve_ms"] > timeout_s * 1000.0:
                # Report exact time if it finished during the load grace window, keep honest status
                res["over_budget_note"] = True
        res["solve_ms"] = round(float(res["solve_ms"]), 3)
        res["load_ms"] = round(float(res["load_ms"]), 3)
        return res
    return {"status": "timeout", "solve_ms": round((time.perf_counter() - t_wall) * 1000.0, 2), "load_ms": None, "values": None}


def run_z3_native(constraints: list[Any], var_map: dict[str, z3.BitVecRef], timeout_s: float) -> dict[str, Any]:
    sol = z3.Solver()
    sol.set("timeout", int(timeout_s * 1000))
    for c in constraints:
        sol.add(c)
    t0 = time.perf_counter()
    st = sol.check()
    ms = (time.perf_counter() - t0) * 1000.0
    if st == z3.sat:
        m = sol.model()
        vals = {nm: m.eval(bv, model_completion=True).as_long() for nm, bv in var_map.items()}
        return {"status": "sat", "solve_ms": round(ms, 3), "values": vals}
    if st == z3.unsat:
        return {"status": "unsat", "solve_ms": round(ms, 3), "values": None}
    return {"status": "timeout", "solve_ms": round(ms, 3), "values": None}


# ---------------------------------------------------------------------------
# PART 1: 100% Cancelling Local Collisions (R=16, R=17, R=18)
# ---------------------------------------------------------------------------
def build_local_collisions(secret: list[int]) -> dict[str, Any]:
    print("=== PART 1: 100% CANCELLING LOCAL COLLISIONS (feed_forward=True) ===", flush=True)
    out: dict[str, Any] = {}

    # Bubble A: R=16 (9-round bubble r=0..8, 1-bit MSB flip in W[0])
    m1_16 = list(secret)
    m2_16 = list(secret)
    m2_16[0] ^= 0x80000000
    s9 = p3.step_forward(IV, m1_16[:9], start_round=0)
    s1_p = p3.step_forward(IV, [m2_16[0]], start_round=0)
    t0 = time.perf_counter()
    m2_16[1:9] = p3.solve_8round_window(s1_p, s9, start_round=1)
    dt_us_16 = (time.perf_counter() - t0) * 1e6
    d1_16 = p1.compress_reduced(pack16(m1_16), rounds=16, feed_forward=True)
    d2_16 = p1.compress_reduced(pack16(m2_16), rounds=16, feed_forward=True)
    assert m1_16 != m2_16 and d1_16 == d2_16
    tr16 = trace_pair(m1_16, m2_16, max_round=20)
    assert tr16["state_hd"][9:17] == [0] * 8
    out["r16_bubble"] = {
        "rounds": 16,
        "bubble_span": "r=0..8 (9 rounds)",
        "coast_zero_states": "S_9..S_16 (8 consecutive rounds at 0/256)",
        "erupt_round": 17,
        "erupt_hd": tr16["state_hd"][17],
        "peak_hd": max(tr16["state_hd"][1:9]),
        "peak_state_idx": 1 + tr16["state_hd"][1:9].index(max(tr16["state_hd"][1:9])),
        "delta_w0_hex": f"0x{m1_16[0] ^ m2_16[0]:08x}",
        "delta_w0_bits": (m1_16[0] ^ m2_16[0]).bit_count(),
        "bridge_us": round(dt_us_16, 2),
        "digest_hex": state_hex(d1_16),
        "m1_hex": [f"0x{x:08x}" for x in m1_16],
        "m2_hex": [f"0x{x:08x}" for x in m2_16],
        "state_hd": tr16["state_hd"],
        "word_hd": tr16["word_hd"],
    }
    print(f"[R16 Bubble] ΔW[0]=0x{m1_16[0]^m2_16[0]:08x} (1 bit) | peak={out['r16_bubble']['peak_hd']}/256 @ S_{out['r16_bubble']['peak_state_idx']} | S_9..S_16=0 | erupt @ S_17={tr16['state_hd'][17]}/256 | digest={state_hex(d1_16)} ({dt_us_16:.2f} us)", flush=True)

    # Bubble B: R=17 (10-round bubble r=0..9, shared W[10..15]=0 and W[16]=0)
    target17 = p1.compress_reduced(pack16(secret), rounds=17, feed_forward=True)
    end17 = tuple((target17[i] - IV[i]) & M for i in range(8))
    st10 = end17
    for r in range(16, 9, -1):
        st10 = t4.step_back(st10, 0, r)
    wb_probe = p3.solve_8round_window(p3.step_forward(IV, [0, 0], 0), st10, start_round=2)
    s2_probe = p3.step_forward(IV, [0, 0], 0)
    c9_17 = (wb_probe[7] + s2_probe[0]) & M

    def solve_r17_for_w0(w0: int) -> tuple[list[int] | None, float]:
        s1 = p3.step_forward(IV, [w0], 0)
        r1 = t4.rest_round(s1, 1)
        rhs = (w0 - r1 + c9_17) & M
        w1, ms = t4.solve_w_minus_sig0(rhs)
        if w1 is None:
            return None, ms
        s2 = p3.step_forward(s1, [w1], 1)
        bridge = p3.solve_8round_window(s2, st10, start_round=2)
        blk = [w0, w1] + bridge + [0, 0, 0, 0, 0, 0]
        return blk, ms

    m1_17, ms_17a = solve_r17_for_w0(0)
    w0_17a = 0
    while m1_17 is None:
        w0_17a += 1
        m1_17, ms_17a = solve_r17_for_w0(w0_17a)
    m2_17 = None
    ms_17b = 0.0
    for bit in range(31, -1, -1):
        cand, ms_17b = solve_r17_for_w0(w0_17a ^ (1 << bit))
        if cand is not None:
            m2_17 = cand
            break
    assert m1_17 is not None and m2_17 is not None
    d1_17 = p1.compress_reduced(pack16(m1_17), rounds=17, feed_forward=True)
    d2_17 = p1.compress_reduced(pack16(m2_17), rounds=17, feed_forward=True)
    assert m1_17 != m2_17 and d1_17 == d2_17 == target17
    tr17 = trace_pair(m1_17, m2_17, max_round=20)
    assert tr17["state_hd"][10:18] == [0] * 8 and tr17["word_hd"][16] == 0
    out["r17_bubble"] = {
        "rounds": 17,
        "bubble_span": "r=0..9 (10 rounds, ΔW[16]=0)",
        "coast_zero_states": "S_10..S_17 (8 consecutive rounds at 0/256)",
        "erupt_round": 18,
        "erupt_hd": tr17["state_hd"][18],
        "peak_hd": max(tr17["state_hd"][1:10]),
        "peak_state_idx": 1 + tr17["state_hd"][1:10].index(max(tr17["state_hd"][1:10])),
        "delta_w0_hex": f"0x{m1_17[0] ^ m2_17[0]:08x}",
        "delta_w0_bits": (m1_17[0] ^ m2_17[0]).bit_count(),
        "solve_ms_pair": [round(ms_17a, 2), round(ms_17b, 2)],
        "digest_hex": state_hex(d1_17),
        "m1_hex": [f"0x{x:08x}" for x in m1_17],
        "m2_hex": [f"0x{x:08x}" for x in m2_17],
        "state_hd": tr17["state_hd"],
        "word_hd": tr17["word_hd"],
    }
    print(f"[R17 Bubble] ΔW[0]=0x{m1_17[0]^m2_17[0]:08x} ({out['r17_bubble']['delta_w0_bits']} bit) | ΔW[16]=0 | peak={out['r17_bubble']['peak_hd']}/256 @ S_{out['r17_bubble']['peak_state_idx']} | S_10..S_17=0 | erupt @ S_18={tr17['state_hd'][18]}/256 | digest={state_hex(d1_17)}", flush=True)

    # Bubble C: R=18 (11-round Boolean-absorbed bubble r=0..10, shared W[11..15] and W[16]=W[17]=0)
    target18 = p1.compress_reduced(pack16(secret), rounds=18, feed_forward=True)
    end18 = tuple((target18[i] - IV[i]) & M for i in range(8))
    st13 = end18
    for r in range(17, 12, -1):
        st13 = t4.step_back(st13, 0, r)
    t2_12 = (p3.s0_big(st13[1]) + p3.maj(st13[1], st13[2], st13[3])) & M
    t1_12 = (st13[0] - t2_12) & M
    w12 = (t1_12 - p3.s1_big(st13[5]) - p3.ch(st13[5], st13[6], st13[7]) - K[12] - 0xFFFFFFFF) & M
    st12 = t4.step_back(st13, w12, 12)
    st11_tmp = t4.step_back(st12, 0, 11)
    a11, a10, a9, a8, e11, e10, e9, _ = st11_tmp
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
    st11 = t4.step_back(st12, w11, 11)
    s3_p = p3.step_forward(IV, [0, 0, 0], 0)
    wb18 = p3.solve_8round_window(s3_p, st11, start_round=3)
    c9_18 = (wb18[6] + s3_p[1]) & M
    c10_18 = (wb18[7] + s3_p[0]) & M

    def solve_r18_for_w0(w0: int) -> tuple[list[int] | None, float]:
        s1 = p3.step_forward(IV, [w0], 0)
        rhs1 = (w0 - t4.rest_round(s1, 1) + c9_18) & M
        w1, ms1 = t4.solve_w_minus_sig0(rhs1)
        if w1 is None:
            return None, ms1
        s2 = p3.step_forward(s1, [w1], 1)
        rhs2 = (w1 - t4.rest_round(s2, 2) + c10_18) & M
        w2, ms2 = t4.solve_w_minus_sig0(rhs2)
        if w2 is None:
            return None, ms1 + ms2
        s3 = p3.step_forward(s2, [w2], 2)
        bridge = p3.solve_8round_window(s3, st11, start_round=3)
        blk = [w0, w1, w2] + bridge + [w11, w12, 0, 0, 0]
        return blk, ms1 + ms2

    m1_18, ms_18a = solve_r18_for_w0(1)
    w0_18a = 1
    while m1_18 is None:
        w0_18a += 1
        m1_18, ms_18a = solve_r18_for_w0(w0_18a)
    m2_18 = None
    ms_18b = 0.0
    for bit in range(31, -1, -1):
        cand, ms_18b = solve_r18_for_w0(w0_18a ^ (1 << bit))
        if cand is not None:
            m2_18 = cand
            break
    assert m1_18 is not None and m2_18 is not None
    d1_18 = p1.compress_reduced(pack16(m1_18), rounds=18, feed_forward=True)
    d2_18 = p1.compress_reduced(pack16(m2_18), rounds=18, feed_forward=True)
    assert m1_18 != m2_18 and d1_18 == d2_18 == target18
    tr18 = trace_pair(m1_18, m2_18, max_round=20)
    assert tr18["state_hd"][11:19] == [0] * 8 and tr18["word_hd"][16] == 0 and tr18["word_hd"][17] == 0
    out["r18_bubble"] = {
        "rounds": 18,
        "bubble_span": "r=0..10 (11 rounds, ΔW[16]=ΔW[17]=0)",
        "coast_zero_states": "S_11..S_18 (8 consecutive rounds at 0/256)",
        "erupt_round": 19,
        "erupt_hd": tr18["state_hd"][19],
        "peak_hd": max(tr18["state_hd"][1:11]),
        "peak_state_idx": 1 + tr18["state_hd"][1:11].index(max(tr18["state_hd"][1:11])),
        "delta_w0_hex": f"0x{m1_18[0] ^ m2_18[0]:08x}",
        "delta_w0_bits": (m1_18[0] ^ m2_18[0]).bit_count(),
        "solve_ms_pair": [round(ms_18a, 2), round(ms_18b, 2)],
        "digest_hex": state_hex(d1_18),
        "m1_hex": [f"0x{x:08x}" for x in m1_18],
        "m2_hex": [f"0x{x:08x}" for x in m2_18],
        "w11_hex": f"0x{w11:08x}",
        "w12_hex": f"0x{w12:08x}",
        "state_hd": tr18["state_hd"],
        "word_hd": tr18["word_hd"],
        "also_matches_secret_target18": True,
    }
    print(f"[R18 Bubble] ΔW[0]=0x{m1_18[0]^m2_18[0]:08x} ({out['r18_bubble']['delta_w0_bits']} bit) | ΔW[16]=ΔW[17]=0 | peak={out['r18_bubble']['peak_hd']}/256 @ S_{out['r18_bubble']['peak_state_idx']} | S_11..S_18=0 | erupt @ S_19={tr18['state_hd'][19]}/256 | digest={state_hex(d1_18)}", flush=True)
    return out


# ---------------------------------------------------------------------------
# PART 2: Solver Shootout on Identical Bit-Blasted DIMACS CNFs
# ---------------------------------------------------------------------------
def bench_instance(
    label: str,
    constraints: list[Any],
    var_map: dict[str, z3.BitVecRef],
    verify_fn,
    engines: list[str],
    timeout_s: float,
    tmpdir: str,
    ctx: mp.context.BaseContext,
    run_native: bool = True,
    use_solve_eqs: bool = False,
) -> dict[str, Any]:
    cnf_path = os.path.join(tmpdir, f"{label}.cnf")
    g = z3.Goal()
    for c in constraints:
        g.add(c)
    if not use_solve_eqs:
        add_bv_probes(g, var_map)
    meta = export_goal_cnf(g, cnf_path, use_solve_eqs=use_solve_eqs)
    # Also check solve-eqs CNF compactness for insight
    eqs_info = None
    if not use_solve_eqs:
        g_eq = z3.Goal()
        for c in constraints:
            g_eq.add(c)
        meta_eq = export_goal_cnf(g_eq, os.path.join(tmpdir, f"{label}_eqs.cnf"), use_solve_eqs=True)
        eqs_info = {"vars": meta_eq["vars"], "clauses": meta_eq["clauses"], "export_ms": round(meta_eq["export_ms"], 2), "trivial": meta_eq["trivial"]}

    row: dict[str, Any] = {
        "label": label,
        "vars": meta["vars"],
        "clauses": meta["clauses"],
        "export_ms": round(meta["export_ms"], 2),
        "trivial": meta["trivial"],
        "eqs_cnf": eqs_info,
        "timeout_s": timeout_s,
        "solvers": {},
    }
    if run_native:
        r_nat = run_z3_native(constraints, var_map, timeout_s)
        verified = bool(verify_fn(r_nat["values"])) if (r_nat["status"] == "sat" and r_nat["values"] is not None) else None
        row["solvers"]["z3_native"] = {"status": r_nat["status"], "solve_ms": r_nat["solve_ms"], "verified": verified}
        if verified is True and "R19" in label:
            row["solvers"]["z3_native"]["solution"] = {k: f"0x{v:08x}" for k, v in r_nat["values"].items()}
        if verified is False:
            raise AssertionError(f"Verification FAILED on {label} z3_native!")

    var_names = list(var_map.keys())
    for eng in engines:
        if meta["trivial"] is not None:
            row["solvers"][eng] = {"status": meta["trivial"], "solve_ms": 0.0, "verified": None}
            continue
        r_eng = run_dimacs_solver(eng, cnf_path, timeout_s, meta["name_to_var"], var_names, ctx)
        verified = None
        if r_eng["status"] == "sat" and r_eng["values"] is not None and not use_solve_eqs and eng != "z3_dimacs":
            # Double check probes completeness
            if len(meta["name_to_var"]) == 32 * len(var_names):
                verified = bool(verify_fn(r_eng["values"]))
                if not verified:
                    raise AssertionError(f"Verification FAILED on {label} {eng}: {r_eng['values']}")
        entry = {"status": r_eng["status"], "solve_ms": r_eng["solve_ms"], "load_ms": r_eng.get("load_ms"), "verified": verified}
        if verified is True and ("R19" in label or "R18" in label):
            entry["solution"] = {k: f"0x{v:08x}" for k, v in r_eng["values"].items()}
        if "error" in r_eng:
            entry["error"] = r_eng["error"]
        row["solvers"][eng] = entry

    summary = " | ".join(
        f"{k}={v['status']}({v['solve_ms']}ms{',ok' if v.get('verified') else ''})"
        for k, v in row["solvers"].items()
    )
    print(f"[{label}] vars={row['vars']:,} clauses={row['clauses']:,} (export={row['export_ms']}ms) -> {summary}", flush=True)
    return row


def make_naive_forward_case(secret: list[int], rounds: int):
    target = p1.compress_reduced(pack16(secret), rounds=rounds, feed_forward=False)
    iv_bv = [z3.BitVecVal(x, 32) for x in IV]
    var_map = {f"w{i}": z3.BitVec(f"w{i}", 32) for i in range(rounds)}
    st = list(iv_bv)
    for r in range(rounds):
        st = z_step_forward(st, var_map[f"w{r}"], r)
    constraints = [st[i] == z3.BitVecVal(target[i], 32) for i in range(8)]

    def verify(vals: dict[str, int]) -> bool:
        blk = [vals[f"w{i}"] for i in range(rounds)] + [0] * (16 - rounds)
        return p1.compress_reduced(pack16(blk), rounds=rounds, feed_forward=False) == target

    return constraints, var_map, verify


def make_single_word_trunc_case(secret: list[int], rounds: int):
    target = p1.compress_reduced(pack16(secret), rounds=rounds, feed_forward=False)
    iv_bv = [z3.BitVecVal(x, 32) for x in IV]
    w0 = z3.BitVec("w0", 32)
    var_map = {"w0": w0}
    st = list(iv_bv)
    for r in range(rounds):
        w_r = w0 if r == 0 else z3.BitVecVal(secret[r], 32)
        st = z_step_forward(st, w_r, r)
    constraints = [st[0] == z3.BitVecVal(target[0], 32)]

    def verify(vals: dict[str, int]) -> bool:
        blk = list(secret)
        blk[0] = vals["w0"]
        return p1.compress_reduced(pack16(blk), rounds=rounds, feed_forward=False)[0] == target[0]

    return constraints, var_map, verify


def make_unabsorbed_r18_case(secret: list[int], free_w0: bool = False):
    target18 = p1.compress_reduced(pack16(secret), rounds=18, feed_forward=True)
    end18 = tuple((target18[i] - IV[i]) & M for i in range(8))
    st11 = end18
    for r in range(17, 10, -1):
        st11 = t4.step_back(st11, 0, r)
    w0 = z3.BitVec("w0", 32) if free_w0 else z3.BitVecVal(0, 32)
    w1 = z3.BitVec("w1", 32)
    w2 = z3.BitVec("w2", 32)
    var_map = {"w0": w0, "w1": w1, "w2": w2} if free_w0 else {"w1": w1, "w2": w2}
    st = [z3.BitVecVal(x, 32) for x in IV]
    st = z_step_forward(st, w0, 0)
    st = z_step_forward(st, w1, 1)
    st = z_step_forward(st, w2, 2)
    wb = z_solve_8round_window(st, [z3.BitVecVal(x, 32) for x in st11], start_round=3)
    w9, w10 = wb[6], wb[7]
    # W[14]=W[15]=W[16]=W[17]=0
    c16 = (w0 + zsig0(w1) + w9) == z3.BitVecVal(0, 32)
    c17 = (w1 + zsig0(w2) + w10) == z3.BitVecVal(0, 32)

    def verify(vals: dict[str, int]) -> bool:
        vw0 = vals.get("w0", 0)
        vw1, vw2 = vals["w1"], vals["w2"]
        s3 = p3.step_forward(IV, [vw0, vw1, vw2], 0)
        bridge = p3.solve_8round_window(s3, st11, 3)
        blk = [vw0, vw1, vw2] + bridge + [0, 0, 0, 0, 0]
        return p1.compress_reduced(pack16(blk), rounds=18, feed_forward=True) == target18

    return [c16, c17], var_map, verify


# ---------------------------------------------------------------------------
# PART 3: Pushing R=19 (s=4 bridge W[4..11]) with Double & Triple Absorption
# ---------------------------------------------------------------------------
def setup_r19_double_absorption(secret: list[int], w_hi_14_18: dict[int, int]) -> dict[str, Any]:
    target19 = p1.compress_reduced(pack16(secret), rounds=19, feed_forward=True)
    end19 = tuple((target19[i] - IV[i]) & M for i in range(8))
    st14 = end19
    for r in range(18, 13, -1):
        st14 = t4.step_back(st14, w_hi_14_18[r], r)
    # Choose W[13] to force e_10 = 0xFFFFFFFF -> absorbs Ch(e_10, e_9, e_8) == e_9 in W[10]
    t2_13 = (p3.s0_big(st14[1]) + p3.maj(st14[1], st14[2], st14[3])) & M
    t1_13 = (st14[0] - t2_13) & M
    w13 = (t1_13 - p3.s1_big(st14[5]) - p3.ch(st14[5], st14[6], st14[7]) - K[13] - 0xFFFFFFFF) & M
    st13 = t4.step_back(st14, w13, 13)
    assert st13[7] == 0xFFFFFFFF

    # Choose W[12] to force e_9 = a_6 + t1_8 -> a_5 == a_6 -> absorbs Maj(a_6, a_5, a_4) == a_6 in W[10]
    st12_tmp = t4.step_back(st13, 0, 12)
    a12, a11, a10, a9, e12, e11, e10, _ = st12_tmp
    t1_11 = (a12 - (p3.s0_big(a11) + p3.maj(a11, a10, a9))) & M
    a8 = (e12 - t1_11) & M
    t1_10 = (a11 - (p3.s0_big(a10) + p3.maj(a10, a9, a8))) & M
    a7 = (e11 - t1_10) & M
    t1_9 = (a10 - (p3.s0_big(a9) + p3.maj(a9, a8, a7))) & M
    a6 = (e10 - t1_9) & M
    t1_8 = (a9 - (p3.s0_big(a8) + p3.maj(a8, a7, a6))) & M
    e9_target = (a6 + t1_8) & M

    t2_12 = (p3.s0_big(st13[1]) + p3.maj(st13[1], st13[2], st13[3])) & M
    t1_12 = (st13[0] - t2_12) & M
    w12 = (t1_12 - p3.s1_big(st13[5]) - p3.ch(st13[5], st13[6], st13[7]) - K[12] - e9_target) & M
    st12 = t4.step_back(st13, w12, 12)
    assert st12[6] == 0xFFFFFFFF and st12[7] == e9_target

    # Verify invariants (W[11] + a_4) = C_11 and (W[10] + a_3) = C_10 across 50 random S_4
    c11_set, c10_set = set(), set()
    trng = random.Random(2026)
    for _ in range(50):
        s4_r = tuple(trng.getrandbits(32) for _ in range(8))
        wb = p3.solve_8round_window(s4_r, st12, start_round=4)
        c11_set.add((wb[7] + s4_r[0]) & M)
        c10_set.add((wb[6] + s4_r[1]) & M)
    assert len(c11_set) == 1 and len(c10_set) == 1
    c11, c10 = next(iter(c11_set)), next(iter(c10_set))

    # Sensitivity scan of W[9], W[10], W[11] to each single word of S_4 = (a4, a3, a2, a1, e4, e3, e2, e1)
    labels_s4 = ["a_4", "a_3", "a_2", "a_1", "e_4", "e_3", "e_2", "e_1"]
    base_s4 = [trng.getrandbits(32) for _ in range(8)]
    base_wb = p3.solve_8round_window(tuple(base_s4), st12, start_round=4)
    sens = {"W_9": [], "W_10": [], "W_11": []}
    for idx, nm in enumerate(labels_s4):
        changed = [False, False, False]
        for _ in range(10):
            pert = list(base_s4)
            pert[idx] = trng.getrandbits(32)
            pwb = p3.solve_8round_window(tuple(pert), st12, start_round=4)
            for j, widx in enumerate((5, 6, 7)):
                if pwb[widx] != base_wb[widx]:
                    changed[j] = True
        if changed[0]:
            sens["W_9"].append(nm)
        if changed[1]:
            sens["W_10"].append(nm)
        if changed[2]:
            sens["W_11"].append(nm)

    # Compute exact compact closed-form formula constants for W[9](a4, a3, a2)
    a5 = a6
    t1_7 = (a8 - (p3.s0_big(a7) + p3.maj(a7, a6, a5))) & M
    t1_6 = (a7 - (p3.s0_big(a6) + a6)) & M  # Maj(a6, a5, a4) == a6
    c_e6 = (a6 - p3.s0_big(a5)) & M         # e_6 = a_2 + c_e6 - Maj(a_5, a_4, a_3)
    c_w9 = (t1_9 - p3.s1_big(e9_target) - K[9]) & M
    # Cross-check compact W[9] on 20 random S_4
    for _ in range(20):
        s4_r = tuple(trng.getrandbits(32) for _ in range(8))
        a4_v, a3_v, a2_v = s4_r[0], s4_r[1], s4_r[2]
        e6_v = (a2_v + c_e6 - p3.maj(a5, a4_v, a3_v)) & M
        e7_v = (a3_v + t1_6) & M
        e8_v = (a4_v + t1_7) & M
        w9_v = (c_w9 - e6_v - p3.ch(e9_target, e8_v, e7_v)) & M
        wb = p3.solve_8round_window(s4_r, st12, start_round=4)
        assert w9_v == wb[5]

    return {
        "target19": target19,
        "st12": st12,
        "w_hi": dict(w_hi_14_18),
        "w12": w12,
        "w13": w13,
        "a5_eq_a6": a6,
        "e9": e9_target,
        "e10": 0xFFFFFFFF,
        "c10": c10,
        "c11": c11,
        "t1_6": t1_6,
        "t1_7": t1_7,
        "c_e6": c_e6,
        "c_w9": c_w9,
        "sensitivity": sens,
    }


def make_r19_collapsed_case(cfg: dict[str, Any], free_w0: bool = False):
    w0 = z3.BitVec("w0", 32) if free_w0 else z3.BitVecVal(0, 32)
    w1 = z3.BitVec("w1", 32)
    w2 = z3.BitVec("w2", 32)
    w3 = z3.BitVec("w3", 32)
    var_map = {"w0": w0, "w1": w1, "w2": w2, "w3": w3} if free_w0 else {"w1": w1, "w2": w2, "w3": w3}
    st0 = [z3.BitVecVal(x, 32) for x in IV]
    st1 = z_step_forward(st0, w0, 0)
    st2 = z_step_forward(st1, w1, 1)
    st3 = z_step_forward(st2, w2, 2)
    st4 = z_step_forward(st3, w3, 3)
    a4, a3, a2 = st4[0], st4[1], st4[2]

    w11 = z3.BitVecVal(cfg["c11"], 32) - a4
    w10 = z3.BitVecVal(cfg["c10"], 32) - a3
    a5_bv = z3.BitVecVal(cfg["a5_eq_a6"], 32)
    e6 = a2 + z3.BitVecVal(cfg["c_e6"], 32) - zmaj(a5_bv, a4, a3)
    e7 = a3 + z3.BitVecVal(cfg["t1_6"], 32)
    e8 = a4 + z3.BitVecVal(cfg["t1_7"], 32)
    if cfg["e9"] == 0:
        ch_term = e7
    elif cfg["e9"] == 0xFFFFFFFF:
        ch_term = e8
    else:
        ch_term = zch(z3.BitVecVal(cfg["e9"], 32), e8, e7)
    w9 = z3.BitVecVal(cfg["c_w9"], 32) - e6 - ch_term

    wh = cfg["w_hi"]
    rhs16 = (wh[16] - t4.sig1(wh[14])) & M
    rhs17 = (wh[17] - t4.sig1(wh[15])) & M
    rhs18 = (wh[18] - t4.sig1(wh[16])) & M

    c16 = (w0 + zsig0(w1) + w9) == z3.BitVecVal(rhs16, 32)
    c17 = (w1 + zsig0(w2) + w10) == z3.BitVecVal(rhs17, 32)
    c18 = (w2 + zsig0(w3) + w11) == z3.BitVecVal(rhs18, 32)

    def verify(vals: dict[str, int]) -> bool:
        vw0 = vals.get("w0", 0)
        vw1, vw2, vw3 = vals["w1"], vals["w2"], vals["w3"]
        s4 = p3.step_forward(IV, [vw0, vw1, vw2, vw3], 0)
        bridge = p3.solve_8round_window(s4, cfg["st12"], 4)
        blk = [vw0, vw1, vw2, vw3] + bridge + [cfg["w12"], cfg["w13"], wh[14], wh[15]]
        exp_w = p1.expand_words(pack16(blk), 19)
        dig = p1.compress_reduced(pack16(blk), rounds=19, feed_forward=True)
        return exp_w[16] == wh[16] and exp_w[17] == wh[17] and exp_w[18] == wh[18] and dig == cfg["target19"]

    return [c16, c17, c18], var_map, verify


def search_r19_triple_absorption(secret: list[int], e9_goal: int, tmpdir: str, ctx: mp.context.BaseContext, timeout_per_try: float = 8.0) -> dict[str, Any] | None:
    target19 = p1.compress_reduced(pack16(secret), rounds=19, feed_forward=True)
    end19 = tuple((target19[i] - IV[i]) & M for i in range(8))
    for w15 in range(4):
        st15 = end19
        for r, wv in ((18, 0), (17, 0), (16, 0), (15, w15)):
            st15 = t4.step_back(st15, wv, r)
        # Wait: e11 is literally linear in w14, so solve directly for e11!
        e11_bv = z3.BitVec("e11", 32)
        st14_0 = t4.step_back(st15, 0, 14)
        a14, a13, a12, a11, e14, e13, e12, e11_base = st14_0
        t1_13 = (a14 - (p3.s0_big(a13) + p3.maj(a13, a12, a11))) & M
        a10 = (e14 - t1_13) & M
        t1_12 = (a13 - (p3.s0_big(a12) + p3.maj(a12, a11, a10))) & M
        a9 = (e13 - t1_12) & M
        t1_11 = (a12 - (p3.s0_big(a11) + p3.maj(a11, a10, a9))) & M
        a8 = (e12 - t1_11) & M
        t1_10 = (a11 - (p3.s0_big(a10) + p3.maj(a10, a9, a8))) & M

        a7_bv = e11_bv - z3.BitVecVal(t1_10, 32)
        a10_bv, a9_bv, a8_bv = z3.BitVecVal(a10, 32), z3.BitVecVal(a9, 32), z3.BitVecVal(a8, 32)
        t1_9_bv = a10_bv - (zs0(a9_bv) + zmaj(a9_bv, a8_bv, a7_bv))
        a6_bv = z3.BitVecVal(0xFFFFFFFF, 32) - t1_9_bv  # e10 = 0xFFFFFFFF
        t1_8_bv = a9_bv - (zs0(a8_bv) + zmaj(a8_bv, a7_bv, a6_bv))
        constr = (a6_bv + t1_8_bv) == z3.BitVecVal(e9_goal, 32)

        g = z3.Goal()
        g.add(constr)
        add_bv_probes(g, {"e11": e11_bv})
        cnf_path = os.path.join(tmpdir, f"triple_w15_{w15}.cnf")
        meta = export_goal_cnf(g, cnf_path, use_solve_eqs=False)
        res = run_dimacs_solver("cadical195", cnf_path, timeout_per_try, meta["name_to_var"], ["e11"], ctx)
        print(f"[R19 Triple Search w15={w15} e9=0x{e9_goal:08x}] vars={meta['vars']} clauses={meta['clauses']} -> {res['status']} ({res['solve_ms']} ms)", flush=True)
        if res["status"] == "sat" and res["values"] is not None:
            e11_val = res["values"]["e11"]
            w14_val = (e11_base - e11_val) & M
            st14_chk = t4.step_back(st15, w14_val, 14)
            assert st14_chk[7] == e11_val
            cfg = setup_r19_double_absorption(secret, {14: w14_val, 15: w15, 16: 0, 17: 0, 18: 0})
            assert cfg["e9"] == e9_goal
            cfg["triple_search_ms"] = res["solve_ms"]
            cfg["triple_cnf_vars"] = meta["vars"]
            cfg["triple_cnf_clauses"] = meta["clauses"]
            cfg["triple_w15_tries"] = w15 + 1
            return cfg
    return None


def main() -> None:
    # Warm up Z3 once
    t4.solve_w_minus_sig0(0x12345678)
    secret = make_secret_block()

    # Verify available PySAT solvers
    from pysat.solvers import SolverNames

    available_engines = ["z3_dimacs"]
    for candidate in ("cadical195", "kissat"):
        try:
            from pysat.solvers import Solver as SatSolver
            with SatSolver(name=candidate, bootstrap_with=[[1, 2], [-1]]) as s:
                assert s.solve() is True
            available_engines.append(candidate)
        except Exception as exc:
            print(f"[WARN] Solver {candidate} unavailable: {exc}", flush=True)
    print(f"Active DIMACS engines: {available_engines} | Z3 version: {z3.get_version_string()}", flush=True)

    ctx = mp.get_context("spawn")
    results: dict[str, Any] = {
        "z3_version": z3.get_version_string(),
        "engines": ["z3_native"] + available_engines,
        "secret_w0_hex": f"0x{secret[0]:08x}",
    }

    # Part 1
    results["local_collisions"] = build_local_collisions(secret)

    # Part 2
    print("\n=== PART 2: SOLVER SHOOTOUT (Z3 Native vs Z3 DIMACS vs CaDiCaL 1.9.5 vs Kissat) ===", flush=True)
    shootout: list[dict[str, Any]] = []
    TIMEOUT_P2 = 12.0
    with tempfile.TemporaryDirectory(prefix="sha256_cnf_") as tmpdir:
        # 2A. Naive forward full-state preimage (R=5, 6, 7; R=8 if R=7 solved)
        for r in (5, 6, 7, 8):
            c, vm, vf = make_naive_forward_case(secret, r)
            row = bench_instance(f"forward_full_R{r}", c, vm, vf, available_engines, TIMEOUT_P2, tmpdir, ctx)
            shootout.append(row)
            if r >= 7 and not any(v["status"] == "sat" for v in row["solvers"].values()):
                break

        # 2B. Single-word W[0], 32-bit truncated a_R (R=2, 3; R=4 if R=3 solved)
        for r in (2, 3, 4):
            c, vm, vf = make_single_word_trunc_case(secret, r)
            row = bench_instance(f"single_w0_trunc32_R{r}", c, vm, vf, available_engines, TIMEOUT_P2, tmpdir, ctx)
            shootout.append(row)
            if r >= 3 and not any(v["status"] == "sat" for v in row["solvers"].values()):
                break

        # 2C. Univariate R17 separation eq: W_1 - sig0(W_1) == rhs (from R17 w0=0)
        target17 = p1.compress_reduced(pack16(secret), rounds=17, feed_forward=True)
        end17 = tuple((target17[i] - IV[i]) & M for i in range(8))
        st10 = end17
        for r in range(16, 9, -1):
            st10 = t4.step_back(st10, 0, r)
        s2_p = p3.step_forward(IV, [0, 0], 0)
        c9_17 = (p3.solve_8round_window(s2_p, st10, 2)[7] + s2_p[0]) & M
        rhs17 = (0 - t4.rest_round(p3.step_forward(IV, [0], 0), 1) + c9_17) & M
        w1_u = z3.BitVec("w1", 32)
        c_u = [(w1_u - zsig0(w1_u)) == z3.BitVecVal(rhs17, 32)]
        shootout.append(
            bench_instance(
                "univariate_r17_w_minus_sig0",
                c_u,
                {"w1": w1_u},
                lambda v, rhs=rhs17: ((v["w1"] - t4.sig0(v["w1"])) & M) == rhs,
                available_engines,
                TIMEOUT_P2,
                tmpdir,
                ctx,
            )
        )

        # 2D. Un-absorbed R=18 (s=3, W_1 & W_2 free, W_0=0, W[11..17]=0)
        c18u, vm18u, vf18u = make_unabsorbed_r18_case(secret, free_w0=False)
        shootout.append(bench_instance("unabsorbed_R18_w1_w2", c18u, vm18u, vf18u, available_engines, TIMEOUT_P2, tmpdir, ctx))

        results["shootout"] = shootout

        # Part 3: R=19 with Double and Triple Boolean Absorption
        print("\n=== PART 3: PUSHING R=19 (s=4 BRIDGE W[4..11] + BOOLEAN ABSORPTION) ===", flush=True)
        cfg_dbl = setup_r19_double_absorption(secret, {14: 0, 15: 0, 16: 0, 17: 0, 18: 0})
        print(
            f"[R19 Double Absorption] W[13]=0x{cfg_dbl['w13']:08x} (e_10=0xffffffff) | "
            f"W[12]=0x{cfg_dbl['w12']:08x} (a_5==a_6=0x{cfg_dbl['a5_eq_a6']:08x}, e_9=0x{cfg_dbl['e9']:08x})",
            flush=True,
        )
        print(
            f"  Invariants (50/50 random S_4): W[11]+a_4=0x{cfg_dbl['c11']:08x}, W[10]+a_3=0x{cfg_dbl['c10']:08x}",
            flush=True,
        )
        print(f"  Word sensitivity in S_4: {cfg_dbl['sensitivity']}", flush=True)

        # Compare CNF size: raw un-absorbed R19 (full symbolic 8-round window) vs collapsed Double Absorption
        target19 = cfg_dbl["target19"]
        end19 = tuple((target19[i] - IV[i]) & M for i in range(8))
        st12_raw = end19
        for r in range(18, 11, -1):
            st12_raw = t4.step_back(st12_raw, 0, r)
        rw1, rw2, rw3 = z3.BitVec("w1", 32), z3.BitVec("w2", 32), z3.BitVec("w3", 32)
        rst = [z3.BitVecVal(x, 32) for x in IV]
        for rr, rwv in ((0, z3.BitVecVal(0, 32)), (1, rw1), (2, rw2), (3, rw3)):
            rst = z_step_forward(rst, rwv, rr)
        rwb = z_solve_8round_window(rst, [z3.BitVecVal(x, 32) for x in st12_raw], 4)
        g_raw19 = z3.Goal()
        g_raw19.add(zsig0(rw1) + rwb[5] == 0)
        g_raw19.add(rw1 + zsig0(rw2) + rwb[6] == 0)
        g_raw19.add(rw2 + zsig0(rw3) + rwb[7] == 0)
        raw19_meta = export_goal_cnf(g_raw19, os.path.join(tmpdir, "raw19.cnf"), use_solve_eqs=False)
        print(f"[R19 Un-absorbed CNF size] vars={raw19_meta['vars']:,} clauses={raw19_meta['clauses']:,} (export={raw19_meta['export_ms']:.2f} ms)", flush=True)

        TIMEOUT_R19 = 15.0
        r19_runs: list[dict[str, Any]] = []
        c19d, vm19d, vf19d = make_r19_collapsed_case(cfg_dbl, free_w0=False)
        r19_runs.append(bench_instance("R19_double_abs_w1_w2_w3", c19d, vm19d, vf19d, available_engines, TIMEOUT_R19, tmpdir, ctx))

        c19d4, vm19d4, vf19d4 = make_r19_collapsed_case(cfg_dbl, free_w0=True)
        fast_engines = [e for e in available_engines if e != "z3_dimacs"]
        r19_runs.append(bench_instance("R19_double_abs_w0_to_w3", c19d4, vm19d4, vf19d4, fast_engines, TIMEOUT_R19, tmpdir, ctx, run_native=False))

        # Search Triple Absorption (also force e_9 = 0x00000000 via W[14] to kill a_4 inside Ch(e_9, e_8, e_7)!)
        cfg_tri = search_r19_triple_absorption(secret, 0x00000000, tmpdir, ctx, timeout_per_try=8.0)
        triple_info = None
        if cfg_tri is not None:
            print(
                f"[R19 TRIPLE ABSORPTION FOUND] W[15]=0x{cfg_tri['w_hi'][15]:08x}, W[14]=0x{cfg_tri['w_hi'][14]:08x}, "
                f"W[13]=0x{cfg_tri['w13']:08x} (e_10=0xffffffff), W[12]=0x{cfg_tri['w12']:08x} (e_9=0x00000000, a_5==a_6=0x{cfg_tri['a5_eq_a6']:08x})",
                flush=True,
            )
            print(f"  Triple word sensitivity in S_4: {cfg_tri['sensitivity']} | Ch(0, e_8, e_7) == e_7!", flush=True)
            c19t, vm19t, vf19t = make_r19_collapsed_case(cfg_tri, free_w0=False)
            r19_runs.append(bench_instance("R19_triple_abs_w1_w2_w3", c19t, vm19t, vf19t, available_engines, TIMEOUT_R19, tmpdir, ctx))
            c19t4, vm19t4, vf19t4 = make_r19_collapsed_case(cfg_tri, free_w0=True)
            r19_runs.append(bench_instance("R19_triple_abs_w0_to_w3", c19t4, vm19t4, vf19t4, fast_engines, TIMEOUT_R19, tmpdir, ctx, run_native=False))
            triple_info = {
                "found": True,
                "w15_tries": cfg_tri["triple_w15_tries"],
                "search_ms": cfg_tri["triple_search_ms"],
                "search_cnf_vars": cfg_tri["triple_cnf_vars"],
                "search_cnf_clauses": cfg_tri["triple_cnf_clauses"],
                "w15_hex": f"0x{cfg_tri['w_hi'][15]:08x}",
                "w14_hex": f"0x{cfg_tri['w_hi'][14]:08x}",
                "w13_hex": f"0x{cfg_tri['w13']:08x}",
                "w12_hex": f"0x{cfg_tri['w12']:08x}",
                "a5_eq_a6_hex": f"0x{cfg_tri['a5_eq_a6']:08x}",
                "e10_hex": "0xffffffff",
                "e9_hex": "0x00000000",
                "c10_hex": f"0x{cfg_tri['c10']:08x}",
                "c11_hex": f"0x{cfg_tri['c11']:08x}",
                "sensitivity": cfg_tri["sensitivity"],
            }
        else:
            triple_info = {"found": False}

        results["r19"] = {
            "target19_hex": state_hex(target19),
            "unabsorbed_cnf": {
                "vars": raw19_meta["vars"],
                "clauses": raw19_meta["clauses"],
                "export_ms": round(raw19_meta["export_ms"], 2),
            },
            "double_absorption": {
                "w13_hex": f"0x{cfg_dbl['w13']:08x}",
                "w12_hex": f"0x{cfg_dbl['w12']:08x}",
                "a5_eq_a6_hex": f"0x{cfg_dbl['a5_eq_a6']:08x}",
                "e10_hex": "0xffffffff",
                "e9_hex": f"0x{cfg_dbl['e9']:08x}",
                "c10_hex": f"0x{cfg_dbl['c10']:08x}",
                "c11_hex": f"0x{cfg_dbl['c11']:08x}",
                "verified_random_s4": 50,
                "sensitivity": cfg_dbl["sensitivity"],
            },
            "triple_absorption": triple_info,
            "runs": r19_runs,
        }

    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2, ensure_ascii=False)
    print(f"\nSaved results to {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()

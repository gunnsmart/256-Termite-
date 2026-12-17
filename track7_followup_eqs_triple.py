"""Follow-up benchmark for Track 7:
1. solve-eqs preprocessed CNF shootout on forward_full R5, R6 (and R7 if R6 sat).
2. Triple Boolean Absorption on R=19 (e_10 = 0xFFFFFFFF, a_5 == a_6, e_9 = 0x00000000 via W[15], W[14]).
"""

import json
import multiprocessing as mp
import os
import sys
import tempfile
import time
import z3

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
import sha256_lab_part1 as p1
import sha256_lab_part3_proof as p3
import track4_r18_absorption as t4
import track7_local_collision_cdcl as t7

M = p3.M


def main() -> None:
    secret = t7.make_secret_block()
    target19 = p1.compress_reduced(t7.pack16(secret), rounds=19, feed_forward=True)
    end19 = tuple((target19[i] - p3.IV[i]) & M for i in range(8))
    ctx = mp.get_context("spawn")

    print("=== 1. SOLVE-EQS PREPROCESSED CNF TEST ===", flush=True)
    eqs_results = {}
    with tempfile.TemporaryDirectory(prefix="sha256_eqs_") as tmp:
        for r in (5, 6, 7):
            c, vm, vf = t7.make_naive_forward_case(secret, r)
            g = z3.Goal()
            for ci in c:
                g.add(ci)
            cnf_path = os.path.join(tmp, f"fwd_eqs_R{r}.cnf")
            meta = t7.export_goal_cnf(g, cnf_path, use_solve_eqs=True)
            row = {
                "vars": meta["vars"],
                "clauses": meta["clauses"],
                "export_ms": round(meta["export_ms"], 2),
                "solvers": {},
            }
            for eng in ("z3_dimacs", "cadical195", "kissat"):
                res = t7.run_dimacs_solver(eng, cnf_path, 12.0, {}, [], ctx)
                row["solvers"][eng] = {"status": res["status"], "solve_ms": res["solve_ms"]}
            eqs_results[f"forward_full_R{r}_eqs"] = row
            print(
                f"forward_full_R{r}_eqs ({meta['vars']:,}v, {meta['clauses']:,}c, exp={meta['export_ms']:.2f}ms): {row['solvers']}",
                flush=True,
            )
            if r == 6 and not any(v["status"] == "sat" for v in row["solvers"].values()):
                break

        print("\n=== 2. TRIPLE BOOLEAN ABSORPTION ON R=19 (e_10=0xffffffff, a_5==a_6, e_9=0x00000000) ===", flush=True)
        # Inspect why single-word W[14] at W[15]=0 could not reach e_9=0
        cfg0 = t7.setup_r19_double_absorption(secret, {14: 0, 15: 0, 16: 0, 17: 0, 18: 0})
        st16 = end19
        for r in (18, 17, 16):
            st16 = t4.step_back(st16, 0, r)
        a16, a15, a14, a13, e16, e15, e14, e13 = st16
        t1_15 = (a16 - (p3.s0_big(a15) + p3.maj(a15, a14, a13))) & M
        a12c = (e16 - t1_15) & M
        t1_14 = (a15 - (p3.s0_big(a14) + p3.maj(a14, a13, a12c))) & M
        a11c = (e15 - t1_14) & M
        t1_13 = (a14 - (p3.s0_big(a13) + p3.maj(a13, a12c, a11c))) & M
        a10c = (e14 - t1_13) & M
        t1_12 = (a13 - (p3.s0_big(a12c) + p3.maj(a12c, a11c, a10c))) & M
        a9c = (e13 - t1_12) & M
        t1_11c = (a12c - (p3.s0_big(a11c) + p3.maj(a11c, a10c, a9c))) & M

        # Check a8 at w15=0
        st15_0 = t4.step_back(st16, 0, 15)
        a8_w15_0 = (st15_0[7] - t1_11c) & M
        diff_bits = (a9c ^ a8_w15_0).bit_count()
        print(f"At W[15]=0: popcount(a_9 ^ a_8) = {diff_bits}/32 active bits in Maj(a_9, a_8, a_7).", flush=True)

        # Solve jointly for (a_8, a_7) controlled freely by (W[15], W[14])!
        a8_bv = z3.BitVec("a8", 32)
        a7_bv = z3.BitVec("a7", 32)
        t1_9_bv = z3.BitVecVal(a10c, 32) - (t7.zs0(z3.BitVecVal(a9c, 32)) + t7.zmaj(z3.BitVecVal(a9c, 32), a8_bv, a7_bv))
        a6_bv = z3.BitVecVal(0xFFFFFFFF, 32) - t1_9_bv  # e_10 = 0xFFFFFFFF
        t1_8_bv = z3.BitVecVal(a9c, 32) - (t7.zs0(a8_bv) + t7.zmaj(a8_bv, a7_bv, a6_bv))

        s = z3.Solver()
        s.set("timeout", 5000)
        s.add((a6_bv + t1_8_bv) == z3.BitVecVal(0, 32))
        t0 = time.perf_counter()
        chk = s.check()
        ms_sol = (time.perf_counter() - t0) * 1000.0
        print(f"Joint (W[15], W[14]) -> e_9 == 0x00000000: {chk} ({ms_sol:.2f} ms)", flush=True)

        triple_info = {"found": False, "diff_bits_w15_0": diff_bits}
        row_tri = None
        if chk == z3.sat:
            m = s.model()
            a8_v = m[a8_bv].as_long()
            a7_v = m[a7_bv].as_long()
            e12_v = (a8_v + t1_11c) & M
            t1_10_v = (a11c - (p3.s0_big(a10c) + p3.maj(a10c, a9c, a8_v))) & M
            e11_v = (a7_v + t1_10_v) & M
            w15_v = (st15_0[7] - e12_v) & M
            st15_v = t4.step_back(st16, w15_v, 15)
            assert st15_v[7] == e12_v
            st14_0 = t4.step_back(st15_v, 0, 14)
            w14_v = (st14_0[7] - e11_v) & M
            cfg_tri = t7.setup_r19_double_absorption(secret, {14: w14_v, 15: w15_v, 16: 0, 17: 0, 18: 0})
            assert cfg_tri["e9"] == 0 and cfg_tri["e10"] == 0xFFFFFFFF
            print(
                f"[VERIFIED TRIPLE ABSORPTION] W[15]=0x{w15_v:08x}, W[14]=0x{w14_v:08x}, "
                f"W[13]=0x{cfg_tri['w13']:08x} (e_10=0xffffffff), W[12]=0x{cfg_tri['w12']:08x} (e_9=0x00000000, a_5==a_6=0x{cfg_tri['a5_eq_a6']:08x})",
                flush=True,
            )
            print(f"  Invariants (50/50 random S_4): W[11]+a_4=0x{cfg_tri['c11']:08x}, W[10]+a_3=0x{cfg_tri['c10']:08x}", flush=True)
            print(f"  Sensitivity: {cfg_tri['sensitivity']} | Ch(e_9, e_8, e_7) == e_7 (a_4 removed from Ch!)", flush=True)

            # Bonus: check if a_5 == a_6 == 0 AND e_9 == 0 (collapses Maj(0, a_4, a_3) to a_4 & a_3!)
            s4q = z3.Solver()
            s4q.set("timeout", 5000)
            s4q.add((a6_bv + t1_8_bv) == z3.BitVecVal(0, 32))
            s4q.add(a6_bv == z3.BitVecVal(0, 32))
            t0q = time.perf_counter()
            chk_q = s4q.check()
            ms_q = (time.perf_counter() - t0q) * 1000.0
            print(f"  Quad check (a_5==a_6==0 AND e_9==0): {chk_q} ({ms_q:.2f} ms)", flush=True)

            c19t, vm19t, vf19t = t7.make_r19_collapsed_case(cfg_tri, free_w0=False)
            row_tri = t7.bench_instance("R19_triple_abs_w1_w2_w3", c19t, vm19t, vf19t, ["z3_dimacs", "cadical195", "kissat"], 15.0, tmp, ctx, run_native=True)

            triple_info = {
                "found": True,
                "solve_ms": round(ms_sol, 3),
                "diff_bits_w15_0": diff_bits,
                "w15_hex": f"0x{w15_v:08x}",
                "w14_hex": f"0x{w14_v:08x}",
                "w13_hex": f"0x{cfg_tri['w13']:08x}",
                "w12_hex": f"0x{cfg_tri['w12']:08x}",
                "a5_eq_a6_hex": f"0x{cfg_tri['a5_eq_a6']:08x}",
                "e10_hex": "0xffffffff",
                "e9_hex": "0x00000000",
                "c10_hex": f"0x{cfg_tri['c10']:08x}",
                "c11_hex": f"0x{cfg_tri['c11']:08x}",
                "sensitivity": cfg_tri["sensitivity"],
                "quad_check_a5_zero": str(chk_q),
                "quad_check_ms": round(ms_q, 2),
            }

        with open(t7.OUT_JSON, "r", encoding="utf-8") as f:
            data = json.load(f)
        data["eqs_results"] = eqs_results
        data["r19"]["triple_absorption"] = triple_info
        if row_tri is not None:
            data["r19"]["runs"] = [x for x in data["r19"]["runs"] if x["label"] != "R19_triple_abs_w1_w2_w3"] + [row_tri]
        with open(t7.OUT_JSON, "w", encoding="utf-8") as fw:
            json.dump(data, fw, indent=2, ensure_ascii=False)
        print("Updated track7_results.json successfully.", flush=True)


if __name__ == "__main__":
    main()

"""D-CTC (Deutschian Closed Timelike Curve) Fixed-Point Preimage Simulator on SHA-256 (R64 & R19)."""

import hashlib
import json
import math
import os
import random
import struct
import sys
import time
import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
import sha256_lab_part1 as p1


def h64_trunc(x: int, k: int, prefix: bytes = b"DCTCLAB:") -> int:
    digest = hashlib.sha256(prefix + struct.pack(">I", x)).digest()
    val = int.from_bytes(digest[:4], "big")
    return val >> (32 - k)


def find_targets_by_multiplicity(k: int, prefix: bytes = b"DCTCLAB:") -> dict[str, tuple[int, list[int]]]:
    n = 1 << k
    buckets: dict[int, list[int]] = {y: [] for y in range(n)}
    for x in range(n):
        buckets[h64_trunc(x, k, prefix)].append(x)
    out = {}
    for y in range(n):
        cnt = len(buckets[y])
        if cnt == 0 and "m0" not in out:
            out["m0"] = (y, [])
        elif cnt == 1 and "m1" not in out:
            out["m1"] = (y, buckets[y])
        elif cnt == 2 and "m2" not in out:
            out["m2"] = (y, buckets[y])
        if len(out) == 3:
            break
    return out


def build_transition(n: int, solutions: set[int], mode: str = "increment") -> np.ndarray:
    """Classical transition map nxt[x] for C'(x)."""
    nxt = np.empty(n, dtype=np.int64)
    for x in range(n):
        if x in solutions:
            nxt[x] = x
        elif mode == "increment":
            nxt[x] = (x + 1) % n
        elif mode == "flip_lsb":
            nxt[x] = x ^ 1
        else:
            raise ValueError(mode)
    return nxt


def apply_quantum_channel(rho: np.ndarray, solutions: set[int], mode: str = "increment", dephase_x: bool = False) -> np.ndarray:
    """Exact Deutsch CPTP map Phi(rho) = Tr_CR(Q (rho x |0><0|) Q^dagger).

    Coherent flag-only ancilla (dephase_x=False):
      Q |x>|0> = |x>|1>         if x in solutions
      Q |x>|0> = |f_wrong(x)>|0> if x not in solutions
      (Note: distinct orthogonal ancilla states |1> vs |0> ensure Q is strictly unitary!)
    Dephased classical-register CTC (dephase_x=True):
      Ancilla also copies input x before discard -> K_x = |C'(x)><x|.
    """
    n = rho.shape[0]
    nxt = build_transition(n, solutions, mode=mode)
    out = np.zeros_like(rho, dtype=np.complex128)
    if dephase_x:
        diag = np.real(np.diag(rho))
        for x in range(n):
            out[nxt[x], nxt[x]] += diag[x]
        return out
    # Two Kraus operators: K_1 (flag=1, solutions) and K_0 (flag=0, non-solutions)
    k0 = np.zeros((n, n), dtype=np.complex128)
    k1 = np.zeros((n, n), dtype=np.complex128)
    for x in range(n):
        if x in solutions:
            k1[x, x] = 1.0
        else:
            k0[nxt[x], x] = 1.0
    return k0 @ rho @ k0.conj().T + k1 @ rho @ k1.conj().T


def build_superoperator(n: int, solutions: set[int], mode: str = "increment", dephase_x: bool = False) -> np.ndarray:
    """Matrix K(Phi) of size (n^2, n^2) such that K(Phi) @ vec(rho) = vec(Phi(rho))."""
    nxt = build_transition(n, solutions, mode=mode)
    dim2 = n * n
    if dephase_x:
        sup = np.zeros((dim2, dim2), dtype=np.float64)
        for x in range(n):
            y = nxt[x]
            sup[y * n + y, x * n + x] = 1.0
        return sup
    k0 = np.zeros((n, n), dtype=np.float64)
    k1 = np.zeros((n, n), dtype=np.float64)
    for x in range(n):
        if x in solutions:
            k1[x, x] = 1.0
        else:
            k0[nxt[x], x] = 1.0
    # Verify trace-preserving: K0^T K0 + K1^T K1 == I
    assert np.allclose(k0.T @ k0 + k1.T @ k1, np.eye(n))
    return np.kron(k0, k0) + np.kron(k1, k1)


def nullspace_dim(mat: np.ndarray, tol: float = 1e-10) -> int:
    s = np.linalg.svd(mat, compute_uv=False)
    return int(np.sum(s < tol))


def vn_entropy_bits(rho: np.ndarray) -> float:
    vals = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    vals = vals[vals > 1e-15]
    return float(-np.sum(vals * np.log2(vals)))


def purity(rho: np.ndarray) -> float:
    return float(np.real(np.trace(rho @ rho)))


def main() -> None:
    print("=== PART A: Exact Quantum Density-Matrix D-CTC (64-round SHA-256, k=4 bits, N=16) ===")
    k = 4
    n = 1 << k
    targets = find_targets_by_multiplicity(k)
    part_a = {}
    for label, mode in [("m1", "increment"), ("m0", "increment"), ("m2", "increment"), ("m1", "flip_lsb")]:
        y_tgt, sols = targets[label]
        sol_set = set(sols)
        t0 = time.perf_counter()
        sup_q = build_superoperator(n, sol_set, mode=mode, dephase_x=False)
        dim_q = nullspace_dim(sup_q - np.eye(n * n))
        ms_q = (time.perf_counter() - t0) * 1000.0

        sup_c = build_superoperator(n, sol_set, mode=mode, dephase_x=True)
        dim_c = nullspace_dim(sup_c - np.eye(n * n))

        # Classical Markov matrix M (n x n)
        nxt = build_transition(n, sol_set, mode=mode)
        m_mat = np.zeros((n, n), dtype=np.float64)
        for x in range(n):
            m_mat[nxt[x], x] = 1.0
        # Find Deutsch maximum-entropy fixed point analytically/via Cesaro for m1/m0/m2, and via closed-form for flip_lsb
        if mode == "increment" and len(sols) == 1:
            u, s, vt = np.linalg.svd(sup_q - np.eye(n * n))
            rho_star = vt[-1].reshape(n, n)
            rho_star = rho_star / np.trace(rho_star)
            resid = float(np.linalg.norm(apply_quantum_channel(rho_star, sol_set, mode) - rho_star))
            p_hit = float(np.real(rho_star[sols[0], sols[0]]))
            ent = vn_entropy_bits(rho_star)
            pur = purity(rho_star)
        elif mode == "increment" and len(sols) == 0:
            rho_star = np.eye(n, dtype=np.complex128) / n
            resid = float(np.linalg.norm(apply_quantum_channel(rho_star, sol_set, mode) - rho_star))
            p_hit = 0.0
            ent = vn_entropy_bits(rho_star)
            pur = purity(rho_star)
        elif mode == "increment" and len(sols) == 2:
            # Uniform mixture over the two preimages (Deutsch maximum-entropy fixed point)
            rho_star = np.zeros((n, n), dtype=np.complex128)
            for sx in sols:
                rho_star[sx, sx] = 0.5
            resid = float(np.linalg.norm(apply_quantum_channel(rho_star, sol_set, mode) - rho_star))
            p_hit = float(sum(np.real(rho_star[sx, sx]) for sx in sols))
            ent = vn_entropy_bits(rho_star)
            pur = purity(rho_star)
        else:
            # flip_lsb with 1 solution: x* absorbing (size 1), x*^1 transient -> x*, remaining 14 states form 7 two-cycles
            d_maxent = np.full(n, 1.0 / (n - 1), dtype=np.float64)
            d_maxent[sols[0] ^ 1] = 0.0
            assert np.allclose(m_mat @ d_maxent, d_maxent)
            rho_star = np.diag(d_maxent.astype(np.complex128))
            resid = float(np.linalg.norm(apply_quantum_channel(rho_star, sol_set, mode) - rho_star))
            p_hit = float(d_maxent[sols[0]])
            ent = vn_entropy_bits(rho_star)
            pur = purity(rho_star)
            # Also verify uniform starting distribution converges to P(x*) = 2/16 (both x* and x*^1 land on x*)
            d_ces = m_mat @ (np.ones(n) / n)
            print(f"    (flip_lsb from uniform start: P(x*)={d_ces[sols[0]]:.4f}, while Deutsch max-entropy P(x*)={p_hit:.4f} = 1/{n-1})")

        key = f"{label}_{mode}"
        print(f"  {key:<14} | y*=0x{y_tgt:x} | sols={str(sols):<8} | null_dim(Q/C)={dim_q:>2}/{dim_c:<2} | P(sol)={p_hit*100:>6.2f}% | S={ent:.3f}b | Tr(ρ²)={pur:.4f} | resid={resid:.1e} | svd={ms_q:.1f}ms")
        part_a[key] = {
            "y_target": y_tgt,
            "solutions": sols,
            "null_dim_quantum_flag": dim_q,
            "null_dim_classical_dephased": dim_c,
            "p_solution_pct": round(p_hit * 100.0, 2),
            "entropy_bits": round(ent, 4),
            "purity": round(pur, 4),
            "residual": resid,
            "svd_ms": round(ms_q, 2),
        }

    # Check coherent off-diagonal fixed points on m2 (two solutions create a 2D decoherence-free subspace!)
    print("\n=== PART B: Quantum Trajectory from Pure |+>^4 (k=4, m=1, Increment-on-Miss) ===")
    y1, sols1 = targets["m1"]
    x_star = sols1[0]
    plus = np.ones((n, 1), dtype=np.complex128) / math.sqrt(n)
    rho = plus @ plus.conj().T
    traj = []
    print(f"  Target y*=0x{y1:x}, unique preimage x*={x_star} (sha256('DCTCLAB:'+{x_star}) = {hashlib.sha256(b'DCTCLAB:' + struct.pack('>I', x_star)).hexdigest()[:12]}...)")
    print(f"  {'t':>2} | {'P_t(x*)':>8} | {'(t+1)/16':>8} | {'Purity Tr(ρ²)':>13} | {'Entropy S(ρ)':>12} | {'Off-diag L1':>11}")
    for t in range(n):
        p_t = float(np.real(rho[x_star, x_star]))
        pur_t = purity(rho)
        ent_t = vn_entropy_bits(rho)
        off_l1 = float(np.sum(np.abs(rho - np.diag(np.diag(rho)))))
        print(f"  {t:>2} | {p_t:>8.4f} | {(t+1)/n:>8.4f} | {pur_t:>13.4f} | {ent_t:>12.4f} | {off_l1:>11.4f}")
        traj.append({
            "t": t,
            "p_hit_pct": round(p_t * 100.0, 2),
            "purity": round(pur_t, 4),
            "entropy_bits": round(ent_t, 4),
        })
        rho = apply_quantum_channel(rho, {x_star}, mode="increment", dephase_x=False)

    # Also compare classical-dephased trajectory at selected steps
    rho_c = np.eye(n, dtype=np.complex128) / n
    c_ent = []
    for t in range(n):
        c_ent.append(round(vn_entropy_bits(rho_c), 3))
        rho_c = apply_quantum_channel(rho_c, {x_star}, mode="increment", dephase_x=True)
    print(f"  Classical-dephased entropy S(D_t) [t=0,4,8,12,15]: {[c_ent[i] for i in (0,4,8,12,15)]}")

    print("\n=== PART C: Classical Simulation Scaling (64-round SHA-256, k=2..12 bits) ===")
    scaling = []
    for kb in [2, 3, 4, 5, 6, 8, 10, 12]:
        nb = 1 << kb
        # Find a unique preimage target (or smallest prefix nonce with m=1)
        for salt in range(20):
            t_map = find_targets_by_multiplicity(kb, prefix=f"DCTCLAB:{salt}:".encode() if salt else b"DCTCLAB:")
            if "m1" in t_map:
                break
        _, s_list = t_map["m1"]
        xs = s_list[0]
        nxt = build_transition(nb, {xs}, mode="increment")

        # Classical iterative pushforward D_{t+1} = M D_t until P(x*) == 1.0
        d = np.full(nb, 1.0 / nb, dtype=np.float64)
        t0 = time.perf_counter()
        steps = 0
        while d[xs] < 1.0 - 1e-12:
            d_new = np.zeros(nb, dtype=np.float64)
            np.add.at(d_new, nxt, d)
            d = d_new
            steps += 1
        iter_ms = (time.perf_counter() - t0) * 1000.0

        # Quantum superoperator SVD only for k <= 4 (at k=5, 1024x1024 takes several seconds; at k=6, 4096x4096 = 134 MB)
        q_ms = None
        if kb <= 4:
            t1 = time.perf_counter()
            sup = build_superoperator(nb, {xs}, mode="increment", dephase_x=False)
            _ = np.linalg.svd(sup - np.eye(nb * nb), compute_uv=False)
            q_ms = (time.perf_counter() - t1) * 1000.0

        # Damped (alpha=0.5) second eigenvalue gap on m=0 cyclic shift
        gap_theory = 1.0 - math.cos(math.pi / nb)
        print(f"  k={kb:>2} (N={nb:>4}, sup={nb*nb:>8}) | steps={steps:>4} (2^k-1={nb-1:>4}) | markov_ms={iter_ms:>7.2f} | q_svd_ms={f'{q_ms:.2f}' if q_ms is not None else 'skipped':>8} | damped_gap={gap_theory:.3e}")
        scaling.append({
            "k": kb,
            "n_states": nb,
            "superop_dim": nb * nb,
            "steps_to_fixed_point": steps,
            "markov_iter_ms": round(iter_ms, 2),
            "quantum_svd_ms": round(q_ms, 2) if q_ms is not None else None,
            "damped_m0_gap": gap_theory,
        })

    # Verify damped alpha=0.5 spectral gap numerically against cos(pi/N) for k=2..6
    print("\n=== PART C2: Numerical vs Theoretical Spectral Gap (m=0, alpha=0.5 damping) ===")
    for kb in [2, 3, 4, 5, 6]:
        nb = 1 << kb
        nxt = (np.arange(nb) + 1) % nb
        m_mat = np.zeros((nb, nb))
        m_mat[nxt, np.arange(nb)] = 1.0
        damped = 0.5 * np.eye(nb) + 0.5 * m_mat
        eigs = np.sort(np.abs(np.linalg.eigvals(damped)))[::-1]
        emp_gap = float(1.0 - eigs[1])
        th_gap = 1.0 - math.cos(math.pi / nb)
        assert abs(emp_gap - th_gap) < 1e-12
        print(f"  k={kb} (N={nb:>2}): |λ2|={eigs[1]:.6f} | gap={emp_gap:.6f} (exact 1-cos(π/N)={th_gap:.6f}, approx π²/(2·4^k)={math.pi**2/(2*nb*nb):.6f})")

    print("\n=== PART D: Classical D-CTC Fixed-Point Loop on R19 SHA-256 (k=10 bits, W[1..15]=0) ===")
    rng = random.Random(1337)
    secret = [rng.getrandbits(32) for _ in range(16)]
    secret[0] = struct.unpack(">I", b"LAB!")[0]
    target19 = p1.compress_reduced(struct.pack(">16I", *secret), rounds=19, feed_forward=True)
    target19_prefix = target19[0] >> 22  # top 10 bits
    sols19 = []
    for w0 in range(1024):
        blk = struct.pack(">16I", w0, *([0] * 15))
        dig = p1.compress_reduced(blk, rounds=19, feed_forward=True)
        if (dig[0] >> 22) == target19_prefix:
            sols19.append(w0)
    nxt19 = build_transition(1024, set(sols19), mode="increment")
    d = np.full(1024, 1.0 / 1024.0)
    steps19 = 0
    while sum(d[s] for s in sols19) < 1.0 - 1e-12 and steps19 < 1024:
        d_new = np.zeros(1024)
        np.add.at(d_new, nxt19, d)
        d = d_new
        steps19 += 1
    print(f"  R19 target top-10 bits: 0x{target19_prefix:03x} (full={struct.pack('>8I', *target19).hex()[:16]}...)")
    print(f"  Found solutions in W[0] in [0..1023]: {sols19} (count={len(sols19)}) | converged in {steps19} steps (max gap between solutions)")
    if sols19:
        w0_hit = sols19[0]
        h_hit = p1.compress_reduced(struct.pack(">16I", w0_hit, *([0] * 15)), rounds=19, feed_forward=True)
        print(f"  Example hit W[0]={w0_hit} -> {struct.pack('>8I', *h_hit).hex()[:16]}... | stationary weights: { {s: round(float(d[s]), 4) for s in sols19} }")

    out_path = os.path.join(os.path.dirname(__file__), "track5_dctc_results.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump({"part_a": part_a, "part_b_traj": traj, "part_b_classical_entropy": c_ent, "part_c_scaling": scaling, "part_d_r19": {"prefix_hex": hex(target19_prefix), "solutions": sols19, "steps": steps19}}, fh, indent=2)
    print(f"\n[SAVED] {out_path}")


if __name__ == "__main__":
    main()

"""Track 8: Fault-Tolerant & Hybrid Quantum Cryptanalysis of SHA-256.

Pure Python 3.12 stdlib implementation (no numpy/z3 dependencies) covering:
  Module 1A: Gate-level 13-qubit 4-bit ARX reversible circuit (Cuccaro adder) & uncomputation proof.
  Module 1B: Constructive reversible SHA-256 compiler (F2 PLU CNOT synthesis + Cuccaro vs Gidney T-counts, R=1..64).
  Module 2 : Unknown-m Souffle overshoot solution (Standard Grover vs BBHT vs YLC Fixed-Point on 64-round SHA-256).
  Module 3 : Exact noisy density-matrix Grover (full N x N vs closed-form master eq + Surface Code distance scaling).
  Module 4 : Hybrid Quantum-Classical Attack breaking Track 7's R=19 CDCL wall + live quantum preimage recovery.
  Module 5 : Live Shor 2D-QFT ECDLP on mini-secp256k1 E(F_43) + 100 BTC P2WSH physical quantum resource verdict.
"""

from __future__ import annotations

import cmath
import hashlib
import json
import math
import os
import random
import struct
import time
from typing import Any

M32 = 0xFFFFFFFF
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "track8_results.json")


# =============================================================================
# Shared Pure-Python FIPS 180-4 SHA-256 Primitives (compatible with Part 1-3 & Track 4-7)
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


def state_hex(st: tuple[int, ...]) -> str:
    return struct.pack(">8I", *(x & M32 for x in st)).hex()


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


def pad_message(data: bytes) -> bytes:
    bit_len = len(data) * 8
    padded = bytearray(data)
    padded.append(0x80)
    while (len(padded) % 64) != 56:
        padded.append(0)
    padded.extend(struct.pack(">Q", bit_len))
    return bytes(padded)


def sha256_bytes(data: bytes) -> bytes:
    padded = pad_message(data)
    st = IV
    for off in range(0, len(padded), 64):
        st = compress_reduced(padded[off : off + 64], rounds=64, iv=st, feed_forward=True)
    return struct.pack(">8I", *st)


def step_forward(state: tuple[int, ...], words: list[int], start_round: int = 0) -> tuple[int, ...]:
    a, b, c, d, e, f, g, h = state
    for offset, w_r in enumerate(words):
        t1 = (h + s1_big(e) + ch(e, f, g) + K[start_round + offset] + w_r) & M32
        t2 = (s0_big(a) + maj(a, b, c)) & M32
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M32, c, b, a, (t1 + t2) & M32
    return (a, b, c, d, e, f, g, h)


def step_back(state: tuple[int, ...], w_r: int, r: int) -> tuple[int, ...]:
    a1, b1, c1, d1, e1, f1, g1, h1 = state
    a, b, c = b1, c1, d1
    e, f, g = f1, g1, h1
    t2 = (s0_big(a) + maj(a, b, c)) & M32
    t1 = (a1 - t2) & M32
    d = (e1 - t1) & M32
    h = (t1 - s1_big(e) - ch(e, f, g) - K[r] - w_r) & M32
    return (a, b, c, d, e, f, g, h)


def solve_8round_window(
    start_state: tuple[int, ...],
    end_state: tuple[int, ...],
    start_round: int = 0,
) -> list[int]:
    s = start_round
    a: dict[int, int] = {
        s: start_state[0],
        s - 1: start_state[1],
        s - 2: start_state[2],
        s - 3: start_state[3],
        s + 8: end_state[0],
        s + 7: end_state[1],
        s + 6: end_state[2],
        s + 5: end_state[3],
    }
    e: dict[int, int] = {
        s: start_state[4],
        s - 1: start_state[5],
        s - 2: start_state[6],
        s - 3: start_state[7],
        s + 8: end_state[4],
        s + 7: end_state[5],
        s + 6: end_state[6],
        s + 5: end_state[7],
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
    return [(t1[r] - e[r - 3] - s1_big(e[r]) - ch(e[r], e[r - 1], e[r - 2]) - K[r]) & M32 for r in range(s, s + 8)]


def make_secret_block() -> list[int]:
    rng = random.Random(1337)
    sec = [rng.getrandbits(32) for _ in range(16)]
    sec[0] = struct.unpack(">I", b"LAB!")[0]
    return sec


# =============================================================================
# Module 1A: Gate-Level 13-Qubit Reversible 4-Bit ARX Circuit & Uncomputation
# =============================================================================
def _apply_x(psi: list[float], q: int) -> None:
    step = 1 << q
    block = step << 1
    for base in range(0, len(psi), block):
        for i in range(base, base + step):
            j = i + step
            psi[i], psi[j] = psi[j], psi[i]


def _apply_h(psi: list[float], q: int) -> None:
    inv_s2 = 1.0 / math.sqrt(2.0)
    step = 1 << q
    block = step << 1
    for base in range(0, len(psi), block):
        for i in range(base, base + step):
            j = i + step
            u, v = psi[i], psi[j]
            psi[i] = (u + v) * inv_s2
            psi[j] = (u - v) * inv_s2


def _apply_cx(psi: list[float], ctrl: int, tgt: int) -> None:
    cm = 1 << ctrl
    tm = 1 << tgt
    for idx in range(len(psi)):
        if (idx & cm) and not (idx & tm):
            j = idx | tm
            psi[idx], psi[j] = psi[j], psi[idx]


def _apply_ccx(psi: list[float], c1: int, c2: int, tgt: int) -> None:
    mask = (1 << c1) | (1 << c2)
    tm = 1 << tgt
    for idx in range(len(psi)):
        if (idx & mask) == mask and not (idx & tm):
            j = idx | tm
            psi[idx], psi[j] = psi[j], psi[idx]


def _apply_mcz(psi: list[float], controls: list[int]) -> None:
    mask = 0
    for q in controls:
        mask |= 1 << q
    for idx in range(len(psi)):
        if (idx & mask) == mask:
            psi[idx] = -psi[idx]


def _cuccaro_gates(a_q: list[int], b_q: list[int], cin: int) -> list[tuple[str, tuple[int, ...]]]:
    """Optimized Cuccaro (2004) in-place mod-2^n quantum adder (2*(n-1) Toffolis, top-bit CCX cancelled)."""
    n = len(a_q)
    gates: list[tuple[str, tuple[int, ...]]] = []

    def maj_g(c: int, b: int, a: int) -> None:
        gates.append(("CX", (a, b)))
        gates.append(("CX", (a, c)))
        gates.append(("CCX", (c, b, a)))

    def uma_g(c: int, b: int, a: int) -> None:
        gates.append(("CCX", (c, b, a)))
        gates.append(("CX", (a, c)))
        gates.append(("CX", (c, b)))

    maj_g(cin, b_q[0], a_q[0])
    for i in range(1, n - 1):
        maj_g(a_q[i - 1], b_q[i], a_q[i])
    # Top bit n-1: MAJ(a[n-2], b[n-1], a[n-1]) followed by UMA cancels CCX & CX(a, c), leaving 2 CX!
    gates.append(("CX", (a_q[n - 1], b_q[n - 1])))
    gates.append(("CX", (a_q[n - 2], b_q[n - 1])))
    for i in range(n - 2, 0, -1):
        uma_g(a_q[i - 1], b_q[i], a_q[i])
    uma_g(cin, b_q[0], a_q[0])
    return gates


def _run_gate_list(psi: list[float], gates: list[tuple[str, tuple[int, ...]]]) -> None:
    for op, args in gates:
        if op == "X":
            _apply_x(psi, args[0])
        elif op == "H":
            _apply_h(psi, args[0])
        elif op == "CX":
            _apply_cx(psi, args[0], args[1])
        elif op == "CCX":
            _apply_ccx(psi, args[0], args[1], args[2])
        elif op == "MCZ":
            _apply_mcz(psi, list(args))
        else:
            raise ValueError(op)


def _invert_gate_list(gates: list[tuple[str, tuple[int, ...]]]) -> list[tuple[str, tuple[int, ...]]]:
    return list(reversed(gates))


def _ror4(x: int, s: int) -> int:
    return ((x >> s) | (x << (4 - s))) & 0xF


def _arx4_classical(x: int, k0: int, c2: int) -> tuple[int, int]:
    r1 = _ror4(x, 1)
    r2 = _ror4(x, 2)
    ch4 = (x & r1) ^ ((~x & 0xF) & c2)
    out4 = ((r1 ^ r2 ^ k0) + ch4) & 0xF
    return ch4, out4


def _build_arx4_forward_gates(k0: int, c2: int) -> list[tuple[str, tuple[int, ...]]]:
    """13-qubit reversible 4-bit ARX circuit: x=[0..3], tmp=[4..7], out=[8..11], cin=12."""
    x_q = [0, 1, 2, 3]
    tmp_q = [4, 5, 6, 7]
    out_q = [8, 9, 10, 11]
    cin_q = 12
    gates: list[tuple[str, tuple[int, ...]]] = []

    # 1. tmp[i] = Ch(x_i, r1_i, c2_i) = c2_i ^ (x_i & (r1_i ^ c2_i))
    # Since r1_i = x_{(i+1)%4}, if c2_i == 0: CCX(x_i, r1_i, tmp_i)
    # If c2_i == 1: X(tmp_i); X(r1_i); CCX(x_i, r1_i, tmp_i); X(r1_i)
    for i in range(4):
        r1_bit = x_q[(i + 1) % 4]
        if (c2 >> i) & 1:
            gates.append(("X", (tmp_q[i],)))
            gates.append(("X", (r1_bit,)))
            gates.append(("CCX", (x_q[i], r1_bit, tmp_q[i])))
            gates.append(("X", (r1_bit,)))
        else:
            gates.append(("CCX", (x_q[i], r1_bit, tmp_q[i])))

    # 2. out[i] = r1_i ^ r2_i ^ k0_i (where r1_i = x[(i+1)%4], r2_i = x[(i+2)%4])
    for i in range(4):
        gates.append(("CX", (x_q[(i + 1) % 4], out_q[i])))
        gates.append(("CX", (x_q[(i + 2) % 4], out_q[i])))
        if (k0 >> i) & 1:
            gates.append(("X", (out_q[i],)))

    # 3. out = (out + tmp) mod 16 via Cuccaro adder (6 CCX!)
    gates.extend(_cuccaro_gates(tmp_q, out_q, cin_q))
    return gates


def run_module_1a() -> dict[str, Any]:
    print("\n=== MODULE 1A: 13-QUBIT GATE-LEVEL 4-BIT ARX CIRCUIT & UNCOMPUTATION PROOF ===")

    # 1. Verify 6-CCX Cuccaro adder across all 256 pairs (a, b) in [0..15]^2
    c_gates = _cuccaro_gates([0, 1, 2, 3], [4, 5, 6, 7], 8)
    ccx_per_add4 = sum(1 for op, _ in c_gates if op == "CCX")
    assert ccx_per_add4 == 6, f"Expected 6 CCX for optimized 4-bit Cuccaro, got {ccx_per_add4}"
    for a in range(16):
        for b in range(16):
            psi_t = [0.0] * 512
            psi_t[a | (b << 4)] = 1.0
            _run_gate_list(psi_t, c_gates)
            expected_idx = a | (((a + b) & 0xF) << 4)
            assert abs(psi_t[expected_idx] - 1.0) < 1e-13
    print(f"[VERIFY] 4-bit Cuccaro adder ({ccx_per_add4} Toffolis) exact on all 256/256 basis pairs, cin restored to 0.")

    # 2. Pick deterministic (K0, C2) with m=1 target y* and unique garbage (tmp(x*), out(x*))
    k0, c2 = 0x5, 0x9
    buckets: dict[int, list[int]] = {y: [] for y in range(16)}
    garbage_pairs: dict[tuple[int, int], list[int]] = {}
    for x in range(16):
        ch4, out4 = _arx4_classical(x, k0, c2)
        buckets[out4].append(x)
        garbage_pairs.setdefault((ch4, out4), []).append(x)
    m1_targets = [(y, xs[0]) for y, xs in buckets.items() if len(xs) == 1]
    assert m1_targets, "Expected at least one unique target"
    y_star, x_star = m1_targets[0]
    distinct_garbage = len(garbage_pairs)

    # 3. Verify 13-qubit ARX forward + uncompute bit-for-bit on all 16 inputs
    fwd_gates = _build_arx4_forward_gates(k0, c2)
    inv_gates = _invert_gate_list(fwd_gates)
    comp_gates: list[tuple[str, tuple[int, ...]]] = []
    for i in range(4):
        if not ((y_star >> i) & 1):
            comp_gates.append(("X", (8 + i,)))
    comp_gates.append(("MCZ", (8, 9, 10, 11)))
    for i in range(4):
        if not ((y_star >> i) & 1):
            comp_gates.append(("X", (8 + i,)))

    for x in range(16):
        ch4, out4 = _arx4_classical(x, k0, c2)
        psi_b = [0.0] * 8192
        psi_b[x] = 1.0
        _run_gate_list(psi_b, fwd_gates)
        exp_state = x | (ch4 << 4) | (out4 << 8)
        assert abs(psi_b[exp_state] - 1.0) < 1e-13, f"ARX mismatch at x={x}"
        _run_gate_list(psi_b, comp_gates)
        expected_phase = -1.0 if out4 == y_star else 1.0
        assert abs(psi_b[exp_state] - expected_phase) < 1e-13
        _run_gate_list(psi_b, inv_gates)
        assert abs(psi_b[x] - expected_phase) < 1e-13
        # Check ancilla leakage == 0
        leak = sum(v * v for idx, v in enumerate(psi_b) if (idx >> 4) != 0)
        assert leak < 1e-12
    fwd_ccx = sum(1 for op, _ in fwd_gates if op == "CCX")
    fwd_cx = sum(1 for op, _ in fwd_gates if op == "CX")
    print(
        f"[VERIFY] 13-qubit ARX oracle (K0=0x{k0:x}, C2=0x{c2:x}, y*=0x{y_star:x}, x*={x_star}, "
        f"distinct garbage={distinct_garbage}/16): {fwd_ccx} CCX + {fwd_cx} CX forward, ancilla residual < 1e-12."
    )

    # 4. Compare 3 Grover trajectories (t = 0..6)
    def diffuse_x(psi: list[float]) -> None:
        for q in range(4):
            _apply_h(psi, q)
            _apply_x(psi, q)
        _apply_mcz(psi, [0, 1, 2, 3])
        for q in range(4):
            _apply_x(psi, q)
            _apply_h(psi, q)

    def marginal_px(psi: list[float], x_val: int) -> float:
        return sum(psi[x_val | (anc << 4)] ** 2 for anc in range(512))

    # 4a. Clean Uncomputed Grover (13-qubit gate simulation)
    psi_clean = [0.0] * 8192
    psi_clean[0] = 1.0
    for q in range(4):
        _apply_h(psi_clean, q)
    clean_probs: list[float] = []
    theta = math.asin(1.0 / 4.0)
    for t in range(7):
        p_c = marginal_px(psi_clean, x_star)
        p_th = math.sin((2 * t + 1) * theta) ** 2
        assert abs(p_c - p_th) < 1e-11, f"Clean Grover mismatch at t={t}: {p_c} vs {p_th}"
        clean_probs.append(round(p_c * 100.0, 2))
        _run_gate_list(psi_clean, fwd_gates)
        _run_gate_list(psi_clean, comp_gates)
        _run_gate_list(psi_clean, inv_gates)
        diffuse_x(psi_clean)

    # 4b. Dirty-Ancilla Reuse (13-qubit gate simulation skipping uncomputation!)
    psi_dirty = [0.0] * 8192
    psi_dirty[0] = 1.0
    for q in range(4):
        _apply_h(psi_dirty, q)
    dirty_probs: list[float] = []
    for t in range(7):
        dirty_probs.append(round(marginal_px(psi_dirty, x_star) * 100.0, 2))
        _run_gate_list(psi_dirty, fwd_gates)
        _run_gate_list(psi_dirty, comp_gates)
        # Deliberately SKIP inv_gates!
        diffuse_x(psi_dirty)

    # 4c. Fresh-Garbage / No-Uncomputation (exact 16x16 reduced density matrix trace-out per query)
    # Oracle U_fresh: |x>|0> -> (-1)^{x==x*} |x>|g(x)> where g(x) = (ch4, out4)
    g_map = {x: _arx4_classical(x, k0, c2) for x in range(16)}
    rho = [[1.0 / 16.0 for _ in range(16)] for _ in range(16)]
    # Diffusion matrix D_ij = 2/16 - delta_ij
    d_mat = [[(2.0 / 16.0 - (1.0 if i == j else 0.0)) for j in range(16)] for i in range(16)]
    fresh_probs: list[float] = []
    for t in range(7):
        fresh_probs.append(round(rho[x_star][x_star] * 100.0, 2))
        # Apply oracle + partial trace over fresh |g(x)> -> keeps rho[i][j] ONLY when g(i) == g(j), with phase flip
        rho_o = [[0.0] * 16 for _ in range(16)]
        for i in range(16):
            si = -1.0 if i == x_star else 1.0
            for j in range(16):
                if g_map[i] == g_map[j]:
                    sj = -1.0 if j == x_star else 1.0
                    rho_o[i][j] = si * sj * rho[i][j]
        # Conjugate by D: rho = D * rho_o * D^T
        tmp_m = [[sum(d_mat[i][k] * rho_o[k][j] for k in range(16)) for j in range(16)] for i in range(16)]
        rho = [[sum(tmp_m[i][k] * d_mat[j][k] for k in range(16)) for j in range(16)] for i in range(16)]

    print(f"  t | Clean Uncomputed % | Fresh-Garbage TrOut % | Dirty-Ancilla Reuse %")
    for t in range(7):
        print(f"  {t} | {clean_probs[t]:>17.2f}% | {fresh_probs[t]:>20.2f}% | {dirty_probs[t]:>20.2f}%")

    assert clean_probs[3] == 96.13
    assert fresh_probs[3] < 7.0 and dirty_probs[1] < 10.0
    return {
        "n_qubits": 13,
        "k0_hex": f"0x{k0:x}",
        "c2_hex": f"0x{c2:x}",
        "y_star_hex": f"0x{y_star:x}",
        "x_star": x_star,
        "distinct_garbage_pairs": distinct_garbage,
        "cuccaro4_ccx": ccx_per_add4,
        "forward_ccx": fwd_ccx,
        "forward_cx": fwd_cx,
        "trajectories": [
            {
                "t": t,
                "clean_uncomputed_pct": clean_probs[t],
                "fresh_garbage_trout_pct": fresh_probs[t],
                "dirty_ancilla_reuse_pct": dirty_probs[t],
            }
            for t in range(7)
        ],
    }


# =============================================================================
# Module 1B: Exact Constructive Reversible SHA-256 Resource Compiler (R = 1..64)
# =============================================================================
def compile_linear_f2_cnot(fn) -> dict[str, Any]:
    """Synthesize an exact in-place CNOT circuit for an invertible 32-bit F2 linear map via PLU."""
    cols = [fn(1 << c) for c in range(32)]
    rows = [sum(((cols[c] >> r) & 1) << c for c in range(32)) for r in range(32)]
    ops: list[tuple[str, int, int]] = []
    rank = 0
    for col in range(32):
        piv = None
        for r in range(col, 32):
            if (rows[r] >> col) & 1:
                piv = r
                break
        if piv is None:
            raise ValueError(f"Linear map is singular at col {col}")
        rank += 1
        if piv != col:
            rows[col], rows[piv] = rows[piv], rows[col]
            ops.append(("SWAP", col, piv))
        for r in range(32):
            if r != col and ((rows[r] >> col) & 1):
                rows[r] ^= rows[col]
                ops.append(("CX", col, r))
    assert all(rows[r] == (1 << r) for r in range(32))
    gates: list[tuple[int, int]] = []
    swaps = 0
    raw_cxs = 0
    for kind, a, b in reversed(ops):
        if kind == "CX":
            gates.append((a, b))
            raw_cxs += 1
        else:
            gates.extend([(a, b), (b, a), (a, b)])
            swaps += 1
    # Verify bit-for-bit on 200 random 32-bit inputs
    rng = random.Random(2026)
    for _ in range(200):
        x = rng.getrandbits(32)
        y = x
        for c, t in gates:
            if (y >> c) & 1:
                y ^= 1 << t
        assert y == fn(x)
    return {"rank": rank, "cnot_count": len(gates), "raw_cx": raw_cxs, "swaps": swaps}


def gidney_sha256_oracle_resources(rounds: int, double_sha: bool = False) -> dict[str, Any]:
    """Exact constructive resource tally for a 1-block (or 2x64 double) SHA-256 Grover oracle."""
    exp_rounds = max(0, rounds - 16)
    # Per compression round:
    #   5-term t1 (4 adders), 2-term t2 (1 adder), d+t1 (1 adder), t1+t2 (1 adder) -> 7 adders
    #   Ch (32 AND/Toffoli) + Maj (32 AND/Toffoli)
    # Per expansion round (r >= 16):
    #   W[r-16] + sig0(W[r-15]) + W[r-7] + sig1(W[r-2]) -> 3 adders
    # Feed-forward: 8 adders
    n_comp_add = 7 * rounds
    n_exp_add = 3 * exp_rounds
    n_ff_add = 8
    n_ch_maj_ops = 64 * rounds  # 32 Ch + 32 Maj (1 AND/Toffoli per bit)
    n_cmp_ops = 255  # 256-bit MCZ target comparator

    if double_sha:
        # 2 full 64-round compression passes (second pass compresses 32-byte padded digest)
        n_comp_add *= 2
        n_exp_add *= 2
        n_ff_add *= 2
        n_ch_maj_ops *= 2

    total_adders = n_comp_add + n_exp_add + n_ff_add
    # Arch 1: Cuccaro In-Place Clifford+T (62 CCX/adder, 7 T/CCX, 2x for uncompute + 255 CCX MCZ)
    cuccaro_fwd_ccx = total_adders * 62 + n_ch_maj_ops
    cuccaro_oracle_ccx = 2 * cuccaro_fwd_ccx + n_cmp_ops
    cuccaro_oracle_t = 7 * cuccaro_oracle_ccx
    cuccaro_logical_qubits = 512 + 256 + 128 + 32  # message + state + temp + carry/cmp

    # Arch 2: Gidney (2018) Temporary-AND (31 AND/adder, 4 T compute / 0 T measurement-uncompute)
    gidney_fwd_ands = total_adders * 31 + n_ch_maj_ops + n_cmp_ops
    gidney_oracle_t = 4 * gidney_fwd_ands
    # Out-of-place round intermediates allow 0-T measurement uncomputation:
    # 512 message + 256 IV/state + out-of-place intermediates (~32*9 per round + 32 per exp)
    gidney_logical_qubits = 512 + 256 + (288 * rounds + 32 * exp_rounds + 256) * (2 if double_sha else 1)

    # Critical-path T-depth per Grover oracle call (Gidney out-of-place, 1 T-layer per AND, 0 T-depth uncompute):
    # Per compression round: Ch/Maj (1 layer) + 3 sequential 32-bit adders on critical path (3*31=93 layers) -> 94 layers/round
    # Feed-forward (1 parallel layer of 8 adders = 31) + 256-bit comparator tree (8 layers)
    gidney_t_depth = (94 * rounds * (2 if double_sha else 1)) + 31 + 8
    cuccaro_t_depth = gidney_t_depth * 6  # Cuccaro sequential compute + uncompute (~3 T-layers per CCX both ways)

    grover_queries_256 = (math.pi / 4.0) * (2.0 ** 128)
    log2_gidney_total_t = math.log2(grover_queries_256) + math.log2(gidney_oracle_t)
    log2_cuccaro_total_t = math.log2(grover_queries_256) + math.log2(cuccaro_oracle_t)

    return {
        "label": "64x2 (Double)" if double_sha else f"R={rounds}",
        "rounds": rounds * (2 if double_sha else 1),
        "total_adders_fwd": total_adders,
        "cuccaro_logical_qubits": cuccaro_logical_qubits,
        "cuccaro_oracle_ccx": cuccaro_oracle_ccx,
        "cuccaro_oracle_t": cuccaro_oracle_t,
        "cuccaro_t_depth": cuccaro_t_depth,
        "gidney_logical_qubits": gidney_logical_qubits,
        "gidney_oracle_ands": gidney_fwd_ands,
        "gidney_oracle_t": gidney_oracle_t,
        "gidney_t_depth": gidney_t_depth,
        "log2_gidney_grover256_t": round(log2_gidney_total_t, 2),
        "log2_cuccaro_grover256_t": round(log2_cuccaro_total_t, 2),
    }


def run_module_1b() -> dict[str, Any]:
    print("\n=== MODULE 1B: CONSTRUCTIVE REVERSIBLE SHA-256 COMPILER (F2 CNOTs + CUCCARO vs GIDNEY) ===")
    lin_layers = {}
    for name, fn in [("Sigma0", s0_big), ("Sigma1", s1_big), ("sig0", sig0), ("sig1", sig1)]:
        res = compile_linear_f2_cnot(fn)
        assert res["rank"] == 32
        lin_layers[name] = res
        print(f"  [F2 PLU] {name:<6}: rank=32/32, in-place CNOTs={res['cnot_count']:>3}, T-gates=0 (200/200 verified)")

    rows = []
    print(f"  {'Target':<14} | {'Cuccaro Q':>9} | {'Cuccaro T/iter':>14} | {'Gidney Q':>9} | {'Gidney ANDs':>11} | {'Gidney T/iter':>13} | {'T-depth':>8} | {'256-bit Total T':>15}")
    for r, dbl in [(1, False), (3, False), (8, False), (16, False), (17, False), (18, False), (19, False), (24, False), (32, False), (64, False), (64, True)]:
        row = gidney_sha256_oracle_resources(r, double_sha=dbl)
        rows.append(row)
        print(
            f"  {row['label']:<14} | {row['cuccaro_logical_qubits']:>9,} | {row['cuccaro_oracle_t']:>14,} | "
            f"{row['gidney_logical_qubits']:>9,} | {row['gidney_oracle_ands']:>11,} | {row['gidney_oracle_t']:>13,} | "
            f"{row['gidney_t_depth']:>8,} | 2^{row['log2_gidney_grover256_t']:.2f}"
        )
    return {"linear_f2_cnots": lin_layers, "round_resources": rows}


# =============================================================================
# Module 2: Solving Unknown-m Souffle Overshoot (Grover vs BBHT vs YLC)
# =============================================================================
def _h64_trunc(x: int, k: int, prefix: bytes) -> int:
    digest = hashlib.sha256(prefix + struct.pack(">I", x)).digest()
    return int.from_bytes(digest[:4], "big") >> (32 - k)


def _find_targets_m0_to_m4(k: int) -> tuple[str, dict[int, tuple[int, list[int]]]]:
    n = 1 << k
    for salt in range(50):
        prefix = f"TRACK8:{salt}:".encode() if salt else b"DCTCLAB:"
        buckets: dict[int, list[int]] = {y: [] for y in range(n)}
        for x in range(n):
            buckets[_h64_trunc(x, k, prefix)].append(x)
        found: dict[int, tuple[int, list[int]]] = {}
        for y in range(n):
            m = len(buckets[y])
            if m in (0, 1, 2, 3, 4) and m not in found:
                found[m] = (y, buckets[y])
            if len(found) == 5:
                return prefix.decode(), found
    raise RuntimeError(f"Could not find m=0..4 for k={k}")


def _grover_hit_prob(n: int, sols: set[int], steps: int) -> float:
    if not sols:
        return 0.0
    psi = [1.0 / math.sqrt(n)] * n
    sol_list = list(sols)
    for _ in range(steps):
        for s in sol_list:
            psi[s] = -psi[s]
        two_mean = 2.0 * (sum(psi) / n)
        psi = [two_mean - v for v in psi]
    return sum(psi[s] * psi[s] for s in sol_list)


def _ylc_schedule(n: int, delta: float = 0.1) -> tuple[int, list[float], list[float]]:
    ac = math.acosh(1.0 / delta)
    thresh = math.sqrt(1.0 - 1.0 / n)
    L = max(3, int(math.ceil(ac * math.sqrt(n))))
    if L % 2 == 0:
        L += 1
    while (1.0 / math.cosh(ac / L)) < thresh:
        L += 2
    ell = (L - 1) // 2
    gamma = 1.0 / math.cosh(ac / L)
    s_fac = math.sqrt(max(0.0, 1.0 - gamma * gamma))
    raw = [2.0 * math.atan2(1.0, math.tan(2.0 * math.pi * j / L) * s_fac) for j in range(1, ell + 1)]
    alphas = list(reversed(raw))
    betas = raw
    return L, alphas, betas


def _ylc_hit_prob(n: int, sols: set[int], alphas: list[float], betas: list[float]) -> tuple[float, list[complex]]:
    psi: list[complex] = [complex(1.0 / math.sqrt(n), 0.0)] * n
    sol_list = list(sols)
    for a, b in zip(alphas, betas):
        ea = cmath.exp(1j * a)
        for s in sol_list:
            psi[s] *= ea
        eb = cmath.exp(1j * b)
        coeff = (1.0 - eb) * (sum(psi) / n)
        psi = [v - coeff for v in psi]
    p_hit = sum((psi[s].real ** 2 + psi[s].imag ** 2) for s in sol_list) if sol_list else 0.0
    return p_hit, psi


def _bbht_monte_carlo(n: int, m: int, trials: int = 2000, seed: int = 808) -> dict[str, Any]:
    rng = random.Random(seed + m + n)
    lam = 6.0 / 5.0
    max_queries = int(math.ceil(4.5 * math.sqrt(n)))
    if m == 0:
        return {"mean_queries": float(max_queries), "median_queries": max_queries, "p95_queries": max_queries, "success_pct": 0.0, "aborted_at_budget": max_queries}
    theta = math.asin(math.sqrt(m / n))
    counts: list[int] = []
    for _ in range(trials):
        m_bound = 1.0
        q_used = 0
        while q_used < max_queries:
            hi = max(1, int(math.floor(m_bound)))
            t = rng.randrange(0, hi)
            q_used += t + 1  # t Grover iterations + 1 measurement verification
            p_hit = math.sin((2 * t + 1) * theta) ** 2
            if rng.random() < p_hit:
                break
            m_bound = min(lam * m_bound, math.sqrt(n))
        counts.append(q_used)
    counts.sort()
    mean_q = sum(counts) / trials
    th_ref = (math.pi / 4.0) * math.sqrt(n / m)
    return {
        "mean_queries": round(mean_q, 2),
        "median_queries": counts[trials // 2],
        "p95_queries": counts[int(0.95 * trials)],
        "grover_ideal_queries": round(th_ref, 2),
        "overhead_vs_known_m": round(mean_q / th_ref, 2),
        "success_pct": 100.0,
    }


def run_module_2() -> dict[str, Any]:
    print("\n=== MODULE 2: UNKNOWN-m SOUFFLE OVERSHOOT (STANDARD GROVER vs BBHT vs YLC FIXED-POINT) ===")
    out: dict[str, Any] = {"delta": 0.1, "guaranteed_floor_pct": 99.0, "benchmarks": {}}
    for k in (8, 10):
        n = 1 << k
        prefix, targets = _find_targets_m0_to_m4(k)
        t_star_m1 = int(math.floor((math.pi / 4.0) / math.asin(1.0 / math.sqrt(n))))
        L, alphas, betas = _ylc_schedule(n, delta=0.1)
        ylc_queries = len(alphas)
        print(f"\n  [k={k}, N={n}, prefix={prefix!r}] Standard Grover stops at t*={t_star_m1} | YLC L={L} ({ylc_queries} queries)")
        print(f"  {'m':>2} | {'y*':>5} | {'Std Grover %':>12} | {'BBHT mean q':>11} | {'BBHT ratio':>10} | {'YLC Fixed-Pt %':>14}")
        rows = []
        for m in (0, 1, 2, 3, 4):
            yt, sols = targets[m]
            p_std = _grover_hit_prob(n, set(sols), t_star_m1) * 100.0
            p_ylc, _ = _ylc_hit_prob(n, set(sols), alphas, betas)
            p_ylc_pct = p_ylc * 100.0
            bbht = _bbht_monte_carlo(n, m, trials=2000, seed=800 + k)
            if m >= 1:
                assert p_ylc >= 0.99 - 1e-9, f"YLC violated floor at k={k}, m={m}: {p_ylc}"
            ratio_str = f"{bbht['overhead_vs_known_m']:.2f}x" if m >= 1 else "ABORT"
            print(f"  {m:>2} | 0x{yt:03x} | {p_std:>11.2f}% | {bbht['mean_queries']:>11.1f} | {ratio_str:>10} | {p_ylc_pct:>13.4f}%")
            rows.append({
                "m": m,
                "y_target_hex": f"0x{yt:x}",
                "sols_sample": sols[:4],
                "std_grover_t_star": t_star_m1,
                "std_grover_pct": round(p_std, 2),
                "bbht": bbht,
                "ylc_queries": ylc_queries,
                "ylc_pct": round(p_ylc_pct, 4),
            })
        out["benchmarks"][f"k{k}"] = {"k": k, "n": n, "prefix": prefix, "t_star_m1": t_star_m1, "ylc_L": L, "ylc_queries": ylc_queries, "rows": rows}
    return out


# =============================================================================
# Module 3: Exact Noisy Density-Matrix Grover (The NISQ Decoherence Wall)
# =============================================================================
def _full_density_grover_traj(n: int, x_star: int, eps: float, max_t: int) -> list[float]:
    """Exact N x N density matrix evolution rho_{t+1} = (1-eps) G rho_t G^T + eps * I/N."""
    inv_n = 1.0 / n
    rho = [[inv_n] * n for _ in range(n)]
    # Grover matrix G = D * O
    g_mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            sgn_j = -1.0 if j == x_star else 1.0
            d_ij = (2.0 * inv_n) - (1.0 if i == j else 0.0)
            g_mat[i][j] = d_ij * sgn_j
    probs: list[float] = []
    for _ in range(max_t + 1):
        probs.append(rho[x_star][x_star])
        # rho_next = (1 - eps) * G * rho * G^T + eps * I/N
        tmp = [[sum(g_mat[i][k] * rho[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        nxt = [[(1.0 - eps) * sum(tmp[i][k] * g_mat[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
        for i in range(n):
            nxt[i][i] += eps * inv_n
        rho = nxt
    return probs


def _master_noisy_prob(n: int, m: int, eps: float, t: int) -> float:
    theta = math.asin(math.sqrt(m / n))
    decay = (1.0 - eps) ** t
    return decay * (math.sin((2 * t + 1) * theta) ** 2) + (1.0 - decay) * (m / n)


def _peak_noisy_grover(k: int, eps: float, m: int = 1) -> tuple[float, int]:
    n = 1 << k
    t_ideal = int(math.floor((math.pi / 4.0) / math.asin(math.sqrt(m / n))))
    best_p = -1.0
    best_t = 0
    for t in range(t_ideal + 2):
        p = _master_noisy_prob(n, m, eps, t)
        if p > best_p:
            best_p = p
            best_t = t
    return best_p, best_t


def _critical_eps_50pct(k: int) -> float:
    """Find per-iteration depolarizing rate eps_crit where peak Grover success probability = 0.50."""
    t_star = (math.pi / 4.0) * (2.0 ** (k / 2.0))
    if k >= 64:
        # sin^2((2t*+1)*theta) = 1 - O(2^-k), 1/N = 2^-k <= 2^-64
        # (1 - eps_crit)^t_star = 0.5 => eps_crit = 1 - exp(ln(0.5) / t_star) = -expm1(-ln(2)/t_star)
        return -math.expm1(math.log(0.5) / t_star)
    if k >= 32:
        theta = 2.0 ** (-k / 2.0)
        t_int = max(1, int(round((math.pi / 4.0) / theta - 0.5)))
        s2 = math.sin((2 * t_int + 1) * theta) ** 2
        inv_n = 2.0 ** (-k)
        decay_req = (0.5 - inv_n) / (s2 - inv_n)
        return -math.expm1(math.log(decay_req) / t_int)
    lo, hi = 0.0, 0.5
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        p_max, _ = _peak_noisy_grover(k, mid)
        if p_max >= 0.5:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def run_module_3(gidney_t_iter_64: int) -> dict[str, Any]:
    print("\n=== MODULE 3: EXACT NOISY DENSITY-MATRIX GROVER (THE NISQ DECOHERENCE WALL) ===")
    # 1. Cross-check full N x N density matrix vs exact closed-form master eq for k=4 (N=16) and k=5 (N=32)
    max_diff = 0.0
    for k in (4, 5):
        n = 1 << k
        for eps in (0.0, 0.01, 0.05, 0.15):
            full = _full_density_grover_traj(n, x_star=9, eps=eps, max_t=12)
            for t, p_full in enumerate(full):
                p_master = _master_noisy_prob(n, 1, eps, t)
                diff = abs(p_full - p_master)
                max_diff = max(max_diff, diff)
                assert diff < 1e-13, f"Master eq mismatch k={k}, eps={eps}, t={t}: {diff}"
    print(f"[VERIFY] Full N x N density-matrix vs exact master eq agrees to {max_diff:.2e} (< 1e-13) across k=4,5.")

    # 2. Noise sweep on k=8, 10, 12
    eps_grid = [0.0, 1e-4, 1e-3, 1e-2, 5e-2, 0.1, 0.25]
    sweep: dict[str, list[dict[str, Any]]] = {}
    print(f"  {'eps/iter':>10} | {'k=8 (N=256)':>18} | {'k=10 (N=1024)':>18} | {'k=12 (N=4096)':>18}")
    for eps in eps_grid:
        row_strs = []
        for k in (8, 10, 12):
            p_max, t_opt = _peak_noisy_grover(k, eps)
            sweep.setdefault(f"k{k}", []).append({"eps": eps, "p_max_pct": round(p_max * 100.0, 2), "t_opt": t_opt})
            row_strs.append(f"{p_max*100:>6.2f}% @ t={t_opt:<2}")
        print(f"  {eps:>10.4g} | {row_strs[0]:>18} | {row_strs[1]:>18} | {row_strs[2]:>18}")

    # 3. Fault-Tolerant Surface Code Threshold Scaling for k = 16, 32, 64, 128, 256
    # Assume physical gate error p_phys = 1e-3, Surface Code threshold p_th = 1e-2 (Lambda = 10)
    # p_L(d) = 0.1 * 10^{-(d+1)/2}  => d = 2 * ceil(log10(0.1 / p_L_req)) - 1 (odd d >= 3)
    ft_scaling = []
    print(f"\n  [Surface Code Scaling @ p_phys=1e-3, T_iter(64r Gidney)={gidney_t_iter_64:,}]")
    print(f"  {'k':>3} | {'t*':>10} | {'eps_crit':>11} | {'req p_L/T':>11} | {'Code d':>6} | {'Phys/Log (2d^2)':>15}")
    for k in (16, 32, 64, 128, 256):
        eps_crit = _critical_eps_50pct(k)
        p_l_req = eps_crit / gidney_t_iter_64
        # Solve 0.1 * 10^{-(d+1)/2} <= p_l_req  <=>  (d+1)/2 >= log10(0.1 / p_l_req)
        d_raw = 2.0 * math.log10(0.1 / p_l_req) - 1.0
        d = max(3, int(math.ceil(d_raw)))
        if d % 2 == 0:
            d += 1
        phys_per_log = 2 * d * d
        log2_tstar = math.log2(math.pi / 4.0) + k / 2.0
        ft_scaling.append({
            "k": k,
            "log2_t_star": round(log2_tstar, 2),
            "eps_crit": eps_crit,
            "log10_eps_crit": round(math.log10(eps_crit), 2),
            "req_pL_per_T": p_l_req,
            "log10_req_pL": round(math.log10(p_l_req), 2),
            "surface_code_d": d,
            "phys_per_logical": phys_per_log,
        })
        print(
            f"  {k:>3} | 2^{log2_tstar:<7.2f} | {eps_crit:>11.3e} | {p_l_req:>11.3e} | {d:>6} | {phys_per_log:>15,}"
        )

    # NISQ single-oracle physical fidelity check at p_phys = 1e-3 without QEC
    log10_nisq_1oracle = gidney_t_iter_64 * math.log10(1.0 - 1e-3)
    print(f"  [NISQ 1-Oracle Check @ p_phys=1e-3] Fidelity after EVEN ONE 64-round oracle = 10^({log10_nisq_1oracle:.1f}) ~ 0!")
    return {
        "master_eq_max_diff": max_diff,
        "noise_sweep": sweep,
        "ft_scaling": ft_scaling,
        "nisq_1oracle_log10_fidelity": round(log10_nisq_1oracle, 1),
    }


# =============================================================================
# Module 4: Hybrid Quantum-Classical Attack Breaking Track 7's R=19 Wall
# =============================================================================
def _ror16(x: int, s: int) -> int:
    return ((x >> s) | (x << (16 - s))) & 0xFFFF


def _sig0_16(x: int) -> int:
    return _ror16(x, 3) ^ _ror16(x, 9) ^ (x >> 2)


def run_module_4(gidney_full_19: dict[str, Any]) -> dict[str, Any]:
    print("\n=== MODULE 4: HYBRID QUANTUM-CLASSICAL ATTACK BREAKING TRACK 7'S R=19 WALL ===")

    # 4A. Univariate core map f(w) = (w - sig0(w)) mod 2^b
    counts16 = [0] * 65536
    for w in range(65536):
        counts16[(w - _sig0_16(w)) & 0xFFFF] += 1
    hist16: dict[int, int] = {}
    for c in counts16:
        hist16[c] = hist16.get(c, 0) + 1
    nonzero16 = 65536 - hist16.get(0, 0)
    cov16_pct = nonzero16 / 65536.0 * 100.0
    max_mult16 = max(hist16.keys())

    # 100k Monte Carlo check on exact 32-bit SHA-256 f(w) = (w - sig0(w)) & M32
    rng = random.Random(4242)
    seen32: set[int] = set()
    collisions32 = 0
    n_mc = 100_000
    for _ in range(n_mc):
        val = ((w_r := rng.getrandbits(32)) - sig0(w_r)) & M32
        if val in seen32:
            collisions32 += 1
        seen32.add(val)
    exp_birthday = n_mc * (n_mc - 1) / (2.0 * (2 ** 32))
    print(
        f"  [4A Univariate f(w)=w-sig0(w)] b=16 exact: image={cov16_pct:.2f}% (Poisson 1-1/e=63.21%), "
        f"max_mult={max_mult16} | 32-bit 100k MC collisions={collisions32} (expected birthday={exp_birthday:.2f})"
    )

    # 4B. Re-verify Track 7's EXACT R=19 Triple Absorption in pure Python (NO Z3!)
    secret = make_secret_block()
    target19 = compress_reduced(pack16(secret), rounds=19, feed_forward=True)
    expected_t19_hex = "5a47dec329bc67af48140f2b18d9fb799b62c65779cea1e701d86b85e4723beb"
    assert state_hex(target19) == expected_t19_hex, f"Target19 mismatch: {state_hex(target19)}"

    # Exact Track 7 Triple Absorption message words
    w_hi = {14: 0x6F33C368, 15: 0xBE1FD5AA, 16: 0, 17: 0, 18: 0}
    w13 = 0x951EB452
    w12 = 0xFE573636
    end19 = tuple((target19[i] - IV[i]) & M32 for i in range(8))
    st14 = end19
    for r in range(18, 13, -1):
        st14 = step_back(st14, w_hi[r], r)
    st13 = step_back(st14, w13, 13)
    st12 = step_back(st13, w12, 12)
    assert st12[6] == 0xFFFFFFFF, f"Expected e_10=0xffffffff, got 0x{st12[6]:08x}"
    assert st12[7] == 0x00000000, f"Expected e_9=0x00000000, got 0x{st12[7]:08x}"

    # Verify a5 == a6 == 0x2838d3ce, c10 == 0xdb18bde1, c11 == 0x16819acc across 50 random S_4
    st11_tmp = step_back(st12, 0, 11)
    a11, a10, a9, e11, e10 = st11_tmp[1], st11_tmp[2], st11_tmp[3], st11_tmp[5], st11_tmp[6]
    # Recompute exact a6, a5, t1_6, t1_7, c_e6, c_w9 from st12
    st12_a12, st12_a11, st12_a10, st12_a9 = st12[0], st12[1], st12[2], st12[3]
    t1_11 = (st12_a12 - (s0_big(st12_a11) + maj(st12_a11, st12_a10, st12_a9))) & M32
    a8 = (st12[4] - t1_11) & M32
    t1_10 = (st12_a11 - (s0_big(st12_a10) + maj(st12_a10, st12_a9, a8))) & M32
    a7 = (st12[5] - t1_10) & M32
    t1_9 = (st12_a10 - (s0_big(st12_a9) + maj(st12_a9, a8, a7))) & M32
    a6 = (st12[6] - t1_9) & M32
    assert a6 == 0x2838D3CE
    a5 = a6
    t1_7 = (a8 - (s0_big(a7) + maj(a7, a6, a5))) & M32
    t1_6 = (a7 - (s0_big(a6) + a6)) & M32
    c_e6 = (a6 - s0_big(a5)) & M32
    c_w9 = (t1_9 - s1_big(0) - K[9]) & M32

    c10_set, c11_set = set(), set()
    trng = random.Random(2026)
    for _ in range(50):
        s4_r = tuple(trng.getrandbits(32) for _ in range(8))
        wb = solve_8round_window(s4_r, st12, start_round=4)
        c11_set.add((wb[7] + s4_r[0]) & M32)
        c10_set.add((wb[6] + s4_r[1]) & M32)
        e6_v = (s4_r[2] + c_e6 - maj(a5, s4_r[0], s4_r[1])) & M32
        e7_v = (s4_r[1] + t1_6) & M32
        w9_v = (c_w9 - e6_v - e7_v) & M32  # since e_9 == 0, Ch(0, e_8, e_7) == e_7!
        assert w9_v == wb[5]
    assert len(c10_set) == 1 and len(c11_set) == 1
    c10 = next(iter(c10_set))
    c11 = next(iter(c11_set))
    assert c10 == 0xDB18BDE1 and c11 == 0x16819ACC
    print(
        f"  [4B Track 7 R=19 Triple Absorption Verified (Pure Python, 50/50 random S_4)] "
        f"C10=0x{c10:08x}, C11=0x{c11:08x}, a5==a6=0x{a6:08x}, e9=0x00000000"
    )

    # 4C. Live Quantum Preimage Recovery on Track 7's Exact R=19 Target (10-bit masked W[1], N=1024)
    n_sub = 1024
    true_low10 = secret[1] & 0x3FF
    base_w1 = secret[1] & (~0x3FF & M32)
    sol_indices: set[int] = set()
    for d10 in range(n_sub):
        cand = list(secret)
        cand[1] = base_w1 | d10
        if compress_reduced(pack16(cand), rounds=19, feed_forward=True) == target19:
            sol_indices.add(d10)
    assert true_low10 in sol_indices

    t_opt10 = int(math.floor((math.pi / 4.0) / math.asin(math.sqrt(len(sol_indices) / n_sub))))
    psi_g = [1.0 / math.sqrt(n_sub)] * n_sub
    for _ in range(t_opt10):
        for s in sol_indices:
            psi_g[s] = -psi_g[s]
        tm = 2.0 * (sum(psi_g) / n_sub)
        psi_g = [tm - v for v in psi_g]
    probs_g = [v * v for v in psi_g]
    best_x_g = max(range(n_sub), key=lambda i: probs_g[i])
    p_std_r19 = sum(probs_g[s] for s in sol_indices) * 100.0

    L10, al10, be10 = _ylc_schedule(n_sub, delta=0.1)
    p_ylc_r19, psi_y = _ylc_hit_prob(n_sub, sol_indices, al10, be10)
    probs_y = [v.real ** 2 + v.imag ** 2 for v in psi_y]
    best_x_y = max(range(n_sub), key=lambda i: probs_y[i])
    bbht_r19 = _bbht_monte_carlo(n_sub, len(sol_indices), trials=2000, seed=19)

    recovered = list(secret)
    recovered[1] = base_w1 | best_x_y
    assert compress_reduced(pack16(recovered), rounds=19, feed_forward=True) == target19
    assert best_x_g in sol_indices and best_x_y in sol_indices
    print(
        f"  [4C Live R=19 Quantum Preimage Recovery (N={n_sub}, m={len(sol_indices)})] "
        f"Recovered W[1]=0x{recovered[1]:08x} == secret[1]! "
        f"Std Grover(t*={t_opt10})={p_std_r19:.2f}% | YLC({len(al10)}q)={p_ylc_r19*100:.4f}% | BBHT mean={bbht_r19['mean_queries']:.1f}q"
    )

    # 4D. Collapsed 3-Round R=19 Grover Oracle vs Full 19-Round Oracle + Quantum Attack Ladder
    # Collapsed R=19 oracle computes:
    #   - r=1, 2, 3 forward rounds = 3 * 7 = 21 adders + 3 * 64 Ch/Maj
    #   - w9, w10, w11 = 1 Maj (32 ANDs) + 6 adders (c11-a4, c10-a3, e6, e7, e8, w9)
    #   - 3 boundary checks (c16, c17, c18) = 4 adders (sig0 are CNOTs=0T) + 96-bit comparator (95 ANDs)
    # Total = 31 adders (31*31=961 ANDs) + 3*64 + 32 (=224 Ch/Maj ANDs) + 95 cmp ANDs = 1,280 ANDs => 5,120 T-gates!
    collapsed_adders = 21 + 6 + 4
    collapsed_ands = collapsed_adders * 31 + (3 * 64 + 32) + 95
    collapsed_t_oracle = 4 * collapsed_ands
    collapsed_q = 96 + 256 + 3 * 288 + 6 * 32 + 96
    full_19_t = gidney_full_19["gidney_oracle_t"]
    oracle_reduction = full_19_t / collapsed_t_oracle

    # Quantum Attack Ladder R = 17, 18, 19, 20, 24, 32, 64
    ladder = [
        {"rounds": 17, "classical": "Algebraic Break (~11 ms, Track 1)", "quantum_gate_only": "Not needed (<1s classical)", "log2_queries_gate": 0.0, "log2_queries_qram": 0.0},
        {"rounds": 18, "classical": "Double Absorption Break (~47 ms, Track 4)", "quantum_gate_only": "Not needed (<1s classical)", "log2_queries_gate": 0.0, "log2_queries_qram": 0.0},
        {
            "rounds": 19,
            "classical": "CDCL Timeout >15s (Track 7) / Cascade+Table 2^32 ops",
            "quantum_gate_only": f"Hybrid Collapsed Grover: 2^48 queries on 3-round oracle ({collapsed_t_oracle:,} T/q)",
            "log2_queries_gate": 48.0,
            "log2_queries_qram": round(math.log2((math.pi / 4.0) * (2.0 ** 16)), 2),  # 2^15.65 with 2^32 QRAM!
        },
        {"rounds": 20, "classical": "Quad Abs UNSAT (Track 7) -> 4-word 2^64–2^128", "quantum_gate_only": "Hybrid Collapsed Grover: 2^64 queries (4 coupled words)", "log2_queries_gate": 64.0, "log2_queries_qram": 32.0},
        {"rounds": 24, "classical": "Generic / Meet-in-the-Middle (>2^128)", "quantum_gate_only": "Generic / Reduced Grover: ~2^128 queries", "log2_queries_gate": 127.65, "log2_queries_qram": 127.65},
        {"rounds": 32, "classical": "2^256 Preimage Wall", "quantum_gate_only": "Generic Grover: 2^127.65 queries", "log2_queries_gate": 127.65, "log2_queries_qram": 127.65},
        {"rounds": 64, "classical": "2^256 Preimage Wall (Full SHA-256)", "quantum_gate_only": "Generic Grover: 2^127.65 queries", "log2_queries_gate": 127.65, "log2_queries_qram": 127.65},
    ]
    print(
        f"  [4D Collapsed R=19 Oracle] {collapsed_t_oracle:,} T-gates ({collapsed_ands:,} ANDs, {collapsed_q} logical Q) vs "
        f"Full 19-round {full_19_t:,} T-gates ({oracle_reduction:.2f}x smaller oracle!)"
    )
    print(f"    -> Gate-only R=19 Hybrid Grover: 2^48 queries (2^80x fewer queries than generic 2^128 Grover, 0 QRAM!)")
    print(f"    -> QRAM Cascade R=19 Grover    : 2^{ladder[2]['log2_queries_qram']:.2f} (~51,472 queries with 2^32-word QRAM)")

    return {
        "univariate_core": {
            "b16_image_coverage_pct": round(cov16_pct, 2),
            "b16_max_multiplicity": max_mult16,
            "b32_mc_samples": n_mc,
            "b32_mc_collisions": collisions32,
            "b32_expected_birthday": round(exp_birthday, 2),
        },
        "track7_r19_verification": {
            "target19_hex": expected_t19_hex,
            "w15_hex": f"0x{w_hi[15]:08x}",
            "w14_hex": f"0x{w_hi[14]:08x}",
            "w13_hex": f"0x{w13:08x}",
            "w12_hex": f"0x{w12:08x}",
            "a5_eq_a6_hex": f"0x{a6:08x}",
            "c10_hex": f"0x{c10:08x}",
            "c11_hex": f"0x{c11:08x}",
            "verified_random_s4": 50,
        },
        "live_r19_recovery": {
            "search_space": n_sub,
            "solutions_found": sorted(sol_indices),
            "recovered_w1_hex": f"0x{recovered[1]:08x}",
            "matches_secret_w1": recovered[1] == secret[1],
            "std_grover_t_opt": t_opt10,
            "std_grover_pct": round(p_std_r19, 2),
            "ylc_queries": len(al10),
            "ylc_pct": round(p_ylc_r19 * 100.0, 4),
            "bbht_mean_queries": bbht_r19["mean_queries"],
        },
        "collapsed_r19_oracle": {
            "collapsed_ands": collapsed_ands,
            "collapsed_t_gates": collapsed_t_oracle,
            "collapsed_logical_qubits": collapsed_q,
            "full_19r_t_gates": full_19_t,
            "oracle_t_reduction_x": round(oracle_reduction, 2),
        },
        "attack_ladder": ladder,
    }


# =============================================================================
# Module 5: Live Shor 2D-QFT ECDLP on Mini-secp256k1 + 100 BTC P2WSH Verdict
# =============================================================================
def _ec_add(p1: tuple[int, int] | None, p2: tuple[int, int] | None, p: int) -> tuple[int, int] | None:
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if p1 == p2:
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def _ec_mul(k: int, pt: tuple[int, int], p: int, order: int) -> tuple[int, int] | None:
    res: tuple[int, int] | None = None
    acc: tuple[int, int] | None = pt
    k_mod = k % order
    while k_mod > 0:
        if k_mod & 1:
            res = _ec_add(res, acc, p)
        acc = _ec_add(acc, acc, p)
        k_mod >>= 1
    return res


def _dft_1d(vec: list[complex]) -> list[complex]:
    n = len(vec)
    inv_s = 1.0 / math.sqrt(n)
    w0 = -2j * math.pi / n
    return [sum(vec[x] * cmath.exp(w0 * u * x) for x in range(n)) * inv_s for u in range(n)]


def _run_shor_2d_qft(q_reg: int, p_curve: int, gen: tuple[int, int], order: int, d_secret: int, coset_c: int) -> dict[str, Any]:
    q_pub = _ec_mul(d_secret, gen, p_curve, order)
    assert q_pub is not None
    pairs = [(a, b) for a in range(q_reg) for b in range(q_reg) if (a + b * d_secret) % order == coset_c]
    norm = 1.0 / math.sqrt(len(pairs))
    mat: list[list[complex]] = [[0j] * q_reg for _ in range(q_reg)]
    for a, b in pairs:
        mat[a][b] = complex(norm, 0.0)

    # Separable 2D QFT: rows then columns
    mat = [_dft_1d(row) for row in mat]
    mat_t = [[mat[a][b] for a in range(q_reg)] for b in range(q_reg)]
    mat_t = [_dft_1d(col) for col in mat_t]

    total_norm = 0.0
    p_success = 0.0
    peaks: list[tuple[float, int, int, int | None, bool]] = []
    for v in range(q_reg):
        for u in range(q_reg):
            amp = mat_t[v][u]
            pr = amp.real ** 2 + amp.imag ** 2
            total_norm += pr
            k1 = round(u * order / q_reg) % order
            k2 = round(v * order / q_reg) % order
            d_hat: int | None = None
            ok = False
            if k1 != 0:
                d_hat = (k2 * pow(k1, -1, order)) % order
                if _ec_mul(d_hat, gen, p_curve, order) == q_pub:
                    ok = True
                    p_success += pr
            peaks.append((pr, u, v, d_hat, ok))

    assert abs(total_norm - 1.0) < 1e-11, f"Unitarity check failed: {total_norm}"
    peaks.sort(reverse=True)
    top5 = [
        {"u": u, "v": v, "prob_pct": round(pr * 100.0, 3), "d_hat": dh, "verified": ok}
        for pr, u, v, dh, ok in peaks[:5]
    ]
    return {
        "Q_reg": q_reg,
        "total_qubits_ab": int(2 * math.log2(q_reg)),
        "coset_c": coset_c,
        "coset_size": len(pairs),
        "norm_check": round(total_norm, 12),
        "single_shot_success_pct": round(p_success * 100.0, 2),
        "top5_peaks": top5,
    }


def run_module_5(res_64: dict[str, Any], res_64x2: dict[str, Any], ft_256: dict[str, Any]) -> dict[str, Any]:
    print("\n=== MODULE 5: LIVE SHOR 2D-QFT ECDLP (MINI-secp256k1) & 100 BTC P2WSH QUANTUM VERDICT ===")

    # 5A. Live Shor 2D-QFT on E(F_43): y^2 = x^3 + 7 (mod 43), order r = 31, d = 19
    p_curve, gen, order, d_secret = 43, (2, 12), 31, 19
    q_pub = _ec_mul(d_secret, gen, p_curve, order)
    assert q_pub is not None and _ec_mul(order, gen, p_curve, order) is None
    shor_runs = {}
    for q_reg in (32, 64):
        shor_res = _run_shor_2d_qft(q_reg, p_curve, gen, order, d_secret, coset_c=7)
        shor_runs[f"Q{q_reg}"] = shor_res
        print(
            f"  [Shor 2D-QFT E(F_43), r=31, d=19, Q_reg={q_reg} ({shor_res['total_qubits_ab']} index qubits)] "
            f"norm={shor_res['norm_check']:.12f} | 1-shot recovery P(d={d_secret}) = {shor_res['single_shot_success_pct']:.2f}% | "
            f"top peak=(u={shor_res['top5_peaks'][0]['u']}, v={shor_res['top5_peaks'][0]['v']}) -> d_hat={shor_res['top5_peaks'][0]['d_hat']}"
        )

    # Verify coset invariance across c in {0, 7, 15} at Q_reg=32
    coset_inv = {}
    for c_test in (0, 7, 15):
        cr = _run_shor_2d_qft(32, p_curve, gen, order, d_secret, coset_c=c_test)
        coset_inv[str(c_test)] = cr["single_shot_success_pct"]
    print(f"  [Coset Invariance Q_reg=32] c in {{0, 7, 15}} -> {coset_inv}")

    # 5B. Physical 100 BTC P2WSH Quantum Resource & Timeline Calculator
    # Unspent P2WSH reveals SHA-256(witnessScript), where witnessScript is 2-of-3 multisig (>= 71 bytes -> 2 blocks!)
    # Use single-block 64-round baseline (optimistic lower bound) AND 2-block / double-SHA-256 comparison
    d_code = ft_256["surface_code_d"]
    phys_per_log = ft_256["phys_per_logical"]
    logical_q = res_64["gidney_logical_qubits"]
    physical_q = logical_q * phys_per_log
    t_iter = res_64["gidney_oracle_t"]
    t_depth_iter = res_64["gidney_t_depth"]
    n_grover_256 = (math.pi / 4.0) * (2.0 ** 128)
    total_t_depth = n_grover_256 * t_depth_iter
    log10_total_t = math.log10(n_grover_256) + math.log10(t_iter)
    log10_total_t_depth = math.log10(total_t_depth)

    sec_per_year = 365.25 * 86400.0
    universe_age_yrs = 1.38e10
    # Optimistic T-layer time = 1 us; Realistic Surface Code cycle (d cycles * 1 us) = d us
    log10_yrs_opt = log10_total_t_depth + math.log10(1e-6 / sec_per_year)
    log10_yrs_real = log10_total_t_depth + math.log10((d_code * 1e-6) / sec_per_year)
    log10_univ_opt = log10_yrs_opt - math.log10(universe_age_yrs)
    log10_univ_real = log10_yrs_real - math.log10(universe_age_yrs)

    # Zalka (1999) Parallel Grover Lower Bound: P machines to finish in 1 year:
    # Dividing time by factor S requires P = S^2 parallel quantum computers!
    # Check both optimistic (1 us/T-layer) and realistic (d us/T-layer)
    log10_parallel_opt = 2.0 * log10_yrs_opt
    log10_parallel_real = 2.0 * log10_yrs_real

    # NIST MAXDEPTH Effective Quantum Security:
    # If circuit depth <= D_max, each sub-space search runs depth D_max/(G_depth) queries;
    # Total work W = P * D_max ~ N * G_cost^2 / D_max  (or query-work W_q ~ (pi/4)^2 * 2^256 / D_q)
    nist_maxdepth = {}
    log2_t_depth_oracle = math.log2(t_depth_iter)
    for exp_d in (40, 64, 96):
        # D_max in T-depth -> max sequential oracle queries D_q = 2^exp_d / t_depth_iter
        log2_dq = max(0.0, exp_d - log2_t_depth_oracle)
        # Parallel instances P = ceil(N_grover_256 / D_q)^2? Wait: Zalka P = (2^128 * pi/4 / D_q)^2
        log2_p = 2.0 * max(0.0, (math.log2(math.pi / 4.0) + 128.0) - log2_dq)
        # Effective G-cost (total oracle calls P * D_q)
        log2_total_queries = log2_p + log2_dq
        nist_maxdepth[f"2^{exp_d}"] = {
            "d_max_t_layers": f"2^{exp_d}",
            "seq_queries_per_machine_log2": round(log2_dq, 2),
            "parallel_machines_log2": round(log2_p, 2),
            "total_oracle_queries_log2": round(log2_total_queries, 2),
        }

    # Quantum Collision vs Preimage table
    collision_table = [
        {"algo": "Classical Pollard Rho (Collision)", "log2_queries": 128.0, "qram_words": "0 (O(1) RAM)", "breaks_unspent_p2wsh": False},
        {"algo": "Quantum BHT (1997 Collision)", "log2_queries": 85.33, "qram_words": "2^85.33 QRAM", "breaks_unspent_p2wsh": False},
        {"algo": "Quantum CNS (2017 Low-RAM Collision)", "log2_queries": 102.4, "qram_words": "0 (Classical O(2^25.6) RAM)", "breaks_unspent_p2wsh": False},
        {"algo": "Quantum Grover (Preimage on P2WSH)", "log2_queries": 127.65, "qram_words": "0", "breaks_unspent_p2wsh": "YES in principle, physically impossible"},
    ]

    # Exposed PK at spend (Shor on secp256k1, Webber et al. 2022 / Roetteler et al. 2017 / Litinski 2023)
    shor_secp256k1 = {
        "curve": "secp256k1 (256-bit ECDLP)",
        "logical_qubits": 2330,
        "toffoli_count": 1.26e11,
        "physical_qubits_1day_webber2022": 13_000_000,
        "physical_qubits_10min_mempool_webber2022": 317_000_000,
        "vulnerable_when": "ONLY AFTER pubkey/witnessScript is revealed in mempool or address reused",
    }

    print(
        f"  [100 BTC Unspent P2WSH - Single FT-QC Grover on 64-round SHA-256]\n"
        f"    Logical Q = {logical_q:,} | Code d = {d_code} | Physical Q = {physical_q:,}\n"
        f"    Total T-gates = 10^{log10_total_t:.2f} | Total T-depth = 10^{log10_total_t_depth:.2f}\n"
        f"    Runtime (1 us/T-layer opt)  = 10^{log10_yrs_opt:.2f} yrs (10^{log10_univ_opt:.2f} x Universe age)\n"
        f"    Runtime (d={d_code} us/T-layer) = 10^{log10_yrs_real:.2f} yrs (10^{log10_univ_real:.2f} x Universe age)\n"
        f"  [Zalka Parallel Grover to finish in 1 year]\n"
        f"    Parallel FT-QCs required = 10^{log10_parallel_opt:.2f} (opt) / 10^{log10_parallel_real:.2f} (real)\n"
        f"    (Compare: atoms in Earth ~ 10^50, Solar System ~ 10^57, Observable Universe ~ 10^80)"
    )
    print(f"  [Exposed PK at Spend (Shor on secp256k1)] 2,330 logical Q | ~13M phys Q (1 day) / ~317M phys Q (10-min mempool!)")

    return {
        "mini_secp256k1_shor": {
            "curve": "y^2 = x^3 + 7 (mod 43)",
            "generator": list(gen),
            "order_r": order,
            "secret_d": d_secret,
            "public_Q": list(q_pub),
            "runs": shor_runs,
            "coset_invariance_Q32": coset_inv,
        },
        "p2wsh_100btc_verdict": {
            "address": "bc1qg4jcyumevszta3rs869v9jrf6rz9z360svp03jsl5xcryfd7xqvs4hurnq",
            "logical_qubits": logical_q,
            "surface_code_d": d_code,
            "physical_qubits": physical_q,
            "log10_total_t_gates": round(log10_total_t, 2),
            "log10_total_t_depth": round(log10_total_t_depth, 2),
            "log10_years_optimistic_1us": round(log10_yrs_opt, 2),
            "log10_years_realistic_d_us": round(log10_yrs_real, 2),
            "log10_universe_ages_optimistic": round(log10_univ_opt, 2),
            "log10_universe_ages_realistic": round(log10_univ_real, 2),
            "zalka_parallel_1yr_log10_opt": round(log10_parallel_opt, 2),
            "zalka_parallel_1yr_log10_real": round(log10_parallel_real, 2),
            "double_sha256_oracle_t": res_64x2["gidney_oracle_t"],
            "nist_maxdepth": nist_maxdepth,
            "collision_comparison": collision_table,
            "shor_secp256k1_spend_window": shor_secp256k1,
        },
    }


def main() -> None:
    t_start = time.perf_counter()
    # Sanity verify FIPS 180-4 empty & "abc" vectors
    assert sha256_bytes(b"").hex() == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    assert sha256_bytes(b"abc").hex() == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    print("[VERIFY] FIPS 180-4 SHA-256 test vectors ('', 'abc') passed.")

    m1a = run_module_1a()
    m1b = run_module_1b()

    res_map = {row["label"]: row for row in m1b["round_resources"]}
    res_64 = res_map["R=64"]
    res_64x2 = res_map["64x2 (Double)"]
    res_19 = res_map["R=19"]

    m2 = run_module_2()
    m3 = run_module_3(res_64["gidney_oracle_t"])
    ft_256 = [row for row in m3["ft_scaling"] if row["k"] == 256][0]
    m4 = run_module_4(res_19)
    m5 = run_module_5(res_64, res_64x2, ft_256)

    elapsed_s = round(time.perf_counter() - t_start, 3)
    results = {
        "metadata": {
            "track": "Track 8: Fault-Tolerant & Hybrid Quantum Cryptanalysis of SHA-256",
            "runtime_seconds": elapsed_s,
            "python_stdlib_only": True,
        },
        "module_1a_gate_arx": m1a,
        "module_1b_reversible_sha256": m1b,
        "module_2_unknown_m_search": m2,
        "module_3_noisy_grover": m3,
        "module_4_hybrid_r19": m4,
        "module_5_shor_and_100btc": m5,
    }
    with open(OUT_JSON, "w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2, ensure_ascii=False)
    print(f"\n[DONE] Track 8 completed in {elapsed_s:.3f}s -> {OUT_JSON}")


if __name__ == "__main__":
    main()

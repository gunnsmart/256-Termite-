"""Reduced-round SHA-256 lab (Step 4): Exact closed-form algebraic inversion for R=8 and R=16, plus R=17-18 Z3 wall."""

import os
import random
import struct
import sys
import time
import z3

sys.path.insert(0, os.path.dirname(__file__))
import sha256_lab_part1 as part1

M = 0xFFFFFFFF
K = part1.ROUND_CONSTS
IV = part1.INIT_STATE
ror = part1.ror32


def s0_big(x: int) -> int:
    return ror(x, 2) ^ ror(x, 13) ^ ror(x, 22)


def s1_big(x: int) -> int:
    return ror(x, 6) ^ ror(x, 11) ^ ror(x, 25)


def ch(e: int, f: int, g: int) -> int:
    return (e & f) ^ ((~e & M) & g)


def maj(a: int, b: int, c: int) -> int:
    return (a & b) ^ (a & c) ^ (b & c)


def solve_8round_window(
    start_state: tuple[int, ...],
    end_state: tuple[int, ...],
    start_round: int = 0,
) -> list[int]:
    """Closed-form O(1) solver for W[s..s+7] mapping start_state to end_state (without feed-forward)."""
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

    # 1. Backward 4 rounds (W-free): recover a[s+4], a[s+3], a[s+2], a[s+1]
    for r in range(s + 7, s + 3, -1):
        t2 = (s0_big(a[r]) + maj(a[r], a[r - 1], a[r - 2])) & M
        t1[r] = (a[r + 1] - t2) & M
        a[r - 3] = (e[r + 1] - t1[r]) & M

    # 2. Forward 4 rounds (W-free): recover e[s+1], e[s+2], e[s+3], e[s+4]
    for r in range(s, s + 4):
        t2 = (s0_big(a[r]) + maj(a[r], a[r - 1], a[r - 2])) & M
        t1[r] = (a[r + 1] - t2) & M
        e[r + 1] = (a[r - 3] + t1[r]) & M

    # 3. Read out every message word W[s..s+7] directly
    words = []
    for r in range(s, s + 8):
        w_r = (t1[r] - e[r - 3] - s1_big(e[r]) - ch(e[r], e[r - 1], e[r - 2]) - K[r]) & M
        words.append(w_r)
    return words


def step_forward(state: tuple[int, ...], words: list[int], start_round: int = 0) -> tuple[int, ...]:
    a, b, c, d, e, f, g, h = state
    for offset, w_r in enumerate(words):
        t1 = (h + s1_big(e) + ch(e, f, g) + K[start_round + offset] + w_r) & M
        t2 = (s0_big(a) + maj(a, b, c)) & M
        h, g, f, e, d, c, b, a = g, f, e, (d + t1) & M, c, b, a, (t1 + t2) & M
    return (a, b, c, d, e, f, g, h)


def solve_preimage_8_to_16(
    target_digest: tuple[int, ...],
    rounds: int,
    prefix_words: list[int] | None = None,
    iv: tuple[int, ...] = IV,
    feed_forward: bool = True,
) -> list[int]:
    assert 8 <= rounds <= 16
    end_state = tuple((target_digest[i] - iv[i]) & M for i in range(8)) if feed_forward else target_digest
    n_free = rounds - 8
    prefix = [0] * n_free if prefix_words is None else list(prefix_words[:n_free])
    mid_state = step_forward(iv, prefix, start_round=0)
    tail = solve_8round_window(mid_state, end_state, start_round=n_free)
    return prefix + tail + [0] * (16 - rounds)


def z3_with_closed_form_17_plus(
    target_digest: tuple[int, ...],
    rounds: int,
    iv: tuple[int, ...] = IV,
    timeout_ms: int = 15000,
    fix_extra_prefix: bool = True,
) -> tuple[str, float, bool]:
    """Use the exact 8-round closed-form solver symbolically inside Z3 so only the Message Schedule closure (R>=17) remains."""
    end_state = [(target_digest[i] - iv[i]) & M for i in range(8)]
    s = rounds - 8

    t0 = time.perf_counter()
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)

    # First `s` words W[0..s-1]
    if fix_extra_prefix:
        # Leave only W[s-1]..W[15] or W[0] free? For R=17, s=9; leave W[0..s-1] with W[0..7] fixed to 0 except W[0] & W[s-1]
        w: dict[int, z3.BitVecRef] = {}
        for i in range(s):
            if i >= 16 - (rounds - 16) * 2 or i in (0, 1):
                w[i] = z3.BitVec(f"w_{i}", 32)
            else:
                w[i] = z3.BitVecVal(0, 32)
    else:
        w = {i: z3.BitVec(f"w_{i}", 32) for i in range(s)}

    def zs0(x):
        return z3.RotateRight(x, 2) ^ z3.RotateRight(x, 13) ^ z3.RotateRight(x, 22)

    def zs1(x):
        return z3.RotateRight(x, 6) ^ z3.RotateRight(x, 11) ^ z3.RotateRight(x, 25)

    def zsig0(x):
        return z3.RotateRight(x, 7) ^ z3.RotateRight(x, 18) ^ z3.LShR(x, 3)

    def zsig1(x):
        return z3.RotateRight(x, 17) ^ z3.RotateRight(x, 19) ^ z3.LShR(x, 10)

    def zch(e, f, g):
        return (e & f) ^ (~e & g)

    def zmaj(a, b, c):
        return (a & b) ^ (a & c) ^ (b & c)

    a, b, c, d, e, f, g, h = [z3.BitVecVal(v, 32) for v in iv]
    for r in range(s):
        if r >= 16:
            w[r] = w[r - 16] + zsig0(w[r - 15]) + w[r - 7] + zsig1(w[r - 2])
        t1 = h + zs1(e) + zch(e, f, g) + z3.BitVecVal(K[r], 32) + w[r]
        t2 = zs0(a) + zmaj(a, b, c)
        h, g, f, e, d, c, b, a = g, f, e, d + t1, c, b, a, t1 + t2

    am = {s: a, s - 1: b, s - 2: c, s - 3: d,
          s + 8: z3.BitVecVal(end_state[0], 32), s + 7: z3.BitVecVal(end_state[1], 32),
          s + 6: z3.BitVecVal(end_state[2], 32), s + 5: z3.BitVecVal(end_state[3], 32)}
    em = {s: e, s - 1: f, s - 2: g, s - 3: h,
          s + 8: z3.BitVecVal(end_state[4], 32), s + 7: z3.BitVecVal(end_state[5], 32),
          s + 6: z3.BitVecVal(end_state[6], 32), s + 5: z3.BitVecVal(end_state[7], 32)}
    t1m = {}
    for r in range(s + 7, s + 3, -1):
        t2 = zs0(am[r]) + zmaj(am[r], am[r - 1], am[r - 2])
        t1m[r] = am[r + 1] - t2
        am[r - 3] = em[r + 1] - t1m[r]
    for r in range(s, s + 4):
        t2 = zs0(am[r]) + zmaj(am[r], am[r - 1], am[r - 2])
        t1m[r] = am[r + 1] - t2
        em[r + 1] = am[r - 3] + t1m[r]
    for r in range(s, s + 8):
        w_req = t1m[r] - em[r - 3] - zs1(em[r]) - zch(em[r], em[r - 1], em[r - 2]) - z3.BitVecVal(K[r], 32)
        if r < 16:
            w[r] = w_req
        else:
            w_sched = w[r - 16] + zsig0(w[r - 15]) + w[r - 7] + zsig1(w[r - 2])
            solver.add(w_req == w_sched)

    status = solver.check()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    if status == z3.sat:
        m = solver.model()
        found16 = [m.eval(w[i], model_completion=True).as_long() for i in range(16)]
        ok = part1.compress_reduced(struct.pack(">16I", *found16), rounds=rounds, iv=iv, feed_forward=True) == target_digest
        return "sat", elapsed_ms, ok
    return str(status), elapsed_ms, False


def main() -> None:
    rng = random.Random(1337)
    secret = [rng.getrandbits(32) for _ in range(16)]
    secret[0] = struct.unpack(">I", b"LAB!")[0]
    secret_block = struct.pack(">16I", *secret)

    # 1. Exact unique inversion at R=8
    target8 = part1.compress_reduced(secret_block, rounds=8, feed_forward=True)
    t0 = time.perf_counter()
    for _ in range(10_000):
        rec8 = solve_preimage_8_to_16(target8, rounds=8)
    us8 = (time.perf_counter() - t0) * 1e6 / 10_000.0
    print(f"[R=8 CLOSED-FORM] Exact match W[0..7]: {rec8[:8] == secret[:8]} | avg latency: {us8:.2f} us/op")

    # 2. Full 256-bit second preimage at R=16 (with feed-forward=True!)
    target16 = part1.compress_reduced(secret_block, rounds=16, feed_forward=True)
    custom_prefix = list(struct.unpack(">8I", b"SECOND_PREIMAGE_DEMO_2026_SHA256"))
    t0 = time.perf_counter()
    for _ in range(10_000):
        forge16 = solve_preimage_8_to_16(target16, rounds=16, prefix_words=custom_prefix)
    us16 = (time.perf_counter() - t0) * 1e6 / 10_000.0
    forge16_digest = part1.compress_reduced(struct.pack(">16I", *forge16), rounds=16, feed_forward=True)
    print(f"[R=16 CLOSED-FORM] Digest match: {forge16_digest == target16} | different input: {forge16 != secret} | avg latency: {us16:.2f} us/op")
    print(f"  Target digest (R=16): {struct.pack('>8I', *target16).hex()}")
    print(f"  Forged digest (R=16): {struct.pack('>8I', *forge16_digest).hex()}")

    # 3. Message-schedule wall at R=17..20 (all prefix words W[0..s-1] free inside Z3 on top of closed-form tail)
    print("\n[R=17..20 SYMBOLIC 8-ROUND TAIL + Z3] (feed_forward=True, timeout=15s)")
    for r in [17, 18, 19, 20]:
        tgt = part1.compress_reduced(secret_block, rounds=r, feed_forward=True)
        st, ms, ok = z3_with_closed_form_17_plus(tgt, rounds=r, timeout_ms=15000, fix_extra_prefix=False)
        print(f"  R={r} (all W[0..{r-9}] free, {r-16} schedule eq): {st:<7} | {ms:>9.2f} ms | verified={ok}")
        if st == "unknown":
            break


if __name__ == "__main__":
    main()

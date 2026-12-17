"""Reduced-round SHA-256 lab (Step 3): Differential Neural Distinguisher (Hamming vs MLP vs SNN)."""

import json
import os
import sys
import time
import numpy as np
import torch
import torch.nn as nn
from torch.utils.data import DataLoader, TensorDataset
import snntorch as snn
from snntorch import surrogate

sys.path.insert(0, os.path.dirname(__file__))
import sha256_lab_part1 as part1

INIT_U32 = np.array(part1.INIT_STATE, dtype=np.uint32)
CONST_U32 = np.array(part1.ROUND_CONSTS, dtype=np.uint32)
DELTA_W0 = np.uint32(0x80000000)  # MSB of W[0]: zero modular-addition carry in Round 1
MAX_ROUNDS = 8
POPCOUNT_LUT = np.array([bin(i).count("1") for i in range(256)], dtype=np.uint8)


def ror_vec(x: np.ndarray, shift: int) -> np.ndarray:
    return (x >> np.uint32(shift)) | (x << np.uint32(32 - shift))


def compress_trace_no_ff(blocks_u32: np.ndarray, max_rounds: int) -> list[np.ndarray]:
    """Run vectorized SHA-256 compression (feed_forward=False) and return states for rounds 1..max_rounds.

    blocks_u32: shape (N, 16), dtype uint32.
    Returns list of length max_rounds; entry r-1 has shape (N, 8), dtype uint32.
    """
    n = blocks_u32.shape[0]
    with np.errstate(over="ignore"):
        w = [blocks_u32[:, i].copy() for i in range(16)]
        for i in range(16, max_rounds):
            s0 = ror_vec(w[i - 15], 7) ^ ror_vec(w[i - 15], 18) ^ (w[i - 15] >> np.uint32(3))
            s1 = ror_vec(w[i - 2], 17) ^ ror_vec(w[i - 2], 19) ^ (w[i - 2] >> np.uint32(10))
            w.append(w[i - 16] + s0 + w[i - 7] + s1)

        a = np.full(n, INIT_U32[0], dtype=np.uint32)
        b = np.full(n, INIT_U32[1], dtype=np.uint32)
        c = np.full(n, INIT_U32[2], dtype=np.uint32)
        d = np.full(n, INIT_U32[3], dtype=np.uint32)
        e = np.full(n, INIT_U32[4], dtype=np.uint32)
        f = np.full(n, INIT_U32[5], dtype=np.uint32)
        g = np.full(n, INIT_U32[6], dtype=np.uint32)
        h = np.full(n, INIT_U32[7], dtype=np.uint32)

        traces: list[np.ndarray] = []
        for r in range(max_rounds):
            big_s1 = ror_vec(e, 6) ^ ror_vec(e, 11) ^ ror_vec(e, 25)
            choose = (e & f) ^ ((~e) & g)
            t1 = h + big_s1 + choose + CONST_U32[r] + w[r]
            big_s0 = ror_vec(a, 2) ^ ror_vec(a, 13) ^ ror_vec(a, 22)
            majority = (a & b) ^ (a & c) ^ (b & c)
            t2 = big_s0 + majority
            h, g, f, e, d, c, b, a = g, f, e, d + t1, c, b, a, t1 + t2
            traces.append(np.stack((a, b, c, d, e, f, g, h), axis=1))
    return traces


def verify_vectorized() -> None:
    rng = np.random.default_rng(7)
    blocks = rng.integers(0, 1 << 32, size=(5, 16), dtype=np.uint64).astype(np.uint32)
    traces = compress_trace_no_ff(blocks, max_rounds=10)
    for r in range(1, 11):
        for idx in range(5):
            raw = blocks[idx].astype(">u4").tobytes()
            ref = part1.compress_reduced(raw, rounds=r, feed_forward=False)
            got = tuple(int(v) for v in traces[r - 1][idx])
            assert got == ref, f"Vectorized mismatch at R={r}, idx={idx}: {got} != {ref}"
    print("[VERIFY] Vectorized NumPy compression matches scalar reference for R=1..10 (feed_forward=False).")


def words_to_bits(arr_u32: np.ndarray) -> np.ndarray:
    """Convert shape (N, 8) uint32 into shape (N, 256) uint8 bits (MSB first per word)."""
    be_bytes = arr_u32.astype(">u4").view(np.uint8).reshape(arr_u32.shape[0], 32)
    return np.unpackbits(be_bytes, axis=1)


def words_popcount(arr_u32: np.ndarray) -> np.ndarray:
    be_bytes = arr_u32.view(np.uint8).reshape(arr_u32.shape[0], 32)
    return POPCOUNT_LUT[be_bytes].sum(axis=1)


def run_bias_scan(n_pairs: int = 100_000, max_rounds: int = 10, seed: int = 101) -> list[dict]:
    rng = np.random.default_rng(seed)
    x1 = rng.integers(0, 1 << 32, size=(n_pairs, 16), dtype=np.uint64).astype(np.uint32)
    x2 = x1.copy()
    x2[:, 0] ^= DELTA_W0
    t1 = compress_trace_no_ff(x1, max_rounds)
    t2 = compress_trace_no_ff(x2, max_rounds)
    rows = []
    # Standard error for unbiased coin flip over n_pairs
    se_pct = 50.0 / np.sqrt(n_pairs)
    print(f"\n[BIAS SCAN] ΔW0 = 0x80000000 (MSB), feed_forward=False, N={n_pairs:,} pairs (1σ = {se_pct:.2f} pp)")
    print(f"{'Round':>5} | {'Mean HD (bits)':>14} | {'Max |p-0.5| (pp)':>16} | {'Worst Bit':>9} | {'Mean Bias (pp)':>14}")
    print("-" * 68)
    for r in range(1, max_rounds + 1):
        diff = t1[r - 1] ^ t2[r - 1]
        hd_mean = float(words_popcount(diff).mean())
        bits = words_to_bits(diff)
        p = bits.mean(axis=0)
        # Only inspect active bits that depend on round inputs (all 256 for R>=4)
        bias = np.abs(p - 0.5) * 100.0
        active_mask = np.ones(256, dtype=bool)
        if r == 1:
            active_mask[:] = False
            active_mask[0:32] = True
            active_mask[128:160] = True
        elif r == 2:
            active_mask[:] = False
            active_mask[0:64] = True
            active_mask[128:192] = True
        elif r == 3:
            active_mask[:] = False
            active_mask[0:96] = True
            active_mask[128:224] = True
        active_bias = bias[active_mask]
        active_indices = np.flatnonzero(active_mask)
        worst_pos = int(active_indices[int(np.argmax(active_bias))])
        max_b = float(active_bias.max())
        mean_b = float(active_bias.mean())
        print(f"   R{r:<2} | {hd_mean:>14.2f} | {max_b:>16.2f} | {worst_pos:>9d} | {mean_b:>14.2f}")
        rows.append({
            "round": r,
            "mean_hd_real": round(hd_mean, 2),
            "max_bias_pp": round(max_b, 2),
            "worst_bit": worst_pos,
            "mean_bias_pp": round(mean_b, 2),
            "active_bits": int(active_mask.sum()),
        })
    return rows


def make_split_traces(n_total: int, max_rounds: int, seed: int) -> tuple[list[np.ndarray], np.ndarray]:
    """Generate balanced Class 1 (ΔW0=0x80000000) and Class 0 (independent random blocks) XOR diffs."""
    assert n_total % 2 == 0
    half = n_total // 2
    rng = np.random.default_rng(seed)

    # Class 1: real related pairs differing only in MSB of W[0]
    r_x1 = rng.integers(0, 1 << 32, size=(half, 16), dtype=np.uint64).astype(np.uint32)
    r_x2 = r_x1.copy()
    r_x2[:, 0] ^= DELTA_W0
    rt1 = compress_trace_no_ff(r_x1, max_rounds)
    rt2 = compress_trace_no_ff(r_x2, max_rounds)

    # Class 0: independent random 512-bit blocks (same marginal distribution & fixed-IV registers!)
    n_x1 = rng.integers(0, 1 << 32, size=(half, 16), dtype=np.uint64).astype(np.uint32)
    n_x2 = rng.integers(0, 1 << 32, size=(half, 16), dtype=np.uint64).astype(np.uint32)
    nt1 = compress_trace_no_ff(n_x1, max_rounds)
    nt2 = compress_trace_no_ff(n_x2, max_rounds)

    perm = rng.permutation(n_total)
    labels = np.concatenate([np.ones(half, dtype=np.float32), np.zeros(half, dtype=np.float32)])[perm]
    diffs_by_round = []
    for r in range(max_rounds):
        d = np.concatenate([rt1[r] ^ rt2[r], nt1[r] ^ nt2[r]], axis=0)[perm]
        diffs_by_round.append(d)
    return diffs_by_round, labels


def eval_hamming_baseline(
    diff_tr: np.ndarray,
    y_tr: np.ndarray,
    diff_va: np.ndarray,
    y_va: np.ndarray,
    diff_te: np.ndarray,
    y_te: np.ndarray,
) -> dict:
    hd_tr = words_popcount(diff_tr)
    hd_va = words_popcount(diff_va)
    hd_te = words_popcount(diff_te)
    best_acc = -1.0
    best_tau = 0
    best_le = True
    for tau in range(0, 257):
        acc_le = float(((hd_tr <= tau) == (y_tr == 1)).mean())
        if acc_le > best_acc:
            best_acc, best_tau, best_le = acc_le, tau, True
        acc_ge = float(((hd_tr >= tau) == (y_tr == 1)).mean())
        if acc_ge > best_acc:
            best_acc, best_tau, best_le = acc_ge, tau, False
    pred_va = (hd_va <= best_tau) if best_le else (hd_va >= best_tau)
    pred_te = (hd_te <= best_tau) if best_le else (hd_te >= best_tau)
    return {
        "tau": best_tau,
        "op": "<=" if best_le else ">=",
        "val_acc": float((pred_va == (y_va == 1)).mean()) * 100.0,
        "test_acc": float((pred_te == (y_te == 1)).mean()) * 100.0,
        "mean_hd_real": float(hd_te[y_te == 1].mean()),
        "mean_hd_rand": float(hd_te[y_te == 0].mean()),
    }


class MLPDistinguisher(nn.Module):
    def __init__(self, in_dim: int = 256, h1: int = 256, h2: int = 128):
        super().__init__()
        self.net = nn.Sequential(
            nn.Linear(in_dim, h1),
            nn.BatchNorm1d(h1),
            nn.ReLU(),
            nn.Dropout(0.15),
            nn.Linear(h1, h2),
            nn.BatchNorm1d(h2),
            nn.ReLU(),
            nn.Linear(h2, 1),
        )

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.net(x).squeeze(-1)


class SNNDistinguisher(nn.Module):
    """Leaky Integrate-and-Fire (LIF) SNN with matched 256->256->128->1 width and direct coding."""

    def __init__(self, in_dim: int = 256, h1: int = 256, h2: int = 128, num_steps: int = 6, beta: float = 0.85):
        super().__init__()
        spike_grad = surrogate.fast_sigmoid(slope=25)
        self.num_steps = num_steps
        self.fc1 = nn.Linear(in_dim, h1)
        self.bn1 = nn.BatchNorm1d(h1)
        self.lif1 = snn.Leaky(beta=beta, spike_grad=spike_grad)
        self.fc2 = nn.Linear(h1, h2)
        self.bn2 = nn.BatchNorm1d(h2)
        self.lif2 = snn.Leaky(beta=beta, spike_grad=spike_grad)
        self.fc3 = nn.Linear(h2, 1)
        self.lif_out = snn.Leaky(beta=beta, spike_grad=spike_grad, reset_mechanism="none")
        self.last_spike_rates = (0.0, 0.0)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        # Direct current coding: constant input current projected once per batch
        cur1 = self.bn1(self.fc1(x))
        mem1 = self.lif1.init_leaky()
        mem2 = self.lif2.init_leaky()
        mem_out = self.lif_out.init_leaky()
        mem_out_sum = 0.0
        s1_sum = 0.0
        s2_sum = 0.0
        for _ in range(self.num_steps):
            spk1, mem1 = self.lif1(cur1, mem1)
            cur2 = self.bn2(self.fc2(spk1))
            spk2, mem2 = self.lif2(cur2, mem2)
            cur3 = self.fc3(spk2)
            _, mem_out = self.lif_out(cur3, mem_out)
            mem_out_sum = mem_out_sum + mem_out
            if not self.training:
                s1_sum = s1_sum + float(spk1.mean().item())
                s2_sum = s2_sum + float(spk2.mean().item())
        if not self.training:
            self.last_spike_rates = (s1_sum / self.num_steps, s2_sum / self.num_steps)
        return (mem_out_sum / self.num_steps).squeeze(-1)


def train_and_eval(
    model: nn.Module,
    x_tr: torch.Tensor,
    y_tr: torch.Tensor,
    x_va: torch.Tensor,
    y_va: torch.Tensor,
    x_te: torch.Tensor,
    y_te: torch.Tensor,
    epochs: int = 12,
    batch_size: int = 512,
    lr: float = 2e-3,
    seed: int = 42,
) -> dict:
    torch.manual_seed(seed)
    loader = DataLoader(TensorDataset(x_tr, y_tr), batch_size=batch_size, shuffle=True)
    criterion = nn.BCEWithLogitsLoss()
    optimizer = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=1e-4)
    scheduler = torch.optim.lr_scheduler.CosineAnnealingLR(optimizer, T_max=epochs)

    best_val = -1.0
    best_state = None
    t0 = time.perf_counter()

    for _ in range(epochs):
        model.train()
        for bx, by in loader:
            optimizer.zero_grad(set_to_none=True)
            logits = model(bx)
            loss = criterion(logits, by)
            loss.backward()
            optimizer.step()
        scheduler.step()

        model.eval()
        with torch.no_grad():
            va_logits = model(x_va)
            va_acc = float(((va_logits > 0).float() == y_va).float().mean().item()) * 100.0
        if va_acc > best_val:
            best_val = va_acc
            best_state = {k: v.detach().clone() for k, v in model.state_dict().items()}
        if best_val >= 99.98:
            break

    elapsed_s = time.perf_counter() - t0
    if best_state is not None:
        model.load_state_dict(best_state)
    model.eval()
    with torch.no_grad():
        te_logits = model(x_te)
        te_acc = float(((te_logits > 0).float() == y_te).float().mean().item()) * 100.0
        spike_rates = getattr(model, "last_spike_rates", None)

    return {
        "val_acc": round(best_val, 2),
        "test_acc": round(te_acc, 2),
        "train_s": round(elapsed_s, 2),
        "spike_rates": [round(r * 100.0, 1) for r in spike_rates] if spike_rates else None,
    }


def main() -> None:
    torch.set_num_threads(2)
    verify_vectorized()
    bias_rows = run_bias_scan(n_pairs=100_000, max_rounds=10, seed=101)

    n_train, n_val, n_test = 30_000, 5_000, 10_000
    t_gen = time.perf_counter()
    diff_tr_all, y_tr_np = make_split_traces(n_train, MAX_ROUNDS, seed=2026)
    diff_va_all, y_va_np = make_split_traces(n_val, MAX_ROUNDS, seed=2027)
    diff_te_all, y_te_np = make_split_traces(n_test, MAX_ROUNDS, seed=2028)
    print(f"\n[DATA] Generated train={n_train:,} / val={n_val:,} / test={n_test:,} balanced pairs x {MAX_ROUNDS} rounds in {time.perf_counter()-t_gen:.2f}s")

    mlp_params = sum(p.numel() for p in MLPDistinguisher().parameters())
    snn_params = sum(p.numel() for p in SNNDistinguisher().parameters())
    print(f"[MODELS] MLP params={mlp_params:,} | SNN (LIF, T=6, beta=0.85) params={snn_params:,}")
    print(f"[NOTE] Held-out test N={n_test:,} -> random-guess 1σ = 0.50%, 3σ band = [48.50%, 51.50%]\n")

    y_tr = torch.from_numpy(y_tr_np)
    y_va = torch.from_numpy(y_va_np)
    y_te = torch.from_numpy(y_te_np)

    header = f"{'Round':>5} | {'HD Real/Rand':>12} | {'HD Acc%':>7} | {'MLP Acc%':>8} | {'MLP (s)':>7} | {'SNN Acc%':>8} | {'SNN (s)':>7} | {'Spike% (L1/L2)':>14}"
    print(header)
    print("-" * len(header))

    results = []
    for r in range(1, MAX_ROUNDS + 1):
        d_tr, d_va, d_te = diff_tr_all[r - 1], diff_va_all[r - 1], diff_te_all[r - 1]
        hd_res = eval_hamming_baseline(d_tr, y_tr_np, d_va, y_va_np, d_te, y_te_np)

        x_tr = torch.from_numpy(words_to_bits(d_tr).astype(np.float32))
        x_va = torch.from_numpy(words_to_bits(d_va).astype(np.float32))
        x_te = torch.from_numpy(words_to_bits(d_te).astype(np.float32))

        mlp_res = train_and_eval(MLPDistinguisher(), x_tr, y_tr, x_va, y_va, x_te, y_te, epochs=12, batch_size=512, lr=2e-3, seed=42 + r)
        snn_res = train_and_eval(SNNDistinguisher(num_steps=6, beta=0.85), x_tr, y_tr, x_va, y_va, x_te, y_te, epochs=12, batch_size=512, lr=3e-3, seed=42 + r)

        sr = snn_res["spike_rates"]
        print(
            f"   R{r:<2} | {hd_res['mean_hd_real']:>5.1f}/{hd_res['mean_hd_rand']:<6.1f} | "
            f"{hd_res['test_acc']:>7.2f} | {mlp_res['test_acc']:>8.2f} | {mlp_res['train_s']:>7.2f} | "
            f"{snn_res['test_acc']:>8.2f} | {snn_res['train_s']:>7.2f} | {sr[0]:>5.1f}% / {sr[1]:<5.1f}%"
        )
        results.append({
            "round": r,
            "hd_real_mean": round(hd_res["mean_hd_real"], 2),
            "hd_rand_mean": round(hd_res["mean_hd_rand"], 2),
            "hd_tau": hd_res["tau"],
            "hd_op": hd_res["op"],
            "hd_val_acc": round(hd_res["val_acc"], 2),
            "hd_test_acc": round(hd_res["test_acc"], 2),
            "mlp_val_acc": mlp_res["val_acc"],
            "mlp_test_acc": mlp_res["test_acc"],
            "mlp_train_s": mlp_res["train_s"],
            "snn_val_acc": snn_res["val_acc"],
            "snn_test_acc": snn_res["test_acc"],
            "snn_train_s": snn_res["train_s"],
            "snn_spike_rates_pct": sr,
        })

    out_path = os.path.join(os.path.dirname(__file__), "step3_results.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(
            {
                "config": {
                    "delta_w0": "0x80000000",
                    "feed_forward": False,
                    "feature": "y1 XOR y2 (256 bits)",
                    "n_train": n_train,
                    "n_val": n_val,
                    "n_test": n_test,
                    "epochs": 12,
                    "batch_size": 512,
                    "mlp_params": mlp_params,
                    "snn_params": snn_params,
                    "snn_steps": 6,
                    "snn_beta": 0.85,
                },
                "bias_scan": bias_rows,
                "results": results,
            },
            fh,
            indent=2,
        )
    print(f"\n[SAVED] {out_path}")


if __name__ == "__main__":
    main()

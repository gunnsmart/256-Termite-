# Track 16 — Structure of Q0(u) = sigma0(u) - u (mod 2^32)
Pure-math study; no attack claims. All numbers produced by the scripts here.

Verified:
- 0x97db56b0 is a schedule fixed point (constant 16-word input stays constant for 64 words); equation sigma0+sigma1+x = 0. 0xfeebd941 only gives W16 = 0.
- Full scan of 2^32: preimage-count histogram of Q0 (max 14; 1,573,363,668 targets with none). sum N_y^2 = 8,553,563,816 = 0.99577 x (2N), i.e. slightly fewer collisions than Poisson(1).
- q0_count_dp.py: exact bit-serial borrow automaton (<= 2^18 states) counting preimages of any y without scanning; matches full scan on 12 targets.
- 37,662 targets have >= 8 preimages; the preimage sets show no structure (popcount mean 15.993, uniform bits). Negative result.
- q0_toy_results.txt: collision ratio R(n) for scaled-rotation n-bit toys fluctuates 0.92-1.33 (no clean limit); the 0.9958 at n=32 is NOT a universal constant (depends on rotation choice).

Not done: closed form for the full distribution; no novelty claim beyond "not found in a quick literature search".

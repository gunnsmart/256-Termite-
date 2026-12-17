# Claims and Limitations

This document is deliberately conservative. It distinguishes what the code appears to investigate from what has actually been established. A script completing successfully is not, by itself, independent validation of its output.

## Overall security claim

**No full-round SHA-256 break is demonstrated by this repository.**

In particular, the repository does not currently provide a verified practical attack on standard 64-round SHA-256 for collision, preimage, or second-preimage resistance. Reduced-round experiments and structural properties of the message schedule must not be presented as such an attack.

## Evidence labels

| Label | Meaning |
|---|---|
| **Verified identity** | A small mathematical or computational property independently checked by a separate implementation or derivation. State exactly what was checked. |
| **Reproduced experiment** | An experiment rerun from a clean environment with recorded parameters and matching output. |
| **Reported result** | Present in a script or result file but not independently reproduced. |
| **Candidate** | A possible structure or result awaiting proof or broader verification. |
| **Conjecture** | A general statement for which a proof is not supplied. |
| **Simulation / estimate** | A model or resource estimate; not evidence of a physical attack or practical implementation. |
| **Inconclusive** | Timed out, failed, or did not produce a verified result. |

## Track-by-track scope

These entries describe the apparent subject of each track, not an endorsement that all reported outputs are correct.

| Track | Subject | Safe description | Not established |
|---|---|---|---|
| 1 | R17/R18 algebraic experiments | Reduced-round compression-function experiments. | An attack on standard SHA-256; general-purpose preimage or second-preimage resistance break. |
| 2 | Differential experiments | Differential measurements for selected input differences and configurations. | A practical collision or preimage attack; general differential weakness across all inputs. |
| 3 | ANF / algebraic degree / classifiers | Boolean-function analysis and exploratory classification. | A cryptanalytic attack merely because a classifier distinguishes selected samples. |
| 4 | R18 absorption | A construction/analysis under an 18-round experimental model. | A result for 64-round SHA-256. |
| 5 | D-CTC simulation | A small mathematical simulation of a Deutsch-CTC-inspired model. | A physical quantum algorithm or practical SHA-256 attack. |
| 6 | Quantum/Grover comparison | Small-domain algorithmic simulation and scaling discussion. | A demonstrated quantum preimage attack on full SHA-256. |
| 7 | Local collisions / SAT-CDCL | Solver experiments and reduced-round constructions. | A verified full-round collision or preimage. Any timeout is inconclusive, not success. |
| 8 | Quantum cryptanalysis | Resource modelling and small-scale candidate-search simulation. | End-to-end quantum recovery from digest alone. Classical enumeration or known secret words must be disclosed. |
| 9 | ARX / 2-adic structures | Mathematical analysis of explicitly defined word functions and transformations. | A theorem about SHA-256 if the analyzed function differs from its exact ROTR/SHR operations. |
| 10 | Hybrid ARX / group structure | Finite computational exploration of selected small instances. | A general group-theoretic theorem without a complete proof for the stated domain. |
| 11 | Novel ARX geometry | Exploratory state-space and orbit experiments. | A weakness in standard SHA-256's specified initial value or full compression function. |
| 12 | SHA-256 message-schedule analysis | An independent verifier enumerates all $2^{19}$ low-word prefixes for two modular equations and confirms the reported root sets; fixed-point and period-four schedule identities are checked separately. | A collision, preimage, second preimage, or practical attack on SHA-256. |
| 13 | SHA-256X | Analysis of a custom, non-standard SHA-256-derived design. | Security equivalence to SHA-256 or evidence that SHA-256 itself is weak. |
| 14 | Schedule-map scan, finite-width ARX toy models, and local heuristic formula search | The named period-four seed passes a separate 64-word recurrence check. The reported 32-bit functional-map scan is pending independent reproduction; the other frontiers are finite-size numerical and heuristic experiments. | A cryptographic break, a physical quantum effect, or a result for standard SHA-256 beyond the checked schedule identities. |
| 15 | Evolutionary/differential search | Heuristic search for low-difference behavior in a reduced-round/custom experimental setting. | A practical collision, preimage, or second-preimage attack. Improved mean Hamming distance alone is not a break. |

## Specific interpretation rules

### Message-schedule fixed points and periodic orbits

A sequence satisfying the SHA-256 message-schedule recurrence is a property of the schedule expansion. It does not automatically constrain the 64-round compression output in a useful way. To make a cryptanalytic claim, show how the property propagates through the round function and feed-forward, quantify its probability or complexity, and provide a verifier for the resulting attack.

The root verifier uses a documented bit-lifting reduction: each of the $2^{19}$ possible low-word prefixes determines at most one candidate upper 13-bit suffix for each equation. It checks the complete 32-bit modular equation before accepting a candidate. This is not a direct $2^{32}$-iteration loop, and it does not verify Track 14's separate C/pthreads orbit scan.

If a script calls a compression output a "digest", clarify that it is not necessarily a standards-compliant SHA-256 digest. A complete SHA-256 hash requires the specified padding, message parsing, initial value, block processing, and output serialization.

### Reduced-round results

Always state:
1. The exact number of rounds.
2. Whether the standard IV or a chosen chaining value is used.
3. Whether the standard message schedule is used.
4. Whether feed-forward is included.
5. Whether one block or multiple blocks are processed.
6. Whether the result is a collision, preimage, distinguisher, differential characteristic, or merely a selected low-distance pair.
7. The measured success probability and computational cost.

### Quantum claims

Distinguish algorithmic query complexity from a fault-tolerant circuit estimate and from an executable quantum implementation. State oracle construction, reversible message expansion, ancilla/uncomputation, T-count, T-depth, logical qubits, error-correction assumptions, and whether any search was performed classically first.

### SHA-256X

SHA-256X is a custom construction. It must have a complete versioned specification and test vectors before independent evaluation. Statistical metrics such as DDT, LAT, ANF degree, or avalanche measurements are useful diagnostics, not proofs of collision or preimage resistance. Do not recommend it for production or security-sensitive use.

## Publication checklist for a new claim

A claim should not be promoted beyond **Reported result** until the repository includes:

- A precise mathematical definition and threat model.
- A minimal reproducer and an independent verifier.
- Complete parameters, seeds, input/output examples, and expected output.
- Clean-environment execution instructions and dependency versions.
- Runtime, hardware, compiler, solver, and memory details for computational results.
- Negative and failed runs, including timeouts.
- A clear distinction between measured values, estimates, and conjectures.
- A statement of how the result differs from prior published work.

# 256-Termite

**An exploratory research codebase for SHA-256 message-schedule structure, reduced-round experiments, and ARX/Boolean-function analysis.**

> **Security status:** This repository does **not** demonstrate an attack on standard, full 64-round SHA-256. It does not establish a practical collision, preimage, or second-preimage attack against SHA-256 as specified by FIPS 180-4. Results involving reduced-round compression, custom constructions, simulations, or selected inputs must not be described as breaking SHA-256.

## What this repository contains

The repository is a collection of exploratory tracks rather than one validated cryptanalytic result. Topics include:

- Algebraic and differential experiments on reduced-round SHA-256-like compression.
- Analysis of the SHA-256 message-schedule recurrence, including candidate fixed points and periodic sequences.
- Boolean-function, ANF, ARX, and 2-adic explorations.
- A proposed, non-standard SHA-256-derived construction ("SHA-256X").
- Small-scale classical and quantum-inspired simulations and resource estimates.

The scope and evidentiary status of each track are summarized in [CLAIMS_AND_LIMITATIONS.md](CLAIMS_AND_LIMITATIONS.md).

## Important terminology

Use these terms precisely:

- **Compression-function experiment:** evaluates a compression function on a specified chaining value and message block. It is not automatically a complete SHA-256 hash computation.
- **Reduced-round result:** applies to the stated number of rounds only. It does not imply a result for all 64 rounds.
- **Collision:** two distinct messages with the same hash output.
- **Preimage:** a message matching a specified digest.
- **Second preimage:** a distinct message matching the digest of a specified existing message.
- **Candidate / observation:** a result that has not yet been independently reproduced or formally proved.
- **Exhaustive search:** may be claimed only when the implementation, search domain, completion status, and verification procedure are documented and independently checkable.

A fixed point or periodic orbit in the message-schedule recurrence is a structural property. By itself, it is not a collision or an attack.

## Reproducibility

Run the standard-library checks:

    python -m unittest discover -s tests -v

Run the standalone verifier to print its JSON report:

    python -m verification.verify_schedule_certificates

The verifier independently enumerates all $2^{19}$ low-word prefixes for each of two modular equations, constructs the forced upper 13 bits, and checks each complete 32-bit equation. It also checks the published four-word seed against all 64 words of the message-schedule recurrence.

These checks cover only the stated equations and schedule seed. They do **not** reproduce Track 14's reported C/pthreads scan of all $2^{32}$ inputs, validate every result JSON, or establish a cryptanalytic attack.

Track scripts may require additional dependencies, native compilers, SAT/SMT solvers, or substantial compute. Their exact requirements and execution status are not yet fully standardized. Do not assume that every result JSON can be regenerated with one command.

See [REPRODUCIBILITY.md](REPRODUCIBILITY.md) for the current verification policy and missing evidence.

## Research integrity

- Report negative, timed-out, and inconclusive runs.
- Publish parameters, seeds, code version, environment, runtime, and complete logs for computational claims.
- Separate measured values from estimates and hypotheses.
- Do not label a result "proof", "break", "collision", or "preimage" unless the corresponding definition is met and a verifier is supplied.
- Do not use SHA-256X for security-sensitive applications. It is an experimental design and has not undergone sufficient independent cryptanalysis or standardization.

## Standards reference

The standard SHA-256 algorithm is specified in [NIST FIPS 180-4](https://doi.org/10.6028/NIST.FIPS.180-4). Claims about standard SHA-256 must be evaluated against that specification, not against a modified compression function or custom variant.

## License

No license is currently declared. Unless and until a license is added, the repository should be treated as having **all rights reserved**; do not assume that reuse, redistribution, or modification is permitted.

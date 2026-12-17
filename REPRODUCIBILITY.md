# Reproducibility and Verification

## Current status

This repository contains multiple standalone research scripts and JSON result files. It does not yet provide a unified experiment runner, pinned dependency lockfile, complete environment manifest, or a clean-room reproduction procedure for every track.

Therefore:

- Existing JSON files should be treated as **reported outputs**, not automatically reproducible results.
- A script's presence does not prove it was run against the current commit.
- A timeout or missing output is inconclusive.
- Exhaustive-search claims require independent verification of the search domain, loop coverage, completion, and result serialization.
- The lightweight tests in `tests/` cover only selected message-schedule properties.

## Run the independent checks

Requirements: Python 3.10+ (standard library only).

```bash
python -m unittest discover -s tests -v
```

These tests independently implement the SHA-256 small-sigma functions and message-schedule recurrence. They check:
- The reported non-zero constant fixed point for a constant 16-word seed block.
- The reported four-word periodic seed pattern against the recurrence.
- The standard SHA-256 digest of the empty message using Python's `hashlib` (a sanity check of the local runtime, not of the research scripts).

Passing these tests does not validate all track scripts, result JSON files, or any cryptanalytic attack.

## Required manifest for future experiments

Every new result file should record at least:

```json
{
  "experiment_id": "unique-name",
  "repository_commit": "full-git-commit-sha",
  "script": "path/to/script.py",
  "command": "exact command line",
  "python_version": "exact version",
  "dependencies": {"package": "exact version"},
  "platform": "OS and version",
  "hardware": "CPU/GPU model and memory",
  "compiler": "name and exact version, or null",
  "solver": "name and exact version, or null",
  "parameters": {},
  "random_seed": null,
  "started_at_utc": "ISO-8601",
  "finished_at_utc": "ISO-8601",
  "exit_code": 0,
  "status": "completed | failed | timeout | inconclusive",
  "stdout_sha256": "hash of captured stdout",
  "stderr_sha256": "hash of captured stderr",
  "result_sha256": "hash of result artifact"
}
```

Do not use placeholder values in a published run manifest. If a field is not applicable or unavailable, use `null` and explain why.

## Independent verifier policy

A verifier should:
1. Be separate from the search implementation.
2. Recompute the claimed property from the published input/certificate.
3. Reject malformed or incomplete certificates.
4. Have deterministic output and a documented command.
5. Include positive and negative test cases.
6. Avoid importing internal helper functions from the code being verified when practical.

For exhaustive scans, publish the exact domain partitioning, arithmetic width/overflow semantics, worker completion status, count of tested inputs, and a checksum or independently checkable certificate of results. A progress message or a JSON claim of "100%" is not sufficient.

## Known work still needed

- Add pinned dependencies and per-track environment documentation.
- Add a deterministic runner for each track.
- Associate every result JSON with the exact source commit and command used to generate it.
- Add independent verifiers for reduced-round collision/preimage candidates.
- Reproduce the reported R19 solver outcomes with exact solver versions and time limits.
- Independently reproduce the full 32-bit periodic-orbit scan before presenting its counts as established.
- Review quantum resource estimates against a fully specified reversible circuit, including message schedule and uncomputation.
- Add automated linting and type checks where appropriate.

## Reproduction report template

For every independent reproduction, record:

| Field | Value |
|---|---|
| Claim / experiment ID | |
| Source commit | |
| Verifier commit | |
| Environment | |
| Exact command | |
| Expected result | |
| Observed result | |
| Runtime / memory | |
| Exit code | |
| Differences / limitations | |
| Reviewer | |
| Date (UTC) | |

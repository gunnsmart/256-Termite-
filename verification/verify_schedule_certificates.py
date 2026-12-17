"""Independent checks for selected SHA-256 message-schedule claims.

Does not import the exploratory Track 12/14 scripts. It enumerates every
19-bit low-word prefix, lifts the only possible upper 13 bits, then checks
the complete 32-bit modular equation. It separately checks the period-four
seed against the 64-word schedule recurrence.

These checks are not a collision/preimage attack or a full SHA-256 break.
"""
from __future__ import annotations

import json

WORD_MASK = 0xFFFFFFFF
LOW_PREFIX_BITS = 19
FORCED_HIGH_BITS = 13
PREFIX_COUNT = 1 << LOW_PREFIX_BITS

PERIOD_FOUR_SEED = (
    0x90F0CD01,
    0xD59A1EC4,
    0xB74FDC28,
    0xD83BC021,
)


def rotr32(value: int, shift: int) -> int:
    value &= WORD_MASK
    shift %= 32
    if shift == 0:
        return value
    return ((value >> shift) | (value << (32 - shift))) & WORD_MASK


def small_sigma0(value: int) -> int:
    return rotr32(value, 7) ^ rotr32(value, 18) ^ (value >> 3)


def small_sigma1(value: int) -> int:
    return rotr32(value, 17) ^ rotr32(value, 19) ^ (value >> 10)


def equation_value(word: int, multiplier: int) -> int:
    return (multiplier * word + small_sigma0(word) + small_sigma1(word)) & WORD_MASK


def _lift_prefix(low_prefix: int, multiplier: int) -> int:
    """Lift one low-19-bit prefix by forcing bits C[19] through C[31].

    At output bit i (0 <= i < 13), C[i+19] enters sigma1 through ROTR19.
    No other as-yet-unknown word bit affects that output bit, so the zero-bit
    condition uniquely determines C[i+19]. The carry tracks ordinary integer
    addition among multiplier*C, sigma0(C), and sigma1(C).
    """
    candidate = low_prefix
    carry = 0

    for bit_index in range(FORCED_HIGH_BITS):
        term_a = ((multiplier * candidate) >> bit_index) & 1
        term_b = (small_sigma0(candidate) >> bit_index) & 1
        term_c_known = (small_sigma1(candidate) >> bit_index) & 1

        chosen = (term_a + term_b + term_c_known + carry) & 1
        candidate |= chosen << (bit_index + LOW_PREFIX_BITS)

        term_c = term_c_known ^ chosen
        carry = (term_a + term_b + term_c + carry) >> 1

    return candidate


def enumerate_equation_roots(multiplier: int) -> tuple[int, ...]:
    """Enumerate the complete root set for multiplier 1 or 2."""
    if multiplier not in (1, 2):
        raise ValueError("multiplier must be 1 or 2")

    roots = []
    for low_prefix in range(PREFIX_COUNT):
        candidate = _lift_prefix(low_prefix, multiplier)
        if equation_value(candidate, multiplier) == 0:
            roots.append(candidate)
    return tuple(roots)


def expand_schedule(seed16: tuple[int, ...] | list[int]) -> tuple[int, ...]:
    if len(seed16) != 16:
        raise ValueError("schedule seed must contain exactly 16 words")
    if any(not isinstance(x, int) or not 0 <= x <= WORD_MASK for x in seed16):
        raise ValueError("schedule words must be unsigned 32-bit integers")

    words = list(seed16)
    for t in range(16, 64):
        words.append((
            words[t - 16]
            + small_sigma0(words[t - 15])
            + words[t - 7]
            + small_sigma1(words[t - 2])
        ) & WORD_MASK)
    return tuple(words)


def verify_period_four_seed(seed: tuple[int, ...] = PERIOD_FOUR_SEED) -> bool:
    if len(seed) != 4:
        raise ValueError("period-four seed must contain exactly four words")
    if any(not isinstance(x, int) or not 0 <= x <= WORD_MASK for x in seed):
        raise ValueError("seed words must be unsigned 32-bit integers")
    initial = tuple(seed[i % 4] for i in range(16))
    expected = tuple(seed[i % 4] for i in range(64))
    return expand_schedule(initial) == expected


def build_report() -> dict:
    fixed = enumerate_equation_roots(1)
    annihilator = enumerate_equation_roots(2)
    period4 = verify_period_four_seed()
    expected_fixed = (0x00000000, 0x97DB56B0)
    expected_annihilator = (0x00000000, 0xFEEBD941)

    checks = {
        "constant_schedule_fixed_point_equation": {
            "equation": "C + sigma0(C) + sigma1(C) = 0 mod 2^32",
            "tested_low_prefixes": PREFIX_COUNT,
            "roots_hex": [f"0x{x:08x}" for x in fixed],
            "expected_roots_hex": [f"0x{x:08x}" for x in expected_fixed],
            "passed": fixed == expected_fixed,
        },
        "first_expansion_annihilator_equation": {
            "equation": "2*C + sigma0(C) + sigma1(C) = 0 mod 2^32",
            "tested_low_prefixes": PREFIX_COUNT,
            "roots_hex": [f"0x{x:08x}" for x in annihilator],
            "expected_roots_hex": [f"0x{x:08x}" for x in expected_annihilator],
            "passed": annihilator == expected_annihilator,
        },
        "period_four_schedule_seed": {
            "seed_hex": [f"0x{x:08x}" for x in PERIOD_FOUR_SEED],
            "expanded_words_checked": 64,
            "passed": period4,
        },
    }
    return {
        "verifier": "verification.verify_schedule_certificates",
        "status": "passed" if all(v["passed"] for v in checks.values()) else "failed",
        "checks": checks,
        "scope": {
            "does_not_verify": [
                "A collision, preimage, or second-preimage attack.",
                "A break of standard 64-round SHA-256.",
                "The reported Track 14 C/pthreads exhaustive 2^32 orbit scan.",
                "A standards-compliant SHA-256 digest for the schedule blocks.",
            ]
        },
    }


def main() -> int:
    report = build_report()
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())

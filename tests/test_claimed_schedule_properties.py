"""Independent, standard-library checks for selected message-schedule claims.

These tests verify recurrence identities and a separately implemented root
enumerator. They do not validate a hash collision, preimage, second preimage,
or an attack on full SHA-256.
"""
import hashlib
import json
from pathlib import Path
import unittest

from verification.verify_schedule_certificates import (
    enumerate_equation_roots,
    verify_period_four_seed,
)

MASK = 0xFFFFFFFF


def rotr(x: int, n: int) -> int:
    return ((x >> n) | (x << (32 - n))) & MASK


def small_sigma0(x: int) -> int:
    return rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3)


def small_sigma1(x: int) -> int:
    return rotr(x, 17) ^ rotr(x, 19) ^ (x >> 10)


def expand_schedule(first_16: list[int]) -> list[int]:
    if len(first_16) != 16:
        raise ValueError("SHA-256 schedule seed must contain exactly 16 words")
    if any(not 0 <= x <= MASK for x in first_16):
        raise ValueError("schedule words must be unsigned 32-bit integers")
    words = list(first_16)
    for t in range(16, 64):
        value = (
            words[t - 16]
            + small_sigma0(words[t - 15])
            + words[t - 7]
            + small_sigma1(words[t - 2])
        ) & MASK
        words.append(value)
    return words


class MessageSchedulePropertyTests(unittest.TestCase):
    def test_reported_nonzero_constant_fixed_point(self):
        constant = 0x97DB56B0
        self.assertEqual(
            (constant + small_sigma0(constant) + small_sigma1(constant)) & MASK,
            0,
        )
        schedule = expand_schedule([constant] * 16)
        self.assertEqual(schedule, [constant] * 64)

    def test_reported_period_four_seed(self):
        period = [
            0x90F0CD01,
            0xD59A1EC4,
            0xB74FDC28,
            0xD83BC021,
        ]
        schedule = expand_schedule([period[i % 4] for i in range(16)])
        expected = [period[i % 4] for i in range(64)]
        self.assertEqual(schedule, expected)
        self.assertTrue(verify_period_four_seed(tuple(period)))

    def test_independent_19_bit_prefix_root_enumeration(self):
        self.assertEqual(
            enumerate_equation_roots(1),
            (0x00000000, 0x97DB56B0),
        )
        self.assertEqual(
            enumerate_equation_roots(2),
            (0x00000000, 0xFEEBD941),
        )

    def test_verifier_rejects_unsupported_equation(self):
        with self.assertRaises(ValueError):
            enumerate_equation_roots(3)

    def test_standard_hashlib_sanity_check(self):
        self.assertEqual(
            hashlib.sha256(b"").hexdigest(),
            "e3b0c44298fc1c149afbf4c8996fb924"
            "27ae41e4649b934ca495991b7852b855",
        )

    def test_compression_outputs_are_not_mislabeled_as_hash_digests(self):
        root = Path(__file__).resolve().parents[1]
        track12_source = (root / "track12_sha256_deep_audit.py").read_text()
        track14_source = (root / "track14_frontier_discoveries.py").read_text()
        track12_results = json.loads((root / "track12_results.json").read_text())
        track14_results = json.loads((root / "track14_results.json").read_text())

        self.assertNotIn("frozen_64r_digest_hex", track12_source)
        self.assertNotIn("full_sha256_digest_hex", track14_source)
        self.assertIn(
            "frozen_64r_compression_state_hex",
            track12_results["module_1_schedule_fixed_points"],
        )
        self.assertEqual(
            track14_results["metadata"]["independent_reproduction_status"],
            "pending",
        )
        self.assertIn("frontier_2_finite_width_arx_spectral_statistics", track14_results)
        self.assertIn("frontier_3_heuristic_formula_search", track14_results)
        self.assertNotIn("frontier_2_arx_boiling_point", track14_results)
        self.assertNotIn("frontier_3_autonomous_evolution", track14_results)
        self.assertNotIn("breakthrough_milestones", track14_source)
        for orbits in track14_results["frontier_1_periodic_orbits"]["orbits_by_period"].values():
            for orbit in orbits:
                self.assertIn("compression_state_hex", orbit)
                self.assertNotIn("full_sha256_digest_hex", orbit)


if __name__ == "__main__":
    unittest.main()

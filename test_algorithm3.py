"""Check Algorithm 3's delayed decisions, strict fee cutoff, and dyadic projection counts."""
from math import sqrt
import unittest
import numpy as np
from algorithm3 import run_dyadic

class DyadicTests(unittest.TestCase):
    def test_delayed_actions(self):
        actions = []
        slopes = [-1, 1, -1, 1, 0]

        def observe(t, x):
            self.assertEqual(t, len(actions))
            actions.append(x.item())
            return [slopes[t]]

        stats = run_dyadic([0.0] * 4, [0.5], 1.0, 1.0, lambda y: np.clip(y, 0, 1), observe)
        # At the second prediction of each parity, only the length-two expert has learned.
        # Its gradient is divided by tau=2.5, and its mixing share is 1/(1+sqrt(2)).
        change = 1 / (2.5 * sqrt(2) * (1 + sqrt(2)))
        np.testing.assert_allclose(actions, [0.5, 0.5, 0.5, 0.5 - change, 0.5 + change])
        self.assertEqual((stats.groups, stats.experts, stats.expert_updates), (5, 7, 9))

    def test_fee_equals_block_threshold(self):
        actions = []

        def observe(t, x):
            actions.append(x.item())
            return [-2.0]

        # Each fee equals the gradient bound times the elapsed block length.
        stats = run_dyadic([2, 4, 6], [1.3], 2, 2, lambda y: np.clip(y, 1, 3), observe)
        self.assertEqual(stats.groups, 1)
        self.assertEqual(actions, [1.3] * 4)

    def test_number_of_dyadic_updates(self):
        for horizon in (1, 8, 11, 32, 35):
            with self.subTest(horizon=horizon):
                projections = 0

                def project(y):
                    nonlocal projections
                    projections += 1
                    return np.clip(y, 0, 1)

                stats = run_dyadic([0] * (horizon - 1), [0.5], 1, 1, project, lambda t, x: [0.0])
                # Each free join ends a group. All but the last target have adjacent mass two.
                streams = [horizon // 2, (horizon - 1) // 2, 1]
                experts = updates = 0
                for n in streams:
                    for k in range(n.bit_length()):
                        width = 2 ** k
                        experts += n // width
                        updates += width * (n // width)
                self.assertEqual((stats.rounds, stats.groups), (horizon, horizon))
                self.assertEqual((stats.experts, stats.expert_updates), (experts, updates))
                self.assertEqual(projections, updates)

if __name__ == "__main__":
    unittest.main()

"""Checks of the small local verifier, independent of browser state."""

import copy
import itertools
import json
import unittest

from atlas.echo import check


def example():
    return dict(schema="two-clocks/v1", scope="TwoClocks.comparison",
                observation=check.observation(7), path=check.route("+++++++", "++++++-"),
                fold=check.reflect(7, 22), claim=check.challenge(0, "even", "tie"),
                counterexample=check.observation(14))


class Clocks(unittest.TestCase):
    def test_powers(self):
        # Direct enumeration distinct from both dynamic programs.
        for a in (6, 8):
            for k in range(9):
                words = itertools.product([1, -1, a, -a], repeat=k)
                self.assertEqual(check.walk(a, k, 0), sum(sum(w) % 21 == 0 for w in words))
        for k in range(29):
            d = check.observation(k)
            self.assertEqual(d["result"], "A" if k >= 7 and k % 2 else "B" if k >= 14 else "tie")
        self.assertEqual(check.observation(7)["q"], ["42", "43", "43"])
        self.assertEqual(check.observation(14)["q"], ["5462", "5461", "5461"])

    def test_challenges(self):
        self.assertEqual(check.challenge(0, "even", "tie")["firstFailure"], 14)
        self.assertEqual(check.challenge(0, "all", "notB")["firstFailure"], 14)
        self.assertEqual(check.challenge(12, "even", "B")["firstFailure"], 12)
        self.assertIsNone(check.challenge(14, "even", "B")["firstFailure"])
        self.assertIsNone(check.challenge(27, "odd", "A")["firstFailure"])
        for start, kind, relation in itertools.product(range(28), check.KINDS, check.RELATIONS):
            actual = check.challenge(start, kind, relation)
            if actual["firstFailure"] is not None:
                self.assertIn(actual["firstFailure"], actual["checkpoints"])
            self.assertTrue(all(start <= v <= 28 for v in actual["checkpoints"]))

    def test_pairing(self):
        self.assertEqual(check.reflect(7, 22)["other"], "-++----")
        for p, n in [(7, 43), (-7, 43), (14, 5462), (-14, 5462)]:
            a, b = ("a", "b") if n == 43 else ("b", "a")
            first = ("+" if p > 0 else "-") * abs(p)
            paired = set()
            for j in range(1, n+1):
                d = check.reflect(p, j)
                self.assertEqual(check.route(first, d["q"])[a][-1], 0)
                if j < n:
                    self.assertEqual(check.route(first, d["other"])[b][-1], 0)
                    paired.add(d["other"])
                else:
                    self.assertIsNone(d["other"])
            self.assertEqual(len(paired), n-1)

    def test_receipt(self):
        valid = example()
        self.assertEqual(check.verify(json.dumps(valid))["firstFailure"], 14)
        for section, key, wrong in [
            ("claim", "start", False), ("claim", "firstFailure", 12),
            ("counterexample", "a", "18756508"), ("path", "a", [0]),
            ("fold", "hit", 4), ("observation", "a", 86), ("observation", "steps", 7.0),
            ("path", "p", "++++++"), ("claim", "relation", "other"),
        ]:
            sample = copy.deepcopy(valid)
            sample[section][key] = wrong
            with self.assertRaises(ValueError):
                check.verify(json.dumps(sample))
        for payload in ["not JSON", "[]", "{}" * 20000, '{"k":0,"k":1}',
                        json.dumps(dict(valid, extra=True)), json.dumps(dict(valid, fold=None))]:
            with self.assertRaises(ValueError):
                check.verify(payload)
        for bad in [True, 2.5, -1, 29, 500000]:
            with self.assertRaises(ValueError):
                check.observation(bad)
        with self.assertRaises(ValueError):
            check.reflect(7, 44)
        with self.assertRaises(ValueError):
            check.reflect(9, 1)


if __name__ == "__main__":
    unittest.main()

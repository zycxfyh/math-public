"""Regression and independent enumeration for the finite clock catalogue."""

import itertools
import json
import math
import unittest

from atlas.echo import dials


class ClockCensus(unittest.TestCase):
    def test_orbits_and_witnesses(self):
        totals = [0, 0, 0, 0, 0, 0]
        for n in dials.SIZES:
            pairs = set(itertools.combinations(range(1, n//2+1), 2))
            family = dials.family(n)
            self.assertEqual(pairs, set().union(*(set(orbit) for _, orbit in family)))
            self.assertEqual(len(pairs), sum(len(orbit) for _, orbit in family))
            for rep, orbit in family:
                self.assertEqual(rep, min(orbit))
                for pair in orbit:
                    self.assertTrue(any(dials.scale(n, pair, u) == rep for u in range(1, n)
                                        if math.gcd(n, u) == 1))
            self.assertIsNone(dials.probe(n, 17)["witness"])
            one, two = (dials.plan(n, budget) for budget in (1, 2))
            for plan in (one, two):
                self.assertIsNone(dials.probe(n, *plan["steps"])["witness"])
                self.assertIsNotNone(plan["lastFailure"]["witness"])
                self.assertEqual(list(dials.candidates(plan["budget"]))[plan["rejected"]],
                                 tuple(plan["steps"]))
            row = [len(pairs), len(family), int(not dials.probe(n, 7)["witness"]),
                   int(max(two["steps"]) < max(one["steps"])), max(one["steps"]), max(two["steps"])]
            totals = [a+b for a, b in zip(totals, row)]
        self.assertEqual(totals, [2596, 216, 10, 11, 187, 163])

    def test_counts(self):
        for n in [9, 15, 21, 25, 45, 51]:
            for (a, b), _ in dials.family(n):
                for k in range(6):
                    expected = sum(sum(w) % n == 0 for w in itertools.product((a, -a, b, -b), repeat=k))
                    self.assertEqual(dials.returns(n, (a, b), k), expected)
        self.assertEqual([dials.probe(21, k)["groups"] for k in [6, 7, 8]], [7, 9, 8])
        self.assertEqual(dials.probe(21, 8)["witness"]["same"], ["6020"])
        self.assertEqual(dials.probe(25, 7)["witness"],
                         dict(left=[1, 7], right=[1, 10], same=["140"], splitAt=5, splitCounts=["0","2"]))
        self.assertEqual(dials.plan(25, 1)["steps"], [9])
        self.assertEqual(dials.plan(25, 2)["steps"], [5, 6])
        self.assertEqual(dials.plan(45, 1)["steps"], [15])
        self.assertEqual(dials.plan(45, 2)["steps"], [9, 10])
        self.assertEqual(dials.plan(51, 2)["steps"], [17])

    def test_records(self):
        question = dials.probe(25, 7)
        result = dials.verify(json.dumps(question))
        self.assertTrue(result["valid"])
        self.assertFalse(result["separates"])
        question["witness"] = None
        for bad in [json.dumps(question), "[]", "null", "{"*33000, '{"n":9,"n":25}',
                    '{"n":9,"steps":[true]}', '{"n":9,"steps":null}', '{"n":9,"steps":[4,4]}']:
            with self.assertRaises(ValueError):
                dials.verify(bad)
        self.assertTrue(dials.verify(json.dumps(dials.probe(25, 6, 5)))["separates"])
        for args in [(24, 7), (21, True), (21, 9, 9), (51, 29), (21, 1, 2, 3), (9,), (21., 4)]:
            with self.assertRaises(ValueError):
                dials.probe(*args)
        with self.assertRaises(ValueError):
            dials.plan(25, True)
        with self.assertRaises(ValueError):
            dials.plan(25, 3)

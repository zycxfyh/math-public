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

    def test_first_uniform_length(self):
        self.assertEqual(next(k for k in range(1, 29) if dials.sweep(k)["solved"] == 22), 17)
        for k in range(18):
            counts = [dials.returns(51, (1, a), k) for a in (16, 18)]
            if k == 17:
                self.assertEqual(counts, [87380, 87382])
            else:
                self.assertEqual(counts[0], counts[1])
        for ks in [(7,), (17,), (6, 5)]:
            record = dials.sweep(*ks)
            result = dials.verify(json.dumps(record))
            self.assertEqual(result["solved"], record["solved"])
            self.assertEqual(result["tested"], 22)
            self.assertTrue(result["replay"]["zh"].endswith("#sweep"))
            record["scores"][0]["groups"] += 1
            with self.assertRaises(ValueError):
                dials.verify(json.dumps(record))

    def test_first_difference(self):
        for cap, m in [(0, 7), (6, 7), (7, 13), (17, 19), (18, 19), (19, 25), (126, 127)]:
            row = dials.horizon(cap)
            self.assertEqual(row["splitAt"], m)
            self.assertEqual(row["jumps"], [[1, m-1], [1, m+1]])
            self.assertEqual(row["n"], 3*m)
            self.assertEqual(row["splitCounts"], [str(2*sum(math.comb(m, j) for j in range(i, m+1, 3)))
                                                  for i in (1, 2)])
            self.assertEqual(len(row["tiedCounts"]), m)
            result = dials.verify(json.dumps(row))
            self.assertTrue(result["replay"]["en"].endswith(f"limit={cap}&at={m}#horizon"))
            row["splitCounts"].reverse()
            with self.assertRaises(ValueError):
                dials.verify(json.dumps(row))
        self.assertEqual(dials.horizon(17)["tiedCounts"][-1], "4248512840")
        for cap in [-1, True, 127, "17", 1.0]:
            with self.assertRaises(ValueError):
                dials.horizon(cap)
        for bad in [dict(dials.horizon(0), limit=False), dict(dials.horizon(17), n=57.0),
                    dict(dials.sweep(7), solved=True), dict(dials.sweep(7), steps="7"),
                    dict(dials.sweep(7), schema="foreign"), dict(dials.sweep(7), extra=1)]:
            with self.assertRaises(ValueError):
                dials.verify(json.dumps(bad))

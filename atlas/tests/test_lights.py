"""Exhaustive cross-checks for the eighteen boards in The Seventh Light."""

import json
import re
import unittest
from html import unescape
from collections import Counter
from itertools import combinations
from pathlib import Path

from atlas.cover_census import traces
from atlas.cube import intersection
from atlas.lights import puzzle as game
from atlas.lights.plate import STATES


class SeventhLight(unittest.TestCase):
    def test_rectangle_rule_and_its_limit(self):
        self.assertEqual(len(game.RULES), 400)
        self.assertEqual(len({p | q for p, q in game.RULES.items()}), 100)
        # Enumerate all proper nonempty rectangle-closed sets. Check every
        # unordered pair against the independent hyperplane classification.
        closed = {m for m in range(1, 65535) if all(m & p != p or m & q for p, q in game.RULES.items())}
        real = traces()
        self.assertTrue(real < closed)
        self.assertEqual(Counter(m.bit_count() for m in closed-real), {4: 40, 5: 16, 8: 10})
        seed = game.mask([0, 3, 5, 6])
        self.assertIn(seed, closed-real)
        self.assertEqual([m for m in real if m & seed == seed], [255])
        selected = game.catalog()
        self.assertTrue(closed.isdisjoint(selected))
        pairs = {s: [] for s in selected}
        for a, b in combinations(sorted(closed), 2):
            if (a | b) in pairs:
                pairs[a | b].append((a, b))
        self.assertTrue(all(rows == [selected[s]] for s, rows in pairs.items()))

    def test_boards_and_proof_instances(self):
        catalog, classes = game.catalog(), game.classes()
        self.assertEqual(len(catalog), 4080)
        self.assertEqual(Counter(s.bit_count() for s in catalog), {7: 2160, 9: 1440, 10: 480})
        self.assertEqual(Counter((x & y).bit_count() for x, y in catalog.values()), {1: 3600, 2: 480})
        self.assertEqual(Counter(s.bit_count() for s in classes), {7: 8, 9: 7, 10: 3})
        self.assertEqual(sum(map(len, classes.values())), len(catalog))
        self.assertEqual(set().union(*classes.values()), set(catalog))
        text = (Path(game.__file__).parent / "SeventhLight.lean").read_text(encoding="utf8")
        rows = re.findall(r"theorem board_(\w{4}) : Certified (0x\w+) (0x\w+) (0x\w+) := by\s+"
                          r"refine ⟨\?_, ⟨([-\d, ]+)⟩, ⟨([-\d, ]+)⟩, by decide⟩", text)
        self.assertEqual([r[0] for r in rows], list(map(game.code, classes)))
        for name, board, a, b, u, v in rows:
            target = int(board, 16)
            self.assertEqual(name, game.code(target))
            self.assertEqual((int(a, 16), int(b, 16)), catalog[target])
            self.assertEqual(tuple(intersection(list(map(int, eq.split(",")))) for eq in (u, v)),
                             catalog[target])

    def test_unpinned_shared_lights(self):
        examples = Counter()
        for s in game.catalog():
            rows = game.solutions(s)
            examples[s.bit_count(), len(rows)] += 1
            for a, b in rows:
                state = game.play(game.code(s), game.bits(a), game.bits(b))
                self.assertTrue(state["solved"] and state["bonus"])
                self.assertEqual((a | b).bit_count(), {7: 6, 9: 7, 10: 8}[s.bit_count()])
        self.assertEqual(examples, {(7, 1): 2160, (9, 4): 1440, (10, 1): 480})

    def test_linked_markdown_boards(self):
        here = Path(game.__file__).parent
        for lang, story in [("en", "PLAY.md"), ("zh", "PLAY.zh-CN.md")]:
            text = unescape((here / story).read_text(encoding="utf8"))
            anchors = set(re.findall(r'<a name="([a-z]+)">', text))
            self.assertEqual(anchors, set(STATES))
            self.assertEqual(anchors, set(re.findall(r'\]\(#([a-z]+)\)', text)))
            for key, (a, b) in STATES.items():
                row = game.play("0357", a, b)
                url = game.links(row)[lang]
                if key == "six":
                    url = url.replace("#board", "&turn=b#board")
                self.assertIn(f'<a href="{url}"><img src="boards/{key}.svg"', text)
            self.assertTrue(game.play("0357", *STATES["eight"])["bonus"])
            normal = game.play("0357", *STATES["zero"])
            self.assertTrue(normal["solved"] and not normal["bonus"])

    def test_replay_and_rejections(self):
        self.assertEqual(game.close(game.mask([2, 4, 6])), 0x55)
        self.assertEqual(game.play("0357", [0, 1, 2])["spill"], [3])
        ordinary = game.play("0357", [0, 2, 4, 6], [1, 8, 9])
        self.assertEqual(game.hint("0357", **ordinary["pins"]),
                         dict(operation="remove", lamp=0, color="a", edits=1))
        self.assertTrue(ordinary["solved"] and not ordinary["bonus"])
        result = game.verify(json.dumps(ordinary))
        self.assertTrue(result["valid"] and result["replay"]["zh"].endswith("a=0055&b=0302#board"))
        for change in [dict(solved=1), dict(bonus=True), dict(lit={}), dict(extra=0), dict(board="ffff"),
                       dict(pins={"a": [2, 4, 6], "b": [1, 8, 9]}), dict(schema="foreign")]:
            with self.assertRaises(ValueError):
                game.verify(json.dumps(ordinary | change))
        for text in ["{", "[]", "lights.json", '{"a":1,"a":2}', " "*8193, "null", "["*1800]:
            with self.assertRaises(ValueError):
                game.verify(text)
        for args in [("357", [], []), ("0357", [2, 4, 4], []), ("0357", [0], [0]),
                     ("0357", [True], []), ("0357", [1, 3], []), ("0357", [-1], []),
                     ("0357", [16], []), ("0357", [0, 1, 2, 4, 6], []), ("0357", "1", [])]:
            with self.assertRaises(ValueError):
                game.play(*args)

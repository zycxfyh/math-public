"""No Lean process or network access. Model a diamond and an isolated node."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from zipfile import ZipFile

from catalog import CATALOGUE, result_delta, select
from incremental import environment, fingerprints, member, remaining, restore, save


class Targets(TestCase):
    groups = {"erdos962-finite", "p029-imm-split3", "p070-connected-six/threshold658"}
    a = {"file": "erdos962-finite/Original962.lean", "declaration": "A", "axioms": []}
    b = {"file": "p029-imm-split3/SplitThreeOriginalFinal.lean", "declaration": "B", "axioms": []}

    def choose(self, old, new):
        changes = result_delta(self.groups, {"status": {"main_results": old}},
                               {"status": {"main_results": new}})
        return select(self.groups, [CATALOGUE], changes)

    def test_catalogue_changes(self):
        a, b = self.a, self.b
        self.assertEqual(self.choose([a, b], [b, a]), set())
        self.assertEqual(self.choose([a, b], [dict(a, axioms=["propext"]), b]), {"erdos962-finite"})
        self.assertEqual(self.choose([a, b], [a]), {"p029-imm-split3"})
        self.assertEqual(self.choose([a], [dict(a, file=b["file"])]),
                         {"erdos962-finite", "p029-imm-split3"})
        self.assertEqual(self.choose([dict(a, file="gone.lean")], [b]), self.groups)
        self.assertEqual(select(self.groups, [CATALOGUE]), self.groups)
        self.assertEqual(select(self.groups, ["ci/test_incremental.py", "ci/README.md"]), set())

    def test_change_union_and_full_fallback(self):
        changed = [CATALOGUE, "lean/p070-connected-six/threshold658/ThresholdAudit.lean"]
        self.assertEqual(select(self.groups, changed, {"erdos962-finite"}),
                         {"erdos962-finite", "p070-connected-six/threshold658"})
        self.assertEqual(select(self.groups, changed+["ci/incremental.py"], set()), self.groups)
        self.assertEqual(result_delta(self.groups, {}, {}), self.groups)


class Reuse(TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.snapshot = self.root / "objects.zip"
        self.graph = {"A": [], "B": ["A"], "C": ["A"], "D.Main": ["B", "C"], "E": []}
        self.files = {}
        for name in self.graph:
            src = self.files[name] = self.root / member(name, ".lean")
            src.parent.mkdir(parents=True, exist_ok=True)
            src.write_text(name)
            src.with_suffix(".olean").write_text("obj " + name)
        (self.root / "C.olean.private").write_text("private part")
        self.env = environment("demo", ["compiler", "mathlib"], None, [])
        save(self.snapshot, self.root, self.keys())

    def keys(self):
        return fingerprints(self.files, self.graph, self.env)

    def test_hit_restores_only_compiler_products(self):
        out = self.root / "restored"
        hits = restore(self.snapshot, out, self.keys(), self.graph)
        self.assertEqual(hits, self.graph.keys())
        self.assertEqual(remaining(self.graph, hits), {})
        self.assertEqual((out / "C.olean.private").read_text(), "private part")
        self.assertFalse(list(out.rglob("*.lean")))
        self.assertEqual(restore(None, out, self.keys(), self.graph), set())

    def test_one_leaf_or_shared_input_changes(self):
        self.files["B"].write_text("new B")
        hits = restore(self.snapshot, self.root / "x", self.keys(), self.graph)
        self.assertEqual(hits, {"A", "C", "E"})
        self.assertEqual(remaining(self.graph, hits), {"B": [], "D.Main": ["B"]})
        self.files["A"].write_text("new root")
        self.assertEqual(restore(self.snapshot, self.root / "y", self.keys(), self.graph), {"E"})

    def test_toolchain_flags_or_dependency_edges_change(self):
        for i, env in enumerate([environment("demo", ["new", "mathlib"], None, []),
                                 environment("demo", ["compiler", "mathlib"], None, ["-Dfoo"])]):
            self.assertEqual(restore(self.snapshot, self.root / str(i),
                                     fingerprints(self.files, self.graph, env), self.graph), set())
        self.graph["B"] = ["E"]
        self.assertEqual(restore(self.snapshot, self.root / "z", self.keys(), self.graph),
                         {"A", "C", "E"})

    def test_bad_object_drops_descendants_and_corrupt_snapshot_rebuilds(self):
        with ZipFile(self.snapshot) as z:
            files = {p: z.read(p) for p in z.namelist()}
        files["C.olean.private"] = b"bad"
        files["../rogue"] = b"never extract"
        with ZipFile(self.snapshot, "w") as z:
            for name, data in files.items():
                z.writestr(name, data)
        out = self.root / "x"
        hits = restore(self.snapshot, out, self.keys(), self.graph)
        self.assertEqual(hits, {"A", "B", "E"})
        self.assertFalse((out / "C.olean").exists())
        self.assertFalse((self.root / "rogue").exists())
        self.snapshot.write_bytes(b"truncated")
        self.assertFalse(restore(self.snapshot, self.root / "y", self.keys(), self.graph))

    def test_incomplete_build_is_never_published(self):
        old = self.snapshot.read_bytes()
        (self.root / "E.olean").unlink()
        with self.assertRaises(FileNotFoundError):
            save(self.snapshot, self.root, self.keys())
        self.assertEqual(self.snapshot.read_bytes(), old)

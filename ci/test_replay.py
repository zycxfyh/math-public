"""Lightweight workflow checks. These tests never invoke a Lean executable."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import subprocess

from catalog import Group, NCI3, NCI4, select
from replay import audit, consumer, dependencies, run_lean, verify_report


class Selection(TestCase):
    groups = {NCI3, NCI4, "p070-connected-six", "p070-connected-six/threshold1204"}

    def test_shared_and_nonproof_changes(self):
        self.assertEqual(select(self.groups, ["README.md"]), set())
        for name in ["ci/replay.py", "lean/formalization.yaml", ".github/workflows/lean.yml"]:
            self.assertEqual(select(self.groups, [name]), self.groups)

    def test_dependencies_and_isolated_derivatives(self):
        self.assertEqual(select(self.groups, ["lean/nci-height3/A.lean"]), {NCI3, NCI4})
        folder = "p070-connected-six/threshold1204"
        self.assertEqual(select(self.groups, [f"lean/{folder}/ThresholdAudit.lean"]), {folder})
        self.assertEqual(select(self.groups, ["lean/removed/Foo.lean"]), self.groups)

    def test_import_closure(self):
        with TemporaryDirectory() as d:
            root = Path(d)
            a, b = root / "A.lean", root / "B.lean"
            a.write_text("import B\npublic import Mathlib.Data.Set.Basic\n")
            b.write_text("import Init\n")
            self.assertEqual(dependencies({"A": a, "B": b}),
                             ({"A": ["B"], "B": []}, {"Mathlib.Data.Set.Basic"}))
            with self.assertRaises(ValueError):
                dependencies({"A": a})


class Checks(TestCase):
    def test_consumer_checks_the_defining_module(self):
        src = consumer({"Example.a": "Base", "b": "Derived"})
        self.assertIn("(`Example.a, `Base)", src)
        self.assertIn("(`b, `Derived)", src)
        self.assertIn("env.getModuleIdxFor? declName", src)
        self.assertIn("env.getModuleIdx? modName", src)
        self.assertIn("unless owner.toNat == expected.toNat", src)

    def test_reports(self):
        expected = {"A.t": {"propext"}, "B.z": set()}
        good = "'A.t' depends on axioms: [propext]\n'B.z' does not depend on any axioms\n"
        verify_report(expected, good)
        for bad in ["", good + good, good.replace("propext", "sorryAx"),
                    good.replace("propext", "Quot.sound"), good.replace("B.z", "X.y")]:
            with self.assertRaises(ValueError):
                verify_report(expected, bad)

    @patch("replay.sp.run")
    def test_incomplete_source_and_failed_compiler(self, run):
        for code, log in [(0, "declaration uses 'sorry'"), (1, "compile failed")]:
            run.return_value = subprocess.CompletedProcess([], code, log)
            with self.assertRaises(RuntimeError):
                run_lean(["A.lean"], Path("."))

    @patch("replay.sp.run")
    def test_never_start_unscoped_checker(self, run):
        with self.assertRaises(ValueError):
            audit(Path("."), Group("empty"))
        run.assert_not_called()

    @patch("replay.sp.run")
    def test_failed_checker_is_fatal(self, run):
        def fake(cmd, **opts):
            if cmd[0] == "lean":
                return subprocess.CompletedProcess(cmd, 0, "'A.t' does not depend on any axioms\n")
            if cmd[0] == "leanexport":
                self.assertEqual(cmd, ["leanexport", "A", "--", "A.t"])
                opts["stdout"].write(b"mock export")
                return
            self.assertEqual(cmd, ["leanchecker", "--from-export", "checked.export"])
            self.assertTrue(opts["check"])
            raise subprocess.CalledProcessError(1, cmd)
        run.side_effect = fake
        with TemporaryDirectory() as tmp, self.assertRaises(subprocess.CalledProcessError):
            audit(Path(tmp), Group("test", results={"A.t": frozenset()}, owners={"A.t": "A"}))

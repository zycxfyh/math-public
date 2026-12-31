"""UNRUN additional controls against the sealed v2 candidate.
Pure Python planner tests; genuine native fixture remains separate."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
from incremental import environment


class CompileBoundaryHardening(TestCase):
    def setUp(self):
        t = TemporaryDirectory()
        self.addCleanup(t.cleanup)
        self.root = Path(t.name)
        self.ci = self.root / "ci"
        self.ci.mkdir()
        (self.root / ".github/workflows").mkdir(parents=True)
        (self.root / ".github/workflows/lean.yml").write_text("name: replay\n")
        (self.ci / "incremental.py").write_text("# trusted compile code")
        (self.ci / "plan.py").write_text("# planner")
        self.addCleanup(patch.stopall)
        patch("incremental.__file__", str(self.ci / "incremental.py")).start()

    def env(self):
        return environment("family", ("lean", "mathlib"), None, ())

    def test_unknown_non_python_bytes_affect_compile_key(self):
        before = self.env()
        p = self.ci / "helper.json"
        p.write_text('{"source":1}')
        added = self.env()
        self.assertNotEqual(before, added)
        p.write_text('{"source":2}')
        self.assertNotEqual(added, self.env())

    def test_nested_non_python_bytes_affect_compile_key(self):
        p = self.ci / "resources" / "settings.toml"
        p.parent.mkdir()
        p.write_text("value=1")
        before = self.env()
        p.write_text("value=2")
        self.assertNotEqual(before, self.env())

    def test_symlink_directory_fails_even_if_no_python_file(self):
        target = self.root / "other"
        target.mkdir()
        (target / "input.json").write_text("{}")
        try:
            (self.ci / "hidden").symlink_to(target, target_is_directory=True)
        except OSError as exc:
            self.skipTest(f"Symlink fixture unavailable on this host: {exc}")
        with self.assertRaisesRegex(ValueError, "symlink"):
            self.env()

    def test_symlink_excluded_planner_still_fails(self):
        target = self.root / "other.py"
        target.write_text("# outside planner")
        p = self.ci / "plan.py"
        p.unlink()
        try:
            p.symlink_to(target)
        except OSError as exc:
            self.skipTest(f"Symlink fixture unavailable on this host: {exc}")
        with self.assertRaisesRegex(ValueError, "symlink"):
            self.env()

    def test_aliased_builtin_import_fails(self):
        (self.ci / "unknown_helper.py").write_text(
            "import builtins as b\nb.__import__('plan')\n")
        with self.assertRaisesRegex(ValueError, "planner boundary"):
            self.env()

    def test_actual_planner_still_excluded(self):
        before = self.env()
        (self.ci / "plan.py").write_text("# revised isolated planner")
        self.assertEqual(before, self.env())

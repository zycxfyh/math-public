"""Lightweight workflow checks. These tests never invoke a Lean executable."""
from pathlib import Path
import hashlib
import json
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import subprocess

from catalog import Group, NCI3, NCI4, catalog, is_manifest
from plan import select
from replay import audit, consumer, dependencies, run_lean, verify_report, navigation_imports
from toolchain import standalone_version, version


class Selection(TestCase):
    groups = {NCI3, NCI4, "p070-connected-six", "p070-connected-six/threshold1204"}

    def test_shared_and_nonproof_changes(self):
        self.assertEqual(select(self.groups, ["README.md"]), set())
        for name in ["ci/replay.py", "lean/formalization.yaml", ".github/workflows/lean.yml"]:
            self.assertEqual(select(self.groups, [name]), self.groups)

    def test_generated_lean_guide_does_not_schedule_replay(self):
        # Atlas separately checks the generated guide against the catalogue.
        self.assertTrue((Path(__file__).resolve().parents[1] / "lean/README.md").is_file())
        self.assertEqual(select(self.groups, ["lean/README.md"]), set())
        self.assertEqual(select(self.groups, ["lean/README.md", "lean/nci-height3/A.lean"]),
                         {NCI3, NCI4})
        self.assertEqual(select(self.groups, ["lean/README.md", "lean/formalization.yaml"],
                                {"p070-connected-six"}), {"p070-connected-six"})

    def test_generated_lean_guide_exemption_is_exact_and_regular(self):
        for shared in ["lean/UNKNOWN.md", "lean/lean-toolchain", "lean/PIN.txt",
                       "ci/catalog.py", "lean/formalization.yaml"]:
            self.assertEqual(select(self.groups, ["lean/README.md", shared]), self.groups)
        with TemporaryDirectory() as tmp, patch("catalog.ROOT", Path(tmp)):
            path = Path(tmp) / "lean/README.md"
            path.parent.mkdir()
            # A deletion or type change is not ordinary generated-guide churn.
            self.assertEqual(select(self.groups, ["lean/README.md"]), self.groups)
            path.mkdir()
            self.assertEqual(select(self.groups, ["lean/README.md"]), self.groups)
            path.rmdir()
            other = path.parent / "other.md"
            other.write_text("ordinary", encoding="utf8")
            try:
                path.symlink_to(other)
            except OSError:
                # On unprivileged Windows, symlink creation may be unavailable.
                return
            self.assertEqual(select(self.groups, ["lean/README.md"]), self.groups)

    def test_dependencies_and_isolated_derivatives(self):
        self.assertEqual(select(self.groups, ["lean/nci-height3/A.lean"]), {NCI3, NCI4})
        folder = "p070-connected-six/threshold1204"
        self.assertEqual(select(self.groups, [f"lean/{folder}/ThresholdAudit.lean"]), {folder})
        self.assertEqual(select(self.groups, ["lean/removed/Foo.lean"]), self.groups)

    def test_nested_project_boundaries(self):
        parent = "p036-rank5-squarezero"
        q0 = f"{parent}/q0-native-435"
        mod3 = "p070-connected-six/threshold648-mod3"
        ulam = "p073-ulam-n5"
        groups = self.groups | {parent, q0, mod3, ulam}
        self.assertEqual(select(groups, [f"lean/{q0}/IndependentAudit.lean"]), {q0})
        self.assertEqual(select(groups, [f"lean/{mod3}/ThresholdAudit.lean"]), {mod3})
        self.assertEqual(select(groups, [f"lean/{ulam}/n6/UlamBound.lean"]), {ulam})
        self.assertEqual(version(parent), "4.38.0-rc2")
        self.assertEqual(version(q0), "4.35.0")

    def test_unknown_standalone_revision_is_rejected(self):
        with TemporaryDirectory() as tmp:
            pin = Path(tmp) / "PIN.txt"
            pin.write_text("Lean v4.35.0 unknown\nMathlib unknown\n")
            with self.assertRaises(ValueError):
                standalone_version(pin)

    def test_public_qualifications_pin_both_revisions(self):
        for name in ("p042-sl23-diameter", "p058-multipartite-paired-paths",
                     "p074-claw-seed-bound", "p111-forbidden-sum-matching"):
            with self.subTest(name=name):
                self.assertEqual(version(name), "4.35.0")

    def test_untrusted_or_ambiguous_qualification_is_rejected(self):
        with TemporaryDirectory() as tmp, patch("toolchain.LEAN", Path(tmp)):
            from toolchain import PINS
            root = Path(tmp) / "example"
            root.mkdir()
            record = root / "P001-PUBLIC-VERIFICATION.json"
            sums = root / "SHA256SUMS"
            _, lean, mathlib = PINS["4.35.0"]
            pin = dict(lean="4.35.0", lean_commit=lean, mathlib_commit=mathlib)

            def write(data):
                record.write_text(json.dumps({"pin": data}), encoding="utf8")
                return hashlib.sha256(record.read_bytes()).hexdigest() + "  " + record.name + "\n"

            for field in pin:
                sums.write_text(write({**pin, field: "unknown"}))
                with self.assertRaises(ValueError):
                    version("example")
            text = write(pin)
            with self.assertRaises(ValueError):
                version("example")
            sums.write_text(text)
            self.assertEqual(version("example"), "4.35.0")
            (root / "P002-PUBLIC-VERIFICATION.json").write_bytes(record.read_bytes())
            with self.assertRaises(ValueError):
                version("example")

    def test_phase_and_historical_manifests(self):
        for phase in ("SATURATION", "CUBIC", "K3SIX", "REALPOWER", "ALL-EXPONENT-ARGMAX",
                      "CUT-DEFECT", "ALL-SHORE-FIVE-HALVES", "FIVE-HALVES-SHARP"):
            self.assertTrue(is_manifest(f"{phase}-SHA256SUMS"))
        for historical in ("CUBIC-DEPENDENCIES-SHA256SUMS", "K3SIX-CANDIDATE-SHA256SUMS",
                           "UPSTREAM_SHA256SUMS.txt", "ANALYTIC-BASE-OBJECTS.sha256",
                           "MIDDLE-TEST-DEPENDENCIES-SHA256SUMS", "OLD-CANDIDATE-PART-SHA256SUMS"):
            self.assertFalse(is_manifest(historical))

    def test_published_coding_modules(self):
        name = "first-nonzero-half-code"
        group = catalog()[name]
        self.assertEqual(version(name), "4.35.0")
        self.assertEqual(group.files["HLOrbitGridAudit"].parent.name, "grid-nogo-435")
        self.assertEqual(group.files["PreimageChecks.HLOrbitGridAudit"].parent.name, name)
        self.assertNotIn("PreimageChecks.HLOrbitGridAudit", group.owners.values())
        self.assertIn("HLOrbitGridAudit", group.owners.values())
        graph, _ = dependencies(group.files, header=navigation_imports)
        self.assertFalse(any("HLOrbitGridAudit" in deps for deps in graph.values()))
        self.assertIn("HLHalfForwardCode", graph["HLHalfReverseCode"])
        self.assertIn("HLOrbitGridOriginal", graph["HLHalfReverseTwo"])
        self.assertIn("HLHalfReverseTwoLower", graph["HLHalfRealConstants"])
        self.assertEqual(select({name, NCI3}, [f"lean/{name}/grid-nogo-435/HLOrbitGridOriginal.lean"]),
                         {name})

    def test_standalone_coding_pin_must_match_the_selected_toolchain(self):
        with TemporaryDirectory() as tmp, patch("toolchain.LEAN", Path(tmp)):
            root = Path(tmp) / "first-nonzero-half-code"
            root.mkdir()
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n")
            (root / "MATHLIB_PIN.txt").write_text("0" * 40 + "\n")
            with self.assertRaises(ValueError):
                version(root.name)

    def test_import_closure(self):
        with TemporaryDirectory() as d:
            root = Path(d)
            a, b = root / "A.lean", root / "B.lean"
            a.write_text("module\nimport B\npublic import Mathlib.Data.Set.Basic\n")
            b.write_text("import Init\n")
            self.assertEqual(dependencies({"A": a, "B": b}, header=navigation_imports),
                             ({"A": ["B"], "B": []}, {"Mathlib.Data.Set.Basic"}))
            with self.assertRaises(ValueError):
                dependencies({"A": a}, header=navigation_imports)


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

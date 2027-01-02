"""Source navigation admission, never a replacement for Lean replay."""
import json
import unittest
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from atlas import data


class GeneratedInstances(unittest.TestCase):
    def setUp(self):
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.owner = "test-owner"
        self.base = self.root / "lean" / self.owner
        self.phase = self.base / "append-only-example"
        self.phase.mkdir(parents=True)
        self.sidecar = self.phase / "ATLAS-GENERATED-INSTANCES.json"
        self.file = self.base / "Example.lean"
        self.path = self.file.relative_to(self.root).as_posix()
        self.file.write_text("namespace Test\ninstance : Decidable True := inferInstance\ninstance (x : Nat) : Decidable (x = x) := inferInstance\ndef named := 1\nend Test\n", encoding="utf-8", newline="\n")
        self.source_hash = sha256(self.file.read_bytes()).hexdigest()
        self.name = "Test.instDecidableTrue"
        self.receipt = dict(status="NATIVE_WINDOWS_PASS", native_verification_sha256="a" * 64,
                            native_source_zip_sha256="b" * 64,
                            new_sources=[dict(file=self.file.name, sha256=self.source_hash, bytes=self.file.stat().st_size)])
        self.receipt_path = self.phase / "NATIVE-PROOF-RECEIPT.json"
        self.write(self.receipt_path, self.receipt)
        self.receipt_hash = sha256(self.receipt_path.read_bytes()).hexdigest()
        self.projection = self.phase / "EXAMPLE-PUBLIC-VERIFICATION.json"
        self.row = dict(declaration=self.name, file=self.path.removeprefix("lean/"), axioms=[], sorry_count=0)
        self.write(self.projection, dict(native_receipt_sha256=self.receipt_hash,
                   native_source_zip_sha256="b"*64, new_results=[dict(self.row, file=self.file.name, source_sha256=self.source_hash)]))
        self.entry = dict(name=self.name, module="Example", file="Example.lean", source_sha256=self.source_hash,
                          ilean_sha256="c"*64, line=2, range=[1,0,1,42,1,0,1,8], kind="instance")
        self.nav = dict(schema="native-generated-instance-navigation-v1", owner=self.owner,
                        native_receipt_sha256=self.receipt_hash, native_verification_sha256="a"*64,
                        native_source_zip_sha256="b"*64, rows=[self.entry])
        self.write(self.sidecar, self.nav)
        self.key = self.sidecar.relative_to(self.root).as_posix()
        self.pin = sha256(self.sidecar.read_bytes()).hexdigest()
        self.root_patch = patch.object(data, "ROOT", self.root)
        self.lean_patch = patch.object(data.proofs, "LEAN", self.root / "lean")
        self.root_patch.start(); self.lean_patch.start()
        self.addCleanup(self.root_patch.stop); self.addCleanup(self.lean_patch.stop)
        data.source_lines.cache_clear()
        self.addCleanup(data.source_lines.cache_clear)

    def write(self, path, obj):
        path.write_text(json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n", encoding="utf-8", newline="\n")

    def load(self, pin=None, rows=None):
        with patch.object(data, "GENERATED_INSTANCE_RECEIPTS", {self.key: self.pin if pin is None else pin}):
            return data.generated_instances([self.row] if rows is None else rows)

    def repin(self):
        self.write(self.sidecar, self.nav)
        return sha256(self.sidecar.read_bytes()).hexdigest()

    def test_admitted_anonymous_instance_and_named_locator(self):
        located = self.load()
        self.assertEqual(data.locate(self.name, self.path, located), (2, "instance : Decidable True := inferInstance"))
        self.assertEqual(data.locate("Test.named", self.path, located), (4, "def named := 1"))
        with self.assertRaises(ValueError):
            data.locate(self.name, self.path)

    def test_missing_sidecar_fails_at_lookup(self):
        self.sidecar.unlink()
        with self.assertRaises(ValueError):
            data.locate(self.name, self.path, self.load())

    def test_digest_rejects_swapped_anonymous_line(self):
        self.entry.update(line=3, range=[2,0,2,55,2,0,2,8])
        self.repin()
        with self.assertRaises(ValueError):
            self.load()

    def test_invalid_semantics_even_with_test_pin(self):
        import copy
        for key, bad in [("kind", "theorem"), ("module", "Wrong"), ("file", "Other.lean"),
                         ("name", "Test.unknown"), ("source_sha256", "d"*64), ("line", 4),
                         ("range", [1,0,1,42,1,0,1,9]), ("ilean_sha256", "invalid")]:
            with self.subTest(key=key):
                old = self.entry[key]
                self.entry[key] = bad
                with self.assertRaises(ValueError):
                    self.load(self.repin())
                self.entry[key] = old
        self.nav["rows"].append(copy.deepcopy(self.entry))
        with self.assertRaises(ValueError):
            self.load(self.repin())

    def test_two_distinct_names_cannot_claim_same_location(self):
        other_name = "Test.instOther"
        other_row = dict(self.row, declaration=other_name)
        projection = json.loads(self.projection.read_bytes())
        projection["new_results"].append(dict(other_row, file=self.file.name, source_sha256=self.source_hash))
        self.write(self.projection, projection)
        self.nav["rows"].append(dict(self.entry, name=other_name))
        with self.assertRaises(ValueError):
            self.load(self.repin(), rows=[self.row, other_row])

    def test_actual_source_tamper_is_rejected(self):
        self.file.write_text(self.file.read_text().replace("True", "False"), encoding="utf-8")
        with self.assertRaises(ValueError):
            self.load()

    def test_registry_orphan_and_duplicate(self):
        for rows in ([], [self.row, self.row]):
            with self.assertRaises(ValueError):
                self.load(rows=rows)

    def test_receipt_tamper_and_unknown_sidecar(self):
        self.receipt_path.write_text("{}", encoding="utf-8")
        with self.assertRaises(ValueError):
            self.load()
        self.write(self.receipt_path, self.receipt)
        other = self.base / "ATLAS-GENERATED-INSTANCES.json"
        other.write_bytes(self.sidecar.read_bytes())
        with self.assertRaises(ValueError):
            self.load()

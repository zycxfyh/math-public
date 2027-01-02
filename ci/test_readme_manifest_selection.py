"""Real Git proof-README checksum-only selection and conservative fallback."""
from hashlib import sha256
import json
import unittest

import test_readme_selection as fixture
from test_readme_selection import make_repo, git, put, commit


class ManifestReadmeTests(unittest.TestCase):
    setUp = fixture.QualifiedReadmeTests.setUp
    plan = fixture.QualifiedReadmeTests.plan

    def digest(self, group, name):
        return sha256((self.repo / "lean" / group / name).read_bytes()).hexdigest()

    def manifest(self, group):
        return self.repo / "lean" / group / "SHA256SUMS"

    def cover(self, group):
        root = self.manifest(group).parent
        self.manifest(group).write_bytes(b"".join(
            f"{self.digest(group, f.name)}  {f.name}\n".encode()
            for f in sorted(root.iterdir()) if f.is_file() and f.name != "SHA256SUMS"))

    def start(self, *, owners=("alpha",), receipt="normal", extra=None):
        make_repo(self.repo)
        for group in owners:
            if receipt != "missing":
                doc = {"scope": "synthetic proof fixture",
                       "accepted_sources": [{"module": "Source", "source_sha256":
                                             self.digest(group, "Source.lean")}],
                       "sorry_count": 0}
                if receipt == "readme-hash":
                    doc["current_readme_sha256"] = self.digest(group, "README.md")
                if receipt == "readme-blob":
                    doc["readme_blob"] = git(self.repo, "hash-object",
                                              f"lean/{group}/README.md").stdout.decode().strip()
                if receipt == "manifest-name":
                    doc["scope_manifest"] = "SHA256SUMS"
                raw = json.dumps(doc)
                if receipt == "duplicate-key":
                    raw = raw[:-1] + ', "scope": "second"}'
                if receipt == "malformed":
                    raw = "["
                put(self.repo, f"lean/{group}/NATIVE-PUBLIC-VERIFICATION.json", raw)
            self.cover(group)
            if extra == "uncovered":
                put(self.repo, f"lean/{group}/uncovered.txt", "uncovered")
            if extra == "second-manifest":
                put(self.repo, f"lean/{group}/SHA256SUMS.txt",
                    self.digest(group, "Source.lean") + "  Source.lean\n")
                self.cover(group)
            if extra == "nested":
                put(self.repo, f"lean/{group}/nested/other.txt", "nested")
            if extra == "alias":
                p = self.manifest(group)
                p.write_bytes(p.read_bytes().replace(b"  Source.lean\n", b"  ./Source.lean\n"))
            if extra == "bad-old-readme":
                p = self.manifest(group)
                h = self.digest(group, "README.md").encode()
                p.write_bytes(p.read_bytes().replace(h + b"  README.md\n", b"0" * 64 + b"  README.md\n"))
        self.base = commit(self.repo, "fully qualified baseline")

    def change(self, group="alpha", *, replace_bad=False):
        p = self.manifest(group)
        old = b"0" * 64 if replace_bad else self.digest(group, "README.md").encode()
        put(self.repo, f"lean/{group}/README.md", "# Corrected explanatory scope\n")
        new = self.digest(group, "README.md").encode()
        raw = p.read_bytes()
        self.assertEqual(raw.count(old + b"  README.md\n"), 1)
        p.write_bytes(raw.replace(old + b"  README.md\n", new + b"  README.md\n"))

    def finish(self, expect=()):
        commit(self.repo, "scope correction")
        self.assertEqual(set(self.plan()), set(expect))

    def test_exact_covered_readme_and_hash_zero(self):
        self.start()
        self.change()
        self.finish()

    def test_two_independent_covered_readmes_and_navigation_zero(self):
        self.start(owners=("alpha", "beta"))
        self.change("alpha")
        self.change("beta")
        put(self.repo, "CONTENTS.md", "# Navigation only\n")
        self.finish()

    def test_covered_and_uncovered_readme_zero(self):
        self.start()
        self.change()
        put(self.repo, "lean/beta/README.md", "# Explanatory scope\n")
        self.finish()

    def test_proof_source_and_valid_hash_selects_owner(self):
        self.start()
        self.change()
        put(self.repo, "lean/alpha/Source.lean", "theorem alpha_t : True := by trivial\n")
        self.cover("alpha")
        self.finish(("alpha",))

    def test_declaration_catalogue_change_selects_owner(self):
        self.start()
        self.change()
        p = self.repo / "lean/formalization.yaml"
        doc = json.loads(p.read_text())
        doc["status"]["main_results"][0]["axioms"] = ["propext"]
        p.write_text(json.dumps(doc), encoding="utf8")
        self.finish(("alpha",))

    def test_extra_covered_file_selects_owner(self):
        self.start()
        self.change()
        put(self.repo, "lean/alpha/extra.txt", "unexpected new input")
        self.cover("alpha")
        self.finish(("alpha",))

    def test_uncovered_existing_file_does_not_qualify(self):
        self.start(extra="uncovered")
        self.change()
        self.finish(("alpha",))

    def test_manifest_path_alias_does_not_qualify(self):
        self.start(extra="alias")
        self.change()
        self.finish(("alpha",))

    def test_nested_existing_file_does_not_qualify(self):
        self.start(extra="nested")
        self.change()
        self.finish(("alpha",))

    def test_duplicate_valid_readme_line_does_not_qualify(self):
        self.start()
        self.change()
        p = self.manifest("alpha")
        line = self.digest("alpha", "README.md").encode() + b"  README.md\n"
        p.write_bytes(p.read_bytes() + line)
        self.finish(("alpha",))

    def test_duplicate_valid_source_line_does_not_qualify(self):
        self.start()
        self.change()
        p = self.manifest("alpha")
        line = self.digest("alpha", "Source.lean").encode() + b"  Source.lean\n"
        p.write_bytes(p.read_bytes() + line)
        self.finish(("alpha",))

    def test_reordered_manifest_does_not_qualify(self):
        self.start()
        self.change()
        p = self.manifest("alpha")
        p.write_bytes(b"".join(reversed(p.read_bytes().splitlines(keepends=True))))
        self.finish(("alpha",))

    def test_bad_old_readme_hash_does_not_qualify(self):
        self.start(extra="bad-old-readme")
        self.change(replace_bad=True)
        self.finish(("alpha",))

    def test_bad_new_readme_hash_rejected_before_plan(self):
        self.start()
        put(self.repo, "lean/alpha/README.md", "# Stale checksum\n")
        commit(self.repo, "stale checksum")
        self.plan(fail=True)

    def test_changed_receipt_even_with_valid_checksum_selects_owner(self):
        self.start()
        self.change()
        put(self.repo, "lean/alpha/NATIVE-PUBLIC-VERIFICATION.json", '{"scope":"new evidence"}')
        self.cover("alpha")
        self.finish(("alpha",))

    def test_receipt_bound_to_readme_hash_does_not_qualify(self):
        self.start(receipt="readme-hash")
        self.change()
        self.finish(("alpha",))

    def test_receipt_bound_to_readme_git_blob_does_not_qualify(self):
        self.start(receipt="readme-blob")
        self.change()
        self.finish(("alpha",))

    def test_receipt_mentions_current_manifest_does_not_qualify(self):
        self.start(receipt="manifest-name")
        self.change()
        self.finish(("alpha",))

    def test_malformed_receipt_does_not_qualify(self):
        self.start(receipt="malformed")
        self.change()
        self.finish(("alpha",))

    def test_duplicate_key_receipt_does_not_qualify(self):
        self.start(receipt="duplicate-key")
        self.change()
        self.finish(("alpha",))

    def test_missing_receipt_does_not_qualify(self):
        self.start(receipt="missing")
        self.change()
        self.finish(("alpha",))

    def test_dirty_worktree_does_not_qualify(self):
        self.start()
        self.change()
        commit(self.repo, "scope correction")
        put(self.repo, "untracked.txt", "dirty")
        self.assertEqual(self.plan(), ["alpha"])

    def test_head_manifest_executable_does_not_qualify(self):
        self.start()
        self.change()
        git(self.repo, "add", "-A")
        git(self.repo, "update-index", "--chmod=+x", "lean/alpha/SHA256SUMS")
        self.finish(("alpha",))

    def test_unchanged_executable_receipt_does_not_qualify(self):
        self.start()
        git(self.repo, "update-index", "--chmod=+x", "lean/alpha/NATIVE-PUBLIC-VERIFICATION.json")
        self.base = commit(self.repo, "unqualified receipt mode")
        self.change()
        self.finish(("alpha",))

    def test_unchanged_source_only_second_manifest_qualifies(self):
        # The second manifest covers only the source; the complete root
        # manifest also covers its unchanged bytes. No second doc hash changes.
        self.start(extra="second-manifest")
        self.change()
        self.finish()

    def test_changed_source_without_updated_checksum_fails_before_selection(self):
        self.start()
        self.change()
        put(self.repo, "lean/alpha/Source.lean", "theorem alpha_t : True := by trivial\n")
        commit(self.repo, "unbound source change")
        self.plan(fail=True)

    def test_malformed_current_manifest_digest_fails_before_selection(self):
        self.start()
        self.change()
        p = self.manifest("alpha")
        p.write_bytes(p.read_bytes().replace(
            self.digest("alpha", "Source.lean").encode() + b"  Source.lean\n",
            b"not-sha256  Source.lean\n"))
        commit(self.repo, "malformed checksum")
        self.plan(fail=True)

    def test_manifest_only_reorder_does_not_qualify(self):
        self.start()
        p = self.manifest("alpha")
        p.write_bytes(b"".join(reversed(p.read_bytes().splitlines(keepends=True))))
        self.finish(("alpha",))

    def test_uncommitted_rebound_document_does_not_qualify(self):
        self.start()
        self.change()
        commit(self.repo, "exact tracked scope correction")
        put(self.repo, "lean/alpha/README.md", "# Different uncommitted scope\n")
        self.cover("alpha")
        self.assertEqual(self.plan(), ["alpha"])


"""Real Git fixtures for exact complete retirement with an archival README."""
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import unittest
from unittest.mock import patch
from test_readme_selection import make_repo, git, put, commit, source

class RetiredOwnerTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="proof-retirement-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.repo = self.root / "repo"

    def start(self, extra=False, foreign=False, third=False):
        make_repo(self.repo)
        put(self.repo, "lean/alpha/PIN.txt", "historical pin\n")
        put(self.repo, "lean/alpha/PUBLIC-VERIFICATION.json", '{"scope":"historical fixture only"}\n')
        p = self.repo/"lean/alpha/SHA256SUMS"
        with p.open("ab") as f:
            for name in ("PIN.txt", "PUBLIC-VERIFICATION.json", "README.md"):
                h = hashlib.sha256((p.parent/name).read_bytes()).hexdigest()
                f.write((h+"  "+name+"\n").encode())
        if extra:
            put(self.repo, "lean/alpha/Extra.txt", "keep this file\n")
        if foreign:
            f = self.repo/"ci/catalog.py"
            f.write_text(f.read_text().replace("FOREIGN = {}",'FOREIGN = {"beta":{"alpha":("Source",)}}'),
                         encoding="utf8")
        if third:
            source(self.repo,"gamma",b"theorem gamma_t : True := trivial\n")
            put(self.repo,"lean/gamma/README.md","# gamma\n")
            f=self.repo/"lean/formalization.yaml";y=json.loads(f.read_text())
            y["status"]["main_results"].append(dict(declaration="gamma_t",file="gamma/Source.lean",axioms=[],sorry_count=0))
            f.write_text(json.dumps(y),encoding="utf8")
        self.base = commit(self.repo,"flat old owner baseline")

    def retire(self, *, redirect=True, good_link=True, extra=False):
        for name in ("Source.lean","SHA256SUMS","PIN.txt","PUBLIC-VERIFICATION.json"):
            (self.repo/"lean/alpha"/name).unlink()
        if redirect:
            sha=self.base if good_link else "0"*40
            put(self.repo,"lean/alpha/README.md",f"# Retired auxiliary scope\n\n[Historical proofs](https://github.com/zycxfyh/math-public/tree/{sha}/lean/alpha)\n")
        else:
            (self.repo/"lean/alpha/README.md").unlink()
        if extra:
            (self.repo/"lean/alpha/Extra.txt").unlink()
        f=self.repo/"lean/formalization.yaml";doc=json.loads(f.read_text())
        doc["status"]["main_results"]=[r for r in doc["status"]["main_results"] if not r["file"].startswith("alpha/")]
        f.write_text(json.dumps(doc),encoding="utf8")
        put(self.repo,"CONTENTS.md","# Active surviving scopes\n")

    def run_plan(self, *, fail=False):
        output=self.root/"output"
        env=dict(os.environ,GITHUB_EVENT_NAME="pull_request",BASE_SHA=self.base,GITHUB_OUTPUT=str(output),
                 GIT_CONFIG_NOSYSTEM="1",GIT_CONFIG_GLOBAL=os.devnull)
        for name in ("GITHUB_ACTIONS", "GITHUB_SHA", "GITHUB_EVENT_PATH", "GITHUB_REF",                      "GITHUB_BASE_REF", "GITHUB_HEAD_REF", "GITHUB_REPOSITORY"):
            env.pop(name, None)
        p=sp.run([sys.executable,"-B","ci/plan.py"],cwd=self.repo,env=env,capture_output=True)
        if fail:
            self.assertNotEqual(p.returncode,0)
            self.assertFalse(output.exists())
            return
        self.assertEqual(p.returncode,0,p.stderr.decode(errors="replace"))
        return json.loads(output.read_text().split("groups=")[-1])

    def test_exact_archival_redirect_selects_zero(self):
        self.start()
        self.retire()
        commit(self.repo,"exact retirement")
        self.assertEqual(self.run_plan(),[])

    def test_exact_retirement_with_generated_navigation_selects_zero(self):
        self.start()
        self.retire()
        put(self.repo,"lean/README.md","# generated surviving guide\n")
        commit(self.repo,"retired and generated navigation")
        self.assertEqual(self.run_plan(),[])

    def test_no_archival_redirect_selects_survivor(self):
        self.start()
        self.retire(redirect=False)
        commit(self.repo,"no redirect")
        self.assertEqual(self.run_plan(),["beta"])

    def test_wrong_archival_commit_selects_survivor(self):
        self.start()
        self.retire(good_link=False)
        commit(self.repo,"wrong pin")
        self.assertEqual(self.run_plan(),["beta"])

    def test_surviving_old_file_selects_survivor(self):
        self.start(extra=True)
        self.retire()
        commit(self.repo,"incomplete retirement")
        self.assertEqual(self.run_plan(),["beta"])

    def test_extra_old_flat_file_fully_deleted_is_qualified(self):
        self.start(extra=True)
        self.retire(extra=True)
        commit(self.repo,"complete flat retirement")
        self.assertEqual(self.run_plan(),[])

    def test_surviving_old_catalogue_row_fails_catalogue(self):
        self.start()
        self.retire()
        f=self.repo/"lean/formalization.yaml";doc=json.loads(f.read_text())
        doc["status"]["main_results"].append(dict(declaration="alpha_t",file="alpha/Source.lean",axioms=[],sorry_count=0))
        f.write_text(json.dumps(doc),encoding="utf8")
        commit(self.repo,"stale deleted row")
        self.run_plan(fail=True)

    def test_surviving_axiom_row_change_selects_survivor(self):
        self.start()
        self.retire()
        f=self.repo/"lean/formalization.yaml";doc=json.loads(f.read_text())
        doc["status"]["main_results"][0]["axioms"]=["propext"]
        f.write_text(json.dumps(doc),encoding="utf8")
        commit(self.repo,"changed surviving audit row")
        self.assertEqual(self.run_plan(),["beta"])

    def test_surviving_row_reorder_selects_all_survivors(self):
        self.start(third=True)
        self.retire()
        f=self.repo/"lean/formalization.yaml";doc=json.loads(f.read_text())
        doc["status"]["main_results"].reverse()
        f.write_text(json.dumps(doc),encoding="utf8")
        commit(self.repo,"reordered survivors")
        self.assertEqual(set(self.run_plan()),{"beta","gamma"})

    def test_catalogue_metadata_change_selects_survivor(self):
        self.start()
        self.retire()
        f=self.repo/"lean/formalization.yaml";doc=json.loads(f.read_text())
        doc["sources"]=[dict(id="other")]
        f.write_text(json.dumps(doc),encoding="utf8")
        commit(self.repo,"unrelated catalogue edit")
        self.assertEqual(self.run_plan(),["beta"])

    def test_surviving_source_and_manifest_change_selects_survivor(self):
        self.start()
        self.retire()
        source(self.repo,"beta",b"theorem beta_t : True := trivial\n-- different\n")
        commit(self.repo,"changed surviving source")
        self.assertEqual(self.run_plan(),["beta"])

    def test_registered_foreign_producer_missing_fails(self):
        self.start(foreign=True)
        self.retire()
        commit(self.repo,"deleted producer")
        self.run_plan(fail=True)

    def test_dirty_worktree_selects_survivor(self):
        self.start()
        self.retire()
        commit(self.repo,"retirement")
        put(self.repo,"untracked.txt","dirty")
        self.assertEqual(self.run_plan(),["beta"])

    def test_readme_executable_mode_selects_survivor(self):
        self.start()
        self.retire()
        git(self.repo,"add","-A")
        git(self.repo,"update-index","--chmod=+x","lean/alpha/README.md")
        commit(self.repo,"different redirect mode")
        self.assertEqual(self.run_plan(),["beta"])

    def check_dirty_redirect_not_read(self, *, symlink):
        import plan as planner
        self.start()
        self.retire()
        commit(self.repo, "retirement")
        readme = self.repo / "lean/alpha/README.md"
        if symlink:
            sentinel = self.root / "sentinel.txt"
            sentinel.write_bytes(b"never read this symlink target")
            readme.unlink()
            try:
                readme.symlink_to(sentinel)
            except OSError as err:
                self.skipTest("native symlink unavailable: " + str(err))
            self.assertTrue(readme.is_symlink())
        else:
            readme.write_bytes(b"dirty redirect")
        self.assertTrue(git(self.repo, "status", "--porcelain", "-z").stdout)
        fields = git(self.repo, "diff", "--name-status", "-z", "--no-renames",
                     self.base, "HEAD").stdout.decode().split("\0")
        statuses = list(zip(fields[0:-1:2], fields[1:-1:2]))
        original_read = Path.read_bytes
        def guarded_read(path):
            self.assertNotEqual(path, readme, "retired redirect read before worktree validation")
            return original_read(path)
        with patch.object(planner.inventory, "ROOT", self.repo), patch.object(Path, "read_bytes", guarded_read):
            self.assertEqual(planner.qualify_retired_owners({"beta": object()},
                                                           statuses, self.base, planner.inventory), set())
        self.assertEqual(self.run_plan(), ["beta"])

    def test_dirty_regular_redirect_not_read_before_validation(self):
        self.check_dirty_redirect_not_read(symlink=False)

    def test_dirty_symlink_redirect_not_read_before_validation(self):
        self.check_dirty_redirect_not_read(symlink=True)

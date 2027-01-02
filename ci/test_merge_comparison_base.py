"""Real shallow Git prospective merge provenance tests."""
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import unittest
from test_readme_selection import make_repo, git, put, commit, source


class MergeComparisonBaseTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="proof-pr-base-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.repo = self.root / "repo"
        self.checkout = self.root / "shallow"
        self.output = self.root / "output"
        self.event_path = self.root / "event.json"

    def start(self, *, semantic=False, depth=2, stale=True):
        self.old = make_repo(self.repo)
        git(self.repo, "branch", "-M", "actual-base")
        git(self.repo, "switch", "-c", "policy")
        if semantic:
            source(self.repo, "beta", b"theorem beta_t : True := trivial\n-- PR delta\n")
        else:
            path = self.repo / "ci/plan.py"
            path.write_bytes(path.read_bytes() + b"\n# planner-only delta\n")
        self.head = commit(self.repo, "PR head")
        git(self.repo, "switch", "actual-base")
        source(self.repo, "alpha", b"theorem alpha_t : True := trivial\n-- unrelated merged PR\n")
        self.actual = commit(self.repo, "advanced main")
        git(self.repo, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
            "-c", "core.hooksPath=" + str(self.repo / ".git" / "no-hooks"),
            "merge", "--no-ff", "--no-edit", "policy")
        self.merge = git(self.repo, "rev-parse", "HEAD").stdout.decode().strip()
        git(self.root, "-c", "core.autocrlf=false", "clone", "--depth", str(depth),
            "--no-tags", "--single-branch", "--branch", "actual-base",
            self.repo.as_uri(), str(self.checkout))
        git(self.checkout, "config", "core.autocrlf", "false")
        self.assertNotEqual(git(self.checkout, "cat-file", "-e", self.old + "^{commit}",
                                check=False).returncode, 0)
        old_base = self.old if stale else self.actual
        self.event = dict(number=41, pull_request=dict(number=41,
            base=dict(sha=old_base, ref="main", repo=dict(full_name="fixture/math")),
            head=dict(sha=self.head, ref="policy", repo=dict(full_name="fixture/math"))))
        self.env = dict(os.environ, GITHUB_ACTIONS="true", GITHUB_EVENT_NAME="pull_request",
            GITHUB_EVENT_PATH=str(self.event_path), GITHUB_SHA=self.merge,
            GITHUB_REF="refs/pull/41/merge", GITHUB_REPOSITORY="fixture/math",
            GITHUB_BASE_REF="main", GITHUB_HEAD_REF="policy", BASE_SHA=old_base, GITHUB_OUTPUT=str(self.output),
            GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)

    def run_plan(self, expected=None):
        self.event_path.write_text(json.dumps(self.event), encoding="utf8")
        p = sp.run([sys.executable, "-B", "ci/plan.py"], cwd=self.checkout,
                   env=self.env, capture_output=True)
        if expected is None:
            self.assertNotEqual(p.returncode, 0)
            self.assertFalse(self.output.exists())
            return
        self.assertEqual(p.returncode, 0, p.stderr.decode(errors="replace"))
        self.assertEqual(json.loads(self.output.read_text().split("groups=")[-1]), expected)

    def test_stale_event_actual_merge_base_zero_groups(self):
        self.start()
        self.run_plan([])

    def test_actual_base_still_selects_changed_proof(self):
        self.start(semantic=True)
        self.run_plan(["beta"])

    def test_fresh_payload_actual_merge_base_zero_groups(self):
        self.start(stale=False)
        self.run_plan([])

    def test_wrong_event_head_fails(self):
        self.start(stale=False)
        self.event["pull_request"]["head"]["sha"] = self.actual
        self.run_plan()

    def test_wrong_checkout_sha_fails(self):
        self.start(stale=False)
        self.env["GITHUB_SHA"] = self.head
        self.run_plan()

    def test_wrong_pull_ref_fails(self):
        self.start(stale=False)
        self.env["GITHUB_REF"] = "refs/pull/42/merge"
        self.run_plan()

    def test_one_parent_checkout_fails(self):
        self.start(stale=False)
        git(self.checkout, "checkout", "--detach", self.actual)
        self.env["GITHUB_SHA"] = self.actual
        self.run_plan()

    def test_actual_parent_missing_fails(self):
        self.start(depth=1)
        self.run_plan()

    def test_payload_base_env_mismatch_fails(self):
        self.start()
        self.env["BASE_SHA"] = self.actual
        self.run_plan()

    def test_dispatch_does_not_read_pr_context(self):
        self.start()
        self.env["GITHUB_EVENT_NAME"] = "workflow_dispatch"
        self.env["PROOF_GROUP"] = "beta"
        self.env["GITHUB_EVENT_PATH"] = str(self.root / "absent.json")
        self.run_plan(["beta"])
    def test_fork_head_is_allowed_with_matching_parent_and_base_repo(self):
        self.start(semantic=True)
        self.event["pull_request"]["head"]["repo"]["full_name"] = "external/fork"
        self.run_plan(["beta"])

    def test_wrong_base_repo_fails_even_with_fresh_payload(self):
        self.start(stale=False)
        self.event["pull_request"]["base"]["repo"]["full_name"] = "external/fork"
        self.run_plan()

    def test_malformed_payload_fails_even_with_fresh_payload(self):
        self.start(stale=False)
        self.event["pull_request"] = []
        self.run_plan()

    def test_empty_payload_fails_even_with_fresh_payload(self):
        self.start(stale=False)
        self.event = {}
        self.run_plan()

    def test_partial_identity_fails_even_with_fresh_payload(self):
        self.start(stale=False)
        self.env.pop("GITHUB_ACTIONS")
        self.run_plan()

    def test_wrong_action_flag_fails_without_other_identity(self):
        self.start(stale=False)
        for name in ("GITHUB_SHA", "GITHUB_EVENT_PATH", "GITHUB_REF",
                     "GITHUB_BASE_REF", "GITHUB_HEAD_REF", "GITHUB_REPOSITORY"):
            self.env.pop(name)
        self.env["GITHUB_ACTIONS"] = "false"
        self.run_plan()

    def test_wrong_pr_number_fails_even_with_fresh_payload(self):
        self.start(stale=False)
        self.event["pull_request"]["number"] = 42
        self.run_plan()

    def test_wrong_base_ref_fails_even_with_fresh_payload(self):
        self.start(stale=False)
        self.event["pull_request"]["base"]["ref"] = "other"
        self.run_plan()

    def test_local_explicit_base_remains_valid_without_actions_identity(self):
        self.start(stale=False)
        for name in ("GITHUB_ACTIONS", "GITHUB_SHA", "GITHUB_EVENT_PATH",
                     "GITHUB_REF", "GITHUB_BASE_REF", "GITHUB_HEAD_REF", "GITHUB_REPOSITORY"):
            self.env.pop(name)
        self.run_plan([])

    def test_bool_pr_number_fails_even_with_fresh_payload(self):
        self.start(stale=False)
        self.event["number"] = 1
        self.event["pull_request"]["number"] = True
        self.env["GITHUB_REF"] = "refs/pull/1/merge"
        self.run_plan()

    def test_empty_head_repo_fails_even_with_fresh_payload(self):
        self.start(stale=False)
        self.event["pull_request"]["head"]["repo"]["full_name"] = ""
        self.run_plan()

    def test_bad_head_ref_fails_even_with_fresh_payload(self):
        self.start(stale=False)
        self.event["pull_request"]["head"]["ref"] = []
        self.run_plan()

    def test_head_ref_mismatch_fails_even_with_fresh_payload(self):
        self.start(stale=False)
        self.event["pull_request"]["head"]["ref"] = "other"
        self.run_plan()

    def test_empty_base_repo_fails_even_with_fresh_payload(self):
        self.start(stale=False)
        self.event["pull_request"]["base"]["repo"]["full_name"] = ""
        self.env["GITHUB_REPOSITORY"] = ""
        self.run_plan()

    def test_empty_base_ref_fails_even_with_fresh_payload(self):
        self.start(stale=False)
        self.event["pull_request"]["base"]["ref"] = ""
        self.env["GITHUB_BASE_REF"] = ""
        self.run_plan()


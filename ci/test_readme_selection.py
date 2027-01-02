"""Exact real-Git fixtures for README-only proof selection; never start Lean."""
import hashlib
import json
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import unittest

CI = Path(__file__).resolve().parent

def git(repo, *args, check=True):
    env = dict(os.environ, GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
    return sp.run(["git", "-C", str(repo), *args], capture_output=True, check=check, env=env)

def put(repo, rel, content):
    path = repo / rel
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(content.encode() if isinstance(content, str) else content)

def commit(repo, msg):
    git(repo, "add", "-A")
    git(repo, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
        "-c", "core.hooksPath=" + str(repo / ".git" / "no-hooks"), "commit", "-m", msg)
    return git(repo, "rev-parse", "HEAD").stdout.decode().strip()

def source(repo, group, raw):
    put(repo, "lean/" + group + "/Source.lean", raw)
    put(repo, "lean/" + group + "/SHA256SUMS",
        hashlib.sha256(raw).hexdigest() + "  Source.lean\n")

def make_repo(repo, *, alpha_readme=True, hash_readme=False, old_executable=False):
    repo.mkdir()
    git(repo, "init", "-q")
    git(repo, "config", "core.autocrlf", "false")
    git(repo, "config", "core.filemode", "false")
    for name in ("plan.py", "catalog.py", "toolchain.py"):
        put(repo, "ci/" + name, (CI / name).read_bytes())
    rows = []
    for group in ("alpha", "beta"):
        source(repo, group, f"theorem {group}_t : True := trivial\n".encode())
        if group != "alpha" or alpha_readme:
            put(repo, "lean/" + group + "/README.md", f"# {group}\nold scope.\n")
        rows.append(dict(declaration=group + "_t", file=group + "/Source.lean",
                         axioms=[], sorry_count=0))
    if hash_readme:
        manifest = repo / "lean/alpha/SHA256SUMS"
        data = (repo / "lean/alpha/README.md").read_bytes()
        with manifest.open("ab") as out:
            out.write((hashlib.sha256(data).hexdigest() + "  README.md\n").encode())
    put(repo, "lean/formalization.yaml", json.dumps(dict(status=dict(main_results=rows))))
    put(repo, "lean/README.md", "# Generated guide\n")
    put(repo, "CONTENTS.md", "# Existing scope\n")
    if old_executable:
        git(repo, "add", "-A")
        git(repo, "update-index", "--chmod=+x", "lean/alpha/README.md")
    return commit(repo, "fixture base")

class QualifiedReadmeTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="proof-readme-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.repo = self.root / "repo"

    def start(self, **kw):
        self.base = make_repo(self.repo, **kw)

    def change(self, rel="lean/alpha/README.md", value="# Corrected scope\n"):
        put(self.repo, rel, value)

    def plan(self, *, fail=False):
        output = self.root / "output"
        env = dict(os.environ, GITHUB_EVENT_NAME="pull_request",
                   BASE_SHA=self.base, GITHUB_OUTPUT=str(output),
                   GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
        for name in ("GITHUB_ACTIONS", "GITHUB_SHA", "GITHUB_EVENT_PATH", "GITHUB_REF",                      "GITHUB_BASE_REF", "GITHUB_HEAD_REF", "GITHUB_REPOSITORY"):
            env.pop(name, None)
        result = sp.run([sys.executable, "-B", "ci/plan.py"], cwd=self.repo,
                        env=env, capture_output=True)
        if fail:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(b"Checksum mismatch", result.stderr)
            self.assertFalse(output.exists())
            return
        self.assertEqual(result.returncode, 0, result.stderr.decode(errors="replace"))
        return json.loads(output.read_text().split("groups=")[-1])

    def test_existing_pure_readme_selects_zero(self):
        self.start()
        self.change()
        commit(self.repo, "readme only")
        self.assertEqual(self.plan(), [])

    def test_multiple_existing_readmes_with_navigation_select_zero(self):
        self.start()
        self.change()
        self.change("lean/beta/README.md")
        self.change("lean/README.md")
        self.change("CONTENTS.md")
        commit(self.repo, "readme and navigation")
        self.assertEqual(self.plan(), [])

    def test_added_readme_keeps_group(self):
        self.start(alpha_readme=False)
        self.change()
        commit(self.repo, "new readme")
        self.assertEqual(self.plan(), ["alpha"])

    def test_deleted_readme_keeps_group(self):
        self.start()
        (self.repo / "lean/alpha/README.md").unlink()
        commit(self.repo, "delete readme")
        self.assertEqual(self.plan(), ["alpha"])

    def test_unknown_owner_keeps_all(self):
        self.start()
        self.change("lean/unknown/README.md")
        commit(self.repo, "unknown owner")
        self.assertEqual(set(self.plan()), {"alpha", "beta"})

    def test_nested_readme_keeps_group(self):
        self.start()
        self.change("lean/alpha/nested/README.md")
        commit(self.repo, "nested readme")
        self.assertEqual(self.plan(), ["alpha"])

    def test_dirty_checkout_keeps_group(self):
        self.start()
        self.change()
        commit(self.repo, "readme only")
        self.change("untracked.txt")
        self.assertEqual(self.plan(), ["alpha"])

    def test_source_and_manifest_change_keep_both_groups(self):
        self.start()
        self.change()
        source(self.repo, "beta", b"theorem beta_t : True := trivial\n-- updated\n")
        commit(self.repo, "readme and real proof input")
        self.assertEqual(set(self.plan()), {"alpha", "beta"})

    def test_pin_change_keeps_all(self):
        self.start()
        self.change()
        self.change("lean/beta/PIN.txt", "new marker\n")
        commit(self.repo, "readme and marker")
        self.assertEqual(set(self.plan()), {"alpha", "beta"})

    def test_workflow_change_keeps_all(self):
        self.start()
        self.change()
        self.change(".github/workflows/lean.yml", "# policy changed\n")
        commit(self.repo, "workflow and readme")
        self.assertEqual(set(self.plan()), {"alpha", "beta"})

    def test_readme_in_manifest_without_updated_checksum_fails(self):
        self.start(hash_readme=True)
        self.change()
        commit(self.repo, "stale checksum")
        self.plan(fail=True)

    def test_old_executable_mode_keeps_group(self):
        self.start(old_executable=True)
        self.change()
        git(self.repo, "update-index", "--chmod=-x", "lean/alpha/README.md")
        commit(self.repo, "regularized mode and readme")
        self.assertEqual(self.plan(), ["alpha"])

    def test_head_executable_mode_keeps_group(self):
        self.start()
        self.change()
        git(self.repo, "add", "-A")
        git(self.repo, "update-index", "--chmod=+x", "lean/alpha/README.md")
        commit(self.repo, "executable readme")
        self.assertEqual(self.plan(), ["alpha"])

    def test_head_git_symlink_mode_keeps_group(self):
        self.start()
        self.change()
        git(self.repo, "add", "-A")
        oid = git(self.repo, "rev-parse", ":lean/alpha/README.md").stdout.decode().strip()
        git(self.repo, "update-index", "--cacheinfo", "120000," + oid + ",lean/alpha/README.md")
        git(self.repo, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
            "-c", "core.hooksPath=" + str(self.repo / ".git" / "no-hooks"),
            "commit", "-m", "symlink tree mode")
        self.assertEqual(self.plan(), ["alpha"])

class QualifiedPolicyOnlyTests(unittest.TestCase):
    setUp = QualifiedReadmeTests.setUp
    start = QualifiedReadmeTests.start
    change = QualifiedReadmeTests.change
    plan = QualifiedReadmeTests.plan

    def planner_change(self):
        path = self.repo / "ci/plan.py"
        path.write_bytes(path.read_bytes() + b"\n# independent policy fixture delta\n")

    def test_plan_and_additive_root_test_select_zero(self):
        self.start()
        self.planner_change()
        self.change("ci/test_added.py", "# additive test\n")
        commit(self.repo, "policy and root test")
        self.assertEqual(self.plan(), [])

    def test_plan_only_select_zero(self):
        self.start()
        self.planner_change()
        commit(self.repo, "policy only")
        self.assertEqual(self.plan(), [])

    def test_plan_and_modified_root_test_select_zero(self):
        self.start()
        self.change("ci/test_existing.py", "# old test\n")
        self.base = commit(self.repo, "existing test baseline")
        self.planner_change()
        self.change("ci/test_existing.py", "# changed test\n")
        commit(self.repo, "policy and existing test")
        self.assertEqual(self.plan(), [])

    def test_plan_and_schema_or_source_select_all(self):
        self.start()
        self.planner_change()
        source(self.repo, "beta", b"theorem beta_t : True := trivial\n-- updated\n")
        commit(self.repo, "policy and proof source")
        self.assertEqual(set(self.plan()), {"alpha", "beta"})

    def test_plan_and_other_ci_select_all(self):
        self.start()
        self.planner_change()
        self.change("ci/catalog.py", (self.repo/"ci/catalog.py").read_text() + "\n# semantics\n")
        commit(self.repo, "policy and catalogue code")
        self.assertEqual(set(self.plan()), {"alpha", "beta"})

    def test_plan_and_workflow_select_all(self):
        self.start()
        self.planner_change()
        self.change(".github/workflows/lean.yml")
        commit(self.repo, "policy and workflow")
        self.assertEqual(set(self.plan()), {"alpha", "beta"})

    def test_plan_and_nested_test_select_all(self):
        self.start()
        self.planner_change()
        self.change("ci/sub/test_nested.py")
        commit(self.repo, "policy and nested test")
        self.assertEqual(set(self.plan()), {"alpha", "beta"})

    def test_plan_and_deleted_test_select_all(self):
        self.start()
        self.change("ci/test_existing.py", "# old test\n")
        self.base = commit(self.repo, "test baseline")
        self.planner_change()
        (self.repo/"ci/test_existing.py").unlink()
        commit(self.repo, "policy and deleted test")
        self.assertEqual(set(self.plan()), {"alpha", "beta"})

    def test_plan_dirty_checkout_selects_all(self):
        self.start()
        self.planner_change()
        commit(self.repo, "policy only")
        self.change("untracked.txt")
        self.assertEqual(set(self.plan()), {"alpha", "beta"})

    def test_plan_executable_mode_selects_all(self):
        self.start()
        self.planner_change()
        git(self.repo, "add", "-A")
        git(self.repo, "update-index", "--chmod=+x", "ci/plan.py")
        commit(self.repo, "policy changed file mode")
        self.assertEqual(set(self.plan()), {"alpha", "beta"})

    def test_plan_and_added_test_symlink_tree_mode_select_all(self):
        self.start()
        self.planner_change()
        self.change("ci/test_link.py", "# synthetic blob\n")
        git(self.repo, "add", "-A")
        oid = git(self.repo, "rev-parse", ":ci/test_link.py").stdout.decode().strip()
        git(self.repo, "update-index", "--cacheinfo", "120000," + oid + ",ci/test_link.py")
        git(self.repo, "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
            "-c", "core.hooksPath=" + str(self.repo/".git"/"no-hooks"),
            "commit", "-m", "policy and symlink tree mode")
        self.assertEqual(set(self.plan()), {"alpha", "beta"})

    def test_test_only_previous_rule_unchanged(self):
        self.start()
        self.change("ci/test_added.py", "# only test\n")
        commit(self.repo, "test only")
        self.assertEqual(self.plan(), [])

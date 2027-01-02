"""One-shot transition exact-diff controls; no Lean execution."""
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch
import json
import os
import subprocess
import tempfile
import unittest
import plan

class ExactTransition(unittest.TestCase):
    def test_real_git_transition_and_mutants(self):
        with tempfile.TemporaryDirectory() as td:
            root=Path(td)/"repo";root.mkdir()
            event_path=Path(td)/"event.json"
            envgit=dict(os.environ,GIT_AUTHOR_NAME="fixture",GIT_AUTHOR_EMAIL="fixture@example.invalid",
                        GIT_COMMITTER_NAME="fixture",GIT_COMMITTER_EMAIL="fixture@example.invalid")
            def git(*args, input=None):
                return subprocess.check_output(["git",*args],cwd=root,input=input,env=envgit,stderr=subprocess.PIPE)
            def write(path,content,mode=0o644):
                p=root/path;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(content);p.chmod(mode)
            def commit(message):
                git("add","-A");git("commit","-m",message);return git("rev-parse","HEAD").decode().strip()
            git("init")
            old=b"old policy";new=b"new policy";addition=b"new source adapter"
            write("ci/ordinary_publication.py",old)
            write("lean/g/P.lean",b"theorem P : True := True.intro\n")
            anchor=commit("anchor")
            ignore=plan.P036_TRANSITION_PLAN_FILES
            raw=git("ls-tree","-r","-z",anchor).split(b"\0")[:-1]
            digest=sha256(b"".join(r+b"\0" for r in raw if r.split(b"\t",1)[1].decode() not in ignore)).hexdigest()
            write("ci/plan.py",b"externally reviewed one-shot gate\n")
            write("ci/test_policy_transition_p036.py",b"exact tests\n")
            base=commit("prior planner-only admission")
            expected={"ci/ordinary_publication.py":("M",("100644",sha256(old).hexdigest()),("100644",sha256(new).hexdigest())),
                      "ci/publication_p036_append_only.py":("A",None,("100644",sha256(addition).hexdigest()))}
            def simulate(case):
                git("checkout","--detach","-f",base)
                if case=="wrong_base":
                    write("lean/g/P.lean",b"changed old proof");actual_base=commit("unapproved base")
                else:actual_base=base
                write("ci/ordinary_publication.py",new)
                write("ci/publication_p036_append_only.py",addition)
                if case=="wrong_blob":write("ci/ordinary_publication.py",new+b" altered")
                if case=="forged_authority":write("ci/publication_p036_append_only.py",addition+b" fake historical receipt")
                if case=="wrong_mode":write("ci/ordinary_publication.py",new,0o755)
                if case=="extra_path":write("ci/test_unapproved.py",b"extra")
                if case=="modified_plan":write("ci/plan.py",b"self-authorized")
                if case=="mixed_proof":write("lean/g/P.lean",b"new proof")
                head=commit(case);tree=git("rev-parse","HEAD^{tree}").decode().strip()
                merge=git("commit-tree",tree,"-p",actual_base,"-p",head,input=b"synthetic merge\n").decode().strip()
                git("checkout","--detach","-f",merge)
                repo={"id":1515083157,"full_name":"zycxfyh/math-public"}
                pr={"number":1,"user":{"id":235796628},"base":{"repo":repo,"ref":"main","sha":actual_base},
                    "head":{"repo":repo,"ref":"candidate","sha":head}}
                if case=="wrong_head":pr["head"]["sha"]="0"*40
                if case=="foreign_pr":pr["head"]["repo"]={"id":22,"full_name":"fork/math-public"}
                if case=="wrong_base_ref":pr["base"]["ref"]="release"
                event_path.write_text(json.dumps({"number":1,"repository":repo,"pull_request":pr}))
                e={"GITHUB_ACTIONS":"true","GITHUB_EVENT_NAME":"pull_request","GITHUB_REPOSITORY":"zycxfyh/math-public",
                   "GITHUB_REPOSITORY_ID":"1515083157","GITHUB_ACTOR_ID":"235796628","GITHUB_SHA":merge,
                   "GITHUB_EVENT_PATH":str(event_path),"GITHUB_REF":"refs/pull/1/merge","GITHUB_BASE_REF":"main",
                   "GITHUB_HEAD_REF":"candidate","BASE_SHA":actual_base,
                   "GITHUB_WORKFLOW_REF":"zycxfyh/math-public/.github/workflows/lean.yml@refs/pull/1/merge",
                   "GITHUB_WORKFLOW_SHA":merge}
                if case=="wrong_actor":e["GITHUB_ACTOR_ID"]="22"
                if case=="wrong_base_ref":e["GITHUB_BASE_REF"]="release"
                if case=="wrong_workflow":e["GITHUB_WORKFLOW_SHA"]="0"*40
                if case=="local":e.pop("GITHUB_ACTIONS")
                status=git("diff","--name-status","-z","--no-renames",actual_base,"HEAD").decode().split("\0")
                status=list(zip(status[0:-1:2],status[1:-1:2]))
                if case=="fake_status":status=status[:-1]
                if case=="dirty":write("unexpected.txt",b"untracked")
                try:return plan.qualify_p036_policy_transition(status,actual_base,SimpleNamespace(ROOT=root),e)
                finally:
                    if case=="dirty":(root/"unexpected.txt").unlink()
            with patch.object(plan,"P036_TRANSITION_ANCHOR",digest),patch.object(plan,"P036_TRANSITION",expected):
                self.assertTrue(simulate("exact"))
                for case in ("wrong_base","wrong_blob","forged_authority","wrong_mode","extra_path","modified_plan",
                             "mixed_proof","wrong_head","foreign_pr","wrong_base_ref","wrong_actor","wrong_workflow","local","fake_status","dirty"):
                    with self.subTest(case=case):self.assertFalse(simulate(case))

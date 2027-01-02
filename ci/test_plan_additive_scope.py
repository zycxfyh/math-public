"""Portable regression for exact isolated new top-level owner planning."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
from contextlib import redirect_stdout
import io,json,os,subprocess
from hashlib import sha256
import catalog as inv
import plan
import yaml

class NewOwnerPlanTests(TestCase):
    def git(self,*args):
        return subprocess.check_output(["git","-C",str(self.root),*args])
    def group(self,name,notice=None):
        d=self.root/"lean"/name;d.mkdir(parents=True)
        raw=b"theorem fixture : True := True.intro\n"
        (d/"Proof.lean").write_bytes(raw)
        (d/"SHA256SUMS").write_bytes((sha256(raw).hexdigest()+"  Proof.lean\n").encode())
        (d/"PIN.txt").write_bytes(b"local fixture marker\n")
        if notice:(d/"README.md").write_bytes((f"# Fixture\n\n## Attribution notice\n\n{notice}\n").encode())
        return {"file":name+"/Proof.lean","declaration":"fixture","axioms":[],"sorry_count":0}
    def write_rows(self,rows):
        (self.root/"lean/formalization.yaml").write_bytes(yaml.safe_dump({"version":"v0.4","sources":[],"status":{"main_results":rows}}).encode())
    def setUp(self):
        self.temp=TemporaryDirectory();self.addCleanup(self.temp.cleanup)
        self.scope=Path(self.temp.name).resolve();self.root=self.scope/"repo";self.root.mkdir()
        self.git("init","-q");self.git("config","core.autocrlf","false")
        self.git("config","user.name","Isolated fixture");self.git("config","user.email","fixture@example.invalid")
        self.old_notice=b"Historical attribution.\n"
        old=self.group("old-owner")
        self.write_rows([old]);(self.root/"NOTICE.md").write_bytes(self.old_notice)
        self.git("add",".");self.git("commit","-qm","old fixture")
        self.base=self.git("rev-parse","HEAD").decode().strip()
        extra=self.group("new-owner","New attributed fixture.")
        self.write_rows([old,extra])
        self.good_notice=self.old_notice+b"- [new-owner](lean/new-owner/): New attributed fixture.\n"
        (self.root/"NOTICE.md").write_bytes(self.good_notice)
        self.git("add",".");self.git("commit","-qm","new fixture")
        self.p1=patch.object(inv,"ROOT",self.root);self.p1.start();self.addCleanup(self.p1.stop)
        self.p2=patch.object(inv,"LEAN",self.root/"lean");self.p2.start();self.addCleanup(self.p2.stop)
        inv.independent.cache_clear();self.addCleanup(inv.independent.cache_clear)
    def selected(self):
        inv.independent.cache_clear();groups=inv.catalog()
        out=self.scope/"output.txt";out.unlink(missing_ok=True)
        env={**os.environ,"GITHUB_EVENT_NAME":"pull_request","BASE_SHA":self.base,
             "GITHUB_OUTPUT":str(out)}
        for name in ("GITHUB_ACTIONS", "GITHUB_SHA", "GITHUB_EVENT_PATH", "GITHUB_REF",
                     "GITHUB_BASE_REF", "GITHUB_HEAD_REF", "GITHUB_REPOSITORY"):
            env.pop(name,None)
        with patch.dict(os.environ,env,clear=True),redirect_stdout(io.StringIO()):
            plan.plan(groups)
        return set(json.loads(out.read_text().split("groups=",1)[1]))
    def test_exact_new_owner_and_notice(self):
        self.assertEqual(self.selected(),{"new-owner"})
    def test_dirty_attribution_no_exception(self):
        p=self.root/"lean/new-owner/README.md";good=p.read_bytes()
        p.write_bytes(good[:-2]+b"X\n");self.git("add","lean/new-owner/README.md")
        self.git("commit","-qm","contradictory attribution");p.write_bytes(good)
        self.assertEqual(self.selected(),{"old-owner","new-owner"})
    def test_old_pin_change_no_exception(self):
        p=self.root/"lean/old-owner/PIN.txt";p.write_bytes(b"changed old marker\n")
        self.git("add","lean/old-owner/PIN.txt");self.git("commit","-qm","old marker change")
        self.assertEqual(self.selected(),{"old-owner","new-owner"})
    def test_old_notice_prefix_change_no_exception(self):
        (self.root/"NOTICE.md").write_bytes(b"X"+self.good_notice[1:])
        self.git("add","NOTICE.md");self.git("commit","-qm","old notice change")
        self.assertEqual(self.selected(),{"old-owner","new-owner"})

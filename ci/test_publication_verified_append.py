"""Actual Git structure controls; synthetic receipts are fixture-only, never authority."""
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import json,os,subprocess
import yaml
import catalog,replay,toolchain
import publication_verified_append as p
import publication_ordinary_authority as a

OWNER="fixture"
V="4.38.0-rc2"

class ActualGit(TestCase):
    def setUp(self):
        self.tmp=TemporaryDirectory();self.addCleanup(self.tmp.cleanup)
        self.root=Path(self.tmp.name);self.lean=self.root/"lean"
        self.env=dict(os.environ,GIT_AUTHOR_NAME="fixture",GIT_AUTHOR_EMAIL="fixture@example.invalid",
                      GIT_COMMITTER_NAME="fixture",GIT_COMMITTER_EMAIL="fixture@example.invalid")
        for mod,key,value in ((catalog,"ROOT",self.root),(catalog,"LEAN",self.lean),(replay,"LEAN",self.lean),(toolchain,"LEAN",self.lean)):
            t=patch.object(mod,key,value);t.start();self.addCleanup(t.stop)
        self.git("init")
        self.write("ci/replay.py",b"# existing proof core\n")
        self.write(".github/workflows/lean.yml",b"name: Lean proof replay\n")
        self.commit("origin base")
        first=self.git("rev-parse","HEAD")
        files={"A.lean":b"theorem a : True := True.intro\n",
               "B.lean":b"import A\ntheorem b : True := a\n",
               "C.lean":b"theorem c : True := True.intro\n",
               "PIN.txt":f"Lean v{V} {toolchain.PINS[V][1]}\nMathlib {toolchain.PINS[V][2]}\n".encode()}
        for n,b in files.items():self.write(p.prefix(OWNER)+n,b)
        self.write(p.prefix(OWNER)+"SHA256SUMS",self.manifest(files))
        self.old=[self.row(n.lower(),n+".lean") for n in "ABC"]
        self.registry(self.old);head=self.commit("origin head")
        tree=self.git("rev-parse",head+"^{tree}")
        origin=self.git("commit-tree",tree,"-p",first,"-p",head,input=b"cold origin\n")
        self.git("checkout","--detach",origin)
        self.origin=origin
        groups=catalog.catalog()
        policy=(V,tuple(toolchain.PINS[V]),p.policy_snapshot(self.root,origin))
        ctx=p.context(groups,catalog,replay,OWNER,self.old,policy,replay.navigation_imports)
        self.receipt={"schema":"full-owner-replay-v1","repo_id":a.REPO_ID,"repo":a.REPO,"group":OWNER,
                      "origin":{"run":1,"attempt":1,"job":2,"pr":3,"checkout":origin,"tree":tree,"published":origin,
                                "pr_base":first,"pr_head":head,"log_sha256":"a"*64,"job_name":"Replay "+OWNER,
                                "workflow":a.WORKFLOW,"event":"pull_request"},
                      "full":{"modules":3,"compiled":3,"reused":0,"names":3,"export_bytes":123,"status":"success"},
                      "pin":[V,*toolchain.PINS[V]],"owner_sha256":p.roster_identity(p.git_roster(self.root,origin,p.prefix(OWNER))),
                      "rows_sha256":p.digest(p.canonical(self.old)),"context_sha256":a.context_identity(ctx),
                      "policy_sha256":p.policy_identity(self.root,origin),"roots":[]}
    def git(self,*args,input=None):
        return subprocess.check_output(["git",*args],cwd=self.root,input=input,env=self.env,stderr=subprocess.PIPE).decode().strip()
    def write(self,n,b):
        q=self.root/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(b)
    def commit(self,msg):
        self.git("add","-A");self.git("commit","-m",msg);return self.git("rev-parse","HEAD")
    def manifest(self,files):
        return "".join(f"{sha256(b).hexdigest()}  {n}\n" for n,b in sorted(files.items())).encode()
    def row(self,name,file):return {"declaration":name,"file":OWNER+"/"+file,"axioms":[],"sorry_count":0}
    def registry(self,records):
        self.write(p.CATALOG,yaml.safe_dump({"status":{"main_results":records}},sort_keys=False).encode())
    def statuses(self,base,head):return [(v,k) for k,v in p.status_delta(self.root,base,head).items()]
    def admit(self,receipt=None):
        raw=json.dumps(receipt or self.receipt,sort_keys=True).encode()
        self.write(p.prefix(OWNER)+p.RECORD,raw)
        self.write(p.prefix(OWNER)+p.SUMS,(p.digest(raw)+"  "+Path(p.RECORD).name+"\n").encode())
        return self.commit("base-admitted fixture")
    def append(self,case="good"):
        pfx=p.prefix(OWNER);phase="append-only-test/"
        files={"D.lean":b"import B\ntheorem d : True := b\n",
               "E.lean":b"import D\ntheorem e : True := d\n"}
        if case=="orphan":files["E.lean"]=b"import A\ntheorem e : True := a\n"
        if case=="new_root":files["E.lean"]=b"import D\nimport Mathlib.Data.Nat.Find\ntheorem e : True := d\n"
        row=self.row("e","E.lean")
        files[phase+"NATIVE-PROOF-RECEIPT.json"]=b'{"fixture":true}'
        projection={"native_receipt_sha256":p.digest(files[phase+"NATIVE-PROOF-RECEIPT.json"]),
                    "new_results":[{"declaration":"e","file":"E.lean","source_sha256":p.digest(files["E.lean"]),"axioms":[],"sorry_count":0}]}
        if case=="wrong_native_receipt":projection["native_receipt_sha256"]="0"*64
        files[phase+"TEST-PUBLIC-VERIFICATION.json"]=json.dumps(projection).encode()
        for n,b in files.items():self.write(pfx+n,b)
        if case=="manifest":files["../wrong.lean"]=b"not under owner"
        self.write(pfx+"APPEND-ONLY-TEST-SHA256SUMS",self.manifest(files))
        if case=="old_source":self.write(pfx+"A.lean",b"theorem a : True := by trivial\n")
        if case=="old_row":self.old[0]=dict(self.old[0],axioms=["propext"])
        if case=="mixed":self.write("ci/replay.py",b"# changed kernel core\n")
        self.registry(self.old+[row]);return self.commit(case)
    def test_exact_admission_and_real_data_gate(self):
        base=self.admit()
        p.validate_admission(self.root,catalog.catalog(),catalog,self.statuses(self.origin,base),self.origin,base)
        head=self.append()
        groups=catalog.catalog()
        owner,r,old,fresh,mods,new,policy=p.validate_append(self.root,groups,catalog,self.statuses(base,head),base,head)
        self.assertEqual((owner,len(old),len(fresh),len(mods),len(new)),(OWNER,3,1,3,2))
        with patch.object(p,"governed_checkout",return_value=(base,head)),patch.object(replay,"native_imports",replay.navigation_imports),patch.dict(os.environ,{"GITHUB_EVENT_NAME":"pull_request","FRESH":"true"}):
            delta,g,files,graph,roots=p.try_verified_append(None,groups,OWNER,catalog,replay,V,toolchain.PINS)
        self.assertEqual(set(files),{"A","B","D","E"});self.assertEqual(set(g.results),{"e"});self.assertEqual(len(delta.inherited),3)
    def test_existing_full_origin_does_not_authorize_second_increment(self):
        base=self.admit();head=self.append()
        self.assertRaisesRegex(ValueError,"later lineage",p.historical,self.root,catalog.catalog(),catalog,OWNER,head,head,head)
    def test_actual_invalid_data_mutants(self):
        for case in ("old_source","old_row","manifest","mixed","wrong_native_receipt"):
            with self.subTest(case=case):
                self.git("checkout","--detach","-f",self.origin)
                self.old=[self.row(n.lower(),n+".lean") for n in "ABC"]
                base=self.admit();groups=catalog.catalog();head=self.append(case)
                if case=="wrong_native_receipt":groups=catalog.catalog()
                expected={"old_source":"old owner/receipt modified","old_row":"old global registry modified","manifest":"invalid append manifest path","mixed":"candidate policy changed","wrong_native_receipt":"native proof receipt projection mismatch"}
                with self.assertRaisesRegex(ValueError,expected[case]):p.validate_append(self.root,groups,catalog,self.statuses(base,head),base,head)
    def test_same_pr_receipt_and_wrong_native_closure(self):
        base=self.admit();head=self.append()
        with self.assertRaises((ValueError,subprocess.SubprocessError)):
            p.validate_append(self.root,catalog.catalog(),catalog,self.statuses(self.origin,head),self.origin,head)
        for case in ("orphan","new_root"):
            with self.subTest(case=case):
                self.git("checkout","--detach","-f",base);head=self.append(case)
                with patch.object(p,"governed_checkout",return_value=(base,head)),patch.object(replay,"native_imports",replay.navigation_imports),patch.dict(os.environ,{"GITHUB_EVENT_NAME":"pull_request","FRESH":"false"}):
                    with self.assertRaisesRegex(RuntimeError,"no historical full replay"):
                        p.try_verified_append(None,catalog.catalog(),OWNER,catalog,replay,V,toolchain.PINS)
    def test_malformed_origin_receipt(self):
        for key,value in (("schema","forged"),("owner_sha256","0"*64)):
            with self.subTest(key=key):
                self.git("checkout","--detach","-f",self.origin);bad=dict(self.receipt,**{key:value});head=self.admit(bad)
                with self.assertRaises(ValueError):p.validate_admission(self.root,catalog.catalog(),catalog,self.statuses(self.origin,head),self.origin,head)

    def synthetic_merge(self,base,head):
        tree=self.git("rev-parse",head+"^{tree}")
        merge=self.git("commit-tree",tree,"-p",base,"-p",head,input=b"synthetic PR merge\n")
        self.git("checkout","--detach",merge)
        return merge

    def test_git_tracked_new_marker_missing_or_dirty_never_falls_back(self):
        base=self.admit();head=self.append();merge=self.synthetic_merge(base,head)
        groups=catalog.catalog()
        marker=self.root/(p.prefix(OWNER)+"APPEND-ONLY-TEST-SHA256SUMS")
        exact=marker.read_bytes()
        for mutation in ("missing","dirty"):
            with self.subTest(mutation=mutation):
                if mutation=="missing":marker.unlink()
                else:marker.write_bytes(exact+b"bad")
                with patch.object(p,"governed_checkout",return_value=(base,merge)) as governed,patch.dict(os.environ,{"GITHUB_EVENT_NAME":"pull_request"}):
                    with self.assertRaisesRegex(RuntimeError,"no historical full replay"):
                        p.try_verified_append(None,groups,OWNER,catalog,replay,V,toolchain.PINS)
                governed.assert_called_once()
                marker.write_bytes(exact)

    def test_already_admitted_marker_ordinary_pr_does_not_require_governed_actor(self):
        self.admit();admitted=self.append()
        self.write("README.md",b"ordinary update\n")
        head=self.commit("ordinary PR");self.synthetic_merge(admitted,head)
        groups=catalog.catalog()
        with patch.object(p,"governed_checkout",side_effect=ValueError("not governed owner")) as governed,patch.dict(os.environ,{"GITHUB_EVENT_NAME":"pull_request","GITHUB_ACTOR_ID":"42"}):
            self.assertIsNone(p.try_verified_append(None,groups,OWNER,catalog,replay,V,toolchain.PINS))
        governed.assert_not_called()


class OrdinaryRoute(TestCase):
    def test_historical_no_context_probes_in_pr_environment(self):
        from types import SimpleNamespace
        import ordinary_publication as ordinary
        with patch.dict(os.environ,{"GITHUB_EVENT_NAME":"pull_request","FRESH":"false"}):
            self.assertIsNone(ordinary.try_qualified_ordinary(None,{},"another-owner",None,None,None,None))
            self.assertIsNone(ordinary.try_qualified_ordinary(None,{ordinary.GROUP:SimpleNamespace(files={},results={})},ordinary.GROUP,None,None,None,None))

    def test_real_catalogue_never_skips_incomplete_group_marker_probe(self):
        from types import SimpleNamespace
        import ordinary_publication as ordinary
        incomplete={ordinary.GROUP:SimpleNamespace(files={},results={})}
        with patch.dict(os.environ,{"GITHUB_EVENT_NAME":"pull_request"}),patch.object(p,"try_verified_append",side_effect=RuntimeError("new marker rejects incomplete group")) as probe:
            with self.assertRaisesRegex(RuntimeError,"new marker rejects"):
                ordinary.try_qualified_ordinary(None,incomplete,ordinary.GROUP,catalog,replay,V,toolchain.PINS)
            probe.assert_called_once()

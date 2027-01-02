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
        self.git("config","core.autocrlf","false")
        self.write("ci/replay.py",b"# existing proof core\n")
        self.write(".github/workflows/lean.yml",b"name: Lean proof replay\n")
        self.commit("origin base")
        first=self.git("rev-parse","HEAD")
        files={"A.lean":b"theorem a : True := True.intro\n",
               "B.lean":b"import A\ntheorem b : True := a\n",
               "C.lean":b"theorem c : True := True.intro\n",
               "README.md":b"Original guide\n",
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
    def accepted_append(self):
        base=self.admit(); head=self.append(); published=self.synthetic_merge(base,head)
        tree=self.git("rev-parse",published+"^{tree}")
        checkout=self.git("commit-tree",tree,"-p",base,"-p",head,input=b"accepted CI merge\n")
        groups=catalog.catalog(); _,records=p.rows(self.root,published); old=p.owner_rows(records,OWNER)
        policy=(V,tuple(toolchain.PINS[V]),p.policy_snapshot(self.root,self.origin))
        ctx=p.context(groups,catalog,replay,OWNER,old,policy,replay.navigation_imports)
        marker=p.prefix(OWNER)+"APPEND-ONLY-TEST-SHA256SUMS"
        origin=dict(self.receipt["origin"],run=10,job=20,pr=30,checkout=checkout,published=published,
                    tree=tree,pr_base=base,pr_head=head,log_sha256="b"*64)
        entry={"schema":"accepted-owner-append-v1","origin":origin,
               "previous":self.origin,"previous_receipt_sha256":p.digest(p.blob(self.root,base,p.prefix(OWNER)+p.RECORD)),
               "owner_sha256":p.roster_identity(p.git_roster(self.root,published,p.prefix(OWNER))),
               "rows_sha256":p.digest(p.canonical(old)),"context_sha256":a.context_identity(ctx),
               "marker":marker,"marker_sha256":p.digest(p.blob(self.root,published,marker)),
               "historical_names":3,"fresh_names":1,"modules":5,"compiled":0,"reused":4,"export_bytes":100}
        return published,entry

    def second_append(self):
        pre=p.prefix(OWNER); phase="append-only-second/"
        files={"F.lean":b"import E\ntheorem f : True := e\n"}
        files[phase+"NATIVE-PROOF-RECEIPT.json"]=b'{"fixture":true}'
        projection={"native_receipt_sha256":p.digest(files[phase+"NATIVE-PROOF-RECEIPT.json"]),
                    "new_results":[{"declaration":"f","file":"F.lean","source_sha256":p.digest(files["F.lean"]),"axioms":[],"sorry_count":0}]}
        files[phase+"SECOND-PUBLIC-VERIFICATION.json"]=json.dumps(projection).encode()
        for n,b in files.items():self.write(pre+n,b)
        self.write(pre+"APPEND-ONLY-SECOND-SHA256SUMS",self.manifest(files))
        self.registry(self.old+[self.row("e","E.lean"),self.row("f","F.lean")]);return self.commit("second increment")

    def test_admitted_accepted_lineage_selects_only_second_fresh_request(self):
        base,entry=self.accepted_append();head=self.second_append();groups=catalog.catalog()
        with patch.object(p,"APPEND_LINEAGE",{OWNER:(entry,)},create=True),patch.object(p,"governed_checkout",return_value=(base,head)),patch.object(replay,"native_imports",replay.navigation_imports),patch.dict(os.environ,{"GITHUB_EVENT_NAME":"pull_request"}):
            delta,g,files,graph,roots=p.try_verified_append(None,groups,OWNER,catalog,replay,V,toolchain.PINS)
        self.assertEqual(len(delta.inherited),4);self.assertEqual(set(g.results),{"f"});self.assertEqual(set(files),{"A","B","D","E","F"})

    def test_multiple_admitted_appends_chain_predecessor_receipts(self):
        base,first=self.accepted_append();head=self.second_append();published=self.synthetic_merge(base,head)
        tree=self.git("rev-parse",published+"^{tree}")
        checkout=self.git("commit-tree",tree,"-p",base,"-p",head,input=b"accepted second CI merge\n")
        groups=catalog.catalog();_,all_rows=p.rows(self.root,published);old=p.owner_rows(all_rows,OWNER)
        policy=(V,tuple(toolchain.PINS[V]),p.policy_snapshot(self.root,self.origin))
        ctx=p.context(groups,catalog,replay,OWNER,old,policy,replay.navigation_imports)
        marker=p.prefix(OWNER)+"APPEND-ONLY-SECOND-SHA256SUMS"
        second=dict(first,previous=base,previous_receipt_sha256=p.digest(p.canonical(first)),
                    origin=dict(first["origin"],run=11,job=21,pr=31,checkout=checkout,published=published,tree=tree,pr_base=base,pr_head=head),
                    owner_sha256=p.roster_identity(p.git_roster(self.root,published,p.prefix(OWNER))),
                    rows_sha256=p.digest(p.canonical(old)),context_sha256=a.context_identity(ctx),marker=marker,
                    marker_sha256=p.digest(p.blob(self.root,published,marker)),historical_names=4,modules=6,reused=5)
        with patch.object(p,"APPEND_LINEAGE",{OWNER:(first,second)}):
            receipt,_,names,mods,_=p.historical(self.root,groups,catalog,OWNER,published,published,published)
            self.assertEqual((len(names),len(mods),receipt["origin"]["published"]),(5,6,published))
        with patch.object(p,"APPEND_LINEAGE",{OWNER:(first,dict(second,previous_receipt_sha256=first["previous_receipt_sha256"]))}):
            with self.assertRaisesRegex(ValueError,"stale/forged"):p.historical(self.root,groups,catalog,OWNER,published,published,published)

    def test_lineage_mutants_fail_closed(self):
        base,entry=self.accepted_append();head=self.second_append();groups=catalog.catalog()
        for key,value in (("previous","0"*40),("previous_receipt_sha256","0"*64),("owner_sha256","0"*64),
                          ("rows_sha256","0"*64),("marker_sha256","0"*64),("fresh_names",2),
                          ("modules",6),("historical_names",4)):
            with self.subTest(key=key),patch.object(p,"APPEND_LINEAGE",{OWNER:(dict(entry,**{key:value}),)},create=True):
                with self.assertRaises(ValueError):p.validate_append(self.root,groups,catalog,self.statuses(base,head),base,head)
        with patch.object(p,"APPEND_LINEAGE",{OWNER:(dict(entry,origin=dict(entry["origin"],pr_base=self.origin)),)},create=True):
            with self.assertRaises(ValueError):p.validate_append(self.root,groups,catalog,self.statuses(base,head),base,head)

    def test_forged_accepted_context_cannot_authorize_replay(self):
        base,entry=self.accepted_append();head=self.second_append();groups=catalog.catalog()
        with patch.object(p,"APPEND_LINEAGE",{OWNER:(dict(entry,context_sha256="0"*64),)}),patch.object(p,"governed_checkout",return_value=(base,head)),patch.object(replay,"native_imports",replay.navigation_imports),patch.dict(os.environ,{"GITHUB_EVENT_NAME":"pull_request"}):
            with self.assertRaisesRegex(RuntimeError,"no historical full replay"):
                p.try_verified_append(None,groups,OWNER,catalog,replay,V,toolchain.PINS)

    def test_lineage_owner_guide_requires_exact_accepted_commit(self):
        base,entry=self.accepted_append()
        pre=p.prefix(OWNER); readme=pre+"README.md"; sums=pre+"SHA256SUMS"
        old_readme=p.blob(self.root,base,readme); old_sums=p.blob(self.root,base,sums)
        text=b"Reviewed historical guide\n"
        self.write(readme,text);self.write(sums,old_sums.replace(p.digest(old_readme).encode(),p.digest(text).encode()))
        guide_head=self.commit("guide head"); guide_merge=self.synthetic_merge(base,guide_head)
        tree=self.git("rev-parse",guide_merge+"^{tree}")
        guide=(guide_merge,tree,base,guide_head); groups=catalog.catalog()
        with patch.object(p,"APPEND_LINEAGE",{OWNER:(entry,)},create=True):
            with self.assertRaises(ValueError):p.historical(self.root,catalog.catalog(),catalog,OWNER,guide_merge,guide_merge,guide_merge)
            with patch.object(p,"NAVIGATION_LINEAGE",{OWNER:(guide,)},create=True):
                r,_,old,mods,_=p.historical(self.root,catalog.catalog(),catalog,OWNER,guide_merge,guide_merge,guide_merge)
                self.assertEqual((len(old),len(mods)),(4,5))
                self.write(sums,(self.root/sums).read_bytes()+b"bad manifest\n");bad=self.commit("manifest injection")
                with self.assertRaises(ValueError):p.historical(self.root,groups,catalog,OWNER,bad,bad,bad)

    def test_lineage_base_mutations_and_unadmitted_increment_rejected(self):
        base,entry=self.accepted_append();groups=catalog.catalog()
        for path,content in ((p.prefix(OWNER)+"A.lean",b"theorem a : True := by trivial\n"),
                             (p.prefix(OWNER)+p.RECORD,b'{}'),
                             (p.prefix(OWNER)+"APPEND-ONLY-TEST-SHA256SUMS",b"forged")):
            self.git("checkout","--detach","-f",base);self.write(path,content);bad=self.commit("base mutation")
            with patch.object(p,"APPEND_LINEAGE",{OWNER:(entry,)},create=True):
                with self.assertRaises(ValueError):p.historical(self.root,groups,catalog,OWNER,bad,bad,bad)
        self.git("checkout","--detach","-f",base);bad=self.second_append()
        with patch.object(p,"APPEND_LINEAGE",{OWNER:(entry,)},create=True):
            with self.assertRaises(ValueError):p.historical(self.root,groups,catalog,OWNER,bad,bad,bad)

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


class ExactQ810Roots(TestCase):
    def test_exact_root_admission_and_mutants(self):
        old=tuple("Mathlib."+x for x in (
            "Algebra.BigOperators.Group.Finset.Sigma",
            "Combinatorics.SimpleGraph.Connectivity.Connected",
            "Data.Fintype.Powerset","Data.Fintype.Prod","Data.Nat.Find"))
        added=frozenset("Mathlib."+x for x in (
            "Algebra.BigOperators.Field","Algebra.BigOperators.Fin",
            "Algebra.BigOperators.Group.Finset.Basic","Algebra.BigOperators.Group.Finset.Defs",
            "Algebra.BigOperators.Group.Finset.Piecewise","Algebra.BigOperators.Ring.Finset",
            "Algebra.Order.BigOperators.Group.Finset","Combinatorics.SimpleGraph.Connectivity.Finite",
            "Combinatorics.SimpleGraph.Paths","Combinatorics.SimpleGraph.Walk.Decomp",
            "Data.Finset.Powerset","Data.Fintype.EquivFin","Data.Fintype.Option",
            "Data.Fintype.Pi","Data.List.Basic","Data.List.Chain","Data.Rat.Defs",
            "Logic.Equiv.Basic","Tactic.FieldSimp","Tactic.FinCases","Tactic.Linarith",
            "Tactic.NormNum","Tactic.Positivity","Tactic.Ring","Tactic.Tauto"))
        args=dict(owner="q810-separation-query",
                  marker="lean/q810-separation-query/APPEND-ONLY-ORIGINAL-COUNTEREXAMPLE-SHA256SUMS",
                  marker_sha="7eec1cdb79ba059b17eb635ba545a2b041f084c2835c3274a821984d46cdcfa3",
                  receipt_sha="b0aa9aa91d0b7a68335fb86f098dbdab711363ae58c9d19543d8291421f220e8",
                  pin=("4.38.0-rc2","b812fbdacc61221f732a61f451e5a67a334e271a634272d4fca2f537a2e4f84a",
                       "f0762daa887268d43a6198ba4c4eed7f8e3ad59b","b7808c32e98265187e4a9da8ff7380cebbf94efc"),
                  before_sha="b9a1070dc21f8170c1257faa32c2b4dd48a831257bcaa19c8799f2ebd2c9ee5d",
                  after_sha="31ae7bff51344f8cd2e07db130f31b4590043ce9e64c7343d7bdc85ff1febea7",
                  old_roots=old,new_roots=tuple(sorted(set(old)|added)))
        self.assertEqual(p.admitted_new_roots(**args),added)
        for key,value in (
            ("owner","other"),("marker","lean/q810-separation-query/APPEND-ONLY-STAGE8-SHA256SUMS"),
            ("marker_sha","f"*64),("marker_sha","8c8c13224975837440bb8431acecad109c4d0327bea5d1faa2ce6eb342453f30"),
            ("receipt_sha","f"*64),("before_sha","f"*64),("after_sha","f"*64),
            ("pin",args["pin"][:-1]+("f"*40,)),("old_roots",old[:-1]),
            ("old_roots",old+old[:1]),("new_roots",tuple(sorted(added))),
            ("new_roots",args["new_roots"][:-1]),
            ("new_roots",tuple(sorted(set(args["new_roots"])|{"Mathlib.Data.Nat.Basic"}))),
            ("new_roots",args["new_roots"]+args["new_roots"][:1])):
            with self.subTest(key=key,value=value):
                self.assertEqual(p.admitted_new_roots(**dict(args,**{key:value})),frozenset())

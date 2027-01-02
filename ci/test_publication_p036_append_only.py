"""Exact source-level P036 gate controls, not proof replay or policy activation."""
from dataclasses import replace
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

try:
    import publication_p036_append_only as p
except ModuleNotFoundError:
    p=None
from publication_append_only import classify_append_only, PublicationContext, ModuleObservation, ResultRow, canonical

ROOT=Path(__file__).resolve().parents[1]

class Scope(unittest.TestCase):
    def setUp(self):
        self.group="p036-rank5-squarezero"
        self.origin=(53053132182,164280114990,"a791b6ac9afc2ed360325c31b8a2c1c4a31a3f1b","63ff772f61d583689deab0ef6e6dfbf31627419d")
        def m(n,ds=()):return ModuleObservation(("repo",self.group,self.group+"/"+n+".lean"),n.encode(),ds)
        def r(n,m):return ResultRow(n,m,canonical({"declaration":n,"file":self.group+"/"+m+".lean","axioms":[],"sorry_count":0}))
        self.old=PublicationContext(self.group,("approved",), (("A",m("A")),("B",m("B",("A",))),("U",m("U"))),
                                     ("Mathlib.Old",),(r("a","A"),r("u","U")))
        self.new=replace(self.old,modules=self.old.modules+(("C",m("C",("B",))),),
                         rows=self.old.rows+(r("c","C"),),external_roots=("Mathlib.New","Mathlib.Old"))
        self.auth=lambda c,o:c==self.old and o==self.origin
    def classify(self,new=None,history=None,before=None,roots=frozenset({"Mathlib.New"}),authorized=None):
        return classify_append_only(history or self.old,before or self.old,new or self.new,self.origin,
                                    authorized or self.auth,group=self.group,historical=self.origin,new_roots=roots)
    def test_explicit_new_roots_same_owner_narrow(self):
        out=self.classify()
        self.assertEqual(out.new_modules,("C",))
        self.assertEqual(out.build_closure,("A","B","C"))
        self.assertEqual(out.fresh,(self.new.rows[-1],))
        self.assertEqual(out.inherited,self.old.rows)
    def test_wrong_roots_scope_policy_graph_and_old_declaration(self):
        self.assertIsNone(self.classify(roots=frozenset()))
        self.assertIsNone(self.classify(new=replace(self.new,external_roots=("Mathlib.New",))))
        self.assertIsNone(self.classify(new=replace(self.new,external_roots=("Mathlib.New","Mathlib.Old","Mathlib.Unknown"))))
        self.assertIsNone(self.classify(new=replace(self.new,semantic_policy=("changed",))))
        self.assertIsNone(self.classify(authorized=lambda *_:False))
        for mod in (
            replace(dict(self.old.modules)["A"],source=b"different"),
            replace(dict(self.old.modules)["A"],parents=("C",)),
            replace(dict(self.old.modules)["A"],parents=("Unknown",)),
        ):
            mods=dict(self.new.modules);mods["A"]=mod
            self.assertIsNone(self.classify(new=replace(self.new,modules=tuple(sorted(mods.items())))))
        self.assertIsNone(self.classify(new=replace(self.new,rows=(replace(self.old.rows[0],owner="U"),)+self.new.rows[1:])))
        self.assertIsNone(self.classify(new=replace(self.new,rows=self.old.rows+(replace(self.new.rows[-1],owner="A"),))))
        self.assertIsNone(self.classify(new=replace(self.new,rows=self.new.rows+(self.new.rows[-1],))))

class RealGit(unittest.TestCase):
    def setUp(self):
        self.assertIsNotNone(p,"P036 data gate not implemented")
    def test_actual_source_gate_and_mutations(self):
        if not os.environ.get("P036_CANDIDATE_FIXTURE"):
            self.skipTest("actual public historical and isolated candidate refs not present in routine CI")
        self.assertEqual(p.qualify_git(ROOT)["old_count"],293)
        self.assertEqual(p.qualify_git(ROOT)["new_count"],19)
        self.assertEqual(p.qualify_git(ROOT)["fresh_count"],54)
        # Build true Git trees on a private temporary index; no proof checkout
        # mutation. Override only the candidate rev argument, not pinned receipt.
        def git(*args,**kw):return subprocess.check_output(["git","-C",str(ROOT),*args],**kw)
        with tempfile.TemporaryDirectory() as d:
            env=dict(os.environ,GIT_INDEX_FILE=str(Path(d)/"index"))
            def mutant(path, transform, mode="100644"):
                git("read-tree",p.CANDIDATE,env=env)
                previous=git("show",f"{p.CANDIDATE}:{path}")
                changed=transform(previous)
                oid=git("hash-object","-w","--stdin",input=changed).decode().strip()
                git("update-index","--add","--cacheinfo",mode,oid,path,env=env)
                return git("write-tree",env=env).decode().strip()
            for path,fn,mode in (
                (p.PREFIX+"RankFivePencilCore.lean",lambda b:b+b"\n-- changed old", "100644"),
                (p.PREFIX+"lean-toolchain",lambda b:b"leanprover/lean4:v4.35.0\n","100644"),
                (p.RECEIPT,lambda b:b+b" ","100644"),
                (p.MANIFEST,lambda b:b+b"\n","100644"),
                (p.PREFIX+"RankFiveHalfRootRank.lean",lambda b:b,"120000"),
                (p.CATALOG,lambda b:b.replace(b"RankFiveCanonical.original_gonshor_after_algebraicClosure",
                                            b"RankFiveCanonical.forged",1),"100644"),
                (p.CATALOG,lambda b:b.replace(b"RankFiveHalfRootRank.lean",b"RankFivePencilCore.lean",1),"100644"),
            ):
                with self.subTest(path=path,mode=mode),self.assertRaises(ValueError):
                    p.qualify_git(ROOT,head=mutant(path,fn,mode=mode))

class FirstPhaseFallback(unittest.TestCase):
    def groups(self, count=312, targets=145, added=19):
        from types import SimpleNamespace
        return {p.GROUP:SimpleNamespace(files={**{f"RankFiveHalfRoot{i}":None for i in range(added)},
                                               **{f"Old{i}":None for i in range(count-added)}},
                                        results=dict.fromkeys(range(targets)))}
    def invoke(self,groups,root):
        from types import SimpleNamespace
        return p.try_qualified_p036(None,groups,p.GROUP,SimpleNamespace(ROOT=root),None,
                                     p.EXPECTED_PIN["lean"],{p.EXPECTED_PIN["lean"]:("sha",p.EXPECTED_PIN["lean_commit"],p.EXPECTED_PIN["mathlib_commit"])})
    def marker(self,root):
        marker=root/p.MANIFEST
        marker.parent.mkdir(parents=True)
        marker.write_text("phase")
    def test_failed_first_phase_does_not_replay_old_parent(self):
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as td:
            root=Path(td)
            self.marker(root)
            with patch.dict(os.environ,{"GITHUB_EVENT_NAME":"pull_request","FRESH":"false"}), \
                 patch.object(p,"governed_checkout",side_effect=ValueError("bad synthetic merge")):
                with self.assertRaisesRegex(RuntimeError,"no historical full replay"):
                    self.invoke(self.groups(),root)
            with patch.dict(os.environ,{"GITHUB_EVENT_NAME":"workflow_dispatch","FRESH":"false"}):
                self.assertIsNone(self.invoke(self.groups(),root))
    def test_first_phase_marker_with_malformed_shape_fails_closed(self):
        from types import SimpleNamespace
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as td:
            root=Path(td);self.marker(root)
            with patch.dict(os.environ,{"GITHUB_EVENT_NAME":"pull_request","FRESH":"false"}), \
                 patch.object(p,"governed_checkout",return_value=("a"*40,"b"*40)), \
                 patch.object(p.subprocess,"run",return_value=SimpleNamespace(returncode=1)):
                for count,targets,added in ((310,145,19),(311,145,19),(312,144,19),(312,146,19),(312,145,18)):
                    with self.subTest(count=count,targets=targets,added=added),self.assertRaisesRegex(RuntimeError,"no historical full replay"):
                        self.invoke(self.groups(count,targets,added),root)
    def test_absent_marker_or_already_admitted_phase_preserves_ordinary(self):
        from types import SimpleNamespace
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as td:
            root=Path(td)
            with patch.dict(os.environ,{"GITHUB_EVENT_NAME":"pull_request","FRESH":"false"}), \
                 patch.object(p,"governed_checkout",side_effect=ValueError("must not touch absent phase")):
                self.assertIsNone(self.invoke(self.groups(),root))
            self.marker(root)
            with patch.dict(os.environ,{"GITHUB_EVENT_NAME":"pull_request","FRESH":"false"}), \
                 patch.object(p,"governed_checkout",return_value=("a"*40,"b"*40)), \
                 patch.object(p.subprocess,"run",return_value=SimpleNamespace(returncode=0)):
                self.assertIsNone(self.invoke(self.groups(311,144,18),root))

class HistoricalLog(unittest.TestCase):
    def test_copied_acceptance_lines_not_authentic_full_log(self):
        forged=("\n".join(p.LOG_LINES)+"\n").encode()
        self.assertNotEqual(sha256(forged).hexdigest(),p.HISTORICAL_LOG_SHA)
        with self.assertRaisesRegex(ValueError,"historical log digest"):
            p.validate_history_log(forged)

if __name__=="__main__":
    unittest.main()

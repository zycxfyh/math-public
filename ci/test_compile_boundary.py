"""UNRUN: tests first for new isolated compile-key boundary, no Lean process."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
from incremental import environment, fingerprints, save, restore
from replay import verify_report

class CompileBoundary(TestCase):
    def setUp(self):
        t=TemporaryDirectory(); self.addCleanup(t.cleanup)
        self.root=Path(t.name); self.ci=self.root/"ci"; self.ci.mkdir()
        (self.root/".github/workflows").mkdir(parents=True)
        (self.root/".github/workflows/lean.yml").write_text("name: replay\n")
        for name in ("catalog","replay","scheduler","toolchain","incremental"):
            (self.ci/(name+".py")).write_text("# stable compile consumer "+name)
        (self.ci/"plan.py").write_text("# selection v1")
        self.addCleanup(patch.stopall)
        patch("incremental.__file__",str(self.ci/"incremental.py")).start()
    def env(self,pins=("lean","mathlib"),upstream=None,opts=()):
        return environment("family",pins,upstream,opts)
    def test_planner_navigation_only(self):
        before=self.env()
        (self.ci/"plan.py").write_text("# selection v2: ignore ordinary generated navigation")
        self.assertEqual(before,self.env())
    def test_compile_and_unknown_code_fail_closed(self):
        for name in ("catalog","replay","scheduler","toolchain","incremental"):
            with self.subTest(name=name):
                before=self.env()
                p=self.ci/(name+".py"); p.write_text(p.read_text()+"\n# changed")
                self.assertNotEqual(before,self.env())
        before=self.env()
        (self.ci/"unknown_helper.py").write_text("# new shared code")
        self.assertNotEqual(before,self.env())
        before=self.env()
        (self.ci/"newpackage").mkdir()
        (self.ci/"newpackage"/"helper.py").write_text("# new nested shared code")
        self.assertNotEqual(before,self.env())
    def test_workflow_pin_and_flags_fail_closed(self):
        before=self.env()
        for env in (self.env(pins=("other","mathlib")),self.env(upstream=("P","repo","rev")),
                    self.env(opts=("-DautoImplicit=false",))):
            self.assertNotEqual(before,env)
        (self.root/".github/workflows/lean.yml").write_text("name: new replay\n")
        self.assertNotEqual(before,self.env())
    def test_real_restore_with_planner_edit_and_leaf_edit(self):
        files={n:self.root/(n+".lean") for n in ("A","B","C")}
        graph={"A":[],"B":["A"],"C":[]}
        for n,p in files.items():
            p.write_text(n); p.with_suffix(".olean").write_bytes(n.encode())
        keys0=fingerprints(files,graph,self.env())
        archive=self.root/"cache.zip"; save(archive,self.root,keys0)
        (self.ci/"plan.py").write_text("# navigation only changed")
        self.assertEqual(restore(archive,self.root/"same",fingerprints(files,graph,self.env()),graph),set(files))
        files["A"].write_text("new A")
        self.assertEqual(restore(archive,self.root/"leaf",fingerprints(files,graph,self.env()),graph),{"C"})
    def test_target_policy_still_requires_new_actual_report(self):
        before=self.env()
        lean=self.root/"lean"; lean.mkdir()
        (lean/"formalization.yaml").write_text("old targets and axiom policy")
        old=self.env()
        (lean/"formalization.yaml").write_text("new targets and axiom policy")
        self.assertEqual(before,old)
        self.assertEqual(old,self.env())
        report="'A.t' depends on axioms: [propext]\n"
        verify_report({"A.t":frozenset({"propext"})},report)
        with self.assertRaises(ValueError):
            verify_report({"A.t":frozenset()},report)


    def test_identical_body_different_source_owner_path(self):
        a=self.root/"producerA"/"M.lean"
        b=self.root/"producerB"/"M.lean"
        for p in (a,b):
            p.parent.mkdir(); p.write_text("theorem t : True := True.intro")
        self.assertNotEqual(fingerprints({"M":a},{"M":[]},self.env()),
                            fingerprints({"M":b},{"M":[]},self.env()))

    def test_compiler_may_not_import_excluded_planner(self):
        for body in ("import plan\n","from plan import select\n","import importlib\n"):
            (self.ci/"unknown_helper.py").write_text(body)
            with self.assertRaisesRegex(ValueError,"planner boundary"):
                self.env()

    def test_stable_production_identity_independent_of_checkout(self):
        a=self.root/"oldcheckout"/"M.lean"; b=self.root/"newcheckout"/"M.lean"
        for p in (a,b):
            p.parent.mkdir();p.write_text("theorem t : True := True.intro")
        ids={"M":("repo","producer","producer/M.lean")}
        self.assertEqual(fingerprints({"M":a},{"M":[]},self.env(),source_ids=ids),
                         fingerprints({"M":b},{"M":[]},self.env(),source_ids=ids))
        self.assertNotEqual(fingerprints({"M":a},{"M":[]},self.env(),source_ids=ids),
                            fingerprints({"M":b},{"M":[]},self.env(),source_ids={"M":("repo","other","other/M.lean")}))

    def test_actual_moved_planner_selection(self):
        from plan import select
        import catalog
        lean=self.root/"lean";lean.mkdir()
        (lean/"README.md").write_text("generated")
        groups={"a","b"}
        with patch.object(catalog,"ROOT",self.root),patch.object(catalog,"LEAN",lean):
            self.assertEqual(select(groups,["lean/README.md","lean/a/A.lean"]),{"a"})
            self.assertEqual(select(groups,["ci/plan.py"]),groups)
            self.assertEqual(select(groups,["lean/nonexistent/A.lean"]),groups)

    def test_production_source_identity_bound_to_repo_or_exact_upstream(self):
        from replay import source_identities
        import catalog,replay
        lean=self.root/"lean"; p=lean/"producer"/"M.lean"
        p.parent.mkdir(parents=True); p.write_text("theorem x : True := True.intro")
        outside=self.root/"outside.lean"; outside.write_text("theorem x : True := True.intro")
        with patch.object(catalog,"LEAN",lean),patch.object(replay,"LEAN",lean):
            self.assertEqual(source_identities({"M":p},None,"consumer"),
                             {"M":("repo","producer","producer/M.lean")})
            with self.assertRaises(ValueError):
                source_identities({"M":outside},None,"consumer")
            up=self.root/"upstream"; up.mkdir()
            q=up/"U.lean";q.write_text("def x:=1")
            with patch.object(replay,"EXTRA",{"consumer":("U","repo","rev")}):
                self.assertEqual(source_identities({"U":q},("U",up),"consumer"),
                                 {"U":("upstream",("U","repo","rev"),"U.lean")})

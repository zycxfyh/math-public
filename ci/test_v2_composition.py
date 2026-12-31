from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import catalog, replay, plan
from incremental import environment, fingerprints

class Composition(TestCase):
    def test_foreign_source_owner_changes_consumer_key_not_selection_only(self):
        with TemporaryDirectory() as tmp:
            root=Path(tmp); lean=root/"lean"
            a=lean/"producer"/"A.lean"; c=lean/"consumer"/"C.lean"
            for p in (a,c): p.parent.mkdir(parents=True); p.write_text("import Init\n")
            c.write_text("import A\n")
            groups={"producer":catalog.Group("producer",files={"A":a}),
                    "consumer":catalog.Group("consumer",files={"C":c}),
                    "unrelated":catalog.Group("unrelated")}
            with patch.object(catalog,"LEAN",lean),patch.object(catalog,"ROOT",root),patch.object(replay,"LEAN",lean),patch.object(catalog,"FOREIGN",{"consumer":{"producer":("A",)}},create=True),patch("replay.version",return_value="4.35.0"):
                self.assertEqual(plan.select(groups,["lean/producer/A.lean"]),{"producer","consumer"})
                files=dict(groups["consumer"].files)
                graph,roots=replay.dependencies(files,header=replay.navigation_imports,groups=groups,group="consumer",origins={"C":"consumer"})
                self.assertEqual(graph,{"A":[],"C":["A"]})
                self.assertEqual(groups["consumer"].files,{"C":c})
                ids=replay.source_identities(files,None,"consumer")
                self.assertEqual(ids["A"],("repo","producer","producer/A.lean"))
                old=fingerprints(files,graph,"env",source_ids=ids)
                a.write_text("import Lean\n")
                new=fingerprints(files,graph,"env",source_ids=ids)
                self.assertNotEqual(old["A"],new["A"])
                self.assertNotEqual(old["C"],new["C"])

    def test_source_ancestor_symlink_rejected(self):
        with TemporaryDirectory() as tmp:
            root=Path(tmp); lean=root/"lean"; lean.mkdir()
            real=lean/"real"; real.mkdir()
            (real/"A.lean").write_text("import Init\n")
            alias=lean/"alias"
            try: alias.symlink_to(real,target_is_directory=True)
            except OSError as e: self.skipTest(str(e))
            with patch.object(catalog,"LEAN",lean),patch.object(replay,"LEAN",lean):
                with self.assertRaises(ValueError):
                    replay.source_identities({"A":alias/"A.lean"},None,"alias")

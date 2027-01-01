from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import hashlib, json, sys

from catalog import Group, catalog, NCI3, NCI4
from plan import select
import catalog as c
import replay
import toolchain

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from atlas import reader

A="iar-cover-19-4-3-critical-profile"
B="fixture-cover29"
M="IARCover1943Excess"
N="IARCover2952Support"

class StopReplay(Exception): pass

class Refined(TestCase):
    def test_real_c19_selects_fixture_c29(self):
        groups={A: Group(A), B: Group(B), "unrelated":Group("unrelated")}
        with patch.object(c,"FOREIGN",{B:{A:(M,)}},create=True):
            self.assertEqual(select(groups,[f"lean/{A}/{M}.lean"]),{A,B})

    def test_topology_marker_removal(self):
        groups={"foo":Group("foo"),"other":Group("other")}
        self.assertEqual(select(groups,["lean/foo/sub/lean-toolchain"]),set(groups))

    def test_real_sources_atlas_edge(self):
        p=ROOT/"lean"/A/(M+".lean")
        tmp=TemporaryDirectory(dir=ROOT); self.addCleanup(tmp.cleanup)
        q=Path(tmp.name)/"FixtureConsumer.lean"
        q.write_text("import IARCover1943Excess\n",encoding="utf8")
        self.assertEqual(hashlib.sha256(p.read_bytes()).hexdigest(),"73adec9a942109e6fc019a0b3759e35d9ce68476ea46ccfb12ce3f3cf2ec7526")
        self.assertIn("import IARCover1943Excess",q.read_text(encoding="utf8"))
        groups={A:Group(A,files={M:p}),B:Group(B,files={N:q})}
        data={"families":[{"id":"c19","groups":[{"id":A,"lean":"4.35.0"}],"declarations":[]},{"id":"c29","groups":[{"id":B,"lean":"4.35.0"}],"declarations":[]}],"revision":"fixture"}
        files={}
        with patch.object(c,"FOREIGN",{B:{A:(M,)}},create=True),patch.object(reader.proofs,"catalog",return_value=groups),patch.object(reader,"ROOT",ROOT):
            reader.sources(data,files)
        rows=json.loads(files["modules.json"])["modules"]
        self.assertEqual(len(rows),2)
        qrow=next(x for x in rows if x["group"]==B)
        self.assertEqual(rows[qrow["imports"][0]]["group"],A)

    def test_actual_distinct_nci_pins(self):
        self.assertEqual(toolchain.version(NCI3),"4.38.0-rc2")
        self.assertEqual(toolchain.version(NCI4),"4.35.0")
        self.assertEqual(select({NCI3,NCI4},["lean/nci-height3/A.lean"]),{NCI3,NCI4})

    def test_transitive_foreign_reserved_root_rejected(self):
        with TemporaryDirectory(dir=ROOT.parent) as tmp:
            p=Path(tmp)/"A.lean"; m=Path(tmp)/"Mathlib.X.lean"; q=Path(tmp)/"C.lean"
            p.write_text("import Mathlib.X\n");m.write_text("def x:=1\n");q.write_text("import A\n")
            groups={"p":Group("p",files={"A":p,"Mathlib.X":m}),"q":Group("q",files={"C":q})}
            with patch.object(c,"FOREIGN",{"q":{"p":("A",)}}),patch("replay.version",return_value="4.35.0"):
                with self.assertRaisesRegex(ValueError,"reserved"):
                    replay.dependencies({"C":q},header=replay.navigation_imports,groups=groups,group="q",origins={"C":"q"})

    def test_global_foreign_cycle(self):
        with TemporaryDirectory(dir=ROOT.parent) as tmp:
            root=Path(tmp); a=root/"p"/"A.lean"; b=root/"q"/"B.lean"
            a.parent.mkdir();b.parent.mkdir();a.write_text("def a:=1\n");b.write_text("def b:=1\n")
            groups={"p":Group("p",files={"A":a}),"q":Group("q",files={"B":b})}
            with patch.object(c,"LEAN",root),patch.object(c,"FOREIGN",{"p":{"q":("B",)},"q":{"p":("A",)}}):
                with self.assertRaises(ValueError): c.validate_foreign(groups)

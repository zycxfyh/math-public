from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch
import catalog as c
import replay, plan

class OwnerFinal(TestCase):
    def test_legacy_edge_inside_foreign_fixedpoint(self):
        groups={"producer":c.Group("producer"),c.NCI3:c.Group(c.NCI3),c.NCI4:c.Group(c.NCI4)}
        with patch.object(c,"FOREIGN",{c.NCI3:{"producer":("A",)}}):
            self.assertEqual(plan.select(groups,["lean/producer/A.lean"]),set(groups))

    def test_legacy_edge_inside_global_cycle_check(self):
        with TemporaryDirectory() as tmp:
            lean=Path(tmp)
            a=lean/c.NCI4/"A.lean"
            a.parent.mkdir();a.write_text("import Init\n")
            groups={c.NCI3:c.Group(c.NCI3),c.NCI4:c.Group(c.NCI4,files={"A":a})}
            with patch.object(c,"LEAN",lean),patch.object(c,"FOREIGN",{c.NCI3:{c.NCI4:("A",)}}):
                with self.assertRaises(ValueError):
                    c.validate_foreign(groups)

    def test_pinned_upstream_name_cannot_be_shadowed_by_local(self):
        with TemporaryDirectory() as tmp:
            root=Path(tmp);up=root/"up";(up/"U").mkdir(parents=True)
            (up/"U"/"A.lean").write_text("import Init\n")
            local=root/"Local.lean";local.write_text("import Init\n")
            consumer=root/"Consumer.lean";consumer.write_text("import U.A\n")
            with self.assertRaisesRegex(ValueError,"[Ss]hadow"):
                replay.dependencies({"Consumer":consumer,"U.A":local},("U",up),header=replay.navigation_imports)

    def test_upstream_origin_cannot_consume_existing_local_name(self):
        with TemporaryDirectory() as tmp:
            root=Path(tmp);up=root/"up";(up/"U").mkdir(parents=True)
            (up/"U"/"A.lean").write_text("import Local\n")
            local=root/"Local.lean";local.write_text("import Init\n")
            consumer=root/"Consumer.lean";consumer.write_text("import U.A\n")
            with self.assertRaisesRegex(ValueError,"[Ss]hadow"):
                replay.dependencies({"Consumer":consumer,"Local":local},("U",up),header=replay.navigation_imports)

    def test_legitimate_same_prefix_local_adapter_with_no_upstream_twin(self):
        with TemporaryDirectory() as tmp:
            root=Path(tmp);up=root/"up";(up/"U").mkdir(parents=True)
            official=up/"U"/"A.lean";official.write_text("import Init\n")
            local=root/"Adapter.lean";local.write_text("import U.A\n")
            consumer=root/"Consumer.lean";consumer.write_text("import U.Adapter\n")
            files={"Consumer":consumer,"U.Adapter":local}
            graph,_=replay.dependencies(files,("U",up),header=replay.navigation_imports)
            self.assertEqual(graph,{"Consumer":["U.Adapter"],"U.Adapter":["U.A"],"U.A":[]})
            self.assertEqual(files["U.A"],official)

    def test_foreign_module_not_yet_staged_cannot_shadow_upstream(self):
        with TemporaryDirectory() as tmp:
            root=Path(tmp);up=root/"up";(up/"U").mkdir(parents=True)
            (up/"U"/"A.lean").write_text("import Init\n")
            foreign=root/"A.lean";foreign.write_text("import Init\n")
            consumer=root/"Consumer.lean";consumer.write_text("import U.A\n")
            groups={"p":c.Group("p",files={"U.A":foreign}),"q":c.Group("q",files={"Consumer":consumer})}
            with patch.object(c,"FOREIGN",{"q":{"p":("U.A",)}}),patch("replay.version",return_value="4.35.0"):
                with self.assertRaisesRegex(ValueError,"[Ss]hadow"):
                    replay.dependencies({"Consumer":consumer},("U",up),header=replay.navigation_imports,groups=groups,group="q",origins={"Consumer":"q"})

    def test_v2_cache_namespace_is_not_v1(self):
        workflow=Path(__file__).resolve().parents[1]/".github/workflows/lean.yml"
        text=workflow.read_text(encoding="utf8")
        self.assertNotIn("proof-v1-",text)
        self.assertEqual(text.count("proof-v2-"),3)

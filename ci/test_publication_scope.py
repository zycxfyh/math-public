"""Focused classifier controls, UNRUN. Synthetic context + actual known names.

A real caller must independently obtain history/before/current native
contexts and historical official provenance. These tests do not claim that.
"""
import unittest
from dataclasses import replace
from publication_append_only import *

def module(name,parents=(),source=None):
    return ModuleObservation(("repo",GROUP,name+".lean"),source or name.encode(),parents)

def row(name,owner,axioms=("Classical.choice","propext")):
    return ResultRow(name,owner,canonical({"declaration":name,"file":GROUP+"/"+owner+".lean",
                                           "axioms":list(axioms),"sorry_count":0}))

class PublicationTests(unittest.TestCase):
    def setUp(self):
        # Small fixture representing the actual old sole mod11 owner and new
        # five M9 names; actual full 67 roster/graph and raw Git trial separate.
        oldrows=(row("mod11_irred_check","OPL144Audit"),)
        oldmods=(("OPL144Audit",module("OPL144Audit",("OPL144Code",))),
                 ("OPL144Code",module("OPL144Code")))
        self.old=PublicationContext(GROUP,("semantic-pin-and-policy-fixture",),oldmods,(),oldrows)
        names=("irreducible_check9","fixed8_codes_exact","orbit9_size","orbit9_avoids_fixed","orbit9_covers_outside")
        fresh=tuple(row("OPL144."+n,"OPL144M9Orbit") for n in names)
        self.new=replace(self.old,modules=oldmods+(
            ("OPL144M9Orbit",module("OPL144M9Orbit",("OPL144Code",))),
            ("OPL144M9OrbitAudit",module("OPL144M9OrbitAudit",("OPL144M9Orbit",)))),
            rows=oldrows+fresh)
        self.authorized=lambda ctx,origin:ctx==self.old and origin==HISTORICAL
    def classify(self,new=None,before=None,history=None,origin=HISTORICAL,authorized=None):
        return classify_append_only(history or self.old,before or self.old,new or self.new,
                                    origin,authorized or self.authorized)
    def test_exact_history_only_new_rows(self):
        d=self.classify()
        self.assertEqual(d.inherited,self.old.rows)
        self.assertEqual(d.fresh,self.new.rows[1:])
        self.assertEqual(d.new_modules,("OPL144M9Orbit","OPL144M9OrbitAudit"))
        self.assertEqual(d.build_closure,("OPL144Code","OPL144M9Orbit","OPL144M9OrbitAudit"))
    def test_fake_origin_and_no_authority(self):
        self.assertIsNone(self.classify(origin=(0,0,"","")))
        self.assertIsNone(self.classify(authorized=lambda ctx,origin:False))
    def test_fabricated_old_context_equal_current(self):
        bad=replace(self.old,semantic_policy=("fabricated",))
        self.assertIsNone(self.classify(before=bad,history=bad,new=replace(self.new,semantic_policy=bad.semantic_policy)))
    def test_fabricated_same_count_policy_and_origin(self):
        # Same nominal policy, row count and claimed origin, but old source
        # observations differ. A bound historical authority must reject even
        # if the fabricated old context is internally consistent with new.
        oldmods=dict(self.old.modules)
        newmods=dict(self.new.modules)
        oldmods["OPL144Code"]=module("OPL144Code",source=b"fabricated old bytes")
        newmods["OPL144Code"]=oldmods["OPL144Code"]
        badold=replace(self.old,modules=tuple(sorted(oldmods.items())))
        badnew=replace(self.new,modules=tuple(sorted(newmods.items())))
        self.assertIsNone(self.classify(before=badold,history=badold,new=badnew))
    def test_code_change(self):
        mods=dict(self.new.modules);mods["OPL144Code"]=module("OPL144Code",source=b"changed")
        self.assertIsNone(self.classify(new=replace(self.new,modules=tuple(sorted(mods.items())))))
    def test_old_dependency_shadow_and_unknown(self):
        mods=dict(self.new.modules);mods["OPL144Audit"]=module("OPL144Audit",("OPL144M9Orbit",))
        self.assertIsNone(self.classify(new=replace(self.new,modules=tuple(sorted(mods.items())))))
        mods["OPL144Audit"]=module("OPL144Audit",("unresolved",))
        self.assertIsNone(self.classify(new=replace(self.new,modules=tuple(sorted(mods.items())))))
    def test_policy_or_root_changes(self):
        self.assertIsNone(self.classify(new=replace(self.new,semantic_policy=("changed-policy",))))
        self.assertIsNone(self.classify(new=replace(self.new,external_roots=("Mathlib.New",))))
    def test_old_owner_axioms_or_row_changes(self):
        for changed in (row("mod11_irred_check","OPL144Code"),row("mod11_irred_check","OPL144Audit",())):
            self.assertIsNone(self.classify(new=replace(self.new,rows=(changed,)+self.new.rows[1:])))
    def test_new_owner_must_be_new_and_duplicate_rejected(self):
        self.assertIsNone(self.classify(new=replace(self.new,rows=self.old.rows+(row("new","OPL144Code"),))))
        self.assertIsNone(self.classify(new=replace(self.new,rows=self.new.rows+(self.new.rows[-1],))))
    def test_old_module_removed(self):
        self.assertIsNone(self.classify(new=replace(self.new,modules=tuple(x for x in self.new.modules if x[0]!="OPL144Audit"))))

class HistoricalAuthorityTests(unittest.TestCase):
    def test_exact_checkout_and_negative(self):
        import publication_ordinary_authority as a
        raw=("\n".join(a.ORIGINAL_LINES)+"\n").encode()
        self.assertEqual(a.validate_checkout_log(raw),a.MERGE)
        for bad in (raw.replace(a.MERGE.encode(),b"0"*40),
                    raw.replace(b"67 declarations",b"66 declarations"),
                    raw+raw.splitlines(keepends=True)[0]):
            with self.assertRaises(ValueError):a.validate_checkout_log(bad)
    def test_forged_context_even_with_fixed_origin(self):
        import publication_ordinary_authority as a
        ctx=PublicationContext(GROUP,("fixture",),
            (("Code",module("Code")),),(),(row("not_historic","Code"),))
        origin=(a.RUN,a.ATTEMPT,a.JOB,a.MERGE,a.TREE)
        self.assertFalse(a.bind_context(origin,ctx,HISTORICAL))
    def test_original_full_route_for_other_or_incomplete_group(self):
        import ordinary_publication as o
        self.assertIsNone(o.try_qualified_ordinary(None,{},"another-owner",None,None,None,None))
        from types import SimpleNamespace
        self.assertIsNone(o.try_qualified_ordinary(None,{GROUP:SimpleNamespace(files={},results={})},GROUP,None,None,None,None))

if __name__=="__main__":unittest.main()

"""Exact previous real GH certificate; changed current coordinates here are test-only."""
import copy,json,unittest
from pathlib import Path
import opl144_pilot as p
r=Path(__file__).parent/'fixtures'
raw=(r/'legacy-receipt.json').read_bytes()
doc=json.loads(raw)
run=json.loads((r/'legacy-run.json').read_bytes())
jobs=json.loads((r/'legacy-jobs.json').read_bytes())['jobs']
artifact=json.loads((r/'legacy-artifact.json').read_bytes())
old=doc['request']
identity=(run['id'],run['run_attempt'],artifact['id'],artifact['digest'].removeprefix('sha256:'))
current={k:v for k,v in old.items() if k!='products'}
current.update(commit='1'*40,tree='2'*40,pilot=p.file_sha(Path(p.__file__))) # test-only current, NOT a real approved new commit
class Compatibility(unittest.TestCase):
    def test_actual_prior_exact_identity(self):
        self.assertTrue(p.is_legacy_identity(*identity))
        p.validate_provenance(run,jobs,artifact,old['commit'],*identity)
        for i in range(4):
            bad=list(identity);bad[i]=0 if i<3 else '0'*64
            self.assertFalse(p.is_legacy_identity(*bad))
        expired=dict(artifact);expired['expired']=True
        with self.assertRaises(ValueError):p.validate_provenance(run,jobs,expired,old['commit'],*identity)
    def test_legacy_receipt_projection_keeps_products(self):
        expected=p.project_legacy_request(raw,current)
        self.assertEqual(expected,{**current,'products':old['products']})
        self.assertEqual(json.loads(raw),doc)  # original artifact never rewritten
    def test_legacy_wrong_code_or_forged_receipt_refused(self):
        bad=copy.deepcopy(doc);bad['request']['pilot']='4'*64
        with self.assertRaises(ValueError):p.project_legacy_request(p.canonical(bad),current)
        with self.assertRaises(ValueError):p.project_legacy_request(raw+b' ',current)
        c=dict(current);c['workflow']='5'*64
        with self.assertRaises(ValueError):p.project_legacy_request(raw,c)
    def test_legacy_semantics_change_refused(self):
        for key in ('env','pin','external','external_count','owners','target_row','expected_axioms','sources','scope'):
            with self.subTest(key=key):
                c=copy.deepcopy(current);c[key]=None
                with self.assertRaises(ValueError):p.project_legacy_request(raw,c)
        c=copy.deepcopy(current);c['sources']['OPL144Code']['sha']='a'*64
        with self.assertRaises(ValueError):p.project_legacy_request(raw,c)
    def test_actual_new_context_ancestry_gate(self):
        same={'status':'identical','merge_base_commit':{'sha':old['commit']},'base_commit':{'sha':old['commit']}}
        ahead={**same,'status':'ahead'}
        p.require_legacy_ancestry(same)
        p.require_legacy_ancestry(ahead)
        for bad in ({**same,'status':'diverged'},{**ahead,'merge_base_commit':{'sha':'0'*40}},
                    {**ahead,'base_commit':{'sha':'0'*40}}):
            with self.assertRaises(ValueError):p.require_legacy_ancestry(bad)
    def test_projected_legacy_partial_restore_still_clean(self):
        import tempfile
        expected=p.project_legacy_request(raw,current)
        with tempfile.TemporaryDirectory() as d:
            w=Path(d);out=w/'proof';out.mkdir();(out/'old.olean').write_bytes(b'stale')
            def no_observe():raise AssertionError('partial must not observe')
            new,reuse,reason=p.admit_restored(w,out,{'OPL144Code'},old['sources'],expected,no_observe)
            self.assertEqual(reuse,set());self.assertNotEqual(new,out)
            self.assertEqual(list(new.iterdir()),[]);self.assertTrue(reason)
    def test_unqualified_current_reader_identity_refused(self):
        c=dict(current);c['pilot']='9'*64
        with self.assertRaises(ValueError):p.project_legacy_request(raw,c)
if __name__=='__main__':unittest.main()

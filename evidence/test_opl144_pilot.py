import copy,hashlib,io,json,sys,unittest,zipfile,warnings
from pathlib import Path
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
try:import opl144_pilot as pilot
except ModuleNotFoundError:pilot=None
actual=json.loads((root/'fixtures'/'prior-run.json').read_text())
artifacts=json.loads((root/'fixtures'/'prior-artifacts.json').read_text())
sha='82fceb25bbe74640011990993a11e2c3c51e2bd9'
tree='63ff772f61d583689deab0ef6e6dfbf31627419d'
repo=1515083157
def example():
    # Schema fixture, NOT genuine authorized GitHub evidence.
    run=copy.deepcopy(actual)
    run.update(path='.github/workflows/lean-evidence-pilot.yml',head_sha=sha)
    job={'name':'OPL144 evidence pilot','conclusion':'success','status':'completed','steps':[{'name':n,'conclusion':'success'} for n in ('Test pilot boundary','Audit and seal','Upload evidence')]}
    a={'id':123,'name':'opl144-evidence-53041612796-1','digest':'sha256:'+'a'*64,'expired':False,'workflow_run':{'id':run['id'],'repository_id':repo,'head_repository_id':repo,'head_branch':'main','head_sha':sha}}
    return run,[job],a
def zipbytes(rows):
    f=io.BytesIO()
    with zipfile.ZipFile(f,'w',compression=zipfile.ZIP_STORED) as z:
        for k,v in rows:z.writestr(k,v)
    return f.getvalue()
class Tests(unittest.TestCase):
    def p(self):
        self.assertIsNotNone(pilot,'missing executable evidence pilot')
        return pilot
    def test_real_old_run_and_missing_artifact_refused(self):
        self.assertEqual(artifacts['total_count'],0)
        _,jobs,a=example()
        with self.assertRaises(ValueError):self.p().validate_provenance(actual,jobs,a,sha,53041612796,1,123,'a'*64)
    def test_exact_schema_accepts_only_structural_match(self):
        run,jobs,a=example()
        self.p().validate_provenance(run,jobs,a,sha,53041612796,1,123,'a'*64)
        for name,value in [('run_attempt',2),('event','pull_request'),('status','in_progress'),('conclusion','failure'),('head_branch','other')]:
            bad=dict(run);bad[name]=value
            with self.subTest(name=name),self.assertRaises(ValueError):self.p().validate_provenance(bad,jobs,a,sha,53041612796,1,123,'a'*64)
    def test_wrong_artifact_or_step_refused(self):
        run,jobs,a=example()
        for name,value in [('expired',True),('id',321),('digest','sha256:'+'b'*64),('name','other')]:
            bad=dict(a);bad[name]=value
            with self.subTest(name=name),self.assertRaises(ValueError):self.p().validate_provenance(run,jobs,bad,sha,53041612796,1,123,'a'*64)
        jobs[0]['steps'][-1]['conclusion']='skipped'
        with self.assertRaises(ValueError):self.p().validate_provenance(run,jobs,a,sha,53041612796,1,123,'a'*64)
    def test_zip_exact_single_member_and_digest(self):
        good=zipbytes([('payload.zip',b'proof')]);d=hashlib.sha256(good).hexdigest()
        self.assertEqual(self.p().outer_payload(good,d),b'proof')
        with self.assertRaises(ValueError):self.p().outer_payload(good,'0'*64)
        for rows in [[('../payload.zip',b'a')],[('payload.zip',b'a'),('extra',b'x')]]:
            bad=zipbytes(rows)
            with self.assertRaises(ValueError):self.p().outer_payload(bad,hashlib.sha256(bad).hexdigest())
    def test_request_exact_type_and_byte_canonicalization(self):
        self.assertTrue(self.p().request_matches({'n':1,'a':['x']},{'a':['x'],'n':1}))
        self.assertFalse(self.p().request_matches({'n':True},{'n':1}))
        self.assertFalse(self.p().request_matches({'policy':'a'},{'policy':'b'}))
    def test_wrong_actor_refused(self):
        run,jobs,a=example()
        for key in ('actor','triggering_actor'):
            bad=copy.deepcopy(run);bad[key]['id']+=1
            with self.assertRaises(ValueError):self.p().validate_provenance(bad,jobs,a,sha,53041612796,1,123,'a'*64)
    def test_build_context_mismatch_refuses_prior_objects(self):
        self.assertTrue(self.p().prior_context_matches({'pin':'a','products':{'M':'b'}},{'pin':'a'}))
        self.assertFalse(self.p().prior_context_matches({'pin':'a','products':{}},{'pin':'b'}))
        self.assertFalse(self.p().prior_context_matches({'pin':'a','products':{},'unknown':0},{'pin':'a'}))
    def test_inner_manifest_exact_before_read(self):
        good=zipbytes([('manifest.json',b'{"M":["k",{".olean":"d"}]}'),('M.olean',b'x')])
        # Mismatched actual bytes, stale key and duplicate manifest are rejected.
        with self.assertRaises(ValueError):self.p().validate_inner(good,{'M':'k'},('.olean',))
        with warnings.catch_warnings():
            warnings.simplefilter('ignore',UserWarning)
            bad=zipbytes([('manifest.json',b'{}'),('manifest.json',b'{}')])
        with self.assertRaises(ValueError):self.p().validate_inner(bad,{},('.olean',))
    def test_only_authenticated_prior_archive_can_restore(self):
        p=Path('trusted.zip')
        self.assertIsNone(self.p().archive_for(None))
        self.assertEqual(self.p().archive_for(p),p)
    def test_workflow_is_manual_only_without_ordinary_cache_or_write_permission(self):
        import yaml
        doc=yaml.load((root.parent/'.github/workflows/lean-evidence-pilot.yml').read_text(),Loader=yaml.BaseLoader)
        self.assertEqual(set(doc['on']),{'workflow_dispatch'})
        self.assertEqual(doc['permissions'],{'contents':'read','actions':'read'})
        self.assertFalse(any('actions/cache' in s.get('uses','') for s in doc['jobs']['pilot']['steps']))
    def test_manifest_products_match_receipt(self):
        manifest={'M':['key',{'.olean':'a'}]}
        self.p().require_manifest_products(manifest,{'M':{'.olean':'a'}})
        with self.assertRaises(ValueError):
            self.p().require_manifest_products(manifest,{'M':{'.olean':'b'}})
    def test_incomplete_or_mismatched_restore_is_fresh(self):
        import tempfile
        for kind in ['partial','mismatch','error','exact']:
            with self.subTest(kind=kind),tempfile.TemporaryDirectory() as d:
                w=Path(d);out=w/'proof';out.mkdir();(out/'old.olean').write_bytes(b'stale')
                def observe():
                    if kind=='partial':raise AssertionError('partial restore must not observe')
                    if kind=='error':raise OSError('object disappeared')
                    return {'products':1 if kind=='exact' else 2}
                new,reuse,reason=self.p().admit_restored(w,out,{'M'} if kind!='partial' else set(),
                                                           {'M':[]},{'products':1},observe)
                if kind=='exact':self.assertEqual((new,reuse,reason),(out,{'M'},None))
                else:
                    self.assertNotEqual(new,out);self.assertEqual(list(new.iterdir()),[])
                    self.assertEqual(reuse,set());self.assertTrue(reason)
                    self.assertTrue((out/'old.olean').exists())
    def test_job_endpoint_identity_mismatch(self):
        run,jobs,a=example()
        for key,val in [('run_id',53041612797),('run_attempt',2)]:
            bad=copy.deepcopy(jobs);bad[0][key]=val
            with self.assertRaises(ValueError):self.p().validate_provenance(run,bad,a,sha,53041612796,1,123,'a'*64)
if __name__=='__main__':unittest.main()

"""Small boundary controls. Actual candidate source/pin is checked at dispatch."""
import copy
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import yaml
import opl144_pilot as p
import opl144_m9_delta as m

class DeltaTests(unittest.TestCase):
    def setUp(self):
        self.status=dict(m.STAGED)
        self.modes=dict.fromkeys(m.STAGED,"100644")
        self.sources={k:(k+"\n").encode() for k in m.SOURCE}
        self.source_hashes={k:p.sha(v) for k,v in self.sources.items()}
        self.source_patch=patch.object(m,"SOURCE",self.source_hashes)
        self.source_patch.start();self.addCleanup(self.source_patch.stop)
        self.before={"status":{"main_results":[{"file":m.GROUP+"/OPL144Audit.lean",
                     "declaration":p.TARGET,"axioms":m.AXIOMS,"sorry_count":0}]}}
        self.after=copy.deepcopy(self.before)
        self.after["status"]["main_results"]+=m.expected_rows()
        self.old={m.MANIFEST:b"old checksum line\n",m.CATALOG:yaml.safe_dump(self.before).encode()}
        self.new={**self.sources,m.MANIFEST:self.old[m.MANIFEST]+b"".join(
            (v+"  "+Path(k).name+"\n").encode() for k,v in self.source_hashes.items()),
            m.CATALOG:yaml.safe_dump(self.after).encode()}
    def validate(self): return m.validate_delta(self.status,self.modes,self.old,self.new,yaml)
    def test_exact_delta(self):
        self.assertEqual(self.validate(),m.expected_rows())
    def test_wrong_source_or_extra_path(self):
        self.new[next(iter(self.sources))]=b"different"
        with self.assertRaises(ValueError):self.validate()
        self.new.update(self.sources);self.status["ci/replay.py"]="M"
        with self.assertRaises(ValueError):self.validate()
    def test_nonregular_and_manifest_changes(self):
        key=next(iter(self.sources));self.modes[key]="120000"
        with self.assertRaises(ValueError):self.validate()
        self.modes[key]="100644";self.new[m.MANIFEST]=b"stale"
        with self.assertRaises(ValueError):self.validate()
    def test_old_row_and_new_owner_immutable(self):
        self.after["status"]["main_results"][0]["axioms"]=[]
        self.new[m.CATALOG]=yaml.safe_dump(self.after).encode()
        with self.assertRaises(ValueError):self.validate()
        self.after["status"]["main_results"][0]["axioms"]=m.AXIOMS
        self.after["status"]["main_results"][-1]["file"]=m.GROUP+"/OPL144M9OrbitAudit.lean"
        self.new[m.CATALOG]=yaml.safe_dump(self.after).encode()
        with self.assertRaises(ValueError):self.validate()
    def test_new_output_contains_code_only_and_wrong_digest(self):
        with tempfile.TemporaryDirectory() as tmp:
            out=Path(tmp);old=out/"old";new=out/"new";old.mkdir();new.mkdir()
            data=b"code";(old/"OPL144Code.olean").write_bytes(data)
            (old/"OPL144Audit.olean").write_bytes(b"audit")
            member=lambda name,suffix:name+suffix
            with self.assertRaises(ValueError):
                m.copy_code(old,new,{".olean":"wrong"},member,(".olean",))
            m.copy_code(old,new,{".olean":p.sha(data)},member,(".olean",))
            self.assertEqual({x.name for x in new.iterdir()},{"OPL144Code.olean"})
    def test_actual_legacy_receipt_keeps_semantics(self):
        raw=(Path(p.__file__).parent/"fixtures"/"legacy-receipt.json").read_bytes()
        doc=p.exact_json(raw)
        current={k:v for k,v in doc["request"].items() if k!="products"}
        current.update(commit="a"*40,tree="b"*40,pilot=p.file_sha(Path(p.__file__)))
        self.assertEqual(p.project_legacy_request(raw,current)["products"],doc["request"]["products"])
        current["sources"]=copy.deepcopy(current["sources"])
        current["sources"]["OPL144Code"]["sha"]="0"*64
        with self.assertRaises(ValueError):p.project_legacy_request(raw,current)

if __name__=="__main__":unittest.main()

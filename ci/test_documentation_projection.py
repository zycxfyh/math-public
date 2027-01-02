"""Real Git document projection controls; no Lean or synthetic proof authority."""
import hashlib
import json
import unittest
import test_readme_selection as fixture
from test_readme_selection import git, put, commit

OWNER="lean/alpha/"
def digest(raw):return hashlib.sha256(raw).hexdigest()

class ProjectionTests(unittest.TestCase):
    setUp=fixture.QualifiedReadmeTests.setUp
    start=fixture.QualifiedReadmeTests.start
    change=fixture.QualifiedReadmeTests.change
    plan=fixture.QualifiedReadmeTests.plan

    def sums(self,name,paths):
        put(self.repo,OWNER+name,"".join(digest((self.repo/(OWNER+p)).read_bytes())+"  "+p+"\n" for p in paths))

    def receipt(self,name,obj):
        put(self.repo,OWNER+name,json.dumps(obj,sort_keys=True))

    def establish(self,case="plain"):
        self.start()
        if case=="plain":
            (self.repo/(OWNER+"SHA256SUMS")).unlink()
            self.receipt("NATIVE-PUBLIC-VERIFICATION.json",{"scope":"one source"})
            self.receipt("AXIOM-AUDIT.json",[{"name":"alpha_t"}])
            self.sums("SHA256SUMS.txt",["Source.lean","README.md","NATIVE-PUBLIC-VERIFICATION.json","AXIOM-AUDIT.json"])
            self.sums("PHASE-SHA256SUMS",["README.md","Source.lean"])
        elif case=="mapped":
            put(self.repo,OWNER+"NATIVE-PACKAGE-README.txt","Archived explanation\n")
            data=(self.repo/(OWNER+"NATIVE-PACKAGE-README.txt")).read_bytes()
            put(self.repo,OWNER+"NATIVE-PACKAGE-MANIFEST.txt",digest(data)+"  README.md\n")
            self.receipt("NATIVE-PUBLIC-VERIFICATION.json",{"original_zip_path_mapping":{
                "README.md":"NATIVE-PACKAGE-README.txt","SHA256SUMS.txt":"NATIVE-PACKAGE-MANIFEST.txt"}})
            self.sums("SHA256SUMS",["Source.lean","README.md","NATIVE-PACKAGE-README.txt","NATIVE-PACKAGE-MANIFEST.txt","NATIVE-PUBLIC-VERIFICATION.json"])
        elif case=="historical":
            self.receipt("NATIVE-PUBLIC-VERIFICATION.json",{"source_manifest":"SHA256SUMS","scope":"old exact source"})
            self.sums("SHA256SUMS",["Source.lean","README.md","NATIVE-PUBLIC-VERIFICATION.json"])
        elif case in {"archive","archive_crossowner"}:
            raw=(self.repo/(OWNER+"Source.lean")).read_bytes()
            rows=[{"path":OWNER+"Source.lean","bytes":len(raw),"sha256":digest(raw)},
                  {"path":OWNER+"README.md","bytes":1,"sha256":digest(b"x")},
                  {"path":OWNER+"SHA256SUMS","bytes":1,"sha256":digest(b"y")}]
            if case=="archive_crossowner":
                other=(self.repo/"lean/beta/README.md").read_bytes()
                rows.append({"path":"lean/beta/README.md","bytes":len(other),"sha256":digest(other)})
            self.receipt("SOURCE-PROJECTION-RECEIPT.json",{"archive":"fixture.zip","bytes":123,"sha256":"a"*64,
                "members":len(rows),"source_count":1,"source_bytes":len(raw),"audit_count":1,"group":"alpha",
                "exact_materialized_input_sha256":["b"*64],"rows":rows})
            self.sums("SHA256SUMS",["Source.lean","README.md","SOURCE-PROJECTION-RECEIPT.json"])
        else:raise AssertionError(case)
        parent=self.base;side=commit(self.repo,"historical introduction")
        tree=git(self.repo,"rev-parse",side+"^{tree}").stdout.decode().strip()
        env=dict(__import__("os").environ,GIT_AUTHOR_NAME="Fixture",GIT_AUTHOR_EMAIL="fixture@example.invalid",
                 GIT_COMMITTER_NAME="Fixture",GIT_COMMITTER_EMAIL="fixture@example.invalid")
        import subprocess
        merged=subprocess.check_output(["git","-C",str(self.repo),"commit-tree",tree,"-p",parent,"-p",side],
                                       input=b"accepted historical fixture\n",env=env).decode().strip()
        git(self.repo,"checkout","--detach",merged)
        self.base=merged
        self.origin=merged

    def amend_docs(self,case="plain",mutation=None):
        old=(self.repo/(OWNER+"README.md")).read_bytes()
        text="# Corrected explanation\n"
        if case in {"historical","archive"}:
            receipt="NATIVE-PUBLIC-VERIFICATION.json" if case=="historical" else "SOURCE-PROJECTION-RECEIPT.json"
            anchor=self.origin if mutation!="wrong_anchor" else "0"*40
            prefix="https://github.com/zycxfyh/math-public/blob/"+anchor+"/"+OWNER
            text+=f"[Historical receipt]({prefix}{receipt})\n[Historical manifest]({prefix}SHA256SUMS)\n"
            if case=="archive":text+="Archive SHA-256 "+"a"*64+"\n"
        self.change(OWNER+"README.md",text)
        new=(self.repo/(OWNER+"README.md")).read_bytes()
        for p in (self.repo/OWNER).glob("*SHA256SUMS*"):
            data=p.read_bytes()
            src=(digest(old)+"  README.md\n").encode()
            if src in data and not (mutation=="omitted" and p.name=="PHASE-SHA256SUMS"):
                p.write_bytes(data.replace(src,(digest(new)+"  README.md\n").encode()))
        if mutation=="other_row":
            p=self.repo/(OWNER+"SHA256SUMS.txt")
            lines=p.read_bytes().splitlines(keepends=True);p.write_bytes(b"".join(reversed(lines)))
        elif mutation=="receipt":
            self.receipt("NATIVE-PUBLIC-VERIFICATION.json",{"scope":"changed"})
            self.sums("SHA256SUMS.txt",["Source.lean","README.md","NATIVE-PUBLIC-VERIFICATION.json","AXIOM-AUDIT.json"])
        elif mutation=="extra":
            self.change(OWNER+"other.md","extra")
        commit(self.repo,"document projection candidate")

    def test_multi_manifest_and_receipts_zero(self):
        self.establish();self.amend_docs();self.assertEqual(self.plan(),[])
    def test_immutable_manifest_origin_zero(self):
        self.establish("historical");self.amend_docs("historical");self.assertEqual(self.plan(),[])
    def test_archived_native_mapping_zero(self):
        self.establish("mapped");self.amend_docs("mapped");self.assertEqual(self.plan(),[])
    def test_immutable_archive_projection_zero(self):
        self.establish("archive");self.amend_docs("archive");self.assertEqual(self.plan(),[])
    def test_omitted_manifest_rejected(self):
        self.establish();self.amend_docs(mutation="omitted");self.plan(fail=True)
    def test_other_manifest_row_reordered_not_qualified(self):
        self.establish();self.amend_docs(mutation="other_row");self.assertEqual(self.plan(),["alpha"])
    def test_changed_receipt_not_qualified(self):
        self.establish();self.amend_docs(mutation="receipt");self.assertEqual(self.plan(),["alpha"])
    def test_extra_path_not_qualified(self):
        self.establish();self.amend_docs(mutation="extra");self.assertEqual(self.plan(),["alpha"])
    def test_wrong_immutable_origin_not_qualified(self):
        self.establish("historical");self.amend_docs("historical","wrong_anchor");self.assertEqual(self.plan(),["alpha"])

    def test_bad_secondary_digest_fails_catalogue(self):
        self.establish();self.amend_docs()
        p=self.repo/(OWNER+"PHASE-SHA256SUMS")
        line=p.read_bytes().splitlines(keepends=True)
        p.write_bytes(b"0"*64+line[0][64:]+b"".join(line[1:]))
        commit(self.repo,"wrong secondary checksum");self.plan(fail=True)

    def test_same_owner_manifest_covering_changed_secondary_fails_without_hash_update(self):
        self.establish()
        p=self.repo/(OWNER+"SHA256SUMS.txt")
        with p.open("ab") as out:out.write((digest((self.repo/(OWNER+"PHASE-SHA256SUMS")).read_bytes())+"  PHASE-SHA256SUMS\n").encode())
        self.base=commit(self.repo,"root covers secondary manifest")
        self.amend_docs()
        self.plan(fail=True)

    def test_cross_owner_changed_readme_reference_not_qualified(self):
        self.establish()
        p=self.repo/"lean/beta/SHA256SUMS"
        old=digest((self.repo/(OWNER+"README.md")).read_bytes()).encode()
        with p.open("ab") as out:out.write(old+b"  ../alpha/README.md\n")
        self.base=commit(self.repo,"cross owner alias")
        self.amend_docs()
        new=digest((self.repo/(OWNER+"README.md")).read_bytes()).encode()
        p.write_bytes(p.read_bytes().replace(old,new))
        commit(self.repo,"cross owner hash correction")
        self.assertEqual(set(self.plan()),{"alpha","beta"})

    def test_symlink_receipt_not_qualified(self):
        self.establish()
        r=self.repo/(OWNER+"NATIVE-PUBLIC-VERIFICATION.json")
        old=r.read_bytes();r.unlink()
        put(self.repo,OWNER+"actual-receipt.json",old)
        r.symlink_to("actual-receipt.json")
        self.sums("SHA256SUMS.txt",["Source.lean","README.md","NATIVE-PUBLIC-VERIFICATION.json","actual-receipt.json","AXIOM-AUDIT.json"])
        self.base=commit(self.repo,"symlink evidence")
        self.amend_docs();self.assertEqual(self.plan(),["alpha"])

    def test_historical_receipt_bytes_must_match_base(self):
        self.establish("historical")
        self.receipt("NATIVE-PUBLIC-VERIFICATION.json",{"source_manifest":"SHA256SUMS","scope":"different historic receipt"})
        self.sums("SHA256SUMS",["Source.lean","README.md","NATIVE-PUBLIC-VERIFICATION.json"])
        self.base=commit(self.repo,"receipt replaced before docs PR")
        self.amend_docs("historical");self.assertEqual(self.plan(),["alpha"])

    def test_native_map_cannot_bind_current_explanation(self):
        self.establish("mapped")
        self.receipt("NATIVE-PUBLIC-VERIFICATION.json",{"original_zip_path_mapping":{"README.md":"README.md","SHA256SUMS.txt":"NATIVE-PACKAGE-MANIFEST.txt"}})
        self.sums("SHA256SUMS",["Source.lean","README.md","NATIVE-PACKAGE-README.txt","NATIVE-PACKAGE-MANIFEST.txt","NATIVE-PUBLIC-VERIFICATION.json"])
        self.base=commit(self.repo,"bad mapping admitted fixture only")
        self.amend_docs("mapped");self.assertEqual(self.plan(),["alpha"])

    def partial_mapping(self,invalid=False):
        self.establish("mapped")
        src=b"theorem alpha_t : True := trivial\n#print axioms alpha_t\n"
        put(self.repo,OWNER+"Source.lean",src)
        native=src.replace(b"#print axioms",b"-- #print axioms")
        p=self.repo/(OWNER+"NATIVE-PACKAGE-MANIFEST.txt")
        with p.open("ab") as out:out.write((digest(native)+"  Source.lean\n").encode())
        mapping={"README.md":"NATIVE-PACKAGE-README.txt","SHA256SUMS.txt":"NATIVE-PACKAGE-MANIFEST.txt"}
        if invalid=="destination_alias":
            mapping["Alias.lean"]="Source.lean"
            with p.open("ab") as out:out.write((digest(src)+"  Alias.lean\n").encode())
        self.receipt("NATIVE-PUBLIC-VERIFICATION.json",{
            "exact_new_and_ancillary_package_path_mapping":mapping,
            "migration_source_reconstruction":{"Source":{"file":"Other.lean" if invalid=="source" else "Source.lean","published_source_sha256":digest(src),
                "windows_native_source_sha256":digest(native),"equal_lean_object_sha256":"c"*64,
                "deferred_old_inline_axioms":2 if invalid is True else 1,
                "transform":"Remove arbitrary code" if invalid=="prefix" else "Prefix every exact line beginning #print axioms with -- "}}})
        self.sums("SHA256SUMS",["Source.lean","README.md","NATIVE-PACKAGE-README.txt","NATIVE-PACKAGE-MANIFEST.txt","NATIVE-PUBLIC-VERIFICATION.json"])
        self.base=commit(self.repo,"historical partial mapping fixture")
        self.amend_docs("mapped")

    def test_exact_historical_mapped_reconstruction_zero(self):
        self.partial_mapping();self.assertEqual(self.plan(),[])
    def test_wrong_historical_mapped_reconstruction_not_qualified(self):
        self.partial_mapping(invalid=True);self.assertEqual(self.plan(),["alpha"])


    def test_wrong_migration_source_name_not_qualified(self):
        self.partial_mapping(invalid="source");self.assertEqual(self.plan(),["alpha"])
    def test_wrong_migration_prefix_not_qualified(self):
        self.partial_mapping(invalid="prefix");self.assertEqual(self.plan(),["alpha"])

    def test_shallow_missing_historical_origin_fails_closed(self):
        self.establish("historical")
        self.change("CONTENTS.md","ordinary unrelated navigation\n")
        self.base=commit(self.repo,"later approved base")
        self.amend_docs("historical")
        shallow=self.root/"shallow"
        import subprocess
        subprocess.run(["git","clone","-q","--depth=2",self.repo.as_uri(),str(shallow)],check=True)
        self.repo=shallow
        self.assertEqual(self.plan(),["alpha"])


    def test_cross_owner_archive_projection_row_not_qualified(self):
        self.establish("archive_crossowner");self.amend_docs("archive");self.assertEqual(self.plan(),["alpha"])
    def test_mapped_destination_alias_of_inherited_source_not_qualified(self):
        self.partial_mapping(invalid="destination_alias");self.assertEqual(self.plan(),["alpha"])

    def test_unselected_owner_receipt_direct_doc_binding_not_qualified(self):
        self.establish()
        put(self.repo,"lean/beta/NATIVE-PUBLIC-VERIFICATION.json",json.dumps({
            "foreign_document":OWNER+"README.md"}))
        self.base=commit(self.repo,"existing foreign document binding")
        self.amend_docs();self.assertEqual(self.plan(),["alpha"])

    def test_escaped_foreign_doc_path_not_qualified(self):
        self.establish()
        put(self.repo,"lean/beta/NATIVE-PUBLIC-VERIFICATION.json",
            r'{"foreign_document":"lean\/alpha\/README.md"}')
        self.base=commit(self.repo,"escaped foreign document binding")
        self.amend_docs();self.assertEqual(self.plan(),["alpha"])

    def test_selected_peer_receipt_document_digest_not_qualified(self):
        self.establish()
        bpath=self.repo/"lean/beta"
        before=(bpath/"README.md").read_bytes()
        alpha=digest((self.repo/(OWNER+"README.md")).read_bytes())
        put(self.repo,"lean/beta/NATIVE-PUBLIC-VERIFICATION.json",json.dumps({"foreign_doc_sha":alpha}))
        (bpath/"SHA256SUMS").write_text("".join(digest((bpath/p).read_bytes())+"  "+p+"\n" for p in ["Source.lean","README.md","NATIVE-PUBLIC-VERIFICATION.json"]))
        self.base=commit(self.repo,"peer document binding at base")
        self.amend_docs()
        self.change("lean/beta/README.md","new beta description")
        after=(bpath/"README.md").read_bytes()
        p=bpath/"SHA256SUMS"
        p.write_bytes(p.read_bytes().replace(digest(before).encode(),digest(after).encode()))
        commit(self.repo,"both owner README corrected")
        self.assertEqual(set(self.plan()),{"alpha","beta"})

    def test_duplicate_source_metadata_key_blocks_all_planning(self):
        self.start()
        p=self.repo/"lean/formalization.yaml"
        raw=p.read_text()
        self.assertTrue(raw.endswith("}"))
        p.write_text(raw[:-1]+',"sources":[{"title":"fixture","author_endorsement":"not-contacted","author_endorsement":"not-contacted"}]}')
        commit(self.repo,"ambiguous source attribution")
        import os,subprocess,sys
        for event in ("pull_request","workflow_dispatch"):
            out=self.root/(event+".groups")
            env=dict(os.environ,GITHUB_EVENT_NAME=event,BASE_SHA=self.base,GITHUB_OUTPUT=str(out),PROOF_GROUP="alpha")
            for name in ("GITHUB_ACTIONS","GITHUB_SHA","GITHUB_EVENT_PATH","GITHUB_REF","GITHUB_BASE_REF","GITHUB_HEAD_REF","GITHUB_REPOSITORY"):
                env.pop(name,None)
            result=subprocess.run([sys.executable,"-B","ci/plan.py"],cwd=self.repo,env=env,capture_output=True)
            self.assertNotEqual(result.returncode,0)
            self.assertIn(b"duplicate catalogue key",result.stderr)
            self.assertFalse(out.exists())

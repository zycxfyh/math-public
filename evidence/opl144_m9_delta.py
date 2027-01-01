"""Opt-in two-scope OPL144 source-delta experiment. Required Replay is unchanged."""
import os
import re
import subprocess as sp
import sys
import tempfile
import time
from pathlib import Path
from types import SimpleNamespace

import opl144_pilot as p
from opl144_pilot import require

WORKFLOW = ".github/workflows/lean-evidence-m9.yml"
GROUP = p.GROUP
BASE = f"lean/{GROUP}/"
CORE, AUDIT = "OPL144M9Orbit", "OPL144M9OrbitAudit"
SOURCE = {
    BASE + CORE + ".lean": "90791f1819278b7932f5bcf3ae29d0bbe69998876099c6210730562edf6c66b2",
    BASE + AUDIT + ".lean": "9b3775c318a4efae3b91ed1a32f7045926b7998a1781aa6458960a40e2585e71",
}
MANIFEST = BASE + "SHA256SUMS"
CATALOG = "lean/formalization.yaml"
NAMES = tuple("OPL144." + n for n in (
    "irreducible_check9", "fixed8_codes_exact", "orbit9_size",
    "orbit9_avoids_fixed", "orbit9_covers_outside"))
AXIOMS = ["Classical.choice", "propext"]
NEW_OWNERS = dict.fromkeys(NAMES, CORE)
STAGED = {**dict.fromkeys(SOURCE, "A"), MANIFEST: "M", CATALOG: "M"}
LEGACY_READER = "9bb5ed111802261b67e1561edffacce3d7f185b37dc17677267ba153ea802f7c"

def expected_rows():
    return [{"declaration": n, "file": GROUP+"/"+CORE+".lean",
             "axioms": AXIOMS, "sorry_count": 0} for n in NAMES]

def validate_delta(status, modes, old, added, yaml):
    require(status == STAGED and modes == dict.fromkeys(STAGED, "100644"),
            "candidate source path/status/mode mismatch")
    require(set(old) == {MANIFEST, CATALOG} and set(added) == set(STAGED),
            "candidate byte roster mismatch")
    for name, digest in SOURCE.items():
        require(p.sha(added[name]) == digest, "unqualified source bytes: "+name)
    lines = b"".join((digest+"  "+Path(name).name+"\n").encode("ascii")
                     for name,digest in SOURCE.items())
    require(old[MANIFEST].endswith(b"\n") and added[MANIFEST] == old[MANIFEST]+lines,
            "candidate checksum delta differs")
    class StrictLoader(yaml.SafeLoader): pass
    def strict_mapping(loader,node):
        out = {}
        for key_node,value_node in node.value:
            key = loader.construct_object(key_node)
            require(key not in out, "duplicate catalogue key")
            out[key] = loader.construct_object(value_node)
        return out
    StrictLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG,strict_mapping)
    before,after=(yaml.load(v,Loader=StrictLoader) for v in (old[CATALOG],added[CATALOG]))
    orig=before["status"]["main_results"]
    rows=after["status"]["main_results"]
    require(p.request_matches(rows[:len(orig)],orig),"old catalogue rows changed")
    extra=rows[len(orig):]
    require(sorted(map(p.canonical,extra)) == sorted(map(p.canonical,expected_rows())),
            "candidate five-result roster differs")
    after["status"]["main_results"]=rows[:len(orig)]
    require(p.request_matches(before,after),"other catalogue context differs")
    return extra

def git(*args):
    return sp.check_output(["git",*args],cwd=p.ROOT,timeout=60)
def text_git(*args): return git(*args).decode().strip()
def git_mode(commit,name):
    row=text_git("ls-tree",commit,"--",name)
    mode,kind,rest=row.split(" ",2)
    oid,filepath=rest.split("\t",1)
    require(kind=="blob" and filepath==name,"not exact regular candidate blob")
    return mode
def stage_candidate(policy,candidate,tree,yaml,token):
    require(candidate!=policy and re.fullmatch("[0-9a-f]{40}",candidate)
            and re.fullmatch("[0-9a-f]{40}",tree),"bad independent candidate")
    comparison=p.github_json(f"repos/{p.REPO}/compare/{policy}...{candidate}",token)
    require(comparison["status"]=="ahead" and comparison["base_commit"]["sha"]==policy
            and comparison["merge_base_commit"]["sha"]==policy,"candidate not policy descendant")
    git("fetch","--no-tags","--depth=1","https://github.com/"+p.REPO+".git",candidate)
    require(text_git("rev-parse",candidate+"^{commit}")==candidate
            and text_git("rev-parse",candidate+"^{tree}")==tree,"candidate tree differs")
    # Compare actual git trees, not the API's possibly truncated files array.
    records=git("diff","--name-status","-z","--no-renames",policy,candidate).decode().split("\0")
    require(records[-1]=="" and len(records)==2*len(STAGED)+1,"candidate diff cardinality")
    status={records[i+1]:records[i] for i in range(0,len(records)-1,2)}
    modes={name:git_mode(candidate,name) for name in status}
    old={name:git("show",policy+":"+name) for name in (MANIFEST,CATALOG)}
    new={name:git("show",candidate+":"+name) for name in status}
    rows=validate_delta(status,modes,old,new,yaml)
    for name,raw in new.items():
        path=p.ROOT/name
        require(path.resolve()==path.absolute() and path.parent.is_dir(),"unexpected staged path")
        if name in old: require(path.read_bytes()==old[name],"policy checkout drift")
        else: require(not path.exists(),"candidate path already present")
        path.write_bytes(raw)
    return rows

def copy_code(oldout,newout,products,member,SUFFIXES):
    require(".olean" in products and set(products)<=set(SUFFIXES),"invalid shared products")
    for suffix,digest in products.items():
        src=oldout/member("OPL144Code",suffix)
        dest=newout/member("OPL144Code",suffix)
        require(src.is_file() and not src.is_symlink() and p.file_sha(src)==digest,
                "shared code source changed")
        with dest.open("xb") as f: f.write(src.read_bytes())
        require(p.file_sha(dest)==digest,"shared code copy mismatch")
    require({x.name for x in newout.iterdir()}=={member("OPL144Code",s) for s in products},
            "new output contains undeclared products")

def main():
    # Execution provenance is independent of the original proof-policy identity.
    require(sys.platform=="linux" and os.environ.get("GITHUB_ACTIONS")=="true"
            and os.environ.get("HOST_KIND")=="github-hosted"
            and os.environ.get("GITHUB_EVENT_NAME")=="workflow_dispatch"
            and os.environ.get("GITHUB_REPOSITORY")==p.REPO
            and os.environ.get("GITHUB_REPOSITORY_ID")==str(p.REPO_ID)
            and os.environ.get("GITHUB_REF")=="refs/heads/main"
            and os.environ.get("GITHUB_ACTOR_ID")==str(p.OWNER["id"])
            and os.environ.get("GITHUB_TRIGGERING_ACTOR")==p.OWNER["login"],"unapproved execution")
    policy,ptree=os.environ["APPROVED_SHA"],os.environ["APPROVED_TREE"]
    candidate,ctree=os.environ["CANDIDATE_SHA"],os.environ["CANDIDATE_TREE"]
    require(re.fullmatch("[0-9a-f]{40}",policy) and re.fullmatch("[0-9a-f]{40}",ptree)
            and policy==os.environ["GITHUB_SHA"]==os.environ["GITHUB_WORKFLOW_SHA"]
            and os.environ["GITHUB_WORKFLOW_REF"]==f"{p.REPO}/{WORKFLOW}@refs/heads/main"
            and text_git("rev-parse","HEAD")==policy
            and text_git("rev-parse","HEAD^{tree}")==ptree
            and not text_git("status","--porcelain"),"policy checkout/approval/workflow mismatch")
    require(p.file_sha(Path(p.__file__))==LEGACY_READER
            and p.file_sha(p.ROOT/p.WORKFLOW)==p.LEGACY_WORKFLOW,"old approved verifier changed")
    execution={"policy_commit":policy,"policy_tree":ptree,"candidate_commit":candidate,
               "candidate_tree":ctree,"workflow":p.file_sha(p.ROOT/WORKFLOW),
               "reader":p.file_sha(Path(__file__)),"prior_reader":LEGACY_READER}
    token=os.environ.pop("GH_TOKEN",None)
    os.environ.pop("GITHUB_TOKEN",None)
    require(bool(token),"missing read-only token")
    sys.path.insert(0,str(p.ROOT/"ci"))
    import yaml, catalog as catalogue, replay
    from incremental import environment,fingerprints,restore,remaining,save,SUFFIXES,member
    from scheduler import sample
    from toolchain import install,version,PINS
    timings={};t=time.monotonic()
    # Stage data only; never execute candidate Python or candidate workflow.
    newrows=stage_candidate(policy,candidate,ctree,yaml,token)
    groups=catalogue.catalog();catalogue.validate_foreign(groups)
    g=groups[GROUP]
    require(all(g.owners[n]==CORE and g.results[n]==set(AXIOMS) for n in NAMES),"actual catalogue owner drift")
    require(g.owners[p.TARGET]==p.MODULE and g.results[p.TARGET]==set(AXIOMS),"old target drift")
    rows=yaml.safe_load((catalogue.LEAN/"formalization.yaml").read_bytes())["status"]["main_results"]
    matching=[r for r in rows if r["declaration"]==p.TARGET and r["file"]==f"{GROUP}/{p.MODULE}.lean"]
    require(len(matching)==1,"old target roster")
    oldscope=SimpleNamespace(owners={p.TARGET:p.MODULE},results={p.TARGET:g.results[p.TARGET]})
    newscope=SimpleNamespace(owners=NEW_OWNERS,results={n:g.results[n] for n in NAMES})
    v=version(GROUP);require(v=="4.38.0-rc2","pin drift")
    timings["candidate_and_catalogue"]=time.monotonic()-t
    os.environ["LEAN_ABORT_ON_PANIC"]="1"
    os.environ["LEAN_NUM_THREADS"]=str(max(1,sample().free_slots(0)))
    os.environ.pop("LEAN_SRC_PATH",None)
    old_counts=dict(compile=0,axiom=0,export=0,checker=0)
    new_counts=dict(compile=0,axiom=0,export=0,checker=0)
    with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as tmp:
        work=Path(tmp);t=time.monotonic();install(work,v);timings["install"]=time.monotonic()-t
        oldout=work/"old";oldout.mkdir()
        newout=work/"new";newout.mkdir()
        os.environ["LEAN_PATH"]=str(oldout)
        t=time.monotonic()
        def scope(modules):
            files={m:g.files[m] for m in modules}
            graph,roots=replay.dependencies(files,None,header=replay.native_imports,groups=groups,
                    group=GROUP,origins=dict.fromkeys(files,GROUP))
            require(not roots,"unexpected external source root")
            ids=replay.source_identities(files,None,GROUP)
            keys=fingerprints(files,graph,env,source_ids=ids)
            observations={m:{"id":ids[m],"sha":p.file_sha(files[m]),"parents":graph[m],"key":keys[m]} for m in graph}
            return files,graph,keys,observations
        env=environment(GROUP,PINS[v],None,[])
        of,og,ok,osrc=scope([p.MODULE])
        nf,ng,nk,nsrc=scope([CORE,AUDIT])
        require(og=={p.MODULE:["OPL144Code"],"OPL144Code":[]}
                and ng=={AUDIT:[CORE],CORE:["OPL144Code"],"OPL144Code":[]}
                and ok["OPL144Code"]==nk["OPL144Code"]
                and osrc["OPL144Code"]==nsrc["OPL144Code"],"native graph/shared context drift")
        timings["native_headers_keys"]=time.monotonic()-t
        t=time.monotonic()
        tc=work/f"lean-{v}-linux";inventory={}
        for path in sorted(list((tc/"bin").iterdir())+list((tc/"lib").rglob("*"))):
            if path.is_dir():continue
            if path.is_symlink():require(path.resolve().is_relative_to(tc),"external toolchain link")
            if path.is_file() and (path.parent==tc/"bin" or ".olean" in path.name or path.suffix in {".ir",".sig"} or ".so" in path.name):
                inventory[path.relative_to(tc).as_posix()]=p.file_sha(path)
        require(inventory and (tc/"bin"/"leanchecker").is_file(),"missing toolchain inventory")
        timings["external_inventory"]=time.monotonic()-t
        # Legacy schema coordinates describe the approved old proof consumer,
        # not this new workflow execution. Candidate data supplied only after strict delta.
        context={"external":p.sha(p.canonical(inventory)),"external_count":len(inventory),
                 "pilot":p.file_sha(Path(p.__file__)),"workflow":p.file_sha(p.ROOT/p.WORKFLOW),
                 "env":env,"pin":PINS[v],"tree":ctree,"commit":candidate,
                 "scope":"one target; not entire OPL144 group","target_row":matching[0],
                 "owners":oldscope.owners,"expected_axioms":{p.TARGET:sorted(oldscope.results[p.TARGET])},
                 "sources":osrc}
        run,attempt,artifact,digest=p.LEGACY_ID
        t=time.monotonic()
        old_commit=p.github_json(f"repos/{p.REPO}/git/commits/{p.LEGACY_COMMIT}",token)
        require(old_commit["sha"]==p.LEGACY_COMMIT and old_commit["tree"]["sha"]==p.LEGACY_TREE,
                "old commit/tree drift")
        p.require_legacy_ancestry(p.github_json(f"repos/{p.REPO}/compare/{p.LEGACY_COMMIT}...{candidate}",token))
        evidence=p.fetch_prior(p.LEGACY_COMMIT,run,attempt,artifact,digest,token)
        del token
        doc=p.exact_json(evidence["receipt.json"])
        require(set(doc)=={"schema","request","producer","files","checker_exit"}
                and doc["files"]=={n:p.sha(evidence[n]) for n in p.PAYLOAD-{"receipt.json"}},
                "old receipt/payload mismatch")
        expected=p.project_legacy_request(evidence["receipt.json"],context)
        require(evidence["probe.lean"]==replay.consumer(oldscope.owners).encode() and evidence["proof.export"],
                "old proof request/probe mismatch")
        replay.verify_report(oldscope.results,evidence["axiom.log"].decode())
        manifest=p.validate_inner(evidence["objects.zip"],ok,SUFFIXES)
        p.require_manifest_products(manifest,doc["request"]["products"])
        prior=work/"prior.zip";prior.write_bytes(evidence["objects.zip"])
        timings["old_artifact_validation"]=time.monotonic()-t
        t=time.monotonic()
        ready=restore(prior,oldout,ok,og)
        def products(out,graph):
            actual={m:{s:p.file_sha(out/member(m,s)) for s in SUFFIXES if (out/member(m,s)).is_file()} for m in graph}
            require(all(".olean" in v for v in actual.values()),"missing product")
            return actual
        _,_,reason=p.admit_restored(work,oldout,ready,og,expected,lambda:{**context,"products":products(oldout,og)})
        # This experiment only accepts true old reuse. A rejected old receipt is
        # a failed/missing pilot, never a success or an ordinary-required waiver.
        require(reason is None,"old proof not reused: "+str(reason))
        timings["old_restore_inventory"]=time.monotonic()-t
        t=time.monotonic()
        copy_code(oldout,newout,doc["request"]["products"]["OPL144Code"],member,SUFFIXES)
        os.environ["LEAN_PATH"]=str(newout)
        timings["shared_copy_inventory"]=time.monotonic()-t
        pending=remaining(ng,{"OPL144Code"})
        require(set(pending)=={CORE,AUDIT},"new compile roster")
        t=time.monotonic();replay.build(newout,nf,pending,[]);new_counts["compile"]=len(pending)
        timings["new_compile"]=time.monotonic()-t
        t=time.monotonic();newproducts=products(newout,ng);timings["new_product_inventory"]=time.monotonic()-t
        probe=newout/"CheckPublicResults.lean";probe.write_text(replay.consumer(newscope.owners),encoding="utf8")
        t=time.monotonic();new_counts["axiom"]+=1
        log=replay.run_lean([probe.name],newout);replay.verify_report(newscope.results,log)
        timings["new_axiom"]=time.monotonic()-t
        name=newout/"checked.export";t=time.monotonic();new_counts["export"]+=1
        with name.open("xb") as f:sp.run(["leanexport",CORE,"--",*sorted(NAMES)],cwd=newout,stdout=f,check=True)
        require(0<name.stat().st_size<=p.MAX,"new export size")
        timings["new_export"]=time.monotonic()-t;t=time.monotonic();new_counts["checker"]+=1
        checker=sp.check_output(["leanchecker","--from-export",name.name],cwd=newout,stderr=sp.STDOUT)
        timings["new_checker"]=time.monotonic()-t
        objarchive=work/"new-objects.zip";t=time.monotonic()
        save(objarchive,newout,nk)
        p.require_manifest_products(p.validate_inner(objarchive.read_bytes(),nk,SUFFIXES),newproducts)
        timings["new_archive_inventory"]=time.monotonic()-t
        payload={"objects.zip":objarchive.read_bytes(),"probe.lean":probe.read_bytes(),"axiom.log":log.encode(),
                 "proof.export":name.read_bytes(),"checker.log":checker}
        receipt={"schema":"opl144-m9-delta-v1","execution":execution,"old":{"receipt":p.LEGACY_RECEIPT,"run":run,"attempt":attempt,"artifact":artifact,"digest":digest},
                 "old_counts":old_counts,"new_counts":new_counts,"timings":timings,
                 "env":env,"pin":PINS[v],"external":context["external"],"external_count":len(inventory),
                 "sources":nsrc,"products":newproducts,"rows":newrows,"checker_exit":0,
                 "producer":{"run":int(os.environ["GITHUB_RUN_ID"]),"attempt":int(os.environ["GITHUB_RUN_ATTEMPT"])},
                 "files":{n:p.sha(b) for n,b in payload.items()}}
        payload["receipt.json"]=p.canonical(receipt)
        from zipfile import ZipFile,ZIP_STORED
        require(sum(map(len,payload.values()))<=p.MAX,"new payload size")
        target=Path(os.environ["RUNNER_TEMP"])/"m9-payload.zip"
        with ZipFile(target,"x",ZIP_STORED) as z:
            for n,b in payload.items():z.writestr(n,b)
        require(p.read_zip(target.read_bytes(),set(payload))==payload,"new payload readback mismatch")
        print(p.canonical({"old_counts":old_counts,"new_counts":new_counts,"timings":timings,
                           "certificate":p.sha(payload["receipt.json"]),"export_bytes":name.stat().st_size,
                           "scope":"one old singleton plus five new M9 declarations; not required replay"}).decode())

if __name__=="__main__":main()

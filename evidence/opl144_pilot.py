"""Single named OPL144 certificate experiment; not a replacement for required Replay."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess as sp
import sys
import tempfile
import time
from types import SimpleNamespace
from zipfile import BadZipFile, ZipFile, ZIP_STORED

ROOT = Path(__file__).resolve().parents[1]
REPO = "zycxfyh/math-public"
REPO_ID = 1515083157
OWNER = {"id":235796628,"login":"zycxfyh"}
WORKFLOW = ".github/workflows/lean-evidence-pilot.yml"
GROUP = "opl144-native-finite-bit-code-certificates"
TARGET = "mod11_irred_check"
MODULE = "OPL144Audit"
MODULES = {"OPL144Audit", "OPL144Code"}
MAX = 64 * 2**20
PAYLOAD = {"receipt.json", "objects.zip", "probe.lean", "axiom.log", "proof.export", "checker.log"}

def require(ok, message):
    if not ok:
        raise ValueError(message)
def sha(data): return hashlib.sha256(data).hexdigest()
def canonical(value): return json.dumps(value,sort_keys=True,separators=(",",":"),allow_nan=False).encode()
def request_matches(a,b): return canonical(a)==canonical(b)
def file_sha(p):
    with p.open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def exact_json(raw):
    def pairs(items):
        out={}
        for k,v in items:
            require(k not in out,"duplicate JSON key")
            out[k]=v
        return out
    return json.loads(raw,object_pairs_hook=pairs)
def validate_provenance(run,jobs,artifact,commit,run_id,attempt,artifact_id,digest):
    require(run["id"]==run_id and type(run["run_attempt"]) is int and run["run_attempt"]==attempt,
            "run/attempt mismatch")
    require(run["event"]=="workflow_dispatch" and run["status"]=="completed" and run["conclusion"]=="success",
            "unaccepted producer run")
    require(run["path"]==WORKFLOW and run["head_sha"]==commit and run["head_branch"]=="main",
            "producer workflow/ref/commit mismatch")
    for key in ("repository","head_repository"):
        require(run[key]=={"full_name":REPO,"id":REPO_ID} or
                (run[key]["id"]==REPO_ID and run[key]["full_name"]==REPO),"producer repository mismatch")
    for key in ("actor","triggering_actor"):
        require(all(run[key][k]==v for k,v in OWNER.items()),"unapproved producer actor")
    require(len(jobs)==1,"unexpected producer job roster")
    job=jobs[0]
    require(job["name"]=="OPL144 evidence pilot" and job["status"]=="completed" and job["conclusion"]=="success",
            "producer job incomplete")
    require(job.get("run_id",run_id)==run_id and job.get("run_attempt",attempt)==attempt,
            "job run/attempt mismatch")
    steps=job["steps"]
    for name in ("Test pilot boundary","Audit and seal","Upload evidence"):
        require(sum(x["name"]==name and x["conclusion"]=="success" for x in steps)==1
                and sum(x["name"]==name for x in steps)==1,"producer step incomplete")
    require(artifact["id"]==artifact_id and artifact["expired"] is False and artifact["digest"]=="sha256:"+digest,
            "artifact id/digest/expiry mismatch")
    require(artifact["name"]==f"opl144-evidence-{run_id}-{attempt}","artifact name/attempt mismatch")
    a=artifact["workflow_run"]
    require(all(a[k]==v for k,v in {"id":run_id,"repository_id":REPO_ID,"head_repository_id":REPO_ID,
                                  "head_sha":commit,"head_branch":"main"}.items()),"artifact producer mismatch")
def read_zip(raw,names):
    require(len(raw)<=MAX,"archive too large")
    with ZipFile(io.BytesIO(raw)) as z:
        infos=z.infolist()
        require(len(infos)==len(names) and {i.filename for i in infos}==names,"unexpected ZIP members")
        require(sum(i.file_size for i in infos)<=MAX,"expanded archive too large")
        require(all(not i.is_dir() and not stat.S_ISLNK(i.external_attr>>16) and not (i.flag_bits&1)
                    for i in infos),"unsupported ZIP member")
        return {i.filename:z.read(i) for i in infos}
def outer_payload(raw,digest):
    require(sha(raw)==digest,"artifact download digest mismatch")
    return read_zip(raw,{"payload.zip"})["payload.zip"]
def prior_context_matches(previous,current):
    return isinstance(previous,dict) and "products" in previous and request_matches(
        {k:v for k,v in previous.items() if k!="products"},current)
# Explicit, independently reviewed compatibility for exactly ONE actual v1
# producer. Do not generalize to arbitrary old reader code or certificates.
LEGACY_ID=(53081334387,1,18377857424,"647d50585733ba734e4ad0aa72ab6347c8be99f251eac6b83c78d38fbbd009e5")
LEGACY_COMMIT="24c4c300947db9d9300a69cd8a74b47c6e2d3368"
LEGACY_TREE="3d6527a09419b237555703a4605b0f9fdc8c5f81"
LEGACY_PILOT="9335a56aded33ff23bb6da9e6b831460c1e282c7f5051287a871039df9b01792"
LEGACY_WORKFLOW="d468b291fb048e8b534304045b34b58d5b0225b9595598e28bbdec426d5d4d91"
LEGACY_RECEIPT="c967e1b422c4781d8ade7ebc1efcc16990befb74279dbdcc230dcd7d8e8c270c"

def is_legacy_identity(run,attempt,artifact,digest):
    return all(type(v) is int for v in (run,attempt,artifact)) and (run,attempt,artifact,digest)==LEGACY_ID

def require_legacy_ancestry(comparison):
    require(comparison["status"] in {"ahead","identical"}
            and comparison["base_commit"]["sha"]==LEGACY_COMMIT
            and comparison["merge_base_commit"]["sha"]==LEGACY_COMMIT,
            "approved legacy producer is not current main ancestor")

def project_legacy_request(raw,current):
    # P is the original authenticated native receipt. Never rewrite its bytes.
    # This narrow adapter permits only commit/tree and reader identity change;
    # original workflow and every other semantic field remain exact.
    # Exact compatible reader bytes are separately pinned in the reviewed
    # current checkout. Approval of the current commit/tree is still external.
    reader_pin=Path(__file__).with_name("legacy-compat-reader.sha256").read_text(encoding="ascii").strip()
    require(re.fullmatch("[0-9a-f]{64}",reader_pin) is not None
            and file_sha(Path(__file__))==reader_pin and current["pilot"]==reader_pin,
            "unqualified current compatibility reader")
    require(sha(raw)==LEGACY_RECEIPT,"unapproved legacy receipt digest")
    doc=exact_json(raw)
    require(doc["schema"]=="opl144-pilot-v1" and doc["producer"]=={"run":LEGACY_ID[0],"attempt":LEGACY_ID[1]}
            and type(doc["checker_exit"]) is int and doc["checker_exit"]==0,"legacy receipt schema/status")
    old=doc["request"]
    for k,v in {"commit":LEGACY_COMMIT,"tree":LEGACY_TREE,"pilot":LEGACY_PILOT,"workflow":LEGACY_WORKFLOW}.items():
        require(old[k]==v,"legacy producer identity differs")
    # The current commit/tree/workflow have already been checked against the
    # independently approved checkout by run_pilot. This function only
    # compares S and supplies the exact expected current object inventory.
    coordinates={"commit","tree","pilot"}
    projected={k:v for k,v in old.items() if k not in coordinates|{"products"}}
    require(request_matches(projected,{k:v for k,v in current.items() if k not in coordinates}),
            "legacy semantic context differs")
    require(set(current)==set(old)-{"products"},"legacy context fields differ")
    return {**current,"products":old["products"]}

def validate_inner(raw,keys,suffixes):
    require(len(raw)<=MAX,"object archive size")
    with ZipFile(io.BytesIO(raw)) as z:
        info=z.infolist()
        require(len({i.filename for i in info})==len(info),"duplicate object archive name")
        require(z.getinfo("manifest.json").file_size<=1024**2,"object manifest size")
        require(sum(i.file_size for i in info)<=MAX,"expanded object archive size")
        man=exact_json(z.read("manifest.json"))
        require(set(man)==set(keys),"object roster mismatch")
        allowed={"manifest.json"}
        for m,(k,products) in man.items():
            require(k==keys[m] and ".olean" in products and set(products)<=set(suffixes),"stale object")
            allowed.update(m.replace(".","/")+suffix for suffix in products)
    obj=read_zip(raw,allowed)
    for m,(_,products) in man.items():
        require(all(sha(obj[m.replace(".","/")+suffix])==d for suffix,d in products.items()),"object digest mismatch")
    return man
def require_manifest_products(manifest,expected):
    require(request_matches({m:products for m,(_,products) in manifest.items()},expected),
            "receipt/manifest products mismatch")
def admit_restored(work,output,reuse,graph,expected,observe):
    reason="incomplete object restore"
    if reuse==set(graph):
        reason="receipt request mismatch"
        try:
            if request_matches(expected,observe()):
                return output,reuse,None
        except (OSError,ValueError) as e:
            reason=f"restored object observation failed: {type(e).__name__}"
    fresh=work/"proof-fallback"
    fresh.mkdir()
    return fresh,set(),reason
def archive_for(authenticated_prior):
    return authenticated_prior
def github_json(path,token):
    return exact_json(sp.check_output(["gh","api","--method","GET",path],env=dict(os.environ,GH_TOKEN=token),timeout=45))
def fetch_prior(commit,run,attempt,artifact,digest,token):
    require(bool(token),"missing read-only GitHub API token")
    base=f"repos/{REPO}/actions"
    r=github_json(f"{base}/runs/{run}",token)
    j=github_json(f"{base}/runs/{run}/attempts/{attempt}/jobs",token)
    a=github_json(f"{base}/artifacts/{artifact}",token)
    require(j["total_count"]==len(j["jobs"]),"incomplete jobs")
    validate_provenance(r,j["jobs"],a,commit,run,attempt,artifact,digest)
    require(type(a["size_in_bytes"]) is int and 0<a["size_in_bytes"]<=MAX,"artifact size limit")
    data=sp.check_output(["gh","api","--method","GET",f"{base}/artifacts/{artifact}/zip"],env=dict(os.environ,GH_TOKEN=token),timeout=60)
    require(len(data)==a["size_in_bytes"],"artifact length mismatch")
    return read_zip(outer_payload(data,digest),PAYLOAD)

def run_pilot():
    # Deliberate fixed trust boundary; not a PR/fork and no caller-controlled code path.
    require(sys.platform=="linux" and os.environ.get("GITHUB_ACTIONS")=="true"
        and os.environ.get("HOST_KIND")=="github-hosted" and os.environ.get("GITHUB_EVENT_NAME")=="workflow_dispatch"
        and os.environ.get("GITHUB_REPOSITORY")==REPO and os.environ.get("GITHUB_REPOSITORY_ID")==str(REPO_ID)
        and os.environ.get("GITHUB_REF")=="refs/heads/main" and os.environ.get("GITHUB_ACTOR_ID")==str(OWNER["id"])
        and os.environ.get("GITHUB_TRIGGERING_ACTOR")==OWNER["login"],"not the authorized native producer/consumer environment")
    approved=os.environ["APPROVED_SHA"]
    require(re.fullmatch("[0-9a-f]{40}",approved) is not None and approved==os.environ["GITHUB_SHA"],"approval/head mismatch")
    def git(*args):return sp.check_output(["git",*args],cwd=ROOT,text=True,timeout=20).strip()
    require(git("rev-parse","HEAD")==approved and not git("status","--porcelain"),"checkout not exact clean")
    require(os.environ["GITHUB_WORKFLOW_SHA"]==approved and os.environ["GITHUB_WORKFLOW_REF"]==f"{REPO}/{WORKFLOW}@refs/heads/main","executing workflow identity mismatch")
    tree=git("rev-parse","HEAD^{tree}")
    require(os.environ["APPROVED_TREE"]==tree,"approval/tree mismatch")
    require(os.environ["MODE"] in {"producer","consumer","fresh"},"unknown mode")
    mode=os.environ["MODE"]
    token=os.environ.pop("GH_TOKEN",None)
    os.environ.pop("GITHUB_TOKEN",None)
    sys.path.insert(0,str(ROOT/"ci"))
    import yaml
    import catalog as catalogue
    import replay
    from incremental import environment,fingerprints,restore,remaining,save,SUFFIXES,member
    from scheduler import sample
    from toolchain import install,version,PINS
    os.environ["LEAN_ABORT_ON_PANIC"]="1"
    os.environ["LEAN_NUM_THREADS"]=str(max(1,sample().free_slots(0)))
    os.environ.pop("LEAN_SRC_PATH",None)
    counts=dict(compile=0,axiom=0,export=0,checker=0)
    timings={}
    t=time.monotonic()
    groups=catalogue.catalog();catalogue.validate_foreign(groups)
    g=groups[GROUP]
    require(g.owners[TARGET]==MODULE and g.results[TARGET]=={"propext","Classical.choice"},"target drift")
    matching=[r for r in yaml.safe_load((catalogue.LEAN/"formalization.yaml").read_bytes())["status"]["main_results"]
              if r["declaration"]==TARGET and r["file"]==f"{GROUP}/{MODULE}.lean"]
    require(len(matching)==1,"target row mismatch")
    scoped=SimpleNamespace(name=GROUP,owners={TARGET:MODULE},results={TARGET:g.results[TARGET]})
    v=version(GROUP);require(v=="4.38.0-rc2","pin drift")
    timings["catalogue"]=time.monotonic()-t
    with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as tmp:
        work=Path(tmp);t=time.monotonic();install(work,v);timings["install"]=time.monotonic()-t
        output=work/"proof";output.mkdir()
        os.environ["LEAN_PATH"]=str(output)
        files={MODULE:g.files[MODULE]};origins={MODULE:GROUP}
        t=time.monotonic()
        graph,roots=replay.dependencies(files,None,header=replay.native_imports,
                                      groups=groups,group=GROUP,origins=origins)
        require(set(graph)==MODULES and not roots,"outside qualified pure-Init scope")
        ids=replay.source_identities(files,None,GROUP)
        env=environment(GROUP,PINS[v],None,[])
        keys=fingerprints(files,graph,env,source_ids=ids)
        timings["native_headers_keys"]=time.monotonic()-t
        # Pin archive already checks all files. Bind actual extracted compiler and library bytes too.
        t=time.monotonic()
        tc=work/f"lean-{v}-linux"; inventory={}
        for p in sorted(list((tc/"bin").iterdir())+list((tc/"lib").rglob("*"))):
            if p.is_dir():continue
            if p.is_symlink():
                require(p.resolve().is_relative_to(tc),"toolchain link outside archive")
            if p.is_file() and (p.parent==tc/"bin" or ".olean" in p.name or p.suffix in {".ir",".sig"} or ".so" in p.name):
                inventory[p.relative_to(tc).as_posix()]=file_sha(p)
        require(inventory and (tc/"bin"/"leanchecker").is_file(),"missing toolchain inventory")
        context={"external":sha(canonical(inventory)),"external_count":len(inventory),
                 "pilot":file_sha(Path(__file__)),"workflow":file_sha(ROOT/WORKFLOW),
                 "env":env,"pin":PINS[v],"tree":tree,"commit":approved,
                 "scope":"one target; not entire OPL144 group", "target_row":matching[0],
                 "owners":scoped.owners,"expected_axioms":{TARGET:sorted(g.results[TARGET])},
                 "sources":{m:{"id":ids[m],"sha":file_sha(files[m]),"parents":graph[m],"key":keys[m]} for m in graph}}
        timings["external_inventory"]=time.monotonic()-t
        evidence=None;fallback=None;t=time.monotonic()
        if mode=="consumer":
            try:
                run,attempt,artifact=(int(os.environ[k]) for k in ("PRIOR_RUN","PRIOR_ATTEMPT","ARTIFACT_ID"))
                digest=os.environ["ARTIFACT_SHA"]
                require(run>0 and attempt>0 and artifact>0 and re.fullmatch("[0-9a-f]{64}",digest),"bad artifact input")
                legacy=is_legacy_identity(run,attempt,artifact,digest)
                producer_commit=approved
                if legacy:
                    require(bool(token),"missing read-only GitHub API token")
                    prior_commit=github_json(f"repos/{REPO}/git/commits/{LEGACY_COMMIT}",token)
                    require(prior_commit["sha"]==LEGACY_COMMIT and prior_commit["tree"]["sha"]==LEGACY_TREE,
                            "legacy producer commit/tree differs")
                    comparison=github_json(f"repos/{REPO}/compare/{LEGACY_COMMIT}...{approved}",token)
                    require_legacy_ancestry(comparison)
                    producer_commit=LEGACY_COMMIT
                evidence=fetch_prior(producer_commit,run,attempt,artifact,digest,token)
                doc=exact_json(evidence["receipt.json"])
                require(set(doc)=={"schema","request","producer","files","checker_exit"} and
                        doc["schema"]=="opl144-pilot-v1" and type(doc["checker_exit"]) is int
                        and doc["checker_exit"]==0,"receipt schema")
                require(doc["producer"]=={"run":run,"attempt":attempt},"receipt attempt mismatch")
                require(doc["files"]=={n:sha(evidence[n]) for n in PAYLOAD-{"receipt.json"}},"payload mismatch")
                if legacy:
                    expected_request=project_legacy_request(evidence["receipt.json"],context)
                else:
                    require(prior_context_matches(doc["request"],context),"receipt build/policy context differs")
                    expected_request=doc["request"]
                require(evidence["probe.lean"]==replay.consumer(scoped.owners).encode(),"prior probe differs")
                replay.verify_report(scoped.results,evidence["axiom.log"].decode())
                require(evidence["proof.export"],"empty prior export")
                # Strict inner archive admission BEFORE restore.
                inner=evidence["objects.zip"]
                manifest=validate_inner(inner,keys,SUFFIXES)
                require_manifest_products(manifest,doc["request"]["products"])
                prior=work/"prior.zip";prior.write_bytes(inner)
            except (ValueError,KeyError,TypeError,OSError,sp.SubprocessError,BadZipFile) as e:
                fallback=type(e).__name__+": "+str(e);evidence=None
        timings["artifact_download_validation"]=time.monotonic()-t
        t=time.monotonic()
        archive=archive_for(prior if evidence is not None else None)
        try:
            reuse=restore(archive,output,keys,graph)
        except (OSError,ValueError) as e:
            if evidence is None:
                raise
            fallback=f"object restore failed: {type(e).__name__}"
            reuse=set()
        timings["restore"]=time.monotonic()-t
        timings["object_inventory"]=0.0
        def request():
            started=time.monotonic()
            actual={m:{suffix:file_sha(output/member(m,suffix)) for suffix in SUFFIXES if (output/member(m,suffix)).is_file()} for m in graph}
            require(all(".olean" in p for p in actual.values()),"missing output")
            timings["object_inventory"]+=time.monotonic()-started
            return {**context,"products":actual}
        t=time.monotonic()
        if evidence is not None:
            output,reuse,reason=admit_restored(work,output,reuse,graph,expected_request,request)
            if reason is None:
                timings["receipt_identity"]=time.monotonic()-t
                print(json.dumps({"scope":context["scope"],"mode":"reused","compatibility":"approved-v1-legacy" if legacy else "same-reader","counts":counts,"timings":timings,
                                  "headers":len(graph),"external_files":len(inventory),"restored":sorted(reuse),"certificate":sha(evidence["receipt.json"])},sort_keys=True))
                return
            fallback=fallback or reason
            os.environ["LEAN_PATH"]=str(output)
        timings["receipt_identity"]=time.monotonic()-t
        pending=remaining(graph,reuse)
        t=time.monotonic()
        replay.build(output,files,pending,[])
        counts["compile"]=len(pending)
        timings["compile"]=time.monotonic()-t
        req=request();t=time.monotonic()
        probe=output/"CheckPublicResults.lean";probe.write_text(replay.consumer(scoped.owners),encoding="utf8")
        counts["axiom"]+=1;log=replay.run_lean([probe.name],output);replay.verify_report(scoped.results,log)
        timings["axiom"]=time.monotonic()-t;t=time.monotonic()
        export=output/"checked.export";counts["export"]+=1
        with export.open("xb") as f:sp.run(["leanexport",MODULE,"--",TARGET],cwd=output,stdout=f,check=True)
        require(0<export.stat().st_size<=MAX,"export size")
        timings["export"]=time.monotonic()-t;t=time.monotonic()
        counts["checker"]+=1
        checker=sp.check_output(["leanchecker","--from-export",export.name],cwd=output,stderr=sp.STDOUT)
        timings["checker"]=time.monotonic()-t
        if mode=="producer":
            objfile=work/"objects.zip";save(objfile,output,keys)
            payload={"objects.zip":objfile.read_bytes(),"probe.lean":probe.read_bytes(),"axiom.log":log.encode(),
                     "proof.export":export.read_bytes(),"checker.log":checker}
            doc={"schema":"opl144-pilot-v1","request":req,
                 "producer":{"run":int(os.environ["GITHUB_RUN_ID"]),"attempt":int(os.environ["GITHUB_RUN_ATTEMPT"])},
                 "checker_exit":0,"files":{n:sha(b) for n,b in payload.items()}}
            payload["receipt.json"]=canonical(doc)
            require(sum(map(len,payload.values()))<=MAX,"payload size")
            target=Path(os.environ["RUNNER_TEMP"])/"payload.zip"
            with ZipFile(target,"x",ZIP_STORED) as z:
                for n,b in payload.items():z.writestr(n,b)
            require(read_zip(target.read_bytes(),PAYLOAD)==payload,"payload readback mismatch")
            print("certificate SHA256",sha(payload["receipt.json"]))
        print(json.dumps({"scope":context["scope"],"mode":"fallback" if fallback else mode,
                          "fallback":fallback,"counts":counts,"timings":timings,"headers":len(graph),"external_files":len(inventory),"restored":sorted(reuse)},sort_keys=True))
if __name__=="__main__":run_pilot()

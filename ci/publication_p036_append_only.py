"""P036 source-additive isolation qualified source-only historical scope.

Exact historical Linux full-group acceptance and exact current source delta are
separate from Windows native source projection and current Linux verification.
No changes to current selector, audit, checker or scheduler in this candidate.
"""
from dataclasses import replace
from functools import lru_cache
from hashlib import sha256
from pathlib import Path, PurePosixPath
import json
import re
import subprocess
from publication_append_only import (ModuleObservation, ResultRow, PublicationContext,
                                     canonical, classify_append_only)
from publication_opl144_git_adapter import blob, current_blob
from ordinary_publication import require_policy_transition, fetch_exact_if_missing
import publication_ordinary_authority as historical_authority
import os
import sys
import yaml

GROUP="p036-rank5-squarezero"
PREFIX=f"lean/{GROUP}/"
NESTED=PREFIX+"q0-native-435/"
PHASE=PREFIX+"half-root-20270102/"
MANIFEST=PREFIX+"HALF-ROOT-SHA256SUMS"
RECEIPT=PHASE+"P036-HALF-ROOT-PUBLIC-VERIFICATION.json"
NATIVE_RECEIPT=PHASE+"NATIVE-PROOF-RECEIPT.json"
CATALOG="lean/formalization.yaml"
BASE="c07202da04b4c982ea8ea4cc46760bdeff18968d"
CANDIDATE="fa97e1d013a9e95a6d874ef827ebd7b612cf308d"
HISTORICAL=(53053132182,164280114990,"a791b6ac9afc2ed360325c31b8a2c1c4a31a3f1b",
            "63ff772f61d583689deab0ef6e6dfbf31627419d")
PUBLISHED="82fceb25bbe74640011990993a11e2c3c51e2bd9"
EXPECTED_PIN={"lean":"4.38.0-rc2","lean_commit":"f0762daa887268d43a6198ba4c4eed7f8e3ad59b",
              "mathlib_commit":"b7808c32e98265187e4a9da8ff7380cebbf94efc"}
EXPECTED_MANIFEST="500386a546e1b182dbaf1af6a85b895f87692c49ab11f37a628201a135cdfd39"
EXPECTED_RECEIPT="d77f73375b1c8fe05c4e764153ba3b4cb2c36d4a41bc877934e893dfc277baf7"
EXPECTED_NATIVE="bc04faa415cf9db5edfd04d69b5a37b5e444a7e47eaf71508f4990b5229fe615"
DOC_MOD={"CONTENTS.md","README.md","README.zh-CN.md","atlas/families.toml","preprints/README.md",
         "preprints/p036-rank5-squarezero/README.md",PREFIX+"README.md"}
NEW_ROOTS=frozenset(("Mathlib.Algebra.BigOperators.Field","Mathlib.Algebra.BigOperators.GroupWithZero.Finset",
    "Mathlib.Algebra.MvPolynomial.PDeriv","Mathlib.Data.Finset.Card","Mathlib.Data.Finset.Prod",
    "Mathlib.Data.Multiset.MapFold","Mathlib.LinearAlgebra.Isomorphisms","Mathlib.LinearAlgebra.Prod",
    "Mathlib.LinearAlgebra.Matrix.Trace","Mathlib.LinearAlgebra.Trace","Mathlib.Tactic.IntervalCases",
    "Mathlib.Tactic.Push"))
LOG_LINES=(
 "2026-12-31T23:08:05.4845366Z HEAD is now at a791b6a Merge 31659c1c639792d84e0a020c458cc36e0636b4bf into 87470789b8f0bba357bc30dec5e7e2d6f4f87b73",
 "2026-12-31T23:08:05.5120534Z "+HISTORICAL[2],
 "2026-12-31T23:09:07.4705118Z 293 modules including prerequisites, 78.8 GiB free",
 "2026-12-31T23:09:07.5259498Z Build plan: 0 reused, 293 to compile",
 "2026-12-31T23:18:44.1882875Z Checked the names, defining modules and axiom sets of 91 declarations",
 "2026-12-31T23:19:01.5877212Z Replaying 511,465,567 bytes of exported declarations and dependencies",
 "2026-12-31T23:19:42.3788221Z Lean default kernel accepts the solution",
)

def require(ok,msg):
    if not ok:raise ValueError(msg)

def sha(raw):return sha256(raw).hexdigest()

def git(root,*args):
    return subprocess.check_output(["git","-C",str(root),*args],timeout=90)

def strict_yaml(raw):
    # Deliberately no import from the separate planner: compile boundary
    # rejects that path. Same explicit SafeLoader duplicate-key semantics.
    class StrictLoader(yaml.SafeLoader):pass
    def strict_mapping(loader,node):
        result={}
        for k,v in node.value:
            key=loader.construct_object(k)
            require(key not in result,"duplicate catalogue key")
            result[key]=loader.construct_object(v)
        return result
    StrictLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG,strict_mapping)
    return yaml.load(raw,Loader=StrictLoader)

def exact_json(raw):
    def pairs(items):
        out={}
        for k,v in items:
            require(k not in out,"duplicate receipt key")
            out[k]=v
        return out
    def constant(_):raise ValueError("nonfinite receipt value")
    return json.loads(raw,object_pairs_hook=pairs,parse_constant=constant)

def git_roster(root,rev,prefix):
    out={}
    for rec in git(root,"ls-tree","-r","-z",rev,"--",prefix).split(b"\0"):
        if not rec:continue
        hdr,name=rec.split(b"\t")
        mode,kind,oid=hdr.split()
        path=name.decode()
        require(path not in out and mode in {b"100644",b"100755"} and kind==b"blob","non-regular owner input")
        out[path]=(mode.decode(),oid.decode())
    return out

def status_delta(root,base,head):
    raw=git(root,"diff","--name-status","--no-renames","-z",base,head).decode().split("\0")
    require(raw[-1]=="" and len(raw[:-1])%2==0,"bad exact data diff")
    pairs=list(zip(raw[0:-1:2],raw[1:-1:2]))
    require(len({p for s,p in pairs})==len(pairs),"duplicate data diff")
    return dict((p,s) for s,p in pairs)

def read_phase(root,head):
    raw=blob(root,head,MANIFEST)
    require(sha(raw)==EXPECTED_MANIFEST,"unapproved phase manifest")
    require(raw.endswith(b"\n"),"phase manifest newline")
    covered={}
    for line in raw.decode("utf8").splitlines():
        m=re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)",line)
        require(m is not None,"malformed phase manifest")
        digest,rel=m.groups()
        parts=PurePosixPath(rel).parts
        require(not rel.startswith("/") and ".." not in parts and "." not in parts
                and rel==PurePosixPath(rel).as_posix(),"unsafe phase path")
        path=PREFIX+rel
        require(path not in covered and path!=MANIFEST,"duplicate/self phase path")
        require(sha(blob(root,head,path))==digest,"phase checksum drift")
        covered[path]=digest
    return covered

def qualify_git(root,head=CANDIDATE,*,base=BASE):
    """Source/data qualification only. Never a Linux audit or proof acceptance.

    The exact current approved base, existing historical authority, phase
    manifest/receipts are fixed external inputs. The head parameter allows
    negative Git tree controls; checked production head must be the reviewed
    candidate or separately requalified exact data delta.
    """
    root=Path(root)
    historical=HISTORICAL[2]
    require(git(root,"rev-parse",historical+"^{tree}").decode().strip()==HISTORICAL[3]
            and git(root,"rev-parse",PUBLISHED+"^{tree}").decode().strip()==HISTORICAL[3],
            "historical accepted tree drift")
    require_policy_transition(root,base,head)
    before=git_roster(root,base,PREFIX)
    hist=git_roster(root,historical,PREFIX)
    after=git_roster(root,head,PREFIX)
    # P036 parent and independent q0 are distinct owners.
    old={p:o for p,o in before.items() if not p.startswith(NESTED)}
    historic={p:o for p,o in hist.items() if not p.startswith(NESTED)}
    require(old==historic and len(old)==300,"old owner differs from accepted Linux tree")
    require({p:o for p,o in before.items() if p.startswith(NESTED)}
            =={p:o for p,o in after.items() if p.startswith(NESTED)},"independent nested owner changed")
    require(all(p in after and (after[p]==o or p==PREFIX+"README.md") for p,o in old.items()),
            "old proof/metadata was altered or removed")
    require(blob(root,head,PREFIX+"README.md").startswith(blob(root,base,PREFIX+"README.md")),
            "old owner README not append-only")
    covered=read_phase(root,head)
    additions=set(after)-set(before)
    require(additions==set(covered)|{MANIFEST},"unmanifested added file")
    sources={p for p in covered if p.endswith(".lean")}
    require(len(sources)==19 and all(re.fullmatch(re.escape(PREFIX)+r"RankFiveHalfRoot\w+\.lean",p) for p in sources)
            and all(p in sources or (p.startswith(PHASE) and p.endswith((".json",".txt"))) for p in covered),
            "unknown/non-source owner addition")
    require(status_delta(root,base,head)=={**dict.fromkeys(DOC_MOD|{CATALOG},"M"),
                                         **dict.fromkeys(additions,"A")},"mixed proof or policy change")
    old_doc=strict_yaml(blob(root,historical,CATALOG)); base_doc=strict_yaml(blob(root,base,CATALOG))
    new_doc=strict_yaml(blob(root,head,CATALOG))
    old_rows=old_doc["status"]["main_results"]; base_rows=base_doc["status"]["main_results"]
    new_rows=new_doc["status"]["main_results"]
    old_files={p.removeprefix("lean/") for p in old if p.endswith(".lean")}
    require(len(old_files)==293,"old source module count")
    historical_rows=[x for x in old_rows if x["file"] in old_files]
    inherited=[x for x in base_rows if x["file"] in old_files]
    require(len(inherited)==91 and inherited==historical_rows,"old declaration/owner/axiom drift")
    require(new_rows[:len(base_rows)]==base_rows,"existing global registry was edited")
    fresh=new_rows[len(base_rows):]; new_doc["status"]["main_results"]=base_rows
    require(base_doc==new_doc and len(fresh)==54,"registry not exact append")
    names={x["declaration"] for x in fresh}
    require(len(names)==54 and not names.intersection(x["declaration"] for x in base_rows),
            "duplicate old/new declaration")
    require({x["file"] for x in fresh}=={p.removeprefix("lean/") for p in sources}
            and all(type(x["sorry_count"]) is int and x["sorry_count"]==0
                    and isinstance(x["axioms"],list) and set(x["axioms"])<={"propext","Classical.choice","Quot.sound"}
                    for x in fresh),"wrong new declaration owner or axioms")
    receipt_raw=blob(root,head,RECEIPT);native_raw=blob(root,head,NATIVE_RECEIPT)
    require(sha(receipt_raw)==EXPECTED_RECEIPT and sha(native_raw)==EXPECTED_NATIVE,"native receipt drift")
    receipt=exact_json(receipt_raw)
    require(receipt["pin"]==EXPECTED_PIN and receipt["native_qualification_only"] is True
            and receipt["native_receipt_sha256"]==EXPECTED_NATIVE
            and receipt["historical_abi_reused"]==41 and receipt["new_accepted_source_modules"]==19
            and receipt["actual_audit_count"]==54,"receipt scope/pin mismatch")
    prior={}
    for row in receipt["prior_source_map"]:
        m=row["module"];path=PREFIX+row["file"]
        require(m not in prior and path in old and path.endswith(".lean")
                and sha(blob(root,base,path))==row["source_sha256"],"old native source-map mismatch")
        prior[m]=path
    require(len(prior)==41,"old closure map count")
    expected={x["declaration"]:(x["file"],set(x["axioms"]),x["sorry_count"]) for x in fresh}
    observed={}
    for row in receipt["new_results"]:
        name=row["declaration"];path=PREFIX+row["file"]
        require(name not in observed and path in sources and covered[path]==row["source_sha256"],
                "new native result/source binding mismatch")
        observed[name]=(path.removeprefix("lean/"),set(row["axioms"]),row["sorry_count"])
    require(observed==expected,"receipt/registry declaration mismatch")
    return dict(old_count=293,new_count=19,fresh_count=54,inherited=inherited,fresh=fresh,
                prior_modules=set(prior),new_modules={PurePosixPath(p).stem for p in sources},
                phase_paths=set(covered))

def validate_history_log(raw):
    """Log must be obtained via official original job endpoint, not candidate."""
    require(isinstance(raw,bytes) and 0<len(raw)<4*2**20,"historical log missing")
    require(sha(raw)==HISTORICAL_LOG_SHA,"historical log digest mismatch")
    lines=raw.decode("utf8").splitlines()
    positions=[]
    for expected in LOG_LINES:
        hits=[i for i,line in enumerate(lines) if line.endswith(expected)]
        require(len(hits)==1,"historical checkout/acceptance line missing")
        positions+=hits
    require(positions==sorted(set(positions)),"historical checkout/audit ordering")
    return HISTORICAL

def reconstruct_contexts(root,groups,catalogue,replay,semantic_policy,header,*,base=BASE):
    """Reconstruct exact old/new data with native header callback or preview.

    Caller supplies header=replay.native_imports for an actual pinned Linux job.
    Static navigation fixture cannot authorize production. Header results are
    memoized in this single immutable checkout; no old Lean elaboration.
    """
    head=git(root,"rev-parse","HEAD").decode().strip()
    gate=qualify_git(root,head,base=base)
    g=groups[GROUP]
    require(len(g.files)==312 and len(g.results)==145 and not g.copies
            and GROUP not in catalogue.FOREIGN,"unqualified current catalogue")
    require(not git(root,"status","--porcelain","-z","--untracked-files=all","--ignored"),"dirty data checkout")
    for path in g.files.values():
        current_blob(root,head,path.relative_to(root).as_posix())
    old_files={m:p for m,p in g.files.items() if m not in gate["new_modules"]}
    old_names={row["declaration"] for row in gate["inherited"]}
    before_g=replace(g,files=old_files,results={n:g.results[n] for n in old_names},
                     owners={n:g.owners[n] for n in old_names})
    before_groups=dict(groups,**{GROUP:before_g})
    cached=lru_cache(None)(header)
    def context(gs,rows):
        group=gs[GROUP]
        require(all(m.split(".")[0] not in catalogue.RESERVED_PREFIXES for m in group.files),
                "reserved module shadow")
        files=dict(group.files)
        graph,roots=replay.dependencies(files,None,header=cached,groups=gs,group=GROUP,origins=dict.fromkeys(files,GROUP))
        require(set(files)==set(graph)==set(group.files),"foreign or incomplete group")
        ids=replay.source_identities(files,None,GROUP)
        obs=tuple((m,ModuleObservation(tuple(ids[m]),files[m].read_bytes(),tuple(graph[m]))) for m in sorted(graph))
        rs=tuple(ResultRow(row["declaration"],group.owners[row["declaration"]],canonical(row)) for row in rows)
        return PublicationContext(GROUP,semantic_policy,obs,tuple(sorted(roots)),rs)
    before=context(before_groups,gate["inherited"])
    after=context(groups,gate["inherited"]+gate["fresh"])
    return gate,before,after

def classify_p036(gate,before,after,authorized):
    """Authorized callback binds real historical run, actual native context.
    This classifier alone cannot grant historical authority or audit new proofs.
    """
    delta=classify_append_only(before,before,after,HISTORICAL,authorized,
                               group=GROUP,historical=HISTORICAL,new_roots=NEW_ROOTS)
    if delta is None:return None
    if set(delta.new_modules)!=gate["new_modules"] or set(delta.build_closure)!=gate["new_modules"]|gate["prior_modules"]:
        return None
    return delta


# Exact prior accepted source context and original authenticated job log
# were independently qualified before this policy transition. No current
# candidate evidence supplies the authority. Native parser must reproduce
# the exact source identity; this is NOT a physical object certificate.
EXPECTED_CONTEXT="0031fcbb69f21dcefc6b6597700dee44a3146f40308457c10e85c910652f8eb1"
HISTORICAL_LOG_SHA="09a55e67c1846826beda015e69e862dd530c51f85d7b92fc597947b26882d847"

def governed_checkout(root, *, hosted=True, historical_refs=(HISTORICAL[2],PUBLISHED)):
    e=os.environ
    require(sys.platform=="linux" and e.get("GITHUB_ACTIONS")=="true"
            and (not hosted or e.get("HOST_KIND")=="github-hosted")
            and e.get("GITHUB_EVENT_NAME")=="pull_request"
            and e.get("GITHUB_REPOSITORY")==historical_authority.REPO
            and e.get("GITHUB_REPOSITORY_ID")==str(historical_authority.REPO_ID)
            and e.get("GITHUB_ACTOR_ID")==str(historical_authority.OWNER["id"]),
            "not governed ordinary P036 PR")
    event=exact_json(Path(e["GITHUB_EVENT_PATH"]).read_bytes())
    pr=event["pull_request"]
    repo=event["repository"]
    n=event["number"];merge=e["GITHUB_SHA"]
    require(type(n) is int and n>0 and type(pr["number"]) is int and pr["number"]==n
            and repo["id"]==historical_authority.REPO_ID and repo["full_name"]==historical_authority.REPO
            and pr["base"]["repo"]["id"]==historical_authority.REPO_ID
            and pr["head"]["repo"]["id"]==historical_authority.REPO_ID
            and pr["base"]["ref"]=="main" and pr["user"]["id"]==historical_authority.OWNER["id"]
            and e["GITHUB_REF"]==f"refs/pull/{n}/merge"
            and e["GITHUB_WORKFLOW_REF"]==f"{historical_authority.REPO}/{historical_authority.WORKFLOW}@refs/pull/{n}/merge"
            and e["GITHUB_WORKFLOW_SHA"]==merge
            and all(isinstance(x,str) and re.fullmatch("[0-9a-f]{40}",x) for x in (merge,pr["head"]["sha"],pr["base"]["sha"]))
            and git(root,"rev-parse","HEAD").decode().strip()==merge
            and not git(root,"status","--porcelain","-z","--untracked-files=all","--ignored"),
            "ordinary P036 checkout context mismatch")
    headers=git(root,"cat-file","commit",merge).split(b"\n\n",1)[0]
    parents=[l.split(b" ",1)[1].decode() for l in headers.splitlines() if l.startswith(b"parent ")]
    require(len(parents)==2 and parents[0]!=parents[1] and parents[1]==pr["head"]["sha"]
            and all(re.fullmatch("[0-9a-f]{40}",x) for x in parents),"ordinary P036 merge parents mismatch")
    base=parents[0]
    for rev in (base,*historical_refs):fetch_exact_if_missing(root,rev)
    require(git(root,"rev-parse",base+"^{commit}").decode().strip()==base,"actual base is not commit")
    return base,merge

def try_qualified_p036(work,groups,name,catalogue,replay,v,pins):
    """Actual ordinary replay adapter: current Linux compile/check only fresh targets;
    historical source receipt is never used as a Linux compiled object."""
    if name!=GROUP or os.environ.get("FRESH")=="true" or os.environ.get("GITHUB_EVENT_NAME")!="pull_request":return None
    root=catalogue.ROOT
    marker=root/MANIFEST
    # The precise first-phase marker triggers qualification before any count
    # test. A malformed initial delta must never fall back to all 293 old
    # modules. No marker or an already admitted phase keeps the ordinary rule.
    if not (marker.exists() or marker.is_symlink()):return None
    try:
        base,merge=governed_checkout(root)
        if subprocess.run(["git","-C",str(root),"cat-file","-e",base+":"+MANIFEST],
                          stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0:
            return None
        require(len(groups[name].files)==312 and len(groups[name].results)==145
                and sum(m.startswith("RankFiveHalfRoot") for m in groups[name].files)==19,
                "P036 first-phase source/target count mismatch")
        require(v==EXPECTED_PIN["lean"] and tuple(pins[v][1:])==(EXPECTED_PIN["lean_commit"],EXPECTED_PIN["mathlib_commit"]),
                "current P036 pin drift")
        old_policy=(v,tuple(pins[v]),require_policy_transition(root,base,merge))
        header=lru_cache(None)(replay.native_imports)
        gate,before,after=reconstruct_contexts(root,groups,catalogue,replay,old_policy,header,base=base)
        def authorized(ctx,origin):
            return origin==HISTORICAL and historical_authority.context_identity(ctx)==EXPECTED_CONTEXT
        delta=classify_p036(gate,before,after,authorized)
        require(delta is not None,"P036 exact historical context not qualified")
        g=groups[name]
        closure=set(delta.build_closure)
        files={m:p for m,p in g.files.items() if m in closure}
        graph,roots=replay.dependencies(files,None,header=header,groups=groups,group=name,
                                        origins=dict.fromkeys(files,name))
        require(set(graph)==set(files)==closure and all(tuple(graph[m])==dict(after.modules)[m].parents for m in graph),
                "P036 fresh closure drift")
        fresh={r.name for r in delta.fresh}
        scoped=replace(g,files=files,results={n:g.results[n] for n in fresh},owners={n:g.owners[n] for n in fresh})
        print("Qualified P036 historical source acceptance:",HISTORICAL,"original log SHA",HISTORICAL_LOG_SHA)
        print("Current ordinary P036 merge/base:",merge,base)
        return delta,scoped,files,graph,roots
    except (ValueError,KeyError,TypeError,OSError,UnicodeError,subprocess.SubprocessError):
        raise RuntimeError("P036 first-phase incremental qualification failed; no historical full replay requested")

"""Verified full-origin append-only publication. Base admission is external review.

No receipt from the current data PR authorizes history. Existing native replay
still builds the required closure and checks every fresh declaration.
"""
from dataclasses import replace
from functools import lru_cache
from hashlib import sha256
from pathlib import PurePosixPath
import os,re,subprocess
from publication_append_only import (ModuleObservation,ResultRow,PublicationContext,
                                     canonical,classify_append_only)
from publication_p036_append_only import (exact_json,strict_yaml,git_roster,status_delta,
                                          governed_checkout)
from ordinary_publication import (blob,git,policy_snapshot,fetch_exact_if_missing,require)
import publication_ordinary_authority as authority
from toolchain import EXTRA,PINS,version

CATALOG="lean/formalization.yaml"
RECORD="full-replay-acceptance/FULL-REPLAY-PUBLIC-VERIFICATION.json"
SUMS="full-replay-acceptance/FULL-REPLAY-SHA256SUMS"
MARKER=re.compile(r"APPEND-ONLY-([A-Z0-9]+(?:-[A-Z0-9]+)*)-SHA256SUMS")
OWNER=re.compile(r"[a-z0-9][a-z0-9-]*")
MODULE=re.compile(r"[A-Za-z_][A-Za-z0-9_]*")
ORCHESTRATION={"ci/ordinary_publication.py","ci/publication_append_only.py",
               "ci/publication_opl144_git_adapter.py","ci/publication_ordinary_authority.py",
               "ci/publication_p036_append_only.py","ci/publication_verified_append.py"}
NAV={"CONTENTS.md","README.md","README.zh-CN.md","atlas/families.toml",
     "lean/README.md","preprints/README.md"}

def digest(x):return sha256(x).hexdigest()
def hexsha(x,n):return isinstance(x,str) and re.fullmatch(f"[0-9a-f]{{{n}}}",x) is not None
def positive(x):return type(x) is int and x>0
def keys(x,expected):require(type(x) is dict and set(x)==set(expected),"unknown historic receipt schema")
def safe_path(s):
    return isinstance(s,str) and bool(s) and "\\" not in s and "\0" not in s and not PurePosixPath(s).is_absolute() and PurePosixPath(s).as_posix()==s and all(p not in (".","..") for p in PurePosixPath(s).parts)
def prefix(owner):return "lean/"+owner+"/"
def marker_path(path):
    return path.startswith("lean/") and PurePosixPath(path).name.startswith("APPEND-ONLY-")
def admission_path(path):
    return path.startswith("lean/") and "full-replay-acceptance" in PurePosixPath(path).parts
def policy_identity(root,rev):return digest(canonical(policy_snapshot(root,rev)))
def roster_identity(records):return digest(canonical(sorted(records.items())))
def rows(root,rev):
    data=strict_yaml(blob(root,rev,CATALOG))
    result=data["status"]["main_results"]
    require(type(result) is list,"invalid registry")
    return data,result
def owner_rows(records,owner):
    return [r for r in records if r["file"].startswith(owner+"/")]

def regular_current(root,rev,paths):
    for path in paths:
        p=root/path
        require(p.is_file() and not p.is_symlink() and p.resolve()==p.absolute(),"non-regular current input")
        rec=git(root,"ls-tree","-z",rev,"--",path).split(b"\0")
        require(len(rec)==2 and not rec[1] and b"\t" in rec[0],"missing exact Git input")
        hdr,name=rec[0].split(b"\t",1);mode,kind,_=hdr.split()
        require(mode==b"100644" and kind==b"blob" and name.decode()==path,"non-regular Git input")
        require(p.read_bytes()==blob(root,rev,path),"current input differs from Git")

def flat_group(groups,catalogue,owner):
    require(OWNER.fullmatch(owner) and owner not in EXTRA and owner not in {catalogue.NCI3,catalogue.NCI4,catalogue.HALF_CODE,catalogue.HUGHES}
            and owner in groups and not any(n.startswith(owner+"/") for n in groups),"unsupported flat owner")
    require(owner not in catalogue.FOREIGN and not any(owner in producers for producers in catalogue.FOREIGN.values()),"foreign owner unsupported")
    g=groups[owner]
    require(not g.copies and bool(g.files) and all(MODULE.fullmatch(m) and m not in catalogue.RESERVED_PREFIXES and
            p==catalogue.LEAN/owner/(m+".lean") for m,p in g.files.items()),"unsupported owner source layout")
    return g

def proof_policy(root,origin,base,head,receipt):
    require(policy_identity(root,origin)==receipt["policy_sha256"],"historical policy digest mismatch")
    snapshot=policy_snapshot(root,origin)
    historic=dict((p,(m,h)) for p,m,h in snapshot)
    approved=dict((p,(m,h)) for p,m,h in policy_snapshot(root,base))
    require(approved==dict((p,(m,h)) for p,m,h in policy_snapshot(root,head)),"candidate policy changed")
    def allowed(p):
        return p=="ci/plan.py" or p in ORCHESTRATION or bool(re.fullmatch(r"ci/test_[A-Za-z0-9_]+\.py",p))
    require(set(historic)<=set(approved),"historical policy input removed")
    require(all(approved[p][0]==v[0] and (approved[p]==v or allowed(p)) for p,v in historic.items())
            and all(allowed(p) and approved[p][0]=="100644" for p in set(approved)-set(historic)),
            "historical proof core changed")
    return snapshot

def parse_receipt(raw,owner):
    r=exact_json(raw)
    keys(r,{"schema","repo_id","repo","group","origin","full","pin","owner_sha256","rows_sha256","context_sha256","policy_sha256","roots"})
    require(r["schema"]=="full-owner-replay-v1" and r["repo_id"]==authority.REPO_ID and r["repo"]==authority.REPO and r["group"]==owner,"receipt identity mismatch")
    o=r["origin"];keys(o,{"run","attempt","job","pr","checkout","tree","published","pr_base","pr_head","log_sha256","job_name","workflow","event"})
    require(all(positive(o[k]) for k in ("run","attempt","job","pr")) and all(hexsha(o[k],40) for k in ("checkout","tree","published","pr_base","pr_head"))
            and hexsha(o["log_sha256"],64) and o["job_name"]=="Replay "+owner and o["workflow"]==authority.WORKFLOW and o["event"]=="pull_request","invalid historical origin")
    f=r["full"];keys(f,{"modules","compiled","reused","names","export_bytes","status"})
    require(all(positive(f[k]) for k in ("modules","compiled","names","export_bytes")) and f["compiled"]==f["modules"]
            and type(f["reused"]) is int and f["reused"]==0 and f["status"]=="success","not a full cold origin")
    require(type(r["pin"]) is list and len(r["pin"])==4 and r["pin"][0] in PINS and tuple(r["pin"][1:])==PINS[r["pin"][0]],"invalid receipt pin")
    require(all(hexsha(r[k],64) for k in ("owner_sha256","rows_sha256","context_sha256","policy_sha256")),"invalid receipt identity digest")
    require(type(r["roots"]) is list and all(isinstance(x,str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*",x) for x in r["roots"])
            and r["roots"]==sorted(set(r["roots"])),"invalid historical roots")
    return r

def historical(root,groups,catalogue,owner,base,head,receipt_rev):
    g=flat_group(groups,catalogue,owner)
    p=prefix(owner)
    raw=blob(root,receipt_rev,p+RECORD);r=parse_receipt(raw,owner)
    require(blob(root,receipt_rev,p+SUMS)==(digest(raw)+"  "+PurePosixPath(RECORD).name+"\n").encode(),"history receipt manifest mismatch")
    o=r["origin"]
    for rev in (o["checkout"],o["published"]):fetch_exact_if_missing(root,rev)
    require(git(root,"rev-parse",o["checkout"]+"^{tree}").decode().strip()==o["tree"] and git(root,"rev-parse",o["published"]+"^{tree}").decode().strip()==o["tree"],"historical accepted tree mismatch")
    for rev in (o["checkout"],o["published"]):
        hdr=git(root,"cat-file","commit",rev).split(b"\n\n",1)[0]
        parents=[l.split(b" ",1)[1].decode() for l in hdr.splitlines() if l.startswith(b"parent ")]
        require(parents==[o["pr_base"],o["pr_head"]] and parents[0]!=parents[1],"historical checkout/merge parents mismatch")
    approved_policy=proof_policy(root,o["checkout"],base,head,r)
    prior=git_roster(root,o["checkout"],p)
    current=git_roster(root,base,p)
    evidence={p+RECORD,p+SUMS}
    require(not evidence.intersection(prior) and {x:y for x,y in current.items() if x not in evidence}==prior and roster_identity(prior)==r["owner_sha256"],
            "base historical full-origin owner mismatch; later lineage unsupported")
    _,historic_rows=rows(root,o["checkout"]);_,base_rows=rows(root,base)
    old=owner_rows(historic_rows,owner)
    require(old==owner_rows(base_rows,owner) and digest(canonical(old))==r["rows_sha256"] and len(old)==r["full"]["names"],"historical owner registry mismatch")
    source_paths={x for x in prior if x.endswith(".lean")}
    old_modules={PurePosixPath(x).stem for x in source_paths}
    require(len(old_modules)==r["full"]["modules"] and source_paths=={p+m+".lean" for m in old_modules}
            and all(m in g.files for m in old_modules) and version(owner)==r["pin"][0],"historical flat module/pin mismatch")
    return r,prior,old,old_modules,approved_policy

def phase_manifest(root,head,owner,path,added):
    p=prefix(owner);lines=blob(root,head,path).decode("utf8").splitlines()
    covered=set()
    for line in lines:
        m=re.fullmatch(r"([0-9a-f]{64})  (.+)",line)
        require(m and safe_path(m[2]),"invalid append manifest path")
        raw=p+m[2]
        require(raw in added and raw!=path and raw not in covered and digest(blob(root,head,raw))==m[1],"append manifest scope/hash mismatch")
        covered.add(raw)
    require(covered==added-{path},"append manifest coverage mismatch")

def validate_admission(root,groups,catalogue,statuses,base,head):
    found=[path for _,path in statuses if admission_path(path)]
    owner=PurePosixPath(found[0]).parts[1];p=prefix(owner)
    require(dict((path,s) for s,path in statuses)=={p+RECORD:"A",p+SUMS:"A"} and len(statuses)==2,"mixed or malformed historical admission")
    require(status_delta(root,base,head)=={p+RECORD:"A",p+SUMS:"A"},"historical admission diff mismatch")
    regular_current(root,head,{p+RECORD,p+SUMS})
    require(all(catalogue.tree(root/x)==owner for x in (p+RECORD,p+SUMS)),"history receipt owner mismatch")
    r,prior,old,modules,_=historical(root,groups,catalogue,owner,base,head,head)
    require(set(flat_group(groups,catalogue,owner).files)==modules and set(groups[owner].results)=={x["declaration"] for x in old},"historical admission scope mismatch")
    regular_current(root,head,{p+m+".lean" for m in modules})

def validate_append(root,groups,catalogue,statuses,base,head):
    marked=[path for s,path in statuses if s=="A" and marker_path(path)]
    require(len(marked)==1,"missing/multiple append markers")
    mark=marked[0];parts=PurePosixPath(mark).parts
    require(len(parts)==3 and MARKER.fullmatch(parts[-1]),"invalid append marker path")
    owner=parts[1];p=prefix(owner);phase="append-only-"+MARKER.fullmatch(parts[-1])[1].lower()+"/"
    r,prior,old,old_modules,policy=historical(root,groups,catalogue,owner,base,head,base)
    before=git_roster(root,base,p);after=git_roster(root,head,p)
    require({p+RECORD,p+SUMS}<=before.keys() and all(after.get(path)==obs for path,obs in before.items()),"old owner/receipt modified")
    added=set(after)-set(before)
    source_paths={x for x in added if x.endswith(".lean")}
    require(source_paths and all(re.fullmatch(re.escape(p)+r"[A-Za-z_][A-Za-z0-9_]*\.lean",x) for x in source_paths)
            and all(x in source_paths or x==mark or (x.startswith(p+phase) and x.endswith((".json",".txt",".md"))) for x in added)
            and all(catalogue.tree(root/x)==owner for x in added),"invalid additive source/metadata")
    projections=[x for x in added if x.startswith(p+phase) and x.endswith("-PUBLIC-VERIFICATION.json")]
    require(len(projections)==1,"missing/ambiguous new phase public source projection")
    changes=dict((path,st) for st,path in statuses)
    require(len(changes)==len(statuses) and changes==status_delta(root,base,head)
            and changes.get(CATALOG)=="M" and all(changes.get(x)=="A" for x in added)
            and all((path in added and st=="A") or (st=="M" and path in NAV|{CATALOG,f"preprints/{owner}/README.md"}) for path,st in changes.items()),
            "mixed or non-additive publication")
    regular_current(root,head,set(changes))
    phase_manifest(root,head,owner,mark,added)
    bdoc,brows=rows(root,base);adoc,arows=rows(root,head)
    require(arows[:len(brows)]==brows,"old global registry modified")
    fresh=arows[len(brows):];adoc["status"]["main_results"]=brows
    require(adoc==bdoc and fresh and len({x["declaration"] for x in fresh})==len(fresh)
            and not {x["declaration"] for x in fresh}.intersection(x["declaration"] for x in brows),"invalid fresh registry")
    require(all("lean/"+x["file"] in source_paths and type(x["sorry_count"]) is int and x["sorry_count"]==0 and
                type(x["axioms"]) is list and len(set(x["axioms"]))==len(x["axioms"]) and set(x["axioms"])<=catalogue.AXIOMS for x in fresh),
            "fresh row not newly owned or standard axiom")
    # Source projection uses the existing public new_results interface.
    # It is binding material, not historical Linux authority or kernel proof.
    projection=exact_json(blob(root,head,projections[0]))
    native=p+phase+"NATIVE-PROOF-RECEIPT.json"
    require(native in added and projection["native_receipt_sha256"]==digest(blob(root,head,native)),"native proof receipt projection mismatch")
    expected={x["declaration"]:(x["file"],set(x["axioms"]),x["sorry_count"]) for x in fresh}
    observed={}
    require(type(projection["new_results"]) is list,"invalid new source projection roster")
    for row in projection["new_results"]:
        n=row["declaration"];path=p+row["file"]
        require(n not in observed and path in source_paths and row["source_sha256"]==digest(blob(root,head,path))
                and type(row["sorry_count"]) is int and type(row["axioms"]) is list and len(set(row["axioms"]))==len(row["axioms"]),"new source projection mismatch")
        observed[n]=(path.removeprefix("lean/"),set(row["axioms"]),row["sorry_count"])
    require(observed==expected,"new source projection/registry mismatch")
    g=flat_group(groups,catalogue,owner)
    newly={PurePosixPath(x).stem for x in source_paths}
    require(set(g.files)==old_modules|newly and not old_modules&newly
            and set(g.results)=={x["declaration"] for x in old+fresh},"actual owner registry/roster mismatch")
    regular_current(root,head,{p+m+".lean" for m in old_modules})
    return owner,r,old,fresh,old_modules,newly,policy

def plan_opt_in(groups,statuses,base,catalogue):
    root=catalogue.ROOT
    actual,head=governed_checkout(root,hosted=False,historical_refs=())
    require(actual==base,"append admission base mismatch")
    if any(admission_path(path) for _,path in statuses):
        validate_admission(root,groups,catalogue,statuses,base,head)
        return set()
    owner,*_=validate_append(root,groups,catalogue,statuses,base,head)
    return {owner}

def context(groups,catalogue,replay,owner,records,policy,header):
    g=groups[owner];files=dict(g.files)
    graph,roots=replay.dependencies(files,None,header=header,groups=groups,group=owner,origins=dict.fromkeys(files,owner))
    require(set(graph)==set(files)==set(g.files),"foreign or incomplete native graph")
    ids=replay.source_identities(files,None,owner)
    obs=tuple((m,ModuleObservation(tuple(ids[m]),files[m].read_bytes(),tuple(graph[m]))) for m in sorted(graph))
    rs=tuple(ResultRow(x["declaration"],g.owners[x["declaration"]],canonical(x)) for x in records)
    return PublicationContext(owner,policy,obs,tuple(sorted(roots)),rs)

def try_verified_append(work,groups,name,catalogue,replay,v,pins):
    if os.environ.get("GITHUB_EVENT_NAME")!="pull_request":return None
    root=catalogue.ROOT
    try:
        # Selection alone uses immutable Git, not actor authority or the
        # physical marker. An admitted old marker is not a new opt-in.
        selected_head=git(root,"rev-parse","HEAD").decode().strip()
        paths=git(root,"ls-tree","-r","--name-only","-z",selected_head,"--",prefix(name)).decode().split("\0")
        require(paths[-1]=="","invalid Git marker roster")
        markers={p for p in paths[:-1] if marker_path(p)}
        if not markers:return None
        hdr=git(root,"cat-file","commit",selected_head).split(b"\n\n",1)[0]
        parents=[line.split(b" ",1)[1].decode() for line in hdr.splitlines() if line.startswith(b"parent ")]
        require(bool(parents),"missing append selection first parent")
        selected_base=parents[0]
        fetch_exact_if_missing(root,selected_base)
        changes=status_delta(root,selected_base,selected_head)
        if not any(changes.get(p)=="A" for p in markers):return None
        # New marker: only the governed clean checkout can authorize reuse.
        base,head=governed_checkout(root,historical_refs=())
        require((base,head)==(selected_base,selected_head),"append selection checkout changed")
        statuses=[(st,p) for p,st in changes.items()]
        owner,r,old,fresh,old_modules,newly,old_policy=validate_append(root,groups,catalogue,statuses,base,head)
        require(owner==name and [v,*pins[v]]==r["pin"],"current append replay owner/pin mismatch")
        policy=(v,tuple(pins[v]),old_policy);g=groups[name]
        old_names={x["declaration"] for x in old}
        before_g=replace(g,files={m:g.files[m] for m in old_modules},
                         results={n:g.results[n] for n in old_names},owners={n:g.owners[n] for n in old_names})
        header=lru_cache(None)(replay.native_imports)
        before=context(dict(groups,**{name:before_g}),catalogue,replay,name,old,policy,header)
        after=context(groups,catalogue,replay,name,old+fresh,policy,header)
        origin=tuple(r["origin"][x] for x in ("run","attempt","job","checkout","tree","published"))
        def authorized(ctx,obs):
            return obs==origin and authority.context_identity(ctx)==r["context_sha256"] and list(ctx.external_roots)==r["roots"]
        delta=classify_append_only(before,before,after,origin,authorized,group=name,historical=origin)
        require(delta is not None and set(delta.new_modules)==newly,"historical native context/roots mismatch")
        fresh_names={x.name for x in delta.fresh}
        seeds={g.owners[n] for n in fresh_names}
        graph_all={m:obs.parents for m,obs in after.modules}
        closure=set(seeds);todo=list(seeds)
        while todo:
            for dep in graph_all[todo.pop()]:
                if dep not in closure:closure.add(dep);todo.append(dep)
        require(newly<=closure and closure==set(delta.build_closure),"orphan or altered fresh owner closure")
        files={m:g.files[m] for m in closure}
        graph,roots=replay.dependencies(files,None,header=header,groups=groups,group=name,origins=dict.fromkeys(files,name))
        require(set(graph)==set(files)==closure and all(tuple(graph[m])==graph_all[m] for m in graph),"append native closure drift")
        scoped=replace(g,files=files,results={n:g.results[n] for n in fresh_names},owners={n:g.owners[n] for n in fresh_names})
        print("Qualified base-admitted full-origin source acceptance:",origin,"external reviewed log SHA",r["origin"]["log_sha256"])
        print("Current ordinary append merge/base:",head,base)
        return delta,scoped,files,graph,roots
    except (ValueError,KeyError,TypeError,OSError,UnicodeError,subprocess.SubprocessError) as exc:
        raise RuntimeError("Verified append-only qualification failed; no historical full replay requested") from exc

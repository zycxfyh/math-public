"""Ordinary M9 source-level delta integration candidate, UNRUN.

The durable historical acceptance below is the independently qualified original
official accepted run/checkout/audit and exact source-level context, not a
current object certificate. Enable only in an explicitly owner-approved
policy transition on main, after independent review and normal policy checks.
Data PRs cannot modify the approved base policy and gain this exception.
"""
from pathlib import Path
from hashlib import sha256
import json,os,re,subprocess,sys
from publication_append_only import GROUP,HISTORICAL
from publication_opl144_git_adapter import reconstruct,NEW,PREFIX,CATALOG,SUMS
import publication_ordinary_authority as authority

REPO=authority.REPO
PR_OWNER_ID=authority.OWNER["id"]
CORE_NEW_FILES={"ci/ordinary_publication.py","ci/publication_append_only.py",
                "ci/publication_opl144_git_adapter.py","ci/publication_ordinary_authority.py"}
NEW_DATA={CATALOG,SUMS,*(PREFIX+m+".lean" for m in NEW)}
# This original hook is a byte-exact insertion only. No original build,
# checker, audit or toolchain implementation changes are permitted.
HOOK_IMPORT=b"from ordinary_publication import try_qualified_ordinary\n"
HOOK_START=b"    files = dict(group.files)\n"
HOOK_END=b"    libs = packages(work, v, roots, group.copies)\n"

def require(condition,msg):
    if not condition:raise ValueError(msg)

def expected_replay(raw):
    """Deterministic exact orchestration-only original replay source edit."""
    at=b"from toolchain import EXTRA, PINS, checkout, install, packages, version\n"
    require(raw.count(at)==1 and raw.count(HOOK_START)==1 and raw.count(HOOK_END)==1,
            "unexpected original replay layout")
    raw=raw.replace(at,at+HOOK_IMPORT,1)
    left=raw.index(HOOK_START);right=raw.index(HOOK_END,left)
    original=raw[left:right]
    block=(b"    qualified = try_qualified_ordinary(work, groups, name, catalogue, sys.modules[__name__], v, PINS)\n"
           b"    if qualified is None:\n"
           +b"".join(b"    "+line if line.strip() else line for line in original.splitlines(keepends=True))
           +b"    else:\n"
           b"        delta, group, files, graph, roots = qualified\n"
           b"        upstream = None\n"
           b"        print(f\"Historical unchanged requests: {len(delta.inherited)}; fresh required requests: {len(delta.fresh)}\")\n")
    return raw[:left]+block+raw[right:]

def git(root,*args):
    return subprocess.check_output(["git","-C",str(root),*args],timeout=60)

def textgit(root,*args):return git(root,*args).decode().strip()
def blob(root,rev,path):return git(root,"show",f"{rev}:{path}")
def has(root,revision):
    return subprocess.run(["git","-C",str(root),"cat-file","-e",revision],
                          stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0

def fetch_exact_if_missing(root,rev):
    require(re.fullmatch("[0-9a-f]{40}",rev) is not None,"bad immutable ref")
    if not has(root,rev+"^{commit}"):
        # Official public repo source only, exact required shallow object.
        subprocess.run(["git","-C",str(root),"fetch","--no-tags","--depth=1",
                        "https://github.com/"+REPO+".git",rev],check=True,timeout=90,
                       stdout=subprocess.DEVNULL,stderr=subprocess.PIPE)
    require(textgit(root,"rev-parse",rev+"^{commit}")==rev,"fetch ref mismatch")

def policy_snapshot(root,rev):
    out=[]
    raw=git(root,"ls-tree","-r","-z",rev,"--","ci/",".github/workflows/lean.yml")
    for rec in raw.split(b"\0"):
        if not rec:continue
        hdr,path=rec.split(b"\t");mode,typ,oid=hdr.split()
        require(typ==b"blob" and mode in {b"100644",b"100755"},"policy file mode")
        out.append((path.decode(),mode.decode(),sha256(git(root,"cat-file","blob",oid.decode())).hexdigest()))
    return tuple(out)

def require_policy_transition(root,base,head):
    """Current candidate policy must be exact current approved base policy.
    Restrict migration to exact checker/build-unchanged replay hook and known
    orchestration modules. Owner approval of that main policy is the external
    trust boundary (not a claim repo branch protection exists).
    """
    old=policy_snapshot(root,authority.TREE)
    current=policy_snapshot(root,base)
    require(current==policy_snapshot(root,head),"candidate policy changed")
    om={p:(mode,h) for p,mode,h in old};cm={p:(mode,h) for p,mode,h in current}
    # No original proof-semantic compiler/checker/toolchain file changes.
    # plan.py and test files are dispatch/tests, not imported by replay.
    for p,value in om.items():
        if p in {"ci/plan.py","ci/replay.py"} or (p.startswith("ci/test_") and p.endswith(".py")):
            continue
        require(cm.get(p)==value,"historical proof semantic policy drift")
    require(blob(root,base,"ci/replay.py")==expected_replay(blob(root,authority.TREE,"ci/replay.py")),
            "original replay implementation changed beyond exact scope hook")
    additions=set(cm)-set(om)
    require(CORE_NEW_FILES<=additions and all(p in CORE_NEW_FILES or p in {"ci/publication_p036_append_only.py","ci/publication_verified_append.py"} or
              (p.startswith("ci/test_") and p.endswith(".py")) for p in additions),
            "unknown added policy input")
    require(all(p in cm for p in om),"removed historical policy input")
    # All scope authorization code is part of the independently approved
    # base policy, not data-supplied; no old object-key compatibility alias.
    return old

def event_checkout(root):
    require(sys.platform=="linux" and os.environ.get("GITHUB_ACTIONS")=="true"
            and os.environ.get("HOST_KIND")=="github-hosted"
            and os.environ.get("GITHUB_EVENT_NAME")=="pull_request"
            and os.environ.get("GITHUB_REPOSITORY")==REPO
            and os.environ.get("GITHUB_REPOSITORY_ID")==str(authority.REPO_ID)
            and os.environ.get("GITHUB_ACTOR_ID")==str(PR_OWNER_ID),"not governed ordinary PR")
    event=json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    pr=event["pull_request"];repo=event["repository"]
    require(repo["id"]==authority.REPO_ID and repo["full_name"]==REPO
            and pr["base"]["repo"]["id"]==authority.REPO_ID
            and pr["head"]["repo"]["id"]==authority.REPO_ID
            and pr["base"]["ref"]=="main" and pr["user"]["id"]==PR_OWNER_ID,
            "ordinary PR owner/base mismatch")
    n=event["number"];require(type(n) is int and n>0 and
            os.environ["GITHUB_REF"]==f"refs/pull/{n}/merge","ordinary PR ref mismatch")
    base,head=pr["base"]["sha"],pr["head"]["sha"]
    merge=os.environ["GITHUB_SHA"]
    require(all(re.fullmatch("[0-9a-f]{40}",x) for x in (base,head,merge))
            and textgit(root,"rev-parse","HEAD")==merge
            and os.environ.get("GITHUB_WORKFLOW_REF")==f"{REPO}/{authority.WORKFLOW}@refs/pull/{n}/merge"
            and os.environ.get("GITHUB_WORKFLOW_SHA")==merge
            and not git(root,"status","--porcelain","-z","--untracked-files=all","--ignored"),
            "ordinary checkout mismatch")
    # Raw commit header retains parent IDs even in depth1 checkout.
    header=git(root,"cat-file","commit",merge).split(b"\n\n",1)[0]
    parents=[x.split(b" ",1)[1].decode() for x in header.splitlines() if x.startswith(b"parent ")]
    require(parents==[base,head],"ordinary test merge parents mismatch")
    fetch_exact_if_missing(root,base)
    fetch_exact_if_missing(root,authority.PUBLISHED)
    require(textgit(root,"rev-parse",authority.PUBLISHED+"^{tree}")==authority.TREE,
            "historical stable accepted tree mismatch")
    diff=git(root,"diff","--name-status","-z","--no-renames",base,merge).decode().split("\0")
    require(diff[-1]=="" and len(diff[:-1])==2*len(NEW_DATA),"ordinary data delta size")
    statuses=dict((diff[i+1],diff[i]) for i in range(0,len(diff)-1,2))
    expected={CATALOG:"M",SUMS:"M",**{PREFIX+x+".lean":"A" for x in NEW}}
    require(statuses==expected,"ordinary candidate edits policy/unknown data")
    return base,head,merge,textgit(root,"rev-parse",merge+"^{tree}")

def try_qualified_ordinary(work,groups,name,catalogue,replay_api,v,pins):
    """Only narrowed historical source-acceptance request, never current proof reuse.
    The surrounding existing replay still compiles/restores current prerequisites
    and runs existing native audit/export/checker on every fresh requested name.
    """
    # Preserve the historical no-context probe for absent/empty groups.
    # A real replay supplies catalogue; it must always inspect Git markers,
    # even when a proposed group's data is incomplete.
    if catalogue is None and (name not in groups or
            (not groups[name].files and not groups[name].results)):
        return None
    from publication_verified_append import try_verified_append
    generic=try_verified_append(work,groups,name,catalogue,replay_api,v,pins)
    if generic is not None:return generic
    if name=="p036-rank5-squarezero":
        from publication_p036_append_only import try_qualified_p036
        return try_qualified_p036(work,groups,name,catalogue,replay_api,v,pins)
    if name!=GROUP or os.environ.get("FRESH")=="true":return None
    if len(groups[name].files)!=18 or len(groups[name].results)!=72:return None
    try:
        require(v=="4.38.0-rc2" and pins[v][1]=="f0762daa887268d43a6198ba4c4eed7f8e3ad59b",
                "current pin drift")
        root=catalogue.ROOT
        base,head,merge,tree=event_checkout(root)
        old= require_policy_transition(root,base,merge)
        old_policy=(v,tuple(pins[v]),old)
        # Fixed historical acceptance was obtained from authenticated official
        # source, exact checkout and native old read context, independently
        # reviewed before the approved policy deployment. It is not supplied
        # by the PR, JSON, artifact, caller or current proof output.
        durable_origin=(authority.RUN,authority.ATTEMPT,authority.JOB,authority.MERGE,authority.TREE)
        def historical(ctx,origin):
            return authority.bind_context(durable_origin,ctx,origin)
        def transition(old_tree,current,ctree,before,after):
            return (old_tree,current,ctree)==(authority.TREE,merge,tree) and before==after==old_policy
        out=reconstruct(root,groups,catalogue,replay_api,old_policy,old_policy,historical,transition)
        if out is None:return None
        print("Qualified historical publication:",authority.RUN,authority.ATTEMPT,authority.JOB,
              authority.MERGE,authority.TREE,authority.EXPECTED_CONTEXT)
        print("Current ordinary merge/base/head/tree:",merge,base,head,tree)
        return out
    except (ValueError,KeyError,TypeError,OSError,UnicodeError,subprocess.SubprocessError):
        # Preserve original full selected verification; never report success here.
        print("Historical scope not qualified; original full replay")
        return None

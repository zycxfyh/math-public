"""Narrow OPL144 ordinary historical authority adapter (UNRUN).

Requires once-authenticated original Actions checkout/run metadata and an
independently approved policy transition. A GitHub job success means historical
publication acceptance of its exact audited source scope, not possession of a
current physical certificate or equivalent current elaborated environment.
"""
from hashlib import sha256
import json
import re
import subprocess
from publication_append_only import GROUP, HISTORICAL, canonical

REPO="zycxfyh/math-public"
REPO_ID=1515083157
OWNER={"id":235796628,"login":"zycxfyh"}
RUN,JOB,MERGE,TREE=HISTORICAL
ATTEMPT=1
PR=27
PR_HEAD="31659c1c639792d84e0a020c458cc36e0636b4bf"
PR_BASE="87470789b8f0bba357bc30dec5e7e2d6f4f87b73"
PUBLISHED="82fceb25bbe74640011990993a11e2c3c51e2bd9"
WORKFLOW=".github/workflows/lean.yml"
CHECK_SUITE=143502319350
HEAD_BRANCH="ci/compile-trust-v2-20270101"
EXPECTED_CONTEXT="bbfbcb350e7761dd5a1b140934165ad695b02649c9d4a5bb31e35fdaebff5e90"
STEP="Build changed modules, audit axioms and replay the proof export"

def ensure(ok,message):
    if not ok: raise ValueError(message)

def h(raw):return sha256(raw).hexdigest()

def context_identity(ctx):
    """Complete source-level old request identity, not a current proof receipt."""
    return h(canonical({
        "group":ctx.group,"policy":ctx.semantic_policy,
        "modules":[[name,obs.identity,h(obs.source),obs.parents]
                   for name,obs in ctx.modules],
        "external_roots":ctx.external_roots,
        "rows":[[r.name,r.owner,h(r.row)] for r in ctx.rows],
    }))

def github_json(route,token):
    # Existing gh CLI, read-only GET; no arbitrary URL/token output.
    import os
    env=dict(os.environ)
    if token:env["GH_TOKEN"]=token
    data=subprocess.check_output(["gh","api","--method","GET",route],env=env,timeout=45)
    def exact(items):
        out={}
        for k,v in items:
            ensure(k not in out,"duplicate official JSON key")
            out[k]=v
        return out
    return json.loads(data,object_pairs_hook=exact)

def validate_api(run,j,pr,merge_sha,base_sha):
    """Validate exact known originating historical attempt.

    Check original attempt endpoint; do not use a later rerun. The execution
    checkout binding is separate and must come from authenticated job log.
    Exact API fields must be read/qualified before enabling this adapter.
    """
    ensure(run["id"]==RUN and run["run_attempt"]==ATTEMPT
           and run["status"]=="completed" and run["conclusion"]=="success"
           and run["event"]=="pull_request"
           and run["head_sha"]==PR_HEAD and run["path"]==WORKFLOW
           and run["check_suite_id"]==CHECK_SUITE and run["head_branch"]==HEAD_BRANCH,
           "historical run attempt/workflow mismatch")
    for k in ("repository","head_repository"):
        ensure(run[k]["id"]==REPO_ID and run[k]["full_name"]==REPO,"historical repo mismatch")
    for k in ("actor","triggering_actor"):
        ensure(all(run[k][a]==v for a,v in OWNER.items()),"historical owner mismatch")
    ensure(merge_sha==MERGE and re.fullmatch("[0-9a-f]{40}",base_sha)
           and base_sha==PR_BASE,"historical merge/base mismatch")
    ensure(pr["number"]==PR and pr["state"]=="closed" and pr["merged"] is True
           and pr["merge_commit_sha"]==PUBLISHED
           and pr["head"]["sha"]==PR_HEAD and pr["head"]["ref"]==HEAD_BRANCH
           and pr["base"]["sha"]==PR_BASE and pr["base"]["ref"]=="main"
           and pr["base"]["repo"]["id"]==REPO_ID and pr["head"]["repo"]["id"]==REPO_ID,
           "historical accepted PR mismatch")
    # Actual authenticated attempt1 response has pull_requests=[].
    # The exact original head/base/accepted PR and job checkout log bind
    # this specific run; do not invent a missing association.
    links=run["pull_requests"]
    ensure(links==[] or (len(links)==1 and links[0]["number"]==PR
           and links[0]["head"]["sha"]==PR_HEAD and links[0]["base"]["sha"]==base_sha),
           "historical run PR/base mismatch")
    # Direct job API authenticates the exact unique ID and attempt;
    # actual observed response has all of these fields.
    ensure(j["id"]==JOB and j["name"]=="Replay "+GROUP and j["run_id"]==RUN
           and j["run_attempt"]==ATTEMPT and j["head_sha"]==PR_HEAD
           and j["status"]=="completed" and j["conclusion"]=="success",
           "historical group job mismatch")
    steps=[s for s in j["steps"] if s["name"]==STEP]
    ensure(len(steps)==1 and steps[0]["status"]=="completed"
           and steps[0]["conclusion"]=="success","historical audit step incomplete")
    return j

def validate_git(git):
    """git is existing read-only exact checkout command callback."""
    def get(*args):return git(*args).decode().strip()
    ensure(get("rev-parse",MERGE+"^{commit}")==MERGE
           and get("rev-parse",MERGE+"^{tree}")==TREE
           and get("rev-parse",PUBLISHED+"^{tree}")==TREE,"historical tree not exact")
    parents=get("rev-list","--parents","-n","1",MERGE).split()
    ensure(len(parents)==3 and parents[0]==MERGE and parents[1]==PR_BASE and parents[2]==PR_HEAD,
           "historical merge parents mismatch")
    return parents[1]

# Exact checkout/audit lines of the authenticated original job independently
# observed through the official GitHub connector. No unretained raw-log hash.
ORIGINAL_LINES=(
    "2026-12-31T23:08:07.5641659Z [command]/usr/bin/git -c protocol.version=2 fetch --no-tags --prune --no-recurse-submodules --depth=1 origin +"+MERGE+":refs/remotes/pull/27/merge",
    "2026-12-31T23:08:09.8513834Z HEAD is now at a791b6a Merge "+PR_HEAD+" into "+PR_BASE,
    "2026-12-31T23:08:09.8582186Z [command]/usr/bin/git log -1 --format=%H",
    "2026-12-31T23:08:09.8606066Z "+MERGE,
    "2026-12-31T23:09:44.3041802Z Checked the names, defining modules and axiom sets of 67 declarations",
    "2026-12-31T23:09:47.2473460Z Replaying 97,111,188 bytes of exported declarations and dependencies",
    "2026-12-31T23:09:58.1367539Z Lean default kernel accepts the solution",
)
def validate_checkout_log(raw):
    """Check the actual independently observed checkout AND audit lines in order."""
    if not isinstance(raw,bytes) or not 0<len(raw)<=4*2**20:
        raise ValueError("historical job log missing/oversize")
    # Normal CLI may prefix each log line with names; no terminal rendering.
    # Strip common ANSI CSI formatting only and compare exact observed suffix.
    text=re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]","",raw.decode("utf8"))
    lines=text.splitlines()
    positions=[]
    for expected in ORIGINAL_LINES:
        matches=[i for i,line in enumerate(lines) if line.endswith(expected)]
        ensure(len(matches)==1,"historical checkout/audit line missing or duplicate")
        positions.append(matches[0])
    ensure(positions==sorted(set(positions)),"historical checkout/audit order mismatch")
    return MERGE

def github_log(token):
    # Official supported viewer; do not render or allow terminal escape output.
    import os
    env=dict(os.environ)
    if token:env["GH_TOKEN"]=token
    return subprocess.check_output(["gh","run","view","--repo",REPO,"--job",str(JOB),"--log"],
                                   env=env,stderr=subprocess.PIPE,timeout=45)

def fetch_authority(token,git):
    """Current operational reader uses only real official fixed endpoints.
    No caller-supplied tuple, flag or fabricated log authorizes acceptance.
    Any inaccessible old log is a conservative fallback, not a claim invalid.
    """
    base=validate_git(git)
    route=f"repos/{REPO}/actions/runs/{RUN}/attempts/{ATTEMPT}"
    run=github_json(route,token)
    job=github_json(f"repos/{REPO}/actions/jobs/{JOB}",token)
    pr=github_json(f"repos/{REPO}/pulls/{PR}",token)
    validate_api(run,job,pr,MERGE,base)
    ensure(validate_checkout_log(github_log(token))==MERGE,"historical actual checkout not bound")
    return (RUN,ATTEMPT,JOB,MERGE,TREE)

def bind_context(authority,ctx,origin):
    """Exact independently measured old source closure and row binding."""
    return (authority==(RUN,ATTEMPT,JOB,MERGE,TREE) and origin==HISTORICAL
            and context_identity(ctx)==EXPECTED_CONTEXT)

"""Narrow real-Git wiring for the append-only OPL144 publication classifier.

UNRUN. This is deliberately not the required workflow entry. Invoke only from
an independently approved policy checkout with a genuine pinned Lean already
installed. Approval of prior history/current policy is an explicit external
obligation, not an environment Boolean or self-generated receipt.
"""
from dataclasses import replace
from hashlib import sha256
from pathlib import Path
import subprocess
import yaml
from publication_append_only import GROUP, HISTORICAL, classify_append_only, native_context

OLD_TREE = HISTORICAL[3]
CATALOG = "lean/formalization.yaml"
PREFIX = f"lean/{GROUP}/"
SUMS = PREFIX+"SHA256SUMS"
NEW = {"OPL144M9Orbit": "90791f1819278b7932f5bcf3ae29d0bbe69998876099c6210730562edf6c66b2",
       "OPL144M9OrbitAudit": "9b3775c318a4efae3b91ed1a32f7045926b7998a1781aa6458960a40e2585e71"}
NAMES = {"OPL144."+n for n in ("irreducible_check9","fixed8_codes_exact","orbit9_size",
                               "orbit9_avoids_fixed","orbit9_covers_outside")}

def git(root,*args):
    return subprocess.check_output(["git","-C",str(root),*args])

def blob(root,rev,path):
    # Query mode/type independently, no symlink or executable source.
    rec=git(root,"ls-tree","-z",rev,"--",path).split(b"\0")
    if len(rec)!=2 or rec[1] or b"\t" not in rec[0]:
        raise ValueError("Missing exact source path")
    head,name=rec[0].split(b"\t",1)
    mode,typ,oid=head.split()
    if mode!=b"100644" or typ!=b"blob" or name.decode()!=path:
        raise ValueError("Unexpected git source mode/path")
    return git(root,"cat-file","blob",oid.decode())

def current_blob(root,rev,path):
    data=blob(root,rev,path)
    physical=root/path
    if (not physical.is_file() or physical.is_symlink() or
            physical.resolve()!=physical.absolute() or physical.read_bytes()!=data):
        raise ValueError("Current checkout does not match approved Git blob")
    return data

def rows(doc):return doc["status"]["main_results"]

def reconstruct(root, groups, catalogue, replay, old_policy, current_policy,
                authorize_history, authorize_transition):
    """Return (delta, exact fresh group, source files, graph, roots) or None.

    Policy tuples are approved semantic identities, bound by external
    authority to historical/current exact implementation bytes and pin.
    authorize_history must validate origin and actual old context. This
    function does not itself authenticate Actions API history or grant
    trust to a changed policy. Callers must verify current approval before
    importing any code. A detected mismatch means the full existing audit.
    """
    try:
        root=Path(root).resolve()
        if root!=catalogue.ROOT or git(root,"status","--porcelain","-z","--untracked-files=all"):
            return None
        rev=git(root,"rev-parse","HEAD").decode().strip()
        if git(root,"rev-parse",OLD_TREE+"^{tree}").decode().strip()!=OLD_TREE:
            return None
        current_tree=git(root,"rev-parse",rev+"^{tree}").decode().strip()
        if not authorize_transition(OLD_TREE,rev,current_tree,old_policy,current_policy):
            return None
        changed=git(root,"diff","--name-status","-z","--no-renames",OLD_TREE,rev,"--","lean/").decode().split("\0")
        if changed[-1]!="" or len(changed[:-1])%2: return None
        pairs=list(zip(changed[0:-1:2],changed[1:-1:2]))
        expected={("M",CATALOG),("M",SUMS),*(("A",PREFIX+m+".lean") for m in NEW)}
        if len(pairs)!=len(expected) or set(pairs)!=expected:return None

        # Actual complete old/current YAML and active checksum files.
        old_doc=yaml.safe_load(blob(root,OLD_TREE,CATALOG))
        new_doc=yaml.safe_load(current_blob(root,rev,CATALOG))
        old_rows,new_rows=rows(old_doc),rows(new_doc)
        if new_rows[:len(old_rows)]!=old_rows:return None
        added_rows=new_rows[len(old_rows):]
        if len(added_rows)!=5 or {r["declaration"] for r in added_rows}!=NAMES:return None
        if any(r["file"]!=PREFIX.removeprefix("lean/")+"OPL144M9Orbit.lean" or
               set(r["axioms"])!={"Classical.choice","propext"} or r["sorry_count"]!=0
               for r in added_rows):return None
        new_doc["status"]["main_results"]=old_rows
        if old_doc!=new_doc:return None
        sum0=blob(root,OLD_TREE,SUMS)
        sum1=current_blob(root,rev,SUMS)
        if not sum1.startswith(sum0):return None
        appended=sum1[len(sum0):].decode().splitlines()
        if len(appended)!=2 or any(not line.strip() for line in appended):return None
        if {tuple(line.split()) for line in appended}!={(h,m+".lean") for m,h in NEW.items()}:
            return None
        # Old sources physically identical to historical Git blobs.
        # New sources exact previously accepted bytes, not arbitrary additions.
        g=groups[GROUP]
        if len(g.files)!=18 or len(g.results)!=72 or g.copies:return None
        if GROUP in catalogue.FOREIGN:return None
        for m,path in g.files.items():
            relative=path.relative_to(root).as_posix()
            if m in NEW:
                if relative!=PREFIX+m+".lean":return None
                if sha256(current_blob(root,rev,relative)).hexdigest()!=NEW[m]:return None
            elif current_blob(root,rev,relative)!=blob(root,OLD_TREE,relative):return None
        # Recreate the old owner map from actual immutable old catalogue rows,
        # not the same unbound current context twice.
        old_files={m:p for m,p in g.files.items() if m not in NEW}
        old_results={n:a for n,a in g.results.items() if n not in NAMES}
        old_owners={n:m for n,m in g.owners.items() if n not in NAMES}
        if len(old_files)!=16 or len(old_results)!=67:return None
        before_group=replace(g,files=old_files,results=old_results,owners=old_owners)
        before_groups=dict(groups,**{GROUP:before_group})
        before=native_context(before_groups,old_rows,old_policy,catalogue,replay)
        after=native_context(groups,new_rows,current_policy,catalogue,replay)
        # The callback authenticates the historical acceptance of this exact
        # reconstructed old scope/context. No assertion that current old
        # olean objects or elaborated types were physically recovered.
        delta=classify_append_only(before,before,after,HISTORICAL,authorize_history)
        if delta is None:return None
        if set(delta.new_modules)!=set(NEW) or set(delta.build_closure)!={"OPL144Code",*NEW}:
            return None
        fresh=replace(g,files={m:g.files[m] for m in delta.build_closure},
                      results={n:g.results[n] for n in NAMES},
                      owners={n:g.owners[n] for n in NAMES})
        files=dict(fresh.files)
        graph,roots=replay.dependencies(files,None,header=replay.native_imports,
                         groups=groups,group=GROUP,origins=dict.fromkeys(files,GROUP))
        if roots or set(files)!=set(delta.build_closure):return None
        return delta,fresh,files,graph,roots
    except (OSError,ValueError,KeyError,TypeError,subprocess.SubprocessError,yaml.YAMLError):
        return None

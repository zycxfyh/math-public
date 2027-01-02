"""Append-only publication request classifier; no checker, scheduler or cache registry.

The historic authority callback must be supplied by an independently approved
native consumer. It must authenticate the exact originating scope, reads and
context; a JSON flag or a cache hit is not authority. No production entry here.
"""
from dataclasses import dataclass
import json

GROUP = "opl144-native-finite-bit-code-certificates"
# Exact known historical run/checkout. No assertion about unspecified API fields.
HISTORICAL = (
    53053132182, 164280115229,
    "a791b6ac9afc2ed360325c31b8a2c1c4a31a3f1b",
    "63ff772f61d583689deab0ef6e6dfbf31627419d",
)

def canonical(row):
    return json.dumps(row,sort_keys=True,separators=(",",":"),allow_nan=False).encode()

@dataclass(frozen=True)
class ModuleObservation:
    # Source identity and bytes are actual observations, not inferred from a hash.
    identity: tuple
    source: bytes
    parents: tuple[str, ...]

@dataclass(frozen=True)
class ResultRow:
    name: str
    owner: str
    row: bytes

@dataclass(frozen=True)
class PublicationContext:
    group: str
    # Exact approved compile/semantic verification input identity. A separate
    # reviewed migration may establish compatibility; this code never assumes it.
    semantic_policy: tuple
    modules: tuple[tuple[str, ModuleObservation], ...]
    external_roots: tuple[str, ...]
    rows: tuple[ResultRow, ...]

@dataclass(frozen=True)
class Delta:
    # Historical rows are NOT newly accepted or current object receipts.
    inherited: tuple[ResultRow, ...]
    fresh: tuple[ResultRow, ...]
    new_modules: tuple[str, ...]
    build_closure: tuple[str, ...]

def valid_context(c, group=GROUP):
    if c.group!=group or not c.semantic_policy: return False
    mods=dict(c.modules)
    if len(mods)!=len(c.modules) or not mods:return False
    if any(not x.identity or not isinstance(x.source,bytes)
            or len(set(x.parents))!=len(x.parents)
            or not set(x.parents)<=set(mods) for x in mods.values()):return False
    if len(set(r.name for r in c.rows))!=len(c.rows):return False
    if any(r.owner not in mods for r in c.rows):return False
    from graphlib import TopologicalSorter, CycleError
    try:tuple(TopologicalSorter({m:x.parents for m,x in mods.items()}).static_order())
    except CycleError:return False
    return bool(c.rows)

def classify_append_only(history, before, after, origin, authorized, *,
                         group=GROUP, historical=HISTORICAL, new_roots=frozenset()):
    """Return exact fresh request / inherited historical scopes, or None (full fallback).

    'before' is reconstructed in old owner namespace from actual immutable
    source bytes with native headers. 'after' is the actual current namespace.
    'history' is that exact originating accepted historical context; authorized
    consumes both context and origin with independent official provenance.
    """
    if not all(valid_context(c,group) for c in (history,before,after)):return None
    if origin!=historical or history!=before:return None
    if not authorized(history,origin):return None
    if before.semantic_policy!=after.semantic_policy:return None
    old,new=dict(before.modules),dict(after.modules)
    # Full old row roster must remain exactly unchanged as a prefix.
    if after.rows[:len(before.rows)]!=before.rows:return None
    fresh=after.rows[len(before.rows):]
    added=set(new)-set(old)
    if not fresh or not added:return None
    if any(m not in new or new[m]!=obs for m,obs in old.items()):return None
    # Default original OPL144 phase permits no new roots. An independently
    # approved same-owner policy may bind an exact set of new pinned roots;
    # no old root removal is permitted.
    if not new_roots:
        if before.external_roots!=after.external_roots:return None
    else:
        if len(set(before.external_roots))!=len(before.external_roots) or len(set(after.external_roots))!=len(after.external_roots):
            return None
        old_roots,new_root_set=set(before.external_roots),set(after.external_roots)
        if not old_roots<=new_root_set or new_root_set-old_roots!=set(new_roots):return None
    if any(r.owner not in added for r in fresh):return None
    closure=set(added);todo=list(added)
    while todo:
        for dep in new[todo.pop()].parents:
            if dep not in closure: closure.add(dep);todo.append(dep)
    return Delta(before.rows,fresh,tuple(sorted(added)),tuple(sorted(closure)))

def native_context(groups, rows, semantic_policy, catalogue, replay):
    """Thin adapter reusing the existing exact native header/owner resolver.

    The caller must first bind actual immutable base/current source bytes to
    these groups and the semantic policy. This narrow OPL144 phase has no
    upstream checkout, vendored roots or special compile flags.
    """
    g=groups[GROUP]
    if g.copies:raise ValueError("Unexpected copied source scope")
    catalogue.validate_foreign(groups)
    files=dict(g.files)
    # Local owner namespace must not shadow pinned package modules.
    if any(m.split(".")[0] in catalogue.RESERVED_PREFIXES for m in files):
        raise ValueError("Local module shadows a pinned package prefix")
    graph,roots=replay.dependencies(files,None,header=replay.native_imports,
                                    groups=groups,group=GROUP,
                                    origins=dict.fromkeys(files,GROUP))
    ids=replay.source_identities(files,None,GROUP)
    if set(files)!=set(g.files) or set(files)!=set(graph) or set(ids)!=set(graph):
        raise ValueError("Incomplete actual native graph")
    observations=tuple((m,ModuleObservation(tuple(ids[m]),files[m].read_bytes(),tuple(graph[m])))
                       for m in sorted(graph))
    result=[]
    for row in rows:
        filename=row["file"]
        path=catalogue.LEAN/filename
        if not path.is_file() or path.is_symlink() or path.resolve()!=path.absolute():
            raise ValueError("Unqualified row source")
        if catalogue.tree(path)!=GROUP:continue
        name=row["declaration"]
        owner=g.owners[name]
        if g.files[owner]!=path or set(row["axioms"])!=g.results[name] or row["sorry_count"]!=0:
            raise ValueError("Actual owner/axiom row drift")
        result.append(ResultRow(name,owner,canonical(row)))
    if {r.name for r in result}!=set(g.results):
        raise ValueError("Incomplete actual row roster")
    ctx=PublicationContext(GROUP,semantic_policy,observations,tuple(sorted(roots)),tuple(result))
    if not valid_context(ctx):raise ValueError("Invalid publication context")
    return ctx

"""Select replay jobs. This entry runs in the separate Python-only plan job."""
from collections import Counter
from pathlib import Path, PurePosixPath
import json
import os
import re
import subprocess
import yaml
import catalog as inventory
from catalog import NCI3, NCI4, catalog


CATALOGUE = "lean/formalization.yaml"
CATALOG=CATALOGUE
GUIDE="lean/README.md"
NEW_GROUP_MARKERS={"PIN.txt","lean-toolchain","SOURCE-SHA256SUMS.txt"}


NAV={"README.md","README.zh-CN.md","CONTENTS.md","atlas/families.toml"}

def safe_path(path):
    if not isinstance(path,str) or "\\" in path or "\0" in path:return False
    p=PurePosixPath(path)
    return (not p.is_absolute() and len(p.parts)>0 and p.as_posix()==path
            and all(x not in (".","..") for x in p.parts))

def strict_yaml(raw):
    class StrictLoader(yaml.SafeLoader): pass
    def strict_mapping(loader,node):
        result={}
        for key_node,value_node in node.value:
            key=loader.construct_object(key_node)
            if key in result:raise ValueError("duplicate catalogue key")
            result[key]=loader.construct_object(value_node)
        return result
    StrictLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG,strict_mapping)
    return yaml.load(raw,Loader=StrictLoader)

NOTICE="NOTICE.md"
ATTRIBUTION="## Attribution notice"

def attribution_paragraph(path):
    # One explicit final README section and one plain Markdown paragraph.
    # No arbitrary root extra paragraph, hidden newline or inherited group.
    if not path.is_file() or path.is_symlink() or path.resolve()!=path.absolute():
        raise ValueError("unqualified attribution README")
    text=path.read_bytes().decode("utf8")
    lines=text.split("\n")
    if lines.count(ATTRIBUTION)!=1:
        raise ValueError("missing or duplicate attribution section")
    tail=lines[lines.index(ATTRIBUTION)+1:]
    if len(tail)!=3 or tail[0]!="" or tail[2]!="" or not tail[1].strip() or tail[1]!=tail[1].strip():
        raise ValueError("attribution must be exactly one final paragraph")
    body=tail[1]
    if any(ord(c)<32 or ord(c)==127 for c in body):
        raise ValueError("unsupported attribution control")
    return body

def notice_append_matches(pair, roots, changes, inventory):
    """Root byte-exact prefix plus deterministic new-owner README suffix."""
    if changes.get(NOTICE)!="M" or pair is None or not roots:return False
    old,new=pair
    if not isinstance(old,bytes) or not isinstance(new,bytes) or not old.endswith(b"\n"):
        return False
    path=inventory.ROOT/NOTICE
    if (not path.is_file() or path.is_symlink() or path.resolve()!=path.absolute()
            or path.read_bytes()!=new):return False
    try:
        pieces=[]
        for owner in sorted(roots):
            rel=f"lean/{owner}/README.md"
            if changes.get(rel)!="A":return False
            para=attribution_paragraph(inventory.ROOT/rel)
            pieces.append(f"- [{owner}](lean/{owner}/): {para}\n".encode("utf8"))
        return new==old+b"".join(pieces)
    except (OSError,UnicodeError,ValueError):
        return False

def read_notice_pair(base,inventory):
    # Verify both Git blobs and regular mode from actual approved checkout.
    import subprocess
    def git(*args):return subprocess.check_output(["git",*args],cwd=inventory.ROOT)
    try:
        for rev in (base,"HEAD"):
            record=git("ls-tree","-z",rev,"--",NOTICE).split(b"\0")
            if len(record)!=2 or record[1] or b"\t" not in record[0]:return None
            hdr,path=record[0].split(b"\t",1)
            mode,typ,oid=hdr.split()
            if mode!=b"100644" or typ!=b"blob" or path!=b"NOTICE.md":return None
        old=git("show",f"{base}:{NOTICE}")
        new=git("show",f"HEAD:{NOTICE}")
        physical=inventory.ROOT/NOTICE
        if (not physical.is_file() or physical.is_symlink()
                or physical.resolve()!=physical.absolute() or physical.read_bytes()!=new):return None
        return old,new
    except (OSError,ValueError,subprocess.SubprocessError):
        return None


def exact_changed_head_paths(statuses,groups,inventory):
    """Bind every candidate changed proof/metadata file to actual HEAD bytes.

    This is a planning-time guard, not cryptographic proof identity. Old scope
    must be in the clean checked-out Git tree too; reject untracked/ignored
    worktree contents rather than silently admit new source/owner boundaries.
    """
    import subprocess
    def git(*args,input=None):
        return subprocess.check_output(["git",*args],cwd=inventory.ROOT,input=input)
    try:
        if git("status","--porcelain","-z","--untracked-files=all","--ignored"):
            return set()
        # Obtain exact regular HEAD objects in one tree query. Include both
        # proof tree and only the explicitly accepted navigation/NOTICE files.
        records=git("ls-tree","-r","-z","HEAD","--","lean/",NOTICE,*sorted(NAV)).split(b"\0")
        if records[-1]!="".encode():return set()
        blobs={}
        for rec in records[:-1]:
            hdr,rawpath=rec.split(b"\t",1)
            mode,typ,oid=hdr.split()
            path=rawpath.decode("utf8")
            if path in blobs:return set()
            if mode==b"100644" and typ==b"blob":
                blobs[path]=oid
        # No physical source/copy from any owner may enter through an
        # untracked or special-file path in the current catalogue.
        for group in groups.values():
            for path in [*group.files.values(),*group.copies]:
                rel=path.relative_to(inventory.ROOT).as_posix()
                if rel not in blobs:return set()
        required=[p for _,p in statuses if p.startswith("lean/") or p==NOTICE or p in NAV]
        if len(required)!=len(set(required)) or not required or not set(required)<=set(blobs):
            return set()
        # Git blob contents, not a hash-only approximation. Batch avoids
        # N process startups and path argument limits for 184 new Lean files.
        oids=[blobs[p] for p in required]
        data=git("cat-file","--batch",input=b"".join(x+b"\n" for x in oids))
        pos=0
        for rel,oid in zip(required,oids):
            end=data.find(b"\n",pos)
            if end<0:return set()
            hdr=data[pos:end].split()
            if len(hdr)!=3 or hdr[:2]!=[oid,b"blob"]:return set()
            size=int(hdr[2]);start=end+1;stop=start+size
            if size<0 or stop>=len(data) or data[stop:stop+1]!=b"\n":return set()
            path=inventory.ROOT/rel
            if (not path.is_file() or path.is_symlink() or path.resolve()!=path.absolute()
                    or path.read_bytes()!=data[start:stop]):return set()
            pos=stop+1
        if pos!=len(data):return set()
        return set(required)
    except (OSError,ValueError,TypeError,KeyError,UnicodeError,subprocess.SubprocessError):
        return set()


def qualify_additive_roots(groups, statuses, old_paths, before, after, inventory, notice_pair=None):
    """Return exact newly isolated top-level owners, else empty (old rule).

    statuses: exact NUL Git name-status --no-renames diff records (status,path).
    old_paths: exact old tree tracked paths from git ls-tree -r -z.
    before/after: strict complete catalogue documents from immutable base/head.
    inventory: unchanged production catalog/tree/resolver; groups already
    complete current catalog and global foreign validation.
    """
    try:
        changes=dict((path,status) for status,path in statuses)
        if len(changes)!=len(statuses) or not all(safe_path(p) for p in changes):return set()
        if any(s not in {"A","M"} for s in changes.values()):return set()
        if changes.get(CATALOG)!="M":return set()
        # No policy, shared dependencies, or unknown non-Lean path exceptions.
        if any(not p.startswith("lean/") and p not in NAV and p!=NOTICE for p in changes):return set()
        if exact_changed_head_paths(statuses,groups,inventory)!=set(changes):return set()
        old_roots={PurePosixPath(p).parts[1] for p in old_paths
                   if p.startswith("lean/") and len(PurePosixPath(p).parts)>1}
        lean_adds=[p for p in changes if p.startswith("lean/") and p not in {CATALOG,GUIDE}]
        if not lean_adds:return set()
        roots=set()
        for p in lean_adds:
            parts=PurePosixPath(p).parts
            if len(parts)<3 or changes[p]!="A":return set()
            owner=parts[1]
            if owner in old_roots or owner not in groups or "/" in owner:return set()
            path=inventory.ROOT/p
            if (not path.is_file() or path.is_symlink() or
                    path.resolve()!=path.absolute() or inventory.tree(path)!=owner):return set()
            roots.add(owner)
        if roots & {inventory.NCI3,inventory.NCI4}:return set()
        if NOTICE in changes and not notice_append_matches(notice_pair,roots,changes,inventory):return set()
        # New owners must be completely isolated in the unchanged authoritative
        # resolver. No old observer can resolve into a newly added namespace
        # absent a registered edge; NCI legacy pair is separately excluded.
        for consumer,producers in inventory.FOREIGN.items():
            if consumer in roots or roots.intersection(producers):return set()

        # Exact previous catalogue rows unchanged as an ordered prefix; every
        # new row belongs to one and only one genuinely new owner.
        old_rows=before["status"]["main_results"]
        new_rows=after["status"]["main_results"]
        if new_rows[:len(old_rows)]!=old_rows:return set()
        extra=new_rows[len(old_rows):]
        if not extra:return set()
        # No other catalogue metadata changes in the initial strict phase.
        from copy import deepcopy
        reduced=deepcopy(after)
        reduced["status"]["main_results"]=old_rows
        # Formalization v0.4 top-level scholarly citations are not consumed
        # by the proof catalogue (only status.main_results is). Preserve
        # every historical citation unchanged, allow only list append.
        if "sources" in before:
            old_sources=before["sources"]
            new_sources=after["sources"]
            if not isinstance(old_sources,list) or not isinstance(new_sources,list):return set()
            if new_sources[:len(old_sources)]!=old_sources:return set()
            extra_sources=new_sources[len(old_sources):]
            if any(not isinstance(x,dict) or not all(isinstance(x.get(k),str)
                   and x[k] for k in ("id","title","location")) for x in extra_sources):
                return set()
            reduced["sources"]=old_sources
        if reduced!=before:return set()
        seen={r:set() for r in roots}
        for row in extra:
            f=row["file"]
            p=inventory.LEAN/f
            if not p.is_file() or p.is_symlink() or p.resolve()!=p.absolute():return set()
            owner=inventory.tree(p)
            if owner not in roots:return set()
            g=groups[owner];name=row["declaration"]
            if (name in seen[owner] or g.files[g.owners[name]]!=p or
                    set(row["axioms"])!=g.results[name] or row["sorry_count"]!=0):
                return set()
            seen[owner].add(name)
        if any(not seen[r] or seen[r]!=set(groups[r].results) for r in roots):return set()
        # All current source files/copies of each new owner must be part of
        # this real A-only diff, rather than inherited, untracked or external.
        for r in roots:
            group=groups[r]
            if any(m.split(".")[0] in inventory.RESERVED_PREFIXES for m in group.files):return set()
            for path in [*group.files.values(),*group.copies]:
                p=path.relative_to(inventory.ROOT).as_posix()
                if changes.get(p)!="A":return set()
        if GUIDE in changes:
            p=inventory.ROOT/GUIDE
            if changes[GUIDE]!="M" or not p.is_file() or p.is_symlink():return set()
        return roots
    except (KeyError,TypeError,ValueError,OSError,AttributeError):
        return set()


def result_delta(groups, before, after):
    """Compare multisets of complete rows. Moves affect both owners."""
    def rows(doc):
        return Counter((row["file"], json.dumps(row, sort_keys=True))
                       for row in doc["status"]["main_results"])

    try:
        old, new = rows(before), rows(after)
        changed = (old - new) + (new - old)
        result = set()
        for filename, _ in changed:
            path = inventory.LEAN / filename
            if not path.is_file() or not path.resolve().is_relative_to(inventory.LEAN):
                return set(groups)
            name = inventory.tree(path)
            if name not in groups:
                return set(groups)
            result.add(name)
        return result
    except (KeyError, TypeError, ValueError, OSError):
        return set(groups)


def qualify_existing_pin_migrations(groups, statuses, base, inventory):
    """Existing standalone owner -> exact canonical pin; no topology or roster change.

    The normal replay still recompiles and checks every affected owner under its
    new pin. Mixed or unknown changes retain the conservative existing rule.
    """
    from toolchain import PINS, version
    def git(*args):return subprocess.check_output(["git",*args],cwd=inventory.ROOT)
    try:
        changes=dict((p,s) for s,p in statuses)
        if (not changes or len(changes)!=len(statuses)
                or any(s!="M" or not safe_path(p) for p,s in changes.items())):return set()
        if exact_changed_head_paths(statuses,groups,inventory)!=set(changes):return set()
        canonical="4.38.0-rc2"
        def pin_bytes(v):
            _,compiler,mathlib=PINS[v]
            return f"Lean v{v} {compiler}\nMathlib {mathlib}\n".encode("utf8")
        old_pins={pin_bytes(v) for v in PINS if v!=canonical}
        roots=set()
        for p in changes:
            parts=PurePosixPath(p).parts
            if len(parts)==3 and parts[0]=="lean" and parts[2]=="PIN.txt":
                owner=parts[1]
                if (owner not in groups or owner in {inventory.NCI3,inventory.NCI4,inventory.HUGHES}
                        or any(x.startswith(owner+"/") for x in groups)
                        or (inventory.LEAN/owner/"lean-toolchain").exists()
                        or (inventory.LEAN/owner/"lakefile.toml").exists()
                        or (inventory.LEAN/owner/"lakefile.lean").exists()):return set()
                old=git("show",f"{base}:{p}")
                if (old not in old_pins or (inventory.ROOT/p).read_bytes()!=pin_bytes(canonical)
                        or version(owner)!=canonical):return set()
                roots.add(owner)
        if not roots:return set()
        def entries(raw,p):
            out=set()
            for line in raw.decode("utf-8-sig").splitlines():
                if not line.strip():continue
                h,name=line.split(maxsplit=1)
                name=name.lstrip("*")
                if (not re.fullmatch(r"[0-9a-f]{64}",h) or not safe_path(name)
                        or name in out):raise ValueError("manifest")
                out.add(name)
            if not out:raise ValueError("empty manifest")
            return out
        # Every changed path was already a normal tracked blob in the old tree.
        # No file addition/deletion/rename, owner-boundary or catalogue change.
        old_blobs={}
        for rec in git("ls-tree","-r","-z",base,"--","lean/").split(b"\0")[:-1]:
            hdr,rawpath=rec.split(b"\t",1);mode,typ,oid=hdr.split()
            if mode==b"100644" and typ==b"blob":old_blobs[rawpath.decode("utf8")]=oid
        if not set(changes)<=old_blobs.keys():return set()
        for p in changes:
            parts=PurePosixPath(p).parts
            if len(parts)<3 or parts[0]!="lean" or parts[1] not in roots:return set()
            owner=parts[1];file=inventory.ROOT/p
            if inventory.tree(file)!=owner:return set()
            if p==f"lean/{owner}/PIN.txt":continue
            g=groups[owner]
            if file in g.files.values():continue
            if inventory.is_manifest(file.name):
                old_entries=entries(git("show",f"{base}:{p}"),p)
                new_entries=entries(file.read_bytes(),p)
                if old_entries!=new_entries:return set()
                for name in new_entries:
                    target=file.parent/name
                    if (not target.is_relative_to(inventory.LEAN/owner)
                            or inventory.tree(target)!=owner
                            or target.relative_to(inventory.ROOT).as_posix() not in old_blobs):return set()
                continue
            return set()
        return roots
    except (OSError,ValueError,KeyError,TypeError,AttributeError,UnicodeError,subprocess.SubprocessError):
        return set()


def qualified_readme_checksum_pair(base, readme, manifest, inventory):
    """Narrow flat-owner contract: one complete manifest, one historical receipt.

    Accept only an exact README checksum substitution, not a new source,
    evidence binding or proof identity. All other owner blobs are unchanged.
    """
    from hashlib import sha256

    owner = PurePosixPath(readme).parent.as_posix()

    def git(*args):
        return subprocess.check_output(["git", *args], cwd=inventory.ROOT)

    def snapshot(rev):
        raw = git("ls-tree", "-r", "-z", rev, "--", owner).split(b"\0")
        if raw[-1] != b"":
            raise ValueError("Malformed owner tree")
        blobs = {}
        for rec in raw[:-1]:
            hdr, rel = rec.split(b"\t", 1)
            mode, kind, oid = hdr.split()
            path = PurePosixPath(rel.decode("utf8"))
            if (mode != b"100644" or kind != b"blob" or
                    path.parent.as_posix() != owner or path.name in blobs):
                raise ValueError("Non-regular or non-flat owner")
            blobs[path.name] = oid.decode("ascii")
        return blobs, git("rev-parse", f"{rev}:{owner}").decode("ascii").strip()

    old, old_tree = snapshot(base)
    new, new_tree = snapshot("HEAD")
    allowed = {"README.md", "SHA256SUMS"}
    if (set(old) != set(new) or not allowed <= old.keys() or
            {name for name in old if old[name] != new[name]} != allowed or
            {name for name in old if inventory.is_manifest(name)} != {"SHA256SUMS"}):
        return False

    old_doc = git("cat-file", "blob", old["README.md"])
    old_sums = git("cat-file", "blob", old["SHA256SUMS"])
    new_doc = (inventory.ROOT / readme).read_bytes()
    new_sums = (inventory.ROOT / manifest).read_bytes()
    entries = {}
    for line in old_sums.splitlines(keepends=True):
        match = re.fullmatch(rb"([0-9a-f]{64})  ([^\r\n]+)\n", line)
        if not match:
            return False
        name = match[2].decode("utf8")
        if not safe_path(name) or PurePosixPath(name).parts != (name,) or name in entries:
            return False
        entries[name] = match[1]
    if set(entries) != set(old) - {"SHA256SUMS"}:
        return False
    before, after = map(lambda data: sha256(data).hexdigest().encode(), (old_doc, new_doc))
    if before == after or entries["README.md"] != before:
        return False
    if new_sums != old_sums.replace(before + b"  README.md\n", after + b"  README.md\n", 1):
        return False

    # The native replay inputs are the accepted sources, pin and declaration
    # catalogue, not explanatory prose. Nevertheless do not grant this
    # exception for an unknown receipt shape or a receipt bound to the actual
    # README, manifest or complete owner tree. A historical archive checksum
    # is not relabelled as current evidence.
    records = [name for name in old if name.endswith(".json")]
    if len(records) != 1 or not records[0].endswith("-PUBLIC-VERIFICATION.json"):
        return False
    record = records[0]
    raw = git("cat-file", "blob", old[record])
    if entries[record] != sha256(raw).hexdigest().encode():
        return False

    def unique_object(pairs):
        obj = {}
        for key, value in pairs:
            if key in obj:
                raise ValueError("Duplicate receipt key")
            obj[key] = value
        return obj

    def invalid_constant(value):
        raise ValueError("Invalid JSON constant")

    document = json.loads(raw, object_pairs_hook=unique_object, parse_constant=invalid_constant)
    if not isinstance(document, dict):
        return False
    receipt = json.dumps(document, ensure_ascii=False).casefold()
    bindings = {"readme.md", "sha256sums", old_tree, new_tree,
                *(old[name] for name in allowed), *(new[name] for name in allowed),
                *(sha256(data).hexdigest() for data in (old_doc, new_doc, old_sums, new_sums))}
    return not any(value.casefold() in receipt for value in bindings)


def qualify_existing_readmes(groups, statuses, base, inventory):
    """Existing regular owner README changes, including exact checksum updates.

    The plan still validates the complete catalogue, source manifests and
    foreign bindings before selection; Atlas checks documentation separately.
    Unknown, accompanying semantic or physical changes retain the old rule.
    """
    try:
        changes = dict((p, s) for s, p in statuses)
        if (not changes or len(changes) != len(statuses)
                or any(s != "M" or not safe_path(p) for p, s in changes.items())):
            return set()
        docs = set()
        manifests = set()
        for p in changes:
            if p == GUIDE or p in NAV:
                continue
            parts = PurePosixPath(p).parts
            if (len(parts) != 3 or parts[0] != "lean" or
                    parts[2] not in {"README.md", "SHA256SUMS"}
                    or parts[1] not in groups
                    or inventory.tree(inventory.ROOT / p) != parts[1]):
                return set()
            (docs if parts[2] == "README.md" else manifests).add(p)
        if not docs or exact_changed_head_paths(statuses, groups, inventory) != set(changes):
            return set()
        # Both changed files must have been ordinary tracked blobs at base.
        raw = subprocess.check_output(["git", "ls-tree", "-r", "-z", base, "--",
                                        *sorted(docs | manifests)], cwd=inventory.ROOT)
        records = raw.split(b"\0")
        if records[-1] != b"":
            return set()
        old = set()
        for rec in records[:-1]:
            hdr, rel = rec.split(b"\t", 1)
            mode, kind, oid = hdr.split()
            path = rel.decode("utf8")
            if mode != b"100644" or kind != b"blob" or path in old:
                return set()
            old.add(path)
        if old != docs | manifests:
            return set()
        for manifest in manifests:
            readme = str(PurePosixPath(manifest).with_name("README.md"))
            if readme not in docs or not qualified_readme_checksum_pair(base, readme, manifest, inventory):
                return set()
        return docs | manifests
    except (OSError, ValueError, TypeError, KeyError, UnicodeError, subprocess.SubprocessError):
        return set()


def qualify_planner_only(statuses, base, inventory):
    """Planning-only classification for an externally reviewed policy delta.

    This is not an independent policy authorization or a new kernel check.
    The workflow must still run its tests and current catalogue validation.
    A mixed, missing, or unqualified Git/physical input keeps the old rule.
    """
    try:
        changes = dict((p, s) for s, p in statuses)
        if (not changes or len(changes) != len(statuses)
                or changes.get("ci/plan.py") != "M"):
            return False
        for path, status in changes.items():
            if not safe_path(path) or status not in {"A", "M"}:
                return False
            if path != "ci/plan.py" and not re.fullmatch(r"ci/test_[A-Za-z0-9_]+\.py", path):
                return False
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=inventory.ROOT)
        # Confirm the supplied path list against the actual complete Git delta.
        actual = git("diff", "--name-status", "-z", "--no-renames", base, "HEAD").decode("utf8").split("\0")
        if actual[-1] != "" or list(zip(actual[0:-1:2], actual[1:-1:2])) != statuses or len(actual[:-1]) != 2*len(statuses):
            return False
        if git("status", "--porcelain", "-z", "--untracked-files=all", "--ignored"):
            return False
        def blobs(rev):
            records = git("ls-tree", "-r", "-z", rev, "--", *sorted(changes)).split(b"\0")
            if records[-1] != b"":
                raise ValueError("malformed Git tree")
            out = {}
            for rec in records[:-1]:
                hdr, rel = rec.split(b"\t", 1)
                mode, kind, oid = hdr.split()
                name = rel.decode("utf8")
                if mode != b"100644" or kind != b"blob" or name in out:
                    raise ValueError("policy path not a regular blob")
                out[name] = oid.decode("ascii")
            return out
        old, head = blobs(base), blobs("HEAD")
        if set(old) != {p for p, status in changes.items() if status == "M"} or set(head) != set(changes):
            return False
        for p, oid in head.items():
            if old.get(p) == oid:
                return False
            path = inventory.ROOT / p
            if (not path.is_file() or path.is_symlink() or path.resolve() != path.absolute()
                    or path.read_bytes() != git("cat-file", "blob", oid)):
                return False
        return True
    except (OSError, ValueError, TypeError, KeyError, UnicodeError, subprocess.SubprocessError):
        return False


def qualify_retired_owners(groups, statuses, base, inventory):
    """Pure retirement of complete, existing flat standalone proof owners.

    Retain exactly a regular README linking the immutable old source tree.
    No surviving source, catalogue row, pin, receipt, dependency or policy
    may change. This is a planning classification, not a fresh proof check.
    """
    try:
        changes = dict((p, s) for s, p in statuses)
        if (not changes or len(changes) != len(statuses)
                or changes.get(CATALOGUE) != "M"
                or any(s not in {"D", "M"} or not safe_path(p)
                       for p, s in changes.items())):
            return set()
        nav = NAV | {GUIDE, "preprints/README.md"}
        owner_paths = {}
        for p, s in changes.items():
            if p == CATALOGUE or p in nav:
                if s != "M":
                    return set()
                continue
            parts = PurePosixPath(p).parts
            if len(parts) != 3 or parts[0] != "lean":
                return set()
            owner = parts[1]
            if (not re.fullmatch(r"[a-z0-9][a-z0-9-]*", owner)
                    or owner in {inventory.NCI3, inventory.NCI4, inventory.HUGHES,
                                 inventory.WANG, inventory.HALF_CODE}
                    or any(g == owner or g.startswith(owner + "/") for g in groups)
                    or (parts[2] == "README.md") != (s == "M")):
                return set()
            owner_paths.setdefault(owner, set()).add(p)
        roots = set(owner_paths)
        if not roots:
            return set()
        if any(consumer in roots or roots.intersection(producers)
               for consumer, producers in inventory.FOREIGN.items()):
            return set()
        def git(*args):
            return subprocess.check_output(["git", *args], cwd=inventory.ROOT)
        actual = git("diff", "--name-status", "-z", "--no-renames", base, "HEAD").decode("utf8").split("\0")
        if (actual[-1] != "" or len(actual[:-1]) != 2 * len(statuses)
                or list(zip(actual[0:-1:2], actual[1:-1:2])) != statuses):
            return set()
        # Bind every old and surviving path to exact normal Git blobs and
        # require the whole retired owner subtree, not just its .lean files.
        scopes = [f"lean/{r}/" for r in sorted(roots)]
        scopes += sorted(p for p in changes if p == CATALOGUE or p in nav)
        def blobs(rev):
            records = git("ls-tree", "-r", "-z", rev, "--", *scopes).split(b"\0")
            if records[-1] != b"":
                raise ValueError("retirement tree")
            result = {}
            for rec in records[:-1]:
                hdr, rel = rec.split(b"\t", 1)
                mode, kind, oid = hdr.split()
                name = rel.decode("utf8")
                if (mode != b"100644" or kind != b"blob"
                        or name in result or not safe_path(name)):
                    raise ValueError("retirement blob")
                result[name] = oid.decode("ascii")
            return result
        old, head = blobs(base), blobs("HEAD")
        remaining_paths = {p for p, s in changes.items() if s == "M"}
        if set(old) != set(changes) or set(head) != remaining_paths:
            return set()
        for owner in roots:
            prefix = f"lean/{owner}/"
            known = owner_paths[owner]
            readme = prefix + "README.md"
            if (not {readme, prefix + "PIN.txt", prefix + "SHA256SUMS"} <= known
                    or not any(p.endswith(".lean") for p in known)
                    or any(p in known for p in (prefix + "lean-toolchain",
                                               prefix + "lakefile.toml",
                                               prefix + "lakefile.lean"))
                    or set(p for p in head if p.startswith(prefix)) != {readme}):
                return set()
            archived = f"https://github.com/zycxfyh/math-public/tree/{base}/lean/{owner}".encode()
            if archived not in git("cat-file", "blob", head[readme]):
                return set()
        # Current helper binds exact HEAD bytes and all current proof sources.
        # The extra generated preprint guide, if changed, is bound below too.
        checked = [(s, p) for s, p in statuses
                   if s == "M" and p != "preprints/README.md"]
        if exact_changed_head_paths(checked, groups, inventory) != {p for _, p in checked}:
            return set()
        for p, oid in head.items():
            path = inventory.ROOT / p
            if (old[p] == oid or not path.is_file() or path.is_symlink()
                    or path.resolve() != path.absolute()
                    or path.read_bytes() != git("cat-file", "blob", oid)):
                return set()
        for p, s in changes.items():
            if s == "D" and ((inventory.ROOT / p).exists() or (inventory.ROOT / p).is_symlink()):
                return set()
        before = strict_yaml(git("cat-file", "blob", old[CATALOGUE]))
        after = strict_yaml((inventory.ROOT / CATALOGUE).read_bytes())
        previous = before["status"]["main_results"]
        if not isinstance(previous, list):
            return set()
        removed = {r: set() for r in roots}
        retained = []
        for row in previous:
            file, name = row["file"], row["declaration"]
            if not isinstance(file, str) or not isinstance(name, str) or not safe_path(file):
                return set()
            owner = PurePosixPath(file).parts[0]
            if owner not in roots:
                retained.append(row)
                continue
            if (f"lean/{file}" not in owner_paths[owner]
                    or not file.endswith(".lean") or name in removed[owner]):
                return set()
            removed[owner].add(name)
        if any(not names for names in removed.values()):
            return set()
        from copy import deepcopy
        expected = deepcopy(before)
        expected["status"]["main_results"] = retained
        return roots if after == expected else set()
    except (OSError, ValueError, TypeError, KeyError, AttributeError, UnicodeError,
            yaml.YAMLError, subprocess.SubprocessError):
        return set()


def select(groups, changed, catalogue_changes=None, qualified_new=(), qualified_migrations=(), qualified_docs=()):
    chosen = set()
    for path in changed:
        if path in qualified_docs:
            continue
        if path == CATALOGUE and catalogue_changes is not None:
            chosen.update(catalogue_changes)
            continue
        if path == "ci/README.md" or re.fullmatch(r"ci/test_\w+\.py", path):
            continue  # The plan still runs the complete test suite.
        if path.startswith("ci/") or path == ".github/workflows/lean.yml":
            return set(groups)
        if path == "lean/README.md":
            guide = inventory.ROOT / path
            if guide.is_file() and not guide.is_symlink():
                continue  # Generated navigation; Atlas independently checks it.
        if not path.startswith("lean/"):
            continue
        # Treat unknown, removed or shared files conservatively.
        if path.count("/") < 2:
            return set(groups)
        if Path(path).name in NEW_GROUP_MARKERS:
            if qualified_new or qualified_migrations:
                owner=inventory.tree(inventory.ROOT/path)
                if owner in set(qualified_new) | set(qualified_migrations):
                    chosen.add(owner)
                    continue
            return set(groups)  # An existing/unknown owner boundary may differ.
        name = inventory.tree(inventory.ROOT / path)
        if name not in groups:
            return set(groups)
        chosen.add(name)
    while True:
        affected = {consumer for consumer, producers in inventory.FOREIGN.items()
                    if consumer in groups and chosen.intersection(producers)}
        if NCI3 in chosen and NCI4 in groups:
            affected.add(NCI4)
        if affected <= chosen:
            return chosen
        chosen.update(affected)


def resolve_pr_base(root, env):
    """Use the actual immutable GitHub prospective-merge parent, not a stale
    pull_request.base.sha. The normal local planner fixture remains explicit.
    This validates planning provenance, not independent authorization.
    """
    hexsha = r"[0-9a-f]{40}"
    old_base = env.get("BASE_SHA", "")
    if not re.fullmatch(hexsha, old_base):
        raise ValueError("Missing PR base")
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=root)
    if env.get("GITHUB_ACTIONS") != "true":
        # Tests/local callers explicitly clear inherited Actions identity.
        identity = ("GITHUB_ACTIONS", "GITHUB_SHA", "GITHUB_EVENT_PATH", "GITHUB_REF",
                    "GITHUB_BASE_REF", "GITHUB_HEAD_REF", "GITHUB_REPOSITORY")
        if any(name in env for name in identity):
            raise ValueError("Partial GitHub Actions identity")
        return old_base

    expected_merge = env.get("GITHUB_SHA", "")
    event_path = env.get("GITHUB_EVENT_PATH", "")
    if not re.fullmatch(hexsha, expected_merge) or not event_path:
        raise ValueError("Missing immutable GitHub PR context")
    try:
        event = json.loads(Path(event_path).read_bytes())
        pr = event["pull_request"]
        number = event["number"]
        event_base = pr["base"]["sha"]
        event_head = pr["head"]["sha"]
        base_ref = pr["base"]["ref"]
        base_repo = pr["base"]["repo"]["full_name"]
        head_ref = pr["head"]["ref"]
        head_repo = pr["head"]["repo"]["full_name"]
        if (type(number) is not int or number <= 0 or
                type(pr["number"]) is not int or pr["number"] != number or
                not all(isinstance(value, str) and value.strip() for value in
                        (base_ref, base_repo, head_ref, head_repo)) or
                env.get("GITHUB_REF") != f"refs/pull/{number}/merge" or
                env.get("GITHUB_BASE_REF") != base_ref or
                env.get("GITHUB_HEAD_REF") != head_ref or
                env.get("GITHUB_REPOSITORY", "").lower() != base_repo.lower() or
                event_base != old_base or
                not re.fullmatch(hexsha, event_head)):
            raise ValueError("Inconsistent GitHub PR context")
    except (OSError, KeyError, TypeError, AttributeError, UnicodeError,
            json.JSONDecodeError) as exc:
        raise ValueError("Malformed GitHub PR context") from exc

    if git("rev-parse", "--verify", "HEAD^{commit}").decode("ascii").strip() != expected_merge:
        raise ValueError("Checkout is not the immutable GitHub merge commit")
    headers = git("cat-file", "commit", expected_merge).split(b"\n\n", 1)[0]
    parents = [line[len(b"parent "):].decode("ascii") for line in headers.split(b"\n")
               if line.startswith(b"parent ")]
    if (len(parents) != 2 or parents[0] == parents[1] or
            not all(re.fullmatch(hexsha, p) for p in parents) or
            parents[1] != event_head):
        raise ValueError("Checkout is not the two-parent merge of the expected PR head")
    try:
        if any(git("cat-file", "-t", p).strip() != b"commit" for p in parents):
            raise ValueError("Actual merge parent is not a commit")
    except subprocess.CalledProcessError as exc:
        raise ValueError("Missing actual GitHub merge parent") from exc
    if parents[0] != old_base:
        print(f"Stale PR event base {old_base}; using immutable merge first parent {parents[0]}")
    return parents[0]


# One-shot, externally reviewed P036 policy transition. The existing
# planner-only rule admits this plan/test change independently. Its successor
# is intentionally an exact frozen four-file diff, not a general policy skip.
P036_TRANSITION_ANCHOR = '97eb3800a9baa4d6814e31df8c9a7f44926bf4f643efcabb9e489bc40f5f4948'
P036_TRANSITION_PLAN_FILES = frozenset({"ci/plan.py","ci/test_policy_transition_p036.py"})
P036_TRANSITION = {'ci/ordinary_publication.py': ('M',
                                ('100644', 'b88e2f288cd027f1878205efd0b37ca055ce8cd2dfb768e6fea0366894002f73'),
                                ('100644', '95ea375c207026507c9e0539a419cab093da76a0480b6dabb4bff99c05bd657a')),
 'ci/publication_append_only.py': ('M',
                                   ('100644', '999a4bf2c55826d325618be4cd18052a7416d9f273205d96df358f8168ec2aff'),
                                   ('100644', 'ac3b89c20a8525f5aabc40199f9efe4f7b8480c4011d70f5edbca82ec09080be')),
 'ci/publication_p036_append_only.py': ('A',
                                        None,
                                        ('100644', 'eb546fed86de307d57f876f6f5ec7d82a3eb43b247324edbee4718f240096765')),
 'ci/test_publication_p036_append_only.py': ('A',
                                             None,
                                             ('100644',
                                              '711eeabe7e73dc4c6cc0691269fae49c48f992438148d7203f411b61ab29cc3a'))}

def qualify_p036_policy_transition(statuses, base, inventory, env=None):
    """Consume only the preauthorized exact prospective policy diff.

    No proof sources, registry, compiler, checker or workflow changes.
    The transition cannot approve itself: its planner and tests must already
    be in the exact actual first parent and remain byte-identical. The
    external independent review/expected-head merge is still the authority;
    this repository's pull_request workflow executes the checked-out head.
    """
    from hashlib import sha256
    env = os.environ if env is None else env
    def git(*args):
        return subprocess.check_output(["git",*args],cwd=inventory.ROOT)
    def digest(data): return sha256(data).hexdigest()
    def roster(rev):
        raw=git("ls-tree","-r","-z",rev).split(b"\0")
        if raw[-1]!=b"":raise ValueError("tree termination")
        out={}
        for rec in raw[:-1]:
            hdr,name=rec.split(b"\t",1)
            mode,kind,oid=hdr.split(); path=name.decode("utf8")
            if path in out or not safe_path(path):raise ValueError("tree path")
            out[path]=(mode,kind,oid,rec)
        return out
    def entry(tree,path):
        rec=tree.get(path)
        if rec is None:return None
        mode,kind,oid,_=rec
        if mode!=b"100644" or kind!=b"blob":raise ValueError("not a regular transition blob")
        return (mode.decode(),digest(git("cat-file","blob",oid.decode())))
    try:
        if env.get("GITHUB_ACTIONS")!="true" or env.get("GITHUB_EVENT_NAME")!="pull_request":return False
        if env.get("GITHUB_REPOSITORY")!="zycxfyh/math-public" or env.get("GITHUB_REPOSITORY_ID")!="1515083157" or env.get("GITHUB_ACTOR_ID")!="235796628":return False
        if resolve_pr_base(inventory.ROOT,env)!=base:return False
        merge=env["GITHUB_SHA"]
        event=json.loads(Path(env["GITHUB_EVENT_PATH"]).read_bytes())
        pr=event["pull_request"];n=event["number"]
        if (type(n) is not int or n<=0 or type(pr["number"]) is not int or pr["number"]!=n
                or pr["user"]["id"]!=235796628 or event["repository"]["id"]!=1515083157
                or pr["base"]["ref"]!="main"
                or pr["base"]["repo"]["id"]!=1515083157 or pr["head"]["repo"]["id"]!=1515083157
                or env.get("GITHUB_WORKFLOW_REF")!=f"zycxfyh/math-public/.github/workflows/lean.yml@refs/pull/{n}/merge"
                or env.get("GITHUB_WORKFLOW_SHA")!=merge):return False
        if len(statuses)!=len(P036_TRANSITION) or dict((p,s) for s,p in statuses)!={p:v[0] for p,v in P036_TRANSITION.items()}:return False
        actual=git("diff","--name-status","-z","--no-renames",base,"HEAD").decode("utf8").split("\0")
        if actual[-1]!="" or list(zip(actual[0:-1:2],actual[1:-1:2]))!=statuses or len(actual[:-1])!=2*len(statuses):return False
        if git("status","--porcelain","-z","--untracked-files=all","--ignored"):return False
        old,new=roster(base),roster("HEAD")
        # Base must match the entire frozen anchor except its prior
        # externally reviewed planner/test admission. No unrelated changes
        # or future reuse even if all four transition blobs happen to match.
        if digest(b"".join(r[3]+b"\0" for path,r in old.items() if path not in P036_TRANSITION_PLAN_FILES))!=P036_TRANSITION_ANCHOR:return False
        for path in P036_TRANSITION_PLAN_FILES:
            if entry(old,path) is None or old[path]!=new.get(path):return False
        for path,(status,before,after) in P036_TRANSITION.items():
            if (entry(old,path),entry(new,path))!=(before,after):return False
        for path in set(P036_TRANSITION)|P036_TRANSITION_PLAN_FILES:
            phys=inventory.ROOT/path
            if not phys.is_file() or phys.is_symlink() or phys.resolve()!=phys.absolute():return False
            if phys.read_bytes()!=git("cat-file","blob",new[path][2].decode()):return False
        return True
    except (OSError,ValueError,TypeError,KeyError,UnicodeError,subprocess.SubprocessError):
        return False

def plan(groups):
    inventory.validate_foreign(groups)
    if os.environ.get("GITHUB_EVENT_NAME") == "pull_request":
        base = resolve_pr_base(inventory.ROOT, os.environ)
        delta = subprocess.check_output(["git", "diff", "--name-status", "-z", "--no-renames",
                                         base, "HEAD"], cwd=inventory.ROOT)
        fields=delta.decode("utf8").split("\0")
        if fields[-1]!="" or len(fields[:-1])%2:
            chosen=set(groups)
            return emit_plan(groups,chosen)
        statuses=list(zip(fields[0:-1:2],fields[1:-1:2]))
        changed=[p for _,p in statuses]
        owners = None
        qualified_new=set()
        if CATALOGUE in changed:
            old = subprocess.run(["git", "show", f"{base}:{CATALOGUE}"], cwd=inventory.ROOT,
                                 stdout=subprocess.PIPE)
            if old.returncode == 0:
                try:
                    before=yaml.safe_load(old.stdout)
                    after=yaml.safe_load((inventory.ROOT / CATALOGUE).read_bytes())
                    owners = result_delta(groups,before,after)
                    if any(Path(p).name in NEW_GROUP_MARKERS for p in changed):
                        # Strict duplicate-key parsing only for the exception;
                        # unknown/malformed input never gains narrowed scope.
                        before_strict=strict_yaml(old.stdout)
                        after_strict=strict_yaml((inventory.ROOT/CATALOGUE).read_bytes())
                        old_paths=subprocess.check_output(["git","ls-tree","-r","--name-only","-z",base,"--","lean/"],cwd=inventory.ROOT).decode("utf8").split("\0")
                        if old_paths[-1]=="":
                            notice_pair=read_notice_pair(base,inventory) if NOTICE in changed else None
                            qualified_new=qualify_additive_roots(groups,statuses,old_paths[:-1],before_strict,after_strict,inventory,notice_pair)
                except (yaml.YAMLError,ValueError,KeyError,TypeError,OSError,subprocess.SubprocessError):
                    qualified_new=set()
        qualified_migrations = (qualify_existing_pin_migrations(groups,statuses,base,inventory)
                                if any(Path(p).name=="PIN.txt" for p in changed) else set())
        retired = qualify_retired_owners(groups, statuses, base, inventory) if CATALOGUE in changed else set()
        if retired:
            print("Archived complete proof owners:", ", ".join(sorted(retired)), "; no surviving proof input changed")
            chosen = set()
        elif qualify_planner_only(statuses, base, inventory):
            print("Planner/test policy-only delta: no changed proof input; prior proof evidence is historical")
            chosen = set()
        elif qualify_p036_policy_transition(statuses, base, inventory):
            print("Exact previously approved P036 policy transition; no proof input changed; prior evidence remains historical")
            chosen = set()
        else:
            qualified_docs = qualify_existing_readmes(groups, statuses, base, inventory)
            chosen = select(groups, changed, owners, qualified_new, qualified_migrations, qualified_docs)
    else:
        target = os.environ.get("PROOF_GROUP") or "all"
        chosen = set(groups) if target == "all" else {target}
        if not chosen <= groups.keys():
            raise ValueError("Choose all or a proof tree listed by the plan")
    emit_plan(groups,chosen)

def emit_plan(groups,chosen):
    # Give both the small controls and long-running proof trees an early slot.
    order = sorted(chosen, key=lambda name: (name not in {NCI3, "p077-pfree-without-integers"},
                                             -len(groups[name].files), name))
    print(f"Verified {sum(len(g.files) + len(g.copies) for g in groups.values())} sources, "
          f"{sum(len(g.results) for g in groups.values())} declarations across {len(groups)} groups")
    for name in order:
        print(f"{name} ({len(groups[name].files)} modules, {len(groups[name].results)} results)")
    if "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf8") as output:
            print("groups=" + json.dumps(order), file=output)


if __name__ == "__main__":
    plan(catalog())

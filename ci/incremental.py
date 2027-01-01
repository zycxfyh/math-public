"""Rebuild the dependency cone of changed or missing inputs. Never cache audit results."""
from graphlib import TopologicalSorter
import ast
import stat
from hashlib import file_digest, sha256
import json
from pathlib import Path
import platform
import shutil
import sys
from zipfile import BadZipFile, ZipFile, ZIP_STORED


# Lean's legacy modules emit .olean. Module-system builds can also produce
# separate private/server parts and IR. Nothing else enters the new search path.
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")


def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def hash_json(payload):
    return sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def validate_planner_boundary(paths):
    """Conservative static guard: separate job entry must not feed compiler scripts.
    This is a checked source boundary, not a theorem about arbitrary Python effects."""
    def forbidden(name):
        parts = name.split(".")
        return any(p == "plan" or p.startswith("test_") or p in {"importlib", "runpy"}
                   for p in parts)

    for path in paths:
        if path.is_symlink():
            raise ValueError(f"planner boundary: symlink {path}")
        for node in ast.walk(ast.parse(path.read_bytes(), filename=str(path))):
            if isinstance(node, ast.Import):
                names = [a.name for a in node.names]
            elif isinstance(node, ast.ImportFrom):
                names = [node.module or "", *(a.name for a in node.names)]
            else:
                names = []
            if any(forbidden(n) for n in names) or (
                    (isinstance(node, ast.Name) and node.id in {"__import__", "exec", "eval"}) or
                    (isinstance(node, ast.Attribute) and node.attr in {"__import__", "exec", "eval"})):
                raise ValueError(f"planner boundary: unsupported import/load in {path}")


def regular_ci_inputs(root):
    """Walk only the declared CI tree, rejecting symlink/special entries.
    Check type before applying exact planner/test exclusions."""
    def inspect(path):
        mode = path.lstat().st_mode
        if stat.S_ISLNK(mode):
            raise ValueError(f"compile input symlink: {path}")
        return mode

    if not stat.S_ISDIR(inspect(root)):
        raise ValueError(f"Not a CI directory: {root}")
    pending = [root]
    inputs = []
    while pending:
        directory = pending.pop()
        for path in sorted(directory.iterdir()):
            mode = inspect(path)
            if stat.S_ISDIR(mode):
                pending.append(path)
            elif stat.S_ISREG(mode):
                if path == root / "plan.py":
                    continue
                if (path.parent == root and path.suffix == ".py"
                        and path.name.startswith("test_")):
                    continue
                inputs.append(path)
            else:
                raise ValueError(f"Unsupported compile input: {path}")
    return sorted(inputs)

def workflow_input(root):
    """Check each workflow path component within the repository."""
    path = root.parent
    for segment in (".github", "workflows", "lean.yml"):
        path = path / segment
        mode = path.lstat().st_mode
        if stat.S_ISLNK(mode):
            raise ValueError(f"compile input symlink: {path}")
    if not stat.S_ISREG(mode):
        raise ValueError(f"Unsupported workflow input: {path}")
    return path

def environment(group, pins, upstream, opts):
    root = Path(__file__).parent
    paths = regular_ci_inputs(root)
    validate_planner_boundary([p for p in paths if p.suffix == ".py"])
    scripts = {p.relative_to(root).as_posix(): digest(p) for p in paths}
    workflow = digest(workflow_input(root))
    return hash_json(["lean-group-v2", sys.platform, platform.machine(), group, pins,
                      upstream, opts, scripts, workflow])



def fingerprints(files, graph, env, *, source_ids=None):
    # If an isolated caller has no stable identity, use its exact absolute
    # path conservatively. The production replay always supplies canonical IDs.
    if source_ids is None:
        source_ids = {n: ("physical", str(p.resolve())) for n, p in files.items()}
    if set(source_ids) != set(graph) or set(files) != set(graph):
        raise ValueError("Incomplete source identity or graph")
    keys = {}
    for name in TopologicalSorter(graph).static_order():
        parents = [(p, keys[p]) for p in sorted(graph[name])]
        keys[name] = hash_json([env, name, source_ids[name], digest(files[name]), parents])
    return keys


def member(name, suffix):
    return name.replace(".", "/") + suffix


def save(snapshot, out, keys):
    """Publish one complete cache only after the consuming check and replay."""
    snapshot.parent.mkdir(parents=True, exist_ok=True)
    tmp = snapshot.with_suffix(".tmp")
    manifest = {}
    with ZipFile(tmp, "w", compression=ZIP_STORED) as z:
        for name, key in keys.items():
            products = {}
            for suffix in SUFFIXES:
                item = member(name, suffix)
                file = out / item
                if file.is_file() and not file.is_symlink():
                    products[suffix] = digest(file)
                    z.write(file, item)
            if ".olean" not in products:
                raise FileNotFoundError(f"Missing object for {name}")
            manifest[name] = [key, products]
        z.writestr("manifest.json", json.dumps(manifest, sort_keys=True))
    tmp.replace(snapshot)


def restore(snapshot, out, keys, graph):
    """Only restore a node when all of its exact predecessors were restored."""
    if snapshot is None or not snapshot.is_file():
        return set()
    ready = set()
    try:
        with ZipFile(snapshot) as z:
            if z.getinfo("manifest.json").file_size > 16 * 2**20:
                return set()
            manifest = json.loads(z.read("manifest.json"))
            if not isinstance(manifest, dict):
                return set()
            for name in TopologicalSorter(graph).static_order():
                if not ready.issuperset(graph[name]) or name not in manifest:
                    continue
                try:
                    key, products = manifest[name]
                    if (key != keys[name] or not isinstance(products, dict)
                            or ".olean" not in products or not products.keys() <= set(SUFFIXES)):
                        continue
                    # Derive every path from the current graph, never from a cache entry.
                    for suffix in products:
                        item = member(name, suffix)
                        if z.getinfo(item).compress_type != ZIP_STORED:
                            raise ValueError("Unexpected member encoding")
                        path = out / item
                        path.parent.mkdir(parents=True, exist_ok=True)
                        with z.open(item) as src, path.open("xb") as dst:
                            shutil.copyfileobj(src, dst)
                        if digest(path) != products[suffix]:
                            raise ValueError("Object checksum mismatch")
                    ready.add(name)
                except (KeyError, ValueError, TypeError, BadZipFile, EOFError, RuntimeError):
                    for suffix in SUFFIXES:
                        (out / member(name, suffix)).unlink(missing_ok=True)
    except (OSError, KeyError, ValueError, BadZipFile, EOFError, RuntimeError) as exc:
        # This directory was created solely for this restore.
        for name in graph:
            for suffix in SUFFIXES:
                (out / member(name, suffix)).unlink(missing_ok=True)
        print(f"Ignoring unreadable build cache: {exc}")
        return set()
    return ready


def remaining(graph, ready):
    return {name: [p for p in parents if p not in ready]
            for name, parents in graph.items() if name not in ready}

"""Rebuild the dependency cone of changed or missing inputs. Never cache audit results."""
from graphlib import TopologicalSorter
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


def environment(group, pins, upstream, opts):
    scripts = {p.name: digest(p) for p in Path(__file__).parent.glob("*.py")
               if not p.name.startswith("test_")}
    return hash_json(["lean-group-v1", sys.platform, platform.machine(), group, pins,
                      upstream, opts, scripts])


def fingerprints(files, graph, env):
    keys = {}
    for name in TopologicalSorter(graph).static_order():
        parents = [(p, keys[p]) for p in sorted(graph[name])]
        keys[name] = hash_json([env, name, digest(files[name]), parents])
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

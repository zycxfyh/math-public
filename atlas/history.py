"""Bind historical comparisons to the exact archived Git tree, not the latest branch."""

import hashlib
import json
import subprocess
import tarfile

import yaml

INVENTORIES = {"ARCHIVE-SNAPSHOT.json", "ARCHIVE-SHA256SUMS.txt"}
CATALOGUE = "lean/formalization.yaml"


def check_payload(root, ref, manifest):
    """Stream the archived tree directly from Git. Never extract or execute archived files."""
    tracked = {}
    for entry in subprocess.check_output(["git", "ls-tree", "-rz", ref], cwd=root).split(b"\0"):
        if entry:
            meta, name = entry.decode("utf-8").split("\t", 1)
            tracked[name] = meta.split()
    files = {r["path"]: r for r in manifest["files"]}
    if (
        set(tracked) != set(files) | INVENTORIES
        or set(manifest["explicit_manifest_self_exclusions"]) != INVENTORIES
        or len(tracked) != manifest["expected_final_tree_files"]
    ):
        raise ValueError("Archived file inventory differs from the release tree")
    catalogue, total = None, 0
    remaining = set(tracked)
    with subprocess.Popen(["git", "archive", "--format=tar", ref], cwd=root, stdout=subprocess.PIPE) as git:
        with tarfile.open(mode="r|", fileobj=git.stdout) as archive:
            for member in archive:
                if member.isdir():
                    continue
                path = member.name
                if not member.isfile() or path not in remaining:
                    raise ValueError(f"Unexpected archived file: {path}")
                remaining.remove(path)
                raw = archive.extractfile(member).read()
                if path in INVENTORIES:
                    if raw != (root / path).read_bytes():
                        raise ValueError(f"Release inventory differs from the published bytes: {path}")
                    continue
                record = files[path]
                if (
                    tracked[path] != [record["mode"], "blob", record["git_blob_oid"]]
                    or len(raw) != record["bytes"]
                    or hashlib.sha256(raw).hexdigest() != record["sha256"]
                ):
                    raise ValueError(f"Archived blob mismatch at {path}")
                total += len(raw)
                if path == CATALOGUE:
                    catalogue = raw
        git.stdout.read()  # Consume tar padding before closing the subprocess pipe.
        if git.wait() or remaining or catalogue is None or total != manifest["manifest_payload_bytes"]:
            raise ValueError("Incomplete archived payload")
    rows = yaml.safe_load(catalogue)["status"]["main_results"]
    if len(rows) != manifest["source_counts"]["catalogued_standard_axiom_zero_sorry_declarations"]:
        raise ValueError("Incorrect archive declaration count")
    return rows


def statement_index(rows):
    """A location and full name identify a record. A move is a removal and addition."""
    index = {}
    for row in rows:
        key = ("lean/" + row["file"], row["declaration"])
        if key in index:
            raise ValueError(f"Ambiguous archived declaration: {key}")
        index[key] = (sorted(row["axioms"]), row["sorry_count"])
    return index


def classify(prior, path, row):
    if prior is None:
        return "unknown"
    old = prior.pop((path, row["declaration"]), None)
    if old is None:
        return "added"
    return "same" if old == (sorted(row["axioms"]), row["sorry_count"]) else "changed"


def delta(data):
    """Compact machine-readable change set. These are records, never novelty claims."""
    archive = data["archive"]
    families = []
    for f in data["families"]:
        declarations = [
            {key: d[key] for key in ("name", "group", "file", "line", "archive_delta")}
            for d in f["declarations"]
            if d["archive_delta"] in ("added", "changed")
        ]
        papers = [v["pdf"] for doc in f["documents"] for v in doc["versions"] if not v["archived"]]
        sources = [path for g in f["groups"] for path in g["changed"]]
        if declarations or papers or sources:
            families.append({"id": f["id"], "pdfs": papers, "sources": sources, "declarations": declarations})
    return {
        "schema": 1,
        "revision": data["revision"],
        "base": archive["ref"],
        "payload_verified": archive["payload_verified"],
        "removed_records": archive["removed_records"],
        "families": families,
    }


def report(data, as_json):
    info = delta(data)
    if as_json:
        print(json.dumps(info, indent=2, ensure_ascii=False))
        return
    print(f"{info['base']} -> {info['revision']}")
    if info["payload_verified"]:
        print(f"Archive verified, {len(info['removed_records'])} declaration records removed.")
    else:
        print("Shallow history. Declaration changes and archived bytes could not be verified.")
    for f in info["families"]:
        summary = f"{f['id']}  {len(f['pdfs'])} PDFs, {len(f['sources'])} new or changed Lean sources"
        if info["payload_verified"]:
            summary += f", {len(f['declarations'])} new or changed declaration records"
        print(summary)

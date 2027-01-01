"""Select replay jobs. This entry runs in the separate Python-only plan job."""
from collections import Counter
from pathlib import Path
import json
import os
import re
import subprocess
import yaml
import catalog as inventory
from catalog import NCI3, NCI4, catalog


CATALOGUE = "lean/formalization.yaml"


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


def select(groups, changed, catalogue_changes=None):
    chosen = set()
    for path in changed:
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
        if Path(path).name in {"lean-toolchain", "PIN.txt", "SOURCE-SHA256SUMS.txt"}:
            return set(groups)  # Owner boundary may be different in the old tree.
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


def plan(groups):
    inventory.validate_foreign(groups)
    if os.environ.get("GITHUB_EVENT_NAME") == "pull_request":
        base = os.environ["BASE_SHA"]
        if not re.fullmatch("[0-9a-f]{40}", base):
            raise ValueError("Missing PR base")
        delta = subprocess.check_output(["git", "diff", "--name-only", "-z", "--no-renames",
                                         base, "HEAD"], cwd=inventory.ROOT)
        changed = delta.decode("utf8").split("\0")
        owners = None
        if CATALOGUE in changed:
            old = subprocess.run(["git", "show", f"{base}:{CATALOGUE}"], cwd=inventory.ROOT,
                                 stdout=subprocess.PIPE)
            if old.returncode == 0:
                try:
                    owners = result_delta(groups, yaml.safe_load(old.stdout),
                                          yaml.safe_load((inventory.ROOT / CATALOGUE).read_bytes()))
                except yaml.YAMLError:
                    pass  # A missing or unreadable base catalogue selects all groups.
        chosen = select(groups, changed, owners)
    else:
        target = os.environ.get("PROOF_GROUP") or "all"
        chosen = set(groups) if target == "all" else {target}
        if not chosen <= groups.keys():
            raise ValueError("Choose all or a proof tree listed by the plan")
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

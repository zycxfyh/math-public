"""Run changed manual P070 builds in addition to the catalogue's kernel replay."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess
import sys

from catalog import LEAN, ROOT, catalog
from replay import dependencies, verify_report
from scheduler import schedule
from toolchain import install, packages, version


def recorded(group):
    # Early receipts use "name: depends ...", later ones contain raw Lean output.
    text = (LEAN / group / "AXIOMS.txt").read_text(encoding="utf8")
    rows = re.findall(r"(?m)^'?([\w.]+)(?:'|:) (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
    results = {name: {a.strip() for a in deps.split(",") if a.strip()} for name, deps in rows}
    if not results or len(results) != len(rows):
        raise ValueError(f"Empty or duplicate axiom report for {group}")
    return results


def check(work, selected):
    groups = catalog()
    versions = {version(name) for name in selected}
    if len(versions) != 1:
        raise ValueError("Expected one toolchain for these threshold builds")
    v = versions.pop()
    # Prepare one shared dependency checkout. Each standalone script builds its
    # own project objects and cannot reuse the normal replay job's output.
    roots = set()
    for name in selected:
        roots.update(dependencies(groups[name].files)[1])
    install(work, v)
    packages(work, v, roots, [])
    mathlib = work / "mathlib"

    def run(name, _threads):
        project = work / Path(name).name
        shutil.copytree(LEAN / name, project, ignore=shutil.ignore_patterns(".lake", "*.olean*"))
        deps = project / ".lake/packages"
        deps.mkdir(parents=True)
        (deps / "mathlib").symlink_to(mathlib, target_is_directory=True)
        for p in (mathlib / ".lake/packages").iterdir():
            if p.is_dir():
                (deps / p.name).symlink_to(p, target_is_directory=True)
        result = subprocess.run(["bash", "replay.sh"], cwd=project, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(f"::group::{name}\n{result.stdout}\n::endgroup::")
        result.check_returncode()
        order = (project / "BUILD-ORDER.txt").read_text().splitlines()
        if re.findall(r"(?m)^Checking (.*\.lean)$", result.stdout) != order:
            raise ValueError(f"Build order mismatch for {name}")
        expected = recorded(name)
        verify_report(expected, result.stdout.split("Checking ThresholdAudit.lean\n")[-1])
        print(f"Verified manual replay for {name}: {len(order)} modules, {len(expected)} axiom reports")

    schedule({n: [] for n in selected}, {n: len(groups[n].files) for n in selected}, run)


if __name__ == "__main__":
    if (sys.platform != "linux" or os.getenv("GITHUB_ACTIONS") != "true"
            or os.getenv("HOST_KIND") != "github-hosted"):
        sys.exit("Manual integration tests require GitHub-hosted Linux runners")
    changed = set(subprocess.check_output(
        ["git", "diff", "--name-only", "--no-renames", os.environ["BASE_SHA"], "HEAD"],
        cwd=ROOT, text=True).splitlines())
    all_drivers = changed & {".github/workflows/release-checks.yml", ".github/scripts/check_thresholds.py"}
    selected = [p.parent.relative_to(LEAN).as_posix()
                for p in sorted(LEAN.glob("p070-connected-six/threshold*/SOURCE-SHA256SUMS.txt"))
                if all_drivers or p.with_name("replay.sh").relative_to(ROOT).as_posix() in changed]
    if selected:
        with TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as d:
            check(Path(d), selected)
    else:
        print("No threshold driver changed.")

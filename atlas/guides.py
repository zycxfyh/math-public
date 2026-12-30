"""GitHub entry points generated from the same records as the offline site."""

from itertools import groupby
from pathlib import Path

from .data import ROOT
from .echo.plate import fold_plate
from .figures import challenge_plate, plate
from .lights.plate import plates as lamp_plates

NOTICE = "<!-- Generated with python -B -m atlas guides. Edit atlas/families.toml or atlas/guides.py. -->"
PLATES = {"atlas/figures/cayley.svg": 4, "atlas/figures/cayley-mobile.svg": 2}


def papers(data):
    blocks = [
        "# Manuscripts and technical notes",
        NOTICE,
        (
            "[Collection](../README.md) · [Exact scopes and latest PDFs](../CONTENTS.md) · "
            "[Lean projects](../lean/README.md) · [Interactive edition](../atlas/README.md)"
        ),
        (
            "Each heading opens the research notes, including attribution and scope. "
            "The version folders retain the PDF, editable source, version record and evidence notes. "
            "Some families have a companion paper. Technical notes document existing proofs."
        ),
        (
            "The Lean links below are starting points. A newer proof can go beyond the "
            "latest manuscript. For citations, check the version record and [archive boundary](../history.md)."
        ),
    ]
    printed = [f for f in data["families"] if f["documents"]]
    if len(printed) < len(data["families"]):
        blocks.append(
            "For results published as Lean sources without a paper, see [source-only projects](../lean/README.md#source-only-projects)."
        )
    for subject, rows in groupby(printed, lambda f: f["discipline"]):
        blocks.append("## " + subject)
        for f in rows:
            lead = next(d for d in f["declarations"] if d["name"] == f["lead"])
            kind = (
                "Technical note"
                if f.get("note")
                else "Manuscript"
                if len(f["documents"]) == 1
                else "Manuscripts"
            )
            blocks.append(f"### [{f['title']}]({f['id']}/README.md)")
            blocks.append(f"{f['summary']} {f['limit']}")
            blocks.append(
                f"{kind} · {f['msc'][0][0]} · [All versions]({f['id']}/) · [Lean source](../{lead['file']})"
            )
    return "\n\n".join(blocks) + "\n"


def projects(data):
    blocks = [
        "# Lean proofs",
        NOTICE,
        (
            "[Collection](../README.md) · [Reading guide](../preprints/README.md) · "
            "[Declaration records](formalization.yaml) · [Replay instructions](../ci/README.md)"
        ),
        (
            "The projects have different Lean and Mathlib revisions. Use the recorded compiler "
            "and dependency pins for the group you are reading. Some groups reuse module names. "
            "Identify a result by **group and fully qualified declaration name**."
        ),
        "## Locate a declaration",
        "From a full clone, with Python 3.11 or later and PyYAML installed, run the following at the repository root.",
        (
            "```sh\npython -B -m atlas find CubeCover4.original_needs_four_iff\n"
            "python -B -m atlas find ConnectedEdgePartitions.edge_count_mod_compatible --json\n```"
        ),
        (
            "The second query returns separate locations in different projects. "
            "The [interactive catalogue](../atlas/README.md) can also filter by axiom set size and proof group."
        ),
        "## Replay groups",
        (
            "Open a project below or pass its exact directory name to the "
            "[Lean proof replay workflow](../.github/workflows/lean.yml). The planning step checks "
            "sources and metadata. A replay additionally checks elaborated declarations, axiom sets "
            "and their dependencies. For historical verification evidence, read the linked research notes."
        ),
    ]
    source_only = [f for f in data["families"] if not f["documents"]]
    rows = ["| Group relative to `lean/` | Lean | Research notes |", "| --- | --- | --- |"]
    for f in data["families"]:
        for g in f["groups"]:
            rows.append(f"| [`{g['id']}`]({g['id']}/) | {g['lean']} | [{f['title']}](../{f['notes']}) |")
    blocks.append("\n".join(rows))
    if source_only:
        blocks.append("## Source-only projects")
        for family in source_only:
            lead = next(d for d in family["declarations"] if d["name"] == family["lead"])
            blocks.append(f"### [{family['title']}](../{family['notes']})")
            blocks.append(f"{family['summary']} {family['limit']}")
            blocks.append(f"[`{lead['name']}`](../{lead['file']}#L{lead['line']})")
    blocks.append(
        "For a new check, record the workflow run, group, commit and whether it reused "
        "compiled dependencies. See [verification limits](../README.md#verification) and "
        "[upstream terms](../NOTICE.md)."
    )
    return "\n\n".join(blocks) + "\n"


def generated(data):
    return {
        "preprints/README.md": papers(data),
        "lean/README.md": projects(data),
        "atlas/figures/clique.svg": challenge_plate(),
        "atlas/figures/clock-fold.svg": fold_plate(),
        **lamp_plates(),
        **{file: plate(cols) for file, cols in PLATES.items()},
    }


def sync(data, *, write=False):
    stale = []
    for name, output in generated(data).items():
        path = ROOT / Path(name)
        if path.resolve() != path:
            raise ValueError(f"Unexpected symlink at {name}")
        if path.is_file() and path.read_bytes() == output.encode("utf-8"):
            continue
        if not write:
            stale.append(name)
            continue
        if (
            path.exists()
            and name not in PLATES
            and name not in ("atlas/figures/clique.svg", "atlas/figures/clock-fold.svg")
            and name not in lamp_plates()
            and NOTICE not in path.read_text(encoding="utf8")
        ):
            raise ValueError(f"Refusing to replace a hand-maintained guide: {name}")
        path.parent.mkdir(exist_ok=True)
        path.write_text(output, encoding="utf-8", newline="\n")
        print(f"Updated {name}")
    if stale:
        raise ValueError(f"Refresh {', '.join(stale)} with python -B -m atlas guides")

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


def landing(data, zh=False):
    """Small repository entry point; all visual experiments have their own guide."""
    n = data["totals"]
    if zh:
        blocks = [
            "# 数学研究", NOTICE,
            "[English](README.md)",
            (
                "本仓库持续公开数学研究稿件、对应的 Lean 证明源码及精确验证范围。"
                "研究专题聚合相关的主结论、局部推进、反例与独立形式化；"
                "结论只适用于已核验的具体声明及其假设。"
            ),
            f"当前目录含 **{n['families']} 个研究专题、{n['manuscripts']} 篇独立研究稿、"
            f"{n['notes']} 篇技术说明、{n['versions']} 个 PDF 版本和 {n['declarations']} 条登记 Lean 声明**。",
            "## 浏览研究集",
            (
                "- [研究导读 PDF](overview.zh-CN.pdf)（[English PDF](overview.pdf)）及[精确结论目录](CONTENTS.md)。\n"
                "- [论文与技术说明](preprints/README.md)：各稿的版本、来源和编译说明。\n"
                "- [Lean 证明组](lean/README.md)与[机器可读形式化目录](lean/formalization.yaml)：声明、工具链和公理边界。\n"
                "- [版本历史](history.md)与[研究图谱目录](https://zycxfyh.github.io/math-public/index.zh.html)。"
            ),
            "## 研究贡献",
            (
                "Zihan Xi 发起并指导本研究计划，确立其形式化验证方法，确定研究问题的优先级，协调由代理开展的研究，并负责成果传播。"
                "ChatGPT 代理参与文献研究、数学探索、证明构造、Lean 形式化、计算验证和稿件准备。"
                "参见[英文贡献说明](README.md#contributions)。\n\n"
                "如果您发现我们尚未注意到的相关先行工作或等价结果，欢迎与我们交流。"
            ),
            "## 验证范围",
            (
                "原始数学来源与先行研究按各专题注明。登记的 Lean 验证针对具体假设及工具链，"
                "不等于每个原问题均已解决、每份公开稿均重新运行或独立人类审查。"
                "参见[重放指南](ci/README.md)。"
            ),
            "## 引用与许可",
            (
                "请引用具体稿件版本和证明提交，并注明原始数学来源。"
                "不可变[首批版本 DOI](https://doi.org/10.5281/zenodo.25774139)"
                "仅覆盖该归档快照；[系列 DOI](https://doi.org/10.5281/zenodo.25774138)用于归档集合。"
                "见[CITATION.cff](CITATION.cff)与[署名和许可](NOTICE.md)。"
                "公开访问不意味着整体再分发许可，各上游许可保持有效。"
            ),
            "数学可视化与互动题目另见[独立展示页](atlas/SHOWCASE.zh-CN.md)。",
        ]
    else:
        blocks = [
            "# Mathematics", NOTICE,
            "[简体中文](README.zh-CN.md)",
            (
                "This collection incrementally releases mathematical manuscripts, Lean proof sources "
                "and their exact verification scopes. A research family may include a principal result, "
                "a restricted advance, a counterexample or an independent formalization. "
                "Each formal claim is limited to its recorded hypotheses."
            ),
            f"The current catalogue contains **{n['families']} research families, {n['manuscripts']} distinct "
            f"research manuscripts, {n['notes']} technical notes, {n['versions']} PDF versions and "
            f"{n['declarations']} catalogued Lean declarations**.",
            "## Navigating the collection",
            (
                "- Start with the [overview PDF](overview.pdf) ([中文 PDF](overview.zh-CN.pdf)) "
                "and [results and exact scopes](CONTENTS.md).\n"
                "- Browse [manuscripts and technical notes](preprints/README.md) for versions, sources and build notes.\n"
                "- Consult the [Lean proof groups](lean/README.md) and [formalization catalogue](lean/formalization.yaml) "
                "for declarations, toolchains and axiom boundaries.\n"
                "- Follow [version history](history.md) and the [research catalogue](https://zycxfyh.github.io/math-public/)."
            ),
            "## Contributions",
            (
                "Zihan Xi initiated and directed the research program, established its formal-verification methodology, "
                "prioritized research problems, coordinated agent-based investigations, and managed dissemination. "
                "ChatGPT agents contributed to literature research, mathematical exploration, proof construction, "
                "Lean formalization, computational verification, and manuscript preparation.\n\n"
                "If readers know of related prior work or equivalent results that we may have overlooked, we welcome correspondence."
            ),
            "## Verification",
            (
                "Original sources and prior results are "
                "credited by family. Lean acceptance applies to specific statements, hypotheses and pins, "
                "not to every original problem or an unrecorded fresh replay or independent human review. "
                "See the [replay guide](ci/README.md)."
            ),
            "## Citation and rights",
            (
                "Cite the specific manuscript version and proof commit while crediting the original mathematical sources. "
                "The immutable [batch01 version DOI](https://doi.org/10.5281/zenodo.25774139) covers only its archived snapshot; "
                "the [concept DOI](https://doi.org/10.5281/zenodo.25774138) identifies the archive series. "
                "See [CITATION.cff](CITATION.cff) and [credits and licenses](NOTICE.md). "
                "Public access grants no blanket redistribution license; upstream licenses remain in effect."
            ),
            "Visual mathematics and interactive examples live in the [separate showcase](atlas/SHOWCASE.md).",
        ]
    return "\n\n".join(blocks) + "\n"


def generated(data):
    return {
        "README.md": landing(data),
        "README.zh-CN.md": landing(data, zh=True),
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

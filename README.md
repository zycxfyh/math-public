# Mathematics

<!-- Generated with python -B -m atlas guides. Edit atlas/families.toml or atlas/guides.py. -->

[简体中文](README.zh-CN.md)

This collection incrementally releases mathematical manuscripts, Lean proof sources and their exact verification scopes. A research family may include a principal result, a restricted advance, a counterexample or an independent formalization. Each formal claim is limited to its recorded hypotheses.

The current catalogue contains **67 research families, 25 distinct research manuscripts, 5 technical notes, 80 PDF versions and 4020 catalogued Lean declarations**.

## Navigating the collection

- Start with the [overview PDF](overview.pdf) ([中文 PDF](overview.zh-CN.pdf)) and [results and exact scopes](CONTENTS.md).
- Browse [manuscripts and technical notes](preprints/README.md) for versions, sources and build notes.
- Consult the [Lean proof groups](lean/README.md) and [formalization catalogue](lean/formalization.yaml) for declarations, toolchains and axiom boundaries.
- Follow [version history](history.md) and the [research catalogue](https://zycxfyh.github.io/math-public/).

## Contributions

Zihan Xi initiated and directed the research program, established its formal-verification methodology, prioritized research problems, coordinated agent-based investigations, and managed dissemination. ChatGPT agents contributed to literature research, mathematical exploration, proof construction, Lean formalization, computational verification, and manuscript preparation.

If readers know of related prior work or equivalent results that we may have overlooked, we welcome correspondence.

## Verification

Original sources and prior results are credited by family. Lean acceptance applies to specific statements, hypotheses and pins, not to every original problem or an unrecorded fresh replay or independent human review. See the [replay guide](ci/README.md).

## Citation and rights

Cite the specific manuscript version and proof commit while crediting the original mathematical sources. The immutable [batch01 version DOI](https://doi.org/10.5281/zenodo.25774139) covers only its archived snapshot; the [concept DOI](https://doi.org/10.5281/zenodo.25774138) identifies the archive series. See [CITATION.cff](CITATION.cff) and [credits and licenses](NOTICE.md). Public access grants no blanket redistribution license; upstream licenses remain in effect.

Visual mathematics and interactive examples live in the [separate showcase](atlas/SHOWCASE.md).

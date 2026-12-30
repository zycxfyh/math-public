# Maintaining the collection

Use the [results catalogue](CONTENTS.md) and [reading guide](preprints/README.md)
to find the relevant research notes. When reporting a mathematical issue,
include the exact hypothesis or statement, version, commit and a small
example or source reference. Preserve the original problem authors, earlier
results and any qualifications about uncompiled interfaces.

## Updating research

1. Keep immutable manuscripts under `preprints/<family>/`. For a new version,
   retain the PDF, editable source, `VERSION.md`, `ARTIFACT.md`, bibliography
   and verification materials. Keep companion papers distinct. For a
   source-only project, link to `lean/<family>/README.md` in the results
   table and provide its public verification record and source manifest.
   Leave the manuscript list empty until a paper exists.
2. Update the scope, current PDF links, tags and declaration count in
   [CONTENTS.md](CONTENTS.md). The primary MSC code determines the section.
   Keep prior attribution and the boundary of the result visible.
3. Record any new proof targets in [formalization.yaml](lean/formalization.yaml)
   and update the corresponding source manifests. Follow the [replay guide](ci/README.md)
   for the appropriate toolchain and proof group. A successful metadata
   check alone establishes no new Lean replay.
4. Update [the reading notes](atlas/families.toml) when the scope changes.
   Each section uses the family folder name, a short English and Chinese
   summary, limitations, a unique lead declaration and selected reference
   ID suffixes. Use `roots` for families spanning multiple proof roots.
   New subjects and tags also need a Chinese label in [view.py](atlas/view.py).
5. Commit the research inputs locally so links can use an immutable
   revision. Regenerate the GitHub guides if their content changed and
   include those changes in the same review. Documentation-only changes
   leave existing proof URLs stable.

Preserve [archived release metadata](history.md) when extending the working
collection. A new archive has a separate history and citation boundary.

The registry header pins the [formalization.yaml v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json).
Source relationships and related formalizations use different vocabularies.
For example, `builds-on` is valid for a related formalization. For a
bibliographic source, choose the closest source category or `other` with a
short `note` that describes the connection.

## Check a change

From the repository root with Git, Python 3.11+ and PyYAML available, run

```sh
python -B -m atlas guides
python -B -m unittest discover -s ci
python -B ci/catalog.py
python -B -m unittest discover -s atlas/tests
python -B -m atlas build
```

The first command refreshes `preprints/README.md`, `lean/README.md` and the
diagrams in `atlas/figures/`. Use `python -B -m atlas check` for a read-only
check. Installing `jsonschema` with draft 2020-12 support also runs the
optional schema regression tests. The built directory should contain
only generated files. The builder refuses unrelated files.

For the computation and browser tests, use Node.js 20+ and Chrome.

```sh
node --test atlas/tests/math.test.mjs atlas/tests/imports.test.mjs
npm --prefix atlas/tests ci --ignore-scripts --no-audit --no-fund
npm --prefix atlas/tests test
```

Set `CHROME_BIN` to choose another Chromium executable. The browser suite
checks a loopback subdirectory, local files, mobile layouts, no-script
reading, keyboard navigation, accessibility, downloads and stateful
links. It expects no third-party requests from the pages. External
bibliographic URLs can still move and need separate review.
Set `ATLAS_AUDIT_ALL=1` for accessibility scans of every page at both
320 and 1366 pixels in addition to the five-width layout checks.

## Refreshing the snapshot guides

After building the site and installing the browser test libraries,
`npm --prefix atlas/tests run print` renders both A4 guides under `_print/`.
Use a browser with Chinese and mathematical fonts. Inspect the page
breaks, diagrams and links before copying the reviewed PDFs to
[`overview.pdf`](overview.pdf) and [`overview.zh-CN.pdf`](overview.zh-CN.pdf).
These are snapshot editions with pinned footers. Readers can always print
the current version from the built site.

Use `npm --prefix atlas/tests run cards` to generate the two A4 question
decks under `_print/`. The [generator](atlas/tests/cards.mjs) checks the
worked examples, the long-edge duplex pairing, margins and experiment
links. Review both pages and scan the four codes in each language before
copying the PDFs to `atlas/figures/`. Rebuild the site before testing.

Run `node atlas/tests/preview.mjs` after building to render the 1280 × 640
link preview under `_print/`. The diagram uses an actual 38-vertex Cayley
graph. Review its labels before replacing [the static preview](atlas/figures/preview.png).

To change the four-cube model, edit [its construction](atlas/tests/prepare-solid.mjs)
and run `npm --prefix atlas/tests run mesh`. This regenerates the six
parts and the GitHub STL. Review both in the same change. Rebuild
the site and run `npm --prefix atlas/tests test` to check the seams,
triangle orientation, sample solids and the browser export. The
[Manifold](https://github.com/elalish/manifold) library is a development
dependency. The browser and Python builder use the generated parts.

## Publishing the reader

The [Atlas workflow](.github/workflows/atlas.yml) builds and tests an offline
artifact. Publishing is off by default. If the repository owner chooses
to publish, select **GitHub Actions** as the Pages source and set the
repository variable `PROOF_ATLAS_PAGES` to `true`. A successful main-branch
build or manual run on main can then deploy the tested files. Pull
requests cannot enter the deployment job. Only that job has the Pages
and identity token permissions.

This publishes a reading interface. It neither creates a research release
nor updates a DOI. See [GitHub's Pages workflow documentation](https://docs.github.com/en/pages/getting-started-with-github-pages/using-custom-workflows-with-github-pages).

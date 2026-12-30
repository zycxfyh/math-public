# Maintaining the collection

Use the [results catalogue](CONTENTS.md) and [reading guide](preprints/README.md)
to find the relevant research notes. When reporting a mathematical issue,
include the exact hypothesis or statement, version, commit and a small
example or source reference. Preserve the original problem authors, earlier
results and any qualifications about uncompiled interfaces.

## Updating research

1. Keep immutable versions under `preprints/<family>/`. For a new version,
   retain the PDF, editable source, `VERSION.md`, `ARTIFACT.md`, bibliography
   and verification materials. Keep companion papers distinct.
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
two responsive diagrams. Use `python -B -m atlas check` for a read-only
check. Installing `jsonschema` with draft 2020-12 support also runs the
optional schema regression tests. The built directory should contain
only generated files. The builder refuses unrelated files.

For the computation and browser tests, use Node.js 20+ and Chrome.

```sh
node --test atlas/tests/math.test.mjs
npm --prefix atlas/tests ci --ignore-scripts --no-audit --no-fund
npm --prefix atlas/tests test
```

Set `CHROME_BIN` to choose another Chromium executable. The browser suite
checks a loopback subdirectory, local files, mobile layouts, no-script
reading, keyboard navigation, accessibility, downloads and stateful
links. It expects no third-party requests from the pages. External
bibliographic URLs can still move and need separate review.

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

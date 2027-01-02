"""No network and no Lean compiler required. Run from the repository root."""

import json
import unittest
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
from xml.etree import ElementTree as ET

import yaml

from atlas import build, cube, data, guides, history, journal, view
from atlas.__main__ import find

try:
    from jsonschema import Draft202012Validator
except ImportError:
    Draft202012Validator = None


class PublishedCatalogue(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.snapshot = data.collect()
        cls.families = cls.snapshot["families"]
        cls.files = build.render(cls.snapshot)

    def test_coverage_is_bijective(self):
        tables = yaml.safe_load(data.read("lean/formalization.yaml"))
        records = [
            (r["declaration"], "lean/" + r["file"], tuple(r["axioms"]))
            for r in tables["status"]["main_results"]
        ]
        observed = [
            (d["name"], d["file"], tuple(d["axioms"])) for f in self.families for d in f["declarations"]
        ]
        self.assertEqual(Counter(records), Counter(observed))
        names = [view.anchor(d) for f in self.families for d in f["declarations"]]
        self.assertEqual(len(names), len(set(names)))
        self.assertEqual(
            {f["id"] for f in self.families if f["documents"]},
            {
                p.name
                for p in (data.ROOT / "preprints").iterdir()
                if p.is_dir() and not p.name.startswith(".")
            },
        )
        pdfs = [v["pdf"] for f in self.families for d in f["documents"] for v in d["versions"]]
        self.assertCountEqual(
            pdfs, [p.relative_to(data.ROOT).as_posix() for p in (data.ROOT / "preprints").rglob("paper.pdf")]
        )
        self.assertEqual(self.files["citations.bib"].count("@misc{"), len(pdfs))
        keys = [s for s in self.files["citations.bib"].splitlines() if s.startswith("@misc{")]
        self.assertEqual(len(keys), len(set(keys)))

    def test_identically_named_targets_have_distinct_source_links(self):
        hits = list(find(self.snapshot, "ConnectedEdgePartitions.edge_count_mod_compatible"))
        matched = [d for h in hits for d in h["declarations"]]
        self.assertGreaterEqual(len(matched), 2)
        self.assertEqual(len({d["source"] for d in matched}), len(matched))
        for d in matched:
            self.assertIn("#L", d["source"])
            self.assertIn(d["name"].rsplit(".", 1)[-1], data.read(d["file"]).splitlines()[d["line"] - 1])

    def test_version_order_and_archive_boundary(self):
        self.assertGreater(
            data.series("preprints/abc/v0.10/paper.pdf")[1], data.series("preprints/abc/v0.9/paper.pdf")[1]
        )
        self.assertEqual(data.series("preprints/x/bipartite-v0.1/paper.pdf"), ("x/bipartite", (0, 1)))
        self.assertEqual(data.series("preprints/x/recurrence/v1.0/paper.pdf"), ("x/recurrence", (1, 0)))
        with self.assertRaises(ValueError):
            data.series("preprints/x/current/paper.pdf")
        p = next(f for f in self.families if f["id"] == "p065-bipartite-profile")
        versions = {v["version"]: v for v in p["documents"][0]["versions"]}
        self.assertTrue(versions["v0.8"]["archived"])
        self.assertFalse(versions["v0.9"]["archived"])
        self.assertNotIn(self.snapshot["archive"]["doi"], view.bibtex(p["documents"][0], versions["v0.9"]))

    def test_record_changes_account_for_the_whole_archive(self):
        archive = self.snapshot["archive"]
        changes = json.loads(self.files["changes.json"])
        self.assertEqual(changes, history.delta(self.snapshot))
        counts = Counter(d["archive_delta"] for f in self.families for d in f["declarations"])
        if archive["payload_verified"]:
            self.assertEqual(counts["unknown"], 0)
            original = archive["counts"]["catalogued_standard_axiom_zero_sorry_declarations"]
            self.assertEqual(
                original + counts["added"] - len(changes["removed_records"]),
                self.snapshot["totals"]["declarations"],
            )
            self.assertEqual(
                sum(len(f["declarations"]) for f in changes["families"]), counts["added"] + counts["changed"]
            )
        else:
            self.assertIsNone(archive["removed_records"])
            self.assertEqual(counts["unknown"], self.snapshot["totals"]["declarations"])

    def test_site_targets(self):
        pages, links = build.check_pages(self.files)
        roots = ("index", "overview", "updates", "verification", "reader", "experiments", "echo", "film", "detective", "beyond", "lights")
        self.assertEqual(pages, (len(self.families) + len(roots) + len(view.LABS)) * 2)
        for name in roots:
            for suffix in (".html", ".zh.html"):
                self.assertIn(name + suffix, self.files)
        lighting = data.git("log", "-1", "--format=%H", "--", "atlas/lights")
        for suffix in (".html", ".zh.html"):
            game = self.files["lights" + suffix]
            for name in ("puzzle.py", "SeventhLight.lean", "server.py", "README.md"):
                self.assertIn(view.blob(lighting, "atlas/lights/" + name), game)
            for name in ("experiments", "cube"):
                self.assertIn('href="lights' + suffix + '"', self.files[name + suffix])
        self.assertEqual(self.files["SeventhLight.lean.txt"], (data.HERE / "lights/SeventhLight.lean").read_bytes())
        self.assertEqual(self.files["seventh-light.svg"], (data.HERE / "lights/boards/start.svg").read_bytes())
        companion = data.git("log", "-1", "--format=%H", "--", "atlas/echo")
        for suffix in (".html", ".zh.html"):
            for page, source in [("beyond", "Horizon.lean"), ("film", "film.js"), ("detective", "dials.py")]:
                self.assertIn(view.blob(companion, "atlas/echo/" + source), self.files[page + suffix])
            self.assertIn(view.blob(companion, "atlas/echo/mission.py"), self.files["beyond" + suffix])
            for story_id in ("film", "echo", "detective", "beyond"):
                self.assertIn('href="' + story_id + suffix, self.files["experiments" + suffix])
            story = self.files["echo" + suffix]
            for name in ("check.py", "TwoClocks.lean", "README.md"):
                self.assertIn(view.blob(companion, "atlas/echo/" + name), story)
            self.assertIn('href="echo' + suffix + '"', self.files["experiments" + suffix])
        self.assertGreater(links, self.snapshot["totals"]["declarations"] * 2)
        for f in self.families:
            for suffix in (".html", ".zh.html"):
                html = self.files["r/" + f["id"] + suffix]
                for d in f["declarations"]:
                    self.assertIn('id="' + view.anchor(d) + '"', html)
                    self.assertIn(view.blob(self.snapshot["revision"], d["file"], d["line"]), html)
                self.assertNotIn('src="https:', html)

    def test_research_homepage_keeps_experiments_off_the_landing(self):
        for suffix in (".html", ".zh.html"):
            home = self.files["index" + suffix]
            experiments = self.files["experiments" + suffix]
            self.assertIn('id="catalogue"', home)
            self.assertIn('href="experiments' + suffix + '"', home)
            self.assertIn('href="reader' + suffix + '"', home)
            self.assertIn('href="overview' + suffix + '"', home)
            self.assertIn('href="updates' + suffix + '"', home)
            for identifier in ("hero-graph", "hero-lab", "prev", "next"):
                self.assertNotIn('id="' + identifier + '"', home)
                self.assertIn('id="' + identifier + '"', experiments)
            for slug in ("echo", "film", "cayley", "clique", "cube", "lights"):
                self.assertIn('href="' + slug + suffix, experiments)
            for slug in ("echo", "film", "detective", "beyond"):
                self.assertNotIn('href="' + slug + suffix, home)
            self.assertIn('src="catalogue.js"', experiments)

    def test_generated_bilingual_repository_landing_is_research_only(self):
        output = guides.generated(self.snapshot)
        n = self.snapshot["totals"]
        for name, showcase, alternate in (
            ("README.md", "atlas/SHOWCASE.md", "README.zh-CN.md"),
            ("README.zh-CN.md", "atlas/SHOWCASE.zh-CN.md", "README.md"),
        ):
            self.assertIn(name, output)
            readme = output[name]
            self.assertLessEqual(len(readme.splitlines()), 45)
            self.assertIn(showcase, readme)
            self.assertIn(alternate, readme)
            for link in ("CONTENTS.md", "overview", "preprints/README.md",
                         "lean/formalization.yaml", "lean/README.md", "ci/README.md",
                         "history.md", "CITATION.cff", "NOTICE.md"):
                self.assertIn(link, readme)
            for key in ("families", "manuscripts", "notes", "versions", "declarations"):
                self.assertIn(str(n[key]), readme)
            self.assertNotIn("<img", readme)
            self.assertNotIn("<picture", readme)
            self.assertNotIn("![", readme)
            self.assertNotIn("?guess=", readme)
            self.assertIn("10.5281/zenodo.25774139", readme)
            self.assertIn("10.5281/zenodo.25774138", readme)

    def test_canonical_pages_and_atom_discovery(self):
        png = self.files["preview.png"]
        self.assertTrue(png.startswith(b"\x89PNG\r\n\x1a\n"))
        self.assertEqual([int.from_bytes(png[i : i + 4], "big") for i in (16, 20)], [1280, 640])
        self.assertLess(len(png), 1_000_000)
        urls = set()
        for file, html in self.files.items():
            if not file.endswith(".html"):
                continue
            url = data.PAGES + ("" if file == "index.html" else file)
            urls.add(url)
            self.assertIn(f'<link rel="canonical" href="{url}">', html)
            self.assertIn(f'<meta property="og:image" content="{data.PAGES}preview.png">', html)
            stem = file.removesuffix(".html").removesuffix(".zh")
            for lang, suffix in (("en", ".html"), ("zh-Hans", ".zh.html")):
                alt = data.PAGES + ("" if stem + suffix == "index.html" else stem + suffix)
                self.assertIn(f'hreflang="{lang}" href="{alt}">', html)
            self.assertEqual('type="application/atom+xml"' in html, "updates.atom" in self.files)
        root = ET.fromstring(self.files["sitemap.xml"])
        self.assertCountEqual([e.text for e in root.findall(".//{*}loc")], urls)

    def test_research_feed_is_pinned_and_escapes_commit_titles(self):
        if self.snapshot["archive"]["payload_verified"]:
            rows = journal.recent(self.snapshot)
            self.assertTrue(0 < len(rows) <= journal.LIMIT)
            root = ET.fromstring(self.files["updates.atom"])
            entries = root.findall("{http://www.w3.org/2005/Atom}entry")
            self.assertEqual(len(entries), len(rows))
            self.assertEqual(root.findtext("{*}updated"), max(row["time"] for row in rows))
            for entry, row in zip(entries, rows, strict=True):
                link = data.REPO + "/commit/" + row["sha"]
                self.assertEqual(entry.findtext("{*}id"), link)
                self.assertEqual(entry.findtext("{*}title"), row["title"])
                self.assertIn(link, self.files["updates.zh.html"])
                self.assertGreater(sum(row["kinds"].values()), 0)
        fake = {**self.snapshot, "archive": {"payload_verified": False}}
        self.assertEqual(journal.recent(fake), [])
        log = "\0" + "a" * 40 + " 2026-01-01T08:30:00+08:00 A <script> & title\0\n"
        log += "lean/nci-height3/Name.lean\0preprints/nci-height-boundary/v0.1/paper.pdf\0"
        fake["archive"]["payload_verified"] = True
        with patch("atlas.journal.git", return_value=log):
            rows = journal.recent(fake)
        self.assertEqual(rows[0]["time"], "2026-01-01T00:30:00Z")
        self.assertEqual(rows[0]["kinds"], {"lean": 1, "pdf": 1})
        self.assertEqual(rows[0]["families"], ["nci-height-boundary"])
        self.assertIn(b"A &lt;script&gt; &amp; title", journal.feed(rows))
        self.assertIn("A &lt;script&gt; &amp; title", journal.journal(view.Site(fake), rows))

    def test_bibliographic_source_vocabulary(self):
        registry = yaml.safe_load(self.files["formalization.yaml"])
        self.assertEqual(registry["version"], "v0.4")
        allowed = {"", "formalizes", "adapts", "independently-proves", "background", "other"}
        for source in registry["sources"]:
            self.assertIn(source.get("relationship", ""), allowed, source["id"])

    def test_github_guides(self):
        guides.sync(self.snapshot)
        self.assertEqual(self.files["clock-fold.svg"], (data.HERE / "figures/clock-fold.svg").read_bytes())
        for f in self.families:
            section = "preprints" if f["documents"] else "lean"
            self.assertIn(f["summary"], data.read(f"{section}/README.md"))
            for group in f["groups"]:
                self.assertIn(f"[`{group['id']}`]", data.read("lean/README.md"))

    def test_source_only_results_keep_their_scope_without_inventing_papers(self):
        sources = [f for f in self.families if not f["documents"]]
        self.assertGreaterEqual(len(sources), 4)
        for f in sources:
            self.assertEqual(f["notes"], f"lean/{f['id']}/README.md")
            page = self.files["r/" + f["id"] + ".zh.html"]
            self.assertIn("源码发布", page)
            self.assertIn("核验记录", page)
            self.assertNotIn("阅读 PDF", page)
            self.assertIn(f["lead"], page)

    def test_qr_assets_match_upstream_release(self):
        self.assertEqual(self.files["NOTICE.txt"], (data.ROOT / "NOTICE.md").read_bytes())
        self.assertIn(b"licenses/qrcode-generator-MIT.txt", self.files["NOTICE.txt"])
        for name, digest in {
            "vendor/qrcode.js": "79ec86f82856005b1c887905cfccfcfbec3821ca61c7fd5a952faa5f778f791c",
            "licenses/qrcode-generator-MIT.txt": "3a850fa5f08101db6f40676c2786e10bd2cd5fff7b12ffdf1e0c434d4e49d90c",
        }.items():
            self.assertEqual(sha256(self.files[name]).hexdigest(), digest)

    def test_experiments_link_the_matching_duplex_cards(self):
        for page, deck in (
            ("experiments.html", "challenges.pdf"),
            ("experiments.zh.html", "challenges.zh-CN.pdf"),
        ):
            self.assertIn(f'href="{deck}"', self.files[page])
            self.assertTrue(self.files[deck].startswith(b"%PDF-"))
            self.assertEqual(self.files[deck], (data.HERE / "figures" / deck).read_bytes())

    def test_solid_witness_uses_the_0357_vertex_set(self):
        stl = self.files["cube-0357.stl"]
        self.assertIn(b"mask 0357 / overlap 0001", stl[:80])
        self.assertEqual(len(stl), 84 + 50 * int.from_bytes(stl[80:84], "little"))
        self.assertIn('href="cube-0357.stl" download', self.files["cube.zh.html"])
        self.assertIn('href="cube-0357.stl" download', self.files["cube.html"])

    def test_offline_sources_and_papers_are_byte_identical(self):
        self.assertEqual(
            sha256(self.files["formalization.yaml"]).hexdigest(), self.snapshot["registry_sha256"]
        )
        index = json.loads(self.files["modules.json"])
        self.assertEqual(index["revision"], self.snapshot["revision"])
        self.assertEqual(
            self.files["module-index.js"],
            "globalThis.LeanIndex=" + self.files["modules.json"].strip() + ";\n",
        )
        modules = index["modules"]
        tree = data.proofs.catalog()
        self.assertCountEqual(
            [r["path"] for r in modules],
            [p.relative_to(data.ROOT).as_posix() for g in tree.values() for p in g.files.values()],
        )
        formal = yaml.safe_load(data.read("lean/formalization.yaml"))
        generated = data.generated_instances(formal["status"]["main_results"])
        generated_seen = set()
        chunks = {}
        seen = 0
        for idx, record in enumerate(modules):
            chunk = record["chunk"]
            if chunk not in chunks:
                js = self.files[f"source/{chunk}.js"]
                chunks[chunk] = json.loads(js.removeprefix("globalThis.LeanText=").removesuffix(";\n"))
            raw = chunks[chunk][str(idx)].encode("utf-8")
            self.assertEqual(raw, (data.ROOT / record["path"]).read_bytes())
            self.assertEqual(record["sha256"], sha256(raw).hexdigest())
            self.assertCountEqual(
                data.direct_imports(raw.decode("utf-8")),
                [modules[n]["module"] for n in record["imports"]] + record["external"],
            )
            lines = raw.decode("utf-8-sig").splitlines()
            for dep, line in zip(record["imports"], record["import_lines"], strict=True):
                self.assertTrue(1 <= line <= len(lines))
                self.assertEqual(data.direct_imports(lines[line - 1]), [modules[dep]["module"]])
            for line, name, key in record["declarations"]:
                origin = (name, record["path"])
                if origin in generated:
                    # Anonymous instances have native kernel names, not source tokens.
                    # The pinned native projection validates the unique name/file/range
                    # and source digest; check the rendered line against that origin.
                    self.assertNotIn(origin, generated_seen)
                    self.assertEqual(line, generated[origin] + 1)
                    self.assertRegex(lines[line - 1], data.ANONYMOUS_INSTANCE)
                    generated_seen.add(origin)
                else:
                    self.assertIn(name.rsplit(".", 1)[-1], raw.decode("utf8").splitlines()[line - 1])
                self.assertIn('id="' + key + '"', self.files["r/" + record["family"] + ".html"])
                seen += 1
        self.assertEqual(generated_seen, set(generated))
        self.assertEqual(seen, self.snapshot["totals"]["declarations"])
        for family in self.families:
            for doc in family["documents"]:
                for version in doc["versions"]:
                    self.assertEqual(sha256(self.files[version["pdf"]]).hexdigest(), version["sha256"])

    def test_import_line_numbers_are_one_based_and_stable(self):
        text = "\ufeffimport Foo\r\n-- import Example\r\n\r\npublic import Bar.Baz\r\nimport Foo"
        self.assertEqual(data.import_locations(text), {"Foo": 1, "Bar.Baz": 4})

    @unittest.skipUnless(Draft202012Validator, "Optional dependency: jsonschema")
    def test_schema_and_invalid_records(self):
        schema = json.loads(self.files["catalog.schema.json"])
        Draft202012Validator.check_schema(schema)
        validator = Draft202012Validator(schema)
        records = json.loads(self.files["catalog.json"])
        validator.validate(records)
        d = records["families"][0]["declarations"][0]
        d["line"] = 0
        d["axioms"] = ["sorryAx"]
        d["sorry_count"] = 1
        self.assertCountEqual(
            [e.path[-1] for e in validator.iter_errors(records)], ["line", 0, "sorry_count"]
        )

    def test_query_terms_and_no_results(self):
        for query in ("Erdos 934", "Erdős #934", "阿贝尔 934", "05C35", "abelian4_maximizers_iff"):
            self.assertIn("erdos934-abelian", [f["id"] for f in find(self.snapshot, query)])
        self.assertEqual(list(find(self.snapshot, "absent_example_zzq8686")), [])
        with self.assertRaises(ValueError):
            list(find(self.snapshot, "?"))

    def test_cube_anchors_include_the_separate_probe(self):
        rows = cube.blocks(data.ROOT / cube.DIRECTORY)
        self.assertEqual(len(rows), 256)
        self.assertEqual(rows[254][0], "ProbeBlock")
        self.assertEqual(rows[-1][2][-2], [1, 2, 3, 4])
        self.assertEqual(rows[-1][2][-1], [277, 278])
        with patch("atlas.cube.blocks", return_value=rows):
            rows[1][2][7] = [9999]
            with self.assertRaisesRegex(ValueError, "Unknown plane"):
                cube.certificates()


class FailClosed(unittest.TestCase):
    def test_distinguish_unavailable_changed_and_moved_records(self):
        row = {"file": "data.lean", "declaration": "X.result", "axioms": ["propext"], "sorry_count": 0}
        with self.assertRaisesRegex(ValueError, "Ambiguous archived declaration"):
            history.statement_index([row, row])
        old = history.statement_index([row])
        self.assertEqual(history.classify(None, "lean/data.lean", row), "unknown")
        self.assertEqual(history.classify(old, "lean/other.lean", row), "added")
        self.assertEqual(history.classify(old, "lean/data.lean", {**row, "axioms": []}), "changed")
        self.assertFalse(old)

    def test_links_and_unsafe_markup(self):
        self.assertNotIn("</script>", view.embedded({"data": "</script><script>bad()"}))
        for bad in [
            '<a href="missing.html">a</a>',
            '<a href="#missing">a</a>',
            '<a href="javascript:foo()">a</a>',
            '<p id="x"></p><p id="x"></p>',
        ]:
            with self.assertRaises(ValueError):
                build.check_pages({"index.html": bad})
        with self.assertRaisesRegex(ValueError, "Unresolved blob"):
            build.verify_pins({f"{data.REPO}/blob/{'0' * 40}/missing.lean"})
        with self.assertRaisesRegex(ValueError, "differs from the current Git object|Unresolved blob"):
            build.verify_pins({f"{data.REPO}/blob/{data.ARCHIVE_REF}/lean/formalization.yaml"})
        with self.assertRaisesRegex(ValueError, "Missing source location"):
            build.check_pages({"reader.html": '<a href="reader.html?file=absent.lean#L12">file</a>'})
        with self.assertRaisesRegex(ValueError, "Missing import path"):
            build.check_pages(
                {
                    "reader.html": '<a href="reader.html?file=x.lean&amp;to=y.lean#L1">path</a>',
                    "modules.json": json.dumps(
                        {
                            "modules": [
                                {"path": name, "lines": 1, "imports": []} for name in ("x.lean", "y.lean")
                            ]
                        }
                    ),
                }
            )

    def test_ambiguous_source_location(self):
        path = "lean/p064-exact-cover4/OriginalCover4.lean"
        with self.assertRaises(ValueError):
            data.locate("CubeCover4.unknown", path)
        with (
            patch("atlas.data.source_lines", return_value=([], {"dup": [1, 4]})),
            self.assertRaises(ValueError),
        ):
            data.locate("Example.dup", path)

    def test_publication_stays_inside_its_build_directory(self):
        with TemporaryDirectory() as tmp:
            text = Path(tmp) / "important.md"
            text.write_text("keep")
            with self.assertRaises(ValueError):
                build.write({"index.html": "sample"}, tmp)
            self.assertEqual(text.read_text(), "keep")
            for bad in ("../important.md", "/important.md", str(text), "a/./b/", "C:important.md", "x\\y"):
                with self.assertRaisesRegex(ValueError, "Unsafe build path"):
                    build.write({bad: "unsafe"}, Path(tmp) / "site")
            self.assertEqual(text.read_text(), "keep")
        for target in (data.ROOT, data.HERE, data.ROOT / "lean" / "test", data.ROOT / ".git"):
            with self.assertRaises(ValueError):
                build.write({"index.html": "sample"}, target)
        for bad in ("../outside", "absent.md"):
            with self.assertRaises(ValueError):
                data.checked(bad)

    def test_invalid_witness_and_ambiguous_citation(self):
        with self.assertRaises(ValueError):
            cube.intersection([0, 0, 0, 0, 0])
        with self.assertRaises(ValueError):
            data.bibliography(["abc"], [{"id": "https://x/abc"}, {"id": "https://y/abc"}])
        with self.assertRaises(ValueError):
            data.bibliography(["abc"], [{"id": "javascript:abc"}])


if __name__ == "__main__":
    unittest.main()

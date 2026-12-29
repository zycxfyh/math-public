"""Run the five standalone P070 drivers with stub tools, without starting Lean or Lake."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
import os
import shutil
import subprocess

from catalog import LEAN

ROOT = LEAN / "p070-connected-six"
RELEASES = sorted(p.parent for p in ROOT.glob("threshold*/SOURCE-SHA256SUMS.txt"))
BASH = (Path(os.environ.get("ProgramFiles", "")) / "Git/usr/bin/bash.exe"
        if os.name == "nt" else Path("/bin/bash"))

# Keep the shell environment isolated even on machines with a live Elan installation.
STUBS = {
    "git": 'if [[ $MODE == mathlib ]]; then echo wrong; else awk \'$1 == "mathlib" { print $3 }\' PIN.txt; fi',
    "lake": 'test "$1" = env; shift; exec "$@"',
    "lean": r"""
if [[ $1 == -g ]]; then
  if [[ $MODE == compiler ]]; then echo wrong; exit 0; fi
  awk '$1 == "lean" { print $3 }' PIN.txt
  exit 0
fi
[[ ${LEAN_PATH%%:*} == "$TMPDIR"/* && ${LEAN_PATH%%:*} != "$PWD" ]]
while [[ $1 != -o ]]; do shift; done
echo "$3" >> calls
if [[ $MODE == fail && $(wc -l < calls) == 2 ]]; then exit 42; fi
if [[ $MODE == missing ]]; then exit 0; fi
if [[ $MODE == sorry ]]; then echo "warning: declaration uses 'sorry'"; fi
echo stub > "$2"
""",
}


@skipUnless(BASH.is_file(), "requires Bash and coreutils")
class ThresholdReplay(TestCase):
    def exercise(self, release, mode):
        with TemporaryDirectory() as tmp:
            root = Path(tmp) / "proof tree"
            shutil.copytree(release, root, ignore=shutil.ignore_patterns(".lake", "*.olean*"))
            order = (root / "BUILD-ORDER.txt").read_text().splitlines()
            first = (root / order[0]).with_suffix(".olean")
            first.write_bytes(b"stale")
            if mode == "damaged":
                (root / order[1]).write_bytes(b"changed")
            for folder in ("stubs", "scratch", ".lake/packages/mathlib/.lake/build/lib/lean"):
                (root / folder).mkdir(parents=True)
            for tool, script in STUBS.items():
                path = root / "stubs" / tool
                path.write_bytes(("#!/usr/bin/env bash\nset -eu\n" + script + "\n").encode())
                path.chmod(0o755)
            result = subprocess.run(
                [BASH, "--noprofile", "--norc", "-c",
                 'export PATH="$PWD/stubs:/usr/bin:/bin" TMPDIR="$PWD/scratch" LEAN_PATH="$PWD"; '
                 'exec bash replay.sh'],
                cwd=root, env={"MODE": mode, "LC_ALL": "C", "SystemRoot": os.getenv("SystemRoot", "")},
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=15)
            log = result.stdout.decode(errors="replace")
            calls = (root / "calls").read_text().splitlines() if (root / "calls").exists() else []
            if mode == "ok":
                self.assertEqual(result.returncode, 0, log)
                self.assertEqual(calls, order)
            else:
                self.assertNotEqual(result.returncode, 0, log)
                count = {"damaged": 0, "compiler": 0, "mathlib": 0,
                         "fail": 2, "missing": 1, "sorry": 1}[mode]
                self.assertEqual(calls, order[:count], log)
                if mode == "fail":
                    self.assertEqual(result.returncode, 42, log)
            self.assertEqual(first.read_bytes(), b"stale")
            self.assertEqual(list((root / "scratch").iterdir()), [])

    def test_intermediate_failure_stops_every_driver(self):
        self.assertTrue(RELEASES)
        for release in RELEASES:
            with self.subTest(release=release.name):
                self.exercise(release, "fail")

    def test_clean_build_and_failure_controls(self):
        # The five packages are independently usable copies of the same driver.
        scripts = {(release / "replay.sh").read_bytes() for release in RELEASES}
        self.assertEqual(len(scripts), 1)
        for mode in ("ok", "damaged", "compiler", "mathlib", "missing", "sorry"):
            with self.subTest(mode=mode):
                self.exercise(ROOT / "threshold1204", mode)

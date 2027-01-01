"""UNRUN parser/graph integration controls.
Apply only together with reviewed owner-relative cross-family replay patch.
Pure unit tests in Python-only plan; native integration separate explicit pin."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch
from replay import native_imports, dependencies

def message(headers):
    return SimpleNamespace(returncode=0, stdout=json.dumps({"imports":headers}), stderr="")

def row(module, **flags):
    return dict(module=module, importAll=False, isExported=False, isMeta=False) | flags

def result(rows):
    return {"errors":[], "result":{"isModule":True, "imports":rows}}


class NativeClosurePreflight(TestCase):
    def test_native_error_even_exit_zero_cannot_be_empty_graph(self):
        with patch("replay.sp.run",return_value=message([{"errors":["bad header"]}])):
            with self.assertRaises(ValueError):
                native_imports(Path("A.lean"))

    def test_missing_or_extra_response_items_rejected(self):
        for items in ([], [result([]), result([])]):
            with self.subTest(items=items), patch("replay.sp.run",return_value=message(items)):
                with self.assertRaises(ValueError):
                    native_imports(Path("A.lean"))

    def test_missing_result_and_malformed_flag_rejected(self):
        for item in ({"errors":[]}, result([row("B", isMeta=1)])):
            with self.subTest(item=item), patch("replay.sp.run",return_value=message([item])):
                with self.assertRaises(ValueError):
                    native_imports(Path("A.lean"))

    def test_implicit_init_duplicates_valid_header_observations(self):
        items=[row("Init"), row("Init",isMeta=True), row("B",isExported=True)]
        with patch("replay.sp.run",return_value=message([result(items)])):
            self.assertEqual(native_imports(Path("A.lean")),["Init","Init","B"])


# Call this only from explicitly pinned native fixture after toolchain
# installation, never from Python-only unittest discovery.
def actual_native_header_graph_control():
    with TemporaryDirectory() as d:
        root=Path(d)
        a,b,bad=(root/n for n in ("A.lean","B.lean","Bad.lean"))
        a.write_text("module\npublic import /- exact comment -/ B\n",encoding="utf8")
        b.write_text("import Init\n",encoding="utf8")
        bad.write_text("public import B\n",encoding="utf8")
        graph,external=dependencies({"A":a,"B":b},header=native_imports)
        assert graph=={"A":["B"],"B":[]} and external==set()
        try:
            dependencies({"Bad":bad,"B":b},header=native_imports)
        except ValueError:
            pass
        else:
            raise AssertionError("Native malformed header was accepted")
        print("Actual pinned native graph: comment-bearing dependency included; malformed header rejected.")

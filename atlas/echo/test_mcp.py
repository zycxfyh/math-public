"""Optional end-to-end SDK checks. Run as a file from the repository root."""

import asyncio
import json
import sys
from pathlib import Path

from mcp import Client, StdioServerParameters

from mission import solve

ROOT = Path(__file__).resolve().parent


async def test_stdio():
    target = StdioServerParameters(command=sys.executable, args=["-B", str(ROOT / "server.py")])
    async with Client(target) as client:
        tools = {t.name: t for t in (await client.list_tools()).tools}
        assert set(tools) == {"count_echo", "challenge_echo", "reflect_echo", "verify_echo",
                              "probe_clocks", "plan_clocks", "verify_clocks",
                              "sweep_clocks", "outlast_clocks"}
        assert all(t.annotations.read_only_hint and not t.annotations.open_world_hint for t in tools.values())
        view = ROOT / "chat" / "dist" / "fold.html"
        if view.is_file():
            uri = tools["reflect_echo"].meta["ui"]["resourceUri"]
            resource = (await client.read_resource(uri)).contents[0]
            assert resource.mime_type == "text/html;profile=mcp-app"
            assert resource.text == view.read_text(encoding="utf8")
        else:
            assert not tools["reflect_echo"].meta

        async def run(name, **args):
            result = await client.call_tool(name, args)
            assert not result.is_error, result.content
            return result.structured_content

        assert (await run("count_echo", k=7))["observation"]["gap"] == "2"
        false = await run("challenge_echo", start=0, kind="even", relation="tie")
        assert false["claim"]["firstFailure"] == 14
        true = await run("challenge_echo", start=7, kind="odd", relation="A")
        assert true["counterexample"] is None
        assert (await run("reflect_echo", p=7, index=22))["fold"]["hit"] == 3
        assert (await run("reflect_echo", p=-14, index=5462))["fold"]["other"] is None
        raw = (ROOT / "example.json").read_text(encoding="utf8")
        verified = await run("verify_echo", receipt=raw)
        assert verified["valid"] and verified["firstFailure"] == 14
        trial = await run("probe_clocks", n=25, k=7)
        assert trial["record"]["witness"]["splitCounts"] == ["0", "2"]
        verified = await run("verify_clocks", receipt=json.dumps(trial["record"]))
        assert verified["valid"] and not verified["separates"]
        plan = await run("plan_clocks", n=25, budget=2)
        assert plan["steps"] == [5, 6]
        win = await run("probe_clocks", n=25, k=plan["steps"][0], second=plan["steps"][1])
        assert (await run("verify_clocks", receipt=json.dumps(win["record"])))["separates"]
        assert (await run("sweep_clocks", k=7))["solved"] == 10
        sweep = await run("sweep_clocks", k=17)
        assert sweep["solved"] == 22
        check = await run("verify_clocks", receipt=json.dumps(sweep))
        assert check["valid"] and check["replay"]["zh"].endswith("k=17#sweep")
        sweep["scores"].pop()
        beyond = await run("outlast_clocks", limit=17)
        assert beyond["record"]["splitAt"] == 19
        assert beyond["replay"]["zh"].endswith("limit=17&at=19#horizon")
        assert (await run("verify_clocks", receipt=json.dumps(beyond["record"])))["valid"]
        beyond["record"]["tiedCounts"][0] = "2"
        trial["record"]["witness"] = None
        bad = json.loads(raw)
        bad["observation"]["a"] = "85"
        for name, args in [
            ("count_echo", {"k": -1}), ("count_echo", {"k": True}),
            ("reflect_echo", {"p": 7, "index": 44}),
            ("verify_echo", {"receipt": json.dumps(bad)}),
            ("verify_echo", {"receipt": "example.json"}),
            ("probe_clocks", {"n": 24, "k": 7}),
            ("probe_clocks", {"n": 25, "k": 7, "second": 7}),
            ("plan_clocks", {"n": 25, "budget": True}),
            ("verify_clocks", {"receipt": json.dumps(trial["record"])}),
            ("sweep_clocks", {"k": 7, "second": 7}),
            ("verify_clocks", {"receipt": json.dumps(sweep)}),
            ("outlast_clocks", {"limit": True}),
            ("outlast_clocks", {"limit": 127}),
            ("verify_clocks", {"receipt": json.dumps(beyond["record"])}),
        ]:
            assert (await client.call_tool(name, args)).is_error
        summary, rows = await solve(client)
        assert summary["shortest"] == 17
        assert summary["lowerBound"]["n"] == 51
        assert summary["counterexample"]["splitAt"] == 19
        assert len(rows) == 19 and len(summary["calls"]) == 38
        assert all(row["steps"] == [i] for i, row in enumerate(list(rows.values())[:17], 1))
        print("All nine local tools and fourteen rejection cases passed. App available:", view.is_file())


if __name__ == "__main__":
    asyncio.run(test_stdio())

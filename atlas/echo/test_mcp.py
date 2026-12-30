"""Optional end-to-end SDK checks. Run as a file from the repository root."""

import asyncio
import json
import sys
from pathlib import Path

from mcp import Client, StdioServerParameters

ROOT = Path(__file__).resolve().parent


async def test_stdio():
    target = StdioServerParameters(command=sys.executable, args=["-B", str(ROOT / "server.py")])
    async with Client(target) as client:
        tools = {t.name: t for t in (await client.list_tools()).tools}
        assert set(tools) == {"count_echo", "challenge_echo", "reflect_echo", "verify_echo"}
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
        bad = json.loads(raw)
        bad["observation"]["a"] = "85"
        for name, args in [
            ("count_echo", {"k": -1}), ("count_echo", {"k": True}),
            ("reflect_echo", {"p": 7, "index": 44}),
            ("verify_echo", {"receipt": json.dumps(bad)}),
            ("verify_echo", {"receipt": "example.json"}),
        ]:
            assert (await client.call_tool(name, args)).is_error
        print("All four local tools and five rejection cases passed. App available:", view.is_file())


if __name__ == "__main__":
    asyncio.run(test_stdio())

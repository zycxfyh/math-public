"""Optional MCP SDK check from a checkout. No language model or network."""
import asyncio
import json
import sys

from mcp import Client, StdioServerParameters


async def run():
    server = StdioServerParameters(command=sys.executable, args=["-B", "-m", "atlas.lights.server"])
    async with Client(server) as client:
        tools = {t.name: t for t in (await client.list_tools()).tools}
        assert set(tools) == {"catalog_lights", "play_lights", "verify_lights", "hint_lights"}
        assert all(t.annotations.read_only_hint and not t.annotations.open_world_hint for t in tools.values())

        async def call(name, **kwargs):
            response = await client.call_tool(name, kwargs)
            assert not response.is_error, response.content
            return response.structured_content

        levels = (await call("catalog_lights"))["levels"]
        assert len(levels) == 18 and sum(level["copies"] for level in levels) == 4080
        edits = 0
        for level in levels:
            board = level["board"]
            pins = dict(a=[], b=[])
            left = None
            for _ in range(9):
                step = await call("hint_lights", board=board, **pins)
                move = step["move"]
                if left is not None:
                    assert move["edits"] == left-1
                left = move["edits"]
                if not left:
                    break
                assert move["operation"] == "add"
                edits += 1
                pins[move["color"]].append(move["lamp"])
                trial = await call("play_lights", board=board, **pins)
                assert trial["replay"] == step["replay"]
                assert not trial["record"]["spill"]
            check = await call("verify_lights", receipt=json.dumps(trial["record"]))
            assert check["valid"] and check["bonus"] and check["solved"] and not left
        assert edits == 121
        args = dict(board="0357", a=[0, 2, 4, 6], b=[1, 8, 9])
        normal = (await call("play_lights", **args))["record"]
        assert normal["solved"] and not normal["bonus"]
        correction = await call("hint_lights", **args)
        assert correction["move"] == dict(edits=1, lamp=0, color="a", operation="remove")
        normal["bonus"] = True
        for name, kwargs in [
            ("hint_lights", dict(args, board="ffff")),
            ("play_lights", dict(args, a=[True])),
            ("play_lights", dict(args, a=[0, 2, 4, 6, 1])),
            ("play_lights", dict(args, a=[1])),
            ("play_lights", dict(args, b=[1, 1])),
            ("play_lights", dict(args, b=[3])),
            ("verify_lights", {"receipt": json.dumps(normal)}),
            ("verify_lights", {"receipt": "lights.json"}),
        ]:
            assert (await client.call_tool(name, kwargs)).is_error
        print(f"{len(tools)} tools, {len(levels)} boards, {edits} additions, one repair, eight rejections.")


if __name__ == "__main__":
    asyncio.run(run())

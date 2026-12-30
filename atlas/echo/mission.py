"""A reproducible MCP client. Search for a rule, then try to falsify it.

Run with the optional Python MCP SDK, as for test_mcp.py. The control flow
below is deterministic. No model, web request or API key is involved.
"""
import argparse
import asyncio
import json
import sys
from pathlib import Path

from mcp import Client, StdioServerParameters


async def solve(client):
    records = {}
    calls = []

    async def ask(tool, **kwargs):
        response = await client.call_tool(tool, kwargs)
        if response.is_error:
            raise RuntimeError(f"{tool} failed: {response.content}")
        result = response.structured_content
        calls.append(dict(tool=tool, arguments=kwargs))
        return result

    async def check(name, row):
        result = await ask("verify_clocks", receipt=json.dumps(row))
        if result["valid"] is not True:
            raise ValueError("recomputation failed")
        # Store a reference to the exact input, without repeating the JSON.
        calls[-1]["arguments"] = {"receiptFrom": name}
        records[name] = row
        return result["replay"]

    # Score every single question in increasing order. A score can go down
    # when the length increases, so binary search would be unsound.
    tests = []
    persistent = None
    for k in range(1, 29):
        row = await ask("sweep_clocks", k=k)
        replay = await check(f"test-{k:02}.json", row)
        missed = [s["n"] for s in row["scores"] if s["groups"] < s["classes"]]
        tests.append(dict(k=k, solved=row["solved"], tested=row["tested"], missed=missed, replay=replay))
        if not missed:
            break
        persistent = set(missed) if persistent is None else persistent.intersection(missed)
    else:
        raise ValueError("no solution in the search range")

    # Look for a stronger lower bound. A pair with its first difference at k
    # defeats even a strategy allowed to ask ALL shorter questions.
    lower = None
    for size in sorted(persistent or ()):
        trial = await ask("probe_clocks", n=size, k=k-1)
        entry = trial["record"]
        replay = await check(f"probe-{size}.json", entry)
        witness = entry["witness"]
        if witness and witness["splitAt"] == k:
            lower = dict(n=size, witness=witness, replay=replay)
            break

    escape = await ask("outlast_clocks", limit=k)
    example = escape["record"]
    replay = await check("counterexample.json", example)
    if example["limit"] != k or example["splitAt"] <= k or example["n"] in [s["n"] for s in row["scores"]]:
        raise ValueError("the counterexample must escape the solved sample")
    final = {key: example[key] for key in ("n", "jumps", "splitAt", "splitCounts")}
    summary = dict(schema="clock-mission/v1", shortest=k, tests=tests, lowerBound=lower,
                   counterexample=dict(**final, replay=replay), calls=calls)
    return summary, records


async def main(folder):
    command = StdioServerParameters(command=sys.executable,
                                    args=["-B", str(Path(__file__).with_name("server.py").resolve())])
    async with Client(command) as client:
        summary, records = await solve(client)
    for test in summary["tests"]:
        misses = ", ".join(map(str, test["missed"])) or "none"
        print(f'k={test["k"]:2}   {test["solved"]:2}/{test["tested"]}   missed sizes: {misses}')
    if lower := summary["lowerBound"]:
        w = lower["witness"]
        print(f'At n={lower["n"]}, {w["left"]} and {w["right"]} first differ at {w["splitAt"]}.')
    case = summary["counterexample"]
    print(f'At n={case["n"]}, {case["jumps"]} first differ at {case["splitAt"]}: '
          f'{case["splitCounts"][0]} and {case["splitCounts"][1]}.')
    print(case["replay"]["en"])
    print(f'{len(summary["calls"])} local calls, {len(records)} recomputed records.')
    if folder:
        folder.mkdir()
        for name, row in {**records, "summary.json": summary}.items():
            (folder / name).write_text(json.dumps(row, indent=2) + "\n", encoding="utf8", newline="\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", type=Path, help="create a new directory for the records and summary")
    try:
        asyncio.run(main(parser.parse_args().save))
    except (OSError, ValueError, RuntimeError) as exc:
        parser.exit(1, f"Mission failed: {exc}\n")

"""Optional local read-only MCP server. Transport is stdio only.

Use the MCP Python SDK 2.4.1. No model, credentials, HTTP endpoint, filesystem
tools or code interpreter. The optional app bundle is built separately.
"""

from pathlib import Path
from typing import Annotated, Literal

from mcp import types
from mcp.server import MCPServer
from mcp.server.mcpserver.exceptions import ToolError
from pydantic import Field

if __package__:
    from . import check, dials
else:
    import check
    import dials

app = MCPServer("Two clocks", version="1.1.0")
read_only = types.ToolAnnotations(readOnlyHint=True, destructiveHint=False,
                                  idempotentHint=True, openWorldHint=False)
view = Path(__file__).resolve().parent / "chat" / "dist" / "fold.html"
uri = "ui://two-clocks/fold.html"
meta = {"ui": {"resourceUri": uri}} if view.is_file() else None
if meta:
    @app.resource(uri, mime_type="text/html;profile=mcp-app",
                  meta={"ui": {"csp": {"connectDomains": [], "resourceDomains": []}}})
    def view_fold() -> str:
        """Interactive folding diagram. Every asset is in the document."""
        return view.read_text(encoding="utf8")


@app.tool(structured_output=True, annotations=read_only)
def count_echo(k: Annotated[int, Field(strict=True, ge=0, le=28)]) -> dict[str, object]:
    """Count k-step returns on Z/21 with jumps ±1, ±6 (A) or ±1, ±8 (B).
    Each distinct word counts. Backtracking is allowed. Decimal counts are strings.
    """
    return {"observation": check.observation(k), "replay": check.links(k)}


@app.tool(structured_output=True, annotations=read_only)
def challenge_echo(
    start: Annotated[int, Field(strict=True, ge=0, le=27)],
    kind: Literal["all", "odd", "even"],
    relation: Literal["A", "B", "tie", "notA", "notB"],
) -> dict[str, object]:
    """Find the first exception from start (inclusive). A and B mean strictly
    more returns, tie means equality, notA means A <= B and notB means A >= B.
    A null firstFailure uses the parity regions proved by TwoClocks.comparison.
    No Lean process is run here.
    """
    return check.answer(start, kind, relation)


@app.tool(structured_output=True, annotations=read_only, meta=meta)
def reflect_echo(
    p: Literal[-14, -7, 7, 14],
    index: Annotated[int, Field(strict=True, ge=1, le=5462)],
) -> dict[str, object]:
    """Fix the first row sum p at length |p| and fold one winning second row.
    Use index 1..43 for length 7 or 1..5462 for 14. Try (7,22), then (7,43).
    hit=-1 and other=null mean a single unmatched walk. Return its replay link.
    """
    try:
        data = check.reflect(p, index)
    except ValueError as exc:
        raise ToolError(str(exc)) from exc
    path = {"p": ("+" if p > 0 else "-") * abs(p), "q": data["q"]}
    return {"fold": data, "replay": check.links(abs(p), path=path, fold=data)}


@app.tool(structured_output=True, annotations=read_only)
def verify_echo(receipt: Annotated[str, Field(strict=True, max_length=32768)]) -> dict[str, object]:
    """Recompute a two-clocks/v1 JSON record supplied as text, never a path.
    Validity means internal consistency, not that the recorded claim is true.
    """
    try:
        return check.verify(receipt)
    except ValueError as exc:
        raise ToolError(str(exc)) from exc


DialSize = Annotated[int, Field(strict=True, ge=9, le=51)]
AskLength = Annotated[int, Field(strict=True, ge=1, le=28)]


@app.tool(structured_output=True, annotations=read_only)
def probe_clocks(n: DialSize, k: AskLength, second: AskLength | None = None) -> dict[str, object]:
    """Can the return count at length k identify every +/-a,+/-b clock of odd
    size n? Includes disconnected cases. Optionally add a second distinct length
    chosen in advance. A failed query comes with two different graphs, their
    shared readings, and a length that separates this pair.
    """
    try:
        record = dials.probe(n, k) if second is None else dials.probe(n, k, second)
        return {"record": record, "replay": dials.links(n, record["steps"])}
    except ValueError as exc:
        raise ToolError(str(exc)) from exc


@app.tool(structured_output=True, annotations=read_only)
def plan_clocks(n: DialSize, budget: Annotated[int, Field(strict=True, ge=1, le=2)]) -> dict[str, object]:
    """For a known odd clock size n, minimize the largest length asked.
    At most budget distinct questions are chosen in advance. Prefer fewer
    questions, then the smaller first length. Verify with probe_clocks.
    """
    try:
        return dials.plan(n, budget)
    except ValueError as exc:
        raise ToolError(str(exc)) from exc


@app.tool(structured_output=True, annotations=read_only)
def sweep_clocks(k: AskLength, second: AskLength | None = None) -> dict[str, object]:
    """Score one fixed question or a fixed pair for each of 22 known odd sizes
    from 9 to 51. A perfect score is a finite result. Try outlast_clocks next.
    """
    try:
        return dials.sweep(k) if second is None else dials.sweep(k, second)
    except ValueError as exc:
        raise ToolError(str(exc)) from exc


@app.tool(structured_output=True, annotations=read_only)
def outlast_clocks(limit: Annotated[int, Field(strict=True, ge=0, le=126)]) -> dict[str, object]:
    """Find two connected clocks whose counts agree at ALL lengths up to limit.
    The record includes every tied count and the first different counts.
    This instance generator checks integers. It does not run Lean.
    """
    return {"record": dials.horizon(limit), "command": dials.horizon_command(limit),
            "replay": dials.replay("horizon", limit=limit)}


@app.tool(structured_output=True, annotations=read_only)
def verify_clocks(receipt: Annotated[str, Field(strict=True, max_length=32768)]) -> dict[str, object]:
    """Check a clock-detective, clock-sweep or clock-horizon v1 JSON record. A valid
    record may describe a failing question. Never pass a file path.
    """
    try:
        return dials.verify(receipt)
    except ValueError as exc:
        raise ToolError(str(exc)) from exc


if __name__ == "__main__":
    app.run(transport="stdio")

"""Optional, local stdio tools for The Seventh Light. Run as a module."""
from typing import Annotated

from mcp import types
from mcp.server import MCPServer
from mcp.server.mcpserver.exceptions import ToolError
from pydantic import Field

from . import puzzle

app = MCPServer("The Seventh Light", version="1.0.0")
read_only = types.ToolAnnotations(readOnlyHint=True, destructiveHint=False,
                                  idempotentHint=True, openWorldHint=False)
Board = Annotated[str, Field(strict=True, pattern="^[0-9A-Fa-f]{4}$")]
Lamp = Annotated[int, Field(strict=True, ge=0, le=15)]
Pins = Annotated[list[Lamp], Field(max_length=4)]


@app.tool(structured_output=True, annotations=read_only)
def catalog_lights() -> dict[str, object]:
    """List all 18 puzzles by canonical code, target lamps and symmetry count.
    Pin up to four targets in each of two colours. No pin shares a position.
    Each colour automatically fills every missing fourth rectangle corner.
    Match the target exactly. Leave all shared lamps unpinned for a bonus.
    """
    return {"levels": [dict(board=puzzle.code(s), targets=puzzle.bits(s), copies=len(orbit))
                       for s, orbit in puzzle.classes().items()]}


@app.tool(structured_output=True, annotations=read_only)
def play_lights(board: Board, a: Pins, b: Pins) -> dict[str, object]:
    """Evaluate a position without changing the original. Use the complete list
    of mint pins as a and amber pins as b, e.g. 0357, [2,4], []. Get automatic
    lights, extra lamps (spill), missing lamps, completion and replay links.
    """
    try:
        row = puzzle.play(board, a, b)
        return dict(record=row, replay=puzzle.links(row))
    except ValueError as exc:
        raise ToolError(str(exc)) from exc


@app.tool(structured_output=True, annotations=read_only)
def hint_lights(board: Board, a: Pins, b: Pins) -> dict[str, object]:
    """One edit toward a nearest bonus solution. The replay link shows the
    result after that edit. Withhold further moves unless requested.
    """
    try:
        move = puzzle.hint(board, a, b)
        pins = {"a": list(a), "b": list(b)}
        if move["operation"] == "remove":
            pins[move["color"]].remove(move["lamp"])
        elif move["operation"] == "add":
            pins[move["color"]].append(move["lamp"])
        return dict(move=move, replay=puzzle.links(puzzle.play(board, **pins)))
    except ValueError as exc:
        raise ToolError(str(exc)) from exc


@app.tool(structured_output=True, annotations=read_only)
def verify_lights(receipt: Annotated[str, Field(strict=True, max_length=8192)]) -> dict[str, object]:
    """Recompute a seventh-light/v1 JSON record as text. A valid record may
    still be unsolved. This tool neither reads file paths nor executes code.
    """
    try:
        return puzzle.verify(receipt)
    except ValueError as exc:
        raise ToolError(str(exc)) from exc


if __name__ == "__main__":
    app.run(transport="stdio")

"""Derive the residue-zero part of the combined proof from the two earlier releases.

Run with no flags to check the four derived Lean modules. Passing --write
regenerates only these four files. The two earlier releases are read-only.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
EARLIER = HERE.parent / "threshold648-mod3"
BASE = "Conjectures/ConnectedEdgePartitions"
NAMESPACE = "ConnectedEdgePartitions"
NESTED = NAMESPACE + ".ModZero"


def verified(root, rel):
    manifest = (root / "SOURCE-SHA256SUMS.txt").read_text(encoding="utf8")
    checksums = {p: h for h, p in (line.split(maxsplit=1) for line in manifest.splitlines() if line)}
    raw = (root / rel).read_bytes()
    if sha256(raw).hexdigest() != checksums[rel]:
        raise ValueError(f"Changed input: {rel}")
    return raw.decode("utf8")


def omit(s, start, stop):
    i = s.index(start)
    j = s.index(stop, i)
    return s[:i] + s[j:]


def derived():
    for common in ("Horton", "EdgeGraph", "Graph", "Blocks", "Exceptional", "Residual", "FinalCounting"):
        rel = f"{BASE}/{common}.lean"
        if verified(EARLIER, rel) != verified(HERE, rel):
            raise ValueError(f"Different shared source: {common}")
    origin = verified(EARLIER, BASE + ".lean")
    new = verified(HERE, BASE + ".lean")
    start = "structure IsSPartition"
    end = "/-! ### The numbers"
    if origin[origin.index(start):origin.index(end)] != new[new.index(start):new.index(end)]:
        raise ValueError("Partition definitions differ")

    def render(name, text):
        note = (f"/- MIT. Copyright (c) 2026 Repository contributors. See LICENSE.\n"
                f"   Derived from threshold648-mod3/{name} by derive646.py. -/\n")
        text = text.replace("namespace " + NAMESPACE + "\n", "namespace " + NESTED + "\n")
        text = text.replace("end " + NAMESPACE + "\n", "end " + NESTED + "\n")
        text = re.sub(r"\bTable\b", "ZeroTable", text)
        return (note + "\n".join(x.rstrip() for x in text.rstrip().splitlines()) + "\n").encode()

    path = BASE + "/Skeleton.lean"
    skeleton = verified(EARLIER, path)
    skeleton = skeleton.replace("import Conjectures.ConnectedEdgePartitions.Horton",
                                "import Conjectures.ConnectedEdgePartitions.Skeleton")
    # Use the shared degree definitions and the shared general cardinality lemma.
    skeleton = omit(skeleton, "/-- The degree of a vertex of `C`", "theorem degA_eq_sum")
    skeleton = omit(skeleton, "/-- Three different elements with a property.",
                    "/-- **The skeleton is 3-edge-connected.")
    # Only the variant excluding an exceptional vertex is needed here.
    skeleton = omit(skeleton, "variable {F}\n\nset_option maxRecDepth", "end Exceptions")
    skeleton = omit(skeleton, "* `four_exceptions`:", "-/\n")
    yield "ZeroSkeleton", render(path, skeleton)

    path = BASE + "/SkeletonExcluded.lean"
    excluded = verified(EARLIER, path)
    excluded = excluded.replace("import Conjectures.ConnectedEdgePartitions.Skeleton",
                                "import ZeroSkeleton")
    excluded = excluded.replace("One of the five copies", "Each of the four copies")
    yield "ZeroExcluded", render(path, excluded)

    path = BASE + "/FourObstruction.lean"
    obstruction = verified(EARLIER, path)
    obstruction = obstruction.replace("import Conjectures.ConnectedEdgePartitions.SkeletonExcluded",
                                      "import ZeroExcluded")
    yield "ZeroObstruction", render(path, obstruction)

    # The imported 658 release supplies the actual IsSPartition and HasSPartition
    # used by both branches, together with the general graph and counting proofs.
    zero = ("import Conjectures.ConnectedEdgePartitions\nimport ZeroObstruction\n\n"
            "namespace ConnectedEdgePartitions\nopen Finset BEdge\n\n")
    zero += origin[origin.index("def Enough (s"):origin.index("/-- For every size satisfying")]
    zero += "end ConnectedEdgePartitions\n"
    yield "ZeroGraph", render(BASE + ".lean", zero)


def main():
    if sys.argv[1:] not in ([], ["--write"]):
        raise SystemExit("Usage: python3 derive646.py [--write]")
    for name, data in derived():
        f = HERE / (name + ".lean")
        if sys.argv[1:]:
            f.write_bytes(data)
        if f.read_bytes() != data:
            raise SystemExit(f"Source differs from derivation: {f.name}")
        print(f"{sha256(data).hexdigest()}  {f.name}")


if __name__ == "__main__":
    main()

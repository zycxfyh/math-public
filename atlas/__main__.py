"""Build or search the public proof catalogue from the repository root."""

import argparse
import json
import re
import unicodedata

from .build import check_pages, render, write
from .data import collect
from .guides import sync
from .history import report
from .view import blob, keywords


def normalize(value):
    text = unicodedata.normalize("NFKD", value.casefold())
    return " ".join(
        re.findall(r"\w+", "".join(c for c in text if not unicodedata.combining(c)).replace("_", " "))
    )


def find(data, query):
    terms = normalize(query).split()
    if not terms:
        raise ValueError("Enter a name, subject, problem or code")
    for f in data["families"]:
        desc = normalize(keywords(f))
        matches = []
        for d in f["declarations"]:
            text = normalize(d["name"] + " " + d["file"])
            if all(term in text for term in terms):
                matches.append({**d, "source": blob(data["revision"], d["file"], d["line"])})
        if matches or all(term in desc for term in terms):
            yield {
                "id": f["id"],
                "title": f["title"],
                "summary": f["summary"],
                "limit": f["limit"],
                "notes": blob(data["revision"], f["notes"]),
                "declarations": matches,
            }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    commands.add_parser("build").add_argument("--out", default="_site")
    commands.add_parser("check")
    changes = commands.add_parser("changes", help="Compare current research with batch01")
    changes.add_argument("--json", action="store_true")
    commands.add_parser("guides", help="Refresh the two GitHub directory guides and the graph figure")
    search = commands.add_parser("find")
    search.add_argument("query")
    search.add_argument("--json", action="store_true")
    args = parser.parse_args()
    data = collect()
    if args.action == "changes":
        report(data, args.json)
        return 0
    if args.action == "guides":
        sync(data, write=True)
        return 0
    if args.action == "check":
        sync(data)
    if args.action == "find":
        records = list(find(data, args.query))
        if args.json:
            print(json.dumps(records, ensure_ascii=False, indent=2))
        else:
            for f in records:
                print(f"{f['title']} [{f['id']}]\n{f['summary']}\n{f['limit']}\n{f['notes']}")
                for d in f["declarations"]:
                    print(f"  {d['name']}  {d['source']}")
        return 0 if records else 1
    files = render(data)
    pages, links = check_pages(files)
    print(data["revision"], data["totals"])
    print(
        f"{pages} HTML pages, {links} link references, 65,536 certificate rows. "
        "Pinned research links resolved in Git. No HTTP requests or kernel replay."
    )
    if args.action == "build":
        write(files, args.out)
        print("Open " + args.out + "/index.html")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

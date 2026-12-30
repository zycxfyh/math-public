"""Positions for the linked Markdown edition of The Seventh Light."""

from .puzzle import play

STATES = {
    "start": ([2, 4], []),
    "one": ([1, 2, 4], []),
    "six": ([2, 4, 6], [1, 9]),
    "zero": ([2, 4, 6], [0, 1, 9]),
    "eight": ([2, 4, 6], [1, 8, 9]),
}
MINT, AMBER = "#78f1cd", "#ffad74"


def plate(label, record):
    coords = {x + 4*y: (66 + j*82, 66 + i*82)
              for i, y in enumerate([2, 0, 1, 3]) for j, x in enumerate([1, 0, 2, 3])}
    pins, lit = record["pins"], record["lit"]
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 378 378" width="378" height="378">',
        f'<title>0357 · {label}. Mint pins {pins["a"]}, amber pins {pins["b"]}.</title>',
        '<defs><linearGradient id="bg" x2=".8" y2="1"><stop stop-color="#10404a"/>'
        '<stop offset=".65" stop-color="#0b2236"/><stop offset="1" stop-color="#302534"/></linearGradient>',
        f'<linearGradient id="split" x2="1" y2="1"><stop offset=".49" stop-color="{MINT}"/>'
        f'<stop offset=".51" stop-color="{AMBER}"/></linearGradient></defs>',
        '<rect width="378" height="378" rx="17" fill="url(#bg)"/>'
    ]
    for side, tone, square in (("a", MINT, [0, 2, 6, 4]), ("b", AMBER, [0, 8, 9, 1])):
        if set(square) <= set(lit[side]):
            points = " ".join(f"{coords[v][0]},{coords[v][1]}" for v in square)
            lines.append(f'<polygon points="{points}" fill="{tone}" opacity=".12"/>')
            for x, y in zip(square, square[1:] + square[:1]):
                dash = '' if {x, y} <= set(pins[side]) else ' stroke-dasharray="4 6"'
                u, v = coords[x], coords[y]
                lines.append(f'<path d="M{u[0]} {u[1]}L{v[0]} {v[1]}" stroke="{tone}" '
                             f'stroke-width="3" stroke-linecap="round"{dash}/>')
    for i, (x, y) in coords.items():
        goal = int(record["board"], 16) >> i & 1
        a, b = i in lit["a"], i in lit["b"]
        tone = "url(#split)" if a and b else MINT if a else AMBER if b else "#10293b"
        stroke = "#fff9ea" if a or b else "#ffe096" if goal else "#497180"
        ink = "#081e32" if a or b else "#fff" if goal else "#a7c5d1"
        lines.append(f'<g transform="translate({x} {y})" data-lamp="{i}">')
        if a or b:
            lines.append(f'<circle r="31" stroke="{tone}" stroke-width="2" fill="#0b283d" stroke-opacity=".55"/>')
        lines.append(f'<circle r="{26 if goal else 20}" fill="{tone}" stroke="{stroke}" stroke-width="2"/>')
        if i in pins["a"]:
            lines.append('<circle cy="-24" r="6" fill="white" stroke="#10293b" stroke-width="2"/>')
        elif i in pins["b"]:
            lines.append('<path d="M0 -32l8 8-8 8-8-8z" fill="white" stroke="#10293b" stroke-width="2"/>')
        elif a or b:
            lines.append('<circle r="22" stroke="#10293b" stroke-width="1.5" stroke-dasharray="3 3" fill="none"/>')
        lines.append(f'<text fill="{ink}" font-family="monospace" font-size="{21 if goal else 16}" '
                     f'font-weight="bold" text-anchor="middle" y="{7 if goal else 6}">{i}</text></g>')
    return "\n".join(lines + ["</svg>"]) + "\n"


def plates():
    return {f"atlas/lights/boards/{key}.svg": plate(key, play("0357", a, b))
            for key, (a, b) in STATES.items()}

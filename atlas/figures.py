"""Draw the actual finite graphs and two small diagrams in a fixed coordinate system."""

from math import cos, pi, sin

EXAMPLES = ((21, (1, 6)), (21, (1, 8)), (38, (1, 7, 11)), (38, (1, 8, 12)))
INK = "#153b3b"
GREEN = "#097769"
RUST = "#c2522e"


def svg(width, height, content, title):
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
        f'viewBox="0 0 {width} {height}" role="img"><title>{title}</title>{content}</svg>\n'
    )


def circle(x, y, r, fill, extra=""):
    return f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{fill}" {extra}/>'


def graph(i, labels=True):
    n, steps = EXAMPLES[i]

    def xy(v, r=137):
        angle = 2 * pi * v / n
        return 170 + r * sin(angle), 170 - r * cos(angle)

    data = ""
    for j, jump in enumerate(steps):
        color = (INK, GREEN, "#539a90")[j]
        weight = (2.0, 1.65, 1.3)[j] if n == 21 else (1.7, 1.1, 1.05)[j]
        lines = ""
        for v in range(n):
            x, y = xy(v)
            u, w = xy((v + jump) % n)
            lines += f"M{x:.2f},{y:.2f}L{u:.2f},{w:.2f}"
        data += f'<path d="{lines}" stroke="{color}" stroke-width="{weight}" fill="none"/>'
    for v in range(n):
        x, y = xy(v)
        data += circle(
            x, y, 5.2 if n == 21 else 4.1, RUST if not v else INK, 'stroke="#fcfbf7" stroke-width="1.5"'
        )
        if labels and (n == 21 or v % 2 == 0):
            x, y = xy(v, 156)
            data += (
                f'<text x="{x:.2f}" y="{y + 3.4:.2f}" font-family="monospace" font-size="10.5" '
                f'fill="#526964" text-anchor="middle">{v}</text>'
            )
    return data


def plate(columns=4):
    # No external fonts, scripts or images. The explicit background works in dark GitHub themes.
    width, height = 300 * columns, 345 * (4 // columns)
    body = f'<rect width="{width}" height="{height}" fill="#f6f7f1" rx="12"/>'
    for i, (n, steps) in enumerate(EXAMPLES):
        row, col = divmod(i, columns)
        center = 150 + 300 * col
        body += f'<g transform="translate(0 {row * 345})">'
        body += f'<g transform="translate({center - 139.4} 1) scale(.82)">{graph(i, False)}</g>'
        legend = "  ".join(f"±{j}" for j in steps)
        body += (
            f'<text x="{center}" y="282" font-family="serif" font-size="22" text-anchor="middle" '
            f'fill="{INK}">ℤ / {n}ℤ  ·  {legend}</text><text x="{center}" y="313" font-family="monospace" '
            f'font-size="16" fill="{GREEN}" text-anchor="middle">{len(steps) * n} EDGES</text></g>'
        )
    return svg(width, height, body, "Four extremal abelian Cayley graphs of line diameter three")


def ring_graph():
    """Eleven copies of K5, each with one edge replaced by two half-edges to its neighbors."""
    vertices = []
    edges = []
    offsets = [(-1, -0.33), (1, -0.33), (0, -1.05), (0.64, 0.88), (-0.64, 0.88)]
    for b in range(11):
        a = (b / 11 - 0.25) * 2 * pi
        for x, y in offsets:
            vertices.append(
                (
                    219 + (168 + 33 * y) * cos(a) - 33 * x * sin(a),
                    219 + (168 + 33 * y) * sin(a) + 33 * x * cos(a),
                )
            )
        for i in range(2, 5):
            edges.extend((b * 5 + j, b * 5 + i) for j in range(i))
        edges.append(tuple(sorted((b * 5 + 1, (b + 1) % 11 * 5))))
    parts = []
    focus = {0, 2, 3, 5, 7, 8}
    for u, v in edges:
        x, y = vertices[u]
        s, t = vertices[v]
        selected = u in focus and v in focus
        color = RUST if selected else GREEN if u // 5 != v // 5 else "#64968c"
        parts.append(
            f'<path data-edge="{u}-{v}" d="M{x:.2f} {y:.2f}L{s:.2f} {t:.2f}" stroke="{color}" stroke-width="{3.6 if selected else 2}"/>'
        )
    parts.extend(
        circle(x, y, 5.5, RUST if i in focus else INK, 'stroke="white"') for i, (x, y) in enumerate(vertices)
    )
    parts.append(
        f'<text x="219" y="226" font-family="serif" font-size="72" text-anchor="middle" fill="{INK}">55</text>'
    )
    parts.append(
        f'<text x="219" y="257" font-family="monospace" font-size="15" text-anchor="middle" fill="{GREEN}">δ = 4  ·  ω = 4</text>'
    )
    return "".join(parts)


def challenge_plate():
    return svg(
        438,
        438,
        '<rect width="438" height="438" rx="13" fill="#f4f7f2"/>' + ring_graph(),
        "A connected 4-regular claw-free graph on 55 vertices with no six-clique",
    )


def miniature(lab):
    if lab == "clique":
        return svg(
            320,
            220,
            f'<g transform="translate(55 4) scale(.48)">{ring_graph()}</g>',
            "Eleven linked blocks on 55 vertices",
        )
    if lab == "cayley":
        return svg(
            320,
            220,
            f'<g transform="translate(41 -9) scale(.7)">{graph(2, False)}</g>',
            "A 38-vertex Cayley graph",
        )
    if lab == "cube":
        data = ""
        points = [
            (
                51 + 110 * (i & 1) + 56 * ((i >> 1) & 1) + 46 * ((i >> 3) & 1),
                86 + 94 * ((i >> 2) & 1) - 53 * ((i >> 1) & 1) + 8 * ((i >> 3) & 1),
            )
            for i in range(16)
        ]
        for i, (x, y) in enumerate(points):
            for j in (1, 2, 4, 8):
                if i & j:
                    u, v = points[i ^ j]
                    data += f'<path d="M{x} {y}L{u} {v}" stroke="{GREEN}" stroke-width="1.6"/>'
        for i, (x, y) in enumerate(points):
            data += circle(x, y, 5, "white" if not i else RUST if i & 8 else INK, f'stroke="{INK}"')
        return svg(320, 220, data, "The four-cube with one missing vertex")
    # Exact integer p=1 profile, k=4, m=6.
    points = [(16 + 12 * a, 168 - 13 * ((a % 6) * (6 - a % 6))) for a in range(25)]
    path = " ".join(f"{x},{y}" for x, y in points)
    curve = f'<polyline points="{path}" stroke="{GREEN}" stroke-width="2" fill="none"/>'
    return svg(
        320,
        220,
        curve + "".join(circle(x, y, 5 if y == 51 else 3.25, RUST if y == 51 else INK) for x, y in points),
        "A balanced partition profile with four tied maximizers",
    )

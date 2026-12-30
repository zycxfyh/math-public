"""A small reader illustration drawn from the same two walks as the fold."""
from itertools import accumulate
from math import cos, pi, sin

from .check import reflect, route

A, B, PAPER, GOLD = "#80ecd0", "#ffa778", "#f8f8e9", "#ffda80"


def _xy(x, y):
    return f"{x:.2f},{y:.2f}"


def _letter(x, y, word, size, color=PAPER, extra=""):
    return (f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" '
            f'text-anchor="middle" {extra}>{word}</text>')


def _dial(center, name, path, color):
    def point(i, r=104):
        angle = i * 2 * pi / 21
        return (r * sin(angle), -r * cos(angle))

    def ticks(i):
        return "M" + _xy(*point(i, 119)) + "L" + _xy(*point(i, 128 if i % 3 == 0 else 123))

    edges = " ".join(_xy(*point(i)) for i in path)
    yield f'<g transform="translate({center} 162)">'
    yield f'<path d="{" ".join(map(ticks, range(21)))}" stroke="#7293a0" stroke-width="2"/>'
    yield '<circle r="104" fill="#0b2634" stroke="#4c717b" stroke-width="1.5"/>'
    # Keep the route visible even in clients that disable animation.
    yield f'<polyline points="{edges}" fill="none" stroke="{color}" stroke-width="4" stroke-linejoin="round"/>'
    for i in range(21):
        x, y = point(i)
        chosen = i in path
        fill = color if chosen else "#618793"
        yield (f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{6 if chosen else 3}" '
               f'fill="{fill}" stroke="#0b2634" stroke-width="1.6"/>')
    yield f'<circle cy="-104" r="11" stroke="{color}" stroke-width="2" fill="none"/>'
    yield f'<polyline class="run {name}" opacity="0" pathLength="1" points="{edges}" fill="none" stroke="white" stroke-width="4"/>'
    yield _letter(0, -119, "0", 20, PAPER, 'stroke="#0b2634" stroke-width="7" paint-order="stroke"')
    yield _letter(0 if name == "A" else -6, 18, name, 52, color,
                  'font-style="italic" stroke="#0b2634" stroke-width="10" paint-order="stroke"')
    yield '</g>'


def fold_plate():
    """A seven-step return on A and the paired return on B, question 22."""
    q = reflect(7, 22)
    first = "+" * q["k"]
    a = route(first, q["q"])["a"]
    b = route(first, q["other"])["b"]
    hit, wall = q["hit"], q["wall"]
    before = q["heights"]
    after = list(accumulate((1 if x == "+" else -1 for x in q["other"]), initial=0))
    if a[-1] or b[-1] or any(u + v != 2 * wall for u, v in zip(before[hit:], after[hit:])):
        raise ArithmeticError("the two pictured walks must pair and return")
    # The group origin is the line of reflection. All coordinates are exact
    # except for the final rounding of points on the 21-mark dials.
    def x(i):
        return 327 + 64 * i

    def y(h):
        return (wall - h) * 27

    def curve(row, lo, hi, color, attr=""):
        pts = " ".join(f"{x(i)},{y(row[i])}" for i in range(lo, hi+1))
        return f'<polyline points="{pts}" stroke="{color}" fill="none" stroke-width="5" {attr}/>'

    def dots(row, lo, hi, color):
        return "".join(f'<circle cx="{x(i)}" cy="{y(row[i])}" r="6" fill="{color}" '
                       f'stroke="#102837" stroke-width="2"/>' for i in range(lo, hi+1))

    content = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1140 324" width="1140" height="324" '
        'font-family="Georgia,serif" stroke-linejoin="round" stroke-linecap="round">',
        '<title>A seven-step walk home on each clock. Reflect the second row after step three.</title>',
        '<defs><linearGradient id="sky" x2="1" y2=".22">'
        '<stop stop-color="#0c3442"/><stop offset=".56" stop-color="#081c2c"/>'
        '<stop offset="1" stop-color="#322835"/></linearGradient></defs>',
        '<style>',
        '@media (prefers-reduced-motion:no-preference){',
        '.swing{animation:fold 4.5s ease-in-out}',
        '.run{stroke-dasharray:.08 .92;animation:trace 1.6s ease-in-out both}',
        '.B{animation-delay:2.6s}',
        '@keyframes fold{0%,28%{transform:scaleY(-1)}69%,100%{transform:scaleY(1)}}',
        '@keyframes trace{0%{stroke-dashoffset:.08;opacity:0}18%,80%{opacity:1}100%{stroke-dashoffset:-.92;opacity:0}}',
        '}</style>',
        '<rect width="1140" height="324" fill="url(#sky)" rx="20"/>',
        '<g transform="translate(0 162)">',
        *[f'<path d="M{x(i)} -119V119" stroke="#254452" stroke-width="1.4" stroke-dasharray="2 7"/>'
          for i in range(8)],
        f'<path d="M308 0H830" stroke="{GOLD}" stroke-width="2" stroke-dasharray="7 9"/>',
        _letter(415, -15, "Q = 1", 22, GOLD, 'font-style="italic"'),
        _letter(327, 64, "0", 22), _letter(519, -21, "3", 22),
        _letter(775, 36, "7", 22),
        curve(before, 0, hit, PAPER), dots(before, 0, hit-1, PAPER),
        f'<path d="M{x(hit)} 0L{x(7)} -108V108Z" fill="#efa876" fill-opacity=".045"/>',
        curve(before, hit, 7, A), dots(before, hit+1, 7, A),
        _letter(814, -98, "+5", 29, A), _letter(814, 116, "−3", 29, B),
        '<g class="swing">', curve(after, hit, 7, B), dots(after, hit+1, 7, B), '</g>',
        f'<circle cx="{x(hit)}" r="14" fill="#0a2230" stroke="{GOLD}" stroke-width="2"/>',
        f'<circle cx="{x(hit)}" r="6" fill="{GOLD}"/>',
        '</g>', *_dial(153, "A", a, A), *_dial(987, "B", b, B), '</svg>'
    ]
    return "\n".join(content) + "\n"

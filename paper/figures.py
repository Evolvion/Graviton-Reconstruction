"""Rebuild the two vector figures with ReportLab and the Appendix F data."""
from math import cosh, erfc, exp, factorial, fsum, pi, sin, sqrt
from pathlib import Path
import sys

from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from checks.null import check_null_area

pdfmetrics.registerFont(TTFont("Vera", "Vera.ttf"))
pdfmetrics.registerFont(TTFont("Bold", "VeraBd.ttf"))
INK, SEA, RED, GRID, MUTED = map(HexColor,
    ("#123449", "#006862", "#A34318", "#D7E0E2", "#415764"))


def figure(name, title, size):
    c = Canvas(str(HERE / (name + ".pdf")), pagesize=size, invariant=1)
    c.setTitle(title)
    c.setAuthor("Jan Vorel")
    c.setLineCap(1)
    return c


def label(c, x, y, text, color=INK, align="left", size=8, bold=False):
    name = "Bold" if bold else "Vera"
    glyphs = pdfmetrics.getFont(name).face.charToGlyph
    if any(not glyphs.get(ord(ch)) for ch in text):
        raise ValueError(f"Missing glyph in {text!r}")
    c.setFont(name, size)
    c.setFillColor(color)
    put = {"left": c.drawString, "center": c.drawCentredString, "right": c.drawRightString}
    put[align](x, y, text)


def segment(c, x, y, u, v, color=GRID, width=.45, dash=()):
    c.setLineWidth(width)
    c.setStrokeColor(color)
    c.setDash(list(dash))
    c.line(x, y, u, v)
    c.setDash([])


def dot(c, x, y, color=RED, radius=1.95):
    c.setFillColor(color)
    c.circle(x, y, radius, fill=1, stroke=0)


def axes(c, bounds, xticks, yticks):
    x0, y0, x1, y1 = bounds
    lo, hi = yticks[0][0], yticks[-1][0]

    def x(v):
        return x0 + (x1-x0)*v/xticks[-1]

    def y(v):
        return y0 + (y1-y0)*(v-lo)/(hi-lo)

    for tick in xticks:
        segment(c, x(tick), y0, x(tick), y1)
        label(c, x(tick), y0-11, str(tick), MUTED, "center")
    for value, tick in yticks:
        segment(c, x0, y(value), x1, y(value))
        label(c, x0-6, y(value)-2.8, tick, MUTED, "right")
    segment(c, x0, y0, x1, y0, MUTED, .65)
    segment(c, x0, y0, x0, y1, MUTED, .65)
    return x, y


def curve(c, x, y, f, end, color=SEA):
    path = c.beginPath()
    path.moveTo(x(0), y(f(0)))
    for i in range(1, 481):
        v = end*i/480
        path.lineTo(x(v), y(f(v)))
    c.setLineWidth(1.45)
    c.setStrokeColor(color)
    c.drawPath(path)


def entropy(x):
    # Taylor expansion near zero avoids cancellations in the closed form.
    if x < 1:
        return fsum(1890*(-1)**j*2**(2*j+7)*x**(2*j)/factorial(2*j+8)
                    for j in range(12))
    return 630/x**4*(2*x*x/15-1+3/x**2*(1-(sin(x)/x)**2))


def plane_wave():
    c = figure("null", "Rotating polarization in four dimensions", (248, 156))
    x, y = axes(c, (19, 26, 242, 130), (0, 3, 6, 9, 12),
                [(0, "0"), (3, "3"), (6, "6"), (7, "7")])
    segment(c, x(0), y(7), x(12), y(7), RED, 1, (4, 3))
    curve(c, x, y, entropy, 12)
    for i, area in enumerate(check_null_area()):
        dot(c, x(i*1.5), y(area))
    segment(c, 5, 147, 16, 147, SEA, 1.5)
    label(c, 20, 144, "Entropy", SEA)
    dot(c, 73, 147)
    label(c, 79, 144, "Area deficit", RED)
    segment(c, 143, 147, 154, 147, RED, 1, (3, 2))
    label(c, 159, 144, "Leading area", RED)
    label(c, 130, 2, "Frequency × radius", align="center")
    c.save()


def orbit():
    c = figure("orbit", "Two quadrupoles along their modular orbits", (502, 172))

    def gap(t):
        w = 1/cosh(t/2)**2
        return w*(10+4*w+w*w)/15

    label(c, 5, 162, "(a)  Deficit / initial deficit", bold=True, size=9)
    x, y = axes(c, (29, 28, 230, 143), (0, 2, 4, 6),
                [(.7, "7/10"), (1, "1"), (1.75, "7/4")])
    curve(c, x, y, lambda t: 1.75-.75*gap(t), 6)
    curve(c, x, y, lambda t: .7+.3*gap(t), 6, RED)
    dot(c, x(0), y(1), INK)
    label(c, x(4.4), y(1.58), "Tensor", SEA)
    label(c, x(4.4), y(.81), "Vector", RED)
    label(c, 130, 2, "Absolute modular rapidity", align="center")
    label(c, 264, 162, "(b)  Tensor deficit / entropy", bold=True, size=9)
    x, y = axes(c, (288, 28, 494, 143), (0, 1, 2, 3, 4),
                [(4/7, "4/7"), (1, "1")])
    curve(c, x, y, lambda t: 1-3*gap(t)/7, 4)
    prob = erfc(1/sqrt(2))/2
    eff = (exp(-1)/prob+(1-exp(-.5))**2/(.5-prob))/pi
    optimum = 8192/(1225*pi*pi)
    for level, name, color in [(optimum, "Optimal", INK), (optimum*eff, "Four bins", RED)]:
        lo, hi = 0., 4.
        for _ in range(60):
            mid = (lo+hi)/2
            if 1-3*gap(mid)/7 < level:
                lo = mid
            else:
                hi = mid
        segment(c, x(0), y(level), x(4), y(level), color, .9, (3, 2))
        segment(c, x(mid), y(4/7), x(mid), y(level), color, .65)
        dot(c, x(mid), y(level), color)
        label(c, x(3.92), y(level)+3.3, name, color, "right", 7.6)
    label(c, 391, 2, "Absolute modular rapidity", align="center")
    c.save()


if __name__ == "__main__":
    plane_wave()
    orbit()

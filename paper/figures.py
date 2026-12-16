"""Regenerate the vector figures for diamond.tex with ReportLab 4."""

from math import atan2, cos, sin
from pathlib import Path

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas


FIG = Path(__file__).resolve().parent / "figures"
INK = "#153652"
GRAY = "#53697B"
AQUA = "#006F76"
GOLD = "#AB4C15"
LIGHT = "#D4DFE6"
PALE = "#EBF6F5"
SAND = "#FFF3E2"


def canvas(name, height):
    FIG.mkdir(exist_ok=True)
    c = Canvas(str(FIG / (name + ".pdf")), pagesize=(482, height),
               invariant=True, pageCompression=1)
    c.setTitle(name)
    c.setAuthor("Diamond dimerization entropy project")
    c.setLineCap(1)
    c.setLineJoin(1)
    return c


def label(c, x, y, s, size=10, color=INK, font="Helvetica", align="center"):
    c.setFillColor(HexColor(color))
    c.setFont(font, size)
    method = {"center": c.drawCentredString, "left": c.drawString,
              "right": c.drawRightString}
    method[align](x, y, s)


def line(c, start, end, color=GRAY, width=0.8, dashed=False):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.setDash([3, 3] if dashed else [])
    c.line(*start, *end)
    c.setDash([])


def arrow(c, a, b, color=INK, width=1):
    line(c, a, b, color, width)
    t = atan2(a[1] - b[1], a[0] - b[0])
    for d in (-0.46, 0.46):
        line(c, b, (b[0] + 5 * cos(t + d), b[1] + 5 * sin(t + d)), color, width)


def disk(c, x, y, r=2.5, color=INK, filled=True):
    c.setFillColor(HexColor(color if filled else "#FFFFFF"))
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(1)
    c.circle(x, y, r, stroke=1, fill=1)


def reflection():
    c = canvas("reflection", 157)
    line(c, (241, 7), (241, 150), LIGHT)
    for x, doubled in [(119, False), (363, True)]:
        label(c, x, 145, "Reflected coupling" if doubled else "Original cubic stack",
              size=11, font="Helvetica-Bold")
        for direction in [1, -1]:
            positive = doubled or direction > 0
            color = AQUA if positive else GOLD
            a, b = x - 64, x + 64
            edge_y = 77 + direction * 48
            c.setFillColor(HexColor(PALE if positive else SAND))
            c.rect(a, min(edge_y, 77), b-a, 48, stroke=0, fill=1)
            line(c, (a, 77), (a, edge_y), color, 1.2)
            line(c, (b, 77), (b, edge_y), color, 1.2)
            line(c, (a, edge_y), (b, edge_y), color, 1.2)
            arrow(c, (a+16, 77+10*direction), (a+16, 77+37*direction), color, 1.3)
            label(c, x+8, 77+24*direction-3, "positive layers" if positive else "negative layers",
                  10, color, "Helvetica-Bold")
            if doubled:
                label(c, x, edge_y+(4 if direction == 1 else -11), "e", 12,
                      color, "Times-Italic")
            else:
                label(c, x, edge_y+(4 if direction == 1 else -11),
                      "upper data" if direction == 1 else "lower data", 9, GRAY)
        line(c, (x-99, 77), (x+99, 77), INK, 1.3)
        for i in range(-5, 6):
            inside = abs(i) <= 3
            disk(c, x+18*i, 77, 3.3, INK if inside else GRAY, i in {-5,-1,2})
        label(c, x+104, 73, "o", 12, GRAY, "Times-Italic", "left")
        label(c, x-105, 73, "o", 12, GRAY, "Times-Italic", "right")
        label(c, x, 2, "Opposite signs at the same mask x" if not doubled
              else "Same sign and shared mask x", 9.5)
    c.save()


def corner():
    c = canvas("corner", 167)
    line(c, (241, 7), (241, 161), LIGHT)
    label(c, 115, 154, "Feasible mean slopes", 11, INK, "Helvetica-Bold")
    label(c, 363, 154, "Bottom of the modified corner", 11, INK, "Helvetica-Bold")
    ox, oy, k = 115, 33, 95
    tri = c.beginPath()
    tri.moveTo(ox-k, oy)
    tri.lineTo(ox, oy+k)
    tri.lineTo(ox+k, oy)
    tri.close()
    c.setFillColor(HexColor(PALE))
    c.setStrokeColor(HexColor(AQUA))
    c.setLineWidth(1.1)
    c.drawPath(tri, fill=1, stroke=1)
    arrow(c, (ox, oy-3), (ox, oy+k+13), GRAY, 0.8)
    arrow(c, (ox-k-8, oy), (ox+k+13, oy), GRAY, 0.8)
    for dx, text in [(-1, "-1"), (0, "0"), (1, "1")]:
        label(c, ox+k*dx, oy-12, text, 9, GRAY)
    label(c, ox+10, oy+k+7, "p", 12, INK, "Times-Italic")
    label(c, ox+k+17, oy-3, "j", 12, INK, "Times-Italic")
    label(c, ox-5, oy+k-1, "1", 9, GRAY, align="right")
    disk(c, ox, oy+k/4, 2.4, AQUA)
    label(c, ox-5, oy+k/4-3, "flat", 9, AQUA, align="right")
    line(c, (ox-k/2, oy+k/2), (ox+k/2, oy+k/2), GRAY, .7, True)
    label(c, ox-k/2-5, oy+k/2-3, "p = 1/2", 9, GRAY, align="right")
    start = (ox+5*k/12, oy+k/2)
    line(c, start, (ox+k/2, oy+k/2), GOLD, 3.8)
    line(c, (start[0]+4,start[1]+4), (183,109), GOLD)
    label(c, 183, 114, "j ≥ 5/12", 9, GOLD, "Helvetica-Bold")
    label(c, 115, 3, "All limit points lie on the orange segment.", 9.5)
    # Magnify the bottom near the kink. The horizontal unit is rho.
    x0, y0, scale = 363, 116, 395
    def p(x, y):
        return x0 + scale*x, y0 + scale*y
    line(c, p(0,-.215), p(0,.054), LIGHT)
    line(c, p(-.255,0), p(.255,0), LIGHT)
    line(c, p(-.211,-.211), p(0,0), GRAY, 1.1, True)
    line(c, p(0,0), p(.25,0), GRAY, 1.1, True)
    line(c, p(-.211,-.211), p(-1/12,-1/12), AQUA, 1.7)
    line(c, p(1/12,0), p(.25,0), AQUA, 1.7)
    line(c, p(-1/12,-1/12), p(1/12,0), GOLD, 2.4)
    for x,y,txt in [(-1/12,-1/12,"-1/12"), (1/12,0,"1/12")]:
        line(c, p(x,y), p(x,-.213), LIGHT, 0.9, True)
        disk(c,*p(x,y),2.2,GOLD)
        label(c, p(x,y)[0], 21, txt, 9, GRAY)
    label(c, 288, 89, "slope 1", 9.5, AQUA)
    label(c, 433, 123, "slope 0", 9.5, AQUA)
    label(c, x0+33, 78, "slope 1/2", 9.5, GOLD, "Helvetica-Bold")
    line(c, (x0+17,88), p(.012,-.045), GOLD)
    label(c, 363, 3, "Coordinates scaled by the corner depth.", 9.5)
    c.save()


if __name__ == "__main__":
    reflection()
    corner()

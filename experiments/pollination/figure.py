"""Rebuild the supplementary vector graphic from aggregate tables only."""

import csv
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "figures/pollination"
OUT.mkdir(exist_ok=True, parents=True)


def rows(name):
    with (ROOT / "data/pollination" / (name + ".csv")).open(encoding="utf8") as f:
        return list(csv.DictReader(f))


c = Canvas(str(OUT / "pollination_evidence.pdf"), pagesize=(550, 402), invariant=True)
c.setTitle("Flower outcomes, visit counts and assignment")
ink = "#193C54"
teal = "#007C71"
light = "#E9F1F4"
gray = "#526F7D"
gold = "#AB4E29"


def label(x, y, s, size=9, col=ink, weight=0, align=0):
    c.setFillColor(HexColor(col))
    c.setFont("Helvetica-Bold" if weight else "Helvetica", size)
    [c.drawString, c.drawCentredString, c.drawRightString][align](x, y, str(s))


def line(x, y, u, v, col=light, w=1):
    c.setStrokeColor(HexColor(col))
    c.setLineWidth(w)
    c.line(x, y, u, v)


def dot(x, y, col=teal, r=3):
    c.setFillColor(HexColor(col))
    c.circle(x, y, r, fill=1, stroke=0)


def title(x, y, s, text):
    label(x, y, s, 13, teal, 1)
    label(x + 16, y, text, 11.4, ink, 1)


def pct(v):
    return f"{float(v) * 100:.1f}%"


title(2, 385, "a", "Fruit set on new plants in 2018")
label(2, 368, "Fruit per watched flower, with sample sizes", 9, gray)
cs = ["Blue Rose", "Powder Blue", "Snowchaser"]
rates = {
    (r["cultivar"], int(r["visits"])): r
    for r in rows("dose")
    if r["sample"] == "future"
}
for j in (1, 2, 3):
    x = 62 + j * 55
    label(x, 348, str(j) + " visit" + ("s" if j > 1 else ""), 9, gray, 1, 1)
    for i, g in enumerate(cs):
        r = rates[g, j]
        y = 320 - 40 * i
        if j == 1:
            label(2, y - 3, g, 9.5, ink, 1)
        label(x, y, pct(r["rate"]), 11, teal, 1, 1)
        label(x, y - 12, r["set"] + " / " + r["n"], 8.7, gray, 0, 1)
line(2, 340, 251, 340)
title(277, 385, "b", "Does the 2017 choice transfer?")
label(277, 368, "Expected fruit per pair in held-out cells", 9, gray)
primary = [
    r for r in rows("contrasts") if r["sample"] == "future" and r["primary"] == "1"
]
plans = [("Chosen   3 + 1", primary[0]["assigned"], teal)] + [
    (name, r["alternative"], ink)
    for name, r in zip(
        ["Reverse  1 + 3", "Equal       2 + 2", "Extra       3 + 3"], primary
    )
]
for i, (name, yield_, color) in enumerate(plans):
    y = 336 - 27 * i
    label(277, y - 3, name, 9.4, color, 1)
    line(358, y, 499, y, light, 6)
    line(358, y, 358 + 70.5 * float(yield_), y, color, 6)
    label(546, y - 3, f"{float(yield_):.3f}", 9.5, color, 1, 2)
label(277, 225, "Visits listed as Snowchaser + Blue Rose", 9, gray)
line(2, 209, 546, 209)
title(2, 188, "c", "How much depends on which plants were observed?")
label(
    2,
    169,
    "Change in fruit set from one to three visits, both years, percentage points",
    9,
    gray,
)
d = [
    r
    for r in rows("matched_cells")
    if r["matching"] == "plant_day"
    and r["sample"] == "all"
    and r["low"] == "1"
    and r["high"] == "3"
]


def X(u):
    return 269 + 466 * u


for k in [-30, -20, -10, 0, 10, 20, 30]:
    x = X(k / 100)
    line(x, 57, x, 146, gray if k == 0 else light, 0.8)
    label(x, 44, str(k), 8.7, gray, 0, 1)
label(545, 149, "Matched flowers", 8.8, gray, 1, 2)
for i, r in enumerate(d):
    y = 130 - i * 30
    label(2, y - 3, r["cultivar"], 9.5, ink, 1)
    dot(X(float(r["pooled"])), y + 4, gold, 3.1)
    line(X(float(r["lo95"])), y - 4, X(float(r["hi95"])), y - 4, teal, 1.4)
    dot(X(float(r["fixed"])), y - 4, teal, 3.1)
    label(545, y - 3, r["used"] + " / " + r["eligible"], 9.5, ink, 0, 2)
dot(6, 22, gold)
label(15, 19, "All eligible flowers", 9, ink, 1)
dot(125, 22, teal)
label(134, 19, "Within plant and day, with 95% plant-bootstrap intervals", 9, ink, 1)
label(
    2,
    3,
    "Only plants observed at both doses on the same day contribute to the matched estimates.",
    9,
    gray,
)
c.save()

"""Regenerate the projected Borromean bands used on the collection cover."""
from math import sqrt
from pathlib import Path

import reportlab
from reportlab import rl_config
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas


def draw_cover(output):
    # Each pair has two crossings. Give all crossings of that pair to
    # one band, with the three choices cyclic.
    radius = 91
    low = 198 - 57 * sqrt(3)
    centers = [(168, 198), (111, low), (225, low)]
    paints = [("#143957", "#2B628B", "#7DA9C6"),
              ("#005D57", "#0B8A79", "#81CCBD"),
              ("#833919", "#BC5830", "#EBA478")]
    # A dynamic default keeps the text-free drawing free of font resources.
    font_path = Path(reportlab.__file__).parent / "fonts" / "Vera.ttf"
    pdfmetrics.registerFont(TTFont("Vera", str(font_path)))
    rl_config.useA85 = 0
    doc = canvas.Canvas(str(output), pagesize=(336, 300), invariant=1,
                        initialFontName="Vera", pageCompression=1)
    doc.setTitle("A diagram of three Borromean bands")
    doc.setAuthor("Links of Surfaces")

    def circle(i):
        x, y = centers[i]
        edge, face, highlight = paints[i]
        for width, color, delta in [(16, edge, 0),
                                    (13, face, 0), (1.2, highlight, 3.6)]:
            doc.setLineWidth(width)
            doc.setStrokeColor(HexColor(color))
            doc.circle(x, y, radius+delta, stroke=1, fill=0)

    # Use an even-odd clip to leave a narrow white clearance under the
    # next ring. Each band is drawn once, avoiding seams at the crossings.
    for ring in range(3):
        x, y = centers[(ring+1) % 3]
        doc.saveState()
        clip = doc.beginPath()
        clip.rect(0, 0, 336, 300)
        clip.circle(x, y, radius+12)
        clip.circle(x, y, radius-12)
        doc.clipPath(clip, stroke=0, fill=0, fillMode=0)
        circle(ring)
        doc.restoreState()
    doc.showPage()
    doc.save()


if __name__ == "__main__":
    draw_cover(Path(__file__).with_suffix(".pdf"))

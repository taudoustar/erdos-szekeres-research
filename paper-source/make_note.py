"""Run after two XeLaTeX passes. Adds vector diagrams and running heads.
Usage: python make_note.py [destination.pdf]"""
from pathlib import Path
from io import BytesIO
import sys
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pypdf import PdfReader, PdfWriter

INK, GRAY, RED, GREEN, BLUE, LIGHT = map(HexColor, [
    "#162738", "#486071", "#B1452F", "#00675F", "#246299", "#CEDCDF"])
WHITE = HexColor("#FFFFFF")
POS = [(1,1),(1,2),(2,2),(1,3),(1,4),(2,3),(3,3),(1,5),(2,4),(2,5),
       (3,4),(3,5),(4,4),(4,5),(5,5),(2,6),(3,6),(4,6),(5,6),(3,7),
       (4,7),(6,6),(5,7),(6,7),(7,7)]
CHAIN = [3,5,6,8,11,17,20]
chinese = Path("C:/Windows/Fonts/msyh.ttc")
if chinese.exists():
    pdfmetrics.registerFont(TTFont("ZH", str(chinese), subfontIndex=0))
    SANS = "ZH"
else:
    SANS = "Helvetica"

def graph(c, x0, y0, path=False):
    u = 22
    def xy(a, b):
        return x0+u*(a-1), y0+u*(b-1)
    c.setLineWidth(.47)
    c.setStrokeColor(LIGHT)
    c.setFillColor(GRAY)
    c.setFont("Helvetica", 7.8)
    for a in range(1,8):
        c.line(*xy(a, a), *xy(a,7))
        c.line(*xy(1, a), *xy(a,a))
        c.drawCentredString(x0-16, y0+u*(a-1)-2.5, str(a))
        c.drawCentredString(x0+u*(a-1), y0+u*6+13, str(a))
    c.line(*xy(1,1),*xy(7,7))
    c.setFont("Times-Italic",10.5)
    c.drawString(x0+u*6+14, y0+u*6+12, "i")
    c.drawString(x0-17, y0-15, "j")
    if path:
        c.setLineWidth(2.25)
        for s,(a,b) in enumerate(zip(CHAIN,CHAIN[1:])):
            c.setStrokeColor(RED if s<2 else BLUE)
            c.line(*xy(*POS[a]),*xy(*POS[b]))
    for b in range(1,8):
        for a in range(1,b+1):
            x,y=xy(a,b)
            c.setLineWidth(.78)
            if (a,b) not in POS:
                c.setFillColor(WHITE)
                c.setStrokeColor(GRAY)
                c.circle(x, y, 4.8, stroke=1, fill=1)
                continue
            v=POS.index((a,b))
            if path and v not in CHAIN:
                c.setFillColor(LIGHT)
                c.circle(x, y, 3.7, stroke=0, fill=1)
                continue
            color = GREEN if v not in CHAIN else (RED if CHAIN.index(v)<2 else BLUE)
            if v == 6:
                color = INK
            c.setFillColor(color)
            c.circle(x,y,7.3,stroke=0,fill=1)
            c.setFillColor(WHITE)
            c.setFont("Helvetica-Bold",7.25)
            c.drawCentredString(x,y-2.55,str(v))
    if path:
        c.setFillColor(INK)
        c.setFont("Times-Italic", 10)
        c.drawString(x0+u*3.1, y0+u*.90, "R(3,3)")
        xa, xb, yy = x0+u*4.45, x0+u*5.03, y0+u*.9+2.4
        c.setLineWidth(.78)
        c.setStrokeColor(INK)
        c.line(xa,yy,xb,yy)
        c.line(xb,yy,xb-3.3,yy+2.0)
        c.line(xb,yy,xb-3.3,yy-2.0)
        c.setFont("Times-Italic", 10)
        c.drawString(x0+u*5.2, y0+u*.90, "U(3,3)")
        c.setLineWidth(.8)
        c.setStrokeColor(GRAY)
        c.line(x0+u*2.36,y0+u*1.75,x0+u*3.0,y0+u*1.06)

def page(c, w, h, index, n):
    x = 68
    c.setFillColor(GREEN)
    c.setFont(SANS,8.5)
    c.drawString(x,h-43, "离散几何    /    研究草稿" if SANS=="ZH" else "DISCRETE GEOMETRY   /   DRAFT")
    c.setFont("Times-Italic", 10)
    c.setFillColor(GRAY)
    c.drawRightString(w-x,h-43, "ES(n)" if index==1 else "Baek, Conjecture 5")
    c.setLineWidth(.65)
    c.setStrokeColor(LIGHT)
    c.line(x,h-52,w-x,h-52)
    c.line(x,49,w-x,49)
    c.setLineWidth(1.9)
    c.setStrokeColor(GREEN)
    c.line(x,h-52,x+30,h-52)
    c.setFillColor(GRAY)
    c.setFont(SANS,8)
    c.drawString(x,33,"候选证明，尚待独立审查" if SANS=="ZH" else "Proposed proof, pending independent review")
    c.setFont("Helvetica-Bold", 9)
    c.setFillColor(GREEN)
    c.drawRightString(w-x,33, f"{index:02d}   /   {n:02d}")
    if index==6:
        graph(c,119, h-338)
        graph(c,350, h-338, True)
        c.setStrokeColor(LIGHT)
        c.setLineWidth(.5)
        c.line(w/2,h-193,w/2,h-347)
    c.showPage()

def main():
    source = PdfReader("note.pdf")
    assert len(source.pages)==7
    w,h = float(source.pages[0].mediabox.width), float(source.pages[0].mediabox.height)
    data=BytesIO()
    c=Canvas(data,pagesize=(w,h))
    for v in range(7):
        page(c,w,h,v+1,7)
    c.save()
    data.seek(0)
    art=PdfReader(data)
    out=PdfWriter()
    out.clone_document_from_reader(source)
    for a,b in zip(out.pages,art.pages):
        a.merge_page(b)
    dest = sys.argv[1] if len(sys.argv)>1 else "ES-Baek.pdf"
    with open(dest,"wb")as f:
        out.write(f)

if __name__=="__main__":
    main()


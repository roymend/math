"""Regenerate the vector drawings for Links of Surfaces with Python 3 and ReportLab."""
from pathlib import Path
import reportlab
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from reportlab.pdfgen import canvas

out = Path(__file__).resolve().parent / "figures"
out.mkdir(exist_ok=True)

fontroot = Path(reportlab.__file__).parent / "fonts"
for name, fn in [("text", "Vera"), ("bold", "VeraBd")]:
    pdfmetrics.registerFont(TTFont(name, str(fontroot / (fn + ".ttf"))))
ink = "#142F46"
teal = "#00685F"
slate = "#415D72"
rust = "#9C431B"
line = "#A7BFC7"
white = "#FFFFFF"
W = 452

def paper(name, title, height):
    c = canvas.Canvas(str(out / (name + ".pdf")), pagesize=(W, height), pageCompression=1, invariant=1,
                      initialFontName="text")
    c.setTitle(title)
    c.setAuthor("Geometric topology")
    c.setLineCap(1)
    return c

def pen(c, color, width=1):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)

def words(c, x,y, s, font="text", size=10, color=ink):
    c.setFont(font, size)
    c.setFillColor(HexColor(color))
    c.drawCentredString(x, y, s)

def band(c, x,y,r,border,fill):
    for w,col in ((16,white),(11.8,border),(9,fill)):
        pen(c,col,w)
        c.circle(x,y,r,stroke=1,fill=0)

c=paper("annuli","Two annuli in a Hopf link and two split annuli",114)
pen(c,line,.65)
c.line(226,8,226,111)
r=34.0
y=69
d=24.0
band(c,113-d,y,r,ink,"#B9D8EE")
band(c,113+d,y,r,teal,"#A1DED2")
# The blue band goes over at the upper crossing and under at the lower.
c.saveState()
clip=c.beginPath()
clip.rect(0,y,220,114-y)
c.clipPath(clip,stroke=0,fill=0)
band(c,113-d,y,r,ink,"#B9D8EE")
c.restoreState()
band(c,339-47,y,r,ink,"#B9D8EE")
band(c,339+47,y,r,teal,"#A1DED2")
words(c,113,6,"Hopf link of cores", "bold",10.3)
words(c,339,6,"Unlink of cores", "bold",10.3)
c.showPage()
c.save()

c=paper("root","The exterior vertex for two configurations of two spheres",125)
pen(c,line,.65)
c.line(226,5,226,124)

def loop(x,y,r):
    pen(c,teal,1.7)
    c.circle(x,y,r,stroke=1,fill=0)

def root(x,y):
    c.setFillColor(HexColor(rust))
    c.circle(x,y,2.7,stroke=0,fill=1)

def chain(x,idx):
    y=28
    pen(c,teal,1.3)
    c.line(x-54,y,x+54,y)
    for i in (-1,0,1):
        a=x+i*54
        c.setFillColor(HexColor(white))
        pen(c,ink,1.4)
        c.circle(a,y,6.2,stroke=1,fill=1)
        if i==idx: root(a,y)

loop(113,86,33)
loop(113,86,16)
root(59,86)
chain(113,-1)
loop(339-38,86,29)
loop(339+38,86,29)
root(339,86)
chain(339,0)
words(c,113,3,"Nested spheres", "bold",10)
words(c,339,3,"Side by side", "bold",10)
c.showPage()
c.save()

# Rectangular Borromean rings. The drawing on the left uses the projection
# (x,y,z) -> (x-.24*z, y-.30*z), looking from the positive z side.
c=paper("three","Borromean rectangles and the section through the third core",192)
ca,cb,cc="#20558A",teal,rust
pen(c,line,.65)
c.line(226,6,226,188)
c.setLineJoin(1)
def lines(points,col,width,halo=0):
    p=c.beginPath()
    p.moveTo(*points[0])
    for z in points[1:]:
        p.lineTo(*z)
    if halo:
        pen(c,white,width+2*halo)
        c.drawPath(p)
    pen(c,col,width)
    c.drawPath(p)

def project(x,y,z):
    return 113+34*(x-.24*z),102+34*(y-.30*z)
def projectpath(points,col,h):
    lines([project(*p) for p in points],col,4,h)

a=[(-2,-1,0),(2,-1,0),(2,1,0),(-2,1,0),(-2,-1,0)]
b=[(0,-2,-1),(0,2,-1),(0,2,1),(0,-2,1),(0,-2,-1)]
d=[(-1,0,-2),(1,0,-2),(1,0,2),(-1,0,2),(-1,0,-2)]
projectpath(d,cc,0)
projectpath(b,cb,2.2)
projectpath(a,ca,2.2)
def over(x,y,w,h,points,col):
    c.saveState()
    box=c.beginPath()
    box.rect(x,y,w,h)
    c.clipPath(box,stroke=0,fill=0)
    projectpath(points,col,2.2)
    c.restoreState()
for y in (68,136):
    over(98,y-6,13,12,[(0,-2,1),(0,2,1)],cb)
over(96,75,32,13,[(-1,0,2),(1,0,2)],cc)
words(c,193,99,"A","bold",11,ca)
words(c,143,179,"B","bold",11,cb)
words(c,135,107,"C","bold",11,cc)
words(c,113,4,"Projection of the three cores","bold",9.8)
def xz(x,z):
    return 321+34*x,102+34*z
def xyline(p,col,w): lines([xz(x,z) for x,z in p],col,w)
def dot(x,z,col,r=2.65):
    c.setFillColor(HexColor(col))
    c.circle(*xz(x,z),r,stroke=0,fill=1)

xyline([(-2,0),(2,0)],ca,2.1)
xyline([(0,-1),(3,0),(0,1)],cb,2.1)
for t in (-1,1):
    dot(2*t,0,ca)
    dot(0,t,cb)
xyline([(-1,-2),(1,-2),(1,2),(-1,2),(-1,-2)],cc,2.5)
xyline([(.85,-1.48),(1,-1.24),(1.15,-1.48)],cc,1.7)
for k,(x,z,dx,dz) in enumerate([(1,-2/3,9,-13),(1,0,10,-10),(1,2/3,9,6),(-1,0,-9,5)]):
    dot(x,z,white,4.2)
    dot(x,z,ink,2.6)
    xx,yy=xz(x,z)
    words(c,xx+dx,yy+dz,str(k+1),"bold",9,ink)
words(c,260,110,"A","bold",10,ca)
words(c,313,144,"B","bold",10,cb)
words(c,313,55,"B","bold",10,cb)
words(c,321,176,"C","bold",10,cc)
words(c,339,4,"Section by the plane y = 0","bold",9.8)
c.showPage()
c.save()

# The blue edges compare the two sides of a torus. Green edges are collars.
c = paper("paths", "An incidence path and its matrix transports", 149)
blue, pale, mint = "#20558A", "#E6F1FA", "#E3F4F1"
xs = [37+75.6*i for i in range(6)]
nodes = [xs[0], (xs[1]+xs[2])/2, (xs[3]+xs[4])/2, xs[5]]
for i, (a, b) in enumerate(zip(nodes, nodes[1:])):
    pen(c, blue, 1.8)
    c.line(a, 113, b, 113)
    words(c, (a+b)/2, 127, f"Torus {i+1}", "bold", 10, blue)
for i, x in enumerate(xs):
    pen(c, line, 1)
    c.setDash([2, 3])
    c.line(x, 51, nodes[(i+1)//2], 102)
    c.setDash([])
for j, x in enumerate(nodes):
    pen(c, ink, 1.25)
    c.setFillColor(HexColor(white))
    c.circle(x, 113, 11.5, fill=1)
    words(c, x, 109.8, "ABCD"[j], "bold", 9.5)
    words(c, x, 83, "Solid torus" if j in [0, 3] else "Product", "bold", 9.5,
          rust if j in [0, 3] else teal)
for i, (a, b) in enumerate(zip(xs, xs[1:])):
    col = teal if i % 2 else blue
    pen(c, col, 2.2)
    c.line(a, 41, b, 41)
    words(c, (a+b)/2, 18, "Product" if i % 2 else "Surface", "text", 9.1, col)
for i, x in enumerate(xs):
    outside = i in [0, 5]
    pen(c, rust if outside else ink, 1.25)
    c.setFillColor(HexColor("#FCEBDC" if outside else white))
    c.roundRect(x-15, 30, 30, 22, 4.5, fill=1)
    words(c, x, 37.5, f"X{i+1}", "bold", 10)
c.showPage()
c.save()

# Each panel is a transverse section at one boundary circle. At t = 0 the
# two halves of the lower edge are identified by the quotient.
c = paper("collar", "From the cut collar to an interval bundle", 164)
def panel(x, y, w, h, color, border):
    pen(c, border, .85)
    c.setFillColor(HexColor(color))
    c.rect(x, y, w, h, fill=1)

def arrow(x, y, xx, yy, col):
    from math import hypot
    l = hypot(xx-x, yy-y)
    a, b = (xx-x)/l, (yy-y)/l
    pen(c, col, 1.2)
    c.line(x, y, xx, yy)
    c.line(xx, yy, xx-5*a+2.5*b, yy-5*b-2.5*a)
    c.line(xx, yy, xx-5*a-2.5*b, yy-5*b+2.5*a)

light_rust = "#FCEBDC"
words(c, 105, 151, "Before identification", "bold", 10.8)
words(c, 352, 151, "After identification", "bold", 10.8)
for x in [12, 141]:
    panel(x, 53, 57, 54, mint, teal)
    words(c, x+28.5, 78, "Sheet", "bold", 9.5, teal)
panel(69, 53, 72, 54, light_rust, rust)
words(c, 105, 78, "Strip", "bold", 9.5, rust)
pen(c, blue, 2.8)
c.line(12, 107, 69, 107)
c.line(141, 107, 198, 107)
pen(c, rust, 2.8)
c.line(69, 107, 141, 107)
words(c, 105, 118, "Seam annulus", "bold", 9.6, rust)
words(c, 21, 118, "t = 1", "text", 9.1, blue)
words(c, 21, 38, "t = 0", "text", 9.1, ink)
for x, s in [(69, "-1"), (105, "0"), (141, "1")]:
    pen(c, ink, 1)
    c.line(x, 50, x, 56)
    words(c, x, 38, s, "text", 9.1)
arrow(45, 53, 15, 53, ink)
arrow(165, 53, 195, 53, ink)
words(c, 105, 10, "The arrows agree in the quotient.", "text", 9.25)
arrow(213, 81, 243, 81, ink)
words(c, 228, 90, "q", "bold", 10)
panel(306, 37, 45, 88, light_rust, rust)
# The half disk is the collapsed turn about the tip of the slit.
shape = c.beginPath()
shape.moveTo(307, 125)
shape.curveTo(248.34, 125, 248.34, 37, 307, 37)
shape.close()
c.setFillColor(HexColor(light_rust))
pen(c, light_rust, .1)
c.drawPath(shape, stroke=0, fill=1)
pen(c, rust, 2.8)
c.bezier(307, 125, 248.34, 125, 248.34, 37, 307, 37)
c.line(307, 125, 351, 125)
c.line(307, 37, 351, 37)
panel(351, 37, 91, 88, mint, teal)
pen(c, teal, .85)
c.line(351, 37, 351, 125)
pen(c, blue, 2.8)
for y in (37, 125):
    c.line(351, y, 442, y)
pen(c, ink, 1.45)
c.line(307, 81, 442, 81)
arrow(383, 81, 417, 81, ink)
c.setFillColor(HexColor(ink))
c.circle(307, 81, 2.2, stroke=0, fill=1)
words(c, 396.5, 99, "Bundle", "bold", 9.5, teal)
words(c, 396.5, 57, "Bundle", "bold", 9.5, teal)
words(c, 308, 99, "Unused", "bold", 9.5, rust)
words(c, 307, 57, "Rim", "text", 9)
words(c, 352, 10, "The base starts at the vertical join.", "text", 9.25)
c.showPage()
c.save()

# A region with three irreducible factors, two of whose boundary classes vanish.
c = paper("region", "Three annuli and one disk give four maps into the same group", 165)
def ring(x, y, border, fill):
    for w, col in ((12, white), (8, border), (5.8, fill)):
        pen(c, col, w)
        c.circle(x, y, 23, stroke=1, fill=0)

ring(53, 130, ink, "#B9D8EE")
ring(87, 130, teal, "#A1DED2")
c.saveState()
clip = c.beginPath()
clip.rect(0, 130, 160, 34)
c.clipPath(clip, stroke=0, fill=0)
ring(53, 130, ink, "#B9D8EE")
c.restoreState()
ring(237, 130, ink, "#B9D8EE")
pen(c, teal, 1.4)
c.setFillColor(HexColor("#A1DED2"))
c.circle(381, 130, 24, fill=1)
for x, label in [(35, "Torus 1"), (105, "Torus 2"), (237, "Torus 3"), (381, "Sphere 4")]:
    words(c, x, 83, label, "bold", 10)
    end = 226+.43*(x-226)
    arrow(x, 73, end, 33, slate)
panel(114, 3, 224, 29, mint, teal)
words(c, 226, 14, "One complementary region", "bold", 10.6, teal)
c.showPage()
c.save()

"""Generate the two vector schematics using ReportLab 4.4.9."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from pathlib import Path
import reportlab

out = Path(__file__).resolve().parent
fonts = Path(reportlab.__file__).resolve().parent / 'fonts'
for style, fname in [('Book','Vera.ttf'),('Bold','VeraBd.ttf')]:
    pdfmetrics.registerFont(TTFont(style, str(fonts/fname)))
navy='#19354A'
teal='#036D66'
pale='#DDF0EB'
rust='#A34220'
shell='#FBECE2'
grey='#506B7C'
white='#FFFFFF'
blue='#EBF2F6'
def start(file,h):
    global c
    c=canvas.Canvas(str(out/(file+'.pdf')),pagesize=(480,h),invariant=1,initialFontName='Book')
    c.setTitle('Degree-one maps / '+file)
    c.setAuthor('')
    c.setLineJoin(1)
    c.setLineCap(1)
def style(col,fill=white,width=1):
    c.setLineWidth(width)
    c.setStrokeColor(HexColor(col))
    c.setFillColor(HexColor(fill))
def label(x,y,t,color=navy,s=10,b=False):
    c.setFillColor(HexColor(color))
    c.setFont('Bold' if b else 'Book', s)
    c.drawCentredString(x,y,t)
def line(x,y,x2,y2,col=grey,w=1):
    style(col,width=w)
    c.line(x,y,x2,y2)
def hole(x,y,n,r=9):
    style(rust,white,1.2)
    c.circle(x,y,r,fill=1)
    label(x,y-3,str(n),rust,8.5,True)
def cap(x,y,f):
    style(teal,pale,1.15)
    c.roundRect(x,y,28,40,6,fill=1)
    label(x+14,y+17,f,teal,10,True)
start('assembly',170)
label(240,157,'Four pieces before the identifications',navy,10.5,True)
for j in range(4):
    x=60+120*j
    style(navy,blue)
    c.rect(x-25,100,50,40,fill=1)
    hole(x,120,j+1)
    cap(x-53,100,'L')
    cap(x+25,100,'R')
    for side in (-1,1):
        if (side==-1 and j==0) or (side==1 and j==3):continue
        xx=x+side*39
        line(xx-9,105,xx+9,135,rust,1.4)
for x in (120,240,360):
    style(rust)
    c.bezier(x-21,97,x-21,84,x+21,84,x+21,97)
label(240,72,'Remove adjacent caps in pairs and insert cylinders',rust,9.5,True)
style(navy,blue)
c.rect(35,20,410,36,fill=1)
cap(7,18,'L')
cap(445,18,'R')
for x in (140,240,340):
    style(teal,pale)
    c.rect(x-11,20,22,36,fill=1)
    for d in (-5,0,5):
        line(x-8,38+d,x+8,38+d,teal,.65)
for j,x in enumerate((82,190,290,398)):
    hole(x,38,j+1)
label(240,3,'The two outer caps survive all three identifications',navy,10,True)
c.save()

start('tree',138)
style(navy,blue)
c.roundRect(6,29,218,101,14,fill=1)
style(teal,pale,1.25)
c.roundRect(16,49,198,61,30,fill=1)
xs=(43,91,139,187)
for j,x in enumerate(xs):
    if j:line(x-48+13,79.5,x-13,79.5,teal,1.85)
    hole(x,79.5,j+1,13)
label(115,116,'Source',navy,9.4,True)
label(115,34,'A ball enclosing the four holes',teal,8.7,True)
line(230,79.5,250,79.5)
line(245,83,250,79.5)
line(245,76,250,79.5)
style(teal,pale,1.25)
c.roundRect(256,29,218,101,14,fill=1)
for j,x in enumerate((293,341,389,437)):
    if j:line(x-48+13,79.5,x-13,79.5,teal,1.85)
    hole(x,79.5,j+1,13)
label(365,116,'Target',navy,9.4,True)
label(365,34,'Central region P',teal,8.7,True)
label(115,10,'Each tube joins two components.',grey,9)
label(365,10,'The adjusted arcs map into P.',grey,9)
c.save()

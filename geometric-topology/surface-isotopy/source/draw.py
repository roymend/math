from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
import reportlab
out=Path('figures')
out.mkdir(exist_ok=True,parents=True)
for face,file in [('R','Vera.ttf'),('B','VeraBd.ttf')]:
    pdfmetrics.registerFont(TTFont(face,str(Path(reportlab.__file__).parent/'fonts'/file)))
ink,sea,brick,slate,rule,pale,sky = map(HexColor,
    ['#152E43','#00645F','#913D22','#425B6D','#70949E','#EFF7F5','#EEF3F7'])
def page(f,h):
    global c
    c=canvas.Canvas(str(out/(f+'.pdf')),pagesize=(440,h),invariant=1,initialFontName='R')
    c.setTitle(f.replace('-',' ').capitalize())
    c.setCreator('ReportLab')
    c.setAuthor('')
    c.setLineCap(1)
    c.setLineJoin(1)
def txt(x,y,s,size=9,color=ink,font='R',align='c'):
    c.setFont(font,size);c.setFillColor(color)
    assert 0<=x-pdfmetrics.stringWidth(s,font,size)*{'l':0,'r':1,'c':.5}[align] <= 440-pdfmetrics.stringWidth(s,font,size),s
    {'c':c.drawCentredString,'r':c.drawRightString,'l':c.drawString}[align](x,y,s)
def path(pts,color=rule,width=1.05,fill=None,close=False):
    c.setStrokeColor(color);c.setLineWidth(width)
    if fill:c.setFillColor(fill)
    p=c.beginPath()
    for i,q in enumerate(pts):
        if not i:p.moveTo(*q)
        elif len(q)==6:p.curveTo(*q)
        else:p.lineTo(*q)
    if close:p.close()
    c.drawPath(p,fill=int(fill is not None),stroke=(width>0))
def down(x,y,to,color=rule):
    path([(x,y),(x,to+1)],color)
    path([(x-2.8,to+4.8),(x,to),(x+2.8,to+4.8)],color)
def block(x,y,w,h,label,detail,color=sea,bg=pale):
    c.setFillColor(bg);c.rect(x-w/2,y-h,w,h,stroke=0,fill=1)
    c.setStrokeColor(color);c.setLineWidth(1.05);c.line(x-w/2,y,x+w/2,y)
    assert pdfmetrics.stringWidth(label,'B',9.1)<w-7
    assert pdfmetrics.stringWidth(detail,'R',8.7)<w-7
    txt(x,y-13,label,9.1,color,'B')
    txt(x,y-26,detail,8.7,ink)
def route():
    page('route',241)
    block(106,239,210,34,'0.3    Closed surface','One map on two pieces.',ink,sky)
    block(334,239,210,34,'0.4-0.5    Surface with boundary','Lift one map to the cut boundary.',ink,sky)
    path([(106,205),(106,198),(334,198),(334,205)])
    down(220,198,191)
    block(220,189,328,34,'1-2    Boundary equations','Solve directly or isolate an unknown splitting.')
    down(220,155,141)
    block(220,139,328,34,'3-5    Splittings and boundary actions','Reduce to splittings with boundary fixed.')
    down(220,105,91)
    block(220,89,328,34,'6-7    Induction on the ambient region','Choose a distinguished end and set up smaller calls.')
    path([(220,55),(220,46),(106,46),(106,44)])
    path([(220,46),(334,46),(334,44)])
    down(106,44,37);down(334,44,37)
    block(106,35,210,34,'8-12    Hyperbolic piece','Control complexity in a long collar.',ink,sky)
    block(334,35,210,34,'13-16    Annular tests','Control winding at one or two annuli.',ink,sky)
    c.showPage();c.save()
def seam():
    page('seam',160)
    def rect(x,y,w,h,color):
        c.setFillColor(color)
        c.rect(x,y,w,h,fill=1,stroke=0)
    def dot(x,y,color):
        c.setFillColor(color)
        c.circle(x,y,2.1,fill=1,stroke=0)
    for x,title in [(103,'Cut manifold'),(336,'After the identification')]:
        txt(x,150,title,9.6,ink,'B')
        path([(x-101,141),(x+101,141)],rule,.55)
    # Over a collar of a rim, the bottom edge is folded at its midpoint.
    rect(5,111,196,23,sky)
    rect(5,41,49,70,pale)
    rect(152,41,49,70,pale)
    txt(103,119,'Trimmed piece P',8.8,ink)
    path([(5,111),(201,111)],ink,1.15)
    path([(54,111),(152,111)],sea,2.25)
    txt(103,96,'Seam annulus',8.6,sea,'B')
    for x in (54,152):
        path([(x,41),(x,111)],sea,1.1)
    c.setDash(2.5,2.7)
    path([(103,41),(103,88)],rule,.8)
    c.setDash()
    for x,s in [(29.5,'−'),(176.5,'+')]:
        txt(x,78,'Bundle',8.4,sea)
        txt(x,65,s,11,sea,'B')
    path([(5,41),(201,41)],brick,1.65)
    dot(103,41,brick)
    for i in [-1,1]:
        x=103+34*i
        path([(x-4*i,44),(x,41),(x-4*i,38)],brick,1.45)
    txt(103,24,'s = 0',8.5,brick)
    txt(103,6,'Identify the two halves at t = 0',8.5,slate)
    # The same coordinates in a transverse disk, with the slit closed up.
    rect(234,25,202,109,sky)
    rect(253,43,108,72,HexColor('#FFFFFF'))
    rect(361,43,75,72,pale)
    path([(436,115),(253,115),(253,43),(436,43)],ink,1.15)
    path([(361,115),(253,115),(253,43),(361,43)],sea,2.25)
    path([(361,43),(361,115)],sea,1.1)
    path([(298,79),(436,79)],brick,1.65)
    dot(298,79,brick)
    c.setDash(2.5,2.7)
    path([(253,79),(295,79)],rule,.8)
    c.setDash()
    txt(335,121,'P',8.8,ink)
    txt(335,29,'P',8.8,ink)
    txt(307,96,'Unused disk',8.5,slate)
    txt(298,63,'Rim',8.5,brick,'B')
    txt(398,95,'Bundle   +',8.4,sea)
    txt(398,58,'Bundle   −',8.4,sea)
    txt(334,84,'Surface',8,brick)
    txt(335,6,'The two half fibers form one interval',8.5,slate)
    path([(209,79),(226,79)],rule,1.3)
    path([(221,82.5),(226,79),(221,75.5)],rule,1.3)
    c.showPage();c.save()
def switch():
    page('switch',156)
    for x,t in [(105,'Before the switch'),(335,'After the switch')]:
        txt(x,145,t,9.5,ink,'B')
        path([(x-101,136),(x+101,136)],rule,.55)
    def level(x,y,s,co=ink,thin=False):
        path([(x-31,y),(x+31,y)],co,1 if thin else 2.4)
        txt(x+40,y-3,s,8.65,co,'R','l')
    for x in (87,302):
        c.setDash([1.5,2.7]);path([(x,2),(x,21)],slate,.8)
        path([(x,111),(x,130)],slate,.8);c.setDash([])
    def event(x,y,s,asc):
        col=sea if asc else brick
        path([(x,y-9),(x,y+9)],col,1.2)
        path([(x-3,y+5),(x,y+10),(x+3,y+5)],col)
        txt(x-10,y-3,s,8.65,col,'B','r')
    event(87,44,'Ascent D',True);event(87,88,'Descent E',False)
    level(87,66,'H')
    level(302,22,'H cut at D')
    event(302,44,'Descent E',False)
    level(302,66,'H cut at D and E',slate,True)
    event(302,88,'Ascent D',True)
    level(302,110,'H cut at E')
    path([(176,66),(207,66)],slate,1.1)
    path([(202,70),(208,66),(202,62)],slate)
    c.showPage();c.save()
def collar():
    page('collar',122)
    for a,title,arr in [(9,'Opposite turns',[1,1,-1,-1]),(237,'Uniform turns',[1,1,1,1])]:
        txt(a+97,111,title,9.8,ink,'B')
        for h,l in [(89,'Outside'),(21,'Inside')]:
            path([(a,h),(a+194,h)],rule,.8)
            txt(a+97,h+(5 if h>50 else -14),l,8.5,slate)
        for i,d in enumerate(arr):
            x=a+24.25+48.5*i
            for e in (1,-1):
                y=55+e*34
                col=(brick if (a==9 and i in (1,2) and e==1) else (sea if a==237 else ink))
                path([(x,y),(x,55+e*10),(x,55+e*3.5,x+e*d*3.5,55,x+e*d*10,55),(x+24.25*e*d,55)],col,1.8)
        for side in (a,a+194):
            c.setDash([2,3]);path([(side,22),(side,88)],rule,.65);c.setDash([])
    c.showPage();c.save()
def diagonal():
    page('diagonal',140)
    p,d,q,e=(22,26),(135,26),(135,110),(22,110)
    path([p,d,q,e],slate,1,close=True)
    c.setDash([3,2])
    path([p,q],rule,.9)
    c.setDash([])
    path([(89,73),(97,82),(86,78)],rule,0,rule,True)
    for x,y,k,u in [(*p,'P',0),(*d,'D',1),(*q,'Q',0),(*e,'E',1)]:
        c.setFillColor(brick if u else sea)
        c.circle(x,y,8.8,stroke=0,fill=1)
        txt(x,y-3,k,8.5,HexColor('#FFFFFF'),'B')
        txt(x,y+(15 if y>40 else -20),'active' if u else 'inactive',8.0,ink)
    path([(174,7),(174,133)],rule,.5)
    for y,h,r in [(121,'Two joins','The two returns have the same sign.'),(78,'Two pinches','Use the frontier of the punctured torus.'),(35,'One join and one pinch','Compare the two positions of the tube.')]:
        txt(193,y,h,9.2,ink,'B','l')
        txt(193,y-15,r,8.7,slate,'R','l')
    c.showPage();c.save()
def turn():
    page('turn',100)
    for a,n in [(7,0),(239,1)]:
        txt(a+96,88,'Three intersections' if n==0 else 'One intersection',9.3,ink,'B')
        path([(a+3,43),(a+189,43)],ink,1.25)
        c.setDash([2,2]);path([(a+3,14),(a+3,72)],rule,.6);path([(a+189,14),(a+189,72)],rule,.6);c.setDash([])
        if not n:
            path([(a+3,20),(a+29,20,a+31,25,a+46,43),(a+62,66,a+76,72,a+96,43),(a+116,14,a+130,20,a+146,43),(a+161,61,a+163,66,a+189,66)],brick,1.9)
            marks=[46,96,146]
        else:
            path([(a+3,20),(a+41,20,a+57,20,a+96,43),(a+135,66,a+151,66,a+189,66)],brick,1.9)
            marks=[96]
        for k in marks:
            c.setFillColor(ink);c.circle(a+k,43,2.55,fill=1,stroke=0)
        txt(a+96,3,'Two adjacent spans' if not n else 'A single retained rim',8.8,slate)
    path([(206,46),(232,46)],sea,1.1)
    path([(228,50),(233,46),(228,42)],sea)
    path([(232,37),(206,37)],sea,1.1)
    path([(211,41),(205,37),(211,33)],sea)
    c.showPage();c.save()
def layers():
    page('layers',169)
    for a,left,right,title in [(14,5,0,'Coherent'),(240,3,2,'Mixed')]:
        x=a;X=a+186;Y=126
        txt(a+93,157,title,9.4,ink,'B')
        c.setFillColor(sky);c.rect(x,Y-115,186,115,fill=1,stroke=0)
        path([(x,Y),(X,Y)],ink,.9)
        c.setDash([1.2,2.2]);path([(x,Y),(x,Y-115)],rule,.7);path([(X,Y),(X,Y-115)],rule,.7);c.setDash([])
        for i in range(1,6):
            u=x+31*i
            txt(u,133,'p'+str(i),8.4,slate)
            if i<=left:px=x; rank=i
            else:px=X;rank=6-i
            col=brick if (right and rank==1) else sea
            c.setFillColor(col);c.circle(u,Y,1.8,stroke=0,fill=1)
            path([(px,Y-14*rank),(u,Y)],col,1.25)
        for i in range(1,4):
            h=Y-14*(left+i);k=Y-14*(right+i)
            path([(x,h),(X,k)],rule,1.05)
        for idx in range(1,8):
            if idx<=left+3:txt(x-6,Y-14*idx-2.6,str(idx),7.5,ink)
            if idx<=right+3:txt(X+6,Y-14*idx-2.6,str(idx),7.5,ink)
    c.showPage();c.save()
def sites():
    page('sites',144)
    path([(50,121),(390,121),(409,121,411,108,411,101),(411,36),(411,21,396,16,390,16),(50,16),(31,16,29,28,29,36),(29,101),(29,117,39,121,50,121)],slate,1,sky,True)
    for x,ref,col in [(111,174,sea),(329,266,brick)]:
        a=1 if x==111 else -1
        path([(ref-9*a,121),(ref-12*a,86,x-41*a,106,x-41*a,60),(x-41*a,21,x+36*a,18,x+40*a,58),(x+42*a,84,ref+7*a,70,ref+9*a,121)],col,1.55,pale)
        c.setDash([2.4,2.4])
        path([(ref,120),(ref,77,x,90,x,62)],col,1)
        c.setDash([])
    for x,y,l,col in [(111,59,'1',sea),(220,48,'3',slate),(329,59,'2',brick)]:
        c.setFillColor(col);c.circle(x,y,9,stroke=0,fill=1);txt(x,y-3.2,l,9,HexColor('#FFFFFF'),'B')
    path([(150,121),(290,121)],ink,2.15)
    for x in [165,183,257,275]:
        c.setFillColor(ink)
        c.circle(x,121,2.8,stroke=0,fill=1)
    txt(220,132,'Allowed interval',9,ink,'B')
    txt(220,84,'Middle region',9,ink)
    txt(111,2,'First site',9,sea,'B')
    txt(329,2,'Second site',9,brick,'B')
    c.showPage();c.save()
def tilt():
    page('tilt',176)
    for x,label in [(107,'Two gaps'),(333,'Both changes performed')]:
        txt(x,163,label,9.8,ink,'B')
        c.setFillColor(sky);c.rect(x-88,20,176,124,stroke=0,fill=1)
        c.setDash([2,2])
        for y in [20,144]:path([(x-88,y),(x+88,y)],slate,.85)
        c.setDash([])
        for y in [51,113]:
            for dx in [-70,72]:
                path([(x+dx-3,y-2.5),(x+dx+2,y),(x+dx-3,y+2.5)],sea if y==51 else brick,1.5)
    for y,col in [(51,sea),(113,brick)]:path([(19,y),(195,y)],col,1.6)
    path([(107,51),(107,113)],ink,2)
    path([(71,113),(107,144)],ink,2)
    path([(107,20),(143,51)],ink,2)
    for x,y,s,dx,dy in [(107,51,'a',0,-14),(107,113,'b',0,6),(71,113,'u',0,-14),(143,51,"w'",0,6)]:
        c.setFillColor(ink);c.circle(x,y,2.5,stroke=0,fill=1);txt(x+dx,y+dy,s,9.3,ink,'B')
    path([(245,51),(323,51),(328,51,328,53,328,56),(328,108),(328,113,326,113,322,113),(305,113),(341,144)],sea,1.7)
    path([(341,20),(377,51),(421,51)],sea,1.7)
    path([(245,113),(289,113),(325,144)],brick,1.7)
    path([(325,20),(361,51),(344,51),(340,51,338,51,338,56),(338,108),(338,113,339,113,344,113),(421,113)],brick,1.7)
    for x,col in [(325,brick),(341,sea)]:
        for y in [20,144]:
            c.setFillColor(col);c.circle(x,y,2.4,stroke=0,fill=1)
    txt(107,4,'The second interval crosses the seam.',8.4,slate)
    txt(333,4,'Each strand gains one turn.',8.4,slate)
    c.showPage();c.save()
if __name__=='__main__':
    route()
    seam()
    switch()
    collar()
    diagonal()
    turn()
    layers()
    sites()
    tilt()

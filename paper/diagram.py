"""Vector drawing of the five labelled matching pairs with a general two-edge attachment."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
base=Path('/usr/share/fonts/truetype')
for label,path in [('Text','liberation/LiberationSans-Regular.ttf'),
                   ('It','liberation/LiberationSerif-Italic.ttf'),
                   ('Bold','liberation/LiberationSans-Bold.ttf'),
                   ('Han','droid/DroidSansFallbackFull.ttf')]:
    pdfmetrics.registerFont(TTFont(label,str(base/path)))
ink=HexColor('#12293B')
teal=HexColor('#007567')
accent=HexColor('#9B461D')
gray=HexColor('#40596C')
paper=HexColor('#FFFFFF')
def text(c,x,y,s,font,n,color=ink):
    c.setFillColor(color);c.setFont(font,n);c.drawCentredString(x,y,s)
def node(c,x,y):
    c.setFillColor(paper);c.setStrokeColor(ink);c.setLineWidth(1.2);c.circle(x,y,2.8,stroke=1,fill=1)
def edge(c,p,q,match=False):
    c.setStrokeColor(teal if match else gray);c.setLineWidth(2.9 if match else 1.05);c.line(*p,*q)
def named(c,x,y,l):
    text(c,x-2,y,l[0],'It',12)
    text(c,x+4.5,y-2,l[1],'It',8)
def path(c,x,y,sign,label):
    mid=x,y+sign*14
    end=x,y+sign*28
    edge(c,(x,y),mid);edge(c,mid,end,True)
    node(c,*mid);node(c,*end)
    text(c,x+15,y+sign*22-3,'× '+label,'It',11,accent)
c=canvas.Canvas('skeleton.pdf',pagesize=(450,123),invariant=1,initialFontName='Text')
c.setTitle('The paired tree with five groups of attachments')
c.setAuthor('')
pts=[(24+i*50,49) for i in range(9)]+[(224,84)]
for i in range(8):
    edge(c,pts[i],pts[i+1],i in (0,2,5,7))
edge(c,pts[4],pts[9],True)
for i,label in zip([0,3,9,5,8],'abcde'):
    path(c,*pts[i],1 if i==9 else -1,label)
for i,label in enumerate(['VA','UA','VB','UB','VC','UD','VD','UE','VE','UC']):
    x,y=pts[i]
    node(c,x,y)
    if i==9:named(c,x-14,y-3,label)
    elif i==4:named(c,x,y-16,label)
    else:named(c,x,y+10,label)
text(c,75,96,'Matching edges are thick.','Text',9,gray)
text(c,362,96,'Each copy uses two new vertices.','Text',9,gray)
c.showPage();c.save()
c=canvas.Canvas('note.pdf',pagesize=(450,15),invariant=1,initialFontName='Text');c.setAuthor('');c.setTitle('Contribution note')
runs=[('由 ','Han'),('Bowen Zuo','Text'),(' 提供思路、决策和方法，','Han'),('AI','Text'),(' 负责撰写代码等工作。','Han')]
runs=[(s.replace(' ',''),f) if f=='Han' else (s,f) for s,f in runs]
x=0
for s,f in runs:
    c.setFont(f,8.6);c.setFillColor(gray);c.drawString(x,3,s);x+=pdfmetrics.stringWidth(s,f,8.6)+2.3
c.showPage();c.save()

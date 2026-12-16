"""Draw the four figures for draft 6.1. Python 3, rsvg-convert and DejaVu fonts."""
import math
import subprocess
from xml.sax.saxutils import escape

ink,blue,orange,gray='#1d2c3a','#005f80','#a0430b','#81909a'

def start(h):
    global parts
    parts=[f'<svg xmlns="http://www.w3.org/2000/svg" width="740" height="{h}" viewBox="0 0 740 {h}"><rect width="100%" height="100%" fill="white"/>']

def line(pts,color=ink,w=2,fill='none',dash=''):
    coords=' '.join(f'{x:.2f},{y:.2f}' for x,y in pts)
    parts.append(f'<polyline points="{coords}" stroke="{color}" fill="{fill}" stroke-width="{w}" stroke-linecap="round" stroke-linejoin="round" stroke-dasharray="{dash or "none"}"/>')

def arrow(x,y,u,v,color=ink,margin=0,w=2,d=10):
    a,b=u-x,v-y; L=math.hypot(a,b); a/=L;b/=L
    z,t=u-margin*a,v-margin*b
    s,r=z-d*a,t-d*b
    line([(x+margin*a,y+margin*b),(s,r)],color,w)
    line([(z,t),(s-.37*d*b,r+.37*d*a),(s+.37*d*b,r-.37*d*a),(z,t)],color,1,color)

def point(x,y,color,rad=5,border='white'):
    parts.append(f'<circle cx="{x}" cy="{y}" r="{rad}" fill="{color}" stroke="{border}" stroke-width="1.4"/>')

def label(x,y,text,col=ink,size=18,roman=False,anchor='middle'):
    style='normal' if roman else 'italic'
    parts.append(f'<text x="{x}" y="{y}" font-family="DejaVu Serif" font-style="{style}" font-size="{size}" text-anchor="{anchor}" fill="{col}">{escape(text)}</text>')

def write(n):
    data=('\n'.join(parts)+'</svg>').encode()
    subprocess.run(['rsvg-convert','-f','pdf1.5','-o',n+'.pdf'],input=data,check=True)

start(186)
for i,x in enumerate([160,580]):
    a,b,c=(x-100,134),(x+100,134),(x,21)
    for j,pt in enumerate([a,b,c],1):
        point(*pt,'white',14,ink);label(pt[0],pt[1]+6,str(j),size=17,roman=True)
    for p,q,col in [(a,b,orange),(b,c,ink),(c,a,ink)]:
        if i: p,q=q,p
        arrow(*p,*q,col,18,2.1,11)
    label(x,163,'2m − 2' if i else '2m + 2',orange,21)
    label(x-80,68,'2m',size=20); label(x+73,68,'2',size=20,roman=True)
arrow(320,85,420,85,blue,w=2.6,d=12); label(370,68,'μ₃',blue,24)
write('triangles')

start(237)
for i,ox in enumerate([184,556]):
    oy=127
    line([(ox-92,oy-92),(ox+92,oy+92)],gray,2,dash='5 5')
    arrow(ox-132,oy,ox+140,oy,ink,w=1.4,d=8);arrow(ox,oy+99,ox,oy-114,ink,w=1.4,d=8)
    label(ox-15,oy-96,'y');label(ox+132,oy+20,'x')
    label(ox-83,oy+66,'x + y = 0',ink,16)
    arrow(ox,oy,ox+71,oy-71,blue,w=3,d=12)
    label(ox+78,oy-85,'(1, 1)' if i else 'p(e) = (1, 1)',blue,17)
    if i:
        point(ox-71,oy-71,orange,6);label(ox-103,oy-28,'p(e) = (−1, 1)',orange,17)
    else: point(ox+71,oy-71,blue,5)
    point(ox,oy,ink,3.2)
write('anchor')

start(172)
base=476; period=202
line([(base-period,8),(base,8),(base,145),(base-period,145),(base-period,8)],'none',0,'#e6f3f7')
for j in (-1,0):
    x=base+j*period
    line([(x,8),(x,145)],blue,1.4,dash='4 5' if j else '')
    label(x,165,'−1' if j else '0',blue,17,True)
for i,off in enumerate([-.70,-.34,0]):
    y=28+45*i;label(35,y+6,'i = '+str(i+1),size=17)
    arrow(70,y,725,y,gray,w=1.3,d=8)
    for t in (-1,0,1):
        x=base+(off+t)*period
        point(x,y,(blue if i<2 else orange) if not t else 'white',6 if not t else 4.8,'white' if not t else gray)
write('window')

start(244)
for i,ox in enumerate([148,515]):
    O=(ox,156); A=(ox-68,88);B=(ox+109,202);C=(ox+48,105)
    u,v,col,fill=(C,A,blue,'#c7e7f1') if not i else (B,C,orange,'#f8dcca')
    line([O,u,(u[0]+v[0]-ox,u[1]+v[1]-156),v,O],col,1.5,fill)
    arrow(ox-116,156,ox+179,156,gray,w=1.3,d=7);arrow(ox,225,ox,17,gray,w=1.3,d=7)
    line([(ox-110,46),(ox+70,226)],gray,1.5,dash='4 5')
    for pt,text,color,dx,dy in [(A,'pᵢ',blue,-21,3),(B,'pⱼ',orange,20,6),(C,'pₖ',ink,10,-13)]:
        line([O,pt],color,2.4);point(*pt,color);label(pt[0]+dx,pt[1]+dy,text,color,19,True)
    label(ox+168,175,'x',size=16);label(ox-13,29,'y',size=16);point(*O,ink,3.5)
write('areas')

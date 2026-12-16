"""Rebuild the two figures (included as PDF). Requires rsvg-convert on PATH."""
import math, subprocess
from xml.sax.saxutils import escape

ink='#173148';teal='#00706f';gold='#ad4c15';axis='#83969f';lilac='#654680'

def start(h):
    global svg
    svg=[f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 720 {h}" width="720" height="{h}"><rect width="100%" height="100%" fill="white"/>']

def panel(x,y):
    global origin
    origin=x,y

def point(p):return (origin[0]+p[0],origin[1]-p[1])
def path(coords,color,w=2,fill='none',dash='',close=False):
    data='M'+' L'.join('%g,%g'%point(u) for u in coords)+(' Z' if close else '')
    svg.append(f'<path d="{data}" fill="{fill}" stroke="{color}" stroke-width="{w}" stroke-linejoin="round" stroke-linecap="round" '+(f'stroke-dasharray="{dash}"' if dash else '')+'/>')
def dot(p,c=ink,r=5):
    a,b=point(p);svg.append(f'<circle cx="{a}" cy="{b}" r="{r}" fill="{c}" stroke="white" stroke-width="1.2"/>')
def arrow(p,q,c,w=2,d=9):
    a,b=q[0]-p[0],q[1]-p[1]; a,b=a/math.hypot(a,b),b/math.hypot(a,b)
    t=q[0]-a*d,q[1]-b*d
    path([p,t],c,w)
    path([q,(t[0]-b*d*.39,t[1]+a*d*.39),(t[0]+b*d*.39,t[1]-a*d*.39)],c,.6,c,close=True)
def label(p,s,c=ink,size=16,style='normal',center='middle',bold=400):
    a,b=point(p);fam='DejaVu Serif' if style=='italic' else 'DejaVu Sans'
    svg.append(f'<text text-anchor="{center}" font-family="{fam}" font-size="{size}" font-style="{style}" font-weight="{bold}" x="{a}" y="{b}" fill="{c}">{escape(s)}</text>')
def axes(left,right,low,hi):
    arrow((-left,0),(right,0),axis,1.35,7);arrow((0,-low),(0,hi),axis,1.35,7)
    label((right-3,-18),'x',ink,18,'italic');label((-13,hi-8),'y',ink,18,'italic')
def export(name):
    svg.append('</svg>'); subprocess.run(['rsvg-convert','-f','pdf1.5','-o',name+'.pdf'],input='\n'.join(svg).encode(),check=True)
O=(0,0)
start(281)
for j in (0,1):
    panel(180+360*j,158)
    label((0,138),['Timelike anchor','Spacelike anchor'][j],ink,18,bold=600)
    path([(0,0),(0,114),(135,114),(135,0)],'none',0,'#edf7f6',close=True)
    axes(144,147,103,118)
    path([(-108,108),(102,-102)],lilac,2.2,dash='6 5')
    path([O,(108,73)],teal,1.3,dash='3 4')
    arrow(O,(73,73),teal,3.3,12)
    arrow((76,73),(108,73),teal,1.9,8)
    label((121,66),'s',teal,19,'italic')
    label((71,91),['p(e) = (1, 1)','(1, 1)'][j],teal,16)
    if j:
        dot((-73,73),lilac,5.5);label((-104,29),'p(e) = (−1, 1)',lilac,16)
    label((-71,-71),'x + y = 0',lilac,16)
    dot(O,ink,3.6)
export('anchor')
start(266)
for j in (0,1):
    panel(140+357*j,178)
    pi=(-68,68);pj=(102,-40);pk=(40,48)
    v1,v2=[(pk,pi),(pj,pk)][j]; u=(v1[0]+v2[0],v1[1]+v2[1]); c=[teal,gold][j]
    path([O,v1,u,v2],c,1.8,['#ceeeea','#f9e4ce'][j],close=True)
    axes(121,184,65,131)
    path([(-117,117),(69,-69)],lilac,1.6,dash='5 5')
    path([O,pj],gold,2.4);path([O,pi],teal,2.4);path([O,pk],ink,2.4)
    dot(O,ink,4);dot(pi,teal,5.4);dot(pj,gold,5.4);dot(pk,ink,5.4)
    label((-91,58),'pᵢ',teal,21);label((121,-47),'pⱼ',gold,21);label((53,58),'pₖ',ink,21)
    label((17,154),['det(pₖ, pᵢ)','det(pⱼ, pₖ)'][j],c,18,bold=600)
export('areas')

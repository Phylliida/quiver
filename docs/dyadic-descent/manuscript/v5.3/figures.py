"""Draw the unlabeled parts of the diagrams. Needs Python 3 only."""
from math import hypot
from pathlib import Path


def arrows(name, width, height, coords, edges):
    def point(x,y): return f'{x:.3f} {y:.3f}'
    commands=['0.72 w 0.09 0.15 0.21 RG 0.09 0.15 0.21 rg']
    for start,end in edges:
        x,y=coords[start];X,Y=coords[end];d=hypot(X-x,Y-y)
        a,b=(X-x)/d,(Y-y)/d
        u,v=X-8*a,Y-8*b
        p,q=u-5.7*a,v-5.7*b
        commands.append(f'{point(x+8*a,y+8*b)} m {point(p,q)} l S')
        commands.append(f'{point(u,v)} m {point(p-1.85*b,q+1.85*a)} l {point(p+1.85*b,q-1.85*a)} l h f')
    content=('\n'.join(commands)+'\n').encode('ascii')
    objects=[b'<< /Type /Catalog /Pages 2 0 R >>',b'<< /Type /Pages /Count 1 /Kids [3 0 R] >>',
             f'<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {width} {height}] /Resources << >> /Contents 4 0 R >>'.encode(),
             f'<< /Length {len(content)} >>\nstream\n'.encode()+content+b'endstream']
    buf=b'%PDF-1.4\n';index=b'0000000000 65535 f \n'
    for i,data in enumerate(objects,1):
        index+=f'{len(buf):010d} 00000 n \n'.encode();buf+=f'{i} 0 obj\n'.encode()+data+b'\nendobj\n'
    buf+=b'xref\n0 5\n'+index+f'trailer\n<< /Size 5 /Root 1 0 R >>\nstartxref\n{len(buf)}\n%%EOF\n'.encode()
    Path(name+'.pdf').write_bytes(buf)


if __name__=='__main__':
    arrows('tri',338,86,[(27,12),(123,12),(75,76),(215,12),(311,12),(263,76)],[(0,1),(1,2),(2,0),(4,3),(3,5),(5,4)])
    arrows('pivot',326,86,[(12,74),(84,74),(48,10),(48,50),(230,74),(302,74),(266,10),(266,50)],[(0,2),(0,3),(2,1),(1,3),(3,2),(4,6),(4,7),(5,6),(7,5)])

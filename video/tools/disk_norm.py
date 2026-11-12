"""Normalize the Poincare-disk picture: Mobius map sending the axis to the real diameter (y- -> -1, y+ -> +1),
fundamental chamber near 0. Check that c acts as translation by log(rho) composed with conjugation."""
import json, math, cmath
d = json.load(open('/home/bepis/math/quiver-mutation/video/data/hyper3.json'))
def k2p(x, y):
    r2 = x*x+y*y
    if r2 >= 1: r = math.sqrt(r2); return complex(x/r, y/r)
    s = 1 + math.sqrt(1 - r2); return complex(x/s, y/s)
ep = complex(*d['yp_klein']); em = complex(*d['ym_klein'])
ep /= abs(ep); em /= abs(em)
fund = [c for c in d['chambers'] if c['depth'] == 0][0]
cen = sum(complex(*v) for v in fund['verts'])/3
ax = [k2p(*p) for p in d['axis']]
a = min(ax, key=lambda z: abs(z - k2p(cen.real, cen.imag)))
f0 = lambda z: (z - a)/(1 - a.conjugate()*z)
# rotate so that f0(em) -> -1
rot = -1/f0(em); rot /= abs(rot)
F = lambda z: rot*f0(z)
print('F(em)', F(em), 'F(ep)', F(ep))
rho = d['rho']; t = math.log(rho); k = math.tanh(t/2)
T = lambda z: (z + k)/(1 + k*z)
gold = [c for c in d['chambers'] if c['acyclic']]
def key(vs): return sorted((round(cmath.phase(v), 6)) for v in vs)
allk = {tuple(key([F(complex(*v)) for v in c['verts']])): c for c in d['chambers']}
for name, G in [('translate', lambda z: T(z)), ('glide', lambda z: T(z).conjugate()), ('glide-', lambda z: T(z.conjugate()))]:
    hits = 0
    for c in gold:
        im = [G(F(complex(*v))) for v in c['verts']]
        kk = tuple(key(im))
        if kk in allk: hits += 1
    print(name, 'gold images found as chambers:', hits, '/', len(gold))
json.dump(dict(a=[a.real, a.imag], rot=[rot.real, rot.imag]), open('/home/bepis/math/quiver-mutation/video/data/disk_norm.json', 'w'))

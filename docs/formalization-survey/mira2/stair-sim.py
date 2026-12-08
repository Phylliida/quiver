# Own simulator for Stair26 (table transcribed from machine.tm passed as argv[1]); validates word-level cut law.
import sys
def load(path):
    T = {}
    for line in open(path):
        line=line.strip()
        if not line or line.startswith('entry'): continue
        q,a,b = line.split()
        for s,e in ((0,a),(1,b)):
            w=int(e[0]); d=e[1]; nq=int(e[2:])
            T[(int(q),s)]=(w,1 if d=='R' else -1,nq)
    return T
T=load(sys.argv[1])
tape={}; h=0; q=0; t=0
def decode(h):
    # settled: head h, cells h,h+1 zero; glyphs from h+2
    gl=[]; p=h+2
    while True:
        a=tape.get(p,0); b=tape.get(p+1,0)
        if a==0 and b==0: break
        gl.append('X' if (a,b)==(1,0) else 'U' if (a,b)==(1,1) else 'O' if (a,b)==(0,1) else '?'); p+=2
    s=''.join(gl)
    if not s.endswith('UU'): return None, s
    rev=s[:-2][::-1]  # chronological glyph string
    W=[len(x) for x in rev.split('U')]
    # check outside interval zero
    ones=[k for k,v in tape.items() if v==1 and not (h+2<=k<p)]
    return W, (s, ones)
def cost(W): return sum(w+1 for w in W)
def stair(r):
    W=[]; budget=r; i=1
    while budget>0:
        if i+1<=budget: W.append(i); budget-=i+1; i+=1
        else: W.append(budget-1); budget=0
    return W
def cut(W):
    if all(w==0 for w in W): return stair(len(W)+2)
    z=0
    while W[-1-z]==0: z+=1
    Y=W[:len(W)-z]; c=Y[-1]
    Ym=Y[:-1]+[c-1]
    p=-1
    for i in range(len(Y)-2,-1,-1):
        if Y[i]<c: p=i; break
    B=Ym[p+1:]
    out=[]; r=z+2; i=0
    while r>0:
        d=B[i%len(B)]
        if d+1<=r: out.append(d); r-=d+1
        else: out.append(r-1); r=0
        i+=1
    return Ym+out
marks=[]; prev=None; settles=[]; lastq=None
N=int(sys.argv[2])
while t<N:
    s=tape.get(h,0)
    if q==11 and s==0: marks.append(t)
    if q==0 and s==0 and lastq==5:
        W,info=decode(h); settles.append((t,h,W))
    w,d,nq=T[(q,s)]; tape[h]=w; h+=d; lastq=q; q=nq; t+=1
print("marks",marks[:12])
bad=0
for i in range(len(settles)):
    t0,h0,W=settles[i]
    if i+1<len(settles):
        W2=settles[i+1][2]
        ok = (W2==cut(W)) and settles[i+1][1]==(h0 if all(w==0 for w in W) else h0-2)
        if not ok: bad+=1; print("MISMATCH",i,W,cut(W),W2)
print("settles",len(settles),"bad",bad)
print(settles[:12])
stray=sum(1 for (t0,h0,W) in settles if decode(h0)[1] is None or (isinstance(decode(h0)[1],tuple) and decode(h0)[1][1]))
# note decode uses final tape, so only check marks distribution instead
import bisect
badm=0
for i in range(len(settles)-1):
    a=settles[i][0]; b=settles[i+1][0]
    cnt=sum(1 for m in marks if a<=m<b)
    exp=2 if all(w==0 for w in settles[i][2]) else 0
    if cnt!=exp: badm+=1
print("mark-distribution mismatches",badm, "marks before first settle", sum(1 for m in marks if m<settles[0][0]))

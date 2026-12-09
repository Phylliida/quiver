import sys
sys.argv=['x','-1']
exec(open('/tmp/small1/escC.py').read())
out,B,C=run(64)
print([ (t,k,''.join('+' if x>0 else '-' for x in s)) for t,k,s in out][:64])
_,B,C=run(16)
for r in C: print(r)

def sgn(l): return 1 if l % 2 == 0 else -1
def gq(t, j, l, t2, j2, l2):
    if t and not t2:
        return sgn(l2) if ((l2 == l and (j2 == j+1 or j2+1 == j)) or ((l2 == l+1 or l == l2+1) and j2 == j)) else 0
    if (not t) and t2:
        return -sgn(l) if ((l == l2 and (j == j2+1 or j+1 == j2)) or ((l == l2+1 or l2 == l+1) and j == j2)) else 0
    if (not t) and (not t2):
        r = 0
        if l2 == l+1 and (j+1 == j2 or j2+1 == j): r += sgn(l)
        if l == l2+1 and (j2+1 == j or j+1 == j2): r -= sgn(l2)
        return r
    return 0
def blk(t, l): return 1 if t else (2 if l % 2 == 0 else 0)
def src(e, x): return (x + e) % 2 == 0
def Uf(e, x, y): return (1 if x == y else 0) - (1 if src(e, x) and (y == x+1 or x == y+1) else 0)
bad = []
for c in range(2):
  for j in range(5):
    for l in range(1, 6):
      for j2 in range(5):
        for l2 in range(1, 6):
          t = (j + l + c) % 2 == 1; t2 = (j2 + l2 + c) % 2 == 1
          lhs = 1 if (j == j2 and l == l2) else (-gq(t, j, l, t2, j2, l2) if blk(t, l) < blk(t2, l2) else 0)
          rhs = Uf(c+1, j, j2) * Uf(0, l-1, l2-1)
          if lhs != rhs: bad.append((c, t, j, l, t2, j2, l2, lhs, rhs))
print(len(bad)); print(bad[:10])

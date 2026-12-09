"""Coordinator check (NOT a proof) of astraprover's triangle-move templates. M is an opaque token (0) that takes part in
no relation (not even far commutation), so equivalences found hold for every continuation M."""
from collections import deque
def nbrs(w, rot):
    n = len(w); out = set()
    if rot and n: out.add(w[1:] + w[:1]); out.add(w[-1:] + w[:-1])
    for i in range(n - 1):
        a, b = w[i], w[i + 1]
        if 0 not in (a, b) and abs(a - b) >= 2: out.add(w[:i] + (b, a) + w[i + 2:])
    for i in range(n - 2):
        a, b, c = w[i], w[i + 1], w[i + 2]
        if 0 not in (a, b, c) and a == c and abs(a - b) == 1: out.add(w[:i] + (b, a, b) + w[i + 3:])
    return out
def closure(w, rot):
    seen = {w}; dq = deque([w])
    while dq:
        for y in nbrs(dq.popleft(), rot):
            if y not in seen: seen.add(y); dq.append(y)
    return seen
W = lambda s: tuple(0 if c == 'M' else int(c) for c in s)
checks = [
 ('3-track cap triangle  a b² a M a b² ~ b² a b M b a b', '1221M122', '2212M212'),
 ('4-track cap triangle  b a c b M b c a ~ a c b c M c b c', '2132M231', '1323M323'),
 ('3-track two caps      a b³ a b³ ~ b² a b³ a b', '12221222', '22122212'),
 ('4-track two caps      21132311 ~ 11213121', '21132311', '11213121'),
]
for name, x, y in checks:
    print(f'{name}: {W(y) in closure(W(x), True)}')
# stated intermediate steps of the two M-chains (each step rotation or Artin)
for chain in [['1221M122', '21221M12', '12121M12', '2121M121', '2212M212'],
              ['2132M231', '12132M23', '21232M23', '21323M23', '1323M232', '1323M323']]:
    ok = all(W(b) in nbrs(W(a), True) or W(b) in closure(W(a), False) for a, b in zip(chain, chain[1:]))
    print('stated chain steps valid:', ok, chain[0], '->', chain[-1])

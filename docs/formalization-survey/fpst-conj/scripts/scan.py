#!/usr/bin/env python3
"""Scannable divides as event words, their AG-diagram quivers (closed form), FPST double plabic fences.

A scannable divide (FPST Def 13.1) with k strands is encoded as (k, L, w, R): L, R = sets of levels (1..k-1) of the
caps at the left / right end (no two adjacent), w = list of levels of the crossings (bulk), scanned left to right.

Events: positions 0..len-1 of the event list  [('cap',l) for l in sorted L] + [('node',l) for l in w] +
[('cap',l) for l in sorted R].  Level-l regions = open intervals between consecutive level-l events (bounded
regions; the intervals before the first / after the last level-l event touch the boundary).  Region sign:
(-1)^l (+ for even l).  AG edges: node x (level l) -- the level-l regions ending/starting at x, and the level l+-1
regions whose interval contains x; level-l region (e1,e2) -- level-(l+1) region (f1,f2) iff the intervals overlap.
Quiver (FPST Def 4.2): node -> (+) -> (-) -> node.
"""
import sys, os, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'fpst', 'scripts'))
from fractions import Fraction as Fr


class Scan:
    def __init__(self, k, L, w, R):
        self.k, self.L, self.w, self.R = k, sorted(L), list(w), sorted(R)
        for S in (self.L, self.R):
            for l in S:
                assert 1 <= l <= k - 1 and l + 1 not in S
        for l in self.w:
            assert 1 <= l <= k - 1
        self.ev = [('cap', l) for l in self.L] + [('node', l) for l in self.w] + [('cap', l) for l in self.R]

    # ---------------- combinatorial AG quiver ----------------
    def vertices(self):
        """('n', x) for nodes (event position x), ('r', x) for the region whose right end is event x."""
        V = []
        last = {}
        for x, (t, l) in enumerate(self.ev):
            if t == 'node':
                V.append(('n', x))
            if l in last:
                V.append(('r', x))
            last[l] = x
        return V

    def region_info(self):
        info = {}
        last = {}
        for x, (t, l) in enumerate(self.ev):
            if l in last:
                info[('r', x)] = (l, last[l], x)
            last[l] = x
        return info

    def ag_quiver(self):
        V = self.vertices(); idx = {v: i for i, v in enumerate(V)}
        n = len(V); B = [[0] * n for _ in range(n)]
        info = self.region_info()
        def arrow(a, b, m=1):
            B[idx[a]][idx[b]] += m; B[idx[b]][idx[a]] -= m
        sign = lambda l: 0 if l % 2 == 0 else 1          # 0 = plus
        for v in V:
            if v[0] != 'n':
                continue
            x = v[1]; l = self.ev[x][1]
            for r, (lr, e1, e2) in info.items():
                inc = 0
                if lr == l and (e1 == x or e2 == x):
                    inc = 1
                if abs(lr - l) == 1 and e1 < x < e2:
                    inc = 1
                if inc:
                    if sign(lr) == 0:
                        arrow(v, r)
                    else:
                        arrow(r, v)
        for r1, (l1, a1, b1) in info.items():
            for r2, (l2, a2, b2) in info.items():
                if l2 == l1 + 1 and max(a1, a2) < min(b1, b2):
                    p, m = (r1, r2) if sign(l1) == 0 else (r2, r1)
                    arrow(p, m)
        col = ['o' if v[0] == 'n' else ('+' if sign(info[v][0]) == 0 else '-') for v in V]
        return B, col, V

    # ---------------- polylines for divides.py ----------------
    def polylines(self):
        k = self.k
        h = Fr(1, 2)
        N = len(self.w)
        cur = {}            # rank -> current polyline (list of points)
        done = []
        for r in range(1, k + 1):
            cur[r] = None
        # left caps at x in [0, 1/2]
        for r in range(1, k + 1):
            if r - 1 in self.L:
                continue
            if r in self.L:
                pl = [(h, r + 1), (0, r + h), (h, r)]
                cur[r] = pl; cur[r + 1] = pl
            elif cur[r] is None:
                cur[r] = [(-1, r), (h, r)]
        # build as list of strands with explicit continuation
        # represent each polyline object; at each crossing extend two polylines
        ends = {r: ('end', cur[r]) for r in range(1, k + 1)}
        # we need to append to the correct end of a cap polyline: track for each rank which end of the list
        # simpler: use dict rank -> (polyline id, which end) with polylines as deques
        from collections import deque
        polys = []
        rank_ref = {}
        seen = {}
        for r in range(1, k + 1):
            pl = cur[r]
            if id(pl) not in seen:
                seen[id(pl)] = len(polys); polys.append(deque(pl))
            pid = seen[id(pl)]
            if r in self.L:                 # lower strand of cap: right end of list is (h, r)
                rank_ref[r] = (pid, 'R')
            elif r - 1 in self.L:           # upper strand of cap: left end is (h, r+...)
                rank_ref[r] = (pid, 'L')
            else:
                rank_ref[r] = (pid, 'R')
        def add(r, p):
            pid, e = rank_ref[r]
            if e == 'R':
                polys[pid].append(p)
            else:
                polys[pid].appendleft(p)
        for x, l in enumerate(self.w, start=1):
            for r in range(1, k + 1):
                if r not in (l, l + 1):
                    add(r, (x, r))
            add(l, (x - h + Fr(1, 4), l)); add(l + 1, (x - h + Fr(1, 4), l + 1))
            add(l, (x + h - Fr(1, 4), l + 1)); add(l + 1, (x + h - Fr(1, 4), l))
            rank_ref[l], rank_ref[l + 1] = rank_ref[l + 1], rank_ref[l]
        X = N + 1
        closed = set()
        for r in range(1, k + 1):
            add(r, (X - h, r))
        for r in range(1, k + 1):
            if r in self.R:
                pid1, e1 = rank_ref[r]; pid2, e2 = rank_ref[r + 1]
                add(r, (X, r + h))
                if pid1 == pid2:
                    closed.add(pid1)
                else:
                    # merge polyline pid2 into pid1 at the cap
                    p2 = list(polys[pid2])
                    if e2 == 'R':
                        p2.reverse()
                    # pid1's end e1 now has (X, r+h); continue with p2 starting from its rank-(r+1) end
                    if e1 == 'R':
                        polys[pid1].extend(p2)
                    else:
                        for p in p2:
                            polys[pid1].appendleft(p)
                    # redirect references to pid2
                    other = None
                    for rr, (pp, ee) in list(rank_ref.items()):
                        if pp == pid2 and rr != r + 1:
                            # the other end of p2 becomes an end of pid1
                            rank_ref[rr] = (pid1, e1)
                    polys[pid2] = None
                    rank_ref[r + 1] = (pid1, None); rank_ref[r] = (pid1, None)
            elif r - 1 in self.R:
                pass
            else:
                add(r, (X + 1, r))
        out = []
        for pid, pl in enumerate(polys):
            if pl is None:
                continue
            out.append((list(pl), pid in closed))
        return out


def ground_truth(sc):
    from divides import Divide
    D = Divide(sc.polylines())
    return D


def same_up_to_reversal(B1, c1, B2, c2):
    from qutil import isomorphism, neg
    norm = lambda c: ['o' if x == 'o' else 'r' for x in c]
    p = isomorphism(B1, B2, norm(c1), norm(c2))
    if p is not None:
        return 'same', p
    p = isomorphism(B1, neg(B2), norm(c1), norm(c2))
    if p is not None:
        return 'reversed', p
    return None, None


def random_scan(rng, kmax=5, wmax=9):
    k = rng.randint(2, kmax)
    def caps():
        S = []
        for l in range(1, k):
            if (l - 1) not in S and rng.random() < 0.5:
                S.append(l)
        return S
    L, R = caps(), caps()
    w = [rng.randint(1, k - 1) for _ in range(rng.randint(0, wmax))]
    return Scan(k, L, w, R)


if __name__ == '__main__':
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    ok = bad = err = 0
    for t in range(int(sys.argv[2]) if len(sys.argv) > 2 else 300):
        sc = random_scan(rng)
        try:
            D = ground_truth(sc)
        except Exception as e:
            err += 1
            continue
        B, col, V = sc.ag_quiver()
        res, p = same_up_to_reversal(B, col, D.B, D.colours)
        if res is None:
            bad += 1
            print('MISMATCH', sc.k, sc.L, sc.w, sc.R, len(B), len(D.B))
        else:
            ok += 1
    print('ok', ok, 'bad', bad, 'err (not a valid divide for divides.py)', err)

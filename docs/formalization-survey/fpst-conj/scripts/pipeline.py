#!/usr/bin/env python3
"""Explicit mutation sequences from the fence moves (FPST Lemma 12.6, Props 12.7, 13.11), verified step by step.

State: a double word w (letters ('s'|'t', level)); vertices = faces keyed by right-end position; a bijection
lab: face key of the current word -> original vertex index (of the start quiver).  Moves:
  swap(p): exchange letters p, p+1 (far: relabel; flip (adjacent levels, different types): relabel;
           square (same level, different types): mutate at face p+1);
  braid(p): s_i s_{i+1} s_i -> s_{i+1} s_i s_{i+1} (or tau version): mutate at face p+2, then relabel keys p<->p+1;
  settype(x, t): change the type of the first/last letter (identity).
Every step is checked: fence_quiver(new word) == predicted matrix.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'fpst', 'scripts'))
from fence2 import fence_quiver, phi_par
from scan import Scan
from qutil import mutate, mutate_seq, relabel


class Run:
    def __init__(self, w):
        self.w = list(w)
        B, keys = fence_quiver(self.w)
        self.B0 = B
        self.lab = {k: i for i, k in enumerate(keys)}   # key -> original index
        self.muts = []                                  # mutation sequence in original indices
        self.check = True

    def cur(self):
        return fence_quiver(self.w)

    def _verify(self):
        # current quiver must equal mutate_seq(B0, muts) relabelled by lab
        B, keys = fence_quiver(self.w)
        M = mutate_seq(self.B0, self.muts)
        n = len(keys)
        for i in range(n):
            for j in range(n):
                if B[i][j] != M[self.lab[keys[i]]][self.lab[keys[j]]]:
                    raise AssertionError('verification failed')

    def swap(self, p):
        (t0, a), (t1, b) = self.w[p], self.w[p + 1]
        if a == b:
            assert t0 != t1
            self.muts.append(self.lab[p + 1])
            self.w[p], self.w[p + 1] = self.w[p + 1], self.w[p]
        else:
            assert abs(a - b) >= 2 or t0 != t1
            self.w[p], self.w[p + 1] = self.w[p + 1], self.w[p]
            newlab = {}
            for k, v in self.lab.items():
                kk = p + 1 if k == p else (p if k == p + 1 else k)
                newlab[kk] = v
            self.lab = newlab
        if self.check:
            self._verify()

    def braid(self, p):
        (t0, a), (t1, b), (t2, c) = self.w[p:p + 3]
        assert t0 == t1 == t2 and a == c and abs(a - b) == 1
        self.muts.append(self.lab[p + 2])
        self.w[p:p + 3] = [(t0, b), (t0, a), (t0, b)]
        newlab = {}
        for k, v in self.lab.items():
            kk = p + 1 if k == p else (p if k == p + 1 else k)
            newlab[kk] = v
        self.lab = newlab
        if self.check:
            self._verify()

    def settype(self, x, t):
        assert x in (0, len(self.w) - 1)
        self.w[x] = (t, self.w[x][1])
        if self.check:
            self._verify()

    # ---- composite moves ----
    def push_tau_right(self, p, q):
        """move the letter at p (a tau) right to position q by swaps"""
        for r in range(p, q):
            self.swap(r)

    def to_bww(self):
        """FPST Lemma 12.6: repeatedly push the last tau to the end and make it a sigma."""
        while True:
            taus = [x for x, (t, l) in enumerate(self.w) if t == 't']
            # last tau that is not part of the converted tail: process from the right
            if not taus:
                return
            x = taus[-1]
            # find the end of the sigma block right of x that has not been converted yet: push to the very end
            self.push_tau_right(x, len(self.w) - 1)
            self.settype(len(self.w) - 1, 's')
            # mark: converted letters are sigma already, subsequent taus are pushed past them as well

    def cyclic_shift(self):
        """sigma-word: move the last letter to the front (FPST Prop 13.11 proof)."""
        n = len(self.w)
        self.settype(n - 1, 't')
        for r in range(n - 2, -1, -1):
            self.swap(r)
        self.settype(0, 's')


def scan_word_phi1(sc):
    w, vmap = phi_par(sc, 1)
    return w


if __name__ == '__main__':
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from qh_braids import liss_scan, wiring_scan, beta_scan, foata
    for (a, b) in [(4, 3), (4, 4), (5, 4), (5, 5), (6, 4)]:
        sc = Scan(*liss_scan(a, b, 0))
        R = Run(scan_word_phi1(sc))
        R.to_bww()
        beta = [l for (t, l) in R.w]
        print((a, b), 'Liss c=0 -> beta(D) via %d mutations; beta == L+w+R+rev(w):' % len(R.muts),
              beta == list(sc.L) + list(sc.w) + list(sc.R) + list(reversed(sc.w)))


# ------------------------------------------------------------------------------------------------------------------
def commute_to(R, target):
    """Transform R.w (sigma word) into target (same letters, commutation equivalent) by far swaps."""
    for i in range(len(target)):
        if R.w[i][1] == target[i]:
            continue
        j = next(j for j in range(i + 1, len(R.w)) if R.w[j][1] == target[i])
        for r in range(j - 1, i - 1, -1):
            assert abs(R.w[r][1] - R.w[r + 1][1]) >= 2, 'not commutation equivalent'
            R.swap(r)
    assert [l for (t, l) in R.w] == list(target)


def apply_braid_path(R, offset, path_words):
    """path_words: list of sigma words (segment), consecutive ones differing by one braid move modulo
    commutation; apply inside R.w at positions offset.. ."""
    from qh_braids import braid_neighbours, foata, flat
    n = len(path_words[0])
    for cur, nxt in zip(path_words, path_words[1:]):
        seg = [l for (t, l) in R.w[offset:offset + n]]
        assert foata(seg) == foata(cur)
        # find a braid move in seg's class leading to nxt's class: try representatives = flat(foata(seg))
        rep = flat(foata(seg))
        sub = Run.__new__(Run)
        # bring segment to rep by commutations (in R)
        target_full = [l for (t, l) in R.w[:offset]] + rep + [l for (t, l) in R.w[offset + n:]]
        commute_to(R, target_full)
        done = False
        word = rep
        for s in range(n):
            x = word[s]
            t = next((r for r in range(s + 1, n) if abs(word[r] - x) <= 1), None)
            if t is None or word[t] == x:
                continue
            y = word[t]
            u = next((r for r in range(t + 1, n) if abs(word[r] - x) <= 1), None)
            if u is None or word[u] != x:
                continue
            new = word[:s] + word[s + 1:t] + [y, x, y] + word[t + 1:u] + word[u + 1:]
            if foata(new) != foata(nxt):
                continue
            # execute: move x at s right to t-1, move x at u left to t+1, braid at t-1
            for r in range(s, t - 1):
                R.swap(offset + r)
            for r in range(u - 1, t, -1):
                R.swap(offset + r)
            R.braid(offset + t - 1)
            done = True
            break
        assert done


def A(p, n, b):
    from qh_braids import A as AA
    return AA(p, n, b)


def certificate_liss(a, b):
    """Q(Liss(a,b;0)) ~ Q(Liss(a,b;1)) via beta words (P_0P_1)^a and (P_1P_0)^a (cyclic shift)."""
    from qh_braids import liss_scan
    sc0 = Scan(*liss_scan(a, b, 0)); sc1 = Scan(*liss_scan(a, b, 1))
    R0 = Run(scan_word_phi1(sc0)); R0.to_bww(); n_tau0 = len(R0.muts)
    R1 = Run(scan_word_phi1(sc1)); R1.to_bww(); n_tau1 = len(R1.muts)
    commute_to(R0, A(0, 2 * a, b))
    m = len(A(0, 1, b))
    L = len(R0.w)
    for _ in range(L - m):
        R0.cyclic_shift()
    commute_to(R0, [l for (t, l) in R1.w])
    return len(R0.muts) + n_tau1, (n_tau0, n_tau1)


def certificate_wiring(a, b, c, kpath):
    """Q(Wiring(a,b;c)) ~ Q(Liss(a,b;c+1)) for b | a via K(b) applied to the klub part."""
    from qh_braids import wiring_scan, liss_scan
    scw = Scan(*wiring_scan(a, b, c)); scl = Scan(*liss_scan(a, b, (c + 1) % 2))
    Rw = Run(scan_word_phi1(scw)); Rw.to_bww()
    Rl = Run(scan_word_phi1(scl)); Rl.to_bww()
    # beta(W) = A(c+1, a) A(c+a, a); normalise
    commute_to(Rw, A(c + 1, a, b) + A(c + a, a, b))
    off = len(A(c + 1, a, b))
    p = c + a
    for g in range(a // b):
        seg_len = len(A(p, b, b))
        path = kpath[(p % 2)]          # path from A(p,b) to A(p+1,b) (as words)
        apply_braid_path(Rw, off, path)
        off += seg_len
        p += b
    commute_to(Rw, [l for (t, l) in Rl.w])
    return len(Rw.muts) + len(Rl.muts)


def kpaths(b):
    from qh_braids import find_path, flat
    out = {}
    for q in (0, 1):
        path = find_path(A(q, b, b), A(q + 1, b, b))
        out[q] = [flat(x) for x in path] if path else [A(q, b, b)]
    return out


def main2():
    import time
    for (a, b) in [(5, 5), (6, 4), (6, 6), (8, 4), (9, 3), (10, 4), (12, 3)]:
        t0 = time.time()
        n, taus = certificate_liss(a, b)
        print('Liss(%d,%d;0) ~ Liss(%d,%d;1): verified certificate with %d mutations (%.1fs)' % (a, b, a, b, n, time.time() - t0), flush=True)
    for (a, b) in [(5, 5), (6, 6), (8, 4), (9, 3), (12, 3), (4, 4), (6, 3), (6, 2)]:
        t0 = time.time()
        kp = kpaths(b)
        for c in (0, 1):
            n = certificate_wiring(a, b, c, kp)
            print('Wiring(%d,%d;%d) ~ Liss(%d,%d;%d): verified certificate with %d mutations (%.1fs)' % (a, b, c, a, b, (c + 1) % 2, n, time.time() - t0), flush=True)


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'certs':
    main2()

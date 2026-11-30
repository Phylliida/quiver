"""Experiment: do ACCEL-R reduction firings alternate between affine letters of the macro-word?

Setting (PROVER-PROMPT-DESCENT.md, DESCENT-ATTEMPT.md):
  * A symmetric GCM, phi = lam o w^{-1} with lam > 0 on simple roots, so Pi_phi = w{e_i}.
  * State: basis of roots in P; ACCEL-R with thick steps, episodes, reductions by single firings.
  * For each firing of the top vector y at sigma: compute y's auxiliary descent in Pi-coordinates,
    split it greedily into maximal runs whose fired node set has PSD Gram; in a run, steps in an affine
    component form one letter, steps in a finite component are single letters. The firing's block is the
    letter of the step at which sigma turns negative ('N' if never).

Usage: python3 macrodepth_exp.py [seed] [trials]
"""
import sys, random
from fractions import Fraction
from itertools import combinations

def det(M):
    """Exact determinant (Bareiss-free Fraction elimination) of a small integer matrix."""
    M = [[Fraction(x) for x in row] for row in M]; n = len(M); d = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None: return Fraction(0)
        if piv != c: M[c], M[piv] = M[piv], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            for k in range(c, n): M[r][k] -= f * M[c][k]
    return d

def sub(A, nodes):
    return [[A[a][b] for b in nodes] for a in nodes]

def refl(A, v, i):
    """s_i(v) = v - <v, e_i> e_i, form <x,y> = x^T A y."""
    p = sum(v[k] * A[k][i] for k in range(len(v)))
    w = list(v); w[i] -= p
    return w

def apply_word(A, word, v):
    for i in word:
        v = refl(A, v, i)
    return v

def is_psd(M):
    """All principal minors >= 0 (exact; fine for size <= 6)."""
    n = len(M)
    return all(det(sub(M, list(c))) >= 0 for r in range(1, n + 1) for c in combinations(range(n), r))

def components(A, nodes):
    nodes = list(nodes); seen = set(); comps = []
    for s in nodes:
        if s in seen: continue
        stack = [s]; comp = []; seen.add(s)
        while stack:
            a = stack.pop(); comp.append(a)
            for b in nodes:
                if b not in seen and A[a][b] != 0:
                    seen.add(b); stack.append(b)
        comps.append(sorted(comp))
    return comps

class Setting:
    def __init__(self, A, w, lam):
        self.A = A; self.n = len(A); self.w = w; self.winv = list(reversed(w)); self.lam = lam
    def coords(self, v):            # Pi-coordinates of v = standard coordinates of w^{-1} v
        return apply_word(self.A, self.winv, v)
    def h(self, v):
        return float(sum(l * c for l, c in zip(self.lam, self.coords(v))))
    def pos(self, v):
        c = self.coords(v); return all(x >= 0 for x in c) and any(x != 0 for x in c)
    def ip(self, x, y):
        n = self.n; return sum(x[a] * self.A[a][b] * y[b] for a in range(n) for b in range(n))

def aux_letters(S, y):
    """Auxiliary descent of y in Pi-coordinates; returns list of (node, letter_label) per step,
    as reflections in Pi-coordinates (simple reflections of the standard system acting on coords)."""
    A = S.A; c = list(S.coords(y)); steps = []
    while True:
        cand = [i for i in range(S.n) if sum(c[k] * A[k][i] for k in range(S.n)) > 0]
        nz = [k for k in range(S.n) if c[k] != 0]
        if len(nz) == 1 and c[nz[0]] == 1:      # simple root: one more reflection makes it negative
            steps.append(nz[0]); break
        i = min(cand)                               # exists: 2 = sum c_i <y, pi_i>
        c = refl(A, c, i); steps.append(i)
    # greedy maximal PSD runs
    labels = []; run = []; run_id = 0
    def flush(run, run_id):
        if not run: return []
        nodes = sorted(set(run)); comps = components(A, nodes); out = []
        cid = {a: k for k, comp in enumerate(comps) for a in comp}
        # inside a PSD run every component is PSD; it is affine iff its Gram matrix is singular
        aff = {k: det(sub(A, comp)) == 0 for k, comp in enumerate(comps)}
        for a in run:
            k = cid[a]
            out.append(f"A{run_id}.{k}" if aff[k] else "S")
        return out
    for i in steps:
        nodes = sorted(set(run + [i]))
        if is_psd(sub(A, nodes)):
            run.append(i)
        else:
            labels += flush(run, run_id); run_id += 1; run = [i]
    labels += flush(run, run_id)
    return steps, labels

def md_upper(S, v):
    """Letters of the greedy macro-word of v: single letters + distinct affine letters."""
    steps, labels = aux_letters(S, v)
    return sum(1 for l in labels if l == "S") + len(set(l for l in labels if l.startswith("A")))

TRACE = []
def record(S, state):
    TRACE.append(sum(md_upper(S, v) for v in state))

def block_of(S, y, sigma):
    steps, labels = aux_letters(S, y)
    c = list(S.coords(sigma))
    for t, i in enumerate(steps):
        c2 = refl(S.A, c, i)
        if all(x <= 0 for x in c2) and any(x != 0 for x in c2):
            return labels[t]
        c = c2
    return "N"

def accel_r(S, state, I, log, depth=0, budget=[200000]):
    while True:
        budget[0] -= 1
        if budget[0] < 0: raise RuntimeError("budget")
        pairs = [(a, b) for a in I for b in I if a < b and S.ip(state[a], state[b]) > 0]
        if not pairs: return
        thick = None
        for a, b in pairs:
            x, y = (a, b) if S.h(state[a]) < S.h(state[b]) else (b, a)
            mv = euclid(S, state[x], state[y])
            if mv[2]: thick = (x, y, mv); break
        if thick:
            x, y, (nx, ny, _) = thick; state[x], state[y] = nx, ny; log.append(("thick", depth)); record(S, state); continue
        ytop = max(I, key=lambda a: S.h(state[a]))
        accel_r(S, state, [a for a in I if a != ytop], log, depth + 1, budget)
        # reduce ytop modulo the rest
        rest = [a for a in I if a != ytop]; seq = []
        while True:
            budget[0] -= 1
            if budget[0] < 0: raise RuntimeError("budget")
            y = state[ytop]; hy = S.h(y); fired = False
            for s in sorted(rest):
                p = S.ip(y, state[s])
                if p > 0 and hy - p * S.h(state[s]) > 1e-9:
                    seq.append(block_of(S, y, state[s]))
                    state[ytop] = [a - p * b for a, b in zip(y, state[s])]; fired = True; record(S, state); break
            if not fired: break
        log.append(("reduction", depth, len(rest), seq))

def euclid(S, x, y):
    """Euclidean macro-move on positive pair (x shorter). Returns (new_x, new_y, thick)."""
    a = S.ip(x, y); hx, hy = S.h(x), S.h(y)
    if a == 2 and hy < 2 * hx:
        d = [b - c for b, c in zip(y, x)]; dh = S.h(d); k = int(hx // dh)
        u = [b - k * c for b, c in zip(x, d)]; v = [b - c for b, c in zip(d, u)]
        return u, v, S.h(u) * S.h(v) <= hx * hy / 2
    z = [b - a * c for b, c in zip(y, x)]
    if not S.pos(z): z = [-b for b in z]
    return x, z, S.h(z) <= hy / 2

EXAMPLES = {
    "A1~+v": [[2, -2, -1], [-2, 2, -1], [-1, -1, 2]],
    "two A1~": [[2, -2, 0, -1], [-2, 2, -1, 0], [0, -1, 2, -2], [-1, 0, -2, 2]],
    "A2~+v": [[2, -1, -1, -1], [-1, 2, -1, 0], [-1, -1, 2, 0], [-1, 0, 0, 2]],
    "A1~ in 5-cycle": [[2, -1, 0, 0, -2], [-1, 2, -1, 0, 0], [0, -1, 2, -1, 0], [0, 0, -1, 2, -1], [-2, 0, 0, -1, 2]],
}

def potential_stats(trace):
    """max steps without strict decrease, number of increases."""
    best = 0; cur = 0; inc = 0
    for a, b in zip(trace, trace[1:]):
        if b < a: cur = 0
        else:
            cur += 1; best = max(best, cur)
            if b > a: inc += 1
    return best, inc

def run(seed=0, trials=30, Lmax=16, lammax=50.0):
    rng = random.Random(seed)
    for name, A in EXAMPLES.items():
        pot_best = 0; pot_inc = 0; pot_steps = 0
        n = len(A); stats = {"firings": 0, "S": 0, "N": 0, "A": 0, "switch": 0, "longest_A_noS": 0}
        examples = []; maxlen = 0
        for _ in range(trials):
            L = rng.randint(max(6, Lmax // 2), Lmax); w = [rng.randrange(n) for _ in range(L)]
            lam = [rng.uniform(1, lammax) for _ in range(n)]
            S = Setting(A, w, lam)
            state = []
            for i in range(n):
                e = [0] * n; e[i] = 1
                state.append(e if S.pos(e) else [-x for x in e])
            log = []
            TRACE.clear(); record(S, state)
            try:
                accel_r(S, state, list(range(n)), log)
            except RuntimeError:
                continue
            b_, i_ = potential_stats(TRACE); pot_best = max(pot_best, b_); pot_inc += i_; pot_steps += len(TRACE) - 1
            for ev in log:
                if ev[0] != "reduction": continue
                seq = ev[3]; stats["firings"] += len(seq); maxlen = max(maxlen, len(seq))
                run_noS = 0; last_aff = None
                for lab in seq:
                    if lab == "S": stats["S"] += 1; run_noS = 0; last_aff = None
                    elif lab == "N": stats["N"] += 1
                    else:
                        stats["A"] += 1; run_noS += 1
                        if last_aff is not None and lab != last_aff: stats["switch"] += 1
                        last_aff = lab
                    stats["longest_A_noS"] = max(stats["longest_A_noS"], run_noS)
                if any(l.startswith("A") for l in seq) and len(examples) < 3:
                    examples.append(seq[:40])
        print(name, stats, "max_reduction_len", maxlen)
        print("   potential U: steps", pot_steps, "| max steps without strict drop", pot_best, "| increases", pot_inc)
        for e in examples: print("   ", " ".join(e))

if __name__ == "__main__":
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    Lmax = int(sys.argv[3]) if len(sys.argv) > 3 else 16
    lammax = float(sys.argv[4]) if len(sys.argv) > 4 else 50.0
    run(seed, trials, Lmax, lammax)

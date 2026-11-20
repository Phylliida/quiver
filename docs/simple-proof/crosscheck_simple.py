"""Cross-check mutation_acyclic_simple.py against Lean's #eval of the same definitions.
Writes a Lean file, runs it with `lake env lean`, and compares the printed values."""
import random, subprocess, sys, os
sys.path.insert(0, '/home/bepis/math/quiver-mutation')
import mutation_acyclic_simple as m

random.seed(7)
LEAN = os.path.expanduser('~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin')
P = 1000000007

def lmat(B):
    n = len(B)
    if n == 0: return "(!![] : Mat 0)"
    return "(!![" + "; ".join(", ".join(str(x) for x in row) for row in B) + "] : Mat %d)" % n

def lvec(v):
    return "(![" + ", ".join(str(x) for x in v) + "] : Vec %d)" % len(v)

def lrows(r):
    return "(![" + ", ".join("![" + ", ".join(str(x) for x in v) + "]" for v in r) + "] : Fin %d → Vec %d)" % (len(r), len(r))

PERMS = {2: {(0, 1): "Equiv.refl _", (1, 0): "Equiv.swap 0 1"},
         3: {(0, 1, 2): "Equiv.refl _", (1, 0, 2): "Equiv.swap 0 1", (0, 2, 1): "Equiv.swap 1 2",
             (2, 1, 0): "Equiv.swap 0 2"}}

def rand_upper(n, w):
    B = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            b = random.randint(0, w); B[i][j], B[j][i] = b, -b
    return tuple(map(tuple, B))

def rand_skew(n, w):
    B = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            b = random.randint(-w, w); B[i][j], B[j][i] = b, -b
    return tuple(map(tuple, B))

lines = ["import QuiverMutation.SimpleComputable", "open QuiverMutation", "",
         "def bits (l : List Bool) : String := String.ofList (l.map fun b => if b then '1' else '0')", ""]

def bits(it):
    return '"' + "".join('1' if b else '0' for b in it) + '"'
expect = []
# 1. the closed-form bound
pairs = [(0, 0), (1, 0), (1, 2), (2, 1), (3, 1), (4, 2), (5, 1)]
lines.append("#eval [" + ", ".join(f"(XNall {a} {b} % {P}, Nat.log 10 (XNall {a} {b}))" for a, b in pairs) + "]")
vals = []
for a, b in pairs:
    x = m.XNall(a, b)
    vals.append(f"({x % P}, {len(str(x)) - 1})")
expect.append("[" + ", ".join(vals) + "]")
# 2. the root test
for B0 in [rand_upper(3, 2), rand_upper(3, 3), ((0, 1, 1), (-1, 0, 1), (-1, -1, 0))]:
    vs = [tuple(random.randint(-4, 4) for _ in range(3)) for _ in range(120)]
    lines.append("#eval bits [" + ", ".join(f"isRealRootB (cartan {lmat(B0)}) {lvec(v)}" for v in vs) + "]")
    expect.append(bits(m.is_real_root_b(m.cartan(B0), v) for v in vs))
# 3. the certificate check (random, plus valid ones from seeds)
def seed_cvecs(B0, seq):
    from itertools import permutations
    sys.path.insert(0, '/home/bepis/math/quiver-mutation/docs/simple-proof')
    n = len(B0); B = [list(r) for r in B0]; C = [[int(i == j) for j in range(n)] for i in range(n)]
    pos = lambda x: max(x, 0)
    for k in seq:
        C = [[-C[i][j] if j == k else C[i][j] + pos(C[i][k]) * pos(B[k][j]) - pos(-C[i][k]) * pos(-B[k][j])
              for j in range(n)] for i in range(n)]
        B = [list(r) for r in m.mutate(B, k)]
    return tuple(map(tuple, B)), [tuple(C[i][a] for i in range(n)) for a in range(n)]
for n in (2, 3):
    cases = []
    for _ in range(60):
        B0 = rand_upper(n, 2)
        if random.random() < 0.5:
            Bt, cv = seed_cvecs(B0, [random.randrange(n) for _ in range(random.randint(0, 5))])
            s = random.choice(list(PERMS[n]))
            r = [cv[s[a]] for a in range(n)]
            M = tuple(tuple(Bt[s[a]][s[b]] for b in range(n)) for a in range(n))
            sig = tuple(range(n)) if random.random() < 0.5 else random.choice(list(PERMS[n]))
        else:
            r = [tuple(random.randint(-2, 2) for _ in range(n)) for _ in range(n)]
            M = rand_skew(n, 2); sig = random.choice(list(PERMS[n]))
        cases.append((B0, r, sig, M))
    lines.append("#eval bits [" + ", ".join(
        f"(Certificate.mk {lmat(B0)} {lrows(r)} ({PERMS[n][sig]})).check {lmat(M)}" for B0, r, sig, M in cases) + "]")
    expect.append(bits(m.check(B0, r, sig, M) for B0, r, sig, M in cases))
# 4. the certificate search (n = 2, box 1)
Ms = [((0, 1), (-1, 0)), ((0, -1), (1, 0)), ((0, 2), (-2, 0)), ((0, 0), (0, 0)), ((0, 3), (-3, 0))]
lines.append("#eval bits [" + ", ".join(f"certSearch 1 {lmat(M)}" for M in Ms) + "]")
expect.append(bits(m.cert_search(1, M) for M in Ms))
# 5. rounds of the breadth-first search (card and an order-independent hash). Lean decides
# `M ∈ matBox n K` by building the whole box (5^(n^2) matrices), so this is only feasible for n = 2.
def h(S):
    return sum(sum((i * 7 + j * 13 + 1) * M[i][j] for i in range(len(M)) for j in range(len(M))) ** 2 for M in S) % P
for B in [((0, 1), (-1, 0)), ((0, 2), (-2, 0)), ((0, 0), (0, 0))]:
    K = max(m.max_abs(B), 2)
    out = []
    S = frozenset([B])
    for j in range(4):
        out.append(f"({len(S)}, {h(S)})")
        S = m.bfs_step(K, S)
    expect.append("[" + ", ".join(out) + "]")
    lines.append("#eval (List.range 4).map fun j => let S := (bfsStep " + str(K) + ")^[j] {" + lmat(B) + "}; "
                 "(S.card, (∑ M ∈ S, (∑ i : Fin 2, ∑ j : Fin 2, ((i : ℤ) * 7 + (j : ℤ) * 13 + 1) * M i j) ^ 2) % " + str(P) + ")")
# 6. the procedure on the empty quiver
lines.append("#eval decideSimpleC (!![] : Mat 0)")
expect.append(str(m.decide_simple_c(())).lower())

open('/tmp/claude-1000/-home-bepis-math/cc78881e-a880-4534-b1ff-ca33f96b8042/scratchpad/xsimple.lean', 'w').write("\n".join(lines) + "\n")
res = subprocess.run(['lake', 'env', 'lean', '/tmp/claude-1000/-home-bepis-math/cc78881e-a880-4534-b1ff-ca33f96b8042/scratchpad/xsimple.lean'],
                     cwd='/home/bepis/math/quiver-mutation/lean', capture_output=True, text=True,
                     env={**os.environ, 'PATH': LEAN + ':' + os.environ['PATH']}, timeout=3000)
got = [l.strip() for l in res.stdout.strip().split("\n") if l.strip() and not l.startswith("/")]
names = ["XNall values"] + ["root test (%d)" % i for i in range(3)] + ["check n=2", "check n=3", "certSearch 1",
         "bfs rounds (a)", "bfs rounds (b)", "bfs rounds (c)", "decideSimpleC Mat 0"]
if res.stderr.strip(): print("stderr:", res.stderr[:2000])
ok = True
for name, e, g in zip(names, expect, got):
    same = e.replace(" ", "") == g.replace(" ", "")
    ok &= same
    print(f"{name:22s} {'MATCH' if same else 'DIFFER'}")
    if not same: print("  python:", e[:300]); print("  lean:  ", g[:300])
print("ALL MATCH" if ok and len(got) == len(expect) else f"MISMATCH ({len(got)} lean outputs, {len(expect)} expected)")

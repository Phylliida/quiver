# Numerical sanity check of reduction (C): a standard TM (write + move per step) compiled directly to a
# modular machine with M = nS + Q + 3 and (2Q + 2)(nS + 1) quadruples (normal + mirrored state rules,
# two cleanup phases, no back states). One modular step per TM step; halting reaches (0, 0).
def parse(s):
    rows = s.split('_'); tbl = {}
    for q, row in enumerate(rows):
        for sym in range(len(row)//3):
            e = row[3*sym:3*sym+3]
            tbl[(q, sym)] = None if e == '---' or e[2] == 'Z' and False else (int(e[0]), e[1], ord(e[2]) - 65) if e != '---' else None
    return len(rows), len(rows[0])//3, tbl

def compile_std(Q, nS, tbl):
    M = nS + Q + 3
    stD = lambda q: nS + 1 + q; glD = nS + 1 + Q; erD = nS + 2 + Q
    def rule(q, d):
        e = tbl.get((q, max(d - 1, 0)))
        if e is None or e[2] >= Q:      # halt ('---', or a transition into a halting state letter)
            return (max(d - 1, 0) + 1) * M + glD, 'L'
        w, D, q2 = e
        return (w + 1) * M + stD(q2), D
    delta = {}
    for q in range(Q):
        for d in range(nS + 1):
            delta[(stD(q), d)] = rule(q, d); delta[(d, stD(q))] = rule(q, d)
    for a in range(nS + 1):
        delta[(a, glD)] = (erD, 'R') if a == 0 else (a * M + glD, 'L')
    for b in range(nS + 1):
        delta[(erD, b)] = (0, 'R') if b == 0 else (erD, 'R')
    return M, delta, stD

def mstep(M, delta, p):
    a, b = p[0] % M, p[1] % M
    if (a, b) not in delta: return None
    c, D = delta[(a, b)]
    return (p[0] // M * M * M + c, p[1] // M) if D == 'R' else (p[0] // M, p[1] // M * M * M + c)

def tapeval(M, L): 
    v = 0
    for s in reversed(L): v = s + 1 + M * v
    return v

def tm_run(Q, nS, tbl, steps):
    # standard semantics: (q, left list nearest-first, head, right list nearest-first)
    q, L, h, R = 0, [], 0, []
    trace = [(q, list(L), h, list(R))]
    for _ in range(steps):
        e = tbl.get((q, h))
        if e is None or e[2] >= Q: return trace, True
        w, D, q2 = e
        if D == 'R': L = [w] + L; h = R[0] if R else 0; R = R[1:]
        else: R = [w] + R; h = L[0] if L else 0; L = L[1:]
        q = q2; trace.append((q, list(L), h, list(R)))
    return trace, False

def check(name, s, steps):
    Q, nS, tbl = parse(s)
    M, delta, stD = compile_std(Q, nS, tbl)
    nquads = len(delta)
    assert nquads == (2 * Q + 2) * (nS + 1)
    trace, halted = tm_run(Q, nS, tbl, steps)
    p = (stD(0), 0)
    for t, (q, L, h, R) in enumerate(trace):
        # p must represent the configuration, in normal or mirrored form (head digit = h + 1 or virgin 0)
        reps = set()
        for hd in ([h + 1] if h != 0 else [0, 1]):
            reps.add((tapeval(M, L) * M + stD(q), tapeval(M, R) * M + hd))
            reps.add((tapeval(M, L) * M + hd, tapeval(M, R) * M + stD(q)))
        # tapes may carry explicit trailing blanks (digit 1) where the TM trace has none: normalise
        def norm(x):
            ds = []
            while x: ds.append(x % M); x //= M
            return ds
        ok = p in reps or any(norm(p[0])[:len(norm(r[0]))] == norm(r[0]) and norm(p[1])[:len(norm(r[1]))] == norm(r[1]) and
                              all(dd == 1 for dd in norm(p[0])[len(norm(r[0])):] + norm(p[1])[len(norm(r[1])):]) for r in reps)
        assert ok, (name, t, p, (q, L, h, R))
        if t + 1 < len(trace): p = mstep(M, delta, p)
    if halted:
        n = 0
        while p is not None and p != (0, 0):
            p = mstep(M, delta, p); n += 1
        assert p == (0, 0), (name, p)
    print(f"{name}: Q={Q} nS={nS} M={M} quads={nquads} ; {len(trace)-1} TM steps = {len(trace)-1} modular steps; "
          f"halted={halted}" + (f", cleanup reached (0,0)" if halted else ""))

check("BB(2) 1RB1LB_1LA---", "1RB1LB_1LA---", 100)
check("BB(3) 1RB---_0RC1RB_1LC1LA", "1RB---_0RC1RB_1LC1LA", 100)
check("BB(4) 1RB1LB_1LA0LC_---1LD_1RD0RA", "1RB1LB_1LA0LC_---1LD_1RD0RA", 200)
check("Antihydra", "1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA", 3000)
# direction-pruned count for Antihydra: normal forms for start + R-targets, mirrored for L-targets
Q, nS, tbl = parse("1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA")
Rt = {0} | {e[2] for e in tbl.values() if e and e[1] == 'R'}; Lt = {e[2] for e in tbl.values() if e and e[1] == 'L'}
print("Antihydra pruned: normal-form states", sorted(Rt), "mirrored-form states", sorted(Lt),
      "quads =", (len(Rt) + len(Lt) + 2) * (nS + 1))

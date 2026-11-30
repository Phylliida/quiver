# Cross-check of the slim exporter: the slim quiver must be the principal submatrix of the full quiver
# on the image of emb7 (Exec.M7S_apply_emb7). Index maps follow Tang.eTSg / Tang.eT exactly.
import sys
def load(fn):
    with open(fn) as f:
        N = int(f.readline())
        d = {}
        for line in f:
            i, j, b = line.split(); d[(int(i), int(j))] = int(b)
    return N, d
dpair = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]   # dPair in eV4 numbering (b + 2a)
def check(slim, old):
    Ns, S = load(slim); No, O = load(old)
    m = (Ns - 52) // 50
    assert 50 * m + 52 == Ns
    assert No == 4*m + 4*(2*m+4)**2 + 7*(2*m+4)
    F = 2*m + 4
    s_gad, s_fr, s_tri = 4*m, 4*m + (8*m+6)*4, 4*m + (8*m+6)*4 + F
    o_gad, o_fr, o_tri = 4*m, 4*m + F*F*4, 4*m + F*F*4 + F
    def emb(x):
        if x < s_gad: return x
        if x < s_fr:
            g = x - s_gad; P, i = divmod(g, 4)
            if P < 8*m: s, c = divmod(P, 4); f1, f2 = s, 2*m + c
            else: c1, c2 = dpair[P - 8*m]; f1, f2 = 2*m + c1, 2*m + c2
            return o_gad + (f1 * F + f2) * 4 + i
        if x < s_tri: return o_fr + (x - s_fr)
        return o_tri + (x - s_tri)
    img = [emb(x) for x in range(Ns)]
    assert len(set(img)) == Ns            # injective
    bad = 0
    for (i, j), b in S.items():
        I, J = img[i], img[j]
        ob = O.get((I, J)) if I < J else (-O[(J, I)] if (J, I) in O else None)
        if ob != b: bad += 1
    inv = {I: x for x, I in enumerate(img)}
    restricted = sum(1 for (I, J) in O if I in inv and J in inv)
    print(f"{slim}: N={Ns} (m={m}), slim entries {len(S)}, old entries on the image {restricted}, "
          f"mismatches {bad}, old N={No}")
    return bad == 0 and restricted == len(S)
ok = all(check(f"slim_{n}.{t}.txt", f"old_{n}.{t}.txt") for n in sys.argv[1:] for t in "BX")
print("ALL OK" if ok else "FAILURE")

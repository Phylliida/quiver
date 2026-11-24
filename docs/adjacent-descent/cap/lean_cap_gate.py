#!/usr/bin/env python3
"""Numeric gate: ln E for the Lean-provable chain (CAP-LEAN-BLUEPRINT) vs ceil(c(n)) * ln(nA).
All quantities in natural-log space.  Variants:
  CAP : CAP.md's own chain (sanity check against CAP table).
  L1  : Lean chain with existing adjugate bound X1 = n! cB^n (norm_adjugate_le / adjVal_lower).
  L2  : Lean chain with sharpened minor bound X1 = (n-1)! cB^(n-1) and Liouville via X1.
  L0  : L1 but WITHOUT the gstar sharpening (nu at wT n b0) -- shows why M4 is needed.
  LR  : RECOMMENDED chain of CAP-LEAN-BLUEPRINT.md: L1 with cB* = 2nA^n+1 (b-row from adj(rho I - c^-1)).
  LZ  : LR without the sqrt trick in M6 (|psi_s'(e_a)| <= (s'+1/s') Xv directly).
"""
import math, sys
from math import log, lgamma, ceil

def lfact(k): return lgamma(k + 1)
def ladd(a, b):  # log(e^a + e^b)
    m = max(a, b); return m + log(math.exp(a - m) + math.exp(b - m))

def c_of(n): return n**6/2 + 3*n**5/2 + 15*n**4/2 + 15*n**3/4

def chain(n, beta, variant):
    A = 1 + beta
    lA = log(A); ell = log(n * A)
    lTh = log(n) + n * lA                      # Theta = n A^n
    d = n * (n + 1)
    if variant == 'CAP':
        lX1 = lfact(n - 1) + (n - 1) * (log(2) + lTh)
        ldel = -n * ladd(lTh, 0) - log(2 * (2 * n + 1))
        lxi = (1 - n) * (2 * log(n) + (n - 1) * lA + 2 * lX1)
        lAQ = log(2) + 0.5 * lTh
        lThQ = log(n) + n * lAQ
        lX2 = lfact(n - 1) + (n - 1) * (log(2) + lThQ)
        lX3 = log(n) + lAQ + lX2
        lX4 = 2 * log(n) + lAQ + 2 * lX2
        lnu = -2 * (n - 1) * lX3 - lX4
        lh = ldel + 0.5 * (lxi + lnu)
        lk1 = ladd(0, 0.5 * (log(2) + lTh))
        lHp = log(2) + lTh + (n / 2 + 1) * lX1
        lR1 = n * lk1 + lHp - lh
        lG = 0.5 * (log(2) + lTh) + (n - 1) * lA + lR1
    else:
        lcB = ladd(log(n + 1) + n * lA, 0)     # cBound n beta = n A^n + A^n + 1
        lnfc = lfact(n) + n * lcB              # n! cB^n
        lnfcs = lfact(n) + n * ladd(log(2 * n) + n * lA, 0)   # n! cB*^n
        if variant in ('LR', 'LZ'):
            lX1 = lnfcs
            lXv = n * lnfcs
        elif variant in ('L1', 'L0'):
            lX1 = lnfc
            lXv = lX1 + (n - 1) * lnfc         # |vp_a| <= X1 / |a_k0|, |a_k0| >= (n! cB^n)^(1-n)
        else:
            lX1 = lfact(n - 1) + (n - 1) * lcB
            lXv = n * lX1                      # Liouville with conjugates <= X1
        # B0 weights: b0 = floor(sqrt(n + n A^n))
        lb0 = 0.5 * ladd(log(n), lTh)
        if lb0 < 50:
            b0 = math.isqrt(n + n * A**n) if lb0 < 300 else None
            lb0 = log(b0)
        lA0 = ladd(lb0, 0)                     # 1 + b0
        if variant == 'L0':                    # unsharpened gstar: nuLow n (wT n b0)
            lwT = ladd(log(n), log(n) + n * lA0)
            lA0nu = ladd(lwT, 0)
        else:
            lA0nu = lA0
        lcB0 = ladd(log(n + 1) + n * lA0nu, 0)
        lnfc0 = lfact(n) + n * lcB0
        lnu = -((n - 1) * max(0.0, log(n) + lA0nu + lnfc0) + log(n) + lnfc0)
        lKc = log(n) + lA + lnfc + (n - 1) * max(0.0, log(n) + lnfc)
        leta = (1 - n) * ladd(lTh, 0)          # rho - 1 >= (Theta+1)^(1-n)
        ldel = min(leta - log(2) - log(4 * (2 * n + 1)), log(2))
        lss = ladd(log(2) / 6 + lTh, 0)        # s' + 1/s' <= 2^(1/6) Theta + 1
        lht = lss + ((lXv + 0.5 * lKc) if variant == 'LZ' else 0.5 * (lXv + lKc)) - ldel - 0.5 * lnu
        lR1 = n * lA0 + lht                    # (1+b0)^n wall crossings
        lG = (n - 1) * lA + lR1 + lb0          # A^(n-1) R_fr max|V|, max|V| <= b0
    lRbar = log(3) + 2 * lX1 + (d - 1) * (log(3 * n) + lG + 2 * lX1)
    lE = lRbar + lG
    return lE, ell, lG

def main():
    worst = {}
    betas = [1, 2, 3, 5, 10, 100, 10**4, 10**10, 10**30, 10**100]
    for variant in ('CAP', 'L0', 'L1', 'L2', 'LR', 'LZ'):
        print(f"== {variant}: ratio lnE / (ceil(c(n)) ln(nA)) ; log10 E")
        for n in list(range(2, 13)) + [15, 20, 30, 50]:
            row = []
            for beta in betas:
                lE, ell, lG = chain(n, beta, variant)
                r = lE / (ceil(c_of(n)) * ell)
                row.append((beta, r, lE / log(10)))
                worst[(variant, n)] = max(worst.get((variant, n), 0), r)
            s = ' '.join(f"b={b:.0e}:{r:.3f}" if b > 1000 else f"b={b}:{r:.3f}" for b, r, _ in row)
            print(f" n={n:2d} worst={worst[(variant, n)]:.3f}  {s}")
    print("\nlog10 E at (5,3) and (6,2):")
    for variant in ('CAP', 'L1', 'L2', 'LR'):
        print(variant, [round(chain(n, b, variant)[0] / log(10), 1) for n, b in ((5, 3), (6, 2), (3, 1))])

if __name__ == '__main__':
    main()

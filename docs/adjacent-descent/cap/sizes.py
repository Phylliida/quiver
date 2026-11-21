"""log10 sizes of the caps of CAP.md (a priori: they depend only on n and beta = max|b_ij|).

Notation (CAP.md §2; proofs in §4).  A = 1+beta, Theta = n A^n, X1 = (n-1)! (2 Theta)^(n-1),
  delta_* = (Theta+1)^(-n) / (2(2n+1)),         xi_* = (n^2 A^(n-1) X1^2)^(1-n),
  AQ = 2 sqrt(Theta), ThetaQ = n AQ^n, X2 = (n-1)! (2 ThetaQ)^(n-1), X3 = n AQ X2, X4 = n^2 AQ X2^2,
  nu_* = X3^(-2(n-1)) / X4,                      h_* = delta_* sqrt(xi_* nu_*)
                                                  (writeup Lemmas sizes, lower, heights)
  kappa1 = 1 + sqrt(2 Theta),  Hp = 2 Theta X1^(n/2+1)
  R1 = kappa1^n Hp / h_*                          (frame coordinates, CAP Lemma 4)
  G  = sqrt(2 Theta) A^(n-1) R1                   (entries of the simple roots, CAP Lemma 3)
  d  = n(n+1),  R = 3 X1^2 (3 n G X1^2)^(d-1)     (H0/h_min, CAP Lemma 5)
  E  = R G                                        (entry cap, CAP Thm 2(b))
  N  = n binom(floor(R)+n, n)                     (step cap, any rule, CAP Thm 2(c))
  N_gr = n (R1 - 1)                               (step cap, greedy rule, CAP Thm 2(d))
  N_A  = n ((2E+1)^n - 1)                         (steps of the entry-capped program, any input, CAP Thm 1)
  Ebar = (nA)^ceil(c(n)), c(n) = n^6/2+3n^5/2+15n^4/2+15n^3/4   (closed-form cap >= E, CAP Lemma 9; used in the diff)
For comparison, the writeup's caps at a delta-good grid value s^(j) (Lemma caps, Cor. 6n4):
  R_* = 2 Theta X1 / h_*,  N_* = n (1+R_*)^n,  E_* = n! R_*^n,  N'_* = n R_*.
Usage: python3 sizes.py
"""
import math
L10 = math.log10
def lfact(k): return math.lgamma(k + 1) / math.log(10)

def sizes(n, beta):
    A = 1 + beta; Th = n * A ** n
    lTh = L10(Th)
    lX1 = lfact(n - 1) + (n - 1) * (L10(2) + lTh)
    ldel = -n * L10(Th + 1) - L10(2 * (2 * n + 1))
    lxi = (1 - n) * (2 * L10(n) + (n - 1) * L10(A) + 2 * lX1)
    lAQ = L10(2) + lTh / 2
    lThQ = L10(n) + n * lAQ
    lX2 = lfact(n - 1) + (n - 1) * (L10(2) + lThQ)
    lX3 = L10(n) + lAQ + lX2
    lX4 = 2 * L10(n) + lAQ + 2 * lX2
    lnu = -2 * (n - 1) * lX3 - lX4
    lh = ldel + (lxi + lnu) / 2
    lk1 = L10(1 + math.sqrt(2 * Th))
    lHp = L10(2) + lTh + (n / 2 + 1) * lX1
    lR1 = n * lk1 + lHp - lh
    lG = 0.5 * L10(2 * Th) + (n - 1) * L10(A) + lR1
    d = n * (n + 1)
    lR = L10(3) + 2 * lX1 + (d - 1) * (L10(3 * n) + lG + 2 * lX1)
    lE = lR + lG
    lN = L10(n) + n * lR - lfact(n)            # n binom(R+n, n) = n R^n/n! (1+o(1)), R astronomically large
    lNgr = L10(n) + lR1                        # n (R1 - 1) < n R1
    lNA = L10(n) + n * (L10(2) + lE)           # n ((2E+1)^n - 1) < n (2E)^n (1+o(1))
    lRs = L10(2) + lTh + lX1 - lh
    out = dict(Theta=lTh, X1=lX1, inv_h=-lh, R1=lR1, G=lG, R=lR, E=lE, N=lN, N_gr=lNgr, N_A=lNA,
               R_star=lRs, N_star=L10(n) + n * lRs,   # n (1+R_*)^n, R_* astronomically large
               E_star=lfact(n) + n * lRs, Np_star=L10(n) + lRs)
    out['lg'] = math.log(n * A) / math.log(10)
    out['Ebar'] = math.ceil(n ** 6 / 2 + 1.5 * n ** 5 + 7.5 * n ** 4 + 3.75 * n ** 3) * out['lg']
    return out

# measured growth of max|entry| in the certified infinite runs (cap/logs/entry_growth_dps*.log)
LOOPS = {
    'D (U_m, n=5, beta=3)': (5, 3, [('dps1500: 500 digits in 27706 steps', 500.07 / 27706),
                                     ('dps1500: fitted, 2nd half', 0.01404),
                                     ('dps4500: 1500 digits in 45692 steps', 1500.09 / 45692),
                                     ('dps4500: fitted, 2nd half', 0.05671)]),
    'E (B_E, n=6, beta=2)': (6, 2, [('dps1500: 500 digits in 8102 steps', 499.94 / 8102),
                                     ('dps1500: fitted, 2nd half', 0.07116),
                                     ('dps4500: 1500 digits in 27570 steps', 1500.19 / 27570),
                                     ('dps4500: fitted, 2nd half', 0.04320)]),
}

def euclid_steps(digits):
    """Heuristic only: steps of the subtractive Euclidean algorithm on a 'typical' real ratio until the
    convergent denominators have `digits` decimal digits.  Levy: log q_k ~ k pi^2/(12 ln 2), i.e. 0.5153
    decimal digits per partial quotient; Khinchin: a_1+...+a_k ~ k log2 k (in probability)."""
    k = digits / (math.pi ** 2 / (12 * math.log(2)) / math.log(10))
    return k * math.log2(k)

if __name__ == '__main__':
    keys = ['inv_h', 'R1', 'G', 'R', 'E', 'Ebar', 'N', 'N_gr', 'N_A']
    print('log10 of each quantity (a priori caps of CAP.md; inv_h = 1/h_*)')
    print('%3s %4s ' % ('n', 'beta') + ' '.join('%11s' % k for k in keys))
    for n, beta in [(3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3), (6, 1), (6, 2)]:
        S = sizes(n, beta)
        print('%3d %4d ' % (n, beta) + ' '.join('%11.5g' % S[k] for k in keys))
    print()
    print('writeup caps at a delta-good grid value (Lemma caps, Cor. 6n4), log10')
    print('%3s %4s %11s %11s %11s %11s' % ('n', 'beta', 'R_*', 'N_*', 'E_*', "N'_*"))
    for n, beta in [(3, 1), (4, 1), (5, 3), (6, 2)]:
        S = sizes(n, beta)
        print('%3d %4d %11.5g %11.5g %11.5g %11.5g' % (n, beta, S['R_star'], S['N_star'], S['E_star'], S['Np_star']))
    print()
    print('exponents in units of lg = log(nA):  log X / lg   (leading orders: R1 ~ n^4/2, R ~ n^6/2, N ~ n^7/2)')
    print('%3s %4s ' % ('n', 'beta') + ' '.join('%11s' % k for k in keys))
    for n, beta in [(3, 1), (4, 1), (5, 2), (6, 1), (8, 1), (10, 1), (20, 1)]:
        S = sizes(n, beta)
        print('%3d %4d ' % (n, beta) + ' '.join('%11.5g' % (S[k] / S['lg']) for k in keys))
    print()
    print('steps needed to reach the entry cap E in the certified infinite runs, if the measured growth persists')
    for name, (n, beta, rates) in LOOPS.items():
        S = sizes(n, beta)
        print('%s: log10 E = %.6g, log10 Ebar = %.6g, log10 N = %.6g, log10 N_A = %.6g'
              % (name, S['E'], S['Ebar'], S['N'], S['N_A']))
        for lab, r in rates:
            print('    %-38s %.5f digits/step  ->  about %.3g steps to E, %.3g steps to Ebar'
                  % (lab, r, S['E'] / r, S['Ebar'] / r))
        print('    %-38s %.3g steps to E, %.3g steps to Ebar'
              % ('heuristic (Levy+Khinchin, typical ratio)', euclid_steps(S['E']), euclid_steps(S['Ebar'])))
    print('heuristic check against the measured runs: steps to 500 / 1500 digits = %.3g / %.3g'
          % (euclid_steps(500), euclid_steps(1500)))

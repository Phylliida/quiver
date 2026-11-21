"""Numerical sanity check of the closed-form bound of CAP.md, Lemma 9 (Appendix):

    ln E(n,beta) <= c(n) * ln(nA),   c(n) = n^6/2 + 3n^5/2 + 15n^4/2 + 15n^3/4,   A = 1+beta,

together with each intermediate inequality of its proof (all in units of l = ln(nA)).
The proof in CAP.md is the argument; this script only re-checks it on a grid of (n, beta),
including very large beta (the ratio ln E / ln(nA) increases with beta).
Usage: python3 closed_form_check.py
"""
import math

def lfact(k): return math.lgamma(k + 1)

def check(n, beta):
    A = 1 + beta; l = math.log(n * A)
    lTh = math.log(n) + n * math.log(A)
    lX1 = lfact(n - 1) + (n - 1) * (math.log(2) + lTh)
    ldel = n * math.log1p(math.exp(lTh)) if lTh < 700 else n * lTh   # ln(Theta+1) ~ ln Theta for huge Theta
    ldel += math.log(2 * (2 * n + 1))                                 # ln(1/delta_*)
    lxi = (n - 1) * (2 * math.log(n) + (n - 1) * math.log(A) + 2 * lX1)  # ln(1/xi_*)
    lAQ = math.log(2) + lTh / 2
    lThQ = math.log(n) + n * lAQ
    lX2 = lfact(n - 1) + (n - 1) * (math.log(2) + lThQ)
    lX3 = math.log(n) + lAQ + lX2
    lX4 = 2 * math.log(n) + lAQ + 2 * lX2
    lnu = 2 * (n - 1) * lX3 + lX4                                      # ln(1/nu_*)
    lh = ldel + (lxi + lnu) / 2                                        # ln(1/h_*)
    hs = 0.5 * (math.log(2) + lTh)                                     # ln sqrt(2 Theta)
    lk = n * (hs + math.log1p(math.exp(-hs)))                          # ln kappa1^n = n ln(1+sqrt(2 Theta))
    lHp = math.log(2) + lTh + (n / 2 + 1) * lX1
    lR1 = lk + lHp + lh
    lG = 0.5 * (math.log(2) + lTh) + (n - 1) * math.log(A) + lR1
    d = n * (n + 1)
    lR = math.log(3) + 2 * lX1 + (d - 1) * (math.log(3 * n) + lG + 2 * lX1)
    lE = lR + lG
    # the claimed intermediate bounds, in units of l
    claims = [
        ('ln X1 <= (n^2-2) l', lX1, (n * n - 2)),
        ('ln 1/delta <= (n^2+2) l', ldel, n * n + 2),
        ('ln 1/xi <= (2n^3-n^2-4n+3) l', lxi, 2 * n ** 3 - n * n - 4 * n + 3),
        ('ln 1/nu <= (n^4-n^3+5n^2-4.5n) l', lnu, n ** 4 - n ** 3 + 5 * n * n - 4.5 * n),
        ('ln 1/h <= (n^4/2+n^3/2+3n^2-4.25n+3.5) l', lh, n ** 4 / 2 + n ** 3 / 2 + 3 * n * n - 4.25 * n + 3.5),
        ('ln Hp <= (n^3/2+n^2-2) l', lHp, n ** 3 / 2 + n * n - 2),
        ('ln R1 <= (n^4/2+n^3+4.5n^2-4.25n+1.5) l', lR1, n ** 4 / 2 + n ** 3 + 4.5 * n * n - 4.25 * n + 1.5),
        ('ln G <= (n^4/2+n^3+4.5n^2-2.75n+0.5) l', lG, n ** 4 / 2 + n ** 3 + 4.5 * n * n - 2.75 * n + 0.5),
        ('ln E <= c(n) l', lE, n ** 6 / 2 + 1.5 * n ** 5 + 7.5 * n ** 4 + 3.75 * n ** 3),
    ]
    bad = [(name, val / l, cst) for name, val, cst in claims if val > cst * l]
    return lE / l, bad

if __name__ == '__main__':
    worst = {}
    nbad = 0
    for n in range(3, 31):
        for beta in [1, 2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 50, 100, 300, 1000, 10 ** 4, 10 ** 5, 10 ** 6,
                     10 ** 9, 10 ** 15, 10 ** 30, 10 ** 100]:
            r, bad = check(n, beta)
            nbad += len(bad)
            for b in bad: print('VIOLATION', n, beta, b)
            c = n ** 6 / 2 + 1.5 * n ** 5 + 7.5 * n ** 4 + 3.75 * n ** 3
            if r / c > worst.get(n, (0,))[0]: worst[n] = (r / c, beta)
    print('violations:', nbad)
    print(' n   max over beta of (ln E / ln(nA)) / c(n)   [attained at beta]')
    for n in sorted(worst):
        print('%3d   %.4f   [%g]' % (n, worst[n][0], worst[n][1]))

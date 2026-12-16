# Log-space check of the manuscript cap chain against the program's exponent.
from math import log, lgamma, sqrt, floor
def chain(n, lnA):
    A_is_small = lnA < 30
    lnn = log(n)
    l = lnn + lnA                      # ln(nA)
    lnTh = lnn + n*lnA                 # Theta = n A^n
    ln2Th = log(2) + lnTh
    lnX = lgamma(n) + (n-1)*ln2Th      # (n-1)! (2Theta)^(n-1)
    # beta0 = floor(sqrt(n+Theta)) <= sqrt(2 Theta)
    lnb0 = 0.5*ln2Th
    ln1b0 = log(1+__import__('math').exp(lnb0)) if lnb0 < 700 else lnb0
    lnThN = max(lnTh, n*ln1b0) + log(2)          # Theta + (1+b0)^n <= 2 max
    lnMN = lnn + lnb0 + lgamma(n) + (n-1)*lnThN
    lnnuinv = (n-1)*(lnMN + ln2Th)
    lnK = lnn + log(2)+ (lnA if A_is_small else lnA) + lnX + (n-1)**2*ln2Th   # nA X (2Th)^((n-1)^2); A<=2^... use ln(nA)
    lnK = l + lnX + (n-1)**2*ln2Th
    lnTh1 = log(2) + lnTh               # Theta+1 <= 2Theta
    lndeltainv = (n-1)*lnTh1 + log(4*(2*n+1))
    lnHt = log(1+2**0.125) + lnTh + 0.5*(lnK + n*lnX) + lndeltainv + 0.5*lnnuinv
    lnRfr = n*ln1b0 + lnHt
    lnG = (n-1)*lnA + lnRfr + lnb0
    d = n*(n+1)
    lnRbar = log(3) + 2*lnX + (d-1)*(log(3*n) + lnG + 2*lnX)
    lnE = lnG + lnRbar
    expo = (2*n**6 + 6*n**5 + 30*n**4 + 15*n**3 + 3)//4
    budget = expo*l
    return lnE/budget, lnG/l, lnRbar/l
worst = 0
for n in range(3, 61):
    for beta in [1,2,3,5,10,100,10**4,10**10,10**30,10**100]:
        lnA = log(1+beta)
        r, g, rb = chain(n, lnA)
        worst = max(worst, r)
        if beta in (1, 10**100) and n in (3,4,5,6,10,20,60):
            print(n, beta, round(r,4), 'lnG/l=%.1f'%g, 'n^4/4=%.1f'%(n**4/4))
print('worst ratio', worst)

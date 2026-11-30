# Potential study (base rule, modes a and ab, rel=+1)

runs: 3970 (YES endpoints: 3406); macro-steps: 26554

## Worst one-step ratio P_after/P_before by move class (fraction of steps with ratio >= 1 in brackets)

classes: aff1-fwd (804 steps), aff1-inv (680 steps), euclid (2806 steps), ff (37 steps), fin-fwd (3312 steps), fin-inv (10038 steps), hyp-fwd (3380 steps), hyp-inv (5497 steps)

| potential | aff1-fwd | aff1-inv | euclid | ff | fin-fwd | fin-inv | hyp-fwd | hyp-inv |
|---|---|---|---|---|---|---|---|---|
| P1 | 1 [0.03] | 1 [0.06] | 1 [0.01] | 1 [0.05] | 1 [0.10] | 1 [0.12] | 1 [0.10] | 1 [0.07] |
| P2 | 1 [0.47] | 1 [0.41] | 1 [0.04] | 1 [0.16] | 1 [0.82] | 1 [0.82] | 1 [0.32] | 1 [0.21] |
| P3 | 1 [0.00] | 1 [0.00] | 0.304 [0.00] | 0.075 [0.00] | 1 [0.09] | 1 [0.10] | 1 [0.00] | 1 [0.01] |
| P4f | 1e18 [0.00] | 1e10 [0.30] | 0.183 [0.00] | 0.0152 [0.00] | 317 [0.00] | 1e60 [0.37] | 0.643 [0.00] | 1e336 [0.39] |
| P4r | 1e41 [0.51] | 1e18 [0.01] | 0.108 [0.00] | 0.00202 [0.00] | 1e44 [0.91] | 1e6 [0.06] | 1e175 [0.26] | 0.142 [0.00] |
| P4f* | 1e19 [0.02] | 1e25 [0.31] | 0.115 [0.00] | 0.0152 [0.00] | 1e43 [0.03] | 1e58 [0.37] | 1e24 [0.00] | 1e336 [0.39] |
| P4f_ | 1e18 [0.00] | 1e15 [0.29] | 0.183 [0.00] | 0.0152 [0.00] | 7.96 [0.00] | 1e60 [0.36] | 0.151 [0.00] | 1e336 [0.38] |
| P5 | 3 [0.25] | 3 [0.23] | 3.4 [0.01] | 1.33 [0.11] | 1.94 [0.41] | 2 [0.47] | 1e17 [0.07] | 1e94 [0.15] |
| P6 | 2.75 [0.58] | 3 [0.54] | 4 [0.03] | 2 [0.22] | 1.67 [0.96] | 2 [0.91] | 1e18 [0.19] | 1e94 [0.24] |
| P7 | 1e335 [0.91] | 1e348 [0.84] | 1e148 [0.99] | 1e189 [1.00] | 1e139 [0.75] | 1e460 [0.86] | 1e919 [0.93] | 1e1032 [0.92] |
| P8 | 1.67 [0.08] | 3.14 [0.25] | 1 [0.00] | 1 [0.03] | 2 [0.15] | 7.31 [0.48] | 1.45 [0.06] | 1e181 [0.33] |
| P9 | 1 [0.03] | 1 [0.05] | 1 [0.00] | 1 [0.05] | 1 [0.09] | 1 [0.11] | 1 [0.09] | 1 [0.06] |

## Worst ratio over windows of w consecutive macro-steps (all classes)

| potential | w=1 | w=2 | w=3 | w=n | w=2n | fraction of 1-steps with ratio >= 1 |
|---|---|---|---|---|---|---|
| P1 | 1 | 1 | 1 | 1 | 1 | 0.090 |
| P2 | 1 | 1 | 1 | 1 | 1 | 0.526 |
| P3 | 1 | 1 | 1 | 0.622 | 0.0022 | 0.053 |
| P4f | 1e336 | 1e460 | 1e557 | 1e471 | 2.46e+03 | 0.226 |
| P4r | 1e175 | 1e202 | 1e102 | 1e39 | 9e-08 | 0.185 |
| P4f* | 1e336 | 1e460 | 1e557 | 1e471 | 2.46e+03 | 0.233 |
| P4f_ | 1e336 | 1e460 | 1e557 | 1e471 | 2.46e+03 | 0.224 |
| P5 | 1e94 | 1e95 | 1e122 | 1e56 | 19.1 | 0.282 |
| P6 | 1e94 | 1e95 | 1e122 | 1e56 | 26.7 | 0.572 |
| P7 | 1e1032 | 1e1741 | 1e1914 | 1e2998 | 1e4658 | 0.882 |
| P8 | 1e181 | 1e88 | 1e88 | 1e70 | 1e29 | 0.286 |
| P9 | 1 | 1 | 1 | 1 | 1 | 0.082 |

## P4f (weights n..1) and P4r (weights 1..n): one-step change by class (log10 ratio: max / median / min)

| class | steps | P4f max | P4f median | P4f min | P4r max | P4r median | frac P4f >= 0 |
|---|---|---|---|---|---|---|---|
| aff1-fwd | 804 | +17.825 | -1.598 | -41.090 | +40.784 | +0.058 | 0.002 |
| aff1-inv | 680 | +10.465 | -1.399 | -24.524 | +18.025 | -1.633 | 0.300 |
| euclid | 2806 | -0.737 | -24.117 | -238.703 | -0.968 | -20.625 | 0.000 |
| ff | 37 | -1.819 | -11.762 | -472.068 | -2.695 | -14.611 | 0.000 |
| fin-fwd | 3312 | +2.501 | -1.219 | -44.354 | +44.354 | +0.832 | 0.001 |
| fin-inv | 10038 | +60.104 | -0.593 | -128.439 | +6.000 | -1.900 | 0.366 |
| hyp-fwd | 3380 | -0.192 | -11.201 | -2601.045 | +174.802 | -4.886 | 0.000 |
| hyp-inv | 5497 | +336.133 | -2.847 | -840.139 | -0.848 | -8.875 | 0.386 |

forward |g|>=2 single moves: worst P4f change +17.8253 (claim: <= -log10(3/2) = -0.1761); Euclid macros: worst -0.7367.
forward |g|>=2 (incl. Euclid) without wiggle: worst -0.4136 over 5392; with wiggle (pair not adjacent): worst +17.8253 over 526.

## Worst ratio over windows of w macro-steps, by rank n (P3 = product of heights; P4f* = wiggle-invariant P4)

| n | runs | macro-steps | P3 w=1 | P3 w=2 | P3 w=3 | P3 w=n | P3 w=2n | P4f* w=1 | P4f* w=n | P4f* w=2n |
|---|---|---|---|---|---|---|---|---|---|---|
| 3 | 174 | 700 | 0.973 | 0.137 | 0.0248 | 0.0248 | 7.43e-05 | 6.04e+03 | 0.396 | 1.47e-09 |
| 4 | 1228 | 5337 | 1 | 1 | 0.892 | 0.393 | 0.00088 | 1e176 | 1e115 | 2.31e-05 |
| 5 | 1772 | 8661 | 1 | 1 | 1 | 0.622 | 0.000584 | 1e231 | 1e35 | 0.00073 |
| 6 | 676 | 9202 | 1 | 1 | 1 | 0.101 | 0.0022 | 1e220 | 1e471 | 2.46e+03 |
| 7 | 120 | 2654 | 1 | 1 | 1 | 0.0237 | 6.54e-07 | 1e336 | 1e73 | 9.15e-13 |

## Stalls: macro-steps where P3 = prod h drops by less than 1% (and joint stalls with P4f / P4r / P4f*)

| class | steps | P3 stalls | fraction | ...and P4f also stalls | ...and P4r also stalls | ...and P4f* also stalls |
|---|---|---|---|---|---|---|
| aff1-fwd | 804 | 4 | 0.0050 | 0 | 4 | 0 |
| aff1-inv | 680 | 20 | 0.0294 | 20 | 0 | 20 |
| euclid | 2806 | 0 | 0.0000 | 0 | 0 | 0 |
| ff | 37 | 0 | 0.0000 | 0 | 0 | 0 |
| fin-fwd | 3312 | 588 | 0.1775 | 0 | 588 | 2 |
| fin-inv | 10038 | 2152 | 0.2144 | 2146 | 6 | 2144 |
| hyp-fwd | 3380 | 42 | 0.0124 | 0 | 42 | 0 |
| hyp-inv | 5497 | 176 | 0.0320 | 176 | 0 | 176 |

after a P3 stall with >= n further macro-steps, best P3 drop within the next n macro-steps: worst -1.7416 decades (ratio 0.0181) over 2078 stalls

stalled moves: log10(h_pivot/h_moved) ranges -107.52 .. +0.30 (median -5.80); log10(h_new/h_moved) max -0.000000

## Simply-laced episodes (maximal runs of consecutive |g|=1 macro-steps): length and net P4f change

| length class | episodes | max length | net P4f change: max / median | max rise inside the episode | episodes with net rise |
|---|---|---|---|---|---|
| len <= n | 4210 | 7 | +56.145 / -1.477 | +60.104 | 990 |
| n < len <= n^2 | 708 | 19 | -4.903 / -14.876 | +20.654 | 0 |
| len > n^2 | 0 | - | - | - | - |

episode length histogram: {1: 2200, 2: 1392, 3: 430, 4: 58, 5: 72, 6: 32, 7: 200, 8: 186, 9: 132, 10: 192, 11: 10, 12: 10, 14: 2, 19: 2}

## YES endpoints: smallest height and potentials against J = psi U^-1 psi^T (invariant)

sign of J over YES runs: {1: 3406}; max relative drift of J along a run: 3.50e-33

| quantity (log10) | range over YES endpoints |
|---|---|
| min_a h_a (end) | -745.35 .. -0.92 |
| min_a h_a (start) | -600.32 .. -0.13 |
| log10 abs(J) | -1486.53 .. +104.33 |
| 2 log min h_end - log abs(J) | -317.80 .. -0.57 |
| 2 log max h_end - log abs(J) | -104.33 .. +40.71 |
| P3_end - (n/2) log abs(J) | -399.31 .. +0.07 |
| P3_end - P3_start | -1951.06 .. +0.00 |
| P4f_end - P4f_start | -7696.44 .. +7.72 |
| (min h_end) / X  [log10 min h per input bit] | -1.98 .. -0.15 |

## Variant move rules (mode a): fraction of YES instances reaching an acyclic endpoint

| rule | at | YES instances | reached YES | STUCK | CAP | max macros |
|---|---|---|---|---|---|---|
| base | O+ | 1158 | 1158 | 0 | 0 | 56 |
| base | U | 744 | 744 | 0 | 0 | 31 |
| best | O+ | 1159 | 1159 | 0 | 0 | 51 |
| best | U | 744 | 744 | 0 | 0 | 19 |
| fwd | O+ | 1158 | 584 | 574 | 0 | 17 |
| fwd | U | 744 | 255 | 489 | 0 | 18 |
| fwd+lov12 | O+ | 1158 | 509 | 649 | 0 | 8 |
| fwd+lov12 | U | 744 | 130 | 614 | 0 | 10 |
| fwdfirst | O+ | 1159 | 1159 | 0 | 0 | 51 |
| fwdfirst | U | 744 | 744 | 0 | 0 | 26 |
| inv | O+ | 1158 | 563 | 595 | 0 | 19 |
| inv | U | 744 | 243 | 501 | 0 | 27 |
| lov12 | O+ | 1158 | 538 | 620 | 0 | 47 |
| lov12 | U | 744 | 162 | 582 | 0 | 12 |
| lov34 | O+ | 1158 | 582 | 576 | 0 | 47 |
| lov34 | U | 744 | 234 | 510 | 0 | 22 |

worst log10 ratio over windows (YES runs of each rule, both orders): P3 w=1 / w=n, P4f w=1 / w=n, P4r w=1 / w=n
* base: P3 +0.000 / -0.206; P4f +336.133 / +471.492; P4r +174.802 / +38.924
* best: P3 +0.000 / -0.082; P4f +336.133 / +72.654; P4r +174.802 / +32.046
* fwd: P3 +0.000 / -1.098; P4f +21.437 / -2.936; P4r +61.017 / +0.660
* fwd+lov12: P3 +0.000 / -3.119; P4f +10.465 / -5.754; P4r +16.586 / -9.653
* fwdfirst: P3 +0.000 / -0.185; P4f +336.133 / +471.492; P4r +174.802 / +22.142
* inv: P3 +0.000 / -0.442; P4f +26.226 / +3.724; P4r +6.845 / +1.188
* lov12: P3 +0.000 / -1.658; P4f +219.814 / +471.492; P4r +16.586 / -2.843
* lov34: P3 +0.000 / -1.024; P4f +219.814 / +471.492; P4r +159.381 / -2.074

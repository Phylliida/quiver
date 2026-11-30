## Instance counts

| family | instances | n | X range | truth YES/NO/unknown | decide finished (60 s) |
|---|---|---|---|---|---|
| Uk | 60 | 3 | 3..61 | 60/0/0 | 22 |
| deep | 135 | 3,4,5,6,7 | 8..3454 | 135/0/0 | 135 |
| affine | 360 | 4,5,6,7 | 4..127 | 360/0/0 | 180 |
| affine-deep | 36 | 4,5,6,7 | 2..1691 | 36/0/0 | 36 |
| braidbuilt | 504 | 4,5,6 | 2..298 | 366/86/52 | 452 |
| multistretch | 240 | 4,5,6 | 2..523 | 167/61/12 | 228 |
| batchYES | 6 | 4 | 2..2 | 6/0/0 | 6 |
| batchNO | 18 | 4 | 2..2 | 0/18/0 | 18 |
| FN | 2 | 4 | 2..2 | 1/1/0 | 2 |
| rand4 | 40 | 4 | 2..4 | 11/29/0 | 40 |
| rand5 | 40 | 5 | 2..4 | 4/36/0 | 40 |
| NOdeep | 24 | 4 | 3..1422 | 0/24/0 | 24 |

## Outcomes of the two-test procedure (per descent mode)

| family | mode | YES | NO(lam) | NO(stuck/zero) | CAP | NA (non-wild) | mismatches vs truth |
|---|---|---|---|---|---|---|---|
| Uk | 0+1 | 17 | 0 | 0 | 43 | 0 | 43 |
| Uk | a+1 | 60 | 0 | 0 | 0 | 0 | 0 |
| Uk | ab+1 | 60 | 0 | 0 | 0 | 0 | 0 |
| Uk | ab-1 | 0 | 0 | 60 | 0 | 0 | 60 |
| deep | 0+1 | 135 | 0 | 0 | 0 | 0 | 0 |
| deep | a+1 | 135 | 0 | 0 | 0 | 0 | 0 |
| deep | ab+1 | 135 | 0 | 0 | 0 | 0 | 0 |
| deep | ab-1 | 14 | 0 | 121 | 0 | 0 | 121 |
| affine | 0+1 | 192 | 0 | 0 | 168 | 0 | 168 |
| affine | a+1 | 360 | 0 | 0 | 0 | 0 | 0 |
| affine | ab+1 | 360 | 0 | 0 | 0 | 0 | 0 |
| affine | ab-1 | 0 | 0 | 360 | 0 | 0 | 360 |
| affine-deep | 0+1 | 36 | 0 | 0 | 0 | 0 | 0 |
| affine-deep | a+1 | 36 | 0 | 0 | 0 | 0 | 0 |
| affine-deep | ab+1 | 36 | 0 | 0 | 0 | 0 | 0 |
| affine-deep | ab-1 | 1 | 0 | 35 | 0 | 0 | 35 |
| braidbuilt | 0+1 | 379 | 1 | 0 | 39 | 85 | 0 |
| braidbuilt | a+1 | 418 | 1 | 0 | 0 | 85 | 0 |
| braidbuilt | ab+1 | 418 | 1 | 0 | 0 | 85 | 0 |
| braidbuilt | ab-1 | 310 | 1 | 108 | 0 | 85 | 61 |
| multistretch | 0+1 | 168 | 1 | 0 | 11 | 60 | 0 |
| multistretch | a+1 | 179 | 1 | 0 | 0 | 60 | 0 |
| multistretch | ab+1 | 179 | 1 | 0 | 0 | 60 | 0 |
| multistretch | ab-1 | 142 | 1 | 37 | 0 | 60 | 26 |
| batchYES | 0+1 | 6 | 0 | 0 | 0 | 0 | 0 |
| batchYES | a+1 | 6 | 0 | 0 | 0 | 0 | 0 |
| batchYES | ab+1 | 6 | 0 | 0 | 0 | 0 | 0 |
| batchYES | ab-1 | 0 | 0 | 6 | 0 | 0 | 6 |
| batchNO | 0+1 | 0 | 9 | 3 | 0 | 6 | 0 |
| batchNO | a+1 | 0 | 9 | 3 | 0 | 6 | 0 |
| batchNO | ab+1 | 0 | 9 | 3 | 0 | 6 | 0 |
| batchNO | ab-1 | 0 | 9 | 3 | 0 | 6 | 0 |
| FN | 0+1 | 1 | 0 | 1 | 0 | 0 | 0 |
| FN | a+1 | 1 | 0 | 1 | 0 | 0 | 0 |
| FN | ab+1 | 1 | 0 | 1 | 0 | 0 | 0 |
| FN | ab-1 | 1 | 0 | 1 | 0 | 0 | 0 |
| rand4 | 0+1 | 11 | 14 | 4 | 0 | 11 | 0 |
| rand4 | a+1 | 11 | 14 | 4 | 0 | 11 | 0 |
| rand4 | ab+1 | 11 | 14 | 4 | 0 | 11 | 0 |
| rand4 | ab-1 | 4 | 14 | 11 | 0 | 11 | 7 |
| rand5 | 0+1 | 4 | 21 | 6 | 0 | 9 | 0 |
| rand5 | a+1 | 4 | 21 | 6 | 0 | 9 | 0 |
| rand5 | ab+1 | 4 | 21 | 6 | 0 | 9 | 0 |
| rand5 | ab-1 | 1 | 21 | 9 | 0 | 9 | 3 |
| NOdeep | 0+1 | 0 | 0 | 17 | 0 | 7 | 0 |
| NOdeep | a+1 | 0 | 0 | 17 | 0 | 7 | 0 |
| NOdeep | ab+1 | 0 | 0 | 17 | 0 | 7 | 0 |
| NOdeep | ab-1 | 0 | 0 | 17 | 0 | 7 | 0 |

### Mismatches (two-test answer vs truth; CAP counted as NO)

rel=+1 modes: 211 mismatches, of which 211 are baseline CAPs (Uk 0+1: 43, affine 0+1: 168) and 0 are wrong answers; rel=-1 (ab-1): 679 mismatches (all YES instances answered STUCK/NO).


## Macro-steps and time against X (rel=+1, runs with outcome YES or STUCK)

| family | mode | runs | max macros | median macros | fit macros ~ C X^p (C, p) | max s | fit time ~ X^p (p) | CAP |
|---|---|---|---|---|---|---|---|---|
| Uk | 0+1 | 17 | 65536 | 256 | 0.000943, 5.78 | 5.976 | 5.35 | 43 |
| Uk | a+1 | 60 | 1 | 1 | 1, 0.00 | 0.002 | 0.34 | 0 |
| Uk | ab+1 | 60 | 1 | 1 | 1, 0.00 | 0.002 | 0.33 | 0 |
| deep | 0+1 | 135 | 53 | 15 | 3.84, 0.27 | 0.088 | 0.48 | 0 |
| deep | a+1 | 135 | 51 | 15 | 3.7, 0.27 | 0.084 | 0.46 | 0 |
| deep | ab+1 | 135 | 51 | 15 | 3.7, 0.27 | 0.141 | 0.54 | 0 |
| affine | 0+1 | 192 | 65562 | 205 | 10.4, 1.23 | 10.321 | 1.22 | 168 |
| affine | a+1 | 360 | 33 | 8 | 5.76, 0.10 | 0.011 | 0.16 | 0 |
| affine | ab+1 | 360 | 33 | 8 | 5.76, 0.10 | 0.110 | 0.17 | 0 |
| affine-deep | 0+1 | 36 | 56 | 22 | 6.36, 0.25 | 0.023 | 0.47 | 0 |
| affine-deep | a+1 | 36 | 56 | 22 | 6.15, 0.25 | 0.021 | 0.45 | 0 |
| affine-deep | ab+1 | 36 | 56 | 21 | 6.17, 0.25 | 0.086 | 0.52 | 0 |
| braidbuilt | 0+1 | 379 | 98309 | 0 | 48.4, -0.16 | 17.266 | -0.14 | 39 |
| braidbuilt | a+1 | 418 | 21 | 0 | 4.71, -0.11 | 0.007 | 0.01 | 0 |
| braidbuilt | ab+1 | 418 | 21 | 0 | 4.71, -0.11 | 0.007 | 0.00 | 0 |
| braidbuilt | U0+1 | 336 | 98317 | 44 | 0.136, 3.27 | 17.218 | 3.13 | 168 |
| braidbuilt | Ua+1 | 504 | 31 | 6 | 5.49, 0.05 | 0.009 | 0.14 | 0 |
| braidbuilt | Uab+1 | 504 | 31 | 6 | 5.49, 0.05 | 0.010 | 0.13 | 0 |
| multistretch | 0+1 | 168 | 79841 | 0 | 60.8, 0.17 | 11.025 | -0.27 | 11 |
| multistretch | a+1 | 179 | 8 | 0 | 3.64, -0.29 | 0.004 | -0.15 | 0 |
| multistretch | ab+1 | 179 | 8 | 0 | 3.64, -0.29 | 0.004 | -0.15 | 0 |
| multistretch | U0+1 | 148 | 96634 | 168 | 2.02, 1.84 | 13.500 | 1.86 | 92 |
| multistretch | Ua+1 | 240 | 17 | 4 | 1.11, 0.37 | 0.010 | 0.33 | 0 |
| multistretch | Uab+1 | 240 | 17 | 4 | 1.11, 0.37 | 0.101 | 0.38 | 0 |
| batchYES | 0+1 | 6 | 3 | 2 | - | 0.000 | - | 0 |
| batchYES | a+1 | 6 | 3 | 2 | - | 0.000 | - | 0 |
| batchYES | ab+1 | 6 | 3 | 2 | - | 0.000 | - | 0 |
| batchNO | 0+1 | 3 | 3 | 1 | - | 0.001 | - | 0 |
| batchNO | a+1 | 3 | 3 | 1 | - | 0.001 | - | 0 |
| batchNO | ab+1 | 3 | 3 | 1 | - | 0.001 | - | 0 |
| FN | 0+1 | 2 | 2 | 2 | - | 0.000 | - | 0 |
| FN | a+1 | 2 | 2 | 2 | - | 0.000 | - | 0 |
| FN | ab+1 | 2 | 2 | 2 | - | 0.000 | - | 0 |
| rand4 | 0+1 | 15 | 3 | 2 | 0.996, 0.56 | 0.001 | 0.21 | 0 |
| rand4 | a+1 | 15 | 2 | 2 | 1.08, 0.44 | 0.001 | 0.63 | 0 |
| rand4 | ab+1 | 15 | 2 | 2 | 1.08, 0.44 | 0.001 | 0.57 | 0 |
| rand5 | 0+1 | 10 | 6 | 2 | 5.04, -1.17 | 0.003 | -1.12 | 0 |
| rand5 | a+1 | 10 | 6 | 2 | 5.04, -1.17 | 0.002 | -0.72 | 0 |
| rand5 | ab+1 | 10 | 6 | 2 | 5.04, -1.17 | 0.002 | -0.79 | 0 |
| NOdeep | 0+1 | 17 | 30 | 15 | 5.45, 0.22 | 0.018 | 0.44 | 0 |
| NOdeep | a+1 | 17 | 30 | 15 | 4.79, 0.23 | 0.015 | 0.39 | 0 |
| NOdeep | ab+1 | 17 | 30 | 15 | 4.79, 0.23 | 0.111 | 0.48 | 0 |

## Macro-steps by X bucket (rel=+1; median/max over finished runs; plain = plain-move count of the a+1 run)

| family | X bucket | runs | mode 0 med/max (CAP) | mode a med/max | mode ab med/max | built order Ua med/max | plain med/max |
|---|---|---|---|---|---|---|---|
| Uk | [1,8) | 6 | 8/32 (0) | 1/1 | 1/1 | - | 8/32 |
| Uk | [8,32) | 24 | 2048/65536 (13) | 1/1 | 1/1 | - | 262144/536870912 |
| Uk | [32,128) | 30 | - (30) | 1/1 | 1/1 | - | 35184372088832/576460752303423488 |
| deep | [8,32) | 30 | 7/20 (0) | 7/20 | 7/20 | - | 7/20 |
| deep | [32,128) | 30 | 12/22 (0) | 12/22 | 12/22 | - | 12/22 |
| deep | [128,512) | 30 | 19/36 (0) | 19/36 | 18/36 | - | 19/36 |
| deep | [512,5000) | 45 | 23/53 (0) | 23/51 | 23/51 | - | 23/53 |
| affine | [1,8) | 36 | 35/76 (0) | 4/20 | 4/20 | - | 35/76 |
| affine | [8,32) | 135 | 273/65557 (35) | 5/25 | 5/25 | - | 780/50331661 |
| affine | [32,128) | 189 | 782/65562 (133) | 9/33 | 9/33 | - | 12884901898/3458764513820540944 |
| affine-deep | [1,8) | 2 | 6/6 (0) | 5/5 | 5/5 | - | 6/6 |
| affine-deep | [8,32) | 11 | 14/31 (0) | 14/31 | 14/31 | - | 14/31 |
| affine-deep | [128,512) | 11 | 22/39 (0) | 21/39 | 21/39 | - | 22/39 |
| affine-deep | [512,5000) | 12 | 36/56 (0) | 36/56 | 36/56 | - | 36/56 |
| braidbuilt | [1,8) | 149 | 0/101 (0) | 0/16 | 0/16 | 5/23 | 0/101 |
| braidbuilt | [8,32) | 208 | 0/98309 (11) | 0/16 | 0/16 | 6/31 | 0/25165829 |
| braidbuilt | [32,128) | 137 | 0/32787 (28) | 0/21 | 0/21 | 6/30 | 0/1729382256910270469 |
| braidbuilt | [128,512) | 10 | 0/2 (0) | 0/2 | 0/2 | 11/20 | 0/2 |
| multistretch | [1,8) | 44 | 0/65 (0) | 0/7 | 0/7 | 3/11 | 0/65 |
| multistretch | [8,32) | 103 | 0/79841 (4) | 0/8 | 0/8 | 3/13 | 0/286769 |
| multistretch | [32,128) | 83 | 0/63851 (7) | 0/3 | 0/3 | 5/17 | 0/15863589163 |
| multistretch | [128,512) | 9 | 0/0 (0) | 0/0 | 0/0 | 12/16 | 0/0 |
| multistretch | [512,5000) | 1 | 0/0 (0) | 0/0 | 0/0 | 11/11 | 0/0 |
| batchYES | [1,8) | 6 | 2/3 (0) | 2/3 | 2/3 | - | 2/3 |
| batchNO | [1,8) | 18 | 1/3 (0) | 1/3 | 1/3 | - | 1/3 |
| FN | [1,8) | 2 | 2/2 (0) | 2/2 | 2/2 | - | 2/2 |
| rand4 | [1,8) | 40 | 2/3 (0) | 2/2 | 2/2 | - | 2/3 |
| rand5 | [1,8) | 40 | 2/6 (0) | 2/6 | 2/6 | - | 2/6 |
| NOdeep | [1,8) | 2 | 11/11 (0) | 9/9 | 9/9 | - | 11/11 |
| NOdeep | [8,32) | 6 | 11/13 (0) | 11/11 | 11/11 | - | 11/13 |
| NOdeep | [128,512) | 8 | 16/23 (0) | 16/18 | 16/18 | - | 16/23 |
| NOdeep | [512,5000) | 8 | 25/30 (0) | 23/30 | 23/30 | - | 25/30 |

## Plain-move counts (what the accelerated runs stand for)

| family | runs | max plain moves | fit plain ~ C X^p (C, p) | fit log2(plain) ~ a X (a) |
|---|---|---|---|---|
| Uk | 60 | 576460752303423488 | 6.73e-12, 14.34 | 0.951 |
| deep | 135 | 53 | 3.84, 0.27 | 0.003 |
| affine | 360 | 3458764513820540944 | 4.82e-07, 8.77 | 0.453 |
| affine-deep | 36 | 56 | 6.36, 0.25 | 0.004 |
| braidbuilt | 418 | 1729382256910270469 | 0.00381, 5.25 | 0.101 |
| multistretch | 179 | 15863589163 | 0.0073, 4.69 | 0.016 |
| batchYES | 6 | 3 | - | 0.347 |
| batchNO | 3 | 3 | - | 0.264 |
| rand4 | 15 | 3 | 0.996, 0.56 | 0.245 |
| rand5 | 10 | 6 | 5.04, -1.17 | 0.215 |
| NOdeep | 17 | 30 | 5.45, 0.22 | 0.004 |

## How often the accelerations fire (rel=+1)

| family | mode | runs | runs with Euclid | Euclid macros | moves in Euclid runs | runs with FF | FF macros | FF block kinds (L) |
|---|---|---|---|---|---|---|---|---|
| Uk | a+1 | 60 | 59 | 59 | 1152921504606846915 | 0 | 0 | - |
| Uk | ab+1 | 60 | 59 | 59 | 1152921504606846915 | 0 | 0 | - |
| deep | a+1 | 135 | 16 | 16 | 24 | 0 | 0 | - |
| deep | ab+1 | 135 | 16 | 16 | 24 | 17 | 20 | indefinite2(L=1) x20 |
| affine | a+1 | 360 | 360 | 362 | 96845499108144297253 | 0 | 0 | - |
| affine | ab+1 | 360 | 360 | 362 | 96845499108144297253 | 2 | 2 | indefinite2(L=1) x2 |
| affine-deep | a+1 | 36 | 13 | 15 | 18 | 0 | 0 | - |
| affine-deep | ab+1 | 36 | 13 | 15 | 18 | 7 | 9 | indefinite2(L=1) x9 |
| braidbuilt | a+1 | 418 | 113 | 113 | 10764213030826875375 | 0 | 0 | - |
| braidbuilt | ab+1 | 418 | 113 | 113 | 10764213030826875375 | 0 | 0 | - |
| braidbuilt | Ua+1 | 504 | 473 | 476 | 64579367098140837900 | 0 | 0 | - |
| braidbuilt | Uab+1 | 504 | 473 | 476 | 64579367098140837900 | 0 | 0 | - |
| multistretch | a+1 | 179 | 37 | 39 | 63506287323 | 0 | 0 | - |
| multistretch | ab+1 | 179 | 37 | 39 | 63506287323 | 0 | 0 | - |
| multistretch | Ua+1 | 240 | 230 | 315 | 642606806332 | 0 | 0 | - |
| multistretch | Uab+1 | 240 | 230 | 315 | 642606806332 | 5 | 5 | indefinite2(L=1) x5 |
| batchYES | a+1 | 6 | 0 | 0 | 0 | 0 | 0 | - |
| batchYES | ab+1 | 6 | 0 | 0 | 0 | 0 | 0 | - |
| batchNO | a+1 | 3 | 0 | 0 | 0 | 0 | 0 | - |
| batchNO | ab+1 | 3 | 0 | 0 | 0 | 0 | 0 | - |
| FN | a+1 | 2 | 0 | 0 | 0 | 0 | 0 | - |
| FN | ab+1 | 2 | 0 | 0 | 0 | 0 | 0 | - |
| rand4 | a+1 | 15 | 1 | 1 | 1 | 0 | 0 | - |
| rand4 | ab+1 | 15 | 1 | 1 | 1 | 0 | 0 | - |
| rand5 | a+1 | 10 | 0 | 0 | 0 | 0 | 0 | - |
| rand5 | ab+1 | 10 | 0 | 0 | 0 | 0 | 0 | - |
| NOdeep | a+1 | 17 | 7 | 7 | 11 | 0 | 0 | - |
| NOdeep | ab+1 | 17 | 7 | 7 | 11 | 1 | 1 | indefinite2(L=1) x1 |

## End-state agreement with the baseline (runner data, rel=+1)

a+1: 980 identical, 0 different; ab+1: 980 identical, 0 different; Ua+1: 484 identical, 0 different; Uab+1: 484 identical, 0 different (outcome, final W, plain-move count).

## Built orders (families braidbuilt, multistretch): descent at U' vs lam+ test at that order

| truth (decide) | lam+ at U' | descent at U' (mode a) | count |
|---|---|---|---|
| NO | fail | YES | 147 |
| YES | fail | YES | 519 |
| YES | pass | YES | 14 |
| None | fail | YES | 54 |
| None | pass | YES | 10 |

CRITERION FAILURES at built orders (NO quiver, lam+ passes at U', acyclic form reached): 0 []

flag totals over all runs: {'prec_bumps': 299, 'euclid_short': 218, 'ff_nonmono': 0, 'exact_tie': 18, 'euclid_abort': 0, 'maxdps_max': 2304}

## NO instances: how they are rejected (rel=+1, mode ab)

| family | lam fail | nolambda | non-wild (unit/none) | lam pass, STUCK | ZERO | CAP | STUCK after macros (min/median/max) |
|---|---|---|---|---|---|---|---|
| braidbuilt | 0 | 1 | 85 | 0 | 0 | 0 | - |
| multistretch | 1 | 0 | 60 | 0 | 0 | 0 | - |
| batchNO | 7 | 2 | 6 | 3 | 0 | 0 | 0/1/3 |
| FN | 0 | 0 | 0 | 1 | 0 | 0 | 2/2/2 |
| rand4 | 10 | 4 | 11 | 4 | 0 | 0 | 0/2/2 |
| rand5 | 11 | 10 | 9 | 6 | 0 | 0 | 0/2/6 |
| NOdeep | 0 | 0 | 7 | 17 | 0 | 0 | 4/15/30 |

## Reference decider time (s) against X

| family | finished | TIMEOUT (60 s) | max s finished | fit time ~ X^p (p) |
|---|---|---|---|---|
| Uk | 22 | 38 | 42.4 | 5.26 |
| deep | 135 | 0 | 0.0 | 0.03 |
| affine | 180 | 180 | 50.2 | 1.46 |
| affine-deep | 36 | 0 | 0.0 | 0.04 |
| braidbuilt | 452 | 52 | 18.2 | 0.09 |
| multistretch | 228 | 12 | 42.2 | 0.21 |
| batchYES | 6 | 0 | 0.0 | - |
| batchNO | 18 | 0 | 0.0 | - |
| FN | 2 | 0 | 0.0 | - |
| rand4 | 40 | 0 | 0.0 | 0.50 |
| rand5 | 40 | 0 | 0.0 | -0.17 |
| NOdeep | 24 | 0 | 0.2 | 0.31 |

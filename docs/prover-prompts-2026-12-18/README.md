# Prover prompts, 2026-12-18 (for the paper "Recognizing mutation-acyclic quivers in polynomial time")

| prompt | target | effect if proved |
|---|---|---|
| [P7-UNINTERRUPTED-DESCENT.md](P7-UNINTERRUPTED-DESCENT.md) | the descent without the interruption rule terminates in poly sweeps and is complete | simpler Algorithm 5.2 and §5 |
| [P8-HEIGHT-PRECISION.md](P8-HEIGHT-PRECISION.md) | heights of O(n log(nβ)) bits suffice | smaller exponent in Theorem 8.3, simpler §6 constants |

Not posted: a sweep bound linear in n (not expected: an unreviewed Ω(n³) crossing lower bound in the connectome logs,
FORCED-PATH), and "sign test implies mutation-acyclic" (false: 1,227 minimal counterexamples, /tmp/shortcut/imp3.py).

# Making Tang quivers smaller (2026-11-29; user: "let's do size reduction work")

Current size (closed forms, `Exec/PerProgram.lean`): quads = (3nQ+2)(nS+1), rels = 4·quads+2, k = quads+4,
mT = (4+2k)(1+rels), N = 4mT + 4(2mT+4)² + 7(2mT+4) ≈ 16·mT² ≈ 1024·quads⁴.
- universal instance (nQ = 416,006, nS = 1250): quads 1.56e9, mT 1.95e19, **N ≈ 6.08e39**.
- K215 (ZFC machine, 215 states): N ≈ 1.17e18; Antihydra: 882,867,421,892.

Three independent reductions:
- **(A) gadgets only where frozen–frozen entries can change.** Frozen = |K| markers + 4 data rows; Tang/our Q2–Q4
  attach a gadget to every ordered frozen pair (|Fr|² ≈ 4mT²). Marker rows are supported on their own mate pair and a
  pair move mutates one pair, so marker–marker corrections vanish: those entries never change. Only marker–data and
  data–data pairs need gadgets (O(mT)); every frozen vertex still meets a gadget (gcd argument of Q6 unchanged).
  Effect: N ≈ 16 mT² → ≈ 80 mT. Numerics (`markers.py`, 3600 random pair moves): marker–marker entries never nonzero;
  marker–data 36,138 and data–data 9,925 nonzero occurrences.
- **(B) 2-generator embedding** of the finitely presented group before Tang's §2 (𝒯 contains generator × relator
  products, mT ≈ 2k·|rels|): with k = 2, mT ≈ 8·|rels| (≈ 50·quads instead of ≈ 8·quads²). Needs a verified
  word-problem-preserving embedding (HNN/amalgam style, Lyndon–Schupp IV) or a few-generator Aanderaa–Cohen variant.
- **(C) direct standard-TM → modular machine** (Aanderaa–Cohen's native 2 quadruples per quintuple; no TM0 move/write
  split, no back states): K215 quads 5,811 → ≈ 1,300.
Estimates for K215: (A) ≈ 2e10, (A)+(C) ≈ 1e9, (A)+(B)+(C) ≈ 4e6.
Next: blueprint agent (when a slot frees): verify (A) rigorously, design (B)/(C), Lean plan + estimates.

# Journal Q10 (Tang/IntPrimrec.lean, Tang/REMutEquiv.lean)

- 2026-11-29: start. Reading BLUEPRINT-Q §2.9 (2.9.1-2.9.5), §3 Q10, Q12.
- Read §2.9. Design: ℤ via toNat/(−z).toNat pair and ofPair a b = a - b (ite); toSum/ofSum via encode equality. Checking Primrec API.
- API checked. Writing IntPrimrec.lean (encode_int_eq, toSum/ofSum, toNat, negToNat, natSub, add/neg/sub/mul/pos, sum over Fin, finMatMul).
- Wrote IntPrimrec.lean; compiling.
- IntPrimrec compiles. Writing REMutEquiv.lean.
- Wrote REMutEquiv.lean; building IntPrimrec olean then compiling (ReflClass may need building - long).
- Fix: decode/encode via Primcodable.toEncodable (decodeWP/encodeWP; Encodable instance search differs for function types); import Mathlib.Computability.RE.
- REMutEquiv compiles. Running targeted lake build + axioms (scratch-Q10/Axioms.lean).
- DONE (2026-11-29). Targeted build clean. All Q10 exports + extras: axioms [propext, Classical.choice, Quot.sound].
  Deviation/pitfall: mutEquivTest decodes with the Primcodable-derived Encodable (decodeWP), because instance
  search finds a different Encodable for `Fin N → Fin N`. Extras for Q12: Tang.Primrec.int_add/sub/mul/neg/pos
  (composition forms), primrec_int_ofNat, primrec_int_toNat, primrec_int_negPart, primrec_int_natSub,
  primrec_int_sum (∑ over Fin n), primrec_finMatMul, primrec_mat_entry, primrec_mat_of_entry.

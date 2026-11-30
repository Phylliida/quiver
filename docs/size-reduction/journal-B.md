# journal-B (S-B1 two-generator embedding)
- Mon Nov 30 01:12:28 AM PST 2026: start. Reading BLUEPRINT-S §3, scratch-S/Probe2.lean, WordProblem/BaseGroup.lean, HNN.lean.
- Mon Nov 30 01:12:33 AM PST 2026: reading scratch-S/Probe2.lean and BaseGroup key defs (G, T0, X, Y, tt, tt_eq)
- Mon Nov 30 01:12:44 AM PST 2026: reading Mathlib HNNExtension API
- Mon Nov 30 01:12:50 AM PST 2026: reading t_mul_of, lift, of_injective statements
- Mon Nov 30 01:13:43 AM PST 2026: reading Presentation.lean patterns (mk_eq_lift_of, psi, toGroup usage) and PresentedGroup API names
- Mon Nov 30 01:14:39 AM PST 2026: design fixed (freeness from Probe2 [own scratch], wW, twoGenWord/Rels, evalW_twoGenWord, HNN KH with φT, conj_aW via equiv_eq_conj, evalW_wW by conj_zpow + group, ψ/σ via PresentedGroup.toGroup). Checking BaseGroup imports and conj_zpow name
- Mon Nov 30 01:14:50 AM PST 2026: writing WordProblem/TwoGen.lean
- Mon Nov 30 01:15:42 AM PST 2026: building WordProblem.TwoGen
- Mon Nov 30 01:16:32 AM PST 2026: fixes: conj_aW via explicit rw of ofInjective_apply; hsub via funext evalW_wW (let-bound f); of_injective with (φ := ...)
- Mon Nov 30 01:17:00 AM PST 2026: fix hsub final step via exact evalW_hom (of.comp inl)
- Mon Nov 30 01:17:31 AM PST 2026: TwoGen builds. Removing unused simp args; axioms + small #eval sanity in scratch-SB
- DONE S-B1 (2026-11-30): lean/QuiverMutation/WordProblem/TwoGen.lean (273 lines), imports BaseGroup + Defs only.
  aW, fA, ρA, fA_inj (Lemma B.1), bW, fB (no g 0 = 1 argument, as the blueprint asks), ρB, fB_inj (Lemma B.2) [from our own scratch-S/Probe2],
  wW, wW_length (= 4i+10), twoGenWord, twoGenRels, twoGenRels_length, evalW_twoGenWord, evalW_hom, evalW_of, toGroup_mk,
  TwoGenHNN.{gG, QT, hA, hB, φT, KH, conj_aW, evalW_wW}, isTrivial_twoGen_iff (Theorem B, both directions).
  Build: targeted, no warnings. Axioms: standard (wW_length: propext, Quot.sound).
  Sanity #eval: wW 1 has 14 letters (t t a⁻¹ t⁻¹ a t a t⁻¹ t⁻¹ a⁻¹ t a⁻¹ t⁻¹ a); twoGenWord (a²b³) has 82 = 2·14 + 3·18 letters.

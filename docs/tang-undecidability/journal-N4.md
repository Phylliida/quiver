# Journal N4 (BaseGroup.lean)

- 2026-11-29: start (after N5, N2). Reading Probe7.lean and BLUEPRINT-N §2.6-2.7 (already read). Next: write BaseGroup.lean.
- Read Probe7. Design: def aff M N a b (affine map) used in θ's FreeGroup.map; scaleHom; retr classical; TS = (Cl S).map inl; liftG via SemidirectProduct.lift; bridging lemmas to ModMachine.src/tgt (import ModMachine). Checking SemidirectProduct API.
- API checked. Writing BaseGroup.lean.
- Wrote BaseGroup.lean draft; compiling (ModMachine olean already built).
- Errors: θ_X/θ_Y simp after congr; liftG compat group fails; hom_ext_G ext. Debugging θ_X in scratch.
- Fixed θ_X/θ_Y (show + simp), liftG compat (simp only div/inv), hom_ext_G (MonoidHom.ext). Running targeted lake build.
- DONE (2026-11-29). `lake build QuiverMutation.WordProblem.BaseGroup` clean, no warnings. Axioms ⊆
  {propext, Classical.choice, Quot.sound} (scratch-N5/AxiomsN4.lean), plus N6/N7 usage examples compiled:
  R-quadruple goodness via θ_mem_TS_iff_of_preimage + src_preimage_halting + bridges; θ_tt_aff vs src;
  f (tt α β) = evalW (genFun ...) (tWord n α β) by `rw [evalW_tWord, tt_eq]; simp`.
  Imports ModMachine (for the bridge lemmas only). Extras: shiftAut_of, inr_zpow, X_zpow, Y_zpow, inr_eq_X_Y,
  aff, aff_injective, scaleHom, scaleHom_eq_one_iff, θ_left, θ_right, θ_tt_aff, retr_of_mem, retr_of_not_mem,
  retr_mem, retr_eq_of_mem, retr_comp_map, liftH, liftH_apply, liftN, ModMachine.{src_eq_aff,
  tgt_right_eq_aff, tgt_left_eq_aff}.

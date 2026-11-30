# Journal N7 (Presentation.lean)

- 2026-11-29: start (after N5, N2, N4, N6). §2.10 already read. Plan: words srcT/tgtT/srcX/tgtX/srcY/tgtY,
  quadRels j = 3 conjW relators, xyComm, presRels = xyComm :: flatMap quadRels ++ kComm gT :: map kComm∘gR
  (computable). gensAC := genFun (embAC T0) (embAC X) (embAC Y) (of ∘ letter) t. relators_hold by cases;
  ψ := PresentedGroup.toGroup; χ := HNNExtension.lift (towerLift … fG ys (acTower_hys …)) (pg gK) _ with
  fG := liftG; hyp via hom_ext_G on T0/X/Y; χ_comp_ψ via PresentedGroup.ext + gen_cases.
  Next: check PresentedGroup.toGroup signature, then write file.
- Wrote Presentation.lean draft; compiling.
- Compiles clean first try. Running targeted lake build + axioms (scratch-N5/AxiomsN7.lean).
- DONE (2026-11-29). `lake build QuiverMutation.WordProblem.Presentation` clean, no warnings. Axioms of
  isTrivial_commWord, ψ_injective, isTrivial_iff_evalW, χ_comp_ψ, relators_hold: [propext, Classical.choice,
  Quot.sound]. #eval presRels on a toy 1-quadruple machine: 6 relators with correct layout (computable).
  isTrivial_commWord exactly as §3. Extras: conj_rel_iff, evalW_tWord_hom, evalW_repX/Y, xyComm, srcT/tgtT/
  srcX/tgtX/srcY/tgtY + eval lemmas, membership lemmas, mem_presRels_cases, embAC, Pr, pg, fG, ysPr, χP,
  ψ_of, ψ_mk, mk_eq_lift_of, evalW_pg_eq_one, tGen_le_centralizer.

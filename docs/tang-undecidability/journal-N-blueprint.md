# Journal: Track N blueprint (Novikov-Boone via Aanderaa-Cohen)

## 2026-11-29 start
- Task: write BLUEPRINT-N.md. Next: read INTERFACE.md, ASSESSMENT.md, Simpson paper.
- Read INTERFACE, ASSESSMENT, Simpson. Design idea for unique final config: digit 0 = virgin cell,
  symbols enc>=1 (blank too), so tape parts are zero-free digit lists; cleanup GL (go left) then ER (erase right) -> (0,0).
  Write-steps of TM0 = R-move into back(q') state + L-move. Modular machine as function delta : N->N->Option(N x Dir) (determinism free).
- Next: survey Mathlib Computability dir (TM0/TM1/TM2, PartrecToTM2, Config, eval/Respects API).
- Mathlib chain verified: StateTransition.{eval,Respects,tr_eval_dom,tr_eval,mem_eval,reaches_total} (namespace StateTransition now);
  ToPartrec.Code.exists_code (needs Nat.Partrec' f; Nat.Partrec'.part_iff₁); PartrecToTM2.{tr,init,tr_eval,tr_supports (custom Inhabited ⟨trNormal c k⟩), trList, trNat};
  TM2to1.{tr,trInit,tr_eval_dom,tr_supports,Γ'.fintype (needs Fintype K' -- K' has no Fintype instance!)}; TM1to0.{tr,tr_eval,tr_supports [Fintype σ]};
  TM0.Machine.map + map_respects + map_init (transport to Fin nS / Fin nQ with blank/default ↦ 0).
- trInit main (trList [m]) = (true, upd cons) :: (trNat m).reverse.map (fun a => (false, upd a)).
- Plan: Fin-table TM0 is the interface (only noncomputable data). Next: read HNNExtension.lean API.
- HNNExtension API read: convention t*of a = of (φ a)*t (so Simpson's p = Mathlib t⁻¹); lift, lift_t, lift_of, hom_ext, of_injective,
  ReducedWord{head,toList,chain,prod}, ReducedWord.toList_eq_nil_of_mem_of_range (Britton), toSubgroup A B u.
- Design decisions so far: G := FreeGroup (ℤ×ℤ) ⋊ Multiplicative (ℤ×ℤ); θ_{MNab} via SemidirectProduct.map; T_M goodness via retraction ρ_S on FreeGroup;
  tower of single-letter HNN extensions (structure Tower with P, emb, inj, letters); good-subgroup single-step lemma by min-length B-words + Britton.
  TM0 transported to alphabet ℕ / states ℕ via TM0.Machine.map (needs PointedMaps; swap to send default to 0). Parent type synonym for PartrecToTM2.Λ' to avoid Inhabited diamond.
- Next: read Tape.lean API, then probe file for API names.
- Tape API: Tape = ⟨head, left, right⟩ (ListBlank), move L/R defs, ListBlank.{mk,head_mk,tail_mk,cons_mk,cons_head_tail}, Tape.mk₁ = mk' (mk []) (mk l).
- Next: probe file scratch-N/Probe1.lean with #check of all API names.
- Probe1 OK for chain + Primrec names (list_foldr/foldl/map/append/reverse/getD/length, nat_strong_rec, natPair, encode, ite, to_comp).
  Missing: Primrec.list_replicate (use list_range + list_map), Fintype K' (use `deriving instance Fintype for Turing.PartrecToTM2.K'`).
- Next: Probe2 group-theory API.
- Probe2: SemidirectProduct.{inl,inr,lift,map,hom_ext,inl_aut,rightHom,range_inl_eq_ker_rightHom,inl_injective,ext,map_left,map_right,lift_inl,lift_inr} OK;
  FreeGroup.{mk,of,lift (Equiv!),map,map_injective,ext_hom,lift_mk,freeGroupCongr_trans,map.comp} OK; PresentedGroup.{toGroup,of,ext,mk,toGroup.of,toGroup.unique} OK;
  MonoidHom.ofInjective(_apply), Subgroup.equivMapOfInjective, closure_induction, closure_le OK. HNNExtension.lift/hom_ext/of_injective OK.
  DecidableEq Γ₁ not found (Γ' is a def) -- not needed. Missing names to recheck: map_closure, lift_apply_of, Britton full name.
- Probe3 OK: MonoidHom.map_closure, FreeGroup.lift_apply_of, HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range (full name!), Computable.ofNat,
  Partrec.comp/map, Part.map_Dom, Primrec.nat_iterate/list_head?/list_headI/list_tail/option_getD/cond, Finset.equivFin, Fintype.equivFin.
- Milestone plan draft: N1 Universal (Mathlib chain -> UnivTable), N2 Defs+ModMachine, N3 Simulate (TM0->modular incl cleanup),
  N4 BaseGroup (semidirect G, θ, Lemma5, retraction), N5 HNNTower (Britton consequences, good subgroups, tower, tower lift),
  N6 AanderaaCohen (Lemma7, Thm8), N7 Presentation, N8 Main+computability.
- Next: Probe4 to typecheck the Mathlib chain plumbing (UΛ synonym, M₂, M₁, M₀, supports, map to ℕ).
- Probe4: WHOLE chain typechecks (U_partrec, univCode via exists_code, UΛ synonym+instance, M₂_supports, init_eq, tm2_dom, M₁, tm1_dom, S₁, M₀, S₀, tm0_dom)
  with real proofs. Only trInit_eq needs a final rfl/map_reverse. Next: probe transport to ℕ (PointedMaps) + trNat=bits.
- Probe4 fully compiles incl. trInit_eq (needs final `rfl` after simp only: dependent-update types differ syntactically) and alphabet transport encΓ/decΓ (swap trick) with encΓ_lt.
- Next: Probe5: trNat = Nat.bits map lemma + Primrec Nat.bits via nat_strong_rec.
- Probe5: trNat_eq_bits proven (Nat.binaryRec', Nat.bits_append_bit, Num.ofNat'_bit, Num.ofNat'_eq). Primrec Nat.bits via nat_strong_rec left as routine.
- Next: Probe6: HNN t_comm_iff via Britton, Tower structure/ext typechecks.
- Probe6 compiles: t_comm_iff (Thm 8 Britton step, ~25 lines, uses ReducedWord ⟨g⁻¹,[(1,g),(-1,1)],_⟩), HNNData, Tower (P : Type, [grp], emb, inj, letters), transport, Tower.ext, tower, letters_length.
  Tower.ext/transport must be `noncomputable` (equivMapOfInjective).
- Next: Probe7 base group G = FreeGroup (ℤ×ℤ) ⋊ Multiplicative (ℤ×ℤ): shiftAut, tt, X, Y, θ via SemidirectProduct.map.
- Probe7 compiles: shiftAut (MulAut via freeGroupCongr (Equiv.subRight)), G abbrev, tt/X/Y/T0, tt_eq (via inl_aut), θ via SemidirectProduct.map, θ_tt, θ_injective.
- Next: Probe8 IsTrivial ↔ PresentedGroup.mk = 1; then write the blueprint.
- Probe8: PresentedGroup.mk_eq_one_iff exists (IsTrivial ↔ mk = 1 is immediate); Int.units_eq_one_or, Subgroup.coe_equivMapOfInjective_apply, List.isChain_cons_cons OK.
- (Previous turn was cut off by a classifier; resuming normally.) Next: tiny probe for bits helper names + grep project for existing Fintype K' deriving; then WRITE BLUEPRINT-N.md.
- Probe9 OK (Nat.bit_bodd_div2, div2_val, Primrec.nat_bodd/nat_div2, Nat.unpair_pair, Denumerable.ofNat_encode, head_induction_on, mem_iff_getElem). No Fintype K' instance elsewhere in project.
- Next: Python sanity check (not justification) of the δ-table: random TM0s, compare TM0 halting vs modular reaching exactly (0,0).
- Python sanity check (scratchpad/modsim.py): 3000 random TM0s (nQ<=4,nS<=3), 0 mismatches; halting runs end exactly at (0,0). Sanity only.
- Next: write BLUEPRINT-N.md (sections: route, barrier resolutions B1-B9, milestones N1-N8 with statements, estimates, schedule, pitfalls, verified API).
- WROTE BLUEPRINT-N.md (route, B1-B9 resolutions, N1-N8 statements/sketches/estimates, schedule, pitfalls, verified API). Added "why not blank ↦ 0" paragraph.
- Total estimate 4.5k-7.0k lines; critical path N5->N6->N7->N8. INTERFACE: no change needed (nbGens/nbRels/nbWord become noncomputable def).
- DONE. Scratch probes kept in lean/scratch-N/ (Probe4-7 contain reusable compiled code).

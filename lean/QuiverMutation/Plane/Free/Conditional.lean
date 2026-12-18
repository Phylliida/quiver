import QuiverMutation.Plane.Free.Geometry
import QuiverMutation.Plane.Free.Driver

/-! # Conditional completeness of the cap-free driver

This file reduces the remaining YES direction precisely to `RealGeometry`.
The solver, all-input termination and soundness do not depend upon it. -/
namespace QuiverMutation.Plane.Free
open Matrix Costed Laurent Dyadic Frames UnitAlgo
variable {n m : ℕ} {Q B L U : Mat n} {M : Meter} {o : Equiv.Perm (Fin n)}
  {sd : SpectralData Q} {a : Fin n}

theorem Start.passes (geom : RealGeometry) (hb : IsSkew B) (co : IsConnected B) (hq : Base Q)
    (sd : SpectralData Q) (tr : IsTransport Q (companionAt B o) L) (z : Start (companionAt B o) a M)
    (ht : IsUnitri (companionAt B o)) : (z.run ht).val = true := by
  let U := companionAt B o
  have hr := transported_root hq.sk hq.up sd tr.1 ht
  have md := z.model hr
  have row : z.d.row sd.ρ = heightRow U a sd.ρ := by rw [z.frm,hr.row]
  rw [row] at md
  have same : oracle U a = z.device.sg := funext fun v =>
    (oracle_spec hq.sk hq.up sd tr.1 ht a v).trans (md.ex v).symm
  have laws := transported_laws hq.sk hq.up hq.co hq.wi sd tr a
  rw [same] at laws
  have conn : IsConnected (Uᵀ - U) := by
    unfold U;rw [DecideW.transpose_sub_companionAt hb];exact isConnected_relabel co o
  obtain ⟨bd,pr⟩ := geom hq sd
  have allow := geom_to_tests hq sd ht tr bd pr z
  obtain ⟨V,yes,hv⟩ := reduce_of_checks laws allow md ht z.admitted conn M.block
  rw [Start.run,val_bind,yes];exact hv

lemma gate_opens (M : Meter) (p : Pack U) (ht : IsUnitri U) {f : Laurent.Poly}
    (matchP : matchesP f (charL U)) (a : Fin n) (hq : Base Q) (sd : SpectralData Q)
    (tr : IsTransport Q U L) (hl : E2E.A.lamTest U (anchorSigns U a)) :
    ∃ z, (gate M p a f).val = some z := by
  have ag := sign_agree hq.sk hq.up sd tr.1 ht
  have pass := rootCert_pos hq.sk hq.up sd tr.1 ht
  have hd : (p.signer M (derivL p.d.f)).val ≠ 0 := by
    change plain (p.signer M) _ ≠ 0
    rw [p.plain,p.eq,ag,sgnR_eq hq.sk hq.up sd tr.1 ht]
    change SignType.sign (LP.eval sd.ρ (derivL (charL U))) ≠ 0
    rw [←eval_realPoly,realPoly_derivL];exact sign_ne_zero.mpr (deriv_ne hq.sk hq.up sd tr.1 ht)
  have hs : (Bit.batch (fun i => p.signer M (p.d.K i a))).val = anchorSigns U a := by
    rw [Bit.batch_val,p.eq];funext i
    exact congrFun ((p.plain M).trans ag) _
  rw [gate];dsimp only
  split
  · exact ⟨_,rfl⟩
  · rename_i blocked
    exact absurd ⟨by rw [p.eq];exact matchP,by rw [p.pass];exact pass,hd,by rw [hs];exact hl⟩ blocked

section Nonempty
variable {B Q L : Mat (m+1)} {o : Equiv.Perm (Fin (m+1))} {sd : SpectralData Q}

lemma trial_complete (geom : RealGeometry) (hb : IsSkew B) (conn : IsConnected B) (hq : Base Q)
    (p : Passing B Q sd o L) (a : Fin (m+1)) (M : Meter) :
    (Free.trial M B o a (Laurent.char B)).val = true := by
  have ht : IsUnitri (companionAt B o) := companion_isUnitri _
  have hc : matchesP (Laurent.char B) (charL (companionAt B o)) = true := by
    apply matches_of;rw [characteristic hb conn p.compat,charL,realPoly_berk]
  obtain ⟨c,nz,sg⟩ := anchor_spec hq sd ht p.tr.1 p.tr.2.1 a
  have hl := lamTest_of nz (fun i => ellP_ne_zero_of_realRoot_cls hq.sk hq.up hq.co hq.wi sd (p.tr.2.1 i)) sg p.st
  obtain ⟨z,hz⟩ := gate_opens M (prepare M (companionAt B o)).val ht hc a hq sd p.tr hl
  rw [trial_eq,scan,val_bind,val_bind,hz]
  exact z.passes geom hb conn hq sd p.tr ht

theorem component_complete (geom : RealGeometry) (hb : IsSkew B) (conn : IsConnected B)
    (M : Meter) (r a : Fin (m+1)) (h : MutationAcyclic B) : (componentC M B r a).val = true := by
  rw [component_val];split
  · rfl
  obtain ⟨Q,ks,π,sk,up,he,hm⟩ := exists_acyclic_seed hb h
  obtain ⟨ks',π',he'⟩ := hm
  have co := isConnected_of_mutateSeq_eq conn he'
  by_cases ps : IsPSD (cartan Q)
  · obtain ⟨C⟩ := compSys_of sk up co ps (Nat.succ_pos _) he
    obtain ⟨v,eq,_⟩ := reserved hb conn sk up he C
    rw [eq];exact FreeGame.game_complete hb conn eq h
  · have wi := isWild_of_not_psd Q sk up co ps
    obtain ⟨sd⟩ := spectralData_nonempty sk up co wi
    have hq : Base Q := ⟨sk,up,co,wi⟩
    obtain ⟨o,h,L,p⟩ := order_complete hb conn hq sd he r
    have neg := not_psd hb conn p.compat sk up p.tr ps
    rw [branch_wild (label_sym hb conn p.compat) neg]
    rw [indefinite_val,h];exact trial_complete geom hb conn hq p a M
end Nonempty

/-- No extra axioms: the remaining geometric obligations are hypotheses. -/
theorem iff_of_geometry (geom : RealGeometry) (bill : Tariff) {B : Mat n} (hb : IsSkew B) :
    (components bill n B).val = true ↔ MutationAcyclic B := by
  rw [parts]
  refine decideCompD_iff (fun X => (Free.part bill X).val) ?_ n B hb
  intro m X hx conn
  cases m with
  | zero => exact iff_of_true rfl ⟨[],1,fun i => i.elim0⟩
  | succ m =>
    change (componentC (bill (m+1) (maxAbs X).size) X 0 0).val = true ↔ MutationAcyclic X
    exact ⟨component_sound hx,component_complete geom hx conn _ 0 0⟩

end QuiverMutation.Plane.Free

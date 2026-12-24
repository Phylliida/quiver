import QuiverMutation.SimpleDesc.EvictSort5IdWalk2

/-!
# LEVICT step 5, identification: blocks of a run with at least ten nodes are labelled by `A`, `D`, `Ã`, `D̃`

For a component `C = comp G A j` of a run (`CtxOK`, `GI`, `j ∈ A`) with `|C| ≥ 10`:
* `pd_iso`: if `C` is not affine (PD, `pd_of_GI`), the classification of connected positive definite diagrams
  (`AffClass.isDynOrient_of_posDef`, applied to the orientation `blockQ (gcmOn G A) C`) labels `C` by the path
  `A_m` or the fork `D_m` (`E_6, E_7, E_8` have at most eight nodes);
* `aff_iso`: if `C` is affine (`affine_marks`), the classification of affine blocks (`AffClass.affB_classify`)
  labels `C` by the cycle `Ã_{m−1}` (all marks `1`) or by `D̃_{m−1}` with the marks `dltD` (`Ã_1` has two nodes,
  `Ẽ_6, Ẽ_7, Ẽ_8` at most nine).
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict UGFinite

variable {n : ℕ} {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}

/-! ### From an orientation of the block to a labelling -/

/-- A relabelling `σ` of the orientation `blockQ (gcmOn G A) C` matching a quiver `Q` whose underlying graph is
`adj` gives a labelling of `C` by `adj`. -/
lemma isoN_of_abs (hc : CtxOK c) {C : Finset (Fin n)} (hCA : C ⊆ A) (hAS : ∀ l ∈ A, c.inS l)
    {σ : Equiv.Perm (Fin C.card)} {Q : Mat C.card}
    (habs : ∀ a b, |AffClass.blockQ (gcmOn c.G A) C (σ a) (σ b)| = |Q a b|) {adj : ℕ → ℕ → Prop}
    (hQ1 : ∀ a b : Fin C.card, a ≠ b → adj a.val b.val → |Q a b| = 1)
    (hQ0 : ∀ a b : Fin C.card, a ≠ b → ¬ adj a.val b.val → Q a b = 0) (d : Fin n) :
    IsoN c C C.card adj (fun t => if h : t < C.card then AffClass.emb C (σ ⟨t, h⟩) else d) := by
  refine ⟨fun a ha => by simp only [dif_pos ha]; exact AffClass.emb_mem C _, fun a ha a' ha' => ?_⟩
  simp only [dif_pos ha, dif_pos ha']
  by_cases haa : a = a'
  · subst haa; rw [hc.diag, stdG_self]
  · have hne : (⟨a, ha⟩ : Fin C.card) ≠ ⟨a', ha'⟩ := fun e => haa (Fin.mk.inj e)
    have huv : σ ⟨a, ha⟩ ≠ σ ⟨a', ha'⟩ := fun e => hne (σ.injective e)
    have h1 := habs ⟨a, ha⟩ ⟨a', ha'⟩
    rw [AffClass.abs_blockQ C huv] at h1
    have hmem := AffClass.emb_mem C (σ ⟨a, ha⟩)
    have hmem' := AffClass.emb_mem C (σ ⟨a', ha'⟩)
    have hM : gcmOn c.G A (AffClass.emb C (σ ⟨a, ha⟩)) (AffClass.emb C (σ ⟨a', ha'⟩)) =
        c.G (AffClass.emb C (σ ⟨a, ha⟩)) (AffClass.emb C (σ ⟨a', ha'⟩)) := by
      simp only [gcmOn, if_pos (And.intro (hCA hmem) (hCA hmem'))]
    rw [hM] at h1
    have hneg := hc.obt _ _ (hAS _ (hCA hmem)) (hAS _ (hCA hmem')) ((AffClass.emb_injective C).ne huv)
    rw [← neg_neg (c.G _ _), ← abs_of_nonpos hneg, h1]
    by_cases hadj : adj a a'
    · rw [hQ1 _ _ hne hadj, stdG_adj haa hadj]
    · rw [hQ0 _ _ hne hadj, stdG_not haa hadj]; rfl

lemma abs_ite3 (p q : Prop) [Decidable p] [Decidable q] :
    |(if p then (1 : ℤ) else if q then -1 else 0)| = if p ∨ q then 1 else 0 := by
  by_cases hp : p
  · simp [hp]
  · by_cases hq : q <;> simp [hp, hq]

lemma rot_iff {N : ℕ} (a b : Fin N) : b = finRotate N a ↔ a.val + 1 = b.val ∨ (a.val + 1 = N ∧ b.val = 0) := by
  rcases N with _ | N
  · exact a.elim0
  · rw [Fin.ext_iff, coe_finRotate]
    have := a.isLt; have := b.isLt
    split_ifs with h
    · rw [h, Fin.val_last]; omega
    · have : a.val ≠ N := fun e => h (Fin.ext (by rw [e, Fin.val_last]))
      omega

/-! ### Positive definite blocks -/

lemma isDynOrient_of_posDef' {N : ℕ} (hN : 0 < N) (B : Mat N) (hB : IsSkew B) (hconn : IsConnected B)
    (hpd : FiniteType.PosDef (cartan B)) : Gabriel.IsDynOrient B := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  exact AffClass.isDynOrient_of_posDef k B hB hconn hpd

section Run

variable (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A)
include hc hgi hj

lemma gcm_run : GCM (gcmOn c.G A) := gcm_gcmOn c.gsym (fun l _ => hc.diag l) (hc.obtA hgi.ok.inS)

lemma cutConn_run : CutConn (gcmOn c.G A) (Phase.comp c.G A j) := by
  have hCA : Phase.comp c.G A j ⊆ A := Phase.comp_subset _ _ hj
  intro B hBC hB hBu
  obtain ⟨x, hx, y, hy, hxy⟩ := comp_cutConn' c.gsym hj B hBC hB hBu
  refine ⟨x, hx, y, hy, ?_⟩
  simp only [gcmOn, if_pos (And.intro (hCA (hBC hx)) (hCA (mem_sdiff.1 hy).1))]
  exact hxy

/-- **A PD block with at least ten nodes is labelled by the path or the fork.** -/
theorem pd_iso (hpd : ¬ ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) (h10 : 10 ≤ (Phase.comp c.G A j).card) :
    (∃ g, IsoN c (Phase.comp c.G A j) (Phase.comp c.G A j).card adjA g) ∨
      ∃ g, IsoN c (Phase.comp c.G A j) (Phase.comp c.G A j).card (adjDm (Phase.comp c.G A j).card) g := by
  set C := Phase.comp c.G A j with hCdef
  have hM := gcm_run hc hgi hj
  have hCA : C ⊆ A := Phase.comp_subset _ _ hj
  have hPD := pd_of_GI hc hgi hj hpd
  have hpos : FiniteType.PosDef (cartan (AffClass.blockQ (gcmOn c.G A) C)) := by
    intro y hy
    rw [← AffClass.Q_ext hM C y y,
      Q_gcmOn c.G A (fun l hl => AffClass.ext_supp C y l (fun h => hl (hCA h)))]
    set x : C → ℤ := fun a => AffClass.ext C y a with hx
    have hxe : extC C x = AffClass.ext C y := by
      funext l
      by_cases hl : l ∈ C
      · simp [extC, hl, x]
      · rw [AffClass.ext_supp C y l hl]; simp [extC, hl]
    rw [← hxe, ← Q_GJ]
    refine hPD x (fun h0 => hy (funext fun a => ?_))
    have := congrFun h0 ⟨AffClass.emb C a, AffClass.emb_mem C a⟩
    simpa [x, AffClass.ext_emb] using this
  obtain ⟨X, hX, σ, hσ⟩ := isDynOrient_of_posDef' (by omega) _ (AffClass.blockQ_isSkew hM C)
    (AffClass.isConnected_blockQ (cutConn_run hc hgi hj)) hpos
  cases X with
  | A =>
    refine Or.inl ⟨_, isoN_of_abs hc hCA hgi.ok.inS hσ (fun a a' _ hadj => ?_) (fun a a' _ hadj => ?_) j⟩
    · simp only [FiniteType.DynkinFamily.quiver, FPSTData.dynA]
      rw [abs_ite3]; exact if_pos hadj
    · simp only [FiniteType.DynkinFamily.quiver, FPSTData.dynA]
      unfold adjA at hadj
      rw [if_neg (fun e => hadj (Or.inl e)), if_neg (fun e => hadj (Or.inr e))]
  | D =>
    refine Or.inr ⟨_, isoN_of_abs hc hCA hgi.ok.inS hσ (fun a a' _ hadj => ?_) (fun a a' _ hadj => ?_) j⟩
    · simp only [FiniteType.DynkinFamily.quiver, FPSTData.dynD]
      rw [abs_ite3]; exact if_pos hadj
    · simp only [FiniteType.DynkinFamily.quiver, FPSTData.dynD]
      unfold adjDm at hadj
      rw [if_neg (fun e => hadj (Or.inl e)), if_neg (fun e => hadj (Or.inr e))]
  | E =>
    simp only [FiniteType.DynkinFamily.Valid] at hX
    omega

/-- **An affine block with at least ten nodes is labelled by the cycle (marks `1`) or by `D̃` (marks
`dltD`).** -/
theorem aff_iso (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) (h10 : 10 ≤ (Phase.comp c.G A j).card) :
    (∃ g, IsoN c (Phase.comp c.G A j) (Phase.comp c.G A j).card (adjC (Phase.comp c.G A j).card) g ∧
        ∀ l ∈ Phase.comp c.G A j, b l = 1) ∨
      ∃ g, IsoDt c (Phase.comp c.G A j) (Phase.comp c.G A j).card g b := by
  set C := Phase.comp c.G A j with hCdef
  have hM := gcm_run hc hgi hj
  have hCA : C ⊆ A := Phase.comp_subset _ _ hj
  have hAB : AffB (gcmOn c.G A) C (Ctx.marks C b) :=
    affine_marks c.gsym hc.diag (hc.obtA hgi.ok.inS) hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj haff
  obtain ⟨Y, hY, σ, habs, hd⟩ := AffClass.affB_classify hM hAB ⟨j, Phase.self_mem_comp c.G A j⟩
  have hmk : ∀ l ∈ C, Ctx.marks C b l = b l := fun l hl => by simp [Ctx.marks, hl]
  cases Y with
  | A1 =>
    simp only [AffClass.AffFamily.Valid] at hY
    omega
  | A =>
    refine Or.inl ⟨_, isoN_of_abs hc hCA hgi.ok.inS habs (fun a a' haa hadj => ?_) (fun a a' haa hadj => ?_) j,
      fun l hl => ?_⟩
    · simp only [AffClass.AffFamily.quiver, CKFin.cycQ, if_true]
      rw [abs_ite3, if_pos]
      rw [rot_iff, rot_iff]; unfold adjC at hadj; omega
    · simp only [AffClass.AffFamily.quiver, CKFin.cycQ, if_true]
      unfold adjC at hadj
      rw [if_neg (fun e => by rw [rot_iff] at e; omega), if_neg (fun e => by rw [rot_iff] at e; omega)]
    · have := hd (AffClass.lab C hl)
      rw [AffClass.emb_lab, hmk l hl] at this
      rw [this]; rfl
  | D =>
    refine Or.inr ⟨_, And.intro
      (isoN_of_abs hc hCA hgi.ok.inS habs (fun a a' haa hadj => ?_) (fun a a' haa hadj => ?_) j)
      (fun t ht => ?_)⟩
    · simp only [AffClass.AffFamily.quiver, AffClass.AffFamily.dt]
      rw [abs_ite3]; exact if_pos hadj
    · simp only [AffClass.AffFamily.quiver, AffClass.AffFamily.dt]
      unfold adjDtm at hadj
      rw [if_neg (fun e => hadj (Or.inl e)), if_neg (fun e => hadj (Or.inr e))]
    · simp only [dif_pos ht]
      have := hd (σ ⟨t, ht⟩)
      rw [hmk _ (AffClass.emb_mem C _), Equiv.symm_apply_apply] at this
      rw [this]
      simp only [AffClass.AffFamily.delta, dltD]
  | E =>
    simp only [AffClass.AffFamily.Valid] at hY
    omega

end Run

end QuiverMutation.SimpleDesc.EvictSort5

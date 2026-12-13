import QuiverMutation.AffClass.Affine
import QuiverMutation.SimpleDesc.Aff

/-!
# AFFCLASS part 3: null vectors of affine blocks (SDESC language)

For a symmetric generalized Cartan matrix `G` on a finite type `ι` (`UGFinite.GCM`) and an affine block `J` with
primitive positive null vector `d` (`SimpleDesc.AffB G J d`):

* `affB_classify`: the block is one of the affine diagrams of `AffFamily` (as the weighted graph of
  `blockQ G J`, an orientation of `G` on `J` labelled by `Fin |J|`), and `d` *is* its null root (transported);
* `affB_bound`: `‖d‖₁ ≤ 2|J| + 12` and `d_c ≤ 6` for all `c` (both sharp: `Ẽ₈`, `|J| = 9`, `‖d‖₁ = 30`,
  mark `6`).

The bridge: `blockQ G J` is skew-symmetric with `cartan (blockQ G J) = G` on `J` (`cartan_blockQ`); cut-connected
blocks give connected quivers (`isConnected_blockQ`); `Q G` on vectors supported in `J` is the Cartan form of
`blockQ G J` (`Q_ext`).
-/

namespace QuiverMutation.AffClass

open Finset Matrix UGFinite SimpleDesc

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Labelling a block by `Fin |J|` -/

/-- The labelling `Fin |J| → J ⊆ ι`. -/
noncomputable def emb (J : Finset ι) (a : Fin J.card) : ι := (J.equivFin.symm a : ι)

lemma emb_mem (J : Finset ι) (a : Fin J.card) : emb J a ∈ J := (J.equivFin.symm a).2

lemma emb_injective (J : Finset ι) : Function.Injective (emb J) := fun _ _ h =>
  J.equivFin.symm.injective (Subtype.ext h)

/-- The label of an element of `J`. -/
noncomputable def lab (J : Finset ι) {c : ι} (hc : c ∈ J) : Fin J.card := J.equivFin ⟨c, hc⟩

@[simp] lemma emb_lab (J : Finset ι) {c : ι} (hc : c ∈ J) : emb J (lab J hc) = c := by
  simp [emb, lab]

lemma sum_J {J : Finset ι} (f : ι → ℤ) (hf : ∀ c, c ∉ J → f c = 0) :
    ∑ c, f c = ∑ a : Fin J.card, f (emb J a) := by
  rw [← Finset.sum_subset (Finset.subset_univ J) (fun c _ hc => hf c hc), ← Finset.sum_coe_sort J f]
  exact (Equiv.sum_comp J.equivFin.symm (fun c : J => f c)).symm

/-- An orientation of `G` on the block `J`: `b_ab = −G_ab` for `a < b`, `G_ab` for `a > b`. -/
noncomputable def blockQ (G : Matrix ι ι ℤ) (J : Finset ι) : Mat J.card := fun a b =>
  if a < b then -G (emb J a) (emb J b) else if b < a then G (emb J a) (emb J b) else 0

variable {G : Matrix ι ι ℤ}

lemma blockQ_isSkew (hG : GCM G) (J : Finset ι) : IsSkew (blockQ G J) := fun a b => by
  unfold blockQ
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg (not_lt.2 h.le), if_pos h, if_pos h, hG.symm, neg_neg]
  · simp
  · rw [if_pos h, if_neg (not_lt.2 h.le), if_pos h, hG.symm]

lemma abs_blockQ (J : Finset ι) {a b : Fin J.card} (hab : a ≠ b) :
    |blockQ G J a b| = |G (emb J a) (emb J b)| := by
  unfold blockQ
  rcases lt_or_gt_of_ne hab with h | h
  · rw [if_pos h, abs_neg]
  · rw [if_neg (not_lt.2 h.le), if_pos h]

lemma cartan_blockQ (hG : GCM G) (J : Finset ι) (a b : Fin J.card) :
    cartan (blockQ G J) a b = G (emb J a) (emb J b) := by
  unfold cartan
  by_cases h : a = b
  · subst h; rw [if_pos rfl, hG.diag]
  · rw [if_neg h, abs_blockQ J h, abs_of_nonpos (hG.off _ _ ((emb_injective J).ne h)), neg_neg]

/-- Extension by zero from the block. -/
noncomputable def ext (J : Finset ι) (y : Vec J.card) : ι → ℤ := fun c => if h : c ∈ J then y (lab J h) else 0

lemma ext_emb (J : Finset ι) (y : Vec J.card) (a : Fin J.card) : ext J y (emb J a) = y a := by
  simp [ext, lab, emb]

lemma ext_supp (J : Finset ι) (y : Vec J.card) : ∀ c, c ∉ J → ext J y c = 0 := fun c hc => by
  simp [ext, hc]

lemma Q_ext (hG : GCM G) (J : Finset ι) (y z : Vec J.card) :
    Q G (ext J y) (ext J z) = bil (cartan (blockQ G J)) y z := by
  rw [bil_eq_sum]
  unfold Q
  rw [sum_J _ (fun c hc => by
    rw [Finset.sum_eq_zero fun c' _ => by rw [ext_supp J y c hc, zero_mul, zero_mul]])]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_J _ (fun c hc => by rw [ext_supp J z c hc, mul_zero])]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [ext_emb, ext_emb, cartan_blockQ hG]

/-- Cut-connected blocks give connected quivers. -/
lemma isConnected_blockQ {J : Finset ι} (hJ : CutConn G J) : IsConnected (blockQ G J) := by
  classical
  intro i j
  set R := Finset.univ.filter fun a => Relation.ReflTransGen (Adj (blockQ G J)) i a with hR
  set A := R.image (emb J) with hA
  have hAJ : A ⊆ J := fun c hc => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hc; exact emb_mem J a
  have hAne : A.Nonempty := ⟨emb J i, Finset.mem_image.2 ⟨i, by
    rw [hR, Finset.mem_filter]; exact ⟨Finset.mem_univ _, .refl⟩, rfl⟩⟩
  have hAeq : A = J := by
    by_contra hne
    obtain ⟨c, hcA, l, hl, hcl⟩ := hJ A hAJ hAne hne
    rw [Finset.mem_sdiff] at hl
    obtain ⟨a, haR, rfl⟩ := Finset.mem_image.1 hcA
    set b := lab J hl.1
    have hb : emb J b = l := emb_lab J hl.1
    have hab : a ≠ b := fun h => hl.2 (by rw [← hb, ← h]; exact hcA)
    have hadj : Adj (blockQ G J) a b := by
      unfold Adj
      rw [← abs_ne_zero, abs_blockQ J hab, hb, abs_ne_zero]
      exact hcl
    have hbR : b ∈ R := by
      simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at haR ⊢
      exact haR.tail hadj
    exact hl.2 (by rw [← hb]; exact Finset.mem_image.2 ⟨b, hbR, rfl⟩)
  have hj : emb J j ∈ A := by rw [hAeq]; exact emb_mem J j
  obtain ⟨a, haR, hab⟩ := Finset.mem_image.1 hj
  rw [← emb_injective J hab]
  simpa [hR] using haR

/-! ### Affine blocks -/

/-- **Classification of affine blocks**: the block `J` of an affine block is (as the weighted graph of
`blockQ G J`) one of the affine diagrams, and the primitive null vector `d` is its null root. -/
theorem affB_classify (hG : GCM G) {J : Finset ι} {d : ι → ℤ} (hA : AffB G J d) (hJ : J.Nonempty) :
    ∃ Y : AffFamily, Y.Valid J.card ∧ ∃ σ : Equiv.Perm (Fin J.card),
      (∀ a b, |blockQ G J (σ a) (σ b)| = |Y.quiver J.card a b|) ∧
      ∀ a, d (emb J a) = Y.delta J.card (σ.symm a) := by
  set B := blockQ G J
  have hB : IsSkew B := blockQ_isSkew hG J
  have hconn : IsConnected B := isConnected_blockQ hA.conn
  have hpsd : ∀ y : Vec J.card, 0 ≤ bil (cartan B) y y := fun y => by
    rw [← Q_ext hG]; exact hA.psd _ (ext_supp J y)
  set y : Vec J.card := fun a => d (emb J a) with hy
  have hext : ext J y = d := by
    funext c
    by_cases hc : c ∈ J
    · simp [ext, hc, hy]
    · rw [ext_supp J y c hc, hA.supp c hc]
  obtain ⟨c0, hc0⟩ := hJ
  have hy0 : y ≠ 0 := fun h => by
    have := congrFun h (lab J hc0)
    simp only [hy, emb_lab, Pi.zero_apply] at this
    exact (hA.pos c0 hc0).ne' this
  have hnpd : ¬ FiniteType.PosDef (cartan B) := fun hpd => by
    have := hpd y hy0
    rw [← Q_ext hG, hext, Q_self_of_null hG hA.supp hA.null] at this
    exact lt_irrefl _ this
  obtain ⟨Y, hY, σ, habs, hrad⟩ := affine_of_psd hB hconn hpsd hnpd
  set δ' : Vec J.card := fun a => Y.delta J.card (σ.symm a) with hδ'
  -- `d` restricted is a radical vector
  have hrow : ∀ (v : Vec J.card) (a : Fin J.card), (cartan B *ᵥ v) a = gv G (ext J v) (emb J a) := by
    intro v a
    simp only [mulVec, dotProduct, gv]
    rw [sum_J (fun c => G (emb J a) c * ext J v c) (fun c hc => by simp only [ext_supp J v c hc, mul_zero])]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cartan_blockQ hG, ext_emb]
  have hyrad : cartan B *ᵥ y = 0 := by
    funext a
    rw [hrow, hext]
    exact hA.null _ (emb_mem J a)
  obtain ⟨c, hc⟩ := (hrad y).1 hyrad
  -- `δ'` is a radical vector, hence an integer multiple of `d`
  have hδrad : cartan B *ᵥ δ' = 0 := (hrad δ').2 ⟨1, by simp⟩
  obtain ⟨m, hm⟩ := hA.gen (ext J δ') (ext_supp J δ') (fun j hj => by
    have := congrFun hδrad (lab J hj)
    rw [hrow, emb_lab] at this
    exact this)
  obtain ⟨i0, hi0⟩ := AffFamily.exists_delta_eq_one hY
  have h1 : δ' (σ i0) = 1 := by simp [hδ', hi0]
  have h2 : y (σ i0) = c * 1 := by rw [hc, ← h1]; rfl
  have h3 : δ' (σ i0) = m * y (σ i0) := by
    have := congrFun hm (emb J (σ i0))
    rw [ext_emb] at this
    rw [this]; rfl
  have hcpos : 0 < c := by
    have := hA.pos _ (emb_mem J (σ i0))
    have e : y (σ i0) = d (emb J (σ i0)) := rfl
    rw [← e, h2] at this; linarith
  have hc1 : c = 1 := by
    rw [h1, h2, mul_one] at h3
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h3.symm with ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · omega
  refine ⟨Y, hY, σ, habs, fun a => ?_⟩
  have := congrFun hc a
  rw [hc1, one_smul] at this
  exact this

/-- **Null vectors of affine blocks** (marks and `ℓ¹`-norm; the bounds `μ = 6`, `K = 2n + 30` of
`SDESC-PROOF.md` §11, here sharp: `‖d‖₁ ≤ 2|J| + 12`). -/
theorem affB_bound (hG : GCM G) {J : Finset ι} {d : ι → ℤ} (hA : AffB G J d) (hJ : J.Nonempty) :
    ∑ c, d c ≤ 2 * J.card + 12 ∧ ∀ c, d c ≤ 6 := by
  obtain ⟨Y, hY, σ, -, hd⟩ := affB_classify hG hA hJ
  constructor
  · rw [sum_J d hA.supp]
    simp only [hd]
    rw [Equiv.sum_comp σ.symm (fun i => Y.delta J.card i)]
    exact AffFamily.sum_delta_le hY
  · intro c
    by_cases hc : c ∈ J
    · rw [← emb_lab J hc, hd]; exact AffFamily.delta_le_six hY _
    · rw [hA.supp c hc]; norm_num

end QuiverMutation.AffClass

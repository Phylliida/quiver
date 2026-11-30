import QuiverMutation.Tang.Mirror
import QuiverMutation.Tang.MirrorSep

/-!
# The mirrored main component realises exactly the row orbit (mirror variant, milestone M3)

`docs/size-reduction/MIRROR.md`, §"Soundness for Tang's reduction". No gadgets: the active indices are
the main component `Kp K` and its reversed mirror copy, the frozen indices are the markers and data rows
`Fr K R`, and the frozen–frozen block is an arbitrary fixed `F`.

* `eO : Kp K ⊕ Fr K R ↪ I6 K R` and the gadget-free original data `OM E d = (M6 E d)|_{Kp ⊕ Fr}`;
* `DM E d F = mirror (OM E d) F`, with `DM_skew`, `DM_even`, `DM_act` (row facts for Q6);
* (⟸) `mutEquivFixG_DM_of_rowOrbit`: Tang's pair-move path (`reach5_of_rowOrbit`) with every letter
  doubled (`mutEquivFixG_mirror`);
* (⟹) `rowOrbit_of_mutEquivFixG_DM`: delete the mirror letters (`projO_gmutateSeq`), the relabelling
  preserves or swaps the copies (`copies_of_noCross`, both copies of the target are connected);
  **preserve** gives `Reach5`, hence the row orbit (Prop 5.1); **swap** gives a reversed Shape of the
  original copy, impossible by orientation separation (`not_shapeNeg_reach`);
* **`mutEquivFixG_DM_iff`**: `MutEquivFixG (DM E X F) (DM E Y F) ↔ RowOrbit (Dof E) X Y`.
-/

namespace Tang

open QuiverMutation Matrix

variable {K R : Type*}

/-! ### The gadget-free original data -/

lemma eO_injective : Function.Injective (fun z : Kp K ⊕ Fr K R => match z with
    | Sum.inl a => (kp a : I6 K R)
    | Sum.inr f => Sum.inr f) := by
  intro z z' h
  rcases z with a | f <;> rcases z' with a' | f' <;> simp_all

/-- The main component and the frozen indices inside `I6`. -/
def eO : Kp K ⊕ Fr K R ↪ I6 K R := ⟨_, eO_injective⟩

@[simp] lemma eO_inl (a : Kp K) : (eO (Sum.inl a) : I6 K R) = kp a := rfl
@[simp] lemma eO_inr (f : Fr K R) : (eO (Sum.inr f) : I6 K R) = Sum.inr f := rfl

variable [DecidableEq K] [DecidableEq R]

/-- The gadget-free original data: `B0` on the main component, markers and data rows. -/
def OM (E : Matrix K K ℤ) (d : R → K → ℤ) : Matrix (Kp K ⊕ Fr K R) (Kp K ⊕ Fr K R) ℤ :=
  (M6 E d).submatrix eO eO

/-- The mirrored main component with frozen–frozen block `F` (computable). -/
def DM (E : Matrix K K ℤ) (d : R → K → ℤ) (F : Matrix (Fr K R) (Fr K R) ℤ) :
    Matrix ((Kp K ⊕ Kp K) ⊕ Fr K R) ((Kp K ⊕ Kp K) ⊕ Fr K R) ℤ :=
  mirror (OM E d) F

section Facts

variable {E : Matrix K K ℤ} {F : Matrix (Fr K R) (Fr K R) ℤ}

lemma OM_skew (hE : ∀ s t, E t s = -E s t) (d : R → K → ℤ) : GIsSkew (OM E d) :=
  fun x y => M6_skew hE d (eO x) (eO y)

theorem DM_skew (hE : ∀ s t, E t s = -E s t) (hF : ∀ f g, F g f = -F f g) (d : R → K → ℤ) :
    GIsSkew (DM E d F) :=
  mirror_skew (OM_skew hE d) hF

theorem DM_even (hE : ∀ s t, Even (E s t)) (hF : ∀ f g, Even (F f g)) (d : R → K → ℤ) (x y) :
    Even (DM E d F x y) :=
  mirror_even (fun x y => M6_even hE d (eO x) (eO y)) hF x y

/-- Every active row has a nonzero active entry of absolute value `≤ K*`. -/
theorem DM_act [Fintype K] (hE : EHyp E) (d : R → K → ℤ) (x : Kp K ⊕ Kp K) :
    ∃ y, DM E d F (Sum.inl x) (Sum.inl y) ≠ 0 ∧ |DM E d F (Sum.inl x) (Sum.inl y)| ≤ (Kstar E : ℤ) := by
  have key : ∀ a : Kp K, ∃ t, B0 E a (t, false) ≠ 0 ∧ |B0 E a (t, false)| ≤ (Kstar E : ℤ) := by
    intro a
    obtain ⟨t, _, ht⟩ : ∃ t ∈ Finset.univ, |E a.1 t| ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by have := hE.budget a.1; omega)
    refine ⟨t, ?_, ?_⟩
    · simp only [B0, sgn_false, mul_one]
      exact mul_ne_zero (by cases a.2 <;> simp [sgn]) (abs_ne_zero.1 ht)
    · rw [abs_B0]; exact Kstar_ge E a.1 t
  rcases x with a | a
  · obtain ⟨t, h1, h2⟩ := key a
    exact ⟨Sum.inl (t, false), h1, h2⟩
  · obtain ⟨t, h1, h2⟩ := key a
    refine ⟨Sum.inr (t, false), ?_, ?_⟩
    · show -B0 E a (t, false) ≠ 0
      exact neg_ne_zero.2 h1
    · show |-B0 E a (t, false)| ≤ _
      rwa [abs_neg]

end Facts

/-! ### (⟸) -/

lemma gmutateSeq_OM (E : Matrix K K ℤ) (d : R → K → ℤ) (ks : List (Kp K)) :
    gmutateSeq (ks.map Sum.inl) (OM E d) =
      (gmutateSeq (ks.map (kp (R := R))) (M6 E d)).submatrix eO eO := by
  rw [OM, ← gmutateSeq_submatrix, List.map_map]
  rfl

/-- **(⟸)**: the doubled pair-move path. -/
theorem mutEquivFixG_DM_of_rowOrbit {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t)
    (F : Matrix (Fr K R) (Fr K R) ℤ) {X Y : R → K → ℤ} (h : RowOrbit (Dof E) X Y) :
    MutEquivFixG (DM E X F) (DM E Y F) := by
  obtain ⟨ks, σ, hsh⟩ := reach5_of_rowOrbit (R := R) hE h
  have hG : GIsSkew (gmutateSeq (ks.map (kp (R := R))) (M6 E X)) := (M6_skew hE X).gmutateSeq _
  refine mutEquivFixG_mirror F ks σ ⟨?_, ?_⟩
  · intro a z
    rw [gmutateSeq_OM]
    rcases z with b | (s | c)
    · exact hsh.kk a b
    · show gmutateSeq (ks.map (kp (R := R))) (M6 E X) (kp a) (mk s) = -mkRow s (σ a)
      rw [hG, hsh.mark]
    · show gmutateSeq (ks.map (kp (R := R))) (M6 E X) (kp a) (dr c) = -(4 * Y c (σ a).1)
      rw [hG, hsh.data]
  · intro a z
    rw [gmutateSeq_OM]
    rcases z with b | (s | c)
    · exact hsh.kk b a
    · exact hsh.mark s a
    · exact hsh.data c a

/-! ### (⟹) -/

/-- **(⟹)**: projection, components, and orientation separation. -/
theorem rowOrbit_of_mutEquivFixG_DM [Fintype K] [Fintype R] {E : Matrix K K ℤ} (hE : EHyp E)
    (F : Matrix (Fr K R) (Fr K R) ℤ) {X Y : R → K → ℤ} (h : MutEquivFixG (DM E X F) (DM E Y F)) :
    RowOrbit (Dof E) X Y := by
  obtain ⟨ks, π, hks⟩ := h
  have hNC : NoCross (gmutateSeq (ks.map Sum.inl) (DM E X F)) := (noCross_mirror _ _).gmutateSeq ks
  have hNC' : NoCross (grelabel (π.sumCongr 1) (DM E Y F)) := hks ▸ hNC
  -- both copies of the target are connected
  have hl : ∀ a b, Relation.ReflTransGen
      (fun a b => DM E Y F (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) ≠ 0) a b :=
    fun a b => (kpConn_M6 hE Y a b).mono (fun x y hxy => hxy)
  have hr : ∀ a b, Relation.ReflTransGen
      (fun a b => DM E Y F (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inr b)) ≠ 0) a b :=
    fun a b => (kpConn_M6 hE Y a b).mono (fun x y hxy => neg_ne_zero.2 hxy)
  haveI : Nonempty (Kp K) := by
    have : Nonempty K := Fintype.card_pos_iff.1 (by have := hE.card; omega)
    obtain ⟨s⟩ := this
    exact ⟨(s, false)⟩
  -- the original copy only sees the original letters
  set ks₁ := origPart ks with hks₁
  set G := gmutateSeq (ks₁.map (kp (R := R))) (M6 E X) with hGdef
  have hproj : ActAgree (projO (gmutateSeq (ks.map Sum.inl) (DM E X F))) (G.submatrix eO eO) := by
    have h1 := projO_gmutateSeq ks (noCross_mirror (OM E X) F)
    have h2 := (projO_mirror (OM E X) F).gmutateSeq ks₁
    rw [gmutateSeq_OM] at h2
    exact h1.trans h2
  have hBD : BD G := by
    have := (bd_M6 E X).gmutateSeq (ks₁.map Sum.inl)
    rwa [List.map_map] at this
  have hrow : ∀ a z, G (kp a) (eO z) =
      grelabel (π.sumCongr 1) (DM E Y F) (Sum.inl (Sum.inl a)) (eo z) := by
    intro a z
    rw [← hks]
    exact (hproj.row a z).symm
  have hcol : ∀ a z, G (eO z) (kp a) =
      grelabel (π.sumCongr 1) (DM E Y F) (eo z) (Sum.inl (Sum.inl a)) := by
    intro a z
    rw [← hks]
    exact (hproj.col a z).symm
  rcases copies_of_noCross hNC' hl hr with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · -- the copies are preserved: Reach5, hence the row orbit
    apply rowOrbit_of_reach5 hE
    refine ⟨ks₁, σ, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro a b
      have := hrow a (Sum.inl b)
      simp only [eO_inl, eo_inl, grelabel_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, hσ] at this
      exact this
    · intro s a
      have := hcol a (Sum.inr (Sum.inl s))
      simp only [eO_inr, eo_inr, grelabel_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
        Sum.map_inr, hσ, Equiv.Perm.one_apply] at this
      exact this
    · intro c a
      have := hcol a (Sum.inr (Sum.inr c))
      simp only [eO_inr, eo_inr, grelabel_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
        Sum.map_inr, hσ, Equiv.Perm.one_apply] at this
      exact this
    · intro a g
      exact ⟨hBD.kg a g, hBD.gk a g⟩
  · -- the copies are swapped: a reversed Shape, impossible
    exfalso
    refine not_shapeNeg_reach hE X ks₁ σ Y ⟨?_, ?_, ?_, ?_⟩
    · intro a b
      have := hrow a (Sum.inl b)
      simp only [eO_inl, eo_inl, grelabel_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, hσ] at this
      rw [Matrix.neg_apply, ← hGdef, this]
      show -(-B0 E (σ a) (σ b)) = _
      rw [neg_neg]
    · intro s a
      have := hcol a (Sum.inr (Sum.inl s))
      simp only [eO_inr, eo_inr, grelabel_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
        Sum.map_inr, hσ, Equiv.Perm.one_apply] at this
      rw [Matrix.neg_apply, ← hGdef, this]
      show -(-mkRow s (σ a)) = _
      rw [neg_neg]
    · intro c a
      have := hcol a (Sum.inr (Sum.inr c))
      simp only [eO_inr, eo_inr, grelabel_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
        Sum.map_inr, hσ, Equiv.Perm.one_apply] at this
      rw [Matrix.neg_apply, ← hGdef, this]
      show -(-(4 * Y c (σ a).1)) = _
      rw [neg_neg]
    · intro a g
      rw [Matrix.neg_apply, Matrix.neg_apply, ← hGdef, hBD.kg a g, hBD.gk a g, neg_zero]
      exact ⟨rfl, rfl⟩

/-- **The mirrored main component realises exactly the row orbit**, for every fixed frozen–frozen
block `F`. -/
theorem mutEquivFixG_DM_iff [Fintype K] [Fintype R] {E : Matrix K K ℤ} (hE : EHyp E)
    (F : Matrix (Fr K R) (Fr K R) ℤ) (X Y : R → K → ℤ) :
    MutEquivFixG (DM E X F) (DM E Y F) ↔ RowOrbit (Dof E) X Y :=
  ⟨rowOrbit_of_mutEquivFixG_DM hE F, mutEquivFixG_DM_of_rowOrbit hE.skew F⟩

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsM3.lean`, 2026-11-30): `mutEquivFixG_DM_iff` depends on
[propext, Classical.choice, Quot.sound].
-/

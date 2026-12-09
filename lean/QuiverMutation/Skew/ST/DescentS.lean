import QuiverMutation.Skew.ST.ReachS
import QuiverMutation.Skew.ST.SignedSimpleS

/-!
# Route-independent parts of the descent lemma for species (partial port of `ST/Descent.lean`)

The library's descent (mutate at the min-dimension element of `H`) is FALSE for species (G₂-local
counterexample, see `docs/formalization-survey/agents/SKEW.md`, OBSTACLE). This file contains the parts
that do port: `size`, Hom-pairs and `homPairSet`, **Lemma 0** (`homPair_extDim1`, `homPair_euler`,
`homPair_euler_swap`, `homPair_bil`, `homPair_bil_swap`), **Lemma 6** (`isSignedSimple_of_no_homPair`, via
`exists_simple_of_gramS`; needs real-root classes for primitivity), `homPairSet_nonempty`, and **Lemma 2**
(`s_ne_of_mem_passSet`: a min-dimension element of `H` has no same-sign partner). Lemma 5 and the descent
theorem itself are NOT here (a new argument is needed for species).
-/

namespace QuiverMutation.Skew

open Matrix

variable {n : ℕ} {k : Type} [Field k] {S : SpeciesS k n} {d : Fin n → ℤ} {B0 : Mat n}

/-! ### Size, total dimension, two counting lemmas -/

/-- `size V = Σ_a ‖[V a]‖₁`, the blueprint's measure, `ℕ`-valued. -/
noncomputable def size (V : Fin n → SRepS S) : ℕ := ∑ a, ∑ i, ((V a).cls i).natAbs

/-- Total dimension `Σ_i dim X_i`. -/
noncomputable def RepS.totDim (X : RepS S) : ℤ := ∑ i, X.dimv i

namespace Descent

/-- `x ≤ y`, `x ≠ y` ⇒ `‖x‖ < ‖y‖` for dimension vectors. -/
lemma totDim_lt {X Y : RepS S} (hle : X.dimv ≤ Y.dimv) (hne : X.dimv ≠ Y.dimv) :
    X.totDim < Y.totDim := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hle i) hi⟩

/-- Strictness: if `|u| ≤ |v|` coordinatewise for sign-coherent `u, v` with `u ≠ ±v`, then
`‖u‖₁ < ‖v‖₁`. -/
lemma sum_natAbs_lt {u v : Vec n} (hu : Nonneg u ∨ Nonpos u) (hv : Nonneg v ∨ Nonpos v)
    (hle : ∀ i, (u i).natAbs ≤ (v i).natAbs) (h1 : u ≠ v) (h2 : u ≠ -v) :
    ∑ i, (u i).natAbs < ∑ i, (v i).natAbs := by
  refine lt_of_le_of_ne (Finset.sum_le_sum fun i _ => hle i) fun he => ?_
  have heq : ∀ i, (u i).natAbs = (v i).natAbs := fun i =>
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).1 he i (Finset.mem_univ _)
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact h1 (funext fun i => by have := heq i; have := hu i; have := hv i; omega)
  · exact h2 (funext fun i => by
      have := heq i; have := hu i; have := hv i; simp only [Pi.neg_apply]; omega)
  · exact h2 (funext fun i => by
      have := heq i; have := hu i; have := hv i; simp only [Pi.neg_apply]; omega)
  · exact h1 (funext fun i => by have := heq i; have := hu i; have := hv i; omega)

/-- `0 ≤ a ≤ b` ⇒ `|a| ≤ |b|` (stated separately: `omega` on `natAbs` goals with many atoms in
context does not always split the cases). -/
lemma natAbs_le_of_nonneg {a b : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ b) : a.natAbs ≤ b.natAbs := by
  omega

/-- `a ≤ 0`, `-a ≤ b` ⇒ `|a| ≤ |b|`. -/
lemma natAbs_le_of_nonpos {a b : ℤ} (h0 : a ≤ 0) (h1 : -a ≤ b) : a.natAbs ≤ b.natAbs := by
  omega

/-- The symmetric form on dimension vectors: `(x, y) = χ(x, y) + χ(y, x)`. -/
lemma bil_cartan_dimv (hR : RealS S d B0) (X Y : RepS S) :
    bil (symz d B0) X.dimv Y.dimv =
      ((homDimS X Y : ℤ) - extDimS X Y) + ((homDimS Y X : ℤ) - extDimS Y X) := by
  have h := bil_symz_cls hR (⟨X, 0⟩ : SRepS S) ⟨Y, 0⟩
  simp only [SRepS.cls, Int.natAbs_zero, pow_zero, one_smul, one_mul] at h
  exact h

/-- `χ(h • x - y, z) = h χ(x, z) - χ(y, z)`. -/
lemma bil_smul_sub_left (U : Mat n) (h : ℤ) (x y z : Vec n) :
    bil U (h • x - y) z = h * bil U x z - bil U y z := by
  simp only [bil, sub_dotProduct, smul_dotProduct, smul_eq_mul]

/-- `χ(z, h • x - y) = h χ(z, x) - χ(z, y)`. -/
lemma bil_smul_sub_right (U : Mat n) (h : ℤ) (x y z : Vec n) :
    bil U z (h • x - y) = h * bil U z x - bil U z y := by
  simp only [bil, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

end Descent

open Descent

/-! ### Hom-pairs and the set `H` -/

/-- A **Hom-pair** (descent.md §2): `V a = (X, 0)` positive, `V b = (N, -1)` negative and
`Hom(X, N) ≠ 0`. -/
def IsHomPair (V : Fin n → SRepS S) (a b : Fin n) : Prop :=
  (V a).s = 0 ∧ (V b).s = -1 ∧ homDimS (V a).X (V b).X ≠ 0

open Classical in
/-- `H = { c : J(c) contains a term of the opposite sign }`: the terms occurring in some
Hom-pair. -/
noncomputable def homPairSet (V : Fin n → SRepS S) : Finset (Fin n) :=
  Finset.univ.filter fun c => ∃ d, IsHomPair V c d ∨ IsHomPair V d c

/-- A **descent index**: an element of `H` of minimal total dimension. -/
def IsDescentIndex (V : Fin n → SRepS S) (c : Fin n) : Prop :=
  c ∈ homPairSet V ∧ ∀ d ∈ homPairSet V, (V c).X.totDim ≤ (V d).X.totDim

section HomPairs

variable {V : Fin n → SRepS S}

lemma mem_homPairSet {c : Fin n} :
    c ∈ homPairSet V ↔ ∃ d, IsHomPair V c d ∨ IsHomPair V d c := by
  classical
  simp [homPairSet]

lemma IsHomPair.left_mem {a b : Fin n} (h : IsHomPair V a b) : a ∈ homPairSet V :=
  mem_homPairSet.2 ⟨b, Or.inl h⟩

lemma IsHomPair.right_mem {a b : Fin n} (h : IsHomPair V a b) : b ∈ homPairSet V :=
  mem_homPairSet.2 ⟨a, Or.inr h⟩

lemma IsHomPair.ne {a b : Fin n} (h : IsHomPair V a b) : a ≠ b := by
  rintro rfl; have := h.1; have := h.2.1; omega

/-- A positive element of `H` is the left end of a Hom-pair. -/
lemma exists_homPair_of_pos {c : Fin n} (hc : c ∈ homPairSet V) (h0 : (V c).s = 0) :
    ∃ b, IsHomPair V c b := by
  obtain ⟨d, hd | hd⟩ := mem_homPairSet.1 hc
  · exact ⟨d, hd⟩
  · have := hd.2.1; omega

/-- A negative element of `H` is the right end of a Hom-pair. -/
lemma exists_homPair_of_neg {c : Fin n} (hc : c ∈ homPairSet V) (h1 : (V c).s = -1) :
    ∃ a, IsHomPair V a c := by
  obtain ⟨d, hd | hd⟩ := mem_homPairSet.1 hc
  · have := hd.1; omega
  · exact ⟨d, hd⟩

/-- A descent index exists as soon as `H ≠ ∅` (argmin via `Finset.exists_min_image`). -/
lemma exists_isDescentIndex (hH : (homPairSet V).Nonempty) : ∃ c, IsDescentIndex V c := by
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image (homPairSet V) (fun c => (V c).X.totDim) hH
  exact ⟨c, hc, hmin⟩

open Classical in
/-- The descent index chosen by `Finset.exists_min_image` (junk value `c₀` if `H = ∅`). -/
noncomputable def descentIndex (V : Fin n → SRepS S) (c₀ : Fin n) : Fin n :=
  if hH : (homPairSet V).Nonempty then (exists_isDescentIndex hH).choose else c₀

lemma descentIndex_spec (hH : (homPairSet V).Nonempty) (c₀ : Fin n) :
    IsDescentIndex V (descentIndex V c₀) := by
  rw [descentIndex, dif_pos hH]
  exact (exists_isDescentIndex hH).choose_spec

end HomPairs

/-! ### Lemma 0: Hom-pair facts -/

namespace IsNoncrossingS

section Lemma0

variable {V : Fin n → SRepS S} (hV : IsNoncrossingS V)
include hV

/-- Lemma 0 ([ST, L 4.1] + (NC3)): `Ext¹(X, N) = 0` for a Hom-pair `(X, N)`. -/
theorem homPair_extDim1 {a b : Fin n} (h : IsHomPair V a b) : extDimS (V a).X (V b).X = 0 :=
  (hV.hom_eq_zero_or_ext_eq_zero_of_pos_neg h.1 h.2.1).resolve_left h.2.2

variable (hR : RealS S d B0)
include hR

/-- Lemma 0: `χ(x, n) = h`. -/
theorem homPair_euler {a b : Fin n} (h : IsHomPair V a b) :
    bil (companionS d B0) (V a).X.dimv (V b).X.dimv = homDimS (V a).X (V b).X := by
  rw [← eulerS hR.1 hR.2.1 hR.2.2, hV.homPair_extDim1 h]; simp

/-- Lemma 0: `χ(n, x) = 0`. -/
theorem homPair_euler_swap {a b : Fin n} (h : IsHomPair V a b) :
    bil (companionS d B0) (V b).X.dimv (V a).X.dimv = 0 := by
  have h3 := hV.homDimS_eq_zero_of_neg_pos h.2.1 h.1
  rw [← eulerS hR.1 hR.2.1 hR.2.2, h3.1, h3.2]; simp

/-- Lemma 0: `(x, n) = h`. -/
theorem homPair_bil {a b : Fin n} (h : IsHomPair V a b) :
    bil (symz d B0) (V a).X.dimv (V b).X.dimv = homDimS (V a).X (V b).X := by
  have h3 := hV.homDimS_eq_zero_of_neg_pos h.2.1 h.1
  rw [bil_cartan_dimv hR, hV.homPair_extDim1 h, h3.1, h3.2]; simp

/-- Lemma 0: `(n, x) = h`. -/
theorem homPair_bil_swap {a b : Fin n} (h : IsHomPair V a b) :
    bil (symz d B0) (V b).X.dimv (V a).X.dimv = homDimS (V a).X (V b).X := by
  have h3 := hV.homDimS_eq_zero_of_neg_pos h.2.1 h.1
  rw [bil_cartan_dimv hR, hV.homPair_extDim1 h, h3.1, h3.2]; simp

end Lemma0

/-! ### Lemma 6, application: no Hom-pairs means signed-simple -/

section Lemma6

variable {V : Fin n → SRepS S}

/-- descent.md §3.5, application of Lemma 6: if there is no Hom-pair, all `Hom` between distinct
terms vanish, the Euler Gram matrix of the dimension vectors (in an exceptional order) has
nonpositive entries above the diagonal, and every dimension vector is simple. -/
theorem isSignedSimple_of_no_homPair (hR : RealS S d B0)
    (hV : IsNoncrossingS V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls)
    (hno : ∀ a b, ¬ IsHomPair V a b) : IsSignedSimpleS V := by
  obtain ⟨τ, hτ⟩ := hV.2.1
  have hhom : ∀ a b, a ≠ b → homDimS (V a).X (V b).X = 0 := by
    intro a b hab
    rcases hV.s_eq a with ha | ha <;> rcases hV.s_eq b with hb | hb
    · exact hV.homDimS_eq_zero_of_s_eq hab (ha.trans hb.symm)
    · by_contra h; exact hno a b ⟨ha, hb, h⟩
    · exact (hV.homDimS_eq_zero_of_neg_pos ha hb).1
    · exact hV.homDimS_eq_zero_of_s_eq hab (ha.trans hb.symm)
  have hG := hτ.gram_dimv_tri hR
  have hprim : ∀ a, SignedSimpleS.Primitive (V a).X.dimv := fun a m hm => by
    refine realRoot_primitive (hroot a) (m := m) fun i => ?_
    rw [SRepS.cls]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Dvd.dvd.mul_left (hm i) _
  have key := exists_simple_of_gramS (U := companionS d B0) (companionS_lower d B0)
    (fun i => by rw [companionS_diag]; exact hR.1.pos i)
    (fun a => (V (τ a)).X.dimv_nonneg) (fun a => hprim (τ a))
    (fun a => by
      have h2 := hG.2 a
      rw [transpose_colMat_mul_mul_apply] at h2
      have h3 : (0 : ℤ) < homDimS ((V ∘ τ) a).X ((V ∘ τ) a).X := by
        exact_mod_cast one_le_homDimS_self (hV.isExc (τ a)).1
      rw [← h2] at h3; exact h3)
    (fun a b hba => by
      have h2 := hG.1 a b hba
      rw [transpose_colMat_mul_mul_apply] at h2
      exact h2)
    (fun a b hab => by
      rw [← eulerS hR.1 hR.2.1 hR.2.2, hhom _ _ (τ.injective.ne (ne_of_lt hab))]
      simp)
  intro c
  obtain ⟨i, hi⟩ := key (τ.symm c)
  simp only [Equiv.apply_symm_apply] at hi
  refine ⟨i, ?_⟩
  rcases hV.s_eq c with hc | hc
  · left; rw [SRepS.cls_of_s_eq_zero hc, hi]
  · right; rw [SRepS.cls_of_s_eq_neg_one hc, hi]

/-- Not signed-simple ⇒ `H ≠ ∅`. -/
theorem homPairSet_nonempty (hR : RealS S d B0)
    (hV : IsNoncrossingS V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls)
    (hns : ¬ IsSignedSimpleS V) : (homPairSet V).Nonempty := by
  by_contra hH
  exact hns (hV.isSignedSimple_of_no_homPair hR hroot fun a b hab => hH ⟨a, hab.left_mem⟩)

end Lemma6

/-! ### Lemma 2: a descent index has no same-sign partner -/

section Lemma2

variable {V : Fin n → SRepS S}

/-- **Lemma 2** (descent.md §3.2): if `c` is a descent index, every `j ∈ J(c)` has the sign
opposite to `V c`. Only Happel–Ringel, right exactness and (NC3) are used. -/
theorem s_ne_of_mem_passSet (hR : RealS S d B0) (hV : IsNoncrossingS V)
    {c j : Fin n} (hc : IsDescentIndex V c) (hj : j ∈ passSet V c) : (V j).s ≠ (V c).s := by
  intro hs
  obtain ⟨hcH, hmin⟩ := hc
  rcases hV.s_eq c with hc0 | hc1
  · -- `V c = (X, 0)`, `V j = (Y, 0)`, `Ext¹(X, Y) ≠ 0`; Hom-pair `(X, N)`, `0 ≠ f : X → N`
    have hj0 : (V j).s = 0 := hs.trans hc0
    have hext := (hV.mem_passSet_pos_pos hc0 hj0).1 hj
    obtain ⟨b, hb⟩ := exists_homPair_of_pos hcH hc0
    obtain ⟨f, hf⟩ := exists_ne_zero_of_homDim_ne_zero hb.2.2
    have h3 := hV.homDimS_eq_zero_of_neg_pos hb.2.1 hc0
    rcases mono_or_epiS (hV.isExc c).2.1 (hV.isExc b).2.1 h3.2 f hf with hm | he
    · -- mono: `Ext¹(X, Y) ≤ Ext¹(N, Y) = 0` (NC3)
      have h1 := extDimS_le_of_injective (V j).X f hm
      have h2 := (hV.homDimS_eq_zero_of_neg_pos hb.2.1 hj0).2
      omega
    · -- epi: `n < x`, but `N ∈ H`
      have hlt := totDim_lt (dimv_le_of_surjective f he) (hV.dimv_ne hR hb.ne.symm)
      have := hmin b hb.right_mem
      omega
  · -- `V c = (N, -1)`, `V j = (M, -1)`, `Ext¹(M, N) ≠ 0`; Hom-pair `(X, N)`, `0 ≠ g : X → N`
    have hj1 : (V j).s = -1 := hs.trans hc1
    have hext := (hV.mem_passSet_neg_neg hc1 hj1).1 hj
    obtain ⟨a, ha⟩ := exists_homPair_of_neg hcH hc1
    obtain ⟨g, hg⟩ := exists_ne_zero_of_homDim_ne_zero ha.2.2
    have h3 := hV.homDimS_eq_zero_of_neg_pos hc1 ha.1
    rcases mono_or_epiS (hV.isExc a).2.1 (hV.isExc c).2.1 h3.2 g hg with hm | he
    · -- mono: `x < n`, but `X ∈ H`
      have hlt := totDim_lt (dimv_le_of_injective g hm) (hV.dimv_ne hR ha.ne)
      have := hmin a ha.left_mem
      omega
    · -- epi: `Ext¹(M, N) ≤ Ext¹(M, X) = 0` (NC3)
      have h1 := extDimS_le_of_surjective (V j).X g he
      have h2 := (hV.homDimS_eq_zero_of_neg_pos hj1 ha.1).2
      omega

end Lemma2

end IsNoncrossingS

end QuiverMutation.Skew

import QuiverMutation.ST.Reach
import QuiverMutation.ST.Chain
import QuiverMutation.ST.SignedSimple

/-!
# The descent lemma and connectivity (milestone M12b)

descent.md §2, §3 (Lemmas 0, 2, 5, 6 and Theorem 1), §5.

* `size V = Σ_a Σ_i |(V a).cls i|` (`ℕ`-valued) and the total dimension
  `Rep.totDim X = Σ_i dim X_i`.
* **Hom-pairs** (`IsHomPair V a b`: `V a = (X, 0)`, `V b = (N, -1)`, `Hom(X, N) ≠ 0`) and the set
  `homPairSet V` (descent.md's `H`) of terms occurring in one. A **descent index**
  (`IsDescentIndex V c`) is an element of `H` of minimal total dimension.
* **Lemma 0** (`IsNoncrossing.homPair_extDim1`, `homPair_euler`, `homPair_euler_swap`,
  `homPair_bil`, `homPair_bil_swap`): for a Hom-pair, `Ext¹(X, N) = 0`, `χ(x, n) = h`,
  `χ(n, x) = 0`, `(x, n) = (n, x) = h`.
* **Lemma 6, application** (`IsNoncrossing.isSignedSimple_of_no_homPair`): no Hom-pairs means
  signed-simple; uses M12a's matrix lemma `exists_simple_of_gram`.
* **Lemma 2** (`IsNoncrossing.s_ne_of_mem_passSet`): at a descent index, every term of `J(c)` has
  the opposite sign.
* **Lemma 5** (`IsNoncrossing.natAbs_cls_ncMut_le_pos/neg`): at a descent index, every partner
  shrinks coordinatewise in absolute value; uses M12a's `no_local_min`.
* **Theorem 1** (`IsNoncrossing.descent_strong`, `ncMut_descent`) and **Corollary 2**
  (`ncConnected`), the latter via M10's `ncConnected_of_measure`.

Everything is over an arbitrary field `k`, except `ncConnected` (`NCConnected` is stated over `ℚ`).

**Name clash** (as in `CanMutate`): inside a declaration named `IsNoncrossing.*`, write
`ST.ncMut V i` for the function.
-/

namespace QuiverMutation.ST

open Matrix

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### Size, total dimension, two counting lemmas -/

/-- `size V = Σ_a ‖[V a]‖₁`, the blueprint's measure, `ℕ`-valued. -/
noncomputable def size (V : Fin n → SRep k B0) : ℕ := ∑ a, ∑ i, ((V a).cls i).natAbs

/-- Total dimension `Σ_i dim X_i`. -/
noncomputable def Rep.totDim (X : Rep k B0) : ℤ := ∑ i, X.dimv i

namespace Descent

/-- `x ≤ y`, `x ≠ y` ⇒ `‖x‖ < ‖y‖` for dimension vectors. -/
lemma totDim_lt {X Y : Rep k B0} (hle : X.dimv ≤ Y.dimv) (hne : X.dimv ≠ Y.dimv) :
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
lemma bil_cartan_dimv (hskew : IsSkew B0) (hup : UpperLabelled B0) (X Y : Rep k B0) :
    bil (cartan B0) X.dimv Y.dimv =
      ((homDim X Y : ℤ) - extDim1 X Y) + ((homDim Y X : ℤ) - extDim1 Y X) := by
  have h := bil_cartan_cls hskew hup (⟨X, 0⟩ : SRep k B0) ⟨Y, 0⟩
  simp only [SRep.cls, Int.natAbs_zero, pow_zero, one_smul, one_mul] at h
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
def IsHomPair (V : Fin n → SRep k B0) (a b : Fin n) : Prop :=
  (V a).s = 0 ∧ (V b).s = -1 ∧ homDim (V a).X (V b).X ≠ 0

open Classical in
/-- `H = { c : J(c) contains a term of the opposite sign }`: the terms occurring in some
Hom-pair. -/
noncomputable def homPairSet (V : Fin n → SRep k B0) : Finset (Fin n) :=
  Finset.univ.filter fun c => ∃ d, IsHomPair V c d ∨ IsHomPair V d c

/-- A **descent index**: an element of `H` of minimal total dimension. -/
def IsDescentIndex (V : Fin n → SRep k B0) (c : Fin n) : Prop :=
  c ∈ homPairSet V ∧ ∀ d ∈ homPairSet V, (V c).X.totDim ≤ (V d).X.totDim

section HomPairs

variable {V : Fin n → SRep k B0}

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
noncomputable def descentIndex (V : Fin n → SRep k B0) (c₀ : Fin n) : Fin n :=
  if hH : (homPairSet V).Nonempty then (exists_isDescentIndex hH).choose else c₀

lemma descentIndex_spec (hH : (homPairSet V).Nonempty) (c₀ : Fin n) :
    IsDescentIndex V (descentIndex V c₀) := by
  rw [descentIndex, dif_pos hH]
  exact (exists_isDescentIndex hH).choose_spec

end HomPairs

/-! ### Lemma 0: Hom-pair facts -/

namespace IsNoncrossing

section Lemma0

variable {V : Fin n → SRep k B0} (hV : IsNoncrossing V)
include hV

/-- Lemma 0 ([ST, L 4.1] + (NC3)): `Ext¹(X, N) = 0` for a Hom-pair `(X, N)`. -/
theorem homPair_extDim1 {a b : Fin n} (h : IsHomPair V a b) : extDim1 (V a).X (V b).X = 0 :=
  (hV.hom_eq_zero_or_ext_eq_zero_of_pos_neg h.1 h.2.1).resolve_left h.2.2

variable (hskew : IsSkew B0) (hup : UpperLabelled B0)
include hskew hup

/-- Lemma 0: `χ(x, n) = h`. -/
theorem homPair_euler {a b : Fin n} (h : IsHomPair V a b) :
    bil (companion B0) (V a).X.dimv (V b).X.dimv = homDim (V a).X (V b).X := by
  rw [← euler hskew hup, hV.homPair_extDim1 h]; simp

/-- Lemma 0: `χ(n, x) = 0`. -/
theorem homPair_euler_swap {a b : Fin n} (h : IsHomPair V a b) :
    bil (companion B0) (V b).X.dimv (V a).X.dimv = 0 := by
  have h3 := hV.homDim_eq_zero_of_neg_pos h.2.1 h.1
  rw [← euler hskew hup, h3.1, h3.2]; simp

/-- Lemma 0: `(x, n) = h`. -/
theorem homPair_bil {a b : Fin n} (h : IsHomPair V a b) :
    bil (cartan B0) (V a).X.dimv (V b).X.dimv = homDim (V a).X (V b).X := by
  have h3 := hV.homDim_eq_zero_of_neg_pos h.2.1 h.1
  rw [bil_cartan_dimv hskew hup, hV.homPair_extDim1 h, h3.1, h3.2]; simp

/-- Lemma 0: `(n, x) = h`. -/
theorem homPair_bil_swap {a b : Fin n} (h : IsHomPair V a b) :
    bil (cartan B0) (V b).X.dimv (V a).X.dimv = homDim (V a).X (V b).X := by
  have h3 := hV.homDim_eq_zero_of_neg_pos h.2.1 h.1
  rw [bil_cartan_dimv hskew hup, hV.homPair_extDim1 h, h3.1, h3.2]; simp

end Lemma0

/-! ### Lemma 6, application: no Hom-pairs means signed-simple -/

section Lemma6

variable {V : Fin n → SRep k B0}

/-- descent.md §3.5, application of Lemma 6: if there is no Hom-pair, all `Hom` between distinct
terms vanish, the Euler Gram matrix of the dimension vectors (in an exceptional order) has
nonpositive entries above the diagonal, and every dimension vector is simple. -/
theorem isSignedSimple_of_no_homPair (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hV : IsNoncrossing V) (hno : ∀ a b, ¬ IsHomPair V a b) : IsSignedSimple V := by
  obtain ⟨τ, hτ⟩ := hV.2.1
  have hhom : ∀ a b, a ≠ b → homDim (V a).X (V b).X = 0 := by
    intro a b hab
    rcases hV.s_eq a with ha | ha <;> rcases hV.s_eq b with hb | hb
    · exact hV.homDim_eq_zero_of_s_eq hab (ha.trans hb.symm)
    · by_contra h; exact hno a b ⟨ha, hb, h⟩
    · exact (hV.homDim_eq_zero_of_neg_pos ha hb).1
    · exact hV.homDim_eq_zero_of_s_eq hab (ha.trans hb.symm)
  have key := exists_simple_of_gram (companion_isUnitri B0)
    (fun a => (V (τ a)).X.dimv_nonneg) (hτ.gram_dimv_unitri hskew hup) (fun a b hab => by
      rw [← euler hskew hup, hhom _ _ (τ.injective.ne (ne_of_lt hab))]
      simp)
  intro c
  obtain ⟨i, hi⟩ := key (τ.symm c)
  simp only [Equiv.apply_symm_apply] at hi
  refine ⟨i, ?_⟩
  rcases hV.s_eq c with hc | hc
  · left; rw [SRep.cls_of_s_eq_zero hc, hi]
  · right; rw [SRep.cls_of_s_eq_neg_one hc, hi]

/-- Not signed-simple ⇒ `H ≠ ∅`. -/
theorem homPairSet_nonempty (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hV : IsNoncrossing V) (hns : ¬ IsSignedSimple V) : (homPairSet V).Nonempty := by
  by_contra hH
  refine hns (hV.isSignedSimple_of_no_homPair hskew hup fun a b hab => hH ⟨a, hab.left_mem⟩)

end Lemma6

/-! ### Lemma 2: a descent index has no same-sign partner -/

section Lemma2

variable {V : Fin n → SRep k B0}

/-- **Lemma 2** (descent.md §3.2): if `c` is a descent index, every `j ∈ J(c)` has the sign
opposite to `V c`. Only Happel–Ringel, right exactness and (NC3) are used. -/
theorem s_ne_of_mem_passSet (hskew : IsSkew B0) (hup : UpperLabelled B0) (hV : IsNoncrossing V)
    {c j : Fin n} (hc : IsDescentIndex V c) (hj : j ∈ passSet V c) : (V j).s ≠ (V c).s := by
  intro hs
  obtain ⟨hcH, hmin⟩ := hc
  rcases hV.s_eq c with hc0 | hc1
  · -- `V c = (X, 0)`, `V j = (Y, 0)`, `Ext¹(X, Y) ≠ 0`; Hom-pair `(X, N)`, `0 ≠ f : X → N`
    have hj0 : (V j).s = 0 := hs.trans hc0
    have hext := (hV.mem_passSet_pos_pos hc0 hj0).1 hj
    obtain ⟨b, hb⟩ := exists_homPair_of_pos hcH hc0
    obtain ⟨f, hf⟩ := exists_ne_zero_of_homDim_ne_zero hb.2.2
    have h3 := hV.homDim_eq_zero_of_neg_pos hb.2.1 hc0
    rcases mono_or_epi (hV.isExc c).1 (hV.isExc b).1 h3.2 f hf with hm | he
    · -- mono: `Ext¹(X, Y) ≤ Ext¹(N, Y) = 0` (NC3)
      have h1 := extDim1_le_of_injective (V j).X f hm
      have h2 := (hV.homDim_eq_zero_of_neg_pos hb.2.1 hj0).2
      omega
    · -- epi: `n < x`, but `N ∈ H`
      have hlt := totDim_lt (dimv_le_of_surjective f he) (hV.dimv_ne hskew hup hb.ne.symm)
      have := hmin b hb.right_mem
      omega
  · -- `V c = (N, -1)`, `V j = (M, -1)`, `Ext¹(M, N) ≠ 0`; Hom-pair `(X, N)`, `0 ≠ g : X → N`
    have hj1 : (V j).s = -1 := hs.trans hc1
    have hext := (hV.mem_passSet_neg_neg hc1 hj1).1 hj
    obtain ⟨a, ha⟩ := exists_homPair_of_neg hcH hc1
    obtain ⟨g, hg⟩ := exists_ne_zero_of_homDim_ne_zero ha.2.2
    have h3 := hV.homDim_eq_zero_of_neg_pos hc1 ha.1
    rcases mono_or_epi (hV.isExc a).1 (hV.isExc c).1 h3.2 g hg with hm | he
    · -- mono: `x < n`, but `X ∈ H`
      have hlt := totDim_lt (dimv_le_of_injective g hm) (hV.dimv_ne hskew hup ha.ne)
      have := hmin a ha.left_mem
      omega
    · -- epi: `Ext¹(M, N) ≤ Ext¹(M, X) = 0` (NC3)
      have h1 := extDim1_le_of_surjective (V j).X g he
      have h2 := (hV.homDim_eq_zero_of_neg_pos hj1 ha.1).2
      omega

end Lemma2

/-! ### Lemma 5: a descent index shrinks every partner -/

section Lemma5

variable {V : Fin n → SRep k B0}

/-- **Lemma 5, positive case** (descent.md §3.4): `V c = (X, 0)` a descent index, `V j = (N, -1)`
in `J(c)`. Then `|[ncMut V c j]| ≤ |[V j]|` coordinatewise. -/
theorem natAbs_cls_ncMut_le_pos (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hV : IsNoncrossing V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) {c j : Fin n}
    (hc : IsDescentIndex V c) (hc0 : (V c).s = 0) (hj1 : (V j).s = -1) (hj : j ∈ passSet V c)
    (i : Fin n) : ((ST.ncMut V c j).cls i).natAbs ≤ ((V j).cls i).natAbs := by
  have hS := isCartanLike_cartan hskew
  have hjc := ne_of_mem_passSet hj
  have hpair : IsHomPair V c j := ⟨hc0, hj1, (mem_passSet_pos_neg hc0 hj1).1 hj⟩
  have hh : 1 ≤ (homDim (V c).X (V j).X : ℤ) := by have := hpair.2.2; omega
  have h3 := hV.homDim_eq_zero_of_neg_pos hj1 hc0
  -- Step 1: `x ≤ n` (an epi `X ↠ N` would make `N` a smaller element of `H`)
  have hxn : (V c).X.dimv ≤ (V j).X.dimv := by
    obtain ⟨f, hf⟩ := exists_ne_zero_of_homDim_ne_zero hpair.2.2
    rcases mono_or_epi (hV.isExc c).1 (hV.isExc j).1 h3.2 f hf with hm | he
    · exact dimv_le_of_injective f hm
    · exfalso
      have hlt := totDim_lt (dimv_le_of_surjective f he) (hV.dimv_ne hskew hup hjc)
      have := hc.2 j hpair.right_mem
      omega
  -- the class of the new term `L = lmutD (V c) (V j)` is `h x - n`
  have hcls : (ST.ncMut V c j).cls =
      (homDim (V c).X (V j).X : ℤ) • (V c).X.dimv - (V j).X.dimv := by
    rw [hV.cls_ncMut_of_ne_pos hskew hup hc0 hjc, SRep.ext_eq_homDim (by rw [hc0, hj1]; norm_num),
      SRep.cls_of_s_eq_neg_one hj1, SRep.cls_of_s_eq_zero hc0]
    abel
  have hci : (ST.ncMut V c j).cls i =
      (homDim (V c).X (V j).X : ℤ) * (V c).X.dimv i - (V j).X.dimv i := by
    rw [hcls]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hcj : (V j).cls i = -(V j).X.dimv i := by rw [SRep.cls_of_s_eq_neg_one hj1]; rfl
  have hx0 := (V c).X.dimv_nonneg i
  have hn0 := (V j).X.dimv_nonneg i
  have hhx : 0 ≤ (homDim (V c).X (V j).X : ℤ) * (V c).X.dimv i := mul_nonneg (by omega) hx0
  have hxni := hxn i
  rcases (hV.ncMut c).s_eq j with hL0 | hL1
  · -- `L = (K, 0)` with `dim K = κ = h x - n ≥ 0`
    have hK : (ST.ncMut V c j).X.dimv =
        (homDim (V c).X (V j).X : ℤ) • (V c).X.dimv - (V j).X.dimv := by
      rw [← SRep.cls_of_s_eq_zero hL0, hcls]
    have hKi := (ST.ncMut V c j).X.dimv_nonneg i
    rw [hK] at hKi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hKi
    have hp := hV.pair_of_ext_ne_zero hjc.symm ((mem_passSet_of_pos hc0).1 hj).2
    obtain ⟨hKexc, -, hXK⟩ := lmutD_mod hp
    rw [← ncMut_of_mem_pos hc0 hj] at hKexc hXK
    -- `χ(κ, x) = h χ(x, x) - χ(n, x) = h`, so `Hom(K, X) ≠ 0`
    have he1 := euler hskew hup (ST.ncMut V c j).X (V c).X
    rw [hK, bil_smul_sub_left, ← euler hskew hup, ← euler hskew hup, (hV.isExc c).1,
      (hV.isExc c).2, h3.1, h3.2] at he1
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] at he1
    have hKX : homDim (ST.ncMut V c j).X (V c).X ≠ 0 := by omega
    obtain ⟨g, hg⟩ := exists_ne_zero_of_homDim_ne_zero hKX
    rcases mono_or_epi hKexc.1 (hV.isExc c).1 hXK g hg with hm | he
    · -- mono: `κ ≤ x ≤ n`
      have h1 := dimv_le_of_injective g hm i
      rw [hK] at h1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [hci, hcj, Int.natAbs_neg]
      exact natAbs_le_of_nonneg hKi (by linarith)
    · -- epi: `x ≤ κ = h x - n` and `x ≤ n`: no local minimum (Lemma 4)
      exfalso
      have h1 := dimv_le_of_surjective g he
      rw [hK] at h1
      refine no_local_min hskew hh ?_ ?_ (V c).X.dimv_nonneg (V j).X.dimv_nonneg
        (hV.dimv_ne hskew hup hjc.symm) (hV.homPair_bil hskew hup hpair)
        ⟨hxn, fun i => by
          have := h1 i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
          exact this⟩
      · rw [← SRep.cls_of_s_eq_zero hc0]; exact hroot c
      · have := (hroot j).neg hS
        rwa [SRep.cls_of_s_eq_neg_one hj1, neg_neg] at this
  · -- `L` negative: `h x - n ≤ 0`, so `|h x - n| = n - h x ≤ n`
    have h1 : (ST.ncMut V c j).cls i ≤ 0 := SRep.nonpos_cls_of_s_eq_neg_one hL1 i
    rw [hci] at h1
    rw [hci, hcj, Int.natAbs_neg]
    exact natAbs_le_of_nonpos h1 (by linarith)

/-- **Lemma 5, negative case** (descent.md §3.4): `V c = (N, -1)` a descent index, `V j = (X, 0)`
in `J(c)`. Then `|[ncMut V c j]| ≤ |[V j]|` coordinatewise. -/
theorem natAbs_cls_ncMut_le_neg (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hV : IsNoncrossing V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) {c j : Fin n}
    (hc : IsDescentIndex V c) (hc1 : (V c).s = -1) (hj0 : (V j).s = 0) (hj : j ∈ passSet V c)
    (i : Fin n) : ((ST.ncMut V c j).cls i).natAbs ≤ ((V j).cls i).natAbs := by
  have hS := isCartanLike_cartan hskew
  have hjc := ne_of_mem_passSet hj
  have hc' : (V c).s ≠ 0 := by omega
  have hpair : IsHomPair V j c := ⟨hj0, hc1, (mem_passSet_neg_pos hc1 hj0).1 hj⟩
  have hh : 1 ≤ (homDim (V j).X (V c).X : ℤ) := by have := hpair.2.2; omega
  have h3 := hV.homDim_eq_zero_of_neg_pos hc1 hj0
  -- Step 1: `n ≤ x` (a mono `X ↪ N` would make `X` a smaller element of `H`)
  have hnx : (V c).X.dimv ≤ (V j).X.dimv := by
    obtain ⟨f, hf⟩ := exists_ne_zero_of_homDim_ne_zero hpair.2.2
    rcases mono_or_epi (hV.isExc j).1 (hV.isExc c).1 h3.2 f hf with hm | he
    · exfalso
      have hlt := totDim_lt (dimv_le_of_injective f hm) (hV.dimv_ne hskew hup hjc)
      have := hc.2 j hpair.left_mem
      omega
    · exact dimv_le_of_surjective f he
  -- the class of the new term `R = rmutD (V j) (V c)` is `x - h n`
  have hcls : (ST.ncMut V c j).cls =
      (V j).X.dimv - (homDim (V j).X (V c).X : ℤ) • (V c).X.dimv := by
    rw [hV.cls_ncMut_of_ne_neg hskew hup hc1 hjc, SRep.ext_eq_homDim (by rw [hc1, hj0]; norm_num),
      SRep.cls_of_s_eq_neg_one hc1, SRep.cls_of_s_eq_zero hj0, smul_neg, ← sub_eq_add_neg]
  have hci : (ST.ncMut V c j).cls i =
      (V j).X.dimv i - (homDim (V j).X (V c).X : ℤ) * (V c).X.dimv i := by
    rw [hcls]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hcj : (V j).cls i = (V j).X.dimv i := by rw [SRep.cls_of_s_eq_zero hj0]
  have hx0 := (V j).X.dimv_nonneg i
  have hn0 := (V c).X.dimv_nonneg i
  have hhn : 0 ≤ (homDim (V j).X (V c).X : ℤ) * (V c).X.dimv i := mul_nonneg (by omega) hn0
  have hnxi := hnx i
  rcases (hV.ncMut c).s_eq j with hR0 | hR1
  · -- `R` positive: `x - h n ≥ 0`, so `|x - h n| ≤ x`
    have h1 : 0 ≤ (ST.ncMut V c j).cls i := SRep.nonneg_cls_of_s_eq_zero hR0 i
    rw [hci] at h1
    rw [hci, hcj]
    exact natAbs_le_of_nonneg h1 (by linarith)
  · -- `R = (C, -1)` with `dim C = γ = h n - x ≥ 0`
    have hC : (ST.ncMut V c j).X.dimv =
        (homDim (V j).X (V c).X : ℤ) • (V c).X.dimv - (V j).X.dimv := by
      have e := SRep.cls_of_s_eq_neg_one hR1
      rw [hcls] at e
      ext i'
      have := congrFun e i'
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at this ⊢
      linarith
    have hCi := (ST.ncMut V c j).X.dimv_nonneg i
    rw [hC] at hCi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hCi
    have hp := hV.pair_of_ext_ne_zero hjc ((mem_passSet_of_neg hc').1 hj).2
    obtain ⟨hCexc, -, hCN⟩ := rmutD_mod hp
    rw [← ncMut_of_mem_neg hc' hj] at hCexc hCN
    -- `χ(n, γ) = h χ(n, n) - χ(n, x) = h`, so `Hom(N, C) ≠ 0`
    have he1 := euler hskew hup (V c).X (ST.ncMut V c j).X
    rw [hC, bil_smul_sub_right, ← euler hskew hup, ← euler hskew hup, (hV.isExc c).1,
      (hV.isExc c).2, h3.1, h3.2] at he1
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] at he1
    have hNC : homDim (V c).X (ST.ncMut V c j).X ≠ 0 := by omega
    obtain ⟨g, hg⟩ := exists_ne_zero_of_homDim_ne_zero hNC
    rcases mono_or_epi (hV.isExc c).1 hCexc.1 hCN g hg with hm | he
    · -- mono: `n ≤ γ = h n - x` and `n ≤ x`: no local minimum for the pair `(n, x)`
      exfalso
      have h1 := dimv_le_of_injective g hm
      rw [hC] at h1
      refine no_local_min hskew hh ?_ ?_ (V c).X.dimv_nonneg (V j).X.dimv_nonneg
        (hV.dimv_ne hskew hup hjc.symm) (hV.homPair_bil_swap hskew hup hpair)
        ⟨hnx, fun i => by
          have := h1 i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
          exact this⟩
      · have := (hroot c).neg hS
        rwa [SRep.cls_of_s_eq_neg_one hc1, neg_neg] at this
      · rw [← SRep.cls_of_s_eq_zero hj0]; exact hroot j
    · -- epi: `γ ≤ n ≤ x`
      have h1 := dimv_le_of_surjective g he i
      rw [hC] at h1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [hci, hcj]
      exact natAbs_le_of_nonpos (by linarith) (by linarith)

end Lemma5

/-! ### Theorem 1 -/

section Theorem1

variable {V : Fin n → SRep k B0}

/-- **Theorem 1, strong form** (descent.md §3.1): at a descent index `c`, every class weakly
shrinks coordinatewise in absolute value; every `j ∈ J(c)` has the sign opposite to `V c` and its
class strictly shrinks in `‖·‖₁`; and `J(c) ≠ ∅`. -/
theorem descent_strong (hskew : IsSkew B0) (hup : UpperLabelled B0) (hV : IsNoncrossing V)
    (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) {c : Fin n} (hc : IsDescentIndex V c) :
    (∀ j i, ((ST.ncMut V c j).cls i).natAbs ≤ ((V j).cls i).natAbs) ∧
    (∀ j ∈ passSet V c, (V j).s ≠ (V c).s ∧
      ∑ i, ((ST.ncMut V c j).cls i).natAbs < ∑ i, ((V j).cls i).natAbs) ∧
    (passSet V c).Nonempty := by
  have hle : ∀ j ∈ passSet V c, ∀ i,
      ((ST.ncMut V c j).cls i).natAbs ≤ ((V j).cls i).natAbs := by
    intro j hj i
    have hs := hV.s_ne_of_mem_passSet hskew hup hc hj
    rcases hV.s_eq c with hc0 | hc1
    · have hj1 : (V j).s = -1 := by
        rcases hV.s_eq j with h | h
        · exact absurd (h.trans hc0.symm) hs
        · exact h
      exact hV.natAbs_cls_ncMut_le_pos hskew hup hroot hc hc0 hj1 hj i
    · have hj0 : (V j).s = 0 := by
        rcases hV.s_eq j with h | h
        · exact h
        · exact absurd (h.trans hc1.symm) hs
      exact hV.natAbs_cls_ncMut_le_neg hskew hup hroot hc hc1 hj0 hj i
  refine ⟨fun j i => ?_, fun j hj => ⟨hV.s_ne_of_mem_passSet hskew hup hc hj, ?_⟩, ?_⟩
  · by_cases hjc : j = c
    · subst hjc
      rw [hV.cls_ncMut_self, Pi.neg_apply, Int.natAbs_neg]
    · by_cases hj : j ∈ passSet V c
      · exact hle j hj i
      · rw [ncMut_of_not_mem hjc hj]
  · -- strictness: the new class is `c_j + h c_c` with `h ≠ 0`, never `±c_j` (LI)
    have hjc := ne_of_mem_passSet hj
    obtain ⟨h, hh, hcls⟩ : ∃ h : ℤ, h ≠ 0 ∧ (ST.ncMut V c j).cls = (V j).cls + h • (V c).cls := by
      rcases hV.s_eq c with hc0 | hc1
      · exact ⟨_, by exact_mod_cast ((mem_passSet_of_pos hc0).1 hj).2,
          hV.cls_ncMut_of_ne_pos hskew hup hc0 hjc⟩
      · exact ⟨_, by exact_mod_cast ((mem_passSet_of_neg (by omega)).1 hj).2,
          hV.cls_ncMut_of_ne_neg hskew hup hc1 hjc⟩
    refine sum_natAbs_lt (SRep.cls_nonneg_or_nonpos _) (SRep.cls_nonneg_or_nonpos _) (hle j hj)
      ?_ ?_
    · rw [hcls]; exact hV.add_smul_ne_self j c hh
    · rw [hcls]; exact hV.add_smul_ne_neg hskew hup hjc h
  · -- `J(c) ≠ ∅`: the partner of a Hom-pair through `c`
    rcases hV.s_eq c with hc0 | hc1
    · obtain ⟨b, hb⟩ := exists_homPair_of_pos hc.1 hc0
      exact ⟨b, (mem_passSet_pos_neg hc0 hb.2.1).2 hb.2.2⟩
    · obtain ⟨a, ha⟩ := exists_homPair_of_neg hc.1 hc1
      exact ⟨a, (mem_passSet_neg_pos hc1 ha.1).2 ha.2.2⟩

/-- `size` strictly drops at a descent index. -/
theorem size_ncMut_lt (hskew : IsSkew B0) (hup : UpperLabelled B0) (hV : IsNoncrossing V)
    (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) {c : Fin n} (hc : IsDescentIndex V c) :
    size (ST.ncMut V c) < size V := by
  obtain ⟨hle, hlt, ⟨j, hj⟩⟩ := hV.descent_strong hskew hup hroot hc
  exact Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun i _ => hle a i)
    ⟨j, Finset.mem_univ _, (hlt j hj).2⟩

end Theorem1

end IsNoncrossing

/-! ### Main statements (descent.md §5) -/

/-- **The descent lemma** (descent.md Theorem 1): a noncrossing family with real-root classes that
is not signed-simple has a noncrossing mutation that strictly decreases `size`. Any field `k`. -/
theorem ncMut_descent (hskew : IsSkew B0) (hup : UpperLabelled B0) {V : Fin n → SRep k B0}
    (hV : IsNoncrossing V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls)
    (hns : ¬ IsSignedSimple V) : ∃ i, size (ST.ncMut V i) < size V := by
  obtain ⟨c, hc⟩ := exists_isDescentIndex (hV.homPairSet_nonempty hskew hup hns)
  exact ⟨c, hV.size_ncMut_lt hskew hup hroot hc⟩

/-- **Connectivity** (descent.md Corollary 2): every noncrossing family over `ℚ` with real-root
classes reaches a signed-simple family by noncrossing mutations. -/
theorem ncConnected (hskew : IsSkew B0) (hup : UpperLabelled B0) : NCConnected B0 :=
  ncConnected_of_measure hskew hup size fun _ hV hroot hns => ncMut_descent hskew hup hV hroot hns

end QuiverMutation.ST

import QuiverMutation.Intermediate
import QuiverMutation.DescentSeed

/-!
# The axis walk (writeup Algorithm `walk`, §5.8)

The walk moves along a line `t ↦ a + t b` of functionals, from chamber to chamber: in the chamber of
the basis `Γ` it crosses a wall `Γ i` that the line leaves (`b(Γ i) < 0`) with the smallest exit
parameter `a(Γ i)/(-b(Γ i))`, replacing `Γ` by `s_{Γ i} Γ` (`WalkStep`).

On the side of `D^b(mod kQ₀)` the axis is `φ_u = ℓ⁺ + u q` (`u > 0`). Walking towards larger `u`
(`a = ℓ⁺`, `b = q`) the walk visits exactly the chambers `P_{S'}` with `S'` a *level set*
`{X ∈ T : u(X) < u*} ∪ J`, `J ⊆ {u = u*}`, adding one object of `T` of smallest `u` outside `S'`
at each step; walking towards smaller `u` (`a = q`, `b = ℓ⁺`) it removes one object of largest `u`.
All these chambers are slice chambers (Corollary `intermediate`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- One step of the axis walk along the line `t ↦ a + t b` of functionals. -/
def WalkStep (S : Mat n) (a b : Fin n → ℝ) (Γ Γ' : Fin n → Vec n) : Prop :=
  ∃ i, ev b (Γ i) < 0 ∧
    (∀ j, ev b (Γ j) < 0 → ev a (Γ i) / -ev b (Γ i) ≤ ev a (Γ j) / -ev b (Γ j)) ∧
    Γ' = fun j => reflMat S (Γ i) *ᵥ Γ j

/-- If the line leaves the chamber through some wall, a walk step exists. -/
lemma walkStep_exists {S : Mat n} {a b : Fin n → ℝ} {Γ : Fin n → Vec n}
    (h : ∃ j, ev b (Γ j) < 0) : ∃ Γ', WalkStep S a b Γ Γ' := by
  classical
  obtain ⟨j0, hj0⟩ := h
  obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun j => ev b (Γ j) < 0).exists_min_image
    (fun j => ev a (Γ j) / -ev b (Γ j)) ⟨j0, by simp [hj0]⟩
  exact ⟨_, i, (Finset.mem_filter.1 hi).2, fun j hj => hmin j (by simp [hj]), rfl⟩

lemma ev_neg_neg (f : Fin n → ℝ) (v : Vec n) : ev (-f) (-v) = ev f v := by
  simp [ev]

/-- Negating the basis and the line. -/
lemma walkStep_neg {S : Mat n} {a b : Fin n → ℝ} {Γ Γ' : Fin n → Vec n}
    (h : WalkStep S a b Γ Γ') : WalkStep S (-a) (-b) (fun i => -Γ i) (fun i => -Γ' i) := by
  obtain ⟨i, hb, hmin, rfl⟩ := h
  refine ⟨i, by rw [ev_neg_neg]; exact hb, fun j hj => ?_, ?_⟩
  · rw [ev_neg_neg, ev_neg_neg, ev_neg_neg, ev_neg_neg]
    exact hmin j (by rwa [ev_neg_neg] at hj)
  · funext j; rw [reflMat_neg, mulVec_neg]

lemma walkStep_neg_iff {S : Mat n} {a b : Fin n → ℝ} {Γ Γ' : Fin n → Vec n} :
    WalkStep S a b Γ Γ' ↔ WalkStep S (-a) (-b) (fun i => -Γ i) (fun i => -Γ' i) := by
  refine ⟨walkStep_neg, fun h => ?_⟩
  have := walkStep_neg h
  simpa using this

lemma reflMat_mulVec_transport {S S0 L : Mat n} (hL : Lᵀ * S0 * L = S) (x y : Vec n) :
    L *ᵥ (reflMat S x *ᵥ y) = reflMat S0 (L *ᵥ x) *ᵥ (L *ᵥ y) := by
  rw [reflMat_mulVec, reflMat_mulVec, mulVec_sub, mulVec_smul, bil_mulVec_mulVec, hL]

section Transport

variable {S S0 L : Mat n} (hL : Lᵀ * S0 * L = S) {a b a0 b0 : Fin n → ℝ} {ca cb : ℝ}
  (hca : 0 < ca) (hcb : 0 < cb) (ha : ∀ v, ev a v = ca * ev a0 (L *ᵥ v))
  (hb : ∀ v, ev b v = cb * ev b0 (L *ᵥ v))
include hca hcb ha hb

lemma exitParam_transport (v : Vec n) :
    ev a v / -ev b v = ca / cb * (ev a0 (L *ᵥ v) / -ev b0 (L *ᵥ v)) := by
  rw [ha, hb]
  by_cases h : ev b0 (L *ᵥ v) = 0
  · simp [h]
  · field_simp

omit hca ha in
lemma neg_iff_transport (v : Vec n) : ev b v < 0 ↔ ev b0 (L *ᵥ v) < 0 := by
  rw [hb]; constructor
  · intro h; by_contra h'; push Not at h'; nlinarith
  · intro h; nlinarith

include hL

/-- A walk step transports along `L` (with positive rescalings of the line). -/
lemma walkStep_map {Γ Γ' : Fin n → Vec n} (h : WalkStep S a b Γ Γ') :
    WalkStep S0 a0 b0 (fun i => L *ᵥ Γ i) (fun i => L *ᵥ Γ' i) := by
  obtain ⟨i, hbi, hmin, rfl⟩ := h
  have hc : 0 < ca / cb := div_pos hca hcb
  refine ⟨i, (neg_iff_transport hcb hb _).1 hbi, fun j hj => ?_, ?_⟩
  · have := hmin j ((neg_iff_transport hcb hb _).2 hj)
    rw [exitParam_transport hca hcb ha hb, exitParam_transport hca hcb ha hb] at this
    exact le_of_mul_le_mul_left this hc
  · funext j; exact reflMat_mulVec_transport hL _ _

/-- A walk step from `L ∘ Γ` lifts to a walk step from `Γ`. -/
lemma walkStep_lift {Γ : Fin n → Vec n} {Γ'' : Fin n → Vec n}
    (h : WalkStep S0 a0 b0 (fun i => L *ᵥ Γ i) Γ'') :
    ∃ Γ', WalkStep S a b Γ Γ' ∧ (fun i => L *ᵥ Γ' i) = Γ'' := by
  obtain ⟨i, hbi, hmin, rfl⟩ := h
  have hc : 0 < ca / cb := div_pos hca hcb
  refine ⟨_, ⟨i, (neg_iff_transport hcb hb _).2 hbi, fun j hj => ?_, rfl⟩, ?_⟩
  · rw [exitParam_transport hca hcb ha hb, exitParam_transport hca hcb ha hb]
    exact mul_le_mul_of_nonneg_left (hmin j ((neg_iff_transport hcb hb _).1 hj)) hc.le
  · funext j; exact reflMat_mulVec_transport hL _ _

end Transport

variable {B : Mat n}

lemma ev_ellP_eq (sd : SpectralData B) (v : Vec n) : ev (ellP sd) v = -ev (pF sd) v := by
  simp only [pF, ev, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]

lemma posRoot_simple (i : Fin n) : PosRoot B (simple i) :=
  ⟨.simple i, fun j => by simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩

namespace DerivedModel

variable (D : DerivedModel B)

/-- `P_{S' ∪ {x₀}}` in terms of `P_{S'}`: it differs only in the sign of `[x₀]`. -/
lemma pset_flip' (hskew : IsSkew B) {S' : Set (ℤ × Fin n)} {x0 : ℤ × Fin n} (hx0 : x0 ∉ S')
    {w : Mat n} (hw : IsW (cartan B) w) (hP : WPos B w = D.PSet (insert x0 S')) (v : Vec n) :
    v ∈ D.PSet (insert x0 S') ↔ (v ∈ D.PSet S' ∧ v ≠ -D.cls (D.tobj x0)) ∨
      v = D.cls (D.tobj x0) := by
  have hpos : D.cls (D.tobj x0) ∈ D.PSet (insert x0 S') := Or.inl ⟨x0, Set.mem_insert _ _, rfl⟩
  constructor
  · intro hv
    by_cases hv0 : v = D.cls (D.tobj x0)
    · exact Or.inr hv0
    left
    refine ⟨?_, fun h => ?_⟩
    · rcases hv with ⟨x, hx, rfl⟩ | h | ⟨x, hx, rfl⟩
      · rcases hx with rfl | hx
        · exact absurd rfl hv0
        · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨x, fun h => hx (Set.mem_insert_of_mem _ h), rfl⟩)
    · subst h
      rw [← hP] at hv hpos
      exact wPos_not_neg hskew hw hv (by rwa [neg_neg])
  · rintro (⟨hv, hne⟩ | rfl)
    · rcases hv with ⟨x, hx, rfl⟩ | h | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, Set.mem_insert_of_mem _ hx, rfl⟩
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨x, fun hx' => ?_, rfl⟩)
        rcases hx' with rfl | hx'
        · exact hne rfl
        · exact hx hx'
    · exact hpos

/-- **The standard chamber**: `P_{x₁ ≤ 0} = Δ⁺` (modules are preprojective, regular or
preinjective). -/
theorem pset_standard [D.Extra] (hskew : IsSkew B) (hup : UpperLabelled B) :
    D.PSet {x | x.1 ≤ 0} = WPos B 1 := by
  have hS := isCartanLike_cartan hskew
  ext v
  simp only [WPos, Set.mem_setOf_eq, one_mulVec]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨hβ, R, hR, rfl, -, -⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨_, ⟨D.cls_tobj_isRealRoot hskew hup x, D.cls_mod_nonneg _ (D.tobj_isMod hx)⟩, rfl⟩
    · exact ⟨_, ⟨hβ, D.cls_mod_nonneg R hR⟩, rfl⟩
    · simp only [Set.mem_setOf_eq, not_le] at hx
      refine ⟨_, ⟨(D.cls_tobj_isRealRoot hskew hup x).neg hS, ?_⟩, rfl⟩
      rw [← D.cls_sh]; exact D.cls_mod_nonneg _ (D.sh_tobj_isMod (by omega))
  · rintro ⟨u, ⟨hr, hnn⟩, rfl⟩
    have hxor := (realRoot_nonneg_xor hskew hr).2
    rcases D.realRoot_cases hskew hup hr with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩
    · by_cases hx : x.1 ≤ 0
      · exact Or.inl ⟨x, hx, rfl⟩
      · exfalso; apply hxor; refine ⟨hnn, fun i => ?_⟩
        have := D.cls_mod_nonneg _ (D.sh_tobj_isMod (x := x) (by omega)) i
        rw [D.cls_sh] at this; simp at this; exact this
    · by_cases hx : x.1 ≤ 0
      · exfalso; apply hxor; refine ⟨hnn, fun i => ?_⟩
        have := D.cls_mod_nonneg _ (D.tobj_isMod hx) i
        simp; exact this
      · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
    · exact Or.inr (Or.inl ⟨hr, R, hR.1, rfl, hR.2.1, hR.2.2⟩)
    · exfalso; apply hxor; refine ⟨hnn, fun i => ?_⟩
      have := D.cls_mod_nonneg _ hR.1 i
      simp; exact this

/-- Level sets `{X ∈ T : u(X) < u*} ∪ J` with `J ⊆ {u = u*}`. -/
def IsLevel (sd : SpectralData B) (S' : Set (ℤ × Fin n)) : Prop :=
  ∃ ustar : ℝ, 0 < ustar ∧ ∃ J : Set (ℤ × Fin n), (∀ x ∈ J, D.uT sd x = ustar) ∧
    S' = D.SJ sd ustar J

/-- The walk state: `Γ` is the simple system (in some order) of the chamber `P_{S'}` of a level
set `S'`. -/
def WState (sd : SpectralData B) (Γ : Fin n → Vec n) (S' : Set (ℤ × Fin n)) : Prop :=
  D.IsLevel sd S' ∧ ∃ (w : Mat n) (τ : Equiv.Perm (Fin n)), IsW (cartan B) w ∧
    WPos B w = D.PSet S' ∧ ∀ i, Γ i = w *ᵥ simple (τ i)

section Main

variable (sd : SpectralData B) (hskew : IsSkew B) (hup : UpperLabelled B)
include hskew hup

lemma uT_strictMono {m m' : ℤ} (hm : m < m') (i : Fin n) : D.uT sd (m, i) < D.uT sd (m', i) := by
  refine lt_of_le_of_lt (D.uT_mono sd hskew hup (show m ≤ m' - 1 by omega) i) ?_
  have := D.uT_succ_gt sd hskew hup (m' - 1, i)
  simpa using this

lemma finite_uT_Icc {c d : ℝ} (hc : 0 < c) :
    {x : ℤ × Fin n | c ≤ D.uT sd x ∧ D.uT sd x ≤ d}.Finite := by
  obtain ⟨M0, hM0⟩ := D.exists_level_lt sd hskew hup hc
  obtain ⟨M1, hM1⟩ := D.exists_level_gt sd hskew hup d
  refine ((Set.finite_Icc (M0 + 1) M1).prod (Set.finite_univ (α := Fin n))).subset ?_
  rintro x ⟨h1, h2⟩
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
  constructor
  · by_contra h; push Not at h; have := hM0 x (by omega); linarith
  · by_contra h; push Not at h; have := hM1 x h.le; linarith

lemma exists_min_compl {S' : Set (ℤ × Fin n)} (h : D.IsLevel sd S') :
    ∃ y ∉ S', ∀ z ∉ S', D.uT sd y ≤ D.uT sd z := by
  classical
  obtain ⟨ustar, hus, J, hJ, rfl⟩ := h
  obtain ⟨M1, hM1⟩ := D.exists_level_gt sd hskew hup ustar
  have hout : ∀ z, ustar < D.uT sd z → z ∉ D.SJ sd ustar J := by
    rintro z hz (h | h)
    · simp only [Set.mem_setOf_eq] at h; linarith
    · rw [hJ z h] at hz; exact lt_irrefl _ hz
  have hout' : ∀ z, z ∉ D.SJ sd ustar J → ustar ≤ D.uT sd z := fun z hz => by
    by_contra h; push Not at h; exact hz (Or.inl h)
  set z0 : ℤ × Fin n := (M1, ⟨0, pos_of_spectralData sd⟩)
  have hz0 : z0 ∉ D.SJ sd ustar J := hout z0 (hM1 z0 le_rfl)
  have hF : {z | z ∉ D.SJ sd ustar J ∧ D.uT sd z ≤ D.uT sd z0}.Finite :=
    (D.finite_uT_Icc sd hskew hup hus (d := D.uT sd z0)).subset fun z hz => ⟨hout' z hz.1, hz.2⟩
  obtain ⟨y, hyF, hmin⟩ := hF.toFinset.exists_min_image (D.uT sd) ⟨z0, by simp [hz0]⟩
  rw [Set.Finite.mem_toFinset] at hyF
  refine ⟨y, hyF.1, fun z hz => ?_⟩
  by_cases hzz : D.uT sd z ≤ D.uT sd z0
  · exact hmin z (by rw [Set.Finite.mem_toFinset]; exact ⟨hz, hzz⟩)
  · push Not at hzz; linarith [hyF.2]

lemma exists_max_mem {S' : Set (ℤ × Fin n)} (h : D.IsLevel sd S') :
    ∃ y ∈ S', ∀ z ∈ S', D.uT sd z ≤ D.uT sd y := by
  classical
  obtain ⟨ustar, hus, J, hJ, rfl⟩ := h
  obtain ⟨M0, hM0⟩ := D.exists_level_lt sd hskew hup hus
  have hle : ∀ z ∈ D.SJ sd ustar J, D.uT sd z ≤ ustar := by
    rintro z (h | h)
    · exact (show D.uT sd z < ustar from h).le
    · exact (hJ z h).le
  set z0 : ℤ × Fin n := (M0, ⟨0, pos_of_spectralData sd⟩)
  have hz0 : z0 ∈ D.SJ sd ustar J := Or.inl (hM0 z0 le_rfl)
  have hF : {z | z ∈ D.SJ sd ustar J ∧ D.uT sd z0 ≤ D.uT sd z}.Finite :=
    (D.finite_uT_Icc sd hskew hup (D.uT_pos sd hskew hup z0) (d := ustar)).subset
      fun z hz => ⟨hz.2, hle z hz.1⟩
  obtain ⟨y, hyF, hmax⟩ := hF.toFinset.exists_max_image (D.uT sd) ⟨z0, by simp [hz0]⟩
  rw [Set.Finite.mem_toFinset] at hyF
  refine ⟨y, hyF.1, fun z hz => ?_⟩
  by_cases hzz : D.uT sd z0 ≤ D.uT sd z
  · exact hmax z (by rw [Set.Finite.mem_toFinset]; exact ⟨hz, hzz⟩)
  · push Not at hzz; linarith [hyF.2]

omit hskew hup in
lemma level_insert_min {S' : Set (ℤ × Fin n)} (h : D.IsLevel sd S') {y : ℤ × Fin n} (hy : y ∉ S')
    (hmin : ∀ z ∉ S', D.uT sd y ≤ D.uT sd z) : D.IsLevel sd (insert y S') := by
  obtain ⟨ustar, hus, J, hJ, rfl⟩ := h
  have hy' : ustar ≤ D.uT sd y := by by_contra hc; push Not at hc; exact hy (Or.inl hc)
  rcases eq_or_lt_of_le hy' with heq | hlt
  · refine ⟨ustar, hus, insert y J, fun x hx => ?_, ?_⟩
    · rcases hx with rfl | hx
      · exact heq.symm
      · exact hJ x hx
    · ext x; simp only [SJ, Set.mem_insert_iff, Set.mem_union, Set.mem_setOf_eq]; tauto
  · refine ⟨D.uT sd y, by linarith, {y}, by simp, ?_⟩
    ext x
    simp only [SJ, Set.mem_insert_iff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | h | h)
      · exact Or.inr rfl
      · exact Or.inl (by linarith)
      · exact Or.inl (by rw [hJ x h]; exact hlt)
    · rintro (h | rfl)
      · right
        by_contra hx
        exact absurd (hmin x hx) (not_le.2 h)
      · exact Or.inl rfl

lemma level_erase_max {S' : Set (ℤ × Fin n)} (h : D.IsLevel sd S') {y : ℤ × Fin n} (hy : y ∈ S')
    (hmax : ∀ z ∈ S', D.uT sd z ≤ D.uT sd y) : D.IsLevel sd (S' \ {y}) := by
  obtain ⟨ustar, hus, J, hJ, rfl⟩ := h
  by_cases hyJ : y ∈ J
  · refine ⟨ustar, hus, J \ {y}, fun x hx => hJ x hx.1, ?_⟩
    ext x
    simp only [SJ, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, hne⟩
    · rintro (h | ⟨h, hne⟩)
      · refine ⟨Or.inl h, fun hxy => ?_⟩
        subst hxy; rw [hJ x hyJ] at h; exact lt_irrefl _ h
      · exact ⟨Or.inr h, hne⟩
  · have hyu : D.uT sd y < ustar := by
      rcases hy with h | h
      · exact h
      · exact absurd h hyJ
    have hJe : ∀ x, x ∉ J := fun x hx => by
      have := hmax x (Or.inr hx); rw [hJ x hx] at this; linarith
    have hv : 0 < D.uT sd y := D.uT_pos sd hskew hup y
    refine ⟨D.uT sd y, hv, {z | D.uT sd z = D.uT sd y} \ {y}, fun x hx => hx.1, ?_⟩
    ext x
    simp only [SJ, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h, hne⟩
      · rcases lt_or_eq_of_le (hmax x (Or.inl h)) with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h', hne⟩
      · exact absurd h (hJe x)
    · rintro (h | ⟨h, hne⟩)
      · exact ⟨Or.inl (by linarith), fun hxy => by subst hxy; exact lt_irrefl _ h⟩
      · exact ⟨Or.inl (by rw [h]; exact hyu), hne⟩

end Main

section Walk

variable (sd : SpectralData B) (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
  (hwild : IsWild B)
include hskew hup hconn hwild

/-- Level sets are `T_{≥Σ}` for sections, so their chambers are slice chambers. -/
theorem level_slice [D.Extra] {S' : Set (ℤ × Fin n)} (h : D.IsLevel sd S') :
    ∃ (w : Mat n) (σ : Equiv.Perm (Fin n)), IsSliceChamber B w σ ∧ WPos B w = D.PSet S' := by
  obtain ⟨ustar, hus, J, hJ, rfl⟩ := h
  have hsucc : ∀ x y, TArrow B x y → x ∈ D.SJ sd ustar J → y ∈ D.SJ sd ustar J := by
    intro x y hxy hx
    have hne : x ≠ y := by
      rintro rfl
      rcases TArrow.lex hskew hup hxy with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
    have hlt := D.theoremM sd hskew hup hconn hwild x y hne (D.arrow_hom x y hxy)
    left
    show D.uT sd y < ustar
    rcases hx with hx | hx
    · exact lt_trans hlt hx
    · rw [← hJ x hx]; exact hlt
  have hdown : ∀ x ∈ D.SJ sd ustar J, ∀ m ≤ x.1, (m, x.2) ∈ D.SJ sd ustar J := by
    intro x hx m hm
    rcases hx with hx | hx
    · exact Or.inl (lt_of_le_of_lt (D.uT_mono sd hskew hup hm x.2) hx)
    · rcases eq_or_lt_of_le hm with rfl | hlt
      · exact Or.inr hx
      · left
        show D.uT sd (m, x.2) < ustar
        rw [← hJ x hx]; exact D.uT_strictMono sd hskew hup hlt x.2
  have hbdd : ∀ i, ∃ M, ∀ m, (m, i) ∈ D.SJ sd ustar J → m ≤ M := by
    intro i
    obtain ⟨M1, hM1⟩ := D.exists_level_gt sd hskew hup ustar
    refine ⟨M1, fun m hm => ?_⟩
    by_contra hc; push Not at hc
    have := hM1 (m, i) hc.le
    rcases hm with hm | hm
    · simp only [Set.mem_setOf_eq] at hm; linarith
    · rw [hJ _ hm] at this; exact lt_irrefl _ this
  have hne : ∀ i, ∃ m, (m, i) ∈ D.SJ sd ustar J := by
    intro i
    obtain ⟨M0, hM0⟩ := D.exists_level_lt sd hskew hup hus
    exact ⟨M0, Or.inl (hM0 (M0, i) le_rfl)⟩
  obtain ⟨k, hk, htail⟩ := exists_section_of_tail _ hsucc hdown hbdd hne
  obtain ⟨w, σ, hsl, hP⟩ := D.slice_pset hk
  refine ⟨w, σ, hsl, ?_⟩
  rw [hP]; congr 1; ext x; exact (htail x).symm

/-- A walk state is a slice chamber: in a suitable order its Euler Gram matrix is upper
unitriangular with nonpositive entries above the diagonal, and its quiver is mutation equivalent
to `B`. -/
theorem wstate_slice [D.Extra] {Γ : Fin n → Vec n} {S' : Set (ℤ × Fin n)} (h : D.WState sd Γ S') :
    ∃ (w : Mat n) (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin n)), IsSliceChamber B w σ ∧
      ∀ a, Γ (π a) = w *ᵥ simple (σ a) := by
  obtain ⟨hlev, w, τ, hw, hP, hΓ⟩ := h
  obtain ⟨w', σ', hsl, hP'⟩ := D.level_slice sd hskew hup hconn hwild hlev
  obtain ⟨ρ, hρ⟩ := exists_perm_of_simple hskew hsl.1
    (simple_system_unique hskew hsl.1 hw (hP'.trans hP.symm))
  refine ⟨w', σ', σ'.trans (ρ.trans τ.symm), hsl, fun a => ?_⟩
  simp only [Equiv.trans_apply]
  rw [hΓ, Equiv.apply_symm_apply, hρ]

/-- **Walking towards larger `u`**: one step adds an object of smallest `u` outside `S'`. -/
theorem walk_inc_step [D.Extra] (i0 : Fin n) {Γ Γ' : Fin n → Vec n} {S' : Set (ℤ × Fin n)}
    (hst : D.WState sd Γ S') (hstep : WalkStep (cartan B) (ellP sd) (qF sd) Γ Γ') :
    ∃ y ∉ S', (∀ z ∉ S', D.uT sd y ≤ D.uT sd z) ∧ D.WState sd Γ' (insert y S') := by
  have hS := isCartanLike_cartan hskew
  obtain ⟨hlev, w, τ, hw, hP, hΓ⟩ := hst
  obtain ⟨i, hbi, hmin, rfl⟩ := hstep
  have hmem : ∀ j, Γ j ∈ D.PSet S' := fun j => by
    rw [← hP, hΓ j]; exact ⟨simple (τ j), posRoot_simple (τ j), rfl⟩
  have hpar : ∀ z, ev (ellP sd) (-D.cls (D.tobj z)) / -ev (qF sd) (-D.cls (D.tobj z)) =
      D.uT sd z := by
    intro z; rw [ev_neg, ev_neg, ev_ellP_eq sd, neg_neg, neg_neg]; rfl
  -- the crossed wall is `-[y]` with `y ∉ S'`
  obtain ⟨y, hyS, hyi⟩ : ∃ y ∉ S', Γ i = -D.cls (D.tobj y) := by
    rcases hmem i with ⟨x, -, hxe⟩ | ⟨-, R, hR, hRe, h1, h2⟩ | ⟨y, hy, hye⟩
    · exfalso; rw [hxe] at hbi; exact absurd hbi (not_lt.2 (D.qv_tobj_pos sd hskew hup x).le)
    · exfalso; rw [← hRe] at hbi
      linarith [(D.perron_regular hskew hup hconn hwild sd i0 ⟨hR, h1, h2⟩).2]
    · exact ⟨y, hy, hye⟩
  -- an object of smallest `u` outside `S'` gives a wall `-[y*]`
  obtain ⟨ym, hymS, hymin⟩ := D.exists_min_compl sd hskew hup hlev
  obtain ⟨w2, σ2, hsl2, hP2⟩ := D.level_slice sd hskew hup hconn hwild
    (D.level_insert_min sd hlev hymS hymin)
  have hflip : ∀ v, v ∈ WPos B w2 ↔ (v ∈ WPos B w ∧ v ≠ -D.cls (D.tobj ym)) ∨
      v = -(-D.cls (D.tobj ym)) := by
    intro v; rw [hP2, hP, neg_neg]; exact D.pset_flip' hskew hymS hsl2.1 hP2 v
  obtain ⟨k, hk⟩ := simple_of_flip hskew hw hsl2.1
    (by rw [hP]; exact Or.inr (Or.inr ⟨ym, hymS, rfl⟩)) hflip
  have hj : Γ (τ.symm k) = -D.cls (D.tobj ym) := by rw [hΓ, Equiv.apply_symm_apply, hk]
  have hbj : ev (qF sd) (Γ (τ.symm k)) < 0 := by
    have hq : 0 < ev (qF sd) (D.cls (D.tobj ym)) := D.qv_tobj_pos sd hskew hup ym
    rw [hj, ev_neg]; linarith
  have hle := hmin _ hbj
  rw [hyi, hj, hpar, hpar] at hle
  have hymin' : ∀ z ∉ S', D.uT sd y ≤ D.uT sd z := fun z hz => le_trans hle (hymin z hz)
  refine ⟨y, hyS, hymin', ?_⟩
  -- the new chamber
  have hlev' := D.level_insert_min sd hlev hyS hymin'
  obtain ⟨w3, σ3, hsl3, hP3⟩ := D.level_slice sd hskew hup hconn hwild hlev'
  obtain ⟨N, -, hNw, hwN⟩ := hw.exists_inv hS
  refine ⟨hlev', w * reflMat (cartan B) (simple (τ i)), τ, hw.comp (isW_simple (τ i)), ?_,
    fun j => ?_⟩
  · ext v
    rw [wPos_mul_simple hskew hw (τ i) v, ← hΓ i, hyi, hP, D.pset_flip' hskew hyS hsl3.1 hP3 v,
      neg_neg]
  · show reflMat (cartan B) (Γ i) *ᵥ Γ j = _
    rw [hΓ i, hΓ j, reflMat_mulVec_conj hS hw hNw hwN, mulVec_mulVec, Matrix.mul_assoc _ N w, hNw,
      Matrix.mul_one]

/-- **Walking towards smaller `u`**: one step removes an object of largest `u` in `S'`. -/
theorem walk_dec_step [D.Extra] (i0 : Fin n) {Γ Γ' : Fin n → Vec n} {S' : Set (ℤ × Fin n)}
    (hst : D.WState sd Γ S') (hstep : WalkStep (cartan B) (qF sd) (ellP sd) Γ Γ') :
    ∃ y ∈ S', (∀ z ∈ S', D.uT sd z ≤ D.uT sd y) ∧ D.WState sd Γ' (S' \ {y}) := by
  have hS := isCartanLike_cartan hskew
  obtain ⟨hlev, w, τ, hw, hP, hΓ⟩ := hst
  obtain ⟨i, hbi, hmax, rfl⟩ := hstep
  have hmem : ∀ j, Γ j ∈ D.PSet S' := fun j => by
    rw [← hP, hΓ j]; exact ⟨simple (τ j), posRoot_simple (τ j), rfl⟩
  have hpar : ∀ z, ev (qF sd) (D.cls (D.tobj z)) / -ev (ellP sd) (D.cls (D.tobj z)) =
      (D.uT sd z)⁻¹ := by
    intro z; rw [ev_ellP_eq sd, neg_neg]
    simp only [uT, pv, qv, inv_div]
  have hins : ∀ y ∈ S', insert y (S' \ {y}) = S' := fun y hy => by
    rw [Set.insert_diff_singleton, Set.insert_eq_of_mem hy]
  have hnot : ∀ y, y ∉ S' \ {y} := fun y h => h.2 rfl
  -- the crossed wall is `[y]` with `y ∈ S'`
  obtain ⟨y, hyS, hyi⟩ : ∃ y ∈ S', Γ i = D.cls (D.tobj y) := by
    rcases hmem i with ⟨x, hx, hxe⟩ | ⟨-, R, hR, hRe, h1, h2⟩ | ⟨y, -, hye⟩
    · exact ⟨x, hx, hxe⟩
    · exfalso; rw [← hRe, ev_ellP_eq sd] at hbi
      linarith [(D.perron_regular hskew hup hconn hwild sd i0 ⟨hR, h1, h2⟩).1]
    · exfalso; rw [hye, ev_neg, ev_ellP_eq sd, neg_neg] at hbi
      exact absurd hbi (not_lt.2 (D.pv_tobj_pos sd hskew hup y).le)
  -- an object of largest `u` in `S'` gives a wall `[y*]`
  obtain ⟨ym, hymS, hymax⟩ := D.exists_max_mem sd hskew hup hlev
  obtain ⟨w2, σ2, hsl2, hP2⟩ := D.level_slice sd hskew hup hconn hwild
    (D.level_erase_max sd hskew hup hlev hymS hymax)
  have hflip : ∀ v, v ∈ WPos B w2 ↔ (v ∈ WPos B w ∧ v ≠ D.cls (D.tobj ym)) ∨
      v = -D.cls (D.tobj ym) := by
    intro v; rw [hP2, hP]
    have := D.pset_flip hskew (hnot ym) hsl2.1 hP2 v
    rwa [hins ym hymS] at this
  obtain ⟨k, hk⟩ := simple_of_flip hskew hw hsl2.1
    (by rw [hP]; exact Or.inl ⟨ym, hymS, rfl⟩) hflip
  have hj : Γ (τ.symm k) = D.cls (D.tobj ym) := by rw [hΓ, Equiv.apply_symm_apply, hk]
  have hbj : ev (ellP sd) (Γ (τ.symm k)) < 0 := by
    have hp : 0 < ev (pF sd) (D.cls (D.tobj ym)) := D.pv_tobj_pos sd hskew hup ym
    rw [hj, ev_ellP_eq sd]; linarith
  have hle := hmax _ hbj
  rw [hyi, hj, hpar, hpar] at hle
  have hymax' : ∀ z ∈ S', D.uT sd z ≤ D.uT sd y := by
    have h1 := D.uT_pos sd hskew hup y
    have h2 := D.uT_pos sd hskew hup ym
    have : D.uT sd ym ≤ D.uT sd y := (inv_le_inv₀ h1 h2).1 hle
    exact fun z hz => le_trans (hymax z hz) this
  refine ⟨y, hyS, hymax', ?_⟩
  -- the new chamber
  have hlev' := D.level_erase_max sd hskew hup hlev hyS hymax'
  obtain ⟨w3, σ3, hsl3, hP3⟩ := D.level_slice sd hskew hup hconn hwild hlev'
  obtain ⟨N, -, hNw, hwN⟩ := hw.exists_inv hS
  refine ⟨hlev', w * reflMat (cartan B) (simple (τ i)), τ, hw.comp (isW_simple (τ i)), ?_,
    fun j => ?_⟩
  · ext v
    rw [wPos_mul_simple hskew hw (τ i) v, ← hΓ i, hyi, D.pset_flip hskew (hnot y) hsl3.1 hP3 v,
      hins y hyS, hP]
  · show reflMat (cartan B) (Γ i) *ᵥ Γ j = _
    rw [hΓ i, hΓ j, reflMat_mulVec_conj hS hw hNw hwN, mulVec_mulVec, Matrix.mul_assoc _ N w, hNw,
      Matrix.mul_one]

/-- In a walk state, the axis leaves the chamber towards larger `u` through some wall. -/
lemma wstate_exit_inc [D.Extra] {Γ : Fin n → Vec n} {S' : Set (ℤ × Fin n)} (hst : D.WState sd Γ S') :
    ∃ j, ev (qF sd) (Γ j) < 0 := by
  obtain ⟨hlev, w, τ, hw, hP, hΓ⟩ := hst
  obtain ⟨ym, hymS, hymin⟩ := D.exists_min_compl sd hskew hup hlev
  obtain ⟨w2, σ2, hsl2, hP2⟩ := D.level_slice sd hskew hup hconn hwild
    (D.level_insert_min sd hlev hymS hymin)
  have hflip : ∀ v, v ∈ WPos B w2 ↔ (v ∈ WPos B w ∧ v ≠ -D.cls (D.tobj ym)) ∨
      v = -(-D.cls (D.tobj ym)) := by
    intro v; rw [hP2, hP, neg_neg]; exact D.pset_flip' hskew hymS hsl2.1 hP2 v
  obtain ⟨k, hk⟩ := simple_of_flip hskew hw hsl2.1
    (by rw [hP]; exact Or.inr (Or.inr ⟨ym, hymS, rfl⟩)) hflip
  have hq : 0 < ev (qF sd) (D.cls (D.tobj ym)) := D.qv_tobj_pos sd hskew hup ym
  exact ⟨τ.symm k, by rw [hΓ, Equiv.apply_symm_apply, ← hk, ev_neg]; linarith⟩

/-- In a walk state, the axis leaves the chamber towards smaller `u` through some wall. -/
lemma wstate_exit_dec [D.Extra] {Γ : Fin n → Vec n} {S' : Set (ℤ × Fin n)} (hst : D.WState sd Γ S') :
    ∃ j, ev (ellP sd) (Γ j) < 0 := by
  obtain ⟨hlev, w, τ, hw, hP, hΓ⟩ := hst
  obtain ⟨ym, hymS, hymax⟩ := D.exists_max_mem sd hskew hup hlev
  obtain ⟨w2, σ2, hsl2, hP2⟩ := D.level_slice sd hskew hup hconn hwild
    (D.level_erase_max sd hskew hup hlev hymS hymax)
  have hflip : ∀ v, v ∈ WPos B w2 ↔ (v ∈ WPos B w ∧ v ≠ D.cls (D.tobj ym)) ∨
      v = -D.cls (D.tobj ym) := by
    intro v; rw [hP2, hP]
    have := D.pset_flip hskew (fun h : ym ∈ S' \ {ym} => h.2 rfl) hsl2.1 hP2 v
    rwa [Set.insert_diff_singleton, Set.insert_eq_of_mem hymS] at this
  obtain ⟨k, hk⟩ := simple_of_flip hskew hw hsl2.1
    (by rw [hP]; exact Or.inl ⟨ym, hymS, rfl⟩) hflip
  have hp : 0 < ev (pF sd) (D.cls (D.tobj ym)) := D.pv_tobj_pos sd hskew hup ym
  exact ⟨τ.symm k, by rw [hΓ, Equiv.apply_symm_apply, ← hk, ev_ellP_eq]; linarith⟩

/-- States reachable by the walk towards larger `u` are walk states. -/
theorem walk_inc_reach [D.Extra] (i0 : Fin n) {Γ0 Γ : Fin n → Vec n} {S0 : Set (ℤ × Fin n)}
    (h0 : D.WState sd Γ0 S0)
    (h : Relation.ReflTransGen (WalkStep (cartan B) (ellP sd) (qF sd)) Γ0 Γ) :
    ∃ S', D.WState sd Γ S' := by
  induction h with
  | refl => exact ⟨S0, h0⟩
  | tail _ hstep ih =>
    obtain ⟨S', hS'⟩ := ih
    obtain ⟨y, -, -, hst⟩ := D.walk_inc_step sd hskew hup hconn hwild i0 hS' hstep
    exact ⟨_, hst⟩

/-- States reachable by the walk towards smaller `u` are walk states. -/
theorem walk_dec_reach [D.Extra] (i0 : Fin n) {Γ0 Γ : Fin n → Vec n} {S0 : Set (ℤ × Fin n)}
    (h0 : D.WState sd Γ0 S0)
    (h : Relation.ReflTransGen (WalkStep (cartan B) (qF sd) (ellP sd)) Γ0 Γ) :
    ∃ S', D.WState sd Γ S' := by
  induction h with
  | refl => exact ⟨S0, h0⟩
  | tail _ hstep ih =>
    obtain ⟨S', hS'⟩ := ih
    obtain ⟨y, -, -, hst⟩ := D.walk_dec_step sd hskew hup hconn hwild i0 hS' hstep
    exact ⟨_, hst⟩

/-- **The walk towards larger `u` reaches the axis chamber at `u₁ ≥ u₀`** after `N` steps, `N` the
number of objects of `T` with `u₀ ≤ u < u₁`, whatever the choices at coinciding walls. -/
theorem walk_inc_reaches [D.Extra] (i0 : Fin n) {u0 u1 : ℝ} (hu0 : 0 < u0) (hu01 : u0 ≤ u1)
    {Γ0 : Fin n → Vec n} (h0 : D.WState sd Γ0 {x | D.uT sd x < u0}) :
    ∃ N : ℕ, ∀ walk : ℕ → (Fin n → Vec n), walk 0 = Γ0 →
      (∀ k < N, WalkStep (cartan B) (ellP sd) (qF sd) (walk k) (walk (k + 1))) →
      D.WState sd (walk N) {x | D.uT sd x < u1} := by
  set F := {x : ℤ × Fin n | u0 ≤ D.uT sd x ∧ D.uT sd x < u1}
  have hF : F.Finite := (D.finite_uT_Icc sd hskew hup hu0 (d := u1)).subset fun x hx => ⟨hx.1, hx.2.le⟩
  refine ⟨F.ncard, fun walk hw0 hwalk => ?_⟩
  have key : ∀ k, k ≤ F.ncard → ∃ S', D.WState sd (walk k) S' ∧
      {x | D.uT sd x < u0} ⊆ S' ∧ S' ⊆ {x | D.uT sd x < u1} ∧
      ({x | D.uT sd x < u1} \ S').ncard + k = F.ncard := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨_, hw0 ▸ h0, subset_rfl, fun x hx => lt_of_lt_of_le hx hu01, ?_⟩
      rw [Nat.add_zero]; congr 1; ext x
      simp only [F, Set.mem_diff, Set.mem_setOf_eq, not_lt]; tauto
    | succ k ih =>
      intro hk
      obtain ⟨S', hst, hsub0, hsub1, hcard⟩ := ih (by omega)
      obtain ⟨y, hyS, hymin, hst'⟩ := D.walk_inc_step sd hskew hup hconn hwild i0 hst
        (hwalk k (by omega))
      have hfin : ({x | D.uT sd x < u1} \ S').Finite :=
        hF.subset fun x hx => ⟨by by_contra h; push Not at h; exact hx.2 (hsub0 h), hx.1⟩
      have hne : ({x | D.uT sd x < u1} \ S').ncard ≠ 0 := by omega
      obtain ⟨z, hz1, hzS⟩ := Set.nonempty_of_ncard_ne_zero hne
      have hy1 : D.uT sd y < u1 := lt_of_le_of_lt (hymin z hzS) hz1
      have hdiff : {x | D.uT sd x < u1} \ insert y S' = ({x | D.uT sd x < u1} \ S') \ {y} := by
        ext x; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hcard' := Set.ncard_diff_singleton_of_mem (show y ∈ {x | D.uT sd x < u1} \ S' from
        ⟨hy1, hyS⟩)
      refine ⟨_, hst', fun x hx => Set.mem_insert_of_mem _ (hsub0 hx), ?_, ?_⟩
      · rintro x (rfl | hx)
        · exact hy1
        · exact hsub1 hx
      · rw [hdiff, hcard']; omega
  obtain ⟨S', hst, hsub0, hsub1, hcard⟩ := key _ le_rfl
  have hfin : ({x | D.uT sd x < u1} \ S').Finite :=
    hF.subset fun x hx => ⟨by by_contra h; push Not at h; exact hx.2 (hsub0 h), hx.1⟩
  have h0' : {x | D.uT sd x < u1} \ S' = ∅ := (Set.ncard_eq_zero hfin).1 (by omega)
  have : S' = {x | D.uT sd x < u1} := subset_antisymm hsub1 (Set.diff_eq_empty.1 h0')
  rwa [this] at hst

/-- **The walk towards smaller `u` reaches the axis chamber at `u₁ ≤ u₀`** after `N` steps, `N` the
number of objects of `T` with `u₁ ≤ u < u₀`. -/
theorem walk_dec_reaches [D.Extra] (i0 : Fin n) {u0 u1 : ℝ} (hu1 : 0 < u1) (hu10 : u1 ≤ u0)
    {Γ0 : Fin n → Vec n} (h0 : D.WState sd Γ0 {x | D.uT sd x < u0}) :
    ∃ N : ℕ, ∀ walk : ℕ → (Fin n → Vec n), walk 0 = Γ0 →
      (∀ k < N, WalkStep (cartan B) (qF sd) (ellP sd) (walk k) (walk (k + 1))) →
      D.WState sd (walk N) {x | D.uT sd x < u1} := by
  set F := {x : ℤ × Fin n | u1 ≤ D.uT sd x ∧ D.uT sd x < u0}
  have hF : F.Finite := (D.finite_uT_Icc sd hskew hup hu1 (d := u0)).subset fun x hx => ⟨hx.1, hx.2.le⟩
  refine ⟨F.ncard, fun walk hw0 hwalk => ?_⟩
  have key : ∀ k, k ≤ F.ncard → ∃ S', D.WState sd (walk k) S' ∧
      {x | D.uT sd x < u1} ⊆ S' ∧ S' ⊆ {x | D.uT sd x < u0} ∧
      (S' \ {x | D.uT sd x < u1}).ncard + k = F.ncard := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨_, hw0 ▸ h0, fun x hx => lt_of_lt_of_le hx hu10, subset_rfl, ?_⟩
      rw [Nat.add_zero]; congr 1; ext x
      simp only [F, Set.mem_diff, Set.mem_setOf_eq, not_lt]; tauto
    | succ k ih =>
      intro hk
      obtain ⟨S', hst, hsub1, hsub0, hcard⟩ := ih (by omega)
      obtain ⟨y, hyS, hymax, hst'⟩ := D.walk_dec_step sd hskew hup hconn hwild i0 hst
        (hwalk k (by omega))
      have hfin : (S' \ {x | D.uT sd x < u1}).Finite :=
        hF.subset fun x hx => ⟨by by_contra h; push Not at h; exact hx.2 h, hsub0 hx.1⟩
      have hne : (S' \ {x | D.uT sd x < u1}).ncard ≠ 0 := by omega
      obtain ⟨z, hzS, hz1⟩ := Set.nonempty_of_ncard_ne_zero hne
      have hy1 : ¬ D.uT sd y < u1 := fun h => hz1 (lt_of_le_of_lt (hymax z hzS) h)
      have hdiff : (S' \ {y}) \ {x | D.uT sd x < u1} = (S' \ {x | D.uT sd x < u1}) \ {y} := by
        ext x; simp only [Set.mem_diff, Set.mem_singleton_iff]; tauto
      have hcard' := Set.ncard_diff_singleton_of_mem (show y ∈ S' \ {x | D.uT sd x < u1} from
        ⟨hyS, hy1⟩)
      refine ⟨_, hst', fun x hx => ⟨hsub1 hx, fun hxy => hy1 (hxy ▸ hx)⟩,
        fun x hx => hsub0 hx.1, ?_⟩
      rw [hdiff, hcard']; omega
  obtain ⟨S', hst, hsub1, hsub0, hcard⟩ := key _ le_rfl
  have hfin : (S' \ {x | D.uT sd x < u1}).Finite :=
    hF.subset fun x hx => ⟨by by_contra h; push Not at h; exact hx.2 h, hsub0 hx.1⟩
  have h0' : S' \ {x | D.uT sd x < u1} = ∅ := (Set.ncard_eq_zero hfin).1 (by omega)
  have : S' = {x | D.uT sd x < u1} := subset_antisymm (Set.diff_eq_empty.1 h0') hsub1
  rwa [this] at hst

omit hconn hwild in
/-- In the standard chamber the walk state is the standard basis, up to order. -/
theorem wstate_standard [D.Extra] {Γ : Fin n → Vec n} (h : D.WState sd Γ {x | x.1 ≤ 0}) :
    ∃ π : Equiv.Perm (Fin n), ∀ a, Γ (π a) = simple a := by
  obtain ⟨-, w, τ, hw, hP, hΓ⟩ := h
  rw [D.pset_standard hskew hup] at hP
  obtain ⟨ρ, hρ⟩ := exists_perm_of_simple hskew hw (simple_system_unique hskew hw IsW.one hP)
  refine ⟨(τ.trans ρ).symm, fun a => ?_⟩
  rw [hΓ, hρ, one_mulVec]
  simp

end Walk

end DerivedModel

end QuiverMutation

import QuiverMutation.Slices

/-!
# Corollary `intermediate`: chambers between coinciding walls (writeup §5.4)

Let `X_1, …, X_k` be the objects of `T` with `u(X_j) = u*`, and choose `ρ^{-2}u* < u₋ < u*` with no
object of `T` having `u` in `[u₋, u*)`.
* (a) For `i ≠ j`, `Hom^•(X_i, X_j) = 0`; in particular `([X_i], [X_j]) = 0`.
* (b) For every set `J` of such objects, `{X : u(X) < u₋} ∪ J = T_{≥Σ_J}` for a section `Σ_J`, so its
  positive system is that of a slice chamber.
* (c) If two positive systems `wΔ⁺`, `w'Δ⁺` differ only in the sign of `β`, then `β` is a simple
  root of `wΔ⁺`, and crossing it (`w ↦ w s_i`) flips exactly `β`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B : Mat n}

/-! ### (c) Flipping one root -/

/-- `w s_i Δ⁺ = (wΔ⁺ \ {w e_i}) ∪ {-w e_i}`. -/
lemma wPos_mul_simple (hB : IsSkew B) {w : Mat n} (hw : IsW (cartan B) w) (i : Fin n) (v : Vec n) :
    v ∈ WPos B (w * reflMat (cartan B) (simple i)) ↔
      (v ∈ WPos B w ∧ v ≠ w *ᵥ simple i) ∨ v = -(w *ᵥ simple i) := by
  have hS := isCartanLike_cartan hB
  set s := reflMat (cartan B) (simple i)
  have hss : ∀ x, s *ᵥ (s *ᵥ x) = x := reflSimple_reflSimple hS i
  have hsei : s *ᵥ simple i = -simple i := by
    rw [reflMat_mulVec, bil_simple_simple hS]; ext; simp; ring
  have hei : PosRoot B (simple i) := ⟨.simple i, fun j => by
    simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩
  obtain ⟨N, -, hNw, hwN⟩ := hw.exists_inv hS
  have hwinj : ∀ x y, w *ᵥ x = w *ᵥ y → x = y := fun x y h => by
    have := congrArg (N *ᵥ ·) h; simpa [mulVec_mulVec, hNw] using this
  constructor
  · rintro ⟨x, ⟨hxr, hxn⟩, rfl⟩
    rw [← mulVec_mulVec]
    by_cases hx : x = simple i
    · subst hx; right; rw [hsei, mulVec_neg]
    · left
      refine ⟨⟨s *ᵥ x, ⟨hxr.reflect i, reflSimple_nonneg_of_ne hB hxr hxn hx⟩, rfl⟩, fun h => ?_⟩
      have := hwinj _ _ h
      apply hx
      have := congrArg (s *ᵥ ·) this; simp only [hss] at this
      rw [this, hsei] at hxn; have := hxn i; simp [simple] at this
  · rintro (⟨⟨x, ⟨hxr, hxn⟩, rfl⟩, hne⟩ | rfl)
    · have hxi : x ≠ simple i := fun h => hne (by rw [h])
      refine ⟨s *ᵥ x, ⟨hxr.reflect i, reflSimple_nonneg_of_ne hB hxr hxn hxi⟩, ?_⟩
      rw [← mulVec_mulVec, hss]
    · exact ⟨simple i, hei, by rw [← mulVec_mulVec, hsei, mulVec_neg]⟩

/-- **(c)**: if `w'Δ⁺ = (wΔ⁺ \ {β}) ∪ {-β}`, then `β` is a simple root `w e_i` of `wΔ⁺`. -/
lemma simple_of_flip (hB : IsSkew B) {w w' : Mat n} (hw : IsW (cartan B) w)
    (hw' : IsW (cartan B) w') {β : Vec n} (hβ : β ∈ WPos B w)
    (hflip : ∀ v, v ∈ WPos B w' ↔ (v ∈ WPos B w ∧ v ≠ β) ∨ v = -β) :
    ∃ i, β = w *ᵥ simple i := by
  have hS := isCartanLike_cartan hB
  obtain ⟨α, ⟨hαr, hαn⟩, rfl⟩ := hβ
  by_contra hcon
  push Not at hcon
  obtain ⟨N', hN', hN'w', hw'N'⟩ := hw'.exists_inv hS
  -- every `w e_i` lies in `w'Δ⁺`, so `N' w` maps simple roots to positive roots
  have hsimp : ∀ i, PosRoot B ((N' * w) *ᵥ simple i) := by
    intro i
    have hmem : w *ᵥ simple i ∈ WPos B w' := (hflip _).2 (Or.inl ⟨⟨simple i, ⟨.simple i, fun j => by
      simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩, rfl⟩, fun h => hcon i h.symm⟩)
    obtain ⟨y, hy, hyeq⟩ := hmem
    rw [← mulVec_mulVec, hyeq, mulVec_mulVec, hN'w', one_mulVec]; exact hy
  -- hence it maps `α` to a positive root, i.e. `w α ∈ w'Δ⁺`
  have hpos : PosRoot B ((N' * w) *ᵥ α) := by
    refine ⟨(hN'.comp hw).isRealRoot hαr, fun j => ?_⟩
    rw [mulVec_eq_sum_simple]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hαn i) ((hsimp i).2 j)
  have hmem : w *ᵥ α ∈ WPos B w' := ⟨(N' * w) *ᵥ α, hpos, by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hw'N', Matrix.one_mul]⟩
  rcases (hflip _).1 hmem with ⟨-, h⟩ | h
  · exact h rfl
  · have h0 : w *ᵥ α = 0 := by
      have : (2 : ℤ) • (w *ᵥ α) = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
      ext j; have := congrFun this j; simp at this; exact this
    have := (hw.isRealRoot hαr).bil_self hS
    rw [h0] at this; simp [bil] at this

/-- Reflections in orthogonal vectors commute. -/
lemma reflMat_comm_of_bil_zero {S : Mat n} (hS : IsCartanLike S) {a b : Vec n}
    (h : bil S a b = 0) : reflMat S a * reflMat S b = reflMat S b * reflMat S a := by
  have h' : bil S b a = 0 := by rw [bil_comm hS]; exact h
  rw [ext_iff_mulVec]; intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, reflMat_mulVec S b,
    reflMat_mulVec S a]
  simp only [bil] at h h' ⊢
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, h, h',
    mul_zero, sub_zero]
  abel

/-- A positive system contains no pair `v, -v`. -/
lemma wPos_not_neg (hB : IsSkew B) {w : Mat n} (hw : IsW (cartan B) w) {v : Vec n}
    (hv : v ∈ WPos B w) (hv' : -v ∈ WPos B w) : False := by
  have hS := isCartanLike_cartan hB
  obtain ⟨N, -, hNw, -⟩ := hw.exists_inv hS
  obtain ⟨x, ⟨hxr, hxn⟩, rfl⟩ := hv
  obtain ⟨y, ⟨-, hyn⟩, hy⟩ := hv'
  have : y = -x := by
    have := congrArg (N *ᵥ ·) hy
    simp only [mulVec_neg, mulVec_mulVec, hNw, one_mulVec] at this; exact this.symm
  subst this
  have h0 : x = 0 := by ext j; have := hxn j; have := hyn j; simp at *; omega
  have := hxr.bil_self hS
  rw [h0] at this; simp [bil] at this

namespace DerivedModel

variable (D : DerivedModel B)

/-! ### The Euler form on `T` -/

/-- **Euler form on `T`**: `χ₀([X], [Y]) = dim Hom(X, Y) - dim Hom(X, Y[1])` for `X, Y ∈ T`. -/
lemma euler_T [D.Extra] (x y : ℤ × Fin n) :
    bil (companion B) (D.cls (D.tobj x)) (D.cls (D.tobj y)) =
      (D.hom (D.tobj x) (D.tobj y) : ℤ) - D.hom (D.tobj x) (D.sh (D.tobj y)) := by
  have hsh2 : ∀ Z : D.Obj, (D.sh ^ (2 : ℤ)) Z = D.sh (D.sh Z) := fun Z => by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, pow_two, Equiv.Perm.mul_apply]
  have hshm1 : ∀ Z : D.Obj, (D.sh ^ (-1 : ℤ)) (D.sh Z) = Z := fun Z => by
    rw [_root_.zpow_neg, zpow_one, perm_inv_apply]
  rcases le_or_gt x.1 0 with hx | hx <;> rcases le_or_gt y.1 0 with hy | hy
  · exact D.euler _ _ (D.tobj_isMod hx) (D.tobj_isMod hy)
  · -- `X` a module, `Y = N[-1]`
    have he := D.euler _ _ (D.tobj_isMod hx) (D.sh_tobj_isMod (x := y) (by omega))
    have h1 : D.hom (D.tobj x) (D.tobj y) = 0 := by
      rw [← hshm1 (D.tobj y)]
      exact D.hom_vanish (D.tobj_isMod hx) (D.sh_tobj_isMod (x := y) (by omega)) (by norm_num)
        (by norm_num)
    have h2 : D.hom (D.tobj x) (D.sh (D.sh (D.tobj y))) = 0 := by
      rw [← hsh2]; exact D.T_degrees x y 2 (by norm_num) (by norm_num)
    rw [D.cls_sh, bil, mulVec_neg, dotProduct_neg, ← bil, h2] at he
    rw [h1]; push_cast at he ⊢; linarith
  · -- `X = M[-1]`, `Y` a module
    have he := D.euler _ _ (D.sh_tobj_isMod (x := x) (by omega)) (D.tobj_isMod hy)
    have h1 : D.hom (D.sh (D.tobj x)) (D.tobj y) = 0 := by
      have := D.T_degrees x y (-1) (by norm_num) (by norm_num)
      rw [← D.hom_sh, _root_.zpow_neg, zpow_one, perm_apply_inv] at this
      exact this
    have h2 : D.hom (D.sh (D.tobj x)) (D.sh (D.tobj y)) = D.hom (D.tobj x) (D.tobj y) := D.hom_sh _ _
    have h3 : D.hom (D.tobj x) (D.sh (D.tobj y)) = 0 := by
      rw [← D.hom_sh, ← hsh2]
      exact D.hom_vanish (D.sh_tobj_isMod (x := x) (by omega)) (D.tobj_isMod hy) (by norm_num)
        (by norm_num)
    rw [D.cls_sh, h1, h2, bil, neg_dotProduct, ← bil] at he
    rw [h3]; push_cast at he ⊢; linarith
  · have he := D.euler _ _ (D.sh_tobj_isMod (x := x) (by omega)) (D.sh_tobj_isMod (x := y) (by omega))
    rw [D.cls_sh, D.cls_sh, D.hom_sh, D.hom_sh, bil, neg_dotProduct, mulVec_neg, dotProduct_neg,
      neg_neg, ← bil] at he
    exact he

/-! ### (a) Objects with equal `u` -/

section Main

variable (sd : SpectralData B) (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
  (hwild : IsWild B)
include hskew hup hconn hwild

omit hconn hwild in
lemma uT_succ_gt (x : ℤ × Fin n) : D.uT sd x < D.uT sd (x.1 + 1, x.2) := by
  rw [D.uT_shift sd hskew hup x 1]
  have := D.uT_pos sd hskew hup x
  have : 1 < sd.ρ ^ (2 * (1 : ℤ)) := one_lt_zpow₀ sd.one_lt (by norm_num)
  nlinarith

/-- **Corollary `intermediate`(a)**: `Hom^•(X, Y) = 0` for distinct `X, Y ∈ T` with `u(X) = u(Y)`. -/
theorem homAll_eqU [D.Extra] {x y : ℤ × Fin n} (hxy : x ≠ y) (hu : D.uT sd x = D.uT sd y) (r : ℤ) :
    D.hom (D.tobj x) ((D.sh ^ r) (D.tobj y)) = 0 := by
  by_cases h0 : r = 0
  · subst h0
    by_contra h
    have := D.theoremM sd hskew hup hconn hwild x y hxy (by simpa using h)
    linarith
  by_cases h1 : r = 1
  · subst h1
    rw [zpow_one, D.serre]
    by_contra h
    have hgt := D.uT_succ_gt sd hskew hup x
    have hne : y ≠ (x.1 + 1, x.2) := by
      rintro rfl; linarith
    have := D.theoremM sd hskew hup hconn hwild y (x.1 + 1, x.2) hne (by rwa [D.tobj_tau] at h)
    linarith
  exact D.T_degrees x y r h0 h1

/-- In particular both Euler pairings vanish and `([X], [Y]) = 0`. -/
theorem bil_cartan_eqU [D.Extra] {x y : ℤ × Fin n} (hxy : x ≠ y) (hu : D.uT sd x = D.uT sd y) :
    bil (cartan B) (D.cls (D.tobj x)) (D.cls (D.tobj y)) = 0 := by
  have h1 := D.euler_T x y
  have h2 := D.euler_T y x
  have a0 := D.homAll_eqU sd hskew hup hconn hwild hxy hu 0
  have a1 := D.homAll_eqU sd hskew hup hconn hwild hxy hu 1
  have b0 := D.homAll_eqU sd hskew hup hconn hwild hxy.symm hu.symm 0
  have b1 := D.homAll_eqU sd hskew hup hconn hwild hxy.symm hu.symm 1
  simp only [zpow_zero, Equiv.Perm.coe_one, id_eq, zpow_one] at a0 a1 b0 b1
  rw [a0, a1] at h1; rw [b0, b1] at h2
  rw [cartan_eq_companion_add hskew hup, bil, add_mulVec, dotProduct_add, ← bil]
  have : (D.cls (D.tobj x)) ⬝ᵥ ((companion B)ᵀ *ᵥ D.cls (D.tobj y)) =
      bil (companion B) (D.cls (D.tobj y)) (D.cls (D.tobj x)) := by
    rw [bil, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [this, h1, h2]; simp

/-- The reflections in the classes of objects with equal `u` commute. -/
theorem reflMat_comm_eqU [D.Extra] {x y : ℤ × Fin n} (hxy : x ≠ y) (hu : D.uT sd x = D.uT sd y) :
    reflMat (cartan B) (D.cls (D.tobj x)) * reflMat (cartan B) (D.cls (D.tobj y)) =
      reflMat (cartan B) (D.cls (D.tobj y)) * reflMat (cartan B) (D.cls (D.tobj x)) :=
  reflMat_comm_of_bil_zero (isCartanLike_cartan hskew) (D.bil_cartan_eqU sd hskew hup hconn hwild hxy hu)

end Main

/-! ### (b) Sections between coinciding walls -/

/-- **Lemma `section`, tail form.** A set of vertices of `ℤQ₀ᵒᵖ` that is closed under arrows and
meets every `τ`-orbit in a nonempty, bounded-above down-set is `T_{≥Σ}` for a section `Σ`. -/
theorem exists_section_of_tail (S' : Set (ℤ × Fin n))
    (hsucc : ∀ x y, TArrow B x y → x ∈ S' → y ∈ S') (hdown : ∀ x ∈ S', ∀ m ≤ x.1, (m, x.2) ∈ S')
    (hbdd : ∀ i, ∃ M, ∀ m, (m, i) ∈ S' → m ≤ M) (hne : ∀ i, ∃ m, (m, i) ∈ S') :
    ∃ k : Fin n → ℤ, IsSection B k ∧ ∀ x : ℤ × Fin n, x ∈ S' ↔ x.1 ≤ k x.2 := by
  classical
  have hk : ∀ i : Fin n, ∃ ki : ℤ, (ki, i) ∈ S' ∧ ∀ m, (m, i) ∈ S' → m ≤ ki := by
    intro i
    obtain ⟨ki, hki, hmax⟩ := Int.exists_greatest_of_bdd (P := fun m => (m, i) ∈ S') (hbdd i)
      (hne i)
    exact ⟨ki, hki, hmax⟩
  choose k hk1 hk2 using hk
  have htail : ∀ x : ℤ × Fin n, x ∈ S' ↔ x.1 ≤ k x.2 :=
    fun x => ⟨fun h => hk2 x.2 x.1 h, fun h => hdown _ (hk1 x.2) x.1 h⟩
  exact ⟨k, isSection_of_succClosed S' hsucc k htail, htail⟩

/-- The slice-chamber data of a Weyl group element `w` with simple system `w e_{σ a}`: `w ∈ W`, the
Euler Gram matrix is upper unitriangular with nonpositive entries above the diagonal, and its quiver
is mutation equivalent to `B` (up to relabelling). -/
def IsSliceChamber (B : Mat n) (w : Mat n) (σ : Equiv.Perm (Fin n)) : Prop :=
  IsW (cartan B) w ∧
    IsUnitri ((colMat fun a => w *ᵥ simple (σ a))ᵀ * companion B *
      colMat fun a => w *ᵥ simple (σ a)) ∧
    (∀ a b, a < b → ((colMat fun a => w *ᵥ simple (σ a))ᵀ * companion B *
      colMat fun a => w *ᵥ simple (σ a)) a b ≤ 0) ∧
    ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)),
      mutateSeq ks B = relabel π (quiverOfGram ((colMat fun a => w *ᵥ simple (σ a))ᵀ *
        companion B * colMat fun a => w *ᵥ simple (σ a)))

/-- The positive system attached to a set `S'` of objects of `T`: classes of the regular modules
with real-root classes, of `X ∈ S'`, and negatives of classes of `X ∉ S'`. -/
def PSet (S' : Set (ℤ × Fin n)) : Set (Vec n) :=
  {β | (∃ x ∈ S', β = D.cls (D.tobj x)) ∨
    (IsRealRoot (cartan B) β ∧ ∃ R, D.IsMod R ∧ D.cls R = β ∧
      (∀ x : ℤ × Fin n, R ≠ D.tobj x) ∧ (∀ x : ℤ × Fin n, R ≠ D.sh (D.tobj x))) ∨
    (∃ x ∉ S', β = -D.cls (D.tobj x))}

/-- **Proposition `slice`** in terms of `PSet`. -/
theorem slice_pset [D.Extra] {k : Fin n → ℤ} (hk : IsSection B k) :
    ∃ (w : Mat n) (σ : Equiv.Perm (Fin n)), IsSliceChamber B w σ ∧
      WPos B w = D.PSet {x | x.1 ≤ k x.2} := by
  obtain ⟨w, σ, hw, hG1, hG2, hmut, hroots⟩ := D.slice k hk
  refine ⟨w, σ, ⟨hw, hG1, hG2, hmut⟩, ?_⟩
  ext β
  have := hroots β
  simp only [WPos, PosRoot, PSet, Set.mem_setOf_eq] at this ⊢
  constructor
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
    rcases this.1 ⟨u, hu1, hu2, rfl⟩ with ⟨x, hx, h⟩ | h | ⟨x, hx, h⟩
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨x, not_le.2 hx, h⟩)
  · intro h
    obtain ⟨u, hu1, hu2, rfl⟩ := this.2 (by
      rcases h with ⟨x, hx, h⟩ | h | ⟨x, hx, h⟩
      · exact Or.inl ⟨x, hx, h⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨x, not_le.1 hx, h⟩))
    exact ⟨u, ⟨hu1, hu2⟩, rfl⟩

/-- `S'_J = S'_{u₋} ∪ J`. -/
def SJ (sd : SpectralData B) (um : ℝ) (J : Set (ℤ × Fin n)) : Set (ℤ × Fin n) :=
  {x | D.uT sd x < um} ∪ J

section Main2

variable (sd : SpectralData B) (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
  (hwild : IsWild B)
include hskew hup

lemma uT_mono {m m' : ℤ} (hm : m ≤ m') (i : Fin n) : D.uT sd (m, i) ≤ D.uT sd (m', i) := by
  have := D.uT_shift sd hskew hup (m, i) (m' - m)
  simp only [add_sub_cancel] at this
  rw [this]
  have : 1 ≤ sd.ρ ^ (2 * (m' - m)) := one_le_zpow₀ sd.one_lt.le (by omega)
  nlinarith [D.uT_pos sd hskew hup (m, i)]

include hconn hwild

/-- **Corollary `intermediate`(b).** Let `ρ^{-2} u* < u₋ < u*` with no `u`-value of `T` in
`[u₋, u*)`, and let `J` be a set of objects with `u = u*`. Then `S'_J = S'_{u₋} ∪ J` is `T_{≥Σ_J}`
for a section `Σ_J`, and `P_J` is the positive system of a slice chamber. -/
theorem intermediate_section [D.Extra] {ustar um : ℝ} (hus : 0 < ustar) (hum1 : ustar < sd.ρ ^ 2 * um)
    (hum2 : um < ustar) (hgap : ∀ x, D.uT sd x < ustar → D.uT sd x < um)
    {J : Set (ℤ × Fin n)} (hJ : ∀ x ∈ J, D.uT sd x = ustar) :
    ∃ k : Fin n → ℤ, IsSection B k ∧ (∀ x, x ∈ D.SJ sd um J ↔ x.1 ≤ k x.2) ∧
      ∃ (w : Mat n) (σ : Equiv.Perm (Fin n)), IsSliceChamber B w σ ∧
        WPos B w = D.PSet (D.SJ sd um J) := by
  have hρ1 := sd.one_lt
  have hum0 : 0 < um := by
    by_contra h; push Not at h; nlinarith [sq_nonneg sd.ρ]
  have hsucc : ∀ x y, TArrow B x y → x ∈ D.SJ sd um J → y ∈ D.SJ sd um J := by
    intro x y hxy hx
    have hne : x ≠ y := by
      rintro rfl
      rcases TArrow.lex hskew hup hxy with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
    have hlt := D.theoremM sd hskew hup hconn hwild x y hne (D.arrow_hom x y hxy)
    rcases hx with hx | hx
    · exact Or.inl (show D.uT sd y < um by simp only [Set.mem_setOf_eq] at hx; linarith)
    · exact Or.inl (hgap y (by rw [← hJ x hx]; exact hlt))
  have hdown : ∀ x ∈ D.SJ sd um J, ∀ m ≤ x.1, (m, x.2) ∈ D.SJ sd um J := by
    intro x hx m hm
    rcases hx with hx | hx
    · exact Or.inl (lt_of_le_of_lt (D.uT_mono sd hskew hup hm x.2) hx)
    · rcases eq_or_lt_of_le hm with rfl | hlt
      · exact Or.inr hx
      · left
        show D.uT sd (m, x.2) < um
        have h1 := D.uT_mono sd hskew hup (show m ≤ x.1 - 1 by omega) x.2
        have h2 := D.uT_shift sd hskew hup (x.1 - 1, x.2) 1
        simp only [sub_add_cancel, mul_one] at h2
        rw [hJ x hx, zpow_two] at h2
        nlinarith [D.uT_pos sd hskew hup (x.1 - 1, x.2)]
  have hbdd : ∀ i, ∃ M, ∀ m, (m, i) ∈ D.SJ sd um J → m ≤ M := by
    intro i
    obtain ⟨M1, hM1⟩ := D.exists_level_gt sd hskew hup ustar
    refine ⟨M1, fun m hm => ?_⟩
    by_contra hc; push Not at hc
    have := hM1 (m, i) hc.le
    rcases hm with hm | hm
    · simp only [Set.mem_setOf_eq] at hm; linarith
    · rw [hJ _ hm] at this; exact lt_irrefl _ this
  have hne : ∀ i, ∃ m, (m, i) ∈ D.SJ sd um J := by
    intro i
    obtain ⟨M0, hM0⟩ := D.exists_level_lt sd hskew hup hum0
    exact ⟨M0, Or.inl (hM0 (M0, i) le_rfl)⟩
  obtain ⟨k, hk, htail⟩ := exists_section_of_tail _ hsucc hdown hbdd hne
  refine ⟨k, hk, htail, ?_⟩
  obtain ⟨w, σ, hsl, hP⟩ := D.slice_pset hk
  refine ⟨w, σ, hsl, ?_⟩
  rw [hP]
  congr 1
  ext x; exact (htail x).symm

end Main2

/-! ### (c) Crossing the coinciding walls one at a time -/

/-- `P_{S' ∪ {x₀}}` and `P_{S'}` differ only in the sign of `[x₀]`. -/
lemma pset_flip (hskew : IsSkew B) {S' : Set (ℤ × Fin n)} {x0 : ℤ × Fin n} (hx0 : x0 ∉ S')
    {w' : Mat n} (hw' : IsW (cartan B) w') (hP' : WPos B w' = D.PSet S') (v : Vec n) :
    v ∈ D.PSet S' ↔ (v ∈ D.PSet (insert x0 S') ∧ v ≠ D.cls (D.tobj x0)) ∨
      v = -D.cls (D.tobj x0) := by
  have hneg : -D.cls (D.tobj x0) ∈ D.PSet S' := Or.inr (Or.inr ⟨x0, hx0, rfl⟩)
  constructor
  · intro hv
    by_cases hv0 : v = -D.cls (D.tobj x0)
    · exact Or.inr hv0
    left
    refine ⟨?_, fun h => ?_⟩
    · rcases hv with ⟨x, hx, rfl⟩ | h | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, Set.mem_insert_of_mem _ hx, rfl⟩
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨x, fun hx' => ?_, rfl⟩)
        rcases hx' with rfl | hx'
        · exact hv0 rfl
        · exact hx hx'
    · subst h
      rw [← hP'] at hv hneg
      exact wPos_not_neg hskew hw' hv hneg
  · rintro (⟨hv, hne⟩ | rfl)
    · rcases hv with ⟨x, hx, rfl⟩ | h | ⟨x, hx, rfl⟩
      · rcases hx with rfl | hx
        · exact absurd rfl hne
        · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨x, fun h => hx (Set.mem_insert_of_mem _ h), rfl⟩)
    · exact hneg

section Main3

variable (sd : SpectralData B) (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
  (hwild : IsWild B)
include hskew

/-- **Corollary `intermediate`(c), one step.** In the chamber `wΔ⁺ = P_J`, the class `[X_j]`
(`j ∈ J`) is a simple root `w e_i`, and crossing its wall leads to the chamber `P_{J \ {j}}`. -/
theorem intermediate_cross {ustar um : ℝ} (hum2 : um < ustar) {J : Set (ℤ × Fin n)}
    (hJ : ∀ x ∈ J, D.uT sd x = ustar) {j : ℤ × Fin n} (hj : j ∈ J)
    {w w' : Mat n} (hw : IsW (cartan B) w) (hw' : IsW (cartan B) w')
    (hP : WPos B w = D.PSet (D.SJ sd um J)) (hP' : WPos B w' = D.PSet (D.SJ sd um (J \ {j}))) :
    ∃ i, D.cls (D.tobj j) = w *ᵥ simple i ∧
      WPos B (w * reflMat (cartan B) (simple i)) = D.PSet (D.SJ sd um (J \ {j})) := by
  have hj0 : j ∉ D.SJ sd um (J \ {j}) := by
    rintro (h | ⟨-, h⟩)
    · simp only [Set.mem_setOf_eq] at h; rw [hJ j hj] at h; linarith
    · exact h rfl
  have hins : D.SJ sd um J = insert j (D.SJ sd um (J \ {j})) := by
    ext x
    simp only [SJ, Set.mem_union, Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · by_cases hx : x = j
        · exact Or.inl hx
        · exact Or.inr (Or.inr ⟨h, hx⟩)
    · rintro (rfl | h | ⟨h, -⟩)
      · exact Or.inr hj
      · exact Or.inl h
      · exact Or.inr h
  have hflip : ∀ v, v ∈ WPos B w' ↔ (v ∈ WPos B w ∧ v ≠ D.cls (D.tobj j)) ∨
      v = -D.cls (D.tobj j) := by
    intro v
    rw [hP', hP, hins]
    exact D.pset_flip hskew hj0 hw' hP' v
  have hβ : D.cls (D.tobj j) ∈ WPos B w := by
    rw [hP, hins]; exact Or.inl ⟨j, Set.mem_insert _ _, rfl⟩
  obtain ⟨i, hi⟩ := simple_of_flip hskew hw hw' hβ hflip
  refine ⟨i, hi, ?_⟩
  ext v
  rw [wPos_mul_simple hskew hw i v, ← hi, ← hP', hflip]

include hup hconn hwild

/-- The positive system of `φ_u` for `u > 0` not in `u(T)` is `P` of `{X : u(X) < u}`. -/
theorem posSys_phiU_pset [D.Extra] {u : ℝ} (hu : 0 < u) (i0 : Fin n) (hgen : ∀ x, D.uT sd x ≠ u) :
    PosSys B (phiU sd u) = D.PSet {x | D.uT sd x < u} := by
  ext β
  rw [D.posSys_phiU hskew hup hconn hwild sd hu i0]
  simp only [PSet, Set.mem_setOf_eq, not_lt]
  constructor
  · rintro (h | h | ⟨x, hx, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨x, hx.le, rfl⟩)
  · rintro (h | h | ⟨x, hx, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨x, lt_of_le_of_ne hx (hgen x).symm, rfl⟩)

/-- **Corollary `intermediate`(c), ends.** The chamber of `φ_{u₊}` is `P_E` (`E` = all objects with
`u = u*`), and the chamber of `φ_{u₋}` is `P_∅`. -/
theorem intermediate_ends [D.Extra] {ustar um up : ℝ} (hum0 : 0 < um) (hum2 : um < ustar)
    (hup2 : ustar < up) (hgap : ∀ x, D.uT sd x < ustar → D.uT sd x < um)
    (hgap' : ∀ x, ustar < D.uT sd x → up < D.uT sd x) (i0 : Fin n) :
    PosSys B (phiU sd up) = D.PSet (D.SJ sd um {x | D.uT sd x = ustar}) ∧
      PosSys B (phiU sd um) = D.PSet (D.SJ sd um ∅) := by
  constructor
  · rw [D.posSys_phiU_pset sd hskew hup hconn hwild (by linarith) i0 (fun x h => by
      rcases lt_trichotomy (D.uT sd x) ustar with h1 | h1 | h1
      · linarith [hgap x h1]
      · linarith
      · linarith [hgap' x h1])]
    congr 1
    ext x
    simp only [SJ, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro h
      rcases lt_trichotomy (D.uT sd x) ustar with h1 | h1 | h1
      · exact Or.inl (hgap x h1)
      · exact Or.inr h1
      · linarith [hgap' x h1]
    · rintro (h | h) <;> linarith
  · rw [D.posSys_phiU_pset sd hskew hup hconn hwild hum0 i0 (fun x h => by
      rcases lt_trichotomy (D.uT sd x) ustar with h1 | h1 | h1
      · linarith [hgap x h1]
      · linarith
      · linarith)]
    congr 1
    ext x
    simp [SJ]

end Main3

end DerivedModel

end QuiverMutation

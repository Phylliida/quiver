import QuiverMutation.Derived

/-!
# The transjective component (writeup §5.3: Lemmas `levels`, `homclosure`)

Combinatorics of `ℤQ₀ᵒᵖ` (arrows decrease `(m, i)` lexicographically, so there are no cycles; `τx`
has a path to `x`), and consequences of the model axioms:
* objects of the transjective component have nonzero maps only in degrees `0` and `1`;
* Lemma `levels`: `Hom(τ^m P_i, τ^{m'} P_j) ≠ 0` implies `m' ≤ m`;
* Lemma `homclosure`: if `X ∈ T` and `Hom(X, Z) ≠ 0` then `Z ∈ T ∪ R ∪ T[1]`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B : Mat n}

lemma perm_apply_inv {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x :=
  (Equiv.apply_eq_iff_eq_symm_apply f).mpr rfl

lemma perm_inv_apply {α : Type*} (f : Equiv.Perm α) (x : α) : f⁻¹ (f x) = x :=
  Equiv.Perm.inv_eq_iff_eq.mpr rfl

/-! ### Combinatorics of `ℤQ₀ᵒᵖ` -/

lemma lt_of_arrow (hskew : IsSkew B) (hup : UpperLabelled B) {i j : Fin n} (h : 0 < B i j) :
    i < j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hij
  · have := hskew i i; omega
  · have := hup j i hij; have := hskew i j; omega

/-- Lexicographic order on `ℤ × Fin n`, used as a potential. -/
def LexLE (x y : ℤ × Fin n) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2)

lemma TArrow.lex (hskew : IsSkew B) (hup : UpperLabelled B) {x y : ℤ × Fin n}
    (h : TArrow B x y) : y.1 < x.1 ∨ (y.1 = x.1 ∧ y.2 < x.2) := by
  cases h with
  | down m h => exact Or.inr ⟨rfl, lt_of_arrow hskew hup h⟩
  | up m h => exact Or.inl (by simp)

lemma TPath.lexLE (hskew : IsSkew B) (hup : UpperLabelled B) {x y : ℤ × Fin n}
    (h : TPath B x y) : LexLE y x := by
  induction h with
  | refl => exact Or.inr ⟨rfl, le_rfl⟩
  | tail _ hyz ih =>
    rcases TArrow.lex hskew hup hyz with h1 | ⟨h1, h2⟩ <;> rcases ih with h3 | ⟨h3, h4⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, le_of_lt (lt_of_lt_of_le h2 h4)⟩

lemma TPath.le_fst (hskew : IsSkew B) (hup : UpperLabelled B) {x y : ℤ × Fin n}
    (h : TPath B x y) : y.1 ≤ x.1 := by
  rcases h.lexLE hskew hup with h | ⟨h, _⟩ <;> omega

lemma TPath.antisymm (hskew : IsSkew B) (hup : UpperLabelled B) {x y : ℤ × Fin n}
    (h1 : TPath B x y) (h2 : TPath B y x) : x = y := by
  rcases h1.lexLE hskew hup with a | ⟨a, b⟩ <;> rcases h2.lexLE hskew hup with c | ⟨c, d⟩
  · omega
  · omega
  · omega
  · exact Prod.ext (by omega) (le_antisymm d b)

/-- The mesh: an arrow `x → y` is followed by an arrow `y → τ⁻¹x`. -/
lemma TArrow.mesh {x y : ℤ × Fin n} (h : TArrow B x y) : TArrow B y (x.1 - 1, x.2) := by
  cases h with
  | down m h => exact .up m h
  | up m h => exact .down (m - 1) h

/-- Every vertex of a connected quiver with at least two vertices has a neighbour. -/
lemma exists_neighbour (hconn : IsConnected B) (i : Fin n) (h2 : ∃ j, j ≠ i) :
    ∃ j, B i j ≠ 0 := by
  obtain ⟨j, hj⟩ := h2
  have hp := hconn i j
  rcases Relation.ReflTransGen.cases_head hp with h | ⟨k, hk, -⟩
  · exact absurd h.symm hj
  · exact ⟨k, hk⟩

/-- There is a path `τx ⇝ x` (writeup (H3)). -/
lemma tau_path (hskew : IsSkew B) (hconn : IsConnected B) (h2 : ∀ i : Fin n, ∃ j, j ≠ i)
    (x : ℤ × Fin n) : TPath B (x.1 + 1, x.2) x := by
  obtain ⟨m, i⟩ := x
  obtain ⟨j, hj⟩ := exists_neighbour hconn i (h2 i)
  rcases lt_or_gt_of_ne hj with h | h
  · -- arrow `j → i` reversed: `B i j < 0`, so `B j i > 0`
    have hji : 0 < B j i := by have := hskew i j; omega
    have a1 : TArrow B (m + 1, i) (m + 1, j) := .down (m + 1) hji
    have a2 : TArrow B (m + 1, j) (m + 1 - 1, i) := .up (m + 1) hji
    simp only [add_sub_cancel_right] at a2
    exact Relation.ReflTransGen.head a1 (Relation.ReflTransGen.single a2)
  · have a1 : TArrow B (m + 1, i) (m + 1 - 1, j) := .up (m + 1) h
    simp only [add_sub_cancel_right] at a1
    have a2 : TArrow B (m, j) (m, i) := .down m h
    exact Relation.ReflTransGen.head a1 (Relation.ReflTransGen.single a2)

namespace DerivedModel

variable (D : DerivedModel B)

/-- The object `τ^m P_i` of the transjective component. -/
def tobj (x : ℤ × Fin n) : D.Obj := (D.tau ^ x.1) (D.P x.2)

/-- Membership in the transjective component `T`. -/
def InT (X : D.Obj) : Prop := ∃ x, X = D.tobj x

/-- Preinjective modules: `X = (τ^m P_i)[1]` with `m ≥ 1`. -/
def IsPreinj (X : D.Obj) : Prop := ∃ x : ℤ × Fin n, 1 ≤ x.1 ∧ X = D.sh (D.tobj x)

/-- Regular modules. -/
def IsRegular (X : D.Obj) : Prop :=
  D.IsMod X ∧ (∀ x, X ≠ D.tobj x) ∧ (∀ x, X ≠ D.sh (D.tobj x))

lemma sh_zpow_add (r s : ℤ) (X : D.Obj) : (D.sh ^ (r + s)) X = (D.sh ^ r) ((D.sh ^ s) X) := by
  rw [_root_.zpow_add, Equiv.Perm.mul_apply]

lemma sh_zpow_one (X : D.Obj) : (D.sh ^ (1 : ℤ)) X = D.sh X := by simp

lemma hom_sh_zpow (r : ℤ) (X Y : D.Obj) : D.hom ((D.sh ^ r) X) ((D.sh ^ r) Y) = D.hom X Y := by
  have hinv : ∀ X Y, D.hom (D.sh⁻¹ X) (D.sh⁻¹ Y) = D.hom X Y := fun X Y => by
    conv_rhs => rw [← perm_apply_inv D.sh X, ← perm_apply_inv D.sh Y,
      D.hom_sh]
  have hnat : ∀ k : ℕ, ∀ X Y, D.hom ((D.sh ^ (k : ℤ)) X) ((D.sh ^ (k : ℤ)) Y) = D.hom X Y := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro X Y
      rw [Nat.cast_succ, _root_.zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, D.hom_sh]
  rcases Int.eq_nat_or_neg r with ⟨k, rfl | rfl⟩
  · exact hnat k X Y
  · rw [_root_.zpow_neg]
    have : ∀ X Y, D.hom (((D.sh ^ (k : ℤ))⁻¹) X) (((D.sh ^ (k : ℤ))⁻¹) Y) = D.hom X Y := by
      intro X Y
      conv_rhs => rw [← perm_apply_inv (D.sh ^ (k : ℤ)) X,
        ← perm_apply_inv (D.sh ^ (k : ℤ)) Y, hnat]
    exact this X Y

lemma hom_tau_zpow [D.Extra] (r : ℤ) (X Y : D.Obj) :
    D.hom ((D.tau ^ r) X) ((D.tau ^ r) Y) = D.hom X Y := by
  have hnat : ∀ k : ℕ, ∀ X Y, D.hom ((D.tau ^ (k : ℤ)) X) ((D.tau ^ (k : ℤ)) Y) = D.hom X Y := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro X Y
      rw [Nat.cast_succ, _root_.zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, D.hom_tau]
  rcases Int.eq_nat_or_neg r with ⟨k, rfl | rfl⟩
  · exact hnat k X Y
  · rw [_root_.zpow_neg]
    conv_rhs => rw [← perm_apply_inv (D.tau ^ (k : ℤ)) X,
      ← perm_apply_inv (D.tau ^ (k : ℤ)) Y, hnat]

lemma sh_tau_zpow (m : ℤ) (X : D.Obj) : D.sh ((D.tau ^ m) X) = (D.tau ^ m) (D.sh X) := by
  have hc : D.sh * D.tau = D.tau * D.sh := Equiv.ext fun X => D.sh_tau X
  have : Commute D.sh (D.tau ^ m) := (_root_.Commute.zpow_right hc m)
  exact congrArg (fun f : Equiv.Perm D.Obj => f X) this.eq

lemma tobj_tau (x : ℤ × Fin n) : D.tau (D.tobj x) = D.tobj (x.1 + 1, x.2) := by
  simp only [tobj]
  rw [add_comm, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply]

lemma tobj_tau_inv (x : ℤ × Fin n) : D.tau⁻¹ (D.tobj x) = D.tobj (x.1 - 1, x.2) := by
  simp only [tobj]
  rw [sub_eq_add_neg, add_comm, _root_.zpow_add, _root_.zpow_neg, zpow_one, Equiv.Perm.mul_apply]

lemma tobj_injective : Function.Injective D.tobj := fun x y h =>
  D.T_cls_inj x y (by simp only [tobj] at h; rw [h])

/-! ### Modules in the transjective component -/

lemma tobj_isMod {x : ℤ × Fin n} (hx : x.1 ≤ 0) : D.IsMod (D.tobj x) := D.T_mod x.1 x.2 hx

lemma sh_tobj_isMod {x : ℤ × Fin n} (hx : 1 ≤ x.1) : D.IsMod (D.sh (D.tobj x)) :=
  D.T_shmod x.1 x.2 hx

/-- `hom M (N[r]) = 0` for modules unless `r ∈ {0, 1}`, in the form used below. -/
lemma hom_vanish {M N : D.Obj} (hM : D.IsMod M) (hN : D.IsMod N) {r : ℤ} (h0 : r ≠ 0)
    (h1 : r ≠ 1) : D.hom M ((D.sh ^ r) N) = 0 := D.hom_mod_vanish M N r hM hN h0 h1

/-- An object of `T` is a module `(m ≤ 0)` or the shift `[-1]` of a module `(m ≥ 1)`. -/
lemma tobj_eq_sh_pow (x : ℤ × Fin n) :
    ∃ M, ∃ a : ℤ, D.IsMod M ∧ (a = 0 ∨ a = -1) ∧ D.tobj x = (D.sh ^ a) M ∧
      (a = 0 ↔ x.1 ≤ 0) := by
  by_cases hx : x.1 ≤ 0
  · exact ⟨D.tobj x, 0, D.tobj_isMod hx, Or.inl rfl, by simp, by simp [hx]⟩
  · refine ⟨D.sh (D.tobj x), -1, D.sh_tobj_isMod (by omega), Or.inr rfl, ?_, by simp [hx]⟩
    rw [_root_.zpow_neg, zpow_one, perm_inv_apply]

/-- **Morphisms between objects of `T` live in degrees `0` and `1`** (writeup, proof of
Theorem M, Step 1). -/
lemma T_degrees [D.Extra] (x y : ℤ × Fin n) (r : ℤ) (h0 : r ≠ 0) (h1 : r ≠ 1) :
    D.hom (D.tobj x) ((D.sh ^ r) (D.tobj y)) = 0 := by
  obtain ⟨M, a, hM, ha, hxM, hax⟩ := D.tobj_eq_sh_pow x
  obtain ⟨N, b, hN, hb, hyN, hby⟩ := D.tobj_eq_sh_pow y
  rw [hxM, hyN, ← sh_zpow_add]
  -- `hom (M[a]) (N[r+b]) = hom M (N[r+b-a])`
  have : D.hom ((D.sh ^ a) M) ((D.sh ^ (r + b)) N) = D.hom M ((D.sh ^ (r + b - a)) N) := by
    rw [← D.hom_sh_zpow (-a), ← sh_zpow_add, ← sh_zpow_add, show -a + (r + b) = r + b - a by ring]
    simp
  rw [this]
  by_cases hc0 : r + b - a = 0
  · -- then `a = 0`, `b = -1`, `r = 1`... impossible, or `a = -1`, `b = 0`, `r = -1`
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · omega
    · omega
    · -- `x` preinjective-shifted, `y` preprojective: `Hom(I, P) = 0`
      simp only [sub_neg_eq_add] at hc0
      have hxpos : ¬ x.1 ≤ 0 := fun h => by simp at hax; omega
      have hyneg : y.1 ≤ 0 := hby.1 rfl
      have hr : r + 0 + 1 = 0 := hc0
      rw [show r + 0 - -1 = 0 by omega]
      simp only [zpow_zero, Equiv.Perm.one_apply]
      have hMx : M = D.sh (D.tobj x) := by
        rw [hxM, ← Equiv.Perm.mul_apply, ← _root_.zpow_one_add]; simp
      have hNy : N = D.tobj y := by rw [hyN]; simp
      rw [hMx, hNy]
      exact D.hom_preinj_preproj x y (by omega) hyneg
    · omega
  · by_cases hc1 : r + b - a = 1
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · omega
      · -- `x` preprojective, `y` = `N[-1]`, `r = 2`: `Ext¹(M, N) = D Hom(N, τM) = 0`
        rw [show r + -1 - 0 = 1 by omega, sh_zpow_one, D.serre]
        have hxneg : x.1 ≤ 0 := hax.1 rfl
        have hypos : ¬ y.1 ≤ 0 := fun h => by have := hby.2 h; omega
        have hMx : M = D.tobj x := by rw [hxM]; simp
        have hNy : N = D.sh (D.tobj y) := by
          rw [hyN, ← Equiv.Perm.mul_apply, ← _root_.zpow_one_add]; simp
        rw [hMx, hNy, D.tobj_tau]
        by_cases hx1 : x.1 + 1 ≤ 0
        · exact D.hom_preinj_preproj y (x.1 + 1, x.2) (by omega) hx1
        · -- `τ P_i = I_i[-1]`: `Hom(N, I[-1]) = 0`
          have hI := D.sh_tobj_isMod (x := (x.1 + 1, x.2)) (by simp; omega)
          have : D.tobj (x.1 + 1, x.2) = (D.sh ^ (-1 : ℤ)) (D.sh (D.tobj (x.1 + 1, x.2))) := by
            rw [_root_.zpow_neg, zpow_one, perm_inv_apply]
          rw [this]
          exact D.hom_vanish (D.sh_tobj_isMod (by omega)) hI (by norm_num) (by norm_num)
      · omega
      · omega
    · exact D.hom_vanish hM hN hc0 hc1

/-- `Hom(X, Y[1]) ≠ 0` and `Hom(X, Y) ≠ 0` cannot both hold in `T`... we record the useful
consequence: **Lemma `levels`**. -/
lemma levels [D.Extra] (hskew : IsSkew B) (hup : UpperLabelled B) {x y : ℤ × Fin n}
    (h : D.hom (D.tobj x) (D.tobj y) ≠ 0) : y.1 ≤ x.1 :=
  (D.hom_path x y h).le_fst hskew hup

/-- Classes of objects of `T`. -/
lemma cls_tobj (hskew : IsSkew B) (hup : UpperLabelled B) (x : ℤ × Fin n) :
    D.cls (D.tobj x) = tclass B x.1 x.2 := by
  have hU := companion_isUnitri B
  have hcox : coxeter B = (coxUnit hU).val := by
    simp [coxUnit, coxeter, cartan_eq_companion_add hskew hup]
  have htau : ∀ X, D.cls (D.tau X) = (coxUnit hU).val *ᵥ D.cls X := fun X => by
    rw [D.cls_tau, hcox]
  have htauinv : ∀ X, D.cls (D.tau⁻¹ X) = ((coxUnit hU)⁻¹ : (Mat n)ˣ).val *ᵥ D.cls X := by
    intro X
    conv_rhs => rw [← perm_apply_inv D.tau X, htau, mulVec_mulVec, Units.inv_mul,
      one_mulVec]
  have hnat : ∀ k : ℕ, ∀ X, D.cls ((D.tau ^ (k : ℤ)) X) = ((coxUnit hU) ^ k).val *ᵥ D.cls X ∧
      D.cls ((D.tau ^ (-(k : ℤ))) X) = (((coxUnit hU)⁻¹) ^ k).val *ᵥ D.cls X := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro X
      refine ⟨?_, ?_⟩
      · rw [Nat.cast_succ, _root_.zpow_add_one, Equiv.Perm.mul_apply, (ih _).1, htau, pow_succ,
          Units.val_mul, mulVec_mulVec]
      · rw [Nat.cast_succ, neg_add, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply, (ih _).2,
          htauinv, pow_succ, Units.val_mul, mulVec_mulVec]
  simp only [tobj, tclass, coxPow]
  rw [← D.cls_P]
  rcases Int.eq_nat_or_neg x.1 with ⟨k, hk | hk⟩
  · rw [hk, zpow_natCast]; exact (hnat k _).1
  · rw [hk]
    conv_rhs => rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    exact (hnat k _).2

/-! ### Lemma `homclosure` -/

lemma tobj_ne_sh_tobj (x y : ℤ × Fin n) : D.tobj x ≠ D.sh (D.tobj y) := D.T_ne_sh x y

/-- **Lemma `homclosure`.** -/
theorem homclosure [D.Extra] (x : ℤ × Fin n) (Z : D.Obj) (h : D.hom (D.tobj x) Z ≠ 0) :
    D.InT Z ∨ D.IsRegular Z ∨ ∃ y, Z = D.sh (D.tobj y) := by
  obtain ⟨Y, r, hY, rfl⟩ := D.mod_decomp Z
  obtain ⟨M, a, hM, ha, hxM, hax⟩ := D.tobj_eq_sh_pow x
  -- classify the module `Y`
  have hclass : (∃ y : ℤ × Fin n, y.1 ≤ 0 ∧ Y = D.tobj y) ∨ D.IsRegular Y ∨
      (∃ y : ℤ × Fin n, 1 ≤ y.1 ∧ Y = D.sh (D.tobj y)) := by
    by_cases h1 : ∃ y, Y = D.tobj y
    · obtain ⟨y, rfl⟩ := h1
      by_cases hy : y.1 ≤ 0
      · exact Or.inl ⟨y, hy, rfl⟩
      · exfalso
        have hm := D.sh_tobj_isMod (x := y) (by omega)
        have := D.mod_unique (D.tobj y) (D.sh (D.tobj y)) 0 (-1) hY hm (by
          rw [_root_.zpow_neg, zpow_one, perm_inv_apply]; simp)
        omega
    · by_cases h2 : ∃ y, Y = D.sh (D.tobj y)
      · obtain ⟨y, rfl⟩ := h2
        by_cases hy : 1 ≤ y.1
        · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
        · exfalso
          have hm := D.tobj_isMod (x := y) (by omega)
          have := D.mod_unique (D.sh (D.tobj y)) (D.tobj y) 0 1 hY hm (by simp)
          omega
      · push Not at h1 h2
        exact Or.inr (Or.inl ⟨hY, h1, h2⟩)
  -- reduce `hom (M[a]) (Y[r]) = hom M (Y[r-a])`
  have hred : D.hom ((D.sh ^ a) M) ((D.sh ^ r) Y) = D.hom M ((D.sh ^ (r - a)) Y) := by
    rw [← D.hom_sh_zpow (-a), ← sh_zpow_add, ← sh_zpow_add]; simp; ring_nf
  rw [hxM, hred] at h
  have hdeg : r - a = 0 ∨ r - a = 1 := by
    by_contra hc; push Not at hc; exact h (D.hom_vanish hM hY hc.1 hc.2)
  rcases ha with rfl | rfl
  · -- `X = M` preprojective module
    rcases hdeg with hd | hd
    · have hr : r = 0 := by omega
      subst hr
      simp only [zpow_zero, Equiv.Perm.one_apply]
      rcases hclass with ⟨y, -, rfl⟩ | hreg | ⟨y, -, rfl⟩
      · exact Or.inl ⟨y, rfl⟩
      · exact Or.inr (Or.inl hreg)
      · exact Or.inr (Or.inr ⟨y, rfl⟩)
    · have hr : r = 1 := by omega
      subst hr
      simp only [sub_zero, sh_zpow_one] at h ⊢
      rw [D.serre] at h
      have hMx : M = D.tobj x := by rw [hxM]; simp
      rw [hMx, D.tobj_tau] at h
      have hx0 : x.1 ≤ 0 := hax.1 rfl
      rcases hclass with ⟨y, -, rfl⟩ | hreg | ⟨y, hy, rfl⟩
      · exact Or.inr (Or.inr ⟨y, rfl⟩)
      · exfalso
        by_cases hx1 : x.1 + 1 ≤ 0
        · exact h (D.hom_reg_preproj Y (x.1 + 1, x.2) hreg.1 hreg.2.1 hreg.2.2 hx1)
        · have hI := D.sh_tobj_isMod (x := (x.1 + 1, x.2)) (by simp; omega)
          have : D.tobj (x.1 + 1, x.2) = (D.sh ^ (-1 : ℤ)) (D.sh (D.tobj (x.1 + 1, x.2))) := by
            rw [_root_.zpow_neg, zpow_one, perm_inv_apply]
          rw [this] at h
          exact h (D.hom_vanish hreg.1 hI (by norm_num) (by norm_num))
      · exfalso
        by_cases hx1 : x.1 + 1 ≤ 0
        · exact h (D.hom_preinj_preproj y (x.1 + 1, x.2) hy hx1)
        · have hI := D.sh_tobj_isMod (x := (x.1 + 1, x.2)) (by simp; omega)
          have : D.tobj (x.1 + 1, x.2) = (D.sh ^ (-1 : ℤ)) (D.sh (D.tobj (x.1 + 1, x.2))) := by
            rw [_root_.zpow_neg, zpow_one, perm_inv_apply]
          rw [this] at h
          exact h (D.hom_vanish (D.sh_tobj_isMod hy) hI (by norm_num) (by norm_num))
  · -- `X = N[-1]`, `N` preinjective
    have hNx : M = D.sh (D.tobj x) := by
      rw [hxM, ← Equiv.Perm.mul_apply, ← _root_.zpow_one_add]; simp
    have hx1 : 1 ≤ x.1 := by
      by_contra hc; have := hax.2 (by omega); omega
    rcases hdeg with hd | hd
    · -- `r = -1`: `Hom(N, Y) ≠ 0` forces `Y` preinjective
      have hr : r = -1 := by omega
      subst hr
      rw [show (-1 : ℤ) - -1 = 0 by norm_num, zpow_zero, Equiv.Perm.one_apply, hNx] at h
      rcases hclass with ⟨y, hy, rfl⟩ | hreg | ⟨y, -, rfl⟩
      · exact absurd (D.hom_preinj_preproj x y hx1 hy) h
      · exact absurd (D.hom_preinj_reg Y x hreg.1 hreg.2.1 hreg.2.2 hx1) h
      · left; refine ⟨y, ?_⟩
        rw [_root_.zpow_neg, zpow_one, perm_inv_apply]
    · have hr : r = 0 := by omega
      subst hr
      simp only [zpow_zero, Equiv.Perm.one_apply]
      rcases hclass with ⟨y, -, rfl⟩ | hreg | ⟨y, -, rfl⟩
      · exact Or.inl ⟨y, rfl⟩
      · exact Or.inr (Or.inl hreg)
      · exact Or.inr (Or.inr ⟨y, rfl⟩)

end DerivedModel

end QuiverMutation

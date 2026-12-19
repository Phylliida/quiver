import QuiverMutation.Paper.Cert.Certificate
import QuiverMutation.Paper.Cert.Exchange
import QuiverMutation.DyadicDescent.Gap
import QuiverMutation.DyadicDescent.Route
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

/-!
# Paper §5.3: roots of an Euler matrix — gap, route, and the three-root lemma

`E` is the Euler matrix of a connected acyclic quiver (`IsEuler E`), `ψ` a real row with positive entries.
A *positive basis* (`PosBasis E γ`) is a family `γ_1, …, γ_n` of positive real roots of `E` whose
`χ_E`-matrix is upper unitriangular (in slot order).
* `lemma_5_9` (gap), `lemma_5_10` (route), from the library `strict_gap`, `route_lemma`;
* `lemma_5_10_b`: if `γ_k` lies strictly between `γ_i` and `γ_j` and `(γ_i, γ_k) < 0`, `(γ_k, γ_j) < 0`, then
  `(γ_i, γ_j) ≤ 0`;
* `lemma_5_10_c` (three-root lemma): for `P` strictly between `A` and `Q`, `(A, P) = -d`, `(A, Q) = -e`,
  `0 < d ≤ 2e` and `ψ(P) > ψ(Q)`, `(P, Q) ≤ 2`. Proof: a counterexample (`CE`) gives, by moving `Q` next to
  `P` (exchanges with sign changes) and exchanging `P, Q`, a counterexample whose middle root is `Q`, of smaller
  `ψ`-value; the nonnegative integer vectors of bounded `ψ`-value form a finite box, so this cannot go on.
-/

namespace QuiverMutation.Paper

open Matrix

variable {n : ℕ}

/-! ### Real roots of an Euler matrix and positive functionals -/

section Roots

variable {E : Mat n} (hE : IsEuler E)
include hE

lemma ev_ne_zero_of_root {ψ : Fin n → ℝ} (hψ : ∀ i, 0 < ψ i) {r : Vec n}
    (hr : IsRealRoot (E + Eᵀ) r) : ev ψ r ≠ 0 := by
  have hs := realRoot_sign hE hr
  have hne : r ≠ 0 := by
    intro h0; apply hs.2; subst h0; exact ⟨fun _ => le_refl _, fun _ => le_refl _⟩
  rcases hs.1 with h | h
  · exact ne_of_gt (ev_pos_of_nonneg hψ h hne)
  · have : Nonneg (-r) := fun i => by simp only [Pi.neg_apply]; linarith [h i]
    have := ev_pos_of_nonneg hψ this (neg_ne_zero.2 hne)
    rw [ev_neg] at this; linarith

lemma ev_pos_of_root {ψ : Fin n → ℝ} (hψ : ∀ i, 0 < ψ i) {r : Vec n}
    (hr : IsRealRoot (E + Eᵀ) r) (hn : Nonneg r) : 0 < ev ψ r := by
  have hne : r ≠ 0 := by
    intro h0; have := (realRoot_sign hE hr).2; apply this; subst h0
    exact ⟨fun _ => le_refl _, fun _ => le_refl _⟩
  exact ev_pos_of_nonneg hψ hn hne

lemma nonneg_of_ev_pos' {ψ : Fin n → ℝ} (hψ : ∀ i, 0 < ψ i) {r : Vec n}
    (hr : IsRealRoot (E + Eᵀ) r) (hpos : 0 < ev ψ r) : Nonneg r := by
  rcases (realRoot_sign hE hr).1 with h | h
  · exact h
  · exfalso
    have : Nonneg (-r) := fun i => by simp only [Pi.neg_apply]; linarith [h i]
    by_cases h0 : -r = 0
    · have : r = 0 := neg_eq_zero.1 h0
      subst this; simp [ev] at hpos
    · have := ev_pos_of_nonneg hψ this h0
      rw [ev_neg] at this; linarith

/-- **Lemma 5.9** (`lem:gapR`, gap). Let `u, v` be linearly independent positive real roots of `E` with
`c = (u, v)_E > 0`, `ψ > 0`, `a = ψ(u)`, `b = ψ(v)`. Then `a² + b² > c a b`; in particular `a ≠ b`.
(For `c = 1`, `a ≠ b` does not follow from the inequality; it holds since `v - u = s_u(v)` is a real root.) -/
theorem lemma_5_9 {u v : Vec n} (hu : IsRealRoot (E + Eᵀ) u) (hv : IsRealRoot (E + Eᵀ) v)
    (hup : Nonneg u) (hvp : Nonneg v) (hind : LinearIndependent ℤ ![u, v]) {ψ : Fin n → ℝ}
    (hψ : ∀ i, 0 < ψ i) (hc : 0 < pair E u v) :
    (pair E u v : ℝ) * ev ψ u * ev ψ v < ev ψ u ^ 2 + ev ψ v ^ 2 ∧ ev ψ u ≠ ev ψ v := by
  have hS : IsCartanLike (E + Eᵀ) := hE.cartanLike
  have hu' : IsRealRoot (cartan (Eᵀ - E)) u := by rw [hE.cartan_eq]; exact hu
  have hv' : IsRealRoot (cartan (Eᵀ - E)) v := by rw [hE.cartan_eq]; exact hv
  have hbil : bil (cartan (Eᵀ - E)) u v = pair E u v := by rw [hE.cartan_eq]; rfl
  have hA := ev_pos_of_root hE hψ hu hup
  have hB := ev_pos_of_root hE hψ hv hvp
  have hind' : ∀ a b : ℤ, a • v + b • u = 0 → b = 0 := by
    intro a b h
    have := (LinearIndependent.pair_iff.1 hind) b a (by rw [add_comm]; exact h)
    exact this.1
  have hgap := QuiverMutation.DyadicDescent.strict_gap hE.skew hu' hv' hψ hA hB (by rw [hbil]; exact hc)
    hind'
  rw [hbil] at hgap
  refine ⟨hgap, fun hab => ?_⟩
  by_cases hc1 : pair E u v = 1
  · -- `v - u = s_u(v)` is a real root, so its `ψ`-value is not `0`
    have hw : IsRealRoot (E + Eᵀ) (v - u) := by
      have := (hu.reflMat_isW hS).isRealRoot hv
      rw [reflMat_mulVec] at this
      rwa [show bil (E + Eᵀ) u v = 1 from hc1, one_smul] at this
    have := ev_ne_zero_of_root hE hψ hw
    rw [sub_eq_add_neg, ev_add, ev_neg, hab] at this
    exact this (by ring)
  · have hc2 : (2 : ℝ) ≤ pair E u v := by
      have : 2 ≤ pair E u v := by omega
      exact_mod_cast this
    rw [hab] at hgap
    nlinarith [sq_nonneg (ev ψ v), mul_pos hB hB]

omit hE in
/-- In a family with upper unitriangular χ-matrix, two distinct members are linearly independent. -/
lemma linIndep_of_gram {U : Mat n} {F : Fin n → Vec n} (hF : IsUnitri (gram U F)) {a b : Fin n}
    (hab : a ≠ b) : LinearIndependent ℤ ![F a, F b] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : ∀ x, chi U (s • F a + t • F b) x = 0 := by intro x; rw [hst]; simp [chi]
  have h2 : ∀ x, chi U x (s • F a + t • F b) = 0 := by intro x; rw [hst]; simp [chi]
  have haa : chi U (F a) (F a) = 1 := hF.diag a
  have hbb : chi U (F b) (F b) = 1 := hF.diag b
  rcases lt_or_gt_of_ne hab with h | h
  · have hba : chi U (F b) (F a) = 0 := hF.lower b a h
    have e1 := h1 (F a)
    rw [chi_add_left, chi_smul_left, chi_smul_left, haa, hba] at e1
    have hs : s = 0 := by linarith
    have e2 := h1 (F b)
    rw [chi_add_left, chi_smul_left, chi_smul_left, hbb, hs] at e2
    exact ⟨hs, by linarith⟩
  · have hab' : chi U (F a) (F b) = 0 := hF.lower a b h
    have e1 := h1 (F b)
    rw [chi_add_left, chi_smul_left, chi_smul_left, hbb, hab'] at e1
    have ht : t = 0 := by linarith
    have e2 := h1 (F a)
    rw [chi_add_left, chi_smul_left, chi_smul_left, haa, ht] at e2
    exact ⟨by linarith, ht⟩

/-- **Lemma 5.10** (`lem:route`). Let `γ_1, …, γ_n` be positive real roots of `E` (a basis of `ℤⁿ`, which is
implied by the next hypothesis) with `(χ_E(γ_p, γ_q))` upper unitriangular, let `i < k < j` with
`χ_E(γ_i, γ_j) > 0`, and let `γ` be the one of `γ_i, γ_j` with the smaller `ψ`-value (they differ).
Then `(γ, γ_k)_E ≥ 0`. -/
theorem lemma_5_10 {γ : Fin n → Vec n} (hroot : ∀ a, IsRealRoot (E + Eᵀ) (γ a))
    (hpos : ∀ a, Nonneg (γ a)) (hgram : IsUnitri (gram E γ)) {ψ : Fin n → ℝ} (hψ : ∀ i, 0 < ψ i)
    {i k j : Fin n} (hik : i < k) (hkj : k < j) (hc : 0 < chi E (γ i) (γ j)) :
    ev ψ (γ i) ≠ ev ψ (γ j) ∧
      (ev ψ (γ i) < ev ψ (γ j) → 0 ≤ pair E (γ i) (γ k)) ∧
      (ev ψ (γ j) < ev ψ (γ i) → 0 ≤ pair E (γ j) (γ k)) := by
  have hroot' : ∀ a, IsRealRoot (cartan (Eᵀ - E)) (γ a) := fun a => by rw [hE.cartan_eq]; exact hroot a
  have hgram' : IsUnitri (Matrix.of fun a b => bil (companion (Eᵀ - E)) (γ a) (γ b)) := by
    rw [hE.companion_eq]; exact hgram
  have hc' : 0 < bil (companion (Eᵀ - E)) (γ i) (γ j) := by rw [hE.companion_eq]; exact hc
  obtain ⟨r1, r2⟩ := QuiverMutation.DyadicDescent.route_lemma hE.skew hE.upper hroot' hpos hgram' hψ
    hik hkj hc'
  rw [hE.companion_eq] at r1 r2
  have hij : i < j := lt_trans hik hkj
  have hpij : pair E (γ i) (γ j) = chi E (γ i) (γ j) := by
    rw [pair_eq_chi_add]; have := hgram.lower j i hij; simp only [gram_apply] at this; rw [this]; ring
  refine ⟨(lemma_5_9 hE (hroot i) (hroot j) (hpos i) (hpos j)
      (linIndep_of_gram hgram (ne_of_lt hij)) hψ (by rw [hpij]; exact hc)).2,
    fun h => ?_, fun h => ?_⟩
  · have := r1 h
    rw [pair_eq_chi_add]
    have := hgram.lower k i hik; simp only [gram_apply] at this; rw [this]
    simp only [bil] at *; unfold chi; linarith
  · have := r2 h
    rw [pair_eq_chi_add]
    have := hgram.lower j k hkj; simp only [gram_apply] at this; rw [this]
    simp only [bil] at *; unfold chi; linarith

end Roots

/-! ### Lemma 5.10 (b) and the three-root lemma -/

section Three

variable {E : Mat n} (hE : IsEuler E) {ψ : Fin n → ℝ} (hψ : ∀ i, 0 < ψ i)
include hE hψ

/-- **Lemma 5.10 (b)** (prover eq. (3)). In a positive basis (`γ_a` positive real roots of `E`, upper
unitriangular `χ_E`-matrix), if `γ_k` lies strictly between `γ_i` and `γ_j` in slot order (either order) and
`(γ_i, γ_k) < 0`, `(γ_k, γ_j) < 0`, then `(γ_i, γ_j) ≤ 0`. (A positive contact would contradict the route
lemma for whichever of `γ_i, γ_j` has the smaller `ψ`-value.) -/
theorem lemma_5_10_b {γ : Fin n → Vec n} (hroot : ∀ a, IsRealRoot (E + Eᵀ) (γ a))
    (hpos : ∀ a, Nonneg (γ a)) (hgram : IsUnitri (gram E γ)) {i k j : Fin n}
    (hbet : (i < k ∧ k < j) ∨ (j < k ∧ k < i)) (hik : pair E (γ i) (γ k) < 0)
    (hkj : pair E (γ k) (γ j) < 0) : pair E (γ i) (γ j) ≤ 0 := by
  by_contra hc
  push Not at hc
  rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hij : i < j := lt_trans h1 h2
    have hchi : chi E (γ i) (γ j) = pair E (γ i) (γ j) := by
      rw [pair_eq_chi_add]; have := hgram.lower j i hij; simp only [gram_apply] at this; rw [this]; ring
    obtain ⟨hne, r1, r2⟩ := lemma_5_10 hE hroot hpos hgram hψ h1 h2 (by rw [hchi]; exact hc)
    rcases lt_or_gt_of_ne hne with h | h
    · have := r1 h; omega
    · have := r2 h; rw [pair_comm] at this; omega
  · have hji : j < i := lt_trans h1 h2
    have hchi : chi E (γ j) (γ i) = pair E (γ i) (γ j) := by
      rw [pair_comm, pair_eq_chi_add]; have := hgram.lower i j hji; simp only [gram_apply] at this
      rw [this]; ring
    obtain ⟨hne, r1, r2⟩ := lemma_5_10 hE hroot hpos hgram hψ h1 h2 (by rw [hchi]; exact hc)
    rcases lt_or_gt_of_ne hne with h | h
    · have := r1 h; rw [pair_comm] at this; omega
    · have := r2 h; omega

/-- A *positive basis*: positive real roots of `E` (in slot order) with upper unitriangular `χ_E`-matrix. -/
def PosBasis (E : Mat n) (γ : Fin n → Vec n) : Prop :=
  (∀ a, IsRealRoot (E + Eᵀ) (γ a)) ∧ (∀ a, Nonneg (γ a)) ∧ IsUnitri (gram E γ)

omit hψ in
lemma sv_root {u v : Vec n} (hu : IsRealRoot (E + Eᵀ) u) (hv : IsRealRoot (E + Eᵀ) v) :
    IsRealRoot (E + Eᵀ) (sv E u v) := by
  have := (hu.reflMat_isW hE.cartanLike).isRealRoot hv
  rw [reflMat_mulVec] at this
  exact this

omit hψ in
/-- Orienting one vector of a family of real roots (the others positive) to a positive root. -/
lemma pb_orient {F : Fin n → Vec n} (hroot : ∀ a, IsRealRoot (E + Eᵀ) (F a)) {b : Fin n}
    (hpos : ∀ a, a ≠ b → Nonneg (F a)) (hg : IsUnitri (gram E F)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ PosBasis E (Function.update F b (ε • F b)) := by
  rcases (realRoot_sign hE (hroot b)).1 with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [one_smul, Function.update_eq_self]
    refine ⟨hroot, fun a => ?_, hg⟩
    by_cases hab : a = b
    · subst hab; exact h
    · exact hpos a hab
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [neg_one_smul]
    refine ⟨fun a => ?_, fun a => ?_, unitri_neg hg b⟩
    · by_cases hab : a = b
      · subst hab; rw [Function.update_self]; exact IsRealRoot.neg hE.cartanLike (hroot a)
      · rw [Function.update_of_ne hab]; exact hroot a
    · by_cases hab : a = b
      · subst hab; rw [Function.update_self]; intro i; simp only [Pi.neg_apply]; linarith [h i]
      · rw [Function.update_of_ne hab]; exact hpos a hab

omit hψ in
/-- An exchange `(v, w) ↦ (w, ±s_w(v))` of neighbours in a positive basis, oriented to a positive basis. -/
lemma pb_exch_right {γ : Fin n → Vec n} (h : PosBasis E γ) {a b : Fin n} (hab : b.val = a.val + 1) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      PosBasis E (Function.update (Function.update γ a (γ b)) b (ε • sv E (γ b) (γ a))) := by
  obtain ⟨hroot, hpos, hg⟩ := h
  have hne : a ≠ b := fin_ne_of_succ hab
  set F := Function.update (Function.update γ a (γ b)) b (sv E (γ b) (γ a)) with hF
  have hgF : IsUnitri (gram E F) := (Exch.right (U := E) γ a b hab).unitri hg
  have hrF : ∀ i, IsRealRoot (E + Eᵀ) (F i) := by
    intro i
    by_cases hib : i = b
    · subst hib; simp only [F, Function.update_self]; exact sv_root hE (hroot _) (hroot _)
    · by_cases hia : i = a
      · subst hia; simp only [F, Function.update_of_ne hib, Function.update_self]; exact hroot _
      · simp only [F, Function.update_of_ne hib, Function.update_of_ne hia]; exact hroot _
  have hpF : ∀ i, i ≠ b → Nonneg (F i) := by
    intro i hib
    by_cases hia : i = a
    · subst hia; simp only [F, Function.update_of_ne hib, Function.update_self]; exact hpos _
    · simp only [F, Function.update_of_ne hib, Function.update_of_ne hia]; exact hpos _
  obtain ⟨ε, hε, hP⟩ := pb_orient hE hrF hpF hgF
  refine ⟨ε, hε, ?_⟩
  have e : Function.update F b (ε • F b) =
      Function.update (Function.update γ a (γ b)) b (ε • sv E (γ b) (γ a)) := by
    simp only [F, Function.update_self, Function.update_idem]
  rwa [e] at hP

omit hψ in
/-- An exchange `(v, w) ↦ (±s_v(w), v)` of neighbours in a positive basis, oriented to a positive basis. -/
lemma pb_exch_left {γ : Fin n → Vec n} (h : PosBasis E γ) {a b : Fin n} (hab : b.val = a.val + 1) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      PosBasis E (Function.update (Function.update γ a (ε • sv E (γ a) (γ b))) b (γ a)) := by
  obtain ⟨hroot, hpos, hg⟩ := h
  have hne : a ≠ b := fin_ne_of_succ hab
  set F := Function.update (Function.update γ a (sv E (γ a) (γ b))) b (γ a) with hF
  have hgF : IsUnitri (gram E F) := (Exch.left (U := E) γ a b hab).unitri hg
  have hFa : F a = sv E (γ a) (γ b) := by simp only [F, Function.update_of_ne hne, Function.update_self]
  have hrF : ∀ i, IsRealRoot (E + Eᵀ) (F i) := by
    intro i
    by_cases hib : i = b
    · subst hib; simp only [F, Function.update_self]; exact hroot _
    · by_cases hia : i = a
      · subst hia; rw [hFa]; exact sv_root hE (hroot _) (hroot _)
      · simp only [F, Function.update_of_ne hib, Function.update_of_ne hia]; exact hroot _
  have hpF : ∀ i, i ≠ a → Nonneg (F i) := by
    intro i hia
    by_cases hib : i = b
    · subst hib; simp only [F, Function.update_self]; exact hpos _
    · simp only [F, Function.update_of_ne hib, Function.update_of_ne hia]; exact hpos _
  obtain ⟨ε, hε, hP⟩ := pb_orient hE hrF hpF hgF
  refine ⟨ε, hε, ?_⟩
  have e : Function.update F a (ε • F a) =
      Function.update (Function.update γ a (ε • sv E (γ a) (γ b))) b (γ a) := by
    rw [hFa]; simp only [F]; rw [Function.update_comm hne.symm, Function.update_idem]
  rwa [e] at hP

omit hψ in
/-- Moving `γ_q` down to the slot just after `p` (`p < q`) by exchanges with sign changes; the slots up to `p`
keep their vectors. -/
lemma pb_move_fwd {p : Fin n} : ∀ (k : ℕ) (γ : Fin n → Vec n) (q : Fin n), q.val = p.val + 1 + k →
    PosBasis E γ → ∃ γ', PosBasis E γ' ∧ (∀ i : Fin n, i.val ≤ p.val → γ' i = γ i) ∧
      ∃ p1 : Fin n, p1.val = p.val + 1 ∧ γ' p1 = γ q := by
  intro k
  induction k with
  | zero => intro γ q hq h; exact ⟨γ, h, fun _ _ => rfl, q, by omega, rfl⟩
  | succ k ih =>
    intro γ q hq h
    have hqn := q.isLt
    set q' : Fin n := ⟨q.val - 1, by omega⟩ with hq'
    have hab : q.val = q'.val + 1 := by simp only [q']; omega
    obtain ⟨ε, -, hF⟩ := pb_exch_right hE h hab
    obtain ⟨γ', h', hle, p1, hp1, hγ'⟩ := ih _ q' (by simp only [q']; omega) hF
    refine ⟨γ', h', fun i hi => ?_, p1, hp1, ?_⟩
    · have h1 : i ≠ q := by intro e; rw [e] at hi; omega
      have h2 : i ≠ q' := by intro e; rw [e] at hi; simp only [q'] at hi; omega
      rw [hle i hi, Function.update_of_ne h1, Function.update_of_ne h2]
    · rw [hγ', Function.update_of_ne (fin_ne_of_succ hab), Function.update_self]

omit hψ in
/-- Moving `γ_q` up to the slot just before `p` (`q < p`) by exchanges with sign changes; the slots from `p`
on keep their vectors. -/
lemma pb_move_bwd {p : Fin n} : ∀ (k : ℕ) (γ : Fin n → Vec n) (q : Fin n), p.val = q.val + 1 + k →
    PosBasis E γ → ∃ γ', PosBasis E γ' ∧ (∀ i : Fin n, p.val ≤ i.val → γ' i = γ i) ∧
      ∃ p1 : Fin n, p.val = p1.val + 1 ∧ γ' p1 = γ q := by
  intro k
  induction k with
  | zero => intro γ q hq h; exact ⟨γ, h, fun _ _ => rfl, q, by omega, rfl⟩
  | succ k ih =>
    intro γ q hq h
    have hpn := p.isLt
    set q' : Fin n := ⟨q.val + 1, by omega⟩ with hq'
    have hab : q'.val = q.val + 1 := rfl
    obtain ⟨ε, -, hF⟩ := pb_exch_left hE h hab
    obtain ⟨γ', h', hle, p1, hp1, hγ'⟩ := ih _ q' (by simp only [q']; omega) hF
    refine ⟨γ', h', fun i hi => ?_, p1, hp1, ?_⟩
    · have h1 : i ≠ q' := by intro e; rw [e] at hi; simp only [q'] at hi; omega
      have h2 : i ≠ q := by intro e; rw [e] at hi; omega
      rw [hle i hi, Function.update_of_ne h1, Function.update_of_ne h2]
    · rw [hγ', Function.update_self]

omit hψ in
/-- A counterexample to the three-root lemma, at slots `a, p, q` of a positive basis `γ`: `γ_p` strictly
between `γ_a` and `γ_q`, `(γ_a, γ_p) = -d < 0`, `(γ_a, γ_q) = -e < 0`, `d ≤ 2e`, `ψ(γ_q) < ψ(γ_p)`, and
`(γ_p, γ_q) ≥ 3`. -/
def CE (E : Mat n) (ψ : Fin n → ℝ) (γ : Fin n → Vec n) (a p q : Fin n) : Prop :=
  PosBasis E γ ∧ ((a < p ∧ p < q) ∨ (q < p ∧ p < a)) ∧ pair E (γ a) (γ p) < 0 ∧
    pair E (γ a) (γ q) < 0 ∧ -pair E (γ a) (γ p) ≤ -(2 * pair E (γ a) (γ q)) ∧
    ev ψ (γ q) < ev ψ (γ p) ∧ 3 ≤ pair E (γ p) (γ q)

/-- After moving `Q` next to `P` and exchanging them (`P ↦ ±(P - cQ)` at slot `r`, `Q` at slot `p`), either
`(3)` is violated (`P - cQ` positive), or the triple `A, Q, cQ - P` is a counterexample. -/
lemma ce_after {γ : Fin n → Vec n} (h : PosBasis E γ) {a p r : Fin n}
    (hord : (a < p ∧ p < r) ∨ (r < p ∧ p < a)) {A P Q : Vec n} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (ha : γ a = A) (hp : γ p = Q) (hr : γ r = ε • sv E Q P)
    (hP : IsRealRoot (E + Eᵀ) P) (hQ : IsRealRoot (E + Eᵀ) Q)
    (_hAP : pair E A P < 0) (hAQ : pair E A Q < 0) (hde : -pair E A P ≤ -(2 * pair E A Q))
    (hPQ : ev ψ Q < ev ψ P) (hc : 3 ≤ pair E P Q) (hQ0 : 0 < ev ψ Q)
    (hgap : (pair E P Q : ℝ) * ev ψ P * ev ψ Q < ev ψ P ^ 2 + ev ψ Q ^ 2) :
    CE E ψ γ a p r := by
  obtain ⟨hroot, hpos, hgram⟩ := h
  set c := pair E P Q with hcdef
  have hsv : sv E Q P = P - c • Q := by unfold sv; rw [pair_comm]
  have hQQ : pair E Q Q = 2 := IsRealRoot.bil_self hE.cartanLike hQ
  have hR0 : IsRealRoot (E + Eᵀ) (P - c • Q) := by rw [← hsv]; exact sv_root hE hQ hP
  have hevR : ev ψ (P - c • Q) = ev ψ P - c * ev ψ Q := by
    rw [sub_eq_add_neg, ev_add, ← neg_smul, ev_smul]; push_cast; ring
  have hr0 : 0 < ev ψ (γ r) := ev_pos_of_root hE hψ (hroot r) (hpos r)
  rw [hr, hsv, ev_smul, hevR] at hr0
  have hpQR : pair E Q (P - c • Q) = -c := by
    rw [pair_sub_right, pair_smul_right, hQQ, pair_comm E Q P, ← hcdef]; ring
  have hpAR : pair E A (P - c • Q) = pair E A P - c * pair E A Q := by
    rw [pair_sub_right, pair_smul_right]
  have hcy : 0 ≤ (c - 3) * (-pair E A Q) := mul_nonneg (by omega) (by omega)
  rcases hε with rfl | rfl
  · -- `ε = 1`: `R = P - cQ` lies beyond `Q`, with `(A, Q) < 0`, `(Q, R) < 0` but `(A, R) > 0`
    exfalso
    have hb := lemma_5_10_b hE hψ hroot hpos hgram (i := a) (k := p) (j := r) hord
      (by rw [ha, hp]; exact hAQ) (by rw [hp, hr, one_smul, hsv, hpQR]; omega)
    rw [ha, hr, one_smul, hsv, hpAR] at hb
    nlinarith
  · -- `ε = -1`: `R = cQ - P` gives a counterexample with middle root `Q`
    have hRdef : γ r = -(P - c • Q) := by rw [hr, hsv, neg_one_smul]
    have hP0 : 0 < ev ψ P := lt_trans hQ0 hPQ
    refine ⟨⟨hroot, hpos, hgram⟩, hord, by rw [ha, hp]; exact hAQ, ?_, ?_, ?_, ?_⟩
    · rw [ha, hRdef, pair_neg_right, hpAR]; nlinarith
    · rw [ha, hp, hRdef, pair_neg_right, hpAR]; nlinarith
    · rw [hp, hRdef, ev_neg, hevR]
      nlinarith [mul_pos hQ0 (sub_pos.2 hPQ)]
    · rw [hp, hRdef, pair_neg_right, hpQR]; omega

/-- **The descent step** of the three-root lemma: a counterexample gives one whose middle root is the old
`γ_q`. -/
lemma ce_step {γ : Fin n → Vec n} {a p q : Fin n} (h : CE E ψ γ a p q) :
    ∃ (γ' : Fin n → Vec n) (a' p' q' : Fin n), CE E ψ γ' a' p' q' ∧ γ' p' = γ q := by
  obtain ⟨⟨hroot, hpos, hgram⟩, hord, hAP, hAQ, hde, hPQ, hc⟩ := h
  have hpq : p ≠ q := by
    rcases hord with ⟨-, h⟩ | ⟨h, -⟩
    · exact ne_of_lt h
    · exact ne_of_gt h
  have hgap := (lemma_5_9 hE (hroot p) (hroot q) (hpos p) (hpos q) (linIndep_of_gram hgram hpq) hψ
    (by omega)).1
  have hQ0 := ev_pos_of_root hE hψ (hroot q) (hpos q)
  rcases hord with ⟨hap, hpq'⟩ | ⟨hqp, hpa⟩
  · have hap' : a.val < p.val := hap
    have hpq'' : p.val < q.val := hpq'
    obtain ⟨γ1, h1, hle, p1, hp1, hγ1⟩ :=
      pb_move_fwd hE (p := p) (q.val - p.val - 1) γ q (by omega) ⟨hroot, hpos, hgram⟩
    obtain ⟨ε, hε, h2⟩ := pb_exch_right hE h1 (a := p) (b := p1) hp1
    have hp1ne : p ≠ p1 := fin_ne_of_succ hp1
    have ha1 : a ≠ p1 := by intro e; rw [e] at hap'; omega
    have ha2 : a ≠ p := ne_of_lt hap
    have hpp1 : p < p1 := by show p.val < p1.val; omega
    refine ⟨_, a, p, p1, ce_after hE hψ h2 (Or.inl ⟨hap, hpp1⟩) hε ?_ ?_ ?_ (hroot p) (hroot q)
      hAP hAQ hde hPQ hc hQ0 hgap, ?_⟩
    · rw [Function.update_of_ne ha1, Function.update_of_ne ha2, hle a hap'.le]
    · rw [Function.update_of_ne hp1ne, Function.update_self, hγ1]
    · rw [Function.update_self, hγ1, hle p le_rfl]
    · rw [Function.update_of_ne hp1ne, Function.update_self, hγ1]
  · have hqp' : q.val < p.val := hqp
    have hpa' : p.val < a.val := hpa
    obtain ⟨γ1, h1, hle, p1, hp1, hγ1⟩ :=
      pb_move_bwd hE (p := p) (p.val - q.val - 1) γ q (by omega) ⟨hroot, hpos, hgram⟩
    obtain ⟨ε, hε, h2⟩ := pb_exch_left hE h1 (a := p1) (b := p) hp1
    have hp1ne : p1 ≠ p := fin_ne_of_succ hp1
    have ha1 : a ≠ p1 := by intro e; rw [e] at hpa'; omega
    have ha2 : a ≠ p := ne_of_gt hpa
    have hpp1 : p1 < p := by show p1.val < p.val; omega
    refine ⟨_, a, p, p1, ce_after hE hψ h2 (Or.inr ⟨hpp1, hpa⟩) hε ?_ ?_ ?_ (hroot p) (hroot q)
      hAP hAQ hde hPQ hc hQ0 hgap, ?_⟩
    · rw [Function.update_of_ne ha2, Function.update_of_ne ha1, hle a hpa'.le]
    · rw [Function.update_self, hγ1]
    · rw [Function.update_of_ne hp1ne, Function.update_self, hγ1, hle p le_rfl]
    · rw [Function.update_self, hγ1]

omit hE in
/-- A nonnegative integer vector of `ψ`-value at most `V` lies in the box `0 ≤ r_i ≤ ⌈V / ψ_i⌉`. -/
lemma mem_box {r : Vec n} (hr : Nonneg r) {V : ℝ} (hV : ev ψ r ≤ V) :
    r ∈ Finset.Icc (0 : Fin n → ℤ) (fun i => ⌈V / ψ i⌉) := by
  rw [Finset.mem_Icc]
  refine ⟨fun i => hr i, fun i => ?_⟩
  have h1 : ψ i * r i ≤ ev ψ r := by
    unfold ev
    exact Finset.single_le_sum (f := fun j => ψ j * (r j : ℝ))
      (fun j _ => mul_nonneg (hψ j).le (by exact_mod_cast hr j)) (Finset.mem_univ i)
  have h2 : (r i : ℝ) ≤ V / ψ i := by rw [le_div_iff₀ (hψ i)]; linarith
  have h3 := h2.trans (Int.le_ceil (V / ψ i))
  exact_mod_cast h3

/-- The number of vectors of the box of bound `V` whose `ψ`-value is below that of `r` (a natural-number
measure that decreases with the `ψ`-value). -/
noncomputable def muBox (ψ : Fin n → ℝ) (V : ℝ) (r : Vec n) : ℕ :=
  ((Finset.Icc (0 : Fin n → ℤ) (fun i => ⌈V / ψ i⌉)).filter (fun s => ev ψ s < ev ψ r)).card

omit hE in
lemma muBox_lt {V : ℝ} {p q : Vec n} (hq : Nonneg q) (hqp : ev ψ q < ev ψ p) (hqV : ev ψ q ≤ V) :
    muBox ψ V q < muBox ψ V p := by
  unfold muBox
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨q, ?_, ?_⟩
    · rw [Finset.mem_filter]; exact ⟨mem_box hψ hq hqV, hqp⟩
    · rw [Finset.mem_filter]; exact fun h => lt_irrefl _ h.2
  · intro s hs; rw [Finset.mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.trans hqp⟩

/-- There is no counterexample (induction on the measure `muBox`). -/
lemma no_ce (V : ℝ) : ∀ N : ℕ, ∀ (γ : Fin n → Vec n) (a p q : Fin n), CE E ψ γ a p q →
    ev ψ (γ p) ≤ V → muBox ψ V (γ p) < N → False := by
  intro N
  induction N with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ N ih =>
    intro γ a p q h hV hN
    obtain ⟨γ', a', p', q', h', hγ'⟩ := ce_step hE hψ h
    have hqp := h.2.2.2.2.2.1
    have hlt := muBox_lt hψ (h.1.2.1 q) hqp (hqp.le.trans hV)
    exact ih γ' a' p' q' h' (by rw [hγ']; exact hqp.le.trans hV) (by rw [hγ']; omega)

/-- **Lemma 5.10 (c)** (three-root lemma; prover §3). In a positive basis (`γ_a` positive real roots of `E`
with upper unitriangular `χ_E`-matrix, `ψ > 0`), let `A = γ_a, P = γ_p, Q = γ_q` with `P` strictly between
`A` and `Q` in slot order (either order), `(A, P) = -d`, `(A, Q) = -e`, `0 < d ≤ 2e`, and `ψ(P) > ψ(Q)`.
Then `(P, Q) ≤ 2`. -/
theorem lemma_5_10_c {γ : Fin n → Vec n} (hroot : ∀ a, IsRealRoot (E + Eᵀ) (γ a))
    (hpos : ∀ a, Nonneg (γ a)) (hgram : IsUnitri (gram E γ)) {a p q : Fin n}
    (hbet : (a < p ∧ p < q) ∨ (q < p ∧ p < a)) {d e : ℤ} (hd : pair E (γ a) (γ p) = -d)
    (he : pair E (γ a) (γ q) = -e) (hd0 : 0 < d) (hde : d ≤ 2 * e)
    (hpq : ev ψ (γ q) < ev ψ (γ p)) : pair E (γ p) (γ q) ≤ 2 := by
  by_contra hc
  push Not at hc
  exact no_ce hE hψ (ev ψ (γ p)) _ γ a p q
    ⟨⟨hroot, hpos, hgram⟩, hbet, by omega, by omega, by omega, hpq, by omega⟩ le_rfl (Nat.lt_succ_self _)

end Three

end QuiverMutation.Paper

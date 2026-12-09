import QuiverMutation.SkewUG.Unfold
import QuiverMutation.Skew.UnfoldS

/-!
# Real roots of a symmetrizable GCM over a general index type (SKEWUG, M4)

For `SGCM C e` (`C` a symmetrizable GCM over a finite type `ι`, symmetrizer `e`), with Kac's simple
reflections `r_i v = v - (C v)_i e_i` (`rr`) and the invariant form `Q_E = UGFinite.Q (DA C e)`:

* `IsRR C`: the real roots, the orbit of the simple vectors under the simple reflections;
* `Q_rr`: the form is invariant; `IsRR.len`: `Q_E(v,v) = 2 e_k` and `e_k ∣ Q_E(v, x)` for all `x`
  (coroot integrality);
* `IsRR.prim`: a real root is never `m • u` with `m ≥ 2` (the Weyl group acts by integer matrices);
* **`IsRR.sign`**: every real root is `≥ 0` or `≤ 0` (Kac). Transported from the M0 theorem
  `Skew.realRootS_sign` (stated for `cartan B` over `Fin n`) through an equivalence `ι ≃ Fin n`.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Kac's simple reflection `r_i v = v - (C v)_i e_i`. -/
def rr (C : Matrix ι ι ℤ) (i : ι) (v : ι → ℤ) : ι → ℤ := v - (∑ k, C i k * v k) • UGFinite.e i

/-- Real roots: the orbit of the simple vectors under the simple reflections. -/
inductive IsRR (C : Matrix ι ι ℤ) : (ι → ℤ) → Prop
  | simple (i : ι) : IsRR C (UGFinite.e i)
  | refl (i : ι) {v : ι → ℤ} : IsRR C v → IsRR C (rr C i v)

variable {C : Matrix ι ι ℤ} {e : ι → ℤ}

lemma e_apply (i k : ι) : UGFinite.e i k = if k = i then 1 else 0 := by
  simp [UGFinite.e, Pi.single_apply]

lemma rr_apply (i : ι) (v : ι → ℤ) (k : ι) :
    rr C i v k = v k - (∑ l, C i l * v l) * (if k = i then 1 else 0) := by
  simp [rr, e_apply]

lemma rr_apply_ne (i : ι) (v : ι → ℤ) {k : ι} (hk : k ≠ i) : rr C i v k = v k := by
  simp [rr_apply, hk]

lemma sum_C_e (i j : ι) : ∑ k, C i k * UGFinite.e j k = C i j := by
  simp [e_apply]

lemma rr_add (i : ι) (x y : ι → ℤ) : rr C i (x + y) = rr C i x + rr C i y := by
  funext k; simp only [rr_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

lemma rr_smul (i : ι) (c : ℤ) (x : ι → ℤ) : rr C i (c • x) = c • rr C i x := by
  funext k
  simp only [rr_apply, Pi.smul_apply, smul_eq_mul]
  rw [show ∑ l, C i l * (c * x l) = c * ∑ l, C i l * x l by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring]
  ring

lemma rr_rr (h : SGCM C e) (i : ι) (v : ι → ℤ) : rr C i (rr C i v) = v := by
  have hs : ∑ l, C i l * rr C i v l = -∑ l, C i l * v l := by
    simp only [rr_apply, mul_sub, Finset.sum_sub_distrib]
    have : ∑ l, C i l * ((∑ m, C i m * v m) * if l = i then 1 else 0) = 2 * ∑ m, C i m * v m := by
      simp [h.diag]
    rw [this]; ring
  funext k
  rw [rr_apply, hs, rr_apply]; ring

lemma rr_e (h : SGCM C e) (i : ι) : rr C i (UGFinite.e i) = -UGFinite.e i := by
  funext k
  rw [rr_apply, sum_C_e, h.diag]
  simp [e_apply]; split_ifs <;> norm_num

/-! ### The invariant form -/

lemma Q_symm' (h : SGCM C e) (x y : ι → ℤ) : Q (DA C e) x y = Q (DA C e) y x := by
  unfold Q
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.DA_symm j i]; ring

lemma Q_add_left' (M : Matrix ι ι ℤ) (x y z : ι → ℤ) : Q M (x + y) z = Q M x z + Q M y z := by
  simp only [Q, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma Q_add_right' (M : Matrix ι ι ℤ) (x y z : ι → ℤ) : Q M x (y + z) = Q M x y + Q M x z := by
  simp only [Q, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma Q_smul_left' (M : Matrix ι ι ℤ) (c : ℤ) (x y : ι → ℤ) : Q M (c • x) y = c * Q M x y := by
  simp only [Q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Q_smul_right' (M : Matrix ι ι ℤ) (c : ℤ) (x y : ι → ℤ) : Q M x (c • y) = c * Q M x y := by
  simp only [Q, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma Q_sub_left' (M : Matrix ι ι ℤ) (x y z : ι → ℤ) : Q M (x - y) z = Q M x z - Q M y z := by
  simp only [Q, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma Q_sub_right' (M : Matrix ι ι ℤ) (x y z : ι → ℤ) : Q M x (y - z) = Q M x y - Q M x z := by
  simp only [Q, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- `Q_E(e_i, x) = e_i (C x)_i`. -/
lemma Q_e_left' (i : ι) (x : ι → ℤ) : Q (DA C e) (UGFinite.e i) x = e i * ∑ k, C i k * x k := by
  simp [Q, e_apply, DA, Finset.mul_sum, mul_assoc]

lemma Q_e_e' (h : SGCM C e) (i : ι) : Q (DA C e) (UGFinite.e i) (UGFinite.e i) = 2 * e i := by
  rw [Q_e_left', sum_C_e, h.diag]; ring

lemma Q_rr_right (h : SGCM C e) (i : ι) (x y : ι → ℤ) :
    Q (DA C e) x (rr C i y) = Q (DA C e) x y - (∑ k, C i k * y k) * Q (DA C e) x (UGFinite.e i) := by
  rw [rr, Q_sub_right', Q_smul_right']

/-- **Invariance of the form** under simple reflections. -/
lemma Q_rr (h : SGCM C e) (i : ι) (x y : ι → ℤ) :
    Q (DA C e) (rr C i x) (rr C i y) = Q (DA C e) x y := by
  rw [Q_rr_right h, rr, Q_sub_left', Q_smul_left', Q_sub_left', Q_smul_left', Q_e_e' h,
    Q_symm' h x (UGFinite.e i)]
  simp only [Q_e_left']
  ring

lemma Q_rr_left (h : SGCM C e) (i : ι) (x y : ι → ℤ) :
    Q (DA C e) (rr C i x) y = Q (DA C e) x (rr C i y) := by
  conv_lhs => rw [← rr_rr h i y]
  rw [Q_rr h]

/-! ### Properties of real roots -/

/-- Norm and coroot integrality: `Q_E(v,v) = 2 e_k` and `e_k ∣ Q_E(v,x)`. -/
lemma IsRR.len (h : SGCM C e) {v : ι → ℤ} (hv : IsRR C v) :
    ∃ k, Q (DA C e) v v = 2 * e k ∧ ∀ x, e k ∣ Q (DA C e) v x := by
  induction hv with
  | simple i => exact ⟨i, Q_e_e' h i, fun x => by rw [Q_e_left']; exact Dvd.intro _ rfl⟩
  | refl i _ ih =>
    obtain ⟨k, hk1, hk2⟩ := ih
    refine ⟨k, by rw [Q_rr h, hk1], fun x => ?_⟩
    rw [Q_rr_left h]; exact hk2 _

lemma IsRR.ne_zero (h : SGCM C e) {v : ι → ℤ} (hv : IsRR C v) : v ≠ 0 := by
  rintro rfl
  obtain ⟨k, hk, -⟩ := hv.len h
  have := h.pos k
  simp [Q] at hk; omega

/-- **Primitivity.** A real root is not a multiple `m • u` with `m ≥ 2`. -/
lemma IsRR.prim (h : SGCM C e) {v : ι → ℤ} (hv : IsRR C v) {m : ℤ} (hm : 2 ≤ m) (u : ι → ℤ) :
    v ≠ m • u := by
  induction hv generalizing u with
  | simple i =>
    intro hc
    have := congr_fun hc i
    simp only [e_apply, Pi.smul_apply, smul_eq_mul] at this
    have h1 : m ∣ 1 := ⟨u i, this⟩
    have := Int.le_of_dvd one_pos h1
    omega
  | refl i _ ih =>
    intro hc
    apply ih (rr C i u)
    rw [← rr_smul, ← hc, rr_rr h]

/-! ### Transport to `Fin n` and Kac's positivity theorem -/

section Transport

variable (C) (σ : ι ≃ Fin (Fintype.card ι))

/-- A skew-symmetrizable `B` over `Fin n` with `cartan B = C` (reindexed by `σ`). -/
def Bof : Mat (Fintype.card ι) := fun a b =>
  if a < b then -C (σ.symm a) (σ.symm b) else if b < a then C (σ.symm a) (σ.symm b) else 0

variable {C}

lemma cartan_Bof (h : SGCM C e) (a b : Fin (Fintype.card ι)) :
    cartan (Bof C σ) a b = C (σ.symm a) (σ.symm b) := by
  unfold cartan Bof
  by_cases hab : a = b
  · subst hab; simp [h.diag]
  · rw [if_neg hab]
    have hne : σ.symm a ≠ σ.symm b := fun h' => hab (σ.symm.injective h')
    have hle := h.off _ _ hne
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · rw [if_pos hlt, abs_neg, abs_of_nonpos hle, neg_neg]
    · rw [if_neg (not_lt.2 hlt.le), if_pos hlt, abs_of_nonpos hle, neg_neg]

lemma isSymz_Bof (h : SGCM C e) : SignCohSym.IsSymz (e ∘ σ.symm) (Bof C σ) := by
  refine ⟨fun i => h.pos _, fun a b => ?_⟩
  simp only [Function.comp, Bof]
  have hs := h.sym (σ.symm a) (σ.symm b)
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [if_pos hab, if_neg (not_lt.2 hab.le), if_pos hab]; linarith
  · simp
  · rw [if_neg (not_lt.2 hab.le), if_pos hab, if_pos hab]; linarith

lemma comp_e (i : ι) : UGFinite.e i ∘ σ.symm = simple (σ i) := by
  funext b
  simp only [Function.comp, e_apply, simple, Pi.single_apply]
  congr 1
  exact propext ⟨fun h' => by rw [← h', Equiv.apply_symm_apply], fun h' => by rw [h', Equiv.symm_apply_apply]⟩

lemma comp_rr (h : SGCM C e) (i : ι) (v : ι → ℤ) :
    rr C i v ∘ σ.symm = reflMat (cartan (Bof C σ)) (simple (σ i)) *ᵥ (v ∘ σ.symm) := by
  rw [show reflMat (cartan (Bof C σ)) (simple (σ i)) = Kac.r (cartan (Bof C σ)) (σ i) from rfl,
    Kac.r_mulVec]
  have hsum : (cartan (Bof C σ) *ᵥ (v ∘ σ.symm)) (σ i) = ∑ k, C i k * v k := by
    simp only [Matrix.mulVec, dotProduct, cartan_Bof σ h, Equiv.symm_apply_apply, Function.comp]
    exact Equiv.sum_comp σ.symm (fun k => C i k * v k)
  rw [hsum, ← comp_e σ i]
  funext b
  simp [rr]

lemma isRealRoot_comp (h : SGCM C e) {v : ι → ℤ} (hv : IsRR C v) :
    IsRealRoot (cartan (Bof C σ)) (v ∘ σ.symm) := by
  induction hv with
  | simple i => rw [comp_e]; exact IsRealRoot.simple _
  | refl i _ ih => rw [comp_rr σ h]; exact IsRealRoot.reflect _ ih

end Transport

/-- **Kac's theorem** (Kac, *Infinite dimensional Lie algebras*, §5.1, symmetrizable case): every real root of
a symmetrizable GCM is `≥ 0` or `≤ 0`. -/
theorem IsRR.sign (h : SGCM C e) {v : ι → ℤ} (hv : IsRR C v) : (∀ i, 0 ≤ v i) ∨ (∀ i, v i ≤ 0) := by
  set σ := Fintype.equivFin ι
  rcases Skew.realRootS_sign (isSymz_Bof σ h) (isRealRoot_comp σ h hv) with hp | hn
  · left; intro i; have := hp (σ i); simpa using this
  · right; intro i; have := hn (σ i); simpa using this

end SkewUG

end QuiverMutation

import QuiverMutation.Paper.Leaf.Defs
import QuiverMutation.Comb.Reroot

/-!
# Paper §7 (leaf reduction): re-rooting and the row criterion

`docs/dyadic-descent/leaf/LEAN-ROUTE.md` §1 steps 2–3. Let `B⁰` be skew and upper labelled,
`U = companion B⁰`, `Φ = coxeter B⁰`, `d_a(ks) = dvec B⁰ ks a` (the right `χ₀`-dual basis of the
`c`-vectors), `[P_i] = projClass B⁰ i`.

* `rowGood_of_dvec` (**row criterion**): `d_a = ±[P_i]` forces row `i` of `C` to be `±e_aᵀ`
  (`χ₀([P_i], c_b) = (c_b)_i` and `χ₀(d_a, c_b) = δ_ab`).
* `good_of_tauD`, `good_of_tauInvD` (**re-rooting**): source rounds do not change the exchange matrix
  and act on `d`-vectors by the class-level `τ_C^{±1}` (`tauD`, `tauInvD`); so if an iterate of `d_a`
  is `±[P_i]`, some path to the same exchange matrix has a row `±e_aᵀ` in `C`.
* `fwd_orbit`, `bwd_orbit`: if no iterate is `±[P_i]`, then `tauD^m d_a = Φ^m d_a` and
  `tauInvD^m d_a = Φ^{-m} d_a` are nonpositive real roots.
* `cartan_mulVec_sum_of_periodic`: if `Φ^p y = y` (`p ≥ 1`) then `z = Σ_{i<p} Φ^i y` is radical.
-/

namespace QuiverMutation.Paper.Leaf

open Matrix

variable {n : ℕ}

/-- Row `i` of the `C`-matrix of `seedOf B0 ks` is `ε e_aᵀ` with `ε = ±1`, for some `i`. -/
def RowGood (B0 : Mat n) (ks : List (Fin n)) (a : Fin n) : Prop :=
  ∃ (i : Fin n) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ ∀ b, (seedOf B0 ks).C i b = if b = a then ε else 0

/-- Some path `ks'` with the same exchange matrix as `ks` has a row `±e_aᵀ` in its `C`-matrix. -/
def Good (B0 : Mat n) (ks : List (Fin n)) (a : Fin n) : Prop :=
  ∃ ks' : List (Fin n), mutateSeq ks' B0 = mutateSeq ks B0 ∧ RowGood B0 ks' a

/-- The coxeter power `Φ^t`, `t ∈ ℤ`. -/
abbrev cp (B0 : Mat n) (t : ℤ) : Mat n := coxPow (companion_isUnitri B0) t

lemma cp_mul_cp (B0 : Mat n) (s t : ℤ) : cp B0 s * cp B0 t = cp B0 (s + t) := by
  unfold cp coxPow; rw [← Units.val_mul, ← _root_.zpow_add]

lemma cp_mulVec_cp (B0 : Mat n) (s t : ℤ) (x : Vec n) :
    cp B0 s *ᵥ (cp B0 t *ᵥ x) = cp B0 (s + t) *ᵥ x := by
  rw [mulVec_mulVec, cp_mul_cp]

lemma cp_zero (B0 : Mat n) (x : Vec n) : cp B0 0 *ᵥ x = x := by
  simp [cp, coxPow]

section Row

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
include hskew hup

/-- **Row criterion** (LEAN-ROUTE §1 step 2): if `d_a = ε[P_i]` with `ε = ±1`, then row `i` of `C`
is `ε e_aᵀ`. -/
theorem rowGood_of_dvec {ks : List (Fin n)} {a i : Fin n} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : dvec B0 ks a = ε • projClass B0 i) : RowGood B0 ks a := by
  refine ⟨i, ε, hε, fun b => ?_⟩
  have h1 := bil_projClass B0 i ((seedOf B0 ks).cvec b)
  have h2 := bil_dvec_cvec hskew hup ks a b
  rw [h] at h2
  simp only [bil, smul_dotProduct, smul_eq_mul] at h1 h2
  simp only [Seed.cvec] at h1
  rw [h1] at h2
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have : (seedOf B0 ks).C i b = ε * (if a = b then 1 else 0) := by
    rw [← h2, ← mul_assoc, hεε, one_mul]
  rw [this]
  by_cases hab : b = a
  · simp [hab]
  · simp [hab, Ne.symm hab]

/-- **Re-rooting forward**: if `tauD^m d_a = ε[P_i]`, then `Good B0 ks a` (path `srcRep' m ++ ks`). -/
theorem good_of_tauD {ks : List (Fin n)} {a i : Fin n} {m : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : (tauD B0)^[m] (dvec B0 ks a) = ε • projClass B0 i) : Good B0 ks a :=
  ⟨srcRep' n m ++ ks, by rw [mutateSeq_append, mutateSeq_srcRep' hskew hup],
    rowGood_of_dvec hskew hup hε (by rw [dvec_srcRep_append hskew hup]; exact h)⟩

/-- **Re-rooting backward**: if `tauInvD^m d_a = ε[P_i]`, then `Good B0 ks a` (path
`(srcRep' m).reverse ++ ks`). -/
theorem good_of_tauInvD {ks : List (Fin n)} {a i : Fin n} {m : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (h : (tauInvD B0)^[m] (dvec B0 ks a) = ε • projClass B0 i) : Good B0 ks a :=
  ⟨(srcRep' n m).reverse ++ ks, by
    rw [← seedOf_B, ← seedOf_B, seedOf_revRep_append_B hskew hup],
    rowGood_of_dvec hskew hup hε (by rw [dvec_revRep_append hskew hup]; exact h)⟩

/-- No `±[P_i]` on the forward orbit of `d_a`. -/
def AvoidF (B0 : Mat n) (ks : List (Fin n)) (a : Fin n) : Prop :=
  ∀ (m : ℕ) (i : Fin n), (tauD B0)^[m] (dvec B0 ks a) ≠ projClass B0 i ∧
    (tauD B0)^[m] (dvec B0 ks a) ≠ -projClass B0 i

/-- No `±[P_i]` on the backward orbit of `d_a`. -/
def AvoidB (B0 : Mat n) (ks : List (Fin n)) (a : Fin n) : Prop :=
  ∀ (m : ℕ) (i : Fin n), (tauInvD B0)^[m] (dvec B0 ks a) ≠ projClass B0 i ∧
    (tauInvD B0)^[m] (dvec B0 ks a) ≠ -projClass B0 i

omit hskew hup in
lemma avoidF_of_not_good {ks : List (Fin n)} {a : Fin n} (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (h : ¬ Good B0 ks a) : AvoidF B0 ks a := by
  intro m i
  refine ⟨fun e => h (good_of_tauD hskew hup (Or.inl rfl) (by rw [e, one_smul])),
    fun e => h (good_of_tauD hskew hup (Or.inr rfl) (by rw [e, neg_smul, one_smul]))⟩

omit hskew hup in
lemma avoidB_of_not_good {ks : List (Fin n)} {a : Fin n} (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (h : ¬ Good B0 ks a) : AvoidB B0 ks a := by
  intro m i
  refine ⟨fun e => h (good_of_tauInvD hskew hup (Or.inl rfl) (by rw [e, one_smul])),
    fun e => h (good_of_tauInvD hskew hup (Or.inr rfl) (by rw [e, neg_smul, one_smul]))⟩

/-- **The forward orbit** avoiding `±[P_i]`: `tauD^m d_a = Φ^m d_a`, a nonpositive real root. -/
theorem fwd_orbit {ks : List (Fin n)} {a : Fin n} (hA : AvoidF B0 ks a) (m : ℕ) :
    (tauD B0)^[m] (dvec B0 ks a) = cp B0 m *ᵥ dvec B0 ks a ∧
      Nonpos (cp B0 m *ᵥ dvec B0 ks a) ∧ IsRealRoot (cartan B0) (cp B0 m *ᵥ dvec B0 ks a) := by
  have heq : ∀ m : ℕ, (tauD B0)^[m] (dvec B0 ks a) = cp B0 m *ᵥ dvec B0 ks a := by
    intro m
    induction m with
    | zero => simp [cp_zero]
    | succ m ih =>
      rw [Function.iterate_succ_apply', tauD_of_not fun i => (hA m i).2, ih,
        coxeter_eq_coxPow_one hskew hup, cp_mulVec_cp]
      congr 2; push_cast; ring
  refine ⟨heq m, ?_, ?_⟩
  · rw [← heq m, ← dvec_srcRep_append hskew hup]
    rcases dvec_sign hskew hup (srcRep' n m ++ ks) a with h | ⟨i, hi⟩
    · exact h
    · exact absurd (by rw [← hi, dvec_srcRep_append hskew hup]) (hA m i).1
  · rw [← heq m, ← dvec_srcRep_append hskew hup]
    exact dvec_isRealRoot hskew hup _ a

/-- **The backward orbit** avoiding `±[P_i]`: `tauInvD^m d_a = Φ^{-m} d_a`, a nonpositive real
root. -/
theorem bwd_orbit {ks : List (Fin n)} {a : Fin n} (hA : AvoidB B0 ks a) (m : ℕ) :
    (tauInvD B0)^[m] (dvec B0 ks a) = cp B0 (-m) *ᵥ dvec B0 ks a ∧
      Nonpos (cp B0 (-m) *ᵥ dvec B0 ks a) ∧
        IsRealRoot (cartan B0) (cp B0 (-m) *ᵥ dvec B0 ks a) := by
  have heq : ∀ m : ℕ, (tauInvD B0)^[m] (dvec B0 ks a) = cp B0 (-m) *ᵥ dvec B0 ks a := by
    intro m
    induction m with
    | zero => simp [cp_zero]
    | succ m ih =>
      rw [Function.iterate_succ_apply', tauInvD_of_not fun i => (hA m i).1, ih, cp_mulVec_cp]
      congr 2; push_cast; ring
  refine ⟨heq m, ?_, ?_⟩
  · rw [← heq m, ← dvec_revRep_append hskew hup]
    rcases dvec_sign hskew hup ((srcRep' n m).reverse ++ ks) a with h | ⟨i, hi⟩
    · exact h
    · exact absurd (by rw [← hi, dvec_revRep_append hskew hup]) (hA m i).1
  · rw [← heq m, ← dvec_revRep_append hskew hup]
    exact dvec_isRealRoot hskew hup _ a

/-- `Φ z = z` forces `z` into the radical of `cartan B⁰ = U + Uᵀ`. -/
theorem cartan_mulVec_of_fixed {z : Vec n} (hz : coxeter B0 *ᵥ z = z) : cartan B0 *ᵥ z = 0 := by
  have h := congrArg (fun M => M *ᵥ z) (companion_mul_coxeter hskew hup)
  simp only [← mulVec_mulVec, hz, neg_mulVec] at h
  rw [cartan_eq_companion_add hskew hup, add_mulVec, h, neg_add_cancel]

/-- **Periodic orbits give radical vectors**: if `Φ^p y = y` with `p ≥ 1`, then
`z = Σ_{i<p} Φ^i y` satisfies `cartan B⁰ z = 0`. -/
theorem cartan_mulVec_sum_of_periodic {y : Vec n} {p : ℕ} (hy : cp B0 p *ᵥ y = y) :
    cartan B0 *ᵥ (∑ i ∈ Finset.range p, cp B0 i *ᵥ y) = 0 := by
  apply cartan_mulVec_of_fixed hskew hup
  rw [mulVec_sum]
  have hstep : ∀ i : ℕ, coxeter B0 *ᵥ (cp B0 i *ᵥ y) = cp B0 (i + 1 : ℕ) *ᵥ y := by
    intro i
    rw [coxeter_eq_coxPow_one hskew hup, cp_mulVec_cp]
    congr 2; push_cast; ring
  simp only [hstep]
  have h1 := Finset.sum_range_succ (fun i : ℕ => cp B0 i *ᵥ y) p
  have h2 := Finset.sum_range_succ' (fun i : ℕ => cp B0 i *ᵥ y) p
  rw [h2, hy] at h1
  simp only [Nat.cast_zero, cp_zero] at h1
  exact add_right_cancel h1

end Row

end QuiverMutation.Paper.Leaf

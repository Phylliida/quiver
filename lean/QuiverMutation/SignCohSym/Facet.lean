import QuiverMutation.SignCohSym.Cluster
import QuiverMutation.SignCoh.Facet

/-!
# The facet induction for skew-symmetrizable exchange matrices (copy of `SignCoh/Facet.lean`)

For a root `R` with symmetrizer `d` the scattering element is `csdS` for the form `Om d R` with the rescaled
dilogarithms `Ψ_s[e_k]`. `Q(R, q)`: `W_R(zfn (oppC R q) i) ≠ 1` for all `i` (`zfn D i : v ↦ Σ_{j ≠ i} (D v)_j γ_j`).
Base: constancy (`WzS_eq_PsiS`). Step `Q(R,q) ⇒ Q(μ_k R, k :: q)`: `oppC (μ_k R) (k :: q) = oppC R q · E(ε)` (NZ,
`Cluster.lean`) and the wall transport `W_transport_negS/posS` (Theorem MI (iii)). Conclusion: `W ≠ 1` gives a nonzero
`a ∈ ℕⁿ` in `ℚ c_i`, so `c_i ∈ ±ℕⁿ`.

Main theorem `rootSC_of_isSymz`: sign-coherence of `c`-vectors for every skew-symmetrizable `B0`.
-/

namespace QuiverMutation.SignCohSym

open QuiverMutation QuiverMutation.SignCoh MvPowerSeries Finset Matrix QuiverMutation.FK

variable {n : ℕ} {d : Fin n → ℤ}

lemma zfn_FmatS {R : Mat n} (hR : IsSymz d R) (D : Mat n) (i k : Fin n) :
    zfn (D * Tang.Fmat k R) i = (RpS hR.skew hR.1 k).zpr (zfn D i) := by
  rw [zfn_mul]; rfl


/-- Base of the induction: `W_R(zfn 1 i) = Ψ[e_i] ≠ 1`. -/
theorem Q_nilS {R : Mat n} (hR : IsSymz d R) (i : Fin n) : WzS d hR.skew (zfn 1 i) ≠ 1 := by
  have hz : zval (zfn 1 i) (eb i) = 0 := by
    rw [zval_zfn_eq_zero]; intro j hj; simp [toL, Ne.symm hj]
  have hgen : ∀ a, a ≠ 0 → zval (zfn 1 i) a = 0 → Par (eb i) a := by
    intro a _ h
    rw [zval_zfn_eq_zero] at h
    refine par_of_zero_off fun l hl => ?_
    have := h l hl; simpa [toL] using this
  rw [WzS_eq_PsiS d hR.skew hz hgen]
  exact PsiS_ne_one d hR.skew (hR.pos i).ne'


/-- **The facet step** `Q(R,q) ⇒ Q(μ_k R, k :: q)`. -/
theorem Q_stepS {R : Mat n} (hR : IsSymz d R) (q : List (Fin n)) (k i : Fin n)
    (hQ : WzS d hR.skew (zfn (oppC R q) i) ≠ 1)
    (hcol : (∀ l, 0 ≤ oppC R q l k) ∨ (∀ l, oppC R q l k ≤ 0))
    (hinv : (seedOf R q).C * oppC R q = 1) :
    WzS d (hR.mutate k).skew (zfn (oppC (mutate k R) (k :: q)) i) ≠ 1 := by
  have hR' := hR.mutate k
  rw [oppC_cons_of q k hcol]
  set D := oppC R q with hD
  rcases lt_trichotomy (zval (zfn D i) (eb k)) 0 with hneg | hzero | hpos
  · have hs : sgnCol D k = -1 := by
      unfold sgnCol; rw [if_neg]; intro hall; exact absurd (zfn_eb_nonneg hall) (not_le.2 hneg)
    rw [hs, leftE_neg_one, zfn_FmatS hR]
    intro h; exact hQ ((W_transport_negS hR.skew hR.1 k _ hneg).2 h)
  · have hDk : ∀ j, j ≠ i → D j k = 0 := fun j hj => by
      have := congrFun (congrArg ofLex ((zfn_eb D i k).symm.trans hzero)) j
      simpa [hj] using this
    set E := leftE (sgnCol D k) k R with hEdef
    have hE : E * E = 1 := one_add_rowE_sq R _ k
    have hEk : ∀ m, E m k = if m = k then -1 else 0 := leftE_col_k (sgnCol D k) k R
    have hz : zval (zfn (D * E) i) (eb k) = 0 := by
      rw [zval_zfn_eq_zero]; intro j hj
      have : toL (eb k) = Pi.single k 1 := by funext l; simp [toL, Finsupp.single_apply, Pi.single_apply, eq_comm]
      rw [this, mulVec_single']
      show (D * E) j k * 1 = 0
      rw [mul_one, mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hm : m = k
      · subst hm; rw [hDk j hj, zero_mul]
      · rw [hEk m, if_neg hm, mul_zero]
    have hgen : ∀ a, a ≠ 0 → zval (zfn (D * E) i) a = 0 → Par (eb k) a := fun a _ h =>
      gen_of_zero hinv hE hEk hDk ((zval_zfn_eq_zero _ _ _).1 h)
    rw [WzS_eq_PsiS d hR'.skew hz hgen]
    exact PsiS_ne_one d hR'.skew (hR.pos k).ne'
  · have hall : ∀ l, 0 ≤ D l k := by
      rcases hcol with h | h
      · exact h
      · exact absurd (zfn_eb_nonpos h) (not_le.2 hpos)
    have hs : sgnCol D k = 1 := by unfold sgnCol; rw [if_pos hall]
    rw [hs, leftE_one, zfn_FmatS hR']
    intro h; exact hQ ((W_transport_posS hR.skew hR.1 k _ hpos).2 h)

/-- **Conclusion**: a nontrivial wall element on the general hyperplane `c_i^⊥` forces `c_i ∈ ±ℕⁿ`. -/
theorem sc_of_QS {R : Mat n} (hR : IsSymz d R) {C D : Mat n} (i : Fin n) (hQ : WzS d hR.skew (zfn D i) ≠ 1)
    (hCD : C * D = 1) : (∀ l, 0 ≤ C l i) ∨ (∀ l, C l i ≤ 0) := by
  obtain ⟨a, haS, haz⟩ : ∃ a, a ∈ Szero (zfn D i) (Sall n) := by
    by_contra h
    push_neg at h
    apply hQ
    have hm' : WzS d hR.skew (zfn D i) ∈ G (Om d R) (∅ : Set (Fin n →₀ ℕ)) (fun _ _ h => h.elim) :=
      G_mono _ _ (fun a ha => absurd ha (h a)) (WzS_mem d hR.skew (zfn D i))
    exact units_eq_one_of_empty hm'
  have hz := (zval_zfn_eq_zero D i a).1 haz
  set lam := (D *ᵥ toL a) i with hlam
  have e2 : D *ᵥ toL a = Pi.single i lam := by
    funext j; by_cases hj : j = i
    · subst hj; simp [hlam]
    · rw [hz j hj, Pi.single_eq_of_ne hj]
  have ha : toL a = fun l => C l i * lam := by
    rw [← mulVec_single', ← e2, mulVec_mulVec, hCD, one_mulVec]
  have hnn : ∀ l, 0 ≤ C l i * lam := fun l => by
    have := congrFun ha l; rw [← this]; simp [toL]
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply haS
    ext l; have := congrFun ha l; rw [h0] at this; simpa [toL] using this
  rcases lt_or_gt_of_ne hlam0 with hl | hl
  · right; intro l; have := hnn l; nlinarith
  · left; intro l; have := hnn l; nlinarith

lemma Wzfn_congrS {B1 B2 : Mat n} (h : B1 = B2) (h1 : IsSkew (Om d B1)) (h2 : IsSkew (Om d B2)) (q : List (Fin n))
    (i : Fin n) : WzS d h1 (zfn (oppC B1 q) i) = WzS d h2 (zfn (oppC B2 q) i) := by
  subst h; rfl

/-- **The facet induction**: `SCleS d m` and `Q(R,q)` for all `R` with symmetrizer `d` and `|q| = m`. -/
theorem facet_mainS : ∀ m, SCleS d m ∧
    ∀ (R : Mat n) (hR : IsSymz d R) (q : List (Fin n)), q.length = m → ∀ i, WzS d hR.skew (zfn (oppC R q) i) ≠ 1 := by
  intro m
  induction m with
  | zero =>
    refine ⟨fun R _ q hq a => ?_, fun R hR q hq i => ?_⟩
    · rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hq)]
      left; intro l; simp only [seedOf_nil, Matrix.one_apply]; split_ifs <;> simp
    · rw [List.length_eq_zero_iff.1 hq, oppC_nil]
      exact Q_nilS hR i
  | succ m ih =>
    obtain ⟨hH, hQ⟩ := ih
    have key : ∀ (R : Mat n) (hR : IsSymz d R) (q : List (Fin n)), q.length = m → ∀ k i,
        WzS d (hR.mutate k).skew (zfn (oppC (mutate k R) (k :: q)) i) ≠ 1 :=
      fun R hR q hq k i => Q_stepS hR q k i (hQ R hR q hq i) (oppC_sc_ofS hH hR hq.le k)
        (nz_len_ofS hH m le_rfl R hR q hq).1
    refine ⟨fun R' hR' q' hq' => ?_, fun R' hR' q' hq' i => ?_⟩
    · rcases Nat.lt_or_ge q'.length (m + 1) with h | h
      · exact hH R' hR' q' (by omega)
      · cases q' with
        | nil => simp at h
        | cons k q =>
          have hq : q.length = m := by simp at hq' h; omega
          have hR := hR'.mutate k
          rw [show R' = mutate k (mutate k R') from (mutate_mutate k R').symm]
          intro a
          exact sc_of_QS (hR.mutate k) a (key _ hR q hq k a) (dualI_succS hH hR hq k)
    · cases q' with
      | nil => simp at hq'
      | cons k q =>
        have hq : q.length = m := by simpa using hq'
        have := key (mutate k R') (hR'.mutate k) q hq k i
        intro h
        apply this
        rw [Wzfn_congrS (mutate_mutate k R') _ hR'.skew]
        exact h

/-- **Sign-coherence of `c`-vectors for every skew-symmetrizable exchange matrix** ([GHKK, Cor. 5.5]; conjectured in
[FZ IV, Conj. 5.4], equivalent form [FZ IV, Prop. 5.6]): if `d` are positive integers with `d_i b_ij = -d_j b_ji`,
then for every path `q` and every `a`, the `a`-th `c`-vector of the principal-coefficient seed `seedOf B0 q` has all
entries `≥ 0` or all entries `≤ 0`. -/
theorem rootSC_of_isSymz {B0 : Mat n} (hd : ∀ i, 0 < d i) (hsym : ∀ i j, d i * B0 i j = -(d j * B0 j i)) :
    RootSC B0 :=
  fun q a => (facet_mainS q.length).1 B0 ⟨hd, hsym⟩ q le_rfl a

/-- The `c`-vectors of every seed of a skew-symmetrizable principal-coefficient pattern are sign-coherent. -/
theorem cvec_signCoherent_of_isSymz {B0 : Mat n} (hd : ∀ i, 0 < d i)
    (hsym : ∀ i j, d i * B0 i j = -(d j * B0 j i)) (ks : List (Fin n)) (a : Fin n) :
    (∀ i, 0 ≤ (seedOf B0 ks).cvec a i) ∨ (∀ i, (seedOf B0 ks).cvec a i ≤ 0) :=
  rootSC_of_isSymz hd hsym ks a

end QuiverMutation.SignCohSym

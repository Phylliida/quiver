import QuiverMutation.SignCoh.MIW
import QuiverMutation.SignCoh.Cluster

/-!
# The facet induction: sign-coherence of `c`-vectors for every skew-symmetric `B` (sc/MI.md §D)

`Γ = Lex (Fin n → ℤ)`, `γ_j` = the standard basis (positive, independent). For a matrix `D` and `i`,
`zfn D i` is the functional `v ↦ Σ_{j≠i} (D v)_j γ_j`. With `D = oppC R q = C_{t₀}^{-B_t;t}` ([NZ, (1.12)]:
`C(R,q) · D = 1`), `zfn D i` is general in the hyperplane `c_i^⊥` (`c_i` = column `i` of `C(R,q)`).

`Q(R, q)`: `W_R(zfn (oppC R q) i) ≠ 1` for all `i`. Base `q = []`: constancy (`Wz_eq_PsiK`). Step
`Q(R,q) ⇒ Q(μ_k R, k :: q)`: `oppC (μ_k R) (k :: q) = oppC R q · E(ε)` and the wall transport `W_transport_*`
(case `z(e_k) = 0`: constancy again). Conclusion: `W ≠ 1` gives a nonzero `a ∈ ℕⁿ` in `ℚ c_i`.

Main theorem `rootSC_of_isSkew`: for every skew-symmetric `B0` every `c`-vector of `seedOf B0 q` is sign-coherent
([DWZ II, Thm 1.7]; [GHKK, Cor. 5.5]; [FZ IV, Conj. 5.4 ⇔ Prop. 5.6]).
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset Matrix QuiverMutation.FK

variable {n : ℕ}

instance lexOrd1 (n : ℕ) : @IsOrderedAddMonoid (Lex (Fin n → ℤ))
    (@AddCommGroup.toAddCommMonoid _ instAddCommGroupLex)
    (@PartialOrder.toPreorder _ (@LinearOrder.toPartialOrder _ Pi.Lex.linearOrder)) where
  add_le_add_left a b h c :=
    (inferInstance : IsOrderedAddMonoid (Lex (Fin n → ℤ))).add_le_add_left a b h c

/-- `zfn D i : v ↦ Σ_{j ≠ i} (D v)_j γ_j`. -/
def zfn (D : Mat n) (i : Fin n) : Fin n → Lex (Fin n → ℤ) :=
  fun l => toLex (fun j => if j = i then 0 else D j l)

lemma zval_zfn (D : Mat n) (i : Fin n) (a : Fin n →₀ ℕ) :
    zval (zfn D i) a = toLex (fun j => if j = i then 0 else (D *ᵥ toL a) j) := by
  change (∑ l, a l • (fun j => if j = i then (0:ℤ) else D j l) : Fin n → ℤ) =
    (fun j => if j = i then 0 else (D *ᵥ toL a) j)
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, mulVec, dotProduct, toL]
  split_ifs with h
  · simp
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [nsmul_eq_mul, mul_comm]

lemma zval_zfn_eq_zero (D : Mat n) (i : Fin n) (a : Fin n →₀ ℕ) :
    zval (zfn D i) a = 0 ↔ ∀ j, j ≠ i → (D *ᵥ toL a) j = 0 := by
  rw [zval_zfn]
  constructor
  · intro h j hj
    have := congrFun (congrArg ofLex h) j
    simpa [hj] using this
  · intro h
    apply congrArg toLex
    funext j
    split_ifs with hj
    · rfl
    · exact h j hj

lemma zfn_eb (D : Mat n) (i k : Fin n) : zval (zfn D i) (eb k) = toLex (fun j => if j = i then 0 else D j k) := by
  rw [zval_eb]; rfl

lemma zfn_eb_nonneg {D : Mat n} {i k : Fin n} (h : ∀ j, 0 ≤ D j k) : 0 ≤ zval (zfn D i) (eb k) := by
  rw [zfn_eb]
  exact Pi.toLex_monotone (fun j => by split_ifs <;> simp [h j])

lemma zfn_eb_nonpos {D : Mat n} {i k : Fin n} (h : ∀ j, D j k ≤ 0) : zval (zfn D i) (eb k) ≤ 0 := by
  rw [zfn_eb]
  exact Pi.toLex_monotone (fun j => by split_ifs <;> simp [h j])

lemma mulVec_single' (M : Mat n) (j : Fin n) (x : ℤ) : M *ᵥ Pi.single j x = fun l => M l j * x := by
  funext l; simp [mulVec, dotProduct, Pi.single_apply]

lemma zfn_mul (D E : Mat n) (i : Fin n) : zfn (D * E) i = fun l => ∑ m, E m l • zfn D i m := by
  funext l
  change (fun j => if j = i then (0 : ℤ) else (D * E) j l) =
    (∑ m, E m l • (fun j => if j = i then (0 : ℤ) else D j m) : Fin n → ℤ)
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_apply]
  split_ifs <;> simp [mul_comm]

lemma zfn_Fmat {R : Mat n} (hR : IsSkew R) (D : Mat n) (i k : Fin n) :
    zfn (D * Tang.Fmat k R) i = (Rp hR k).zpr (zfn D i) := by
  rw [zfn_mul]; rfl

lemma leftE_neg_one (k : Fin n) (R : Mat n) : leftE (-1) k R = Tang.Fmat k R := by
  ext a j; simp [leftE, Tang.Fmat, rowE, Tang.rowE]

lemma leftE_one (k : Fin n) (R : Mat n) : leftE 1 k R = Tang.Fmat k (mutate k R) := by
  ext a j; simp [leftE, Tang.Fmat, rowE, Tang.rowE, mutate_apply_k_left]

lemma leftE_col_k (ε : ℤ) (k : Fin n) (R : Mat n) (m : Fin n) : leftE ε k R m k = if m = k then -1 else 0 := by
  simp only [leftE, Matrix.add_apply, Matrix.one_apply, rowE]
  split_ifs <;> simp_all

lemma par_of_zero_off {k : Fin n} {a : Fin n →₀ ℕ} (h : ∀ l, l ≠ k → a l = 0) : Par (eb k) a := by
  rw [par_eb_iff]
  ext l; by_cases hl : l = k
  · subst hl; simp
  · simp [h l hl, Ne.symm hl]

/-- Base of the induction: `W_R(zfn 1 i) = Ψ[e_i] ≠ 1`. -/
theorem Q_nil {R : Mat n} (hR : IsSkew R) (i : Fin n) : Wz hR (zfn 1 i) ≠ 1 := by
  have hz : zval (zfn 1 i) (eb i) = 0 := by
    rw [zval_zfn_eq_zero]; intro j hj; simp [toL, Ne.symm hj]
  have hgen : ∀ a, a ≠ 0 → zval (zfn 1 i) a = 0 → Par (eb i) a := by
    intro a _ h
    rw [zval_zfn_eq_zero] at h
    refine par_of_zero_off fun l hl => ?_
    have := h l hl; simpa [toL] using this
  rw [Wz_eq_PsiK hR hz hgen]
  exact PsiK_ne_one hR i

/-- Genericity in the case `z(e_k) = 0`. -/
lemma gen_of_zero {D E C : Mat n} {i k : Fin n} (hCD : C * D = 1) (hE : E * E = 1)
    (hEk : ∀ m, E m k = if m = k then -1 else 0) (hDk : ∀ j, j ≠ i → D j k = 0) {a : Fin n →₀ ℕ}
    (ha : ∀ j, j ≠ i → ((D * E) *ᵥ toL a) j = 0) : Par (eb k) a := by
  set w := E *ᵥ toL a with hw
  have hDw : ∀ j, j ≠ i → (D *ᵥ w) j = 0 := fun j hj => by rw [hw, mulVec_mulVec]; exact ha j hj
  have hsingle : ∀ v : Fin n → ℤ, (∀ j, j ≠ i → (D *ᵥ v) j = 0) → v = fun l => C l i * (D *ᵥ v) i := by
    intro v hv
    have e1 : C *ᵥ (D *ᵥ v) = v := by rw [mulVec_mulVec, hCD, one_mulVec]
    have e2 : D *ᵥ v = Pi.single i ((D *ᵥ v) i) := by
      funext j; by_cases hj : j = i
      · subst hj; simp
      · rw [hv j hj, Pi.single_eq_of_ne hj]
    conv_lhs => rw [← e1, e2]
    exact mulVec_single' _ _ _
  have hek : (Pi.single k 1 : Fin n → ℤ) = fun l => C l i * (D *ᵥ Pi.single k 1) i :=
    hsingle _ fun j hj => by rw [mulVec_single']; show D j k * 1 = 0; rw [mul_one]; exact hDk j hj
  have hμ : (D *ᵥ Pi.single k (1 : ℤ)) i ≠ 0 := by
    intro h0
    have := congrFun hek k
    rw [h0] at this; simp at this
  have hCl : ∀ l, l ≠ k → C l i = 0 := fun l hl => by
    have := congrFun hek l
    rw [Pi.single_eq_of_ne hl] at this
    rcases mul_eq_zero.1 this.symm with h | h
    · exact h
    · exact absurd h hμ
  have hwl : ∀ l, l ≠ k → w l = 0 := fun l hl => by
    rw [hsingle w hDw]; simp [hCl l hl]
  have hta : toL a = E *ᵥ w := by rw [hw, mulVec_mulVec, hE, one_mulVec]
  refine par_of_zero_off fun l hl => ?_
  have h1 := congrFun hta l
  have h2 : (E *ᵥ w) l = 0 := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m = k
    · subst hm; rw [hEk l, if_neg hl]; simp
    · rw [hwl m hm, mul_zero]
  rw [h2] at h1
  simpa [toL] using h1

/-- **The facet step** `Q(R,q) ⇒ Q(μ_k R, k :: q)`. -/
theorem Q_step {R : Mat n} (hR : IsSkew R) (q : List (Fin n)) (k i : Fin n)
    (hQ : Wz hR (zfn (oppC R q) i) ≠ 1)
    (hcol : (∀ l, 0 ≤ oppC R q l k) ∨ (∀ l, oppC R q l k ≤ 0))
    (hinv : (seedOf R q).C * oppC R q = 1) :
    Wz (mutate_isSkew (k := k) hR) (zfn (oppC (mutate k R) (k :: q)) i) ≠ 1 := by
  have hR' := mutate_isSkew (k := k) hR
  rw [oppC_cons_of q k hcol]
  set D := oppC R q with hD
  rcases lt_trichotomy (zval (zfn D i) (eb k)) 0 with hneg | hzero | hpos
  · have hs : sgnCol D k = -1 := by
      unfold sgnCol; rw [if_neg]; intro hall; exact absurd (zfn_eb_nonneg hall) (not_le.2 hneg)
    rw [hs, leftE_neg_one, zfn_Fmat hR]
    intro h; exact hQ ((W_transport_neg hR k _ hneg).2 h)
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
    rw [Wz_eq_PsiK hR' hz hgen]
    exact PsiK_ne_one hR' k
  · have hall : ∀ l, 0 ≤ D l k := by
      rcases hcol with h | h
      · exact h
      · exact absurd (zfn_eb_nonpos h) (not_le.2 hpos)
    have hs : sgnCol D k = 1 := by unfold sgnCol; rw [if_pos hall]
    rw [hs, leftE_one, zfn_Fmat hR']
    intro h; exact hQ ((W_transport_pos hR k _ hpos).2 h)

/-- **Conclusion**: a nontrivial wall element on the general hyperplane `c_i^⊥` forces `c_i ∈ ±ℕⁿ`. -/
theorem sc_of_Q {R : Mat n} (hR : IsSkew R) {C D : Mat n} (i : Fin n) (hQ : Wz hR (zfn D i) ≠ 1)
    (hCD : C * D = 1) : (∀ l, 0 ≤ C l i) ∨ (∀ l, C l i ≤ 0) := by
  obtain ⟨a, haS, haz⟩ : ∃ a, a ∈ Szero (zfn D i) (Sall n) := by
    by_contra h
    push_neg at h
    apply hQ
    have hm' : Wz hR (zfn D i) ∈ G R (∅ : Set (Fin n →₀ ℕ)) (fun _ _ h => h.elim) :=
      G_mono _ _ (fun a ha => absurd ha (h a)) (Wz_mem hR (zfn D i))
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

lemma Wzfn_congr {B1 B2 : Mat n} (h : B1 = B2) (h1 : IsSkew B1) (h2 : IsSkew B2) (q : List (Fin n)) (i : Fin n) :
    Wz h1 (zfn (oppC B1 q) i) = Wz h2 (zfn (oppC B2 q) i) := by
  subst h; rfl

/-- **The facet induction**: `SCle n d` and `Q(R,q)` for all skew `R` and `|q| = d`. -/
theorem facet_main : ∀ d, SCle n d ∧
    ∀ (R : Mat n) (hR : IsSkew R) (q : List (Fin n)), q.length = d → ∀ i, Wz hR (zfn (oppC R q) i) ≠ 1 := by
  intro d
  induction d with
  | zero =>
    refine ⟨fun R _ q hq a => ?_, fun R hR q hq i => ?_⟩
    · rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hq)]
      left; intro l; simp only [seedOf_nil, Matrix.one_apply]; split_ifs <;> simp
    · rw [List.length_eq_zero_iff.1 hq, oppC_nil]
      exact Q_nil hR i
  | succ d ih =>
    obtain ⟨hH, hQ⟩ := ih
    have key : ∀ (R : Mat n) (hR : IsSkew R) (q : List (Fin n)), q.length = d → ∀ k i,
        Wz (mutate_isSkew (k := k) hR) (zfn (oppC (mutate k R) (k :: q)) i) ≠ 1 :=
      fun R hR q hq k i => Q_step hR q k i (hQ R hR q hq i) (oppC_sc_of hH hR hq.le k)
        (nz_len_of hH d le_rfl R hR q hq).1
    refine ⟨fun R' hR' q' hq' => ?_, fun R' hR' q' hq' i => ?_⟩
    · rcases Nat.lt_or_ge q'.length (d + 1) with h | h
      · exact hH R' hR' q' (by omega)
      · cases q' with
        | nil => simp at h
        | cons k q =>
          have hq : q.length = d := by simp at hq' h; omega
          have hR := mutate_isSkew (k := k) hR'
          rw [show R' = mutate k (mutate k R') from (mutate_mutate k R').symm]
          intro a
          exact sc_of_Q (mutate_isSkew hR) a (key _ hR q hq k a) (dualI_succ hH hR hq k)
    · cases q' with
      | nil => simp at hq'
      | cons k q =>
        have hq : q.length = d := by simpa using hq'
        have := key (mutate k R') (mutate_isSkew hR') q hq k i
        intro h
        apply this
        rw [Wzfn_congr (mutate_mutate k R') _ hR']
        exact h

/-- **Sign-coherence of `c`-vectors for every skew-symmetric exchange matrix** ([DWZ II, Thm 1.7];
[GHKK, Cor. 5.5]; conjectured in [FZ IV, Conj. 5.4], equivalent form [FZ IV, Prop. 5.6]): for every skew `B0`,
every path `q` and every `a`, the `a`-th `c`-vector of the principal-coefficient seed `seedOf B0 q` has all entries
`≥ 0` or all entries `≤ 0`. -/
theorem rootSC_of_isSkew {B0 : Mat n} (hB0 : IsSkew B0) : RootSC B0 :=
  fun q a => (facet_main q.length).1 B0 hB0 q le_rfl a

end QuiverMutation.SignCoh

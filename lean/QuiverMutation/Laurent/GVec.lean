import QuiverMutation.Laurent.FPoly
import QuiverMutation.ClusterDegree

/-!
# `g`-vectors and the separation formula (FZ IV, (6.14), Props. 6.1, 6.6, Cor. 6.3)

For the cluster algebra with principal coefficients at a skew-symmetric `B⁰`:

* `gvecL B⁰ ks ℓ`: the `g`-vectors, defined by the recurrence [FZ IV, Prop. 6.6, (6.12)–(6.13)]
  `g_{ℓ;t₀} = e_ℓ`, `g_{ℓ;t'} = g_{ℓ;t}` (`ℓ ≠ k`),
  `g_{k;t'} = −g_{k;t} + Σ_i [b_ik]₊ g_{i;t} − Σ_j [c_jk]₊ b⁰_j`.
* `gmatL_mul_B`: **[FZ IV, (6.14)]** `G_t B_t = B⁰ C_t` for every seed, unconditionally
  (`G_t = gmatL`, columns `g_{ℓ;t}`); the proof uses the factorisation `B̃' = Ẽ B̃ F` of
  `LeftInv.lean` and `G' = G E₁₁ − B⁰ E₂₁`. Consequently the recurrence can equally be run with
  the second term (`gvecL_append_self'`, [FZ IV, (6.13')]).
* `isHomog_lrep`: **[FZ IV, Prop. 6.1]** every `X_{ℓ;t}` is homogeneous for the `ℤ^n`-grading
  `deg x_i = e_i`, `deg y_j = −b⁰_j` of `ℤ[x^{±1}; y]`, of degree `g_{ℓ;t}` (so `gvecL` is the
  `g`-vector `deg X_{ℓ;t}` of [FZ IV, (6.4)]).
* `separation_formula`: **[FZ IV, Cor. 6.3]** for principal coefficients,
  `X_{ℓ;t} = F_{ℓ;t}(ŷ_1, …, ŷ_n) x^{g_{ℓ;t}}` with `ŷ_j = y_j ∏_i x_i^{b⁰_ij}` (the denominator
  `F_{ℓ;t}|_{Trop(y)}` of [FZ IV, (6.5)] is `1` by Prop. 5.2, `not_X_dvd_Fpoly`).
* `hasGVecAt_init_gvecL`: hence every cluster variable has a `g`-vector with respect to the initial
  seed in the sense of [FZ IV, Def. 7.10] (`HasGVecAt`, `ClusterAlg.lean`), namely `g_{ℓ;t}`,
  unconditionally; it is unique by `hasGVecAt_init_unique`. Along coherent paths it agrees with the
  `G`-matrix `gmat` of `ClusterDegree.lean` (`gvecL_eq_gmat`).

[FZ IV] S. Fomin, A. Zelevinsky, *Cluster algebras IV: Coefficients*, Compos. Math. 143 (2007),
arXiv:math/0602259 (`ca4.tex`: Prop. 6.1 l. 2179, Cor. 6.3 l. 2256, Prop. 6.6 l. 2491,
(6.14) l. 2537).
-/

namespace QuiverMutation.Laurent

open QuiverMutation QuiverMutation.FK AddMonoidAlgebra Matrix

variable {n : ℕ}

/-! ### The principal `ℤ^n`-grading of `ℤ[x^{±1}; y]` -/

/-- `deg(x^a y^h) = a − B⁰ h` (`deg x_i = e_i`, `deg y_j = −b⁰_j`) [FZ IV, (6.1)]. -/
def degB (B0 : Mat n) : PExp n →+ Vec n where
  toFun e := e.1 - B0 *ᵥ fun j => (e.2 j : ℤ)
  map_zero' := by
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Nat.cast_zero]
    rw [show (fun _ : Fin n => (0 : ℤ)) = 0 from rfl, mulVec_zero, sub_zero]
  map_add' a b := by
    rw [show (fun j => ((a + b).2 j : ℤ)) = (fun j => (a.2 j : ℤ)) + (fun j => (b.2 j : ℤ)) by
      funext j; simp, mulVec_add]
    ext; simp; ring

/-- `g` is homogeneous of degree `d`. -/
def IsHomog (B0 : Mat n) (d : Vec n) (g : SZ n) : Prop := ∀ e ∈ g.support, degB B0 e = d

section Homog

variable {B0 : Mat n}

lemma isHomog_zero (d : Vec n) : IsHomog B0 d 0 := by
  intro e he; exact absurd rfl (Finsupp.mem_support_iff.1 he)

lemma IsHomog.neg {d : Vec n} {f : SZ n} (hf : IsHomog B0 d f) : IsHomog B0 d (-f) := by
  intro e he
  refine hf e (Finsupp.mem_support_iff.2 fun h => Finsupp.mem_support_iff.1 he ?_)
  have : (-f) e = -(f e) := rfl
  rw [this, h, neg_zero]

lemma IsHomog.add {d : Vec n} {f g : SZ n} (hf : IsHomog B0 d f) (hg : IsHomog B0 d g) :
    IsHomog B0 d (f + g) := by
  classical
  intro e he
  rcases Finset.mem_union.1 (Finsupp.support_add he) with h | h
  · exact hf e h
  · exact hg e h

lemma IsHomog.mul {d d' : Vec n} {f g : SZ n} (hf : IsHomog B0 d f) (hg : IsHomog B0 d' g) :
    IsHomog B0 (d + d') (f * g) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_mul f g he)
  rw [map_add, hf a ha, hg b hb]

lemma isHomog_one : IsHomog B0 0 (1 : SZ n) := by
  intro e he
  rw [AddMonoidAlgebra.one_def] at he
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset he), map_zero]

lemma IsHomog.pow {d : Vec n} {f : SZ n} (hf : IsHomog B0 d f) (k : ℕ) :
    IsHomog B0 (k • d) (f ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_smul]; exact isHomog_one
  | succ k ih => rw [pow_succ, succ_nsmul]; exact ih.mul hf

lemma isHomog_prod (s : Finset (Fin n)) (d : Fin n → Vec n) (f : Fin n → SZ n)
    (hf : ∀ i, IsHomog B0 (d i) (f i)) : IsHomog B0 (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact isHomog_one
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha]; exact (hf a).mul ih

lemma isHomog_tsz (e : PExp n) : IsHomog B0 (degB B0 e) (tsz e) := by
  intro e' he
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset he)]

lemma isHomog_yS (α : Fin n → ℕ) : IsHomog B0 (-(B0 *ᵥ fun j => (α j : ℤ))) (yS α) := by
  have h := isHomog_tsz (B0 := B0) ((0, α) : PExp n)
  simpa [degB] using h

/-- In the domain `ℤ[x^{±1}; y]`: if `g'` is a nonzero homogeneous element and `g g'` is
homogeneous, then `g` is homogeneous. -/
lemma IsHomog.of_mul {d d' : Vec n} {g g' : SZ n} (hg' : IsHomog B0 d' g') (h0 : g' ≠ 0)
    (h : IsHomog B0 d (g * g')) : IsHomog B0 (d - d') g := by
  classical
  set p : PExp n → Prop := fun e => degB B0 e = d - d'
  set gh : SZ n := Finsupp.filter p g
  set gr : SZ n := Finsupp.filter (fun e => ¬ p e) g
  have hsplit : gh + gr = g := Finsupp.filter_pos_add_filter_neg g p
  have hgh : IsHomog B0 (d - d') gh := fun e he => by
    rw [Finsupp.support_filter, Finset.mem_filter] at he; exact he.2
  have hr1 : ∀ e ∈ (gr * g').support, degB B0 e ≠ d := by
    intro e he
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_mul gr g' he)
    have ha' : ¬ p a := by
      rw [Finsupp.support_filter, Finset.mem_filter] at ha; exact ha.2
    rw [map_add, hg' b hb]
    intro hc; apply ha'; show degB B0 a = d - d'; rw [← hc]; abel
  have hr2 : IsHomog B0 d (gr * g') := by
    have e : gr * g' = g * g' + -(gh * g') := by
      rw [← hsplit]; ring
    rw [e]
    have := (hgh.mul hg').neg
    rw [sub_add_cancel] at this
    exact h.add this
  have hgr : gr * g' = 0 :=
    Finsupp.support_eq_empty.1
      (Finset.eq_empty_of_forall_notMem fun e he => hr1 e he (hr2 e he))
  have : gr = 0 := (mul_eq_zero.1 hgr).resolve_right h0
  rw [← hsplit, this, add_zero]
  exact hgh

end Homog

/-! ### The `g`-vector recurrence [FZ IV, Prop. 6.6] -/

/-- One step of the `g`-vector recurrence (6.12)–(6.13) along the seed `p.1`. -/
def gStep (B0 : Mat n) (p : Seed n × (Fin n → Vec n)) (k : Fin n) : Seed n × (Fin n → Vec n) :=
  (p.1.mutate k, Function.update p.2 k
    (-p.2 k + ∑ i, pos (p.1.B i k) • p.2 i - B0 *ᵥ fun j => pos (p.1.C j k)))

/-- Seeds and `g`-vectors along `ks`. -/
def gAux (B0 : Mat n) (ks : List (Fin n)) : Seed n × (Fin n → Vec n) :=
  ks.foldl (gStep B0) (⟨B0, 1⟩, fun l => Pi.single l 1)

/-- **The `g`-vectors** `g_{ℓ;ks}` [FZ IV, Prop. 6.6]. -/
def gvecL (B0 : Mat n) (ks : List (Fin n)) (l : Fin n) : Vec n := (gAux B0 ks).2 l

lemma gAux_fst (B0 : Mat n) (ks : List (Fin n)) : (gAux B0 ks).1 = seedOf B0 ks := by
  suffices ∀ (ks : List (Fin n)) (p : Seed n × (Fin n → Vec n)),
      (ks.foldl (gStep B0) p).1 = ks.foldl (fun t k => t.mutate k) p.1 from this ks _
  intro ks
  induction ks with
  | nil => intro p; rfl
  | cons k ks ih => intro p; exact ih _

/-- `g_{ℓ;t₀} = e_ℓ` [FZ IV, (6.11)]. -/
lemma gvecL_nil (B0 : Mat n) (l : Fin n) : gvecL B0 [] l = Pi.single l 1 := rfl

lemma gvecL_append (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    gvecL B0 (ks ++ [k]) = Function.update (gvecL B0 ks) k
      (-gvecL B0 ks k + ∑ i, pos (mutateSeq ks B0 i k) • gvecL B0 ks i -
        B0 *ᵥ fun j => pos ((seedOf B0 ks).C j k)) := by
  funext l
  simp only [gvecL, gAux, List.foldl_append, List.foldl_cons, List.foldl_nil, gStep]
  rw [← gAux, gAux_fst, seedOf_B]
  rfl

/-- `g_{ℓ;t'} = g_{ℓ;t}` for `ℓ ≠ k` [FZ IV, (6.12)]. -/
lemma gvecL_append_ne (B0 : Mat n) (ks : List (Fin n)) {k l : Fin n} (hl : l ≠ k) :
    gvecL B0 (ks ++ [k]) l = gvecL B0 ks l := by
  rw [gvecL_append, Function.update_of_ne hl]

/-- `g_{k;t'} = −g_{k;t} + Σ_i [b_ik]₊ g_{i;t} − Σ_j [c_jk]₊ b⁰_j` [FZ IV, (6.13)]. -/
lemma gvecL_append_self (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    gvecL B0 (ks ++ [k]) k = -gvecL B0 ks k + ∑ i, pos (mutateSeq ks B0 i k) • gvecL B0 ks i -
      B0 *ᵥ fun j => pos ((seedOf B0 ks).C j k) := by
  rw [gvecL_append, Function.update_self]

/-- The `g`-matrix: column `ℓ` is `g_{ℓ;ks}`. -/
def gmatL (B0 : Mat n) (ks : List (Fin n)) : Mat n := fun r l => gvecL B0 ks l r

lemma pos_sub_pos_neg (x : ℤ) : pos x - pos (-x) = x := by unfold pos; omega

lemma GE_apply_ne (B0 : Mat n) (s : Seed n) {k l : Fin n} (hl : l ≠ k) (G : Mat n) (r : Fin n) :
    (G * E11 s k - B0 * E21 s k) r l = G r l := by
  simp [E11, E21, Matrix.mul_add, mul_vecMulVec, vecMulVec_apply, hl]

/-- Column `k` of `G E₁₁ − B⁰ E₂₁` is the new `g`-vector (given `G B = B⁰ C`). -/
lemma GE_apply_self (B0 : Mat n) (s : Seed n) {k : Fin n} (hk : s.B k k = 0) (G : Mat n)
    (hGB : G * s.B = B0 * s.C) (r : Fin n) :
    (G * E11 s k - B0 * E21 s k) r k =
      -G r k + ∑ i, pos (s.B i k) * G r i - ∑ j, B0 r j * pos (s.C j k) := by
  simp only [E11, E21, Matrix.mul_add, mul_vecMulVec, Matrix.sub_apply,
    Matrix.add_apply, vecMulVec_apply, Pi.single_eq_same, mul_one, mulVec, dotProduct, wv]
  have hu : ∑ m, G r m * uv s k m = ∑ m, G r m * pos (-s.B m k) - 2 * G r k := by
    have : ∀ m, G r m * uv s k m =
        G r m * pos (-s.B m k) - 2 * (if m = k then G r m else 0) := by
      intro m
      by_cases hm : m = k
      · subst hm; simp [uv, hk, pos]; ring
      · simp [uv, hm]
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have e2 : ∑ i, pos (s.B i k) * G r i - ∑ m, G r m * pos (-s.B m k) =
      ∑ m, G r m * s.B m k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    linear_combination G r m * pos_sub_pos_neg (s.B m k)
  have e3 : ∑ j, B0 r j * pos (s.C j k) - ∑ j, B0 r j * pos (-s.C j k) =
      ∑ j, B0 r j * s.C j k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination B0 r j * pos_sub_pos_neg (s.C j k)
  have hIH := congrFun (congrFun hGB r) k
  simp only [Matrix.mul_apply] at hIH
  rw [hu]
  linear_combination e3 - e2 - hIH

/-- **[FZ IV, (6.14)]**: `G_t B_t = B⁰ C_t`, i.e. `Σ_i b^t_ik g_{i;t} = Σ_j c^t_jk b⁰_j`, for every
seed of the principal-coefficient pattern at a skew-symmetric `B⁰`. -/
theorem gmatL_mul_B {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) :
    gmatL B0 ks * mutateSeq ks B0 = B0 * (seedOf B0 ks).C := by
  induction ks using List.reverseRecOn with
  | nil =>
    ext r j
    simp [gmatL, gvecL_nil, Matrix.mul_apply, Pi.single_apply, Matrix.one_apply]
  | append_singleton ks k ih =>
    have hk : (seedOf B0 ks).B k k = 0 := by
      rw [seedOf_B]; exact diag_zero_of_isSkew (mutateSeq_isSkew ks hB0) k
    have ih' : gmatL B0 ks * (seedOf B0 ks).B = B0 * (seedOf B0 ks).C := by rw [seedOf_B]; exact ih
    -- `G' = G E₁₁ − B⁰ E₂₁`
    have hG : gmatL B0 (ks ++ [k]) =
        gmatL B0 ks * E11 (seedOf B0 ks) k - B0 * E21 (seedOf B0 ks) k := by
      ext r l
      by_cases hl : l = k
      · subst hl
        rw [GE_apply_self B0 _ hk _ ih' r]
        simp only [gmatL, gvecL_append_self, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, seedOf_B]
      · rw [GE_apply_ne B0 _ hl]
        simp only [gmatL, gvecL_append_ne B0 ks hl]
    rw [hG, mutateSeq_append, mutateSeq_cons, mutateSeq_nil, seedOf_append_singleton,
      ← seedOf_B B0 ks, show mutate k (seedOf B0 ks).B = ((seedOf B0 ks).mutate k).B from rfl,
      mutate_B_eq hk, mutate_C_eq hk]
    have e : (gmatL B0 ks * E11 (seedOf B0 ks) k - B0 * E21 (seedOf B0 ks) k) *
          (E11 (seedOf B0 ks) k * (seedOf B0 ks).B * F1 (seedOf B0 ks) k) =
        (gmatL B0 ks * (seedOf B0 ks).B +
          gmatL B0 ks * ((E11 (seedOf B0 ks) k * E11 (seedOf B0 ks) k - 1) * (seedOf B0 ks).B) -
          B0 * ((E21 (seedOf B0 ks) k * E11 (seedOf B0 ks) k + E21 (seedOf B0 ks) k) *
            (seedOf B0 ks).B) +
          B0 * (E21 (seedOf B0 ks) k * (seedOf B0 ks).B)) * F1 (seedOf B0 ks) k := by
      noncomm_ring
    rw [e, E11_sq, E21_E11, sub_self]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, sub_zero]
    rw [ih']
    noncomm_ring

/-- The recurrence with the second term [FZ IV, (6.13')]:
`g_{k;t'} = −g_{k;t} + Σ_i [−b_ik]₊ g_{i;t} − Σ_j [−c_jk]₊ b⁰_j`. -/
theorem gvecL_append_self' {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (k : Fin n) :
    gvecL B0 (ks ++ [k]) k = -gvecL B0 ks k + ∑ i, pos (-mutateSeq ks B0 i k) • gvecL B0 ks i -
      B0 *ᵥ fun j => pos (-(seedOf B0 ks).C j k) := by
  rw [gvecL_append_self]
  ext r
  have h := congrFun (congrFun (gmatL_mul_B hB0 ks) r) k
  simp only [Matrix.mul_apply, gmatL] at h
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct]
  have e2 : ∑ m, pos (mutateSeq ks B0 m k) * gvecL B0 ks m r -
      ∑ m, pos (-mutateSeq ks B0 m k) * gvecL B0 ks m r =
      ∑ m, gvecL B0 ks m r * mutateSeq ks B0 m k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    linear_combination gvecL B0 ks m r * pos_sub_pos_neg (mutateSeq ks B0 m k)
  have e3 : ∑ j, B0 r j * pos ((seedOf B0 ks).C j k) - ∑ j, B0 r j * pos (-(seedOf B0 ks).C j k) =
      ∑ j, B0 r j * (seedOf B0 ks).C j k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination B0 r j * pos_sub_pos_neg ((seedOf B0 ks).C j k)
  linear_combination e2 - e3 + h

/-! ### Homogeneity [FZ IV, Prop. 6.1] -/

lemma isHomog_exchSZ {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (k : Fin n) {g : Fin n → SZ n}
    (hg : ∀ i, IsHomog B0 (gvecL B0 ks i) (g i)) :
    IsHomog B0 (∑ i, pos (mutateSeq ks B0 i k) • gvecL B0 ks i -
      B0 *ᵥ fun j => pos ((seedOf B0 ks).C j k)) (exchSZ (seedOf B0 ks) g k) := by
  have hsum : ∀ (v : Fin n → ℤ), (∀ i, 0 ≤ v i) →
      IsHomog B0 (∑ i, v i • gvecL B0 ks i) (∏ i, g i ^ (v i).toNat) := by
    intro v hv
    have := isHomog_prod Finset.univ (fun i => (v i).toNat • gvecL B0 ks i)
      (fun i => g i ^ (v i).toNat) (fun i => (hg i).pow _)
    convert this using 2 with i
    show v i • gvecL B0 ks i = (v i).toNat • gvecL B0 ks i
    rw [← natCast_zsmul, Int.toNat_of_nonneg (hv i)]
  have hy : ∀ (c : Fin n → ℤ), IsHomog B0 (-(B0 *ᵥ fun j => pos (c j)))
      (yS fun j => (pos (c j)).toNat) := by
    intro c
    have := isHomog_yS (B0 := B0) (fun j => (pos (c j)).toNat)
    convert this using 4 with j
    rw [Int.toNat_of_nonneg (by unfold pos; omega)]
  have h1 := (hy (fun j => (seedOf B0 ks).C j k)).mul
    (hsum (fun i => pos ((seedOf B0 ks).B i k)) (fun i => le_max_right _ _))
  have h2 := (hy (fun j => -(seedOf B0 ks).C j k)).mul
    (hsum (fun i => pos (-(seedOf B0 ks).B i k)) (fun i => le_max_right _ _))
  rw [seedOf_B] at h1 h2
  have hdeg : -(B0 *ᵥ fun j => pos (-(seedOf B0 ks).C j k)) +
      ∑ i, pos (-mutateSeq ks B0 i k) • gvecL B0 ks i =
      -(B0 *ᵥ fun j => pos ((seedOf B0 ks).C j k)) +
      ∑ i, pos (mutateSeq ks B0 i k) • gvecL B0 ks i := by
    have e := gvecL_append_self' hB0 ks k
    rw [gvecL_append_self] at e
    linear_combination e.symm
  rw [hdeg] at h2
  have := h1.add h2
  rw [exchSZ, seedOf_B]
  convert this using 1
  abel

/-- **[FZ IV, Prop. 6.1]**: every cluster variable `X_{ℓ;t} ∈ ℤ[x^{±1}; y]` is homogeneous for the
grading `deg x_i = e_i`, `deg y_j = −b⁰_j`, of degree `g_{ℓ;t}`. -/
theorem isHomog_lrep {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    IsHomog B0 (gvecL B0 ks l) (lrep B0 ks l) := by
  induction ks using List.reverseRecOn generalizing l with
  | nil =>
    rw [lrep_nil hB0, gvecL_nil]
    have e : degB B0 ((Pi.single l 1, 0) : PExp n) = Pi.single l 1 := by
      ext r; simp [degB, mulVec, dotProduct]
    have := isHomog_tsz (B0 := B0) ((Pi.single l 1, 0) : PExp n)
    rwa [e] at this
  | append_singleton ks k ih =>
    by_cases hl : l = k
    · subst hl
      have hx := isHomog_exchSZ hB0 ks l ih
      rw [← lrep_append_self hB0] at hx
      have h0 : lrep B0 ks l ≠ 0 := by
        intro h; have := aug_lrep_pos hB0 ks l; rw [h, map_zero] at this; exact lt_irrefl _ this
      have := IsHomog.of_mul (ih l) h0 hx
      rw [gvecL_append_self]
      convert this using 1
      abel
    · rw [lrep_append_ne hB0 ks hl, gvecL_append_ne B0 ks hl]; exact ih l

/-- The degree of `X_{ℓ;t}` is unique, so `g_{ℓ;t}` is *the* `g`-vector `deg X_{ℓ;t}` of
[FZ IV, (6.4)]: if `X_{ℓ;t}` is homogeneous of degree `d`, then `d = g_{ℓ;t}`. -/
theorem eq_gvecL_of_isHomog {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n)
    {d : Vec n} (hd : IsHomog B0 d (lrep B0 ks l)) : d = gvecL B0 ks l := by
  have h0 : lrep B0 ks l ≠ 0 := by
    intro h; have := aug_lrep_pos hB0 ks l; rw [h, map_zero] at this; exact lt_irrefl _ this
  obtain ⟨e, he⟩ := Finsupp.support_nonempty_iff.2 h0
  rw [← hd e he, isHomog_lrep hB0 ks l e he]

/-! ### The separation formula [FZ IV, Cor. 6.3] -/

lemma prod_yhat_pow (B0 : Mat n) (h : Fin n → ℕ) :
    ∏ j, (clusOf B0 []).yhat j ^ h j = mon (B0 *ᵥ (fun j => (h j : ℤ)), fun j => (h j : ℤ)) := by
  classical
  simp only [yhat_init]
  rw [show ∏ j, mon (yexp B0 (Finsupp.single j 1)) ^ h j =
      ∏ j, mon ((h j : ℤ) • yexp B0 (Finsupp.single j 1)) from
    Finset.prod_congr rfl fun j _ => by rw [mon_zsmul, zpow_natCast], ← mon_sum]
  congr 1
  ext i
  · simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, yexp,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.single_apply, mulVec, dotProduct]
    simp [mul_comm]
  · simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, yexp,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.single_apply]
    simp

/-- The projection to the degree-`d` part. -/
noncomputable def projd (B0 : Mat n) (d : Vec n) : SZ n →+ SZ n :=
  @Finsupp.filterAddHom _ _ _ (fun e => degB B0 e = d) (Classical.decPred _)

lemma projd_apply (B0 : Mat n) (d : Vec n) (g : SZ n) (e : PExp n) :
    projd B0 d g e = if degB B0 e = d then g e else 0 := by
  show (@Finsupp.filter _ _ _ (fun e => degB B0 e = d) (Classical.decPred _) g) e = _
  rw [Finsupp.filter_apply]
  by_cases h : degB B0 e = d <;> simp [h]

lemma projd_single (B0 : Mat n) (d : Vec n) (e : PExp n) (c : ℤ) :
    projd B0 d (single e c) = if degB B0 e = d then single e c else 0 := by
  ext e'
  rw [projd_apply]
  by_cases h : e' = e
  · subst h; by_cases hd : degB B0 e' = d
    · simp [hd]
    · simp [hd]; rfl
  · have h0 : (single e c : SZ n) e' = 0 := Finsupp.single_eq_of_ne h
    by_cases hd : degB B0 e = d <;> by_cases hd' : degB B0 e' = d <;> simp [hd, hd', h0] <;> rfl

lemma projd_of_isHomog {B0 : Mat n} {d : Vec n} {g : SZ n} (hg : IsHomog B0 d g) :
    projd B0 d g = g := by
  ext e
  rw [projd_apply]
  split_ifs with h
  · rfl
  · by_contra hne
    exact h (hg e (Finsupp.mem_support_iff.2 (Ne.symm hne)))

/-- The degree-`d` part of `g ∈ ℤ[x^{±1}; y]` equals `(x ↦ 1 of it)(ŷ) · x^d`. -/
lemma iS_projd (B0 : Mat n) (d : Vec n) (g : SZ n) :
    iS (projd B0 d g) =
      MvPolynomial.aeval (clusOf B0 []).yhat (rho1 (projd B0 d g)) * ∏ i, xinit i ^ d i := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg, add_mul]
  | single e c =>
    rw [projd_single]
    split_ifs with hd
    · rw [iS_single, rho1_single, MvPolynomial.aeval_monomial,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), prod_xv_zpow]
      simp only [yexpF, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.coe_equivFunOnFinite_symm]
      rw [prod_yhat_pow, eq_intCast, mul_assoc, ← mon_add]
      congr 2
      simp only [degB, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hd
      ext i
      · simp only [pincl, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.fst_add, Pi.add_apply]
        rw [← hd]; simp
      · simp [pincl]
    · simp

/-- A homogeneous `g ∈ ℤ[x^{±1}; y]` of degree `d` equals `(x ↦ 1 of g)(ŷ) · x^d`. -/
lemma iS_of_isHomog {B0 : Mat n} {d : Vec n} {g : SZ n} (hg : IsHomog B0 d g) :
    iS g = MvPolynomial.aeval (clusOf B0 []).yhat (rho1 g) * ∏ i, xinit i ^ d i := by
  have := iS_projd B0 d g
  rwa [projd_of_isHomog hg] at this

/-- **The separation formula** [FZ IV, Cor. 6.3] for principal coefficients at a skew-symmetric
`B⁰`: `X_{ℓ;t} = F_{ℓ;t}(ŷ_1, …, ŷ_n) · x_1^{g_1} ⋯ x_n^{g_n}`, where `ŷ_j = y_j ∏_i x_i^{b⁰_ij}`
(`(clusOf B⁰ []).yhat`) and `(g_1, …, g_n) = g_{ℓ;t}`. (In [FZ IV, (6.5)] the right-hand side is
divided by `F_{ℓ;t}|_{Trop(y)}(y)`, which is `1` for principal coefficients by Prop. 5.2,
`not_X_dvd_Fpoly`.) -/
theorem separation_formula {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    (clusOf B0 ks).x l =
      MvPolynomial.aeval (clusOf B0 []).yhat (Fpoly B0 ks l) * ∏ i, xinit i ^ gvecL B0 ks l i := by
  rw [← iS_lrep hB0, iS_of_isHomog (isHomog_lrep hB0 ks l), Fpoly]

/-! ### `g`-vectors in the sense of [FZ IV, Def. 7.10] -/

lemma eval_map_Fpoly_update (B0 : Mat n) (ks : List (Fin n)) (l j : Fin n) :
    MvPolynomial.eval (Function.update (fun _ => (1 : ℚ)) j 0)
      (MvPolynomial.map (algebraMap ℤ ℚ) (Fpoly B0 ks l)) =
      ((eps j (lrep B0 ks l) : ℤ) : ℚ) := by
  have h1 := eval_rho1_update j (lrep B0 ks l)
  rw [MvPolynomial.eval_map, ← h1, ← Fpoly, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
  have h2 := MvPolynomial.eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ)
    (Function.update (fun _ => (1 : ℤ)) j 0) (Fpoly B0 ks l)
  rw [eq_intCast] at h2
  rw [h2]
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [Function.update_of_ne hi]

/-- The `F`-polynomial (over `ℚ`) is primitive: no `u_j` divides it [FZ IV, Prop. 5.2]. -/
lemma prim_Fpoly {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    Prim (MvPolynomial.map (algebraMap ℤ ℚ) (Fpoly B0 ks l)) := by
  rintro j ⟨G, hG⟩
  have h := eval_map_Fpoly_update B0 ks l j
  rw [hG, map_mul, MvPolynomial.eval_X, Function.update_self, zero_mul] at h
  have := eps_lrep_pos hB0 ks l j
  have h' : ((eps j (lrep B0 ks l) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast this.ne'
  exact h' h.symm

/-- **Existence of `g`-vectors at the initial seed** [FZ IV, Def. 7.10, Cor. 6.3, Prop. 5.2],
unconditionally: the `g`-vector of `X_{ℓ;t}` with respect to the initial seed is `g_{ℓ;t}`
(it is unique by `hasGVecAt_init_unique`). -/
theorem hasGVecAt_init_gvecL {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    HasGVecAt (clusOf B0 []) ((clusOf B0 ks).x l) (gvecL B0 ks l) := by
  refine ⟨MvPolynomial.map (algebraMap ℤ ℚ) (Fpoly B0 ks l), 1, prim_Fpoly hB0 ks l, prim_one,
    by simp, 0, ?_⟩
  rw [map_one, div_one, ymon_zero, mul_one, MvPolynomial.aeval_map_algebraMap, clusOf_nil]
  exact separation_formula hB0 ks l

/-- The `g`-vector of a cluster variable at the initial seed is unique and equals `g_{ℓ;t}`. -/
theorem hasGVecAt_init_iff {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n)
    (g : Vec n) : HasGVecAt (clusOf B0 []) ((clusOf B0 ks).x l) g ↔ g = gvecL B0 ks l :=
  ⟨fun h => hasGVecAt_init_unique h (hasGVecAt_init_gvecL hB0 ks l),
    fun h => h ▸ hasGVecAt_init_gvecL hB0 ks l⟩

/-- Along a coherent path, `gvecL` is the `G`-matrix `gmat` of `ClusterDegree.lean`. -/
theorem gvecL_eq_gmat {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n))
    (h : CoherentPath B0 ks) (l : Fin n) : gvecL B0 ks l = fun i => gmat B0 ks i l :=
  hasGVecAt_init_unique (hasGVecAt_init_gvecL hB0 ks l) (hasGVecAt_init_gmat B0 hB0 ks h l)

end QuiverMutation.Laurent

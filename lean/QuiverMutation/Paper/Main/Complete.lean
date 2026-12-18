import QuiverMutation.Paper.Main.Sound

/-!
# Paper Theorem 8.2, "mutation-acyclic inputs get the answer yes", indefinite case

`runCore_complete`: if `B` is connected and mutation-acyclic and `S` is indefinite, steps 1 and 3–6 of
Algorithm 8.1 answer yes (for every choice `C`). The proof of Theorem 8.2: Theorem 4.8 gives `ρ` and the
order; by Lemma 4.3 at this order `f = f_U` is monic of degree `n`, so steps 3 and 4 do not answer no; the
chosen column of `adj M(ρ)` is a nonzero kernel vector (`adj M(ρ) ≠ 0` by Lemma 6.1 and (4.2):
`adjM_ne_zero`); step 5 performs the sign test correctly (Lemma 6.1, Definition 4.5); by Theorem 6.3
some `w_j` satisfies (H), so it has no zero entry, and by Theorem 5.11 the run on it outputs `W`.
The check of step 6 passes: `V = WᵀUW` is a frame for `U` (Proposition 5.4), so `G_V` is congruent to
`G_U`, which is indefinite (`indefinite_congr`), and the quiver of `V` is connected because that of `U`
is (`isConnected_of_frame`: the real roots of a disconnected Euler matrix live on one component).
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n m : ℕ}

/-! ### Frames of a connected companion are connected -/

/-- The real roots of `E + Eᵀ` live on one side of a vertex set `C` with no entries of `E` between `C`
and its complement. -/
lemma realRoot_side {E : Mat n} (C : Set (Fin n)) (hC : ∀ i j, i ∈ C → j ∉ C → E i j = 0 ∧ E j i = 0)
    {v : Vec n} (hv : IsRealRoot (E + Eᵀ) v) : (∀ k, k ∉ C → v k = 0) ∨ (∀ k, k ∈ C → v k = 0) := by
  induction hv with
  | simple i =>
    by_cases hi : i ∈ C
    · left; intro k hk
      have : k ≠ i := fun e => hk (e ▸ hi)
      simp [simple, this]
    · right; intro k hk
      have : k ≠ i := fun e => hi (e ▸ hk)
      simp [simple, this]
  | @reflect i v hv ih =>
    rw [reflMat_mulVec]
    -- the coefficient `(e_i, v)` vanishes if `i` is on the other side
    have hbil : ∀ (P : Fin n → Prop), (∀ k, ¬ P k → v k = 0) → ¬ P i →
        (∀ k, P k → (E + Eᵀ) i k = 0) → bil (E + Eᵀ) (simple i) v = 0 := by
      intro P hv0 hPi hE
      have e : bil (E + Eᵀ) (simple i) v = ((E + Eᵀ) *ᵥ v) i := by
        simp [bil, simple, dotProduct, Pi.single_apply]
      rw [e, mulVec, dotProduct]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : P k
      · rw [hE k hk, zero_mul]
      · rw [hv0 k hk, mul_zero]
    rcases ih with h | h
    · left; intro k hk
      by_cases hi : i ∈ C
      · have : k ≠ i := fun e => hk (e ▸ hi)
        simp [h k hk, simple, this]
      · rw [hbil (· ∈ C) h hi (fun k hk => by
          obtain ⟨h1, h2⟩ := hC k i hk hi; simp [h1, h2])]
        simp [h k hk]
    · right; intro k hk
      by_cases hi : i ∈ C
      · rw [hbil (· ∉ C) (fun k hk' => h k (not_not.1 hk')) (not_not.2 hi) (fun k hk' => by
          obtain ⟨h1, h2⟩ := hC i k hi hk'; simp [h1, h2])]
        simp [h k hk]
      · have : k ≠ i := fun e => hi (e ▸ hk)
        simp [h k hk, simple, this]

/-- `det L ≠ 0` for a frame. -/
lemma IsFrame.det_ne_zero {U E L : Mat n} (h : IsFrame U E L) (hU : IsUnitri U) : L.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h.2.1
  rw [det_mul, det_mul, det_transpose, h0, det_unitri hU] at this
  simp at this

/-- Reachability is closed under one step out of a set closed under adjacency. -/
lemma reach_closed {M : Mat n} {P : Fin n → Prop} (hP : ∀ a b, P a → M a b ≠ 0 → P b) {a b : Fin n}
    (h : Relation.ReflTransGen (Adj M) a b) (ha : P a) : P b := by
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact hP _ _ ih hbc

/-- **The quiver of a frame of a connected companion is connected.** If `(E, L)` is a frame for `U`
(Definition 2.5) and the quiver `Uᵀ - U` is connected, so is the quiver `Eᵀ - E`. -/
theorem isConnected_of_frame {U E L : Mat n} (h : IsFrame U E L) (hU : IsUnitri U)
    (hc : IsConnected (Uᵀ - U)) : IsConnected (Eᵀ - E) := by
  by_contra hnc
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀, ¬ Relation.ReflTransGen (Adj (Eᵀ - E)) i₀ j₀ := by
    by_contra h'; push Not at h'; exact hnc h'
  have hE := h.1.1
  set C : Set (Fin n) := {k | Relation.ReflTransGen (Adj (Eᵀ - E)) i₀ k}
  have hi₀ : i₀ ∈ C := Relation.ReflTransGen.refl
  have hj₀ : j₀ ∉ C := hij
  -- no entries of `E` between `C` and its complement
  have hCE : ∀ i j, i ∈ C → j ∉ C → E i j = 0 ∧ E j i = 0 := by
    intro i j hi hj
    have hQ : (Eᵀ - E) i j = 0 := by
      by_contra hne; exact hj (Relation.ReflTransGen.tail hi hne)
    have hij' : i ≠ j := fun e => hj (e ▸ hi)
    simp only [sub_apply, transpose_apply] at hQ
    rcases lt_or_gt_of_ne hij' with hlt | hlt
    · have := hE.lower j i hlt; exact ⟨by linarith, this⟩
    · have := hE.lower i j hlt; exact ⟨this, by linarith⟩
  -- each column of `L` lives on one side
  have hside : ∀ a, (∀ k, k ∉ C → L k a = 0) ∨ (∀ k, k ∈ C → L k a = 0) := fun a =>
    realRoot_side C hCE (h.2.2 a)
  set S : Fin n → Prop := fun a => ∀ k, k ∉ C → L k a = 0
  -- entries of `U` between the two kinds of columns vanish
  have hUab : ∀ a b, S a → ¬ S b → U a b = 0 ∧ U b a = 0 := by
    intro a b ha hb
    have hb' : ∀ k, k ∈ C → L k b = 0 := (hside b).resolve_left hb
    rw [h.2.1]
    constructor
    · simp only [mul_apply, transpose_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ C
      · by_cases hl : l ∈ C
        · rw [hb' l hl, mul_zero]
        · rw [(hCE k l hk hl).1]; ring
      · rw [ha k hk]; ring
    · simp only [mul_apply, transpose_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k ∈ C
      · rw [hb' k hk]; ring
      · by_cases hl : l ∈ C
        · rw [(hCE l k hl hk).2]; ring
        · rw [ha l hl, mul_zero]
  -- so the kind of a column is constant along the connected quiver `Uᵀ - U`
  have hstep : ∀ a b, S a → (Uᵀ - U) a b ≠ 0 → S b := by
    intro a b ha hab
    by_contra hb
    obtain ⟨h1, h2⟩ := hUab a b ha hb
    exact hab (by simp [sub_apply, transpose_apply, h1, h2])
  have hstep' : ∀ a b, ¬ S a → (Uᵀ - U) a b ≠ 0 → ¬ S b := by
    intro a b ha hab hb
    obtain ⟨h1, h2⟩ := hUab b a hb ha
    exact hab (by simp [sub_apply, transpose_apply, h1, h2])
  have hdet := h.det_ne_zero hU
  by_cases h0 : S i₀
  · -- every column lives on `C`: the row `j₀` of `L` vanishes
    have hall : ∀ a, S a := fun a => reach_closed hstep (hc i₀ a) h0
    exact hdet (det_eq_zero_of_row_eq_zero j₀ fun a => hall a j₀ hj₀)
  · -- every column lives off `C`: the row `i₀` of `L` vanishes
    have hall : ∀ a, ¬ S a := fun a => reach_closed (P := fun x => ¬ S x) hstep' (hc i₀ a) h0
    exact hdet (det_eq_zero_of_row_eq_zero i₀ fun a => (hside a).resolve_left (hall a) i₀ hi₀)

/-! ### Congruence preserves indefiniteness -/

lemma toReal_det (P : Mat n) : (toReal P).det = (P.det : ℝ) := by
  rw [toReal, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl

/-- **Congruence preserves indefiniteness**: if `det P ≠ 0` and `A` is indefinite, so is `PᵀAP`. -/
lemma indefinite_congr {A P : Mat n} (hP : P.det ≠ 0) (h : Indefinite A) : Indefinite (Pᵀ * A * P) := by
  have hPR : IsUnit (toReal P).det := by
    rw [toReal_det]; exact isUnit_iff_ne_zero.2 (by exact_mod_cast hP)
  have key : ∀ x : Fin n → ℝ, ((toReal P)⁻¹ *ᵥ x) ⬝ᵥ (toReal (Pᵀ * A * P) *ᵥ ((toReal P)⁻¹ *ᵥ x)) =
      x ⬝ᵥ (toReal A *ᵥ x) := by
    intro x
    have hy : toReal P *ᵥ ((toReal P)⁻¹ *ᵥ x) = x := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hPR, one_mulVec]
    rw [toReal_mul, toReal_mul, toReal_transpose, ← mulVec_mulVec, ← mulVec_mulVec, hy, dotProduct_mulVec,
      vecMul_transpose, hy]
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  exact ⟨⟨_, (key x).symm ▸ hx⟩, ⟨_, (key y).symm ▸ hy⟩⟩

/-! ### The column of `adj M(ρ)` -/

lemma pen_submatrix (U : Mat n) (e : Fin n ≃ Fin n) (t : ℝ) :
    pen (U.submatrix e e) t = (pen U t).submatrix e e := by
  ext i j; simp [pen, toReal]

/-- **`adj M(ρ) ≠ 0`** at a compatible order whose companion has `K(U)₁₁ ≠ 0` (proof of Theorem 8.2: "by
Lemma 6.1 and (4.2)"): by the gauge identity (4.2), `adj M(ρ) = 0` would force `adj(U + ρUᵀ) = 0`. -/
lemma adjM_ne_zero {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) {o : Equiv.Perm (Fin (m + 1))}
    (ho : Compatible B o) {ρ : ℝ} (hρ0 : ρ ≠ 0) (hK : KU (companionAt B o) ρ 0 0 ≠ 0) : adjM B ρ ≠ 0 := by
  intro h0
  obtain ⟨-, -, -, hg⟩ := lemma_4_3 hB hconn
  obtain ⟨d, hd⟩ := hg o ho
  set D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := diagonal fun i => (-ρ) ^ d i
  set D' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := diagonal fun i => ((-ρ) ^ d i)⁻¹
  have hDD : D' * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    exact inv_mul_cancel₀ (zpow_ne_zero _ (neg_ne_zero.2 hρ0))
  have hDD' : D * D' = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i
    exact mul_inv_cancel₀ (zpow_ne_zero _ (neg_ne_zero.2 hρ0))
  set P := pen (ulab B o) ρ
  have hM : pencilM B (Plane.Laurent.coeff B) ρ = D * P * D' := hd ρ hρ0
  have hP : P = D' * pencilM B (Plane.Laurent.coeff B) ρ * D := by
    rw [hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDD, Matrix.one_mul, Matrix.mul_assoc, hDD,
      Matrix.mul_one]
  have hadjP : adjugate P = 0 := by
    rw [hP, adjugate_mul_distrib, adjugate_mul_distrib]
    have : adjugate (pencilM B (Plane.Laurent.coeff B) ρ) = 0 := h0
    rw [this, Matrix.zero_mul, Matrix.mul_zero]
  have hadjU : adjugate (pen (companionAt B o) ρ) = 0 := by
    have : adjugate P = (adjugate (pen (companionAt B o) ρ)).submatrix o.symm o.symm := by
      simp only [P, ulab]
      rw [pen_submatrix, adjugate_submatrix_equiv_self]
    rw [hadjP] at this
    ext i j
    have := congrFun (congrFun this (o i)) (o j)
    simpa using this.symm
  apply hK
  simp [KU, hadjU]

/-! ### Rows satisfying (H) -/

/-- A row satisfying Hypothesis (H) has no zero entry. -/
lemma HypH.ne_zero {U : Mat n} {w : Vec n} (h : HypH U w) : ∀ ℓ, w ℓ ≠ 0 := by
  obtain ⟨E, L, ψ, hfr, hψ, hw | hw⟩ := h
  · exact w_ne_zero hfr hψ hw
  · have hw' : ∀ j, (((-w) j : ℤ) : ℝ) = ev ψ (col L j) := fun j => by
      simp only [Pi.neg_apply, Int.cast_neg, hw j, neg_neg]
    intro ℓ h0
    exact w_ne_zero hfr hψ hw' ℓ (by simp [h0])

/-! ### Completeness -/

/-- Two integer polynomials that agree with `f = det M(t)` for all `t ≠ 0` are equal. -/
lemma poly_unique {B : Mat (m + 1)} {F F' : ℤ[X]} (h : ∀ t : ℝ, t ≠ 0 → fPen B t = (realP F).eval t)
    (h' : ∀ t : ℝ, t ≠ 0 → fPen B t = (realP F').eval t) : F = F' := by
  have hR : realP F = realP F' := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.Ioi_infinite (0 : ℝ))
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    simp only [Set.mem_setOf_eq]
    rw [← h t ht0, ← h' t ht0]
  exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective hR

/-- `f_U` is monic of degree `n`. -/
lemma fU_monic {U : Mat n} (hU : IsUnitri U) : (fU U).Monic ∧ (fU U).natDegree = n := by
  rw [eq_3_1_charpoly hU]
  exact ⟨charpoly_monic _, by simp⟩

/-- At a compatible order, `f` is the monic polynomial `f_U` of degree `n` (Lemma 4.3 at this order). -/
lemma fIsPoly_fU {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) {o : Equiv.Perm (Fin (m + 1))}
    (ho : Compatible B o) : FIsPoly B (fU (companionAt B o)) :=
  ⟨(fU_monic (companionAt_isUnitri B o)).1, (fU_monic (companionAt_isUnitri B o)).2,
    fun _ ht => text_4_f hB hconn ho ht⟩

/-- `(companion Q)ᵀ - companion Q = Q` for skew-symmetric `Q`. -/
lemma companion_transpose_sub' {Q : Mat n} (hQ : IsSkew Q) : (companion Q)ᵀ - companion Q = Q := by
  ext a b
  simp only [sub_apply, transpose_apply, companion]
  by_cases hab : a = b
  · subst hab; simp; have := hQ a a; linarith
  · rw [if_neg (Ne.symm hab), if_neg hab]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h]; ring
    · rw [if_pos h, if_neg (not_lt.2 h.le), hQ b a]; ring

/-- `β` bounds the entries of `B`. -/
lemma abs_le_betaB (B : Mat n) (i j : Fin n) : |B i j| ≤ (betaB B : ℤ) := by
  have h : (B i j).natAbs ≤ Finset.univ.sup fun p : Fin n × Fin n => (B p.1 p.2).natAbs :=
    Finset.le_sup (f := fun p : Fin n × Fin n => (B p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  have h2 : (B i j).natAbs ≤ betaB B := h.trans (le_max_right _ _)
  rw [Int.abs_eq_natAbs]; exact_mod_cast h2

lemma epsRho_pos (n β : ℕ) (hn : 1 ≤ n) : 0 < epsRho n β := by
  unfold epsRho
  have hD : 0 < (Dn n β : ℝ) := by unfold Dn; positivity
  have hH : 0 < (Hn n β : ℝ) := by
    unfold Hn
    have : 0 < n * Dn n β := Nat.mul_pos hn (by unfold Dn; positivity)
    positivity
  positivity

/-- **Theorem 8.2, mutation-acyclic inputs get the answer yes (indefinite case).** If `B` is connected and
mutation-acyclic and `S` is indefinite, steps 1 and 3–6 of Algorithm 8.1 answer yes, for every choice
`C`. -/
theorem runCore_complete (C : Choices) {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B)
    (hma : MutationAcyclic B) (hS : Indefinite (Smat B)) : runCore C B = true := by
  obtain ⟨ρ, ⟨F0, hF0, hρ0, h1, hmult0⟩, ⟨z0, hz00, hz0⟩, hall⟩ := thm_4_8 hB hconn hma hS
  have hρne : ρ ≠ 0 := by linarith
  -- a compatible order: `f = f_{U₀}`
  obtain ⟨-, -, ⟨o0, ho0⟩, hall0⟩ := hall z0 hz00 hz0
  obtain ⟨hcomp0, -, Q0, L0, hst0, hfr0⟩ := hall0 o0 ho0
  have hF0eq : F0 = fU (companionAt B o0) := poly_unique hF0 (fIsPoly_fU hB hconn hcomp0).2.2
  subst hF0eq
  have h60 : Setting6 (companionAt B o0) Q0 L0 := ⟨companionAt_isUnitri B o0, hst0, hfr0⟩
  obtain ⟨η0, ξ0, hP0⟩ := exists_perron_at h60 hρ0
  obtain ⟨-, hK0, -⟩ := lemma_6_1 h60 hP0
  -- the chosen column of `adj M(ρ)` is a nonzero kernel vector
  obtain ⟨c, hc⟩ : ∃ c, C.col (adjM B ρ) = some c := by
    cases h : C.col (adjM B ρ) with
    | none => exact absurd (C.col_none _ h) (adjM_ne_zero hB hconn hcomp0 hρne hK0)
    | some c => exact ⟨c, rfl⟩
  set z := zCol B ρ c with hzdef
  have hz0' : z ≠ 0 := by
    obtain ⟨i, hi⟩ := C.col_some _ c hc
    exact fun e => hi (by have := congrFun e i; simpa [hzdef, zCol] using this)
  have hker : pencilM B (Plane.Laurent.coeff B) ρ *ᵥ z = 0 := by
    have hdet : (pencilM B (Plane.Laurent.coeff B) ρ).det = 0 := by
      rw [← fPen, (fIsPoly_fU hB hconn hcomp0).2.2 ρ hρne]; exact hρ0.1
    ext i
    have := congrFun (congrFun (mul_adjugate (pencilM B (Plane.Laurent.coeff B) ρ)) i) c
    rw [hdet, zero_smul] at this
    simpa [mulVec, dotProduct, mul_apply, hzdef, zCol, adjM] using this
  obtain ⟨hznz, hacyc, -, hallo⟩ := hall z hz0' hker
  -- the chosen order
  set o := ordOf C B ρ c
  have ho : ∀ i j, UstarRel B z i j → opos o i < opos o j := C.ext_spec _ hacyc
  obtain ⟨hcomp, hpass, Q, L, hst, hfr⟩ := hallo o ho
  set U := companionAt B o
  have hU : IsUnitri U := companionAt_isUnitri B o
  have hFU : FIsPoly B (fU U) := fIsPoly_fU hB hconn hcomp
  have hfUU : fU (companionAt B o0) = fU U := FIsPoly.unique (fIsPoly_fU hB hconn hcomp0) hFU
  rw [hfUU] at hρ0 hmult0
  have h6 : Setting6 U Q L := ⟨hU, hst, hfr⟩
  -- step 5
  obtain ⟨η, ξ, hP⟩ := exists_perron_at h6 hρ0
  obtain ⟨-, hK, hx, hxne, heig⟩ := lemma_6_1 h6 hP
  have hPR : PerronRoot U ρ := ⟨hρ0, h1, hmult0⟩
  obtain ⟨-, ηs, hηs, hsts⟩ := def_4_5_any hU hpass hPR hxne heig
  -- step 6: Theorem 6.3
  set β := betaB B
  have hβ : ∀ i j, i ≠ j → |U i j| ≤ β := companionAt_abs_le (fun i j => abs_le_betaB B i j) o
  set ρh := C.approx ρ (epsRho (m + 1) β)
  have hρh : (ρh : ℝ) ≤ ρ := C.approx_le _ _
  have hρh' : ρ - ρh ≤ (Hn (m + 1) β : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) / (2 * Dn (m + 1) β) :=
    C.approx_close _ _ (epsRho_pos _ _ (by omega))
  set w := trialRow C U β ρ
  have hw : ∀ j, 1 ≤ j → j ≤ m + 1 + 1 → ∀ i,
      |(w j i : ℝ) - Mn (m + 1) β * (xRow U ρ i - tj (m + 1) ρh j * yRow U ρ i)| ≤ 1 :=
    fun j _ _ i => C.rnd_close _
  obtain ⟨⟨j, hj1, hj2, hH⟩, -⟩ := thm_6_3 h6 hβ hρ0 hρh hρh' w hw
  have hw0 := hH.ne_zero
  obtain ⟨-, W, hW, -⟩ := thm_5_11 hU hH
  obtain ⟨-, hfrV⟩ := prop_5_4 hU hw0 hW
  -- the check of step 6
  have hUconn : IsConnected (Uᵀ - U) := by
    have e : (companion (relabel o B))ᵀ - companion (relabel o B) = relabel o B :=
      companion_transpose_sub' (fun i j => hB (o i) (o j))
    show IsConnected ((companionAt B o)ᵀ - companionAt B o)
    rw [companionAt, e]; exact isConnected_relabel hconn o
  have hGU : Indefinite (U + Uᵀ) := by
    have hdetL : L.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det hfr.1
      rw [det_mul, det_mul, det_transpose, h0, det_unitri hU] at this
      simp at this
    have := indefinite_congr hdetL hst.indef
    convert this using 1
    rw [← hfr.1]; simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]
  have hGV : Indefinite ((Wᵀ * U * W) + (Wᵀ * U * W)ᵀ) := by
    have hdetW : W.det ≠ 0 := by
      intro h0
      have := det_unitri hfrV.1.1
      rw [det_mul, det_mul, det_transpose, h0] at this
      simp at this
    have := indefinite_congr hdetW hGU
    convert this using 1
    simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  refine runCore_eq_true.2 ⟨fU U, ρ, c, hFU, hρ0, h1, hmult0, hc, hznz, hacyc, fun t => det_pen U t,
    ⟨hK, hx, ηs, hηs, hsts⟩, j, hj1, hj2, hw0, W, hW, isConnected_of_frame hfrV hU hUconn, hGV⟩

end QuiverMutation.Paper

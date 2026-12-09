import QuiverMutation.SkewP.SevenS
import QuiverMutation.UnitBase

/-!
# The c-vector companion, skew-symmetrizable: admissibility, PSD, the guard, the isotropic invariant (SKEWP, M3)

Symmetrizable versions of `UnitAdmissible.lean`, `UnitPSD.lean`, `UnitRad.lean` (seed part) and `UnitBase.lean`.
Let `IsSymz d Q₀`, `Q₀` upper labelled, `t = seedOf Q₀ ks`.

* `cGramS d Q₀ ks = (c_i, c_j)` in the `symz d Q₀ = D A₀` form (Seven's quasi-Cartan companion, symmetrized).
* `AdmissibleS d S B`: `S_ii = 2 d_i`, `|S_ij| = |d_i b_ij|`, and on every chordless cycle the number of positive
  entries of `S` is odd iff the cycle is oriented (Seven's admissible quasi-Cartan companions [Seven, TAMS 2011]
  for skew-symmetrizable `B`, in the symmetrized form `S = D A'`). `cGramS_admissible_st`: the c-vector companion
  is admissible (from Theorem P, `thmPS_st`; staged on `STAllS`).
* `cGramS_psd`: `cGramS` is positive semidefinite when `symz d Q₀` is (finite or affine type); hence
  `abs_mul_le_four_st` (`|b_ij b_ji| ≤ 4` at every seed) and `abs_le_four_st` (`|b_ij| ≤ 4`): the guard.
* `rad_mutateS`: `RadAt` survives mutations away from `v`; `rad_baseS`: `RadAt` holds somewhere at every seed of a
  connected finite or affine `Q₀`. These only need sign-coherence (`rootSC_of_isSymz`), not Speyer–Thomas.
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {Q0 : Mat n}

/-- Sign-coherence of `c`-vectors of a skew-symmetrizable matrix. -/
lemma cvec_scS (h : IsSymz d Q0) (ks : List (Fin n)) (k : Fin n) :
    Nonneg ((seedOf Q0 ks).cvec k) ∨ Nonpos ((seedOf Q0 ks).cvec k) :=
  rootSC_of_isSymz h.1 h.2 ks k

/-- The Gram matrix of the c-vectors of a seed in the symmetrized form `symz d Q₀`. -/
def cGramS (d : Fin n → ℤ) (Q0 : Mat n) (ks : List (Fin n)) : Mat n :=
  fun i j => bil (symz d Q0) ((seedOf Q0 ks).cvec i) ((seedOf Q0 ks).cvec j)

lemma cGramS_eq_aTS (ks : List (Fin n)) (i j : Fin n) : cGramS d Q0 ks i j = aTS d Q0 ks i j := rfl

lemma cGramS_symm (h : IsSymz d Q0) (ks : List (Fin n)) (i j : Fin n) : cGramS d Q0 ks i j = cGramS d Q0 ks j i :=
  bil_symz_comm h _ _

/-- An admissible quasi-Cartan companion of the skew-symmetrizable `B`, in symmetrized form `S = D A'`. -/
def AdmissibleS (d : Fin n → ℤ) (S B : Mat n) : Prop :=
  (∀ i, S i i = 2 * d i) ∧ (∀ i j, i ≠ j → |S i j| = |d i * B i j|) ∧
  ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w →
    (Odd ((Finset.univ.filter fun i => 0 < S (w i) (w (finRotate ℓ i))).card) ↔ (IsFwd B w ∨ IsBwd B w))

/-- **The c-vector companion is admissible** (skew-symmetrizable; staged on `STAllS`). -/
theorem cGramS_admissible_st (hST : STAllS) (h : IsSymz d Q0) (hup : UpperLabelled Q0) (ks : List (Fin n)) :
    AdmissibleS d (cGramS d Q0 ks) (seedOf Q0 ks).B := by
  set t := seedOf Q0 ks
  obtain ⟨σ, hgram, key, -⟩ := aTS_order hST h hup ks
  have hΛ : InLambda t.B σ := thmPS_st hST h hup ks hgram
  have hBskew := BT_skew h ks
  refine ⟨fun i => aTS_self hST h hup ks i, fun i j hij => aTS_abs hST h hup ks hij, fun ℓ w hw => ?_⟩
  set f : Fin ℓ → ℤ := fun i =>
    (if 0 < t.B (w i) (w (finRotate ℓ i)) ∧ opos σ (w (finRotate ℓ i)) < opos σ (w i) then 1 else 0) -
      (if t.B (w i) (w (finRotate ℓ i)) < 0 ∧ opos σ (w i) < opos σ (w (finRotate ℓ i)) then 1 else 0)
  have hwind : wind t.B σ w = ∑ i, f i := rfl
  have hf3 : ∀ i, f i = -1 ∨ f i = 0 ∨ f i = 1 := fun i => by
    simp only [f]
    split_ifs with h1 h2
    · exact absurd (h1.1.trans h2.1) (lt_irrefl _)
    all_goals norm_num
  have hpos : ∀ i, (0 < cGramS d Q0 ks (w i) (w (finRotate ℓ i)) ↔ f i ≠ 0) := fun i => by
    have hβ := hw.adj i
    have hne : w i ≠ w (finRotate ℓ i) := fun e => hβ (by rw [e]; exact (seedB_symz h ks).diag _)
    have hpq : (σ.symm (w i)).val ≠ (σ.symm (w (finRotate ℓ i))).val := fun e =>
      hne (σ.symm.injective (Fin.ext e))
    have e1 : 0 < BT d Q0 ks (w i) (w (finRotate ℓ i)) ↔ 0 < t.B (w i) (w (finRotate ℓ i)) :=
      BT_pos_iff h ks (w i) (w (finRotate ℓ i))
    have e2 : BT d Q0 ks (w i) (w (finRotate ℓ i)) < 0 ↔ t.B (w i) (w (finRotate ℓ i)) < 0 :=
      BT_neg_iff h ks (w i) (w (finRotate ℓ i))
    rw [cGramS_eq_aTS, key _ _ hne]
    simp only [f, opos, ← e1, ← e2]
    split_ifs <;> omega
  have hfilter : (Finset.univ.filter fun i => 0 < cGramS d Q0 ks (w i) (w (finRotate ℓ i))) =
      Finset.univ.filter fun i => f i ≠ 0 := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hpos i
  rw [hfilter, ← odd_sum_iff f hf3, ← hwind, hΛ ℓ w hw]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

/-! ### Positive semidefiniteness and the guard -/

/-- The form of `cGramS` is the form of the c-vector combinations. -/
lemma bil_cGramS (ks : List (Fin n)) (x y : Vec n) :
    bil (cGramS d Q0 ks) x y =
      bil (symz d Q0) (∑ i, x i • (seedOf Q0 ks).cvec i) (∑ j, y j • (seedOf Q0 ks).cvec j) := by
  rw [bil_sum_left]; simp only [bil_sum_right]
  rw [bil_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [cGramS]; ring

/-- **The c-vector companion is positive semidefinite** when `symz d Q₀` is. -/
theorem cGramS_psd (ks : List (Fin n)) (hpsd : ∀ x : Vec n, 0 ≤ bil (symz d Q0) x x) :
    ∀ x : Vec n, 0 ≤ bil (cGramS d Q0 ks) x x := fun x => by
  rw [bil_cGramS]; exact hpsd _

/-- On a positive semidefinite symmetric `S` with `S_ii = 2 d_i`: `S_ij² ≤ 4 d_i d_j`. -/
lemma sq_le_of_psd {S : Mat n} (hsym : ∀ i j, S i j = S j i) (hdiag : ∀ i, S i i = 2 * d i) (hd : ∀ i, 0 < d i)
    (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) (i j : Fin n) : S i j * S i j ≤ 4 * d i * d j := by
  have hs : ∀ p q, simple p ⬝ᵥ (S *ᵥ simple q) = S p q := fun p q => by
    simp [simple, mulVec, dotProduct, Pi.single_apply]
  have h := hpsd ((2 * d j) • simple i + (-S i j) • simple j)
  unfold bil at h
  rw [mulVec_add, mulVec_smul, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_smul, hs, hs, hs, hs, hdiag, hdiag, hsym j i] at h
  simp only [smul_eq_mul] at h
  have hdj := hd j
  nlinarith

/-- **The guard (product form)**: at every seed of the mutation class of a finite or affine acyclic
skew-symmetrizable `Q₀`, `|b_ij b_ji| ≤ 4`. -/
theorem abs_mul_le_four_st (hST : STAllS) (h : IsSymz d Q0) (hup : UpperLabelled Q0) (ks : List (Fin n))
    (hpsd : ∀ x : Vec n, 0 ≤ bil (symz d Q0) x x) (i j : Fin n) :
    |(seedOf Q0 ks).B i j * (seedOf Q0 ks).B j i| ≤ 4 := by
  have hBs := seedB_symz h ks
  by_cases hij : i = j
  · subst hij; rw [hBs.diag]; norm_num
  obtain ⟨hdiag, habs, -⟩ := cGramS_admissible_st hST h hup ks
  have hsq := sq_le_of_psd (cGramS_symm h ks) hdiag h.pos (cGramS_psd ks hpsd) i j
  have e1 : cGramS d Q0 ks i j * cGramS d Q0 ks i j = (d i * (seedOf Q0 ks).B i j) * (d i * (seedOf Q0 ks).B i j) := by
    rw [← abs_mul_abs_self, habs i j hij, abs_mul_abs_self]
  have e2 : d i * (seedOf Q0 ks).B i j * (d i * (seedOf Q0 ks).B i j) =
      -(d i * d j) * ((seedOf Q0 ks).B i j * (seedOf Q0 ks).B j i) := by
    linear_combination (d i * (seedOf Q0 ks).B i j) * hBs.2 i j
  rw [e1, e2] at hsq
  have hdd : 0 < d i * d j := mul_pos (h.pos i) (h.pos j)
  have hnp : (seedOf Q0 ks).B i j * (seedOf Q0 ks).B j i ≤ 0 := by
    have := hBs.2 i j
    have hdi := h.pos i; have hdj := h.pos j
    rcases le_or_gt 0 ((seedOf Q0 ks).B i j) with hb | hb
    · have : (seedOf Q0 ks).B j i ≤ 0 := by nlinarith
      nlinarith
    · have : 0 ≤ (seedOf Q0 ks).B j i := by nlinarith
      nlinarith
  rw [abs_of_nonpos hnp]
  nlinarith

/-- **The guard**: at every seed of the mutation class of a finite or affine acyclic skew-symmetrizable `Q₀`,
`|b_ij| ≤ 4`. -/
theorem abs_le_four_st (hST : STAllS) (h : IsSymz d Q0) (hup : UpperLabelled Q0) (ks : List (Fin n))
    (hpsd : ∀ x : Vec n, 0 ≤ bil (symz d Q0) x x) (i j : Fin n) : |(seedOf Q0 ks).B i j| ≤ 4 := by
  have hBs := seedB_symz h ks
  have hm := abs_mul_le_four_st hST h hup ks hpsd i j
  by_cases h0 : (seedOf Q0 ks).B i j = 0
  · rw [h0]; norm_num
  have h1 : (seedOf Q0 ks).B j i ≠ 0 := fun e => h0 (by
    have := hBs.2 i j; rw [e, mul_zero, neg_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (h.pos i).ne')
  rw [abs_mul] at hm
  have : 1 ≤ |(seedOf Q0 ks).B j i| := Int.one_le_abs h1
  nlinarith [abs_nonneg ((seedOf Q0 ks).B i j)]

/-! ### The isotropic invariant -/

/-- Re-expressing a c-vector combination across one mutation. -/
lemma cvec_comb_mutateS (h : IsSymz d Q0) (ks : List (Fin n)) (k : Fin n) (x : Vec n) :
    ∃ y : Vec n, (∀ i, i ≠ k → y i = x i) ∧ (y = 0 → x = 0) ∧
      ∑ i, x i • (seedOf Q0 (ks ++ [k])).cvec i = ∑ i, y i • (seedOf Q0 ks).cvec i := by
  classical
  set t := seedOf Q0 ks with ht
  have hsc := cvec_scS h ks k
  set y : Vec n := Function.update x k (∑ i ∈ Finset.univ.erase k, mcoef t k i * x i - x k) with hy
  refine ⟨y, fun i hi => by rw [hy, Function.update_of_ne hi], fun hy0 => funext fun i => ?_, ?_⟩
  · have h2 : ∑ j ∈ Finset.univ.erase k, mcoef t k j * x j = 0 := Finset.sum_eq_zero fun j hj => by
      have := congrFun hy0 j
      rw [hy, Function.update_of_ne (Finset.ne_of_mem_erase hj)] at this
      rw [this, Pi.zero_apply, mul_zero]
    by_cases hik : i = k
    · have h1 := congrFun hy0 k
      rw [hy, Function.update_self, h2] at h1
      rw [hik, Pi.zero_apply]; simpa using h1
    · have := congrFun hy0 i; rwa [hy, Function.update_of_ne hik] at this
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    rw [seedOf_append_singleton, cvec_mutate_k']
    have e1 : ∀ i ∈ Finset.univ.erase k, x i • (t.mutate k).cvec i =
        x i • t.cvec i + (mcoef t k i * x i) • t.cvec k := fun i hi => by
      rw [cvec_mutate _ _ hsc (Finset.ne_of_mem_erase hi), smul_add, smul_smul, mul_comm]
    have e2 : ∀ i ∈ Finset.univ.erase k, y i • t.cvec i = x i • t.cvec i := fun i hi => by
      rw [hy, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib, ← Finset.sum_smul, hy,
      Function.update_self, sub_smul, smul_neg]
    abel

/-- **The c-vectors are linearly independent.** -/
theorem cvec_indepS (h : IsSymz d Q0) (ks : List (Fin n)) (x : Vec n)
    (hx : ∑ i, x i • (seedOf Q0 ks).cvec i = 0) : x = 0 := by
  induction ks using List.reverseRecOn generalizing x with
  | nil =>
    rw [cvec_nil] at hx
    funext j
    have := congrFun hx j
    simpa [simple, Pi.single_apply] using this
  | append_singleton ks k ih =>
    obtain ⟨y, -, hyx, hcomb⟩ := cvec_comb_mutateS h ks k x
    exact hyx (ih y (hcomb ▸ hx))

/-- **The invariant survives a mutation away from `v`.** -/
theorem rad_mutateS (h : IsSymz d Q0) (ks : List (Fin n)) {k v : Fin n} (hkv : k ≠ v)
    (hR : RadAt (cGramS d Q0 ks) v) : RadAt (cGramS d Q0 (ks ++ [k])) v := by
  intro x hx hq
  obtain ⟨y, hyx, hy0, hcomb⟩ := cvec_comb_mutateS h ks k x
  have hyv : y v = x v := hyx v hkv.symm
  have hyne : y ≠ 0 := fun e => hx (hy0 e)
  have hqy : bil (cGramS d Q0 ks) y y = 0 := by rw [bil_cGramS, ← hcomb, ← bil_cGramS]; exact hq
  rw [← hyv]; exact hR y hyne hqy

/-- The invariant survives any mutation sequence avoiding `v`. -/
theorem rad_mutateSeqS (h : IsSymz d Q0) (ks ls : List (Fin n)) {v : Fin n} (hls : ∀ k ∈ ls, k ≠ v)
    (hR : RadAt (cGramS d Q0 ks) v) : RadAt (cGramS d Q0 (ks ++ ls)) v := by
  induction ls generalizing ks with
  | nil => simpa using hR
  | cons k ls ih =>
    rw [show ks ++ k :: ls = (ks ++ [k]) ++ ls by simp]
    exact ih (ks ++ [k]) (fun j hj => hls j (List.mem_cons_of_mem _ hj))
      (rad_mutateS h ks (hls k List.mem_cons_self) hR)

/-- **Full support.** In a connected positive semidefinite symmetrized Cartan form, a nonzero isotropic vector has
no zero coordinate. -/
theorem isotropic_full_supportS {Q : Mat n} (hQ : IsSymz d Q) (hconn : IsConnected Q)
    (hpsd : ∀ x : Vec n, 0 ≤ bil (symz d Q) x x) {u : Vec n} (hu : u ≠ 0) (hq : bil (symz d Q) u u = 0)
    (i : Fin n) : u i ≠ 0 := by
  classical
  set a : Vec n := fun j => |u j| with ha
  have hqa : bil (symz d Q) a a ≤ bil (symz d Q) u u := by
    rw [bil_eq_sum, bil_eq_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [a, symz, cartan]
    have hdi := hQ.pos i
    split_ifs with h
    · rw [h]
      have e := abs_mul_abs_self (u j)
      linear_combination (d j * 2) * e
    · have h1 : u i * u j ≤ |u i| * |u j| := by rw [← abs_mul]; exact le_abs_self _
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hdi.le (abs_nonneg (Q i j)))]
  have hqa0 : bil (symz d Q) a a = 0 := le_antisymm (hqa.trans hq.le) (hpsd a)
  have hker := isotropic_bil_zero (fun i j => (symz_symm hQ i j).symm) hpsd hqa0
  have hclosed : ∀ i j, u i = 0 → Q i j ≠ 0 → u j = 0 := fun i j hi hij => by
    have h0 : ∑ l, a l * symz d Q l i = 0 := by
      rw [← hker (simple i)]; simp [bil, simple, mulVec, dotProduct, Pi.single_apply]
    have hnp : ∀ l ∈ Finset.univ, a l * symz d Q l i ≤ 0 := fun l _ => by
      simp only [a, symz, cartan]
      have hdl := hQ.pos l
      split_ifs with h
      · rw [h, hi, abs_zero, zero_mul]
      · nlinarith [abs_nonneg (u l), abs_nonneg (Q l i), mul_nonneg hdl.le (abs_nonneg (Q l i))]
    have hj := (Finset.sum_eq_zero_iff_of_nonpos hnp).1 h0 j (Finset.mem_univ _)
    have hji : j ≠ i := fun h => hij (by rw [h]; exact hQ.diag i)
    simp only [a, symz, cartan, if_neg hji] at hj
    have hQji : Q j i ≠ 0 := fun e => hij (by
      have := hQ.2 i j; rw [e, mul_zero, neg_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (hQ.pos i).ne')
    have hdQ : d j * -|Q j i| ≠ 0 := mul_ne_zero (hQ.pos j).ne' (neg_ne_zero.2 (abs_ne_zero.2 hQji))
    rcases mul_eq_zero.1 hj with h | h
    · exact abs_eq_zero.1 h
    · exact absurd h hdQ
  intro hi
  apply hu; funext j
  have hr := hconn i j
  induction hr with
  | refl => exact hi
  | tail _ hbc ih => exact hclosed _ _ ih hbc

/-- **The base of the invariant.** Every seed of a connected acyclic skew-symmetrizable `Q₀` with positive
semidefinite `symz d Q₀` has a vertex `v` with `RadAt (cGramS d Q₀ ks) v`. -/
theorem rad_baseS (h : IsSymz d Q0) (ks : List (Fin n)) (hconn : IsConnected Q0)
    (hpsd : ∀ x : Vec n, 0 ≤ bil (symz d Q0) x x) (hn : 0 < n) : ∃ v, RadAt (cGramS d Q0 ks) v := by
  classical
  by_cases hex : ∃ x : Vec n, x ≠ 0 ∧ bil (cGramS d Q0 ks) x x = 0
  · obtain ⟨x0, hx0, hq0⟩ := hex
    obtain ⟨v, hv⟩ : ∃ v, x0 v ≠ 0 := by
      by_contra hc; push Not at hc; exact hx0 (funext hc)
    refine ⟨v, fun x hx hq hxv => ?_⟩
    set c := (seedOf Q0 ks).cvec
    set u := ∑ i, x i • c i with hu_def
    set u0 := ∑ i, x0 i • c i with hu0_def
    have hu : u ≠ 0 := fun e => hx (cvec_indepS h ks x e)
    have hqu : bil (symz d Q0) u u = 0 := by rw [← bil_cGramS]; exact hq
    have hqu0 : bil (symz d Q0) u0 u0 = 0 := by rw [← bil_cGramS]; exact hq0
    set a : Fin n := ⟨0, hn⟩
    have hRA : RadAt (symz d Q0) a := fun w hw hqw => isotropic_full_supportS h hconn hpsd hw hqw a
    have hz : u0 a • u = u a • u0 := hRA.prop (fun i j => (symz_symm h i j).symm) hpsd hqu hqu0
    have hlin : ∑ i, (u0 a • x - u a • x0) i • c i = u0 a • u - u a • u0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib, hu_def, hu0_def,
        Finset.smul_sum, smul_smul]
    have hx' := cvec_indepS h ks _ (hlin.trans (sub_eq_zero.2 hz))
    have e := congrFun hx' v
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hxv, mul_zero, zero_sub, neg_eq_zero,
      Pi.zero_apply] at e
    exact mul_ne_zero (isotropic_full_supportS h hconn hpsd hu hqu a) hv e
  · push Not at hex
    exact ⟨⟨0, hn⟩, fun x hx hq _ => hex x hx hq⟩

end QuiverMutation.SkewP

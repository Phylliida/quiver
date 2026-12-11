import QuiverMutation.SkewUG.FoldCompS

/-!
# The real-root test for symmetrizable GCMs (SKEWAFF2)

`rootTestS A v : Bool` decides `IsRR A v` for every symmetrizable GCM `A` (`SGCM A d`), **`rootTestS_iff`**.

## The algorithm (`ε = 1/10000`)

* Reject mixed-sign `v`; negate a nonpositive `v` to `x ≥ 0`.
* With fuel `n (20000 · size (ht x) + 1) + 1`, repeat a **phase** (`loopS`) on `x ≥ 0`:
  - `T = {i : x_i > 0, −10000 (A x)_i ≤ x_i}` (`smallT`); if `T` is the support `D`, accept iff the terminal test
    `termG` accepts `x` restricted to `D` (`termS`);
  - otherwise fold `T` (`foldT`: every component of `T` is folded by the PD simulation and, when that does not
    finish, by the affine fast path `fastS`); reject unless the result `x'` has `0 ≤ x' ≤ x`; continue with `x'`.

## Correctness

* Soundness (`loopS_sound`): folds are products of simple reflections (`foldT_isRR`); the terminal test is
  sound (`termG_sound`) and real roots supported in `D` are real roots of `A_D` (`isRR_restrict_iff`).
* Completeness (`loopS_complete`): `D·A` is positive semidefinite on `T` (gap lemma `psdOn_of_smallS`), so the
  fold is complete (`foldT_complete`); the folded vector is a nonnegative real root, and by `progressS` the
  potential `PsiS` drops, so the fuel suffices; at the end the support is connected (`conn_of_rootS`) and positive
  semidefinite, where `termG` is complete (`termG_complete`).
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

variable {n : ℕ}

/-! ### The algorithm -/

section Alg

variable (A : Matrix (Fin n) (Fin n) ℤ)

/-- The small set `T = {i : x_i > 0, −10000 (A x)_i ≤ x_i}`. -/
def smallT (x : Fin n → ℤ) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < x i ∧ -10000 * pairC A x i ≤ x i

/-- The (positive) support. -/
def suppP (x : Fin n → ℤ) : Finset (Fin n) := Finset.univ.filter fun i => 0 < x i

/-- The terminal test on the support. -/
def termS (x : Fin n → ℤ) : Bool := termG (resM A (suppP x)) (resV (suppP x) x)

/-- The phases, with fuel. -/
def loopS : ℕ → (Fin n → ℤ) → Bool
  | 0, _ => false
  | f + 1, x =>
    if ∀ i, 0 < x i → -10000 * pairC A x i ≤ x i then termS A x
    else
      match foldT A (smallT A x) x with
      | none => false
      | some x' => if ∀ j, 0 ≤ x' j ∧ x' j ≤ x j then loopS f x' else false

/-- The drop constant. -/
def KdS : ℕ := 20000

/-- The fuel of the phase loop. -/
def fuelS (x : Fin n → ℤ) : ℕ := n * (KdS * Nat.size (ht x).toNat + 1) + 1

/-- **The real-root test.** -/
def rootTestS (v : Fin n → ℤ) : Bool :=
  if ∀ i, 0 ≤ v i then loopS A (fuelS v) v
  else if ∀ i, v i ≤ 0 then loopS A (fuelS (-v)) (-v)
  else false

end Alg

variable {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}

lemma mem_smallT {x : Fin n → ℤ} {i : Fin n} : i ∈ smallT A x ↔ 0 < x i ∧ -10000 * pairC A x i ≤ x i := by
  simp [smallT]

lemma mem_suppP {x : Fin n → ℤ} {i : Fin n} : i ∈ suppP x ↔ 0 < x i := by simp [suppP]

/-! ### Restriction to the support -/

lemma Q_extV (D : Finset (Fin n)) (y : D → ℤ) :
    Q (DA A d) (extV D y) (extV D y) = Q (DA (resM A D) (fun a => d a)) y y := by
  unfold Q
  have h1 : ∀ i, ∑ j, extV D y i * DA A d i j * extV D y j = ∑ b : D, extV D y i * DA A d i b * y b :=
    fun i => sum_extV D (fun j => extV D y i * DA A d i j) y
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  have h2 : ∀ i, ∑ b : D, extV D y i * DA A d i b * y b = (∑ b : D, DA A d i b * y b) * extV D y i :=
    fun i => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.sum_congr rfl fun i _ => h2 i, sum_extV D (fun i => ∑ b : D, DA A d i b * y b) y]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [DA, resM]; ring

lemma psd_resM {D : Finset (Fin n)} (hpsd : UGStrategy.PSDon (DA A d) D) (y : D → ℤ) :
    0 ≤ Q (DA (resM A D) (fun a => d a)) y y := by
  rw [← Q_extV]
  exact hpsd _ fun j hj => by simp [extV, hj]

lemma connS_resM (h : SGCM A d) {D : Finset (Fin n)} (hconn : ConnOn A D) : ConnS (resM A D) := by
  intro a b
  have key : ∀ j, Relation.ReflTransGen (AdjOn A D) (a : Fin n) j → ∀ hj : j ∈ D,
      Relation.ReflTransGen (fun a b => resM A D a b ≠ 0) a ⟨j, hj⟩ := by
    intro j hj
    induction hj with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail k l _ hst ih =>
      intro hl
      exact Relation.ReflTransGen.tail (ih hst.1) hst.2.2
  exact key _ (hconn _ a.2 _ b.2) b.2

lemma suppZ_eq_suppP {x : Fin n → ℤ} (hx0 : ∀ k, 0 ≤ x k) : suppZ x = suppP x := by
  ext i
  rw [mem_suppZ, mem_suppP]
  exact ⟨fun h => lt_of_le_of_ne (hx0 i) (Ne.symm h), fun h => h.ne'⟩

lemma termS_iff (h : SGCM A d) {x : Fin n → ℤ} (hx0 : ∀ k, 0 ≤ x k) :
    termS A x = true → IsRR A x := by
  intro ht
  have := termG_sound (sgcm_resM h (suppP x)) ht
  exact (isRR_restrict_iff h hx0 fun i hi => le_antisymm (not_lt.1 fun h' => hi (mem_suppP.2 h')) (hx0 i)).2 this

lemma termS_complete (h : SGCM A d) {x : Fin n → ℤ} (hx : IsRR A x) (hx0 : ∀ k, 0 ≤ x k)
    (hpsd : UGStrategy.PSDon (DA A d) (suppP x)) : termS A x = true := by
  have hxD : ∀ i, i ∉ suppP x → x i = 0 := fun i hi =>
    le_antisymm (not_lt.1 fun h' => hi (mem_suppP.2 h')) (hx0 i)
  have hconn := conn_of_rootS h hx hx0
  rw [suppZ_eq_suppP hx0] at hconn
  exact termG_complete (sgcm_resM h _) (psd_resM hpsd) (connS_resM h hconn)
    ((isRR_restrict_iff h hx0 hxD).1 hx) (fun k => hx0 k)

/-! ### Soundness -/

theorem loopS_sound (h : SGCM A d) :
    ∀ (f : ℕ) (x : Fin n → ℤ), (∀ i, 0 ≤ x i) → loopS A f x = true → IsRR A x := by
  intro f
  induction f with
  | zero => intro x _ hl; simp [loopS] at hl
  | succ f ih =>
    intro x hx hl
    simp only [loopS] at hl
    split_ifs at hl with hT
    · exact termS_iff h hx hl
    · split at hl
      · simp at hl
      · rename_i x' hx'
        split_ifs at hl with hc
        exact (foldT_isRR A h _ hx').1 (ih x' (fun j => (hc j).1) hl)

/-! ### Progress -/

/-- **Progress.** Let `x ≥ 0`, `y` a positive coordinate outside the small set, and `x'` a nonnegative vector
with `Q(x', x') > 0`, `x' ≤ x`, equal to `x` outside the small set, with nonpositive pairings on the small set.
Then some coordinate drops by the factor `20000/20001`. -/
theorem progressS (h : SGCM A d) {x x' : Fin n → ℤ} {y : Fin n} (hy0 : 0 < x y)
    (hy : x y < -10000 * pairC A x y) (hx'n : ∀ j, 0 ≤ x' j) (hle : ∀ j, x' j ≤ x j)
    (hout : ∀ j, ¬ (0 < x j ∧ -10000 * pairC A x j ≤ x j) → x' j = x j)
    (hend : ∀ σ, 0 < x σ ∧ -10000 * pairC A x σ ≤ x σ → pairC A x' σ ≤ 0)
    (hQ : 0 < Q (DA A d) x' x') : ∃ j, 20001 * x' j < 20000 * x j := by
  by_contra hcon
  push Not at hcon
  have hneg : ∀ i, 0 < x i → x i < -10000 * pairC A x i → pairC A x' i < 0 := by
    intro i hi hiT
    have hxi : x' i = x i := hout i (fun h' => by linarith [h'.2])
    have e1 : pairC A x' i = 2 * x' i + ∑ l ∈ Finset.univ.erase i, A i l * x' l := by
      rw [pairC, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h.diag]
    have e2 : pairC A x i = 2 * x i + ∑ l ∈ Finset.univ.erase i, A i l * x l := by
      rw [pairC, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h.diag]
    have hle2 : ∑ l ∈ Finset.univ.erase i, A i l * (20001 * x' l) ≤
        ∑ l ∈ Finset.univ.erase i, A i l * (20000 * x l) := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hli : i ≠ l := fun h' => (Finset.mem_erase.1 hl).1 (h' ▸ rfl)
      exact mul_le_mul_of_nonpos_left (hcon l) (h.off i l hli)
    have e3 : ∑ l ∈ Finset.univ.erase i, A i l * (20001 * x' l) =
        20001 * ∑ l ∈ Finset.univ.erase i, A i l * x' l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    have e4 : ∑ l ∈ Finset.univ.erase i, A i l * (20000 * x l) =
        20000 * ∑ l ∈ Finset.univ.erase i, A i l * x l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e3, e4] at hle2
    linarith
  have hQe : Q (DA A d) x' x' = ∑ i, d i * (x' i * pairC A x' i) := by
    unfold Q pairC DA
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hterm : ∀ i, d i * (x' i * pairC A x' i) ≤ 0 := by
    intro i
    refine mul_nonpos_of_nonneg_of_nonpos (h.pos i).le ?_
    rcases lt_or_ge 0 (x i) with hi | hi
    · by_cases hT : -10000 * pairC A x i ≤ x i
      · exact mul_nonpos_of_nonneg_of_nonpos (hx'n i) (hend i ⟨hi, hT⟩)
      · exact mul_nonpos_of_nonneg_of_nonpos (hx'n i) (hneg i hi (by linarith)).le
    · have : x' i = 0 := le_antisymm ((hle i).trans hi) (hx'n i)
      rw [this, zero_mul]
  have hy' : d y * (x' y * pairC A x' y) < 0 := by
    have hxy : x' y = x y := hout y (fun h' => by linarith [h'.2])
    rw [hxy]
    exact mul_neg_of_pos_of_neg (h.pos y) (mul_neg_of_pos_of_neg hy0 (hneg y hy0 hy))
  have : Q (DA A d) x' x' < 0 := by
    rw [hQe, ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    have : ∑ i ∈ Finset.univ.erase y, d i * (x' i * pairC A x' i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => hterm i
    linarith
  omega

/-! ### The potential -/

lemma one_le_KdS : 1 ≤ KdS := by unfold KdS; norm_num

/-- Bernoulli: `2 m^m ≤ (m+1)^m`. -/
lemma two_mul_pow_leS (m : ℕ) (hm : 1 ≤ m) : 2 * m ^ m ≤ (m + 1) ^ m := by
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have h := one_add_mul_le_pow (show (-2:ℚ) ≤ 1 / m by
    have : (0:ℚ) ≤ 1 / m := by positivity
    linarith) m
  have e1 : (m:ℚ) * (1 / m) = 1 := by field_simp
  rw [e1] at h
  have e : ((m:ℚ) + 1) ^ m = (m:ℚ) ^ m * (1 + 1 / m) ^ m := by
    rw [← mul_pow]; congr 1; field_simp
  have hp : (0:ℚ) < (m:ℚ) ^ m := by positivity
  have : (2:ℚ) * (m:ℚ) ^ m ≤ ((m:ℚ) + 1) ^ m := by
    rw [e]; nlinarith
  exact_mod_cast this

lemma psiS_bound (t : ℕ) : t * KdS ^ (KdS * Nat.size t + 1) < (KdS + 1) ^ (KdS * Nat.size t + 1) := by
  have hK := one_le_KdS
  set s := Nat.size t
  have ht : t < 2 ^ s := Nat.lt_size_self t
  have h1 : 2 ^ s * KdS ^ (KdS * s) ≤ (KdS + 1) ^ (KdS * s) := by
    have := Nat.pow_le_pow_left (two_mul_pow_leS KdS hK) s
    rw [mul_pow, ← pow_mul, ← pow_mul] at this
    exact this
  have hpos : 0 < KdS ^ (KdS * s) := Nat.pos_of_ne_zero (by positivity)
  calc t * KdS ^ (KdS * s + 1) = t * KdS ^ (KdS * s) * KdS := by rw [pow_succ]; ring
    _ < 2 ^ s * KdS ^ (KdS * s) * KdS :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right ht hpos) (by omega)
    _ ≤ (KdS + 1) ^ (KdS * s) * KdS := Nat.mul_le_mul_right _ h1
    _ < (KdS + 1) ^ (KdS * s) * (KdS + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = (KdS + 1) ^ (KdS * s + 1) := by rw [pow_succ]

lemma psiS_exists (t : ℕ) : ∃ k, t * KdS ^ k < (KdS + 1) ^ k := ⟨_, psiS_bound t⟩

/-- `ψ(t) = min {k : t · 20000^k < 20001^k}`. -/
noncomputable def psiS (t : ℕ) : ℕ := Nat.find (psiS_exists t)

lemma psiS_le (t : ℕ) : psiS t ≤ KdS * Nat.size t + 1 := Nat.find_min' _ (psiS_bound t)

lemma psiS_mono {t t' : ℕ} (h : t' ≤ t) : psiS t' ≤ psiS t :=
  Nat.find_mono fun _ hk => lt_of_le_of_lt (Nat.mul_le_mul_right _ h) hk

lemma psiS_lt {t t' : ℕ} (h : (KdS + 1) * t' < KdS * t) : psiS t' < psiS t := by
  have hk := Nat.find_spec (psiS_exists t)
  unfold psiS
  generalize Nat.find (psiS_exists t) = k at hk ⊢
  have hK := one_le_KdS
  rcases k with _ | k'
  · exfalso
    simp at hk
    rw [hk] at h; simp at h
  have h1 : (KdS + 1) * (t' * KdS ^ k') < (KdS + 1) * (KdS + 1) ^ k' := by
    calc (KdS + 1) * (t' * KdS ^ k') = ((KdS + 1) * t') * KdS ^ k' := by ring
      _ < (KdS * t) * KdS ^ k' := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = t * KdS ^ (k' + 1) := by rw [pow_succ]; ring
      _ < (KdS + 1) ^ (k' + 1) := hk
      _ = (KdS + 1) * (KdS + 1) ^ k' := by rw [pow_succ]; ring
  have h2 : t' * KdS ^ k' < (KdS + 1) ^ k' := Nat.lt_of_mul_lt_mul_left h1
  exact lt_of_le_of_lt (Nat.find_min' (psiS_exists t') h2) (Nat.lt_succ_self k')

/-- The potential `Ψ(x) = Σ ψ(x_i)`. -/
noncomputable def PsiS (x : Fin n → ℤ) : ℕ := ∑ i, psiS (x i).toNat

lemma PsiS_lt {x x' : Fin n → ℤ} (hnn : ∀ j, 0 ≤ x' j) (hle : ∀ j, x' j ≤ x j)
    (hdrop : ∃ j, 20001 * x' j < 20000 * x j) : PsiS x' < PsiS x := by
  obtain ⟨j, hj⟩ := hdrop
  refine Finset.sum_lt_sum (fun i _ => psiS_mono (Int.toNat_le_toNat (hle i))) ⟨j, Finset.mem_univ _, ?_⟩
  apply psiS_lt
  have h1 := hnn j
  have hxj : 0 ≤ x j := by linarith
  have e1 : ((x' j).toNat : ℤ) = x' j := Int.toNat_of_nonneg h1
  have e2 : ((x j).toNat : ℤ) = x j := Int.toNat_of_nonneg hxj
  have hK : (KdS : ℤ) = 20000 := rfl
  zify
  rw [e1, e2, hK]
  linarith

lemma PsiS_le {x : Fin n → ℤ} {h : ℕ} (hb : ∀ i, x i ≤ h) : PsiS x ≤ n * (KdS * Nat.size h + 1) := by
  unfold PsiS
  calc ∑ i, psiS (x i).toNat ≤ ∑ _i : Fin n, (KdS * Nat.size h + 1) := by
        refine Finset.sum_le_sum fun i _ => (psiS_le _).trans ?_
        have : (x i).toNat ≤ h := by have := hb i; omega
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.size_le_size this)) 1
    _ = n * (KdS * Nat.size h + 1) := by simp

/-! ### Completeness -/

theorem loopS_complete (h : SGCM A d) :
    ∀ (f : ℕ) (x : Fin n → ℤ), IsRR A x → (∀ i, 0 ≤ x i) → PsiS x < f → loopS A f x = true := by
  intro f
  induction f with
  | zero => intro x _ _ hf; omega
  | succ f ih =>
    intro x hr hx hf
    simp only [loopS]
    split_ifs with hT
    · refine termS_complete h hr hx (psdOn_of_smallS h hx fun i hi => ?_)
      have := mem_suppP.1 hi
      exact ⟨this, hT i this⟩
    · push Not at hT
      obtain ⟨y, hy0, hyT⟩ := hT
      have hyT' : y ∉ smallT A x := fun hm => by have := (mem_smallT.1 hm).2; omega
      have hpsd : UGStrategy.PSDon (DA A d) (smallT A x) :=
        psdOn_of_smallS h hx fun i hi => mem_smallT.1 hi
      obtain ⟨x', hx', hr', hn', hle', hout', hend'⟩ := foldT_complete h hpsd hr hx hyT' hy0
      rw [hx']
      simp only
      rw [if_pos fun j => ⟨hn' j, hle' j⟩]
      have hQ : 0 < Q (DA A d) x' x' := by
        obtain ⟨k, hk, -⟩ := hr'.len h
        rw [hk]; have := h.pos k; omega
      have hdrop := progressS h hy0 hyT hn' hle'
        (fun j hj => hout' j fun hm => hj (mem_smallT.1 hm))
        (fun σ hσ => hend' σ (mem_smallT.2 hσ)) hQ
      have := PsiS_lt hn' hle' hdrop
      exact ih x' hr' hn' (by omega)

/-! ### The main theorem -/

lemma PsiS_lt_fuelS {x : Fin n → ℤ} (hx : ∀ i, 0 ≤ x i) : PsiS x < fuelS x := by
  have hb : ∀ i, x i ≤ ((ht x).toNat : ℤ) := by
    intro i
    have : x i ≤ ht x := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
    have h0 : 0 ≤ ht x := Finset.sum_nonneg fun j _ => hx j
    omega
  have := PsiS_le hb
  unfold fuelS
  omega

/-- **Correctness of the real-root test** (symmetrizable GCM `A`, any vector `v`). -/
theorem rootTestS_iff (h : SGCM A d) (v : Fin n → ℤ) : rootTestS A v = true ↔ IsRR A v := by
  unfold rootTestS
  by_cases h1 : ∀ i, 0 ≤ v i
  · rw [if_pos h1]
    exact ⟨loopS_sound h _ v h1, fun hr => loopS_complete h _ v hr h1 (PsiS_lt_fuelS h1)⟩
  · rw [if_neg h1]
    by_cases h2 : ∀ i, v i ≤ 0
    · rw [if_pos h2]
      have hn : ∀ i, 0 ≤ (-v) i := fun i => by simp only [Pi.neg_apply]; linarith [h2 i]
      constructor
      · intro hl
        have := (loopS_sound h _ _ hn hl).neg h
        rwa [neg_neg] at this
      · intro hr
        exact loopS_complete h _ _ (hr.neg h) hn (PsiS_lt_fuelS hn)
    · rw [if_neg h2]
      simp only [Bool.false_eq_true, false_iff]
      intro hr
      rcases hr.sign h with h' | h'
      · exact h1 h'
      · exact h2 h'

end SkewUG

end QuiverMutation

import QuiverMutation.BBH.Basic

/-!
# Beineke–Brüstle–Hille: the classification of mutation-cyclic three-vertex quivers

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213).

* `markovC_vieta1/2/3` — **Lemma 3.1**: the Markov constant is invariant under the Vieta involutions
  `x ↦ yz − x` (and, trivially, under permutations). For quivers: `SignedTri.mutate0/1/2` (Basic) say
  that a mutation of a cyclic triangle replaces one weight `c` by `ab − c`; so `C` is preserved by
  every mutation that keeps the triangle cyclic (`markovC_mutate0/1/2`).
* `InS x y z` — the region `x, y, z ≥ 2`, `C(x, y, z) ≤ 4`; it is closed under the Vieta involutions
  (`InS.vieta1/2/3`, via `(z − 2)(xy − z − 2) = (x − y)² + 4 − C`).
* `not_mutationAcyclic_of_inS` / `mutationAcyclic_of_not_inS` — the two directions, the second by Vieta
  descent on the largest weight.
* **`bbh_thm_1_2`** (Thm 1.2 (1) ⇔ (2)), **`bbh_thm_1_1`** (Thm 1.1 (1) ⇔ (2)),
  **`bbh_thm_1_1_list`** (Thm 1.1 (1) ⇔ (3)), **`bbh_mutationCyclic_iff`** (the same for an arbitrary
  skew-symmetric `B : Mat 3`), `bbh_lemma_3_3a` (Lemma 3.3 a)).
-/

namespace QuiverMutation.BBH

open QuiverMutation

/-! ### Lemma 3.1: invariance of the Markov constant -/

lemma markovC_vieta1 (x y z : ℤ) : markovC (y * z - x) y z = markovC x y z := by
  unfold markovC; ring
lemma markovC_vieta2 (x y z : ℤ) : markovC x (x * z - y) z = markovC x y z := by
  unfold markovC; ring
lemma markovC_vieta3 (x y z : ℤ) : markovC x y (x * y - z) = markovC x y z := by
  unfold markovC; ring

/-- **Mutation rule + Lemma 3.1 (vertex 0)** — BBH §1 and Lemma 3.1. If the edges at vertex `0` of the
cyclic triangle `(a, b, c)` are positive, `μ₀` gives the triangle `(a, ac − b, c)` with the opposite
orientation, and the Markov constant is unchanged. -/
lemma markovC_mutate0 {a b c : ℤ} {B : Mat 3} (h : SignedTri a b c B) (ha : 0 < a) (hc : 0 < c) :
    SignedTri a (a * c - b) c (mutate 0 B) ∧ markovC a (a * c - b) c = markovC a b c :=
  ⟨h.mutate0 ha hc, markovC_vieta2 _ _ _⟩

/-- **Mutation rule + Lemma 3.1 (vertex 1)**: `(a, b, c) ↦ (a, b, ab − c)`. -/
lemma markovC_mutate1 {a b c : ℤ} {B : Mat 3} (h : SignedTri a b c B) (ha : 0 < a) (hb : 0 < b) :
    SignedTri a b (a * b - c) (mutate 1 B) ∧ markovC a b (a * b - c) = markovC a b c :=
  ⟨h.mutate1 ha hb, markovC_vieta3 _ _ _⟩

/-- **Mutation rule + Lemma 3.1 (vertex 2)**: `(a, b, c) ↦ (bc − a, b, c)`. -/
lemma markovC_mutate2 {a b c : ℤ} {B : Mat 3} (h : SignedTri a b c B) (hb : 0 < b) (hc : 0 < c) :
    SignedTri (b * c - a) b c (mutate 2 B) ∧ markovC (b * c - a) b c = markovC a b c :=
  ⟨h.mutate2 hb hc, markovC_vieta1 _ _ _⟩

/-! ### The cluster-cyclic region -/

/-- Condition (2) of BBH Thm 1.2: `x, y, z ≥ 2` and `C(x, y, z) ≤ 4`. -/
def InS (x y z : ℤ) : Prop := 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ markovC x y z ≤ 4

lemma vieta_identity (x y z : ℤ) :
    (z - 2) * (x * y - z - 2) = (x - y) ^ 2 + 4 - markovC x y z := by
  unfold markovC; ring

lemma two_le_vieta {x y z : ℤ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) (hC : markovC x y z ≤ 4) :
    2 ≤ x * y - z := by
  by_contra hlt
  push Not at hlt
  have hid := vieta_identity x y z
  have h1 : 0 ≤ (z - 2) * (x * y - z - 2) := by rw [hid]; nlinarith [sq_nonneg (x - y)]
  have h2 : (z - 2) * (x * y - z - 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  rcases mul_eq_zero.1 (le_antisymm h2 h1) with h | h
  · have : 4 ≤ x * y := by nlinarith
    linarith
  · linarith

lemma InS.comm12 {x y z : ℤ} (h : InS x y z) : InS y x z := by
  obtain ⟨h1, h2, h3, h4⟩ := h; exact ⟨h2, h1, h3, by rwa [markovC_comm12]⟩
lemma InS.comm23 {x y z : ℤ} (h : InS x y z) : InS x z y := by
  obtain ⟨h1, h2, h3, h4⟩ := h; exact ⟨h1, h3, h2, by rwa [markovC_comm23]⟩
lemma InS.rot {x y z : ℤ} (h : InS x y z) : InS y z x := by
  obtain ⟨h1, h2, h3, h4⟩ := h; exact ⟨h2, h3, h1, by rwa [markovC_rot]⟩

lemma InS.vieta3 {x y z : ℤ} (h : InS x y z) : InS x y (x * y - z) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, two_le_vieta h1 h2 h3 h4, by rwa [markovC_vieta3]⟩

lemma InS.vieta2 {x y z : ℤ} (h : InS x y z) : InS x (x * z - y) z := by
  have := h.comm23.vieta3
  exact this.comm23

lemma InS.vieta1 {x y z : ℤ} (h : InS x y z) : InS (y * z - x) y z := by
  have := h.rot.vieta3
  exact this.rot.rot

/-! ### (2) ⇒ (1): the region is mutation-closed and consists of cyclic quivers -/

/-- `B` is a cyclic triangle whose weights lie in the region `InS`. -/
def CycS (B : Mat 3) : Prop := ∃ a b c : ℤ, SignedTri a b c B ∧ InS a b c

lemma CycS.mutate {B : Mat 3} (h : CycS B) (k : Fin 3) : CycS (mutate k B) := by
  obtain ⟨a, b, c, hB, hS⟩ := h
  have ha : 0 < a := by linarith [hS.1]
  have hb : 0 < b := by linarith [hS.2.1]
  have hc : 0 < c := by linarith [hS.2.2.1]
  fin_cases k
  · exact ⟨a, a * c - b, c, hB.mutate0 ha hc, hS.vieta2⟩
  · exact ⟨a, b, a * b - c, hB.mutate1 ha hb, hS.vieta3⟩
  · exact ⟨b * c - a, b, c, hB.mutate2 hb hc, hS.vieta1⟩

lemma CycS.mutateSeq (ks : List (Fin 3)) {B : Mat 3} (h : CycS B) : CycS (mutateSeq ks B) := by
  induction ks generalizing B with
  | nil => exact h
  | cons k ks ih => exact ih (h.mutate k)

lemma CycS.not_isAcyclic {B : Mat 3} (h : CycS B) : ¬ IsAcyclic B := by
  obtain ⟨a, b, c, hB, hS⟩ := h
  exact hB.not_isAcyclic (by linarith [hS.1]) (by linarith [hS.2.1]) (by linarith [hS.2.2.1])

/-- A cyclic triangle with weights in `InS` is not mutation-acyclic. -/
theorem not_mutationAcyclic_of_inS {a b c : ℤ} {B : Mat 3} (hB : SignedTri a b c B)
    (hS : InS a b c) : ¬ MutationAcyclic B := by
  rintro ⟨ks, hks⟩
  exact (CycS.mutateSeq ks ⟨a, b, c, hB, hS⟩).not_isAcyclic hks

/-! ### (1) ⇒ (2): Vieta descent -/

/-- BBH Lemma 3.3 (the computation in its proof): if `a` is the largest weight, `b, c ≥ 2` and
`bc ≥ 2a`, then `C(a, b, c) ≤ 4`. -/
lemma markovC_le_four_of_max {a b c : ℤ} (hba : b ≤ a) (hca : c ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : 2 * a ≤ b * c) : markovC a b c ≤ 4 := by
  have h1 : (a - 2) * (b * c - a - 2) = (b - c) ^ 2 + 4 - markovC a b c := by
    unfold markovC; ring
  have h2 : (a - 2) ^ 2 ≤ (a - 2) * (b * c - a - 2) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h3 : (b - c) ^ 2 ≤ (a - 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  linarith

/-- The negation of `InS` for positive weights. -/
def NotS (a b c : ℤ) : Prop := a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1 ∨ 4 < markovC a b c

lemma notS_of_not_inS {a b c : ℤ} (h : ¬ InS a b c) : NotS a b c := by
  unfold InS at h; unfold NotS; omega

lemma NotS.rot {a b c : ℤ} (h : NotS a b c) : NotS b c a := by
  unfold NotS at *; rw [markovC_rot]; omega

lemma descent_step (N : ℤ) {a b c : ℤ} {B : Mat 3}
    (IH : ∀ (a' b' c' : ℤ) (B' : Mat 3), a' + b' + c' < N → 0 < a' → 0 < b' → 0 < c' →
      SignedTri a' b' c' B' → NotS a' b' c' → MutationAcyclic B')
    (hN : a + b + c ≤ N) (hba : b ≤ a) (hca : c ≤ a) (hb : 0 < b) (hc : 0 < c)
    (hB : SignedTri a b c B) (hcond : NotS a b c) : MutationAcyclic B := by
  have hB' := hB.mutate2 hb hc
  apply mutationAcyclic_of_mutate 2
  by_cases hle : b * c - a ≤ 0
  · exact (hB'.isAcyclic (by omega)).mutationAcyclic
  · push Not at hle
    have hb2 : 2 ≤ b := by
      by_contra h'
      have : b = 1 := by omega
      subst this; omega
    have hc2 : 2 ≤ c := by
      by_contra h'
      have : c = 1 := by omega
      subst this; omega
    have hC : 4 < markovC a b c := by
      unfold NotS at hcond; rcases hcond with h | h | h | h <;> [omega; omega; omega; exact h]
    have hlt : b * c - a < a := by
      by_contra hge
      push Not at hge
      have := markovC_le_four_of_max hba hca hb2 hc2 (by linarith)
      omega
    refine IH _ _ _ _ (by linarith) hle hb hc hB' ?_
    unfold NotS; rw [markovC_vieta1]; omega

/-- **Vieta descent.** A positive cyclic triangle outside the region `InS` is mutation-acyclic. -/
theorem mutationAcyclic_of_notS : ∀ (n : ℕ) (a b c : ℤ) (B : Mat 3), a + b + c ≤ n → 0 < a →
    0 < b → 0 < c → SignedTri a b c B → NotS a b c → MutationAcyclic B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c B hn ha hb hc hB hcond
    have IH : ∀ (a' b' c' : ℤ) (B' : Mat 3), a' + b' + c' < (n : ℤ) → 0 < a' → 0 < b' → 0 < c' →
        SignedTri a' b' c' B' → NotS a' b' c' → MutationAcyclic B' :=
      fun a' b' c' B' hlt ha' hb' hc' hB'' hc'' =>
        ih (a' + b' + c').toNat (by omega) a' b' c' B' (by omega) ha' hb' hc' hB'' hc''
    rcases le_total b a with hba | hab
    · rcases le_total c a with hca | hac
      · exact descent_step n IH hn hba hca hb hc hB hcond
      · -- `c` is the largest: rotate twice
        have h2 := hB.rot.rot
        rw [← mutationAcyclic_relabel_iff B rot, ← mutationAcyclic_relabel_iff _ rot]
        exact descent_step n IH (by linarith) (by linarith) (by linarith) ha hb h2 hcond.rot.rot
    · rcases le_total c b with hcb | hbc
      · -- `b` is the largest: rotate once
        rw [← mutationAcyclic_relabel_iff B rot]
        exact descent_step n IH (by linarith) hcb hab hc ha hB.rot hcond.rot
      · have h2 := hB.rot.rot
        rw [← mutationAcyclic_relabel_iff B rot, ← mutationAcyclic_relabel_iff _ rot]
        exact descent_step n IH (by linarith) (by linarith) (by linarith) ha hb h2 hcond.rot.rot

/-- For a positive cyclic triangle: mutation-acyclic iff the weights are outside `InS`. -/
theorem SignedTri.mutationAcyclic_iff {a b c : ℤ} {B : Mat 3} (hB : SignedTri a b c B)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : MutationAcyclic B ↔ ¬ InS a b c := by
  refine ⟨fun h hS => not_mutationAcyclic_of_inS hB hS h, fun h => ?_⟩
  exact mutationAcyclic_of_notS (a + b + c).toNat a b c B (by omega) ha hb hc hB
    (notS_of_not_inS h)

/-! ### The main theorems -/

/-- **BBH Theorem 1.2, (1) ⇔ (2).** The cyclic quiver `Q(x, y, z)` (`x, y, z ≥ 0` arrows
`1 → 2 → 3 → 1`) is cluster-cyclic (not mutation-acyclic) iff `x, y, z ≥ 2` and
`C(x, y, z) = x² + y² + z² − xyz ≤ 4`. -/
theorem bbh_thm_1_2 (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ¬ MutationAcyclic (cycQ x y z) ↔ 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z ∧ markovC x y z ≤ 4 := by
  by_cases h0 : 0 < x ∧ 0 < y ∧ 0 < z
  · rw [(signedTri_cycQ x y z).mutationAcyclic_iff h0.1 h0.2.1 h0.2.2, not_not]; rfl
  · have : MutationAcyclic (cycQ x y z) := (isAcyclic_cycQ (by omega)).mutationAcyclic
    simp only [this, not_true_eq_false, false_iff]
    omega

/-- **BBH Theorem 1.1, (1) ⇔ (2).** The cyclic quiver `Q(x, y, z)` (`x, y, z ≥ 0`) is
cluster-acyclic (mutation-acyclic) iff `C(x, y, z) > 4` or `min {x, y, z} < 2`. -/
theorem bbh_thm_1_1 (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    MutationAcyclic (cycQ x y z) ↔ 4 < markovC x y z ∨ min (min x y) z < 2 := by
  rw [← not_not (a := MutationAcyclic _), bbh_thm_1_2 x y z hx hy hz]
  simp only [min_lt_iff]
  omega

/-- **BBH Theorem 1.1, (1) ⇔ (3).** For `x ≥ y ≥ z ≥ 0`, `Q(x, y, z)` is cluster-acyclic iff
`C(x, y, z) > 4` or the triple is in the list
`C = 0: (0,0,0)`; `C = 1: (1,0,0)`; `C = 2: (1,1,0), (1,1,1)`; `C = 4: (2,0,0), (2,1,1)`. -/
theorem bbh_thm_1_1_list (x y z : ℤ) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x) :
    MutationAcyclic (cycQ x y z) ↔ 4 < markovC x y z ∨
      (markovC x y z = 0 ∧ (x, y, z) = (0, 0, 0)) ∨
      (markovC x y z = 1 ∧ (x, y, z) = (1, 0, 0)) ∨
      (markovC x y z = 2 ∧ ((x, y, z) = (1, 1, 0) ∨ (x, y, z) = (1, 1, 1))) ∨
      (markovC x y z = 4 ∧ ((x, y, z) = (2, 0, 0) ∨ (x, y, z) = (2, 1, 1))) := by
  rw [bbh_thm_1_1 x y z (by omega) (by omega) hz]
  have hmin : min (min x y) z = z := by simp [min_eq_right hzy, min_eq_right (hzy.trans hyx)]
  rw [hmin]
  by_cases hC : 4 < markovC x y z
  · simp [hC]
  · simp only [hC, false_or]
    push Not at hC
    constructor
    · intro hz2
      have hz1 : z ≤ 1 := by omega
      have hx2 : x ≤ 2 := by
        unfold markovC at hC
        interval_cases z <;> nlinarith [sq_nonneg (x - 2 * y)]
      have hx0 : 0 ≤ x := by omega
      have hy0 : 0 ≤ y := by omega
      interval_cases x <;> interval_cases y <;> interval_cases z <;> simp_all [markovC]
    · rintro (⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ | ⟨-, h | h⟩) <;>
        simp only [Prod.mk.injEq] at h <;> omega

/-- **BBH Theorem 1.2 for an arbitrary skew-symmetric `B : Mat 3`.** `B` is mutation-cyclic
(not mutation-acyclic) iff it is cyclically oriented (the three entries `B 0 1, B 1 2, B 2 0` have
the same strict sign) with all three weights `≥ 2` and Markov constant `≤ 4`. -/
theorem bbh_mutationCyclic_iff (B : Mat 3) (hB : IsSkew B) :
    ¬ MutationAcyclic B ↔
      ((0 < B 0 1 ∧ 0 < B 1 2 ∧ 0 < B 2 0) ∨ (B 0 1 < 0 ∧ B 1 2 < 0 ∧ B 2 0 < 0)) ∧
      2 ≤ |B 0 1| ∧ 2 ≤ |B 1 2| ∧ 2 ≤ |B 2 0| ∧ markovC |B 0 1| |B 1 2| |B 2 0| ≤ 4 := by
  have hEq := eq_cycQ_of_isSkew hB
  set a := B 0 1
  set b := B 1 2
  set c := B 2 0
  by_cases hcyc : (0 < a ∧ 0 < b ∧ 0 < c) ∨ (a < 0 ∧ b < 0 ∧ c < 0)
  · have hT : SignedTri |a| |b| |c| B := by
      rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos h3]; exact hEq
      · right; rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg h3]; simpa using hEq
    have hpos : 0 < |a| ∧ 0 < |b| ∧ 0 < |c| := by
      rcases hcyc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        exact ⟨abs_pos.2 (by omega), abs_pos.2 (by omega), abs_pos.2 (by omega)⟩
    rw [hT.mutationAcyclic_iff hpos.1 hpos.2.1 hpos.2.2, not_not]
    simp only [hcyc, true_and]; rfl
  · have : MutationAcyclic B := by rw [hEq]; exact (isAcyclic_cycQ hcyc).mutationAcyclic
    simp only [this, not_true_eq_false, hcyc, false_and]

/-- **BBH Lemma 3.3 a).** If `Q(x, y, z)` (`x, y, z ≥ 0`) is cluster-acyclic then `C(x, y, z) > 0`, or
`C(x, y, z) = 0` and `x = y = z = 0`. -/
theorem bbh_lemma_3_3a (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : MutationAcyclic (cycQ x y z)) :
    0 < markovC x y z ∨ (markovC x y z = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0) := by
  rw [bbh_thm_1_1 x y z hx hy hz] at h
  rcases h with h | h
  · left; omega
  · simp only [min_lt_iff] at h
    unfold markovC
    rcases h with (h | h) | h
    · interval_cases x
      · rcases eq_or_lt_of_le hy with rfl | hy'
        · rcases eq_or_lt_of_le hz with rfl | hz'
          · right; norm_num
          · left; nlinarith
        · left; nlinarith
      · left; nlinarith [sq_nonneg (y - z)]
    · interval_cases y
      · rcases eq_or_lt_of_le hx with rfl | hx'
        · rcases eq_or_lt_of_le hz with rfl | hz'
          · right; norm_num
          · left; nlinarith
        · left; nlinarith
      · left; nlinarith [sq_nonneg (x - z)]
    · interval_cases z
      · rcases eq_or_lt_of_le hx with rfl | hx'
        · rcases eq_or_lt_of_le hy with rfl | hy'
          · right; norm_num
          · left; nlinarith
        · left; nlinarith
      · left; nlinarith [sq_nonneg (x - y)]

/-! ### The mutation rule and the invariance of `C` for an arbitrary skew `B : Mat 3` -/

lemma fin3_cases' (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

/-- `B` is cyclically oriented: `B 0 1, B 1 2, B 2 0` are all positive or all negative. -/
def IsCyclicTri (B : Mat 3) : Prop :=
  (0 < B 0 1 ∧ 0 < B 1 2 ∧ 0 < B 2 0) ∨ (B 0 1 < 0 ∧ B 1 2 < 0 ∧ B 2 0 < 0)

/-- The Markov constant of the weights `|B 0 1|, |B 1 2|, |B 2 0|`. -/
def markovW (B : Mat 3) : ℤ := markovC |B 0 1| |B 1 2| |B 2 0|

/-- **The mutation rule (BBH §1).** Let `B` be the cyclic triangle `0 → 1 → 2 → 0` with weights
`a = B 0 1`, `b = B 1 2`, `c = B 2 0` (all positive). Mutation at a vertex reverses the two arrows at
it and replaces the weight of the opposite edge by (product of the other two) minus itself, with the
orientation of the whole triangle reversed (a negative new weight means arrows `0 → 2`, i.e. the
mutated quiver is acyclic). -/
theorem bbh_mutation_rule (B : Mat 3) (hB : IsSkew B) (h : 0 < B 0 1 ∧ 0 < B 1 2 ∧ 0 < B 2 0) :
    mutate 0 B = -cycQ (B 0 1) (B 0 1 * B 2 0 - B 1 2) (B 2 0) ∧
    mutate 1 B = -cycQ (B 0 1) (B 1 2) (B 0 1 * B 1 2 - B 2 0) ∧
    mutate 2 B = -cycQ (B 1 2 * B 2 0 - B 0 1) (B 1 2) (B 2 0) := by
  have hT : SignedTri (B 0 1) (B 1 2) (B 2 0) B := Or.inl (eq_cycQ_of_isSkew hB)
  obtain ⟨ha, hb, hc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_cycQ_of_isSkew hB, mutate_zero_cycQ, neg_cycQ]
    simp only [cycQ_01, cycQ_12, cycQ_20, pos_of_nonneg ha.le, pos_of_nonneg hc.le,
      pos_of_nonpos (by omega : -B 0 1 ≤ 0)]
    congr 1; ring
  · rw [eq_cycQ_of_isSkew hB, mutate_one_cycQ, neg_cycQ]
    simp only [cycQ_01, cycQ_12, cycQ_20, pos_of_nonneg ha.le, pos_of_nonneg hb.le,
      pos_of_nonpos (by omega : -B 0 1 ≤ 0)]
    congr 1; ring
  · rw [eq_cycQ_of_isSkew hB, mutate_two_cycQ, neg_cycQ]
    simp only [cycQ_01, cycQ_12, cycQ_20, pos_of_nonneg hb.le, pos_of_nonneg hc.le,
      pos_of_nonpos (by omega : -B 1 2 ≤ 0)]
    congr 1; ring

lemma SignedTri.isCyclicTri_iff {a b c : ℤ} {B : Mat 3} (h : SignedTri a b c B) :
    IsCyclicTri B ↔ ((0 < a ∧ 0 < b ∧ 0 < c) ∨ (a < 0 ∧ b < 0 ∧ c < 0)) := by
  unfold IsCyclicTri
  rcases h with rfl | rfl <;> simp only [cycQ_01, cycQ_12, cycQ_20] <;> omega

lemma SignedTri.markovW {a b c : ℤ} {B : Mat 3} (h : SignedTri a b c B) :
    QuiverMutation.BBH.markovW B = markovC |a| |b| |c| := by
  unfold BBH.markovW
  rcases h with rfl | rfl <;> simp only [cycQ_01, cycQ_12, cycQ_20, abs_neg]

lemma signedTri_of_isCyclicTri {B : Mat 3} (hB : IsSkew B) (h : IsCyclicTri B) :
    SignedTri |B 0 1| |B 1 2| |B 2 0| B := by
  have hEq := eq_cycQ_of_isSkew hB
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos h3]; exact hEq
  · right; rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg h3]; simpa using hEq

/-- **BBH Lemma 3.1 for quivers.** If `B : Mat 3` is a cyclically oriented triangle and the mutation
`μ_k B` is again cyclically oriented, then the Markov constant of the weights is unchanged:
`C(μ_k B) = C(B)`. Moreover the orientation is reversed. -/
theorem bbh_markov_mutation_invariant (B : Mat 3) (hB : IsSkew B) (hcyc : IsCyclicTri B) (k : Fin 3)
    (hcyc' : IsCyclicTri (mutate k B)) :
    markovW (mutate k B) = markovW B ∧ ((0 < B 0 1) ↔ (mutate k B 0 1 < 0)) := by
  have hT := signedTri_of_isCyclicTri hB hcyc
  have ha : 0 < |B 0 1| := abs_pos.2 (by unfold IsCyclicTri at hcyc; omega)
  have hb : 0 < |B 1 2| := abs_pos.2 (by unfold IsCyclicTri at hcyc; omega)
  have hc : 0 < |B 2 0| := abs_pos.2 (by unfold IsCyclicTri at hcyc; omega)
  have horient : (0 < B 0 1) ↔ (mutate k B 0 1 < 0) := by
    have h01 : mutate k B 0 1 = -B 0 1 ∨ k = 2 := by
      rcases fin3_cases' k with rfl | rfl | rfl
      · left; exact mutate_apply_k_left 0 1 B
      · left; exact mutate_apply_k_right 1 0 B
      · right; rfl
    rcases h01 with h01 | rfl
    · rw [h01]; omega
    · -- vertex `2`: use the `1 2` entry, which is negated, and cyclicity of both quivers
      have h12 : mutate 2 B 1 2 = -B 1 2 := mutate_apply_k_right 2 1 B
      unfold IsCyclicTri at hcyc hcyc'
      rw [h12] at hcyc'
      omega
  refine ⟨?_, horient⟩
  rw [hT.markovW]
  rcases fin3_cases' k with rfl | rfl | rfl
  · have h' := hT.mutate0 ha hc
    have hpos := h'.isCyclicTri_iff.1 hcyc'
    have hnew : 0 < |B 0 1| * |B 2 0| - |B 1 2| := by omega
    rw [h'.markovW, abs_of_pos ha, abs_of_pos hc, abs_of_pos hnew, markovC_vieta2, abs_abs]
  · have h' := hT.mutate1 ha hb
    have hpos := h'.isCyclicTri_iff.1 hcyc'
    have hnew : 0 < |B 0 1| * |B 1 2| - |B 2 0| := by omega
    rw [h'.markovW, abs_of_pos ha, abs_of_pos hb, abs_of_pos hnew, markovC_vieta3, abs_abs]
  · have h' := hT.mutate2 hb hc
    have hpos := h'.isCyclicTri_iff.1 hcyc'
    have hnew : 0 < |B 1 2| * |B 2 0| - |B 0 1| := by omega
    rw [h'.markovW, abs_of_pos hb, abs_of_pos hc, abs_of_pos hnew, markovC_vieta1, abs_abs]

/-- **BBH Appendix (O. Kerner), the computation.** The acyclic quiver `Q(r, s, t)` (`r` arrows `0 → 1`,
`s` arrows `1 → 2`, `t` arrows `0 → 2`, `r, s ≥ 0`) mutated at the middle vertex is the cyclic
triangle with weights `(r, s, rs + t)` (reversed orientation), whose Markov constant is
`r² + s² + t² + rst`. -/
theorem bbh_appendix_markov (r s t : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    mutate 1 (cycQ r s (-t)) = -cycQ r s (r * s + t) ∧
      markovC r s (r * s + t) = r ^ 2 + s ^ 2 + t ^ 2 + r * s * t := by
  refine ⟨?_, by unfold markovC; ring⟩
  rw [mutate_one_cycQ, neg_cycQ, pos_of_nonneg hr, pos_of_nonneg hs,
    pos_of_nonpos (by omega : -r ≤ 0)]
  congr 1; ring

end QuiverMutation.BBH

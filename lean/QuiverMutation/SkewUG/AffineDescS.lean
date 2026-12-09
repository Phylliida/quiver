import QuiverMutation.SkewUG.RootTestS

/-!
# Accelerated descent on affine supports (SKEWUG, M4)

`AffDataS C e δ` with a primitive `δ` (a Bézout vector `c`, `Σ c_i δ_i = 1`); `C(s) = (s+1)^{10}` bounds the
number of real-root classes modulo `δ` (`card_classesS`). Classification-free.

* `pair_le4`: a real root pairs with a simple coroot in `≤ 4`, so each descent step lowers the height by `≤ 4`.
* **`jump`**: if a word maps `y` to `y - kδ`, then `y - jkδ` is a real root iff `y` is (for every `j ≥ 0`).
* **`class_repeat`**: a greedy descent from a positive real root with more than `C(s)` steps contains `a < b ≤
  C(s)` with `x_b = x_a - kδ`, `1 ≤ k ≤ 4 C(s)`, and `x_b` is the image of `x_a` under the word of the steps.
* `le_of_jump`: if `y ≥ 0` and `y - kδ` are real roots and `y - kδ ≱ 0`, then `y ≤ kδ`.
* **`descent_length_box`**: a greedy descent from a positive real root `x_0 ≤ kδ` has at most
  `(k+1)·C(s)` steps (positive real roots in the box `[0, kδ]` number at most `(k+1)·C(s)`).

Together with `isRR_iff_desc` this is the corrected terminal test on affine supports: descend greedily; at the
first class repeat jump from `x_a` to `y = x_a - Jkδ` (largest `J` with `y ≥ 0`); then descend greedily from
`y` for at most `(4C(s)+1)·C(s)` steps. Every step preserves real-rootness in both directions, so the test is
sound, and complete within the stated budgets.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ} {e : ι → ℤ} {δ : ι → ℤ}

variable (hA : AffDataS C e δ)
include hA

/-- Real roots pair with simple coroots in at most `4`. -/
lemma pair_le4 {x : ι → ℤ} (hx : IsRR C x) (i : ι) : ∑ k, C i k * x k ≤ 4 := by
  have h := hA.sgcm
  have hQ : Q (DA C e) (UGFinite.e i) x = e i * ∑ k, C i k * x k := Q_e_left' i x
  have hei := h.pos i
  by_cases hc : CongS δ (UGFinite.e i) x
  · obtain ⟨a, k, ha, hak⟩ := hc
    -- `a (C x)_i = (C (a e_i - kδ))_i = 2a`
    have hrow : ∀ y : ι → ℤ, ∑ m, C i m * (a • y) m = a * ∑ m, C i m * y m := by
      intro y; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    have h1 : a • x = a • UGFinite.e i - k • δ := by rw [← hak]; abel_nf; simp [smul_sub]
    have h2 : a * ∑ m, C i m * x m = a * 2 := by
      rw [← hrow, h1]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      rw [show ∑ m, C i m * (a * UGFinite.e i m) = a * ∑ m, C i m * UGFinite.e i m by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring,
        show ∑ m, C i m * (k * δ m) = k * ∑ m, C i m * δ m by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring,
        sum_C_e, h.diag, hA.null i]
      ring
    have := mul_left_cancel₀ ha h2
    omega
  · obtain ⟨a, ha, hor⟩ := pair_affS hA (IsRR.simple i) hx hc
    rw [hQ, Q_e_e' h, show 2 * e i / 2 = e i by omega] at ha
    have hai : ∑ k, C i k * x k = a := by
      have : e i * ∑ k, C i k * x k = e i * a := by rw [ha]; ring
      exact mul_left_cancel₀ hei.ne' this
    rw [hai]
    rcases hor with hK | ⟨rfl, -⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hK; omega
    · norm_num

/-- **The jump.** If a word maps `y` to `y - kδ`, then `y - jkδ` is a real root iff `y` is. -/
theorem jump {l : List ι} {y : ι → ℤ} {k : ℤ} (hw : rrW C l y = y - k • δ) (j : ℕ) :
    IsRR C (y - ((j : ℤ) * k) • δ) ↔ IsRR C y := by
  have h := hA.sgcm
  induction j with
  | zero => simp
  | succ j ih =>
    have e1 : rrW C l (y - ((j : ℤ) * k) • δ) = y - (((j + 1 : ℕ) : ℤ) * k) • δ := by
      rw [rrW_sub, rrW_smul, rrW_null hA.null, hw]
      push_cast
      funext m; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [← e1]
    exact ⟨fun hh => ih.1 (hh.of_rrW h l), fun hh => (ih.2 hh).app l⟩

/-- After a maximal jump the vector lies in the box `[0, kδ]`. -/
theorem le_of_jump {y : ι → ℤ} {k : ℤ} (hy : IsRR C (y - k • δ)) (hn : ¬ ∀ m, 0 ≤ (y - k • δ) m) :
    ∀ m, y m ≤ k * δ m := by
  rcases hy.sign hA.sgcm with h' | h'
  · exact absurd h' hn
  · intro m; have := h' m; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this; linarith

/-- The canonical representative of the class of `z` modulo `ℤδ`. -/
def psiC (c : ι → ℤ) (δ : ι → ℤ) (z : ι → ℤ) : ι → ℤ := z - (∑ i, c i * z i) • δ

omit hA in
lemma psiC_eq_iff {c : ι → ℤ} (hc : ∑ i, c i * δ i = 1) {z z' : ι → ℤ} :
    psiC c δ z = psiC c δ z' ↔ z - z' = ((∑ i, c i * z i) - ∑ i, c i * z' i) • δ := by
  unfold psiC
  constructor
  · intro hz; rw [sub_smul]; rw [sub_eq_sub_iff_sub_eq_sub] at hz; rw [hz]
  · intro hz
    rw [sub_eq_sub_iff_sub_eq_sub, hz, sub_smul]

/-- **Positive real roots in a box.** At most `(k+1)·(s+1)^{10}` positive real roots lie in `[0, kδ]`. -/
theorem card_box {c : ι → ℤ} (hc : ∑ i, c i * δ i = 1) (k : ℕ) (F : Finset (ι → ℤ))
    (hF : ∀ z ∈ F, IsRR C z ∧ (∀ m, 0 ≤ z m) ∧ ∀ m, z m ≤ k * δ m) :
    F.card ≤ (k + 1) * (Fintype.card ι + 1) ^ 10 := by
  classical
  have h := hA.sgcm
  set φ : (ι → ℤ) → ℤ := fun z => ∑ i, c i * z i
  have hφδ : ∀ z t, φ (z + t • δ) = φ z + t := by
    intro z t; simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    rw [show ∑ i, c i * (t * δ i) = t * ∑ i, c i * δ i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, hc, mul_one]
  set G := F.image (psiC c δ)
  -- a section of `psiC` over `G` is a set of pairwise incongruent real roots
  have hsec : ∀ y ∈ G, ∃ z ∈ F, psiC c δ z = y := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy; exact ⟨z, hz, rfl⟩
  choose! s hsF hsψ using hsec
  have hG : G.card ≤ (Fintype.card ι + 1) ^ 10 := by
    have hinj : Set.InjOn s ↑G := fun y hy y' hy' hyy => by
      rw [← hsψ y hy, ← hsψ y' hy', hyy]
    have := card_classesS hA (G.image s) (fun z hz => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz; exact (hF _ (hsF y hy)).1)
      (fun z hz z' hz' hzz hcong => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hz'
        apply hzz
        obtain ⟨t, ht⟩ := cong_intS hA hc hcong
        have : y = y' := by
          rw [← hsψ y hy, ← hsψ y' hy', psiC_eq_iff hc]
          have e1 : s y = s y' + t • δ := by rw [← ht]; abel
          rw [ht, e1]
          have h3 := hφδ (s y') t
          simp only [φ] at h3
          rw [h3]; congr 1; ring
        rw [this])
    rwa [Finset.card_image_of_injOn hinj] at this
  -- each fiber has at most `k + 1` elements
  have hfib : ∀ y ∈ G, (F.filter fun z => psiC c δ z = y).card ≤ k + 1 := by
    intro y _
    set Fy := F.filter fun z => psiC c δ z = y
    rcases Fy.eq_empty_or_nonempty with he | hne
    · rw [he]; simp
    obtain ⟨z0, hz0, hmin⟩ := Fy.exists_min_image φ hne
    have hφinj : Set.InjOn φ ↑Fy := by
      intro z hz z' hz' hzz
      simp only [Fy, Finset.coe_filter, Set.mem_setOf_eq] at hz hz'
      have := (psiC_eq_iff hc).1 (hz.2.trans hz'.2.symm)
      rw [show (∑ i, c i * z i) = φ z from rfl, show (∑ i, c i * z' i) = φ z' from rfl, hzz, sub_self,
        zero_smul] at this
      exact sub_eq_zero.1 this
    have hrange : ∀ z ∈ Fy, φ z0 ≤ φ z ∧ φ z ≤ φ z0 + k := by
      intro z hz
      refine ⟨hmin z hz, ?_⟩
      simp only [Fy, Finset.mem_filter] at hz hz0
      have hd := (psiC_eq_iff hc).1 (hz.2.trans hz0.2.symm)
      obtain ⟨-, hz1, -⟩ := hF z hz.1
      obtain ⟨-, -, hz02⟩ := hF z0 hz0.1
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
      · have : z = z0 := funext fun i => hι.elim i
        rw [this]
        have hk0 : (0 : ℤ) ≤ k := by positivity
        linarith
      have := congr_fun hd i0
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
      have hδ := hA.pos i0
      have h1 := hz1 i0
      have h2 := hz02 i0
      -- `(φ z - φ z0) δ_{i0} = z_{i0} - z0_{i0} ≤ k δ_{i0}`
      have : (φ z - φ z0) * δ i0 ≤ k * δ i0 := by
        have hz2 := (hF z hz.1).2.2 i0
        have hz01 := (hF z0 hz0.1).2.1 i0
        simp only [φ] at this ⊢; nlinarith
      have := le_of_mul_le_mul_right this hδ
      linarith
    calc Fy.card = (Fy.image φ).card := (Finset.card_image_of_injOn hφinj).symm
      _ ≤ (Finset.Icc (φ z0) (φ z0 + k)).card := Finset.card_le_card fun t ht => by
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ht
          exact Finset.mem_Icc.2 (hrange z hz)
      _ = k + 1 := by rw [Int.card_Icc]; omega
  calc F.card = ∑ y ∈ G, (F.filter fun z => psiC c δ z = y).card :=
        Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _y ∈ G, (k + 1) := Finset.sum_le_sum hfib
    _ = G.card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (Fintype.card ι + 1) ^ 10 * (k + 1) := Nat.mul_le_mul_right _ hG
    _ = _ := by ring

omit hA in
/-- Greedy descents only lower coordinates. -/
lemma GreedyDesc.mono {x : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ} (hg : GreedyDesc C x j T) :
    ∀ t ≤ T, ∀ m, x t m ≤ x 0 m := by
  intro t
  induction t with
  | zero => intro _ m; exact le_rfl
  | succ t ih =>
    intro ht m
    rw [hg.step t (by omega), rr_apply]
    have := ih (by omega) m
    have := hg.pos t (by omega)
    split_ifs <;> nlinarith

/-- **Descents in a box are short.** A greedy descent from a positive real root `x₀ ≤ kδ` has at most
`(k+1)·(s+1)^{10}` steps. -/
theorem descent_length_box {c : ι → ℤ} (hc : ∑ i, c i * δ i = 1) (k : ℕ) {x : ℕ → ι → ℤ} {j : ℕ → ι}
    {T : ℕ} (hg : GreedyDesc C x j T) (h0 : IsRR C (x 0)) (h00 : ∀ m, 0 ≤ x 0 m)
    (hbox : ∀ m, x 0 m ≤ k * δ m) : T + 1 ≤ (k + 1) * (Fintype.card ι + 1) ^ 10 := by
  have h := hA.sgcm
  have hc' := card_box hA hc k ((Finset.range (T + 1)).image x) (by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    have htT : t ≤ T := by simpa [Nat.lt_succ_iff] using ht
    have := hg.roots h h0 h00 t htT
    exact ⟨this.1, this.2.1, fun m => (hg.mono t htT m).trans (hbox m)⟩)
  rwa [Finset.card_image_of_injOn (hg.inj h h0 h00), Finset.card_range] at hc'

omit hA in
/-- The word of a stretch of a greedy descent. -/
lemma GreedyDesc.word {x : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ} (hg : GreedyDesc C x j T) (a : ℕ) :
    ∀ d, a + d ≤ T → ∃ l : List ι, rrW C l (x a) = x (a + d) := by
  intro d
  induction d with
  | zero => intro _; exact ⟨[], rfl⟩
  | succ d ih =>
    intro had
    obtain ⟨l, hl⟩ := ih (by omega)
    refine ⟨j (a + d) :: l, ?_⟩
    rw [rrW_cons, hl, ← hg.step (a + d) (by omega)]
    rfl

/-- **Class repeats in long descents.** A greedy descent from a positive real root with more than
`C(s) = (s+1)^{10}` steps has `a < b ≤ C(s)` with `x_b = x_a - kδ`, `1 ≤ k ≤ 4 C(s)`, and a word mapping
`x_a` to `x_b`. -/
theorem class_repeat {c : ι → ℤ} (hc : ∑ i, c i * δ i = 1) {x : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ}
    (hg : GreedyDesc C x j T) (h0 : IsRR C (x 0)) (h00 : ∀ m, 0 ≤ x 0 m)
    (hT : (Fintype.card ι + 1) ^ 10 ≤ T) :
    ∃ a b : ℕ, a < b ∧ b ≤ (Fintype.card ι + 1) ^ 10 ∧ ∃ k : ℤ, 1 ≤ k ∧
      k ≤ 4 * (Fintype.card ι + 1) ^ 10 ∧ x b = x a - k • δ ∧ ∃ l : List ι, rrW C l (x a) = x a - k • δ := by
  classical
  have h := hA.sgcm
  set N := (Fintype.card ι + 1) ^ 10
  have hroots := hg.roots h h0 h00
  -- two of `x_0, …, x_N` are congruent
  have hcong : ∃ a ≤ N, ∃ b ≤ N, a < b ∧ CongS δ (x a) (x b) := by
    by_contra hno
    push Not at hno
    have hinj : Set.InjOn x ↑(Finset.range (N + 1)) := fun s hs t ht hst =>
      hg.inj h h0 h00 (by simp at hs ⊢; omega) (by simp at ht ⊢; omega) hst
    have := card_classesS hA ((Finset.range (N + 1)).image x)
      (fun z hz => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
        exact (hroots t (by simp at ht; omega)).1)
      (fun z hz z' hz' hzz hcg => by
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz'
        simp only [Finset.mem_range] at hs ht
        have hst : s ≠ t := fun e' => hzz (by rw [e'])
        rcases lt_or_gt_of_ne hst with h' | h'
        · exact hno s (by omega) t (by omega) h' hcg
        · exact hno t (by omega) s (by omega) h' (by
            obtain ⟨a', k', ha', hk'⟩ := hcg
            exact ⟨a', -k', ha', by rw [neg_smul, ← hk', ← smul_neg, neg_sub]⟩))
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
    omega
  obtain ⟨a, haN, b, hbN, hab, hcg⟩ := hcong
  obtain ⟨k, hk⟩ := cong_intS hA hc hcg
  -- heights: `k ht δ = ht x_a - ht x_b ∈ [1, 4 (b - a)]`
  have hhtδ : 1 ≤ ht δ := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
    · exfalso
      have : x a = x b := funext fun i => hι.elim i
      exact absurd (hg.inj h h0 h00 (by simp; omega) (by simp; omega) this) (by omega)
    · have : δ i0 ≤ ht δ := Finset.single_le_sum (fun i _ => (hA.pos i).le) (Finset.mem_univ i0)
      linarith [hA.pos i0]
  have hstep : ∀ d, a + d ≤ b → ht (x a) - ht (x (a + d)) ≤ 4 * d ∧
      (0 < d → 1 ≤ ht (x a) - ht (x (a + d))) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have ih := ih (by omega)
      have hr := hroots (a + d) (by omega)
      have hp := hg.pos (a + d) (by omega)
      have h4 := pair_le4 hA hr.1 (j (a + d))
      have e1 : ht (x (a + (d + 1))) = ht (x (a + d)) - ∑ m, C (j (a + d)) m * x (a + d) m := by
        rw [show a + (d + 1) = a + d + 1 by omega, hg.step (a + d) (by omega), ht_rr]
      constructor
      · rw [e1]; push_cast; linarith [ih.1]
      · intro _
        rw [e1]
        rcases Nat.eq_zero_or_pos d with hd0 | hd0
        · subst hd0; simp only [add_zero] at *; linarith
        · linarith [ih.2 hd0]
  obtain ⟨hs1, hs2⟩ := hstep (b - a) (by omega)
  rw [show a + (b - a) = b by omega] at hs1 hs2
  have hdiff : ht (x a) - ht (x b) = k * ht δ := by
    simp only [ht, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      have := congr_fun hk i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this; exact this
  have hk1 : 1 ≤ k := by
    have := hs2 (by omega)
    rw [hdiff] at this
    by_contra hk0; push Not at hk0; nlinarith
  have hk4 : k ≤ 4 * N := by
    rw [hdiff] at hs1
    have : k ≤ k * ht δ := le_mul_of_one_le_right (by omega) hhtδ
    have hba : ((b - a : ℕ) : ℤ) ≤ N := by
      have : b - a ≤ N := by omega
      exact_mod_cast this
    push_cast at hs1 hba ⊢
    linarith
  have hxb : x b = x a - k • δ := by rw [← hk]; abel
  obtain ⟨l, hl⟩ := hg.word a (b - a) (by omega)
  rw [show a + (b - a) = b by omega] at hl
  exact ⟨a, b, hab, hbN, k, hk1, hk4, hxb, l, by rw [hl, hxb]⟩

end SkewUG

end QuiverMutation

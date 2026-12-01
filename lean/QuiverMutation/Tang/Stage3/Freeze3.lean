import QuiverMutation.Tang.SC2Freeze

/-!
# Stage 3: gcd identification with two data rows

`docs/size-reduction/SELF-CANCEL.md`, stage 3. `Tang/SC2Freeze.lean` pins the row gcd of a frozen row to `4 p_f` or
`8 p_f` using two frozen partners (`RowHypS.fr`), which needs at least three data rows. With two rows, use a unit entry
instead:
- if a source frozen row has an entry `±2` in the active block, its row gcd is exactly `4 p_f`;
- every frozen row of the target has row gcd divisible by `4 p_f`;
- scales with `p_{f'} ∣ p_f → f' = f` (e.g. `p₁ = p₀ + 2`, `p₀ ≥ 3` odd) then separate the frozen indices.

* `RowHypS3`, `rowGcd_scale_act3`, `rowGcd_scale_unit`, `dvd_rowGcd_scale_frozen`; **`gMutEquiv_self_iff3`**.
-/

namespace Tang

open QuiverMutation Matrix

section Gcd3

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

/-- Row hypotheses without frozen partners. -/
structure RowHypS3 (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (Kst : ℕ) : Prop where
  skew : GIsSkew B
  even : ∀ x y, Even (B x y)
  act : ∀ x, ∃ y, B (Sum.inl x) (Sum.inl y) ≠ 0 ∧ |B (Sum.inl x) (Sum.inl y)| ≤ (Kst : ℤ)

variable {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ} {Kst : ℕ}

omit [DecidableEq α] [DecidableEq β] in
lemma rowGcd_scale_act3 (hB : RowHypS3 B Kst) (x : α) :
    0 < rowGcd (scale (lamG p) B) (Sum.inl x) ∧ rowGcd (scale (lamG p) B) (Sum.inl x) ≤ Kst := by
  obtain ⟨y, hy0, hyK⟩ := hB.act x
  have he : scale (lamG p) B (Sum.inl x) (Sum.inl y) = B (Sum.inl x) (Sum.inl y) := by simp
  have hne : scale (lamG p) B (Sum.inl x) (Sum.inl y) ≠ 0 := by rw [he]; exact hy0
  obtain ⟨h1, h2⟩ := rowGcd_pos_le hne
  exact ⟨h1, h2.trans (by rw [he]; exact hyK)⟩

omit [DecidableEq α] [DecidableEq β] in
lemma dvd_rowGcd_scale_frozen (hB : RowHypS3 B Kst) (f : β) :
    4 * (p f : ℤ) ∣ rowGcd (scale (lamG p) B) (Sum.inr f) := by
  apply dvd_rowGcd
  intro y
  simp only [scale_apply, lamG_inr]
  obtain ⟨r, hr⟩ := hB.even (Sum.inr f) y
  rw [hr]
  exact ⟨lamG p y * r, by ring⟩

omit [DecidableEq α] [DecidableEq β] in
/-- A unit entry pins the row gcd of a frozen row to `4 p_f`. -/
lemma rowGcd_scale_unit (hB : RowHypS3 B Kst) (hp : ∀ f, 0 < p f) (f : β)
    (hu : ∃ a, |B (Sum.inr f) (Sum.inl a)| = 2) :
    rowGcd (scale (lamG p) B) (Sum.inr f) = 4 * (p f : ℤ) := by
  obtain ⟨a, ha⟩ := hu
  have h4 := dvd_rowGcd_scale_frozen (p := p) hB f
  have hd := rowGcd_dvd (scale (lamG p) B) (Sum.inr f) (Sum.inl a)
  simp only [scale_apply, lamG_inr, lamG_inl, mul_one] at hd
  have hp0 : 0 < (p f : ℤ) := by exact_mod_cast hp f
  have habs : |2 * (p f : ℤ) * B (Sum.inr f) (Sum.inl a)| = 4 * (p f : ℤ) := by
    rw [abs_mul, ha, abs_of_nonneg (by positivity)]; ring
  have hd' : rowGcd (scale (lamG p) B) (Sum.inr f) ∣ 4 * (p f : ℤ) := by
    rw [← habs]; exact (dvd_abs _ _).2 hd
  exact Int.dvd_antisymm (rowGcd_nonneg _ _) (by positivity) hd' h4

/-- **Gcd identification and self-freezing with a unit entry in every source frozen row.** -/
theorem gMutEquiv_self_iff3 {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ} {Kst : ℕ}
    (hB : RowHypS3 B Kst) (hB' : RowHypS3 B' Kst) (hunit : ∀ f, ∃ a, |B (Sum.inr f) (Sum.inl a)| = 2)
    (hsum : ∀ x, ∑ a, B x (Sum.inl a) = 0) (hinc : ∀ a, 2 ≤ ∑ b, pos (B (Sum.inl a) (Sum.inl b)))
    (hnz : ∀ f, ∃ a, B (Sum.inr f) (Sum.inl a) ≠ 0)
    (hQP : ∀ f b, ∑ a, B' (Sum.inr f) (Sum.inl a) * B' (Sum.inl a) (Sum.inl b) = 0)
    (hind : ∀ w : β → ℤ, (∀ a, ∑ f, w f * B' (Sum.inr f) (Sum.inl a) = 0) → w = 0)
    (hdiv : ∀ f f', (p f' : ℤ) ∣ p f → f' = f) (hbig : ∀ f, Kst < 4 * p f) (hp0 : ∀ f, 0 < p f) :
    GMutEquiv (scale (lamG p) B) (scale (lamG p) B') ↔ MutEquivFixG B B' := by
  rw [← mutEquivFixG_scale_iff hp0]
  constructor
  · rintro ⟨ks, π, h⟩
    have hg := rowGcd_of_gmutateSeq_eq h
    have hfr : ∀ f, π (Sum.inr f) = Sum.inr f := by
      intro f
      have e := hg (Sum.inr f)
      rw [rowGcd_scale_unit hB hp0 f (hunit f)] at e
      rcases hπ : π (Sum.inr f) with a | f'
      · exfalso
        rw [hπ] at e
        have h1 := (rowGcd_scale_act3 (p := p) hB' a).2
        have h2 := hbig f
        omega
      · rw [hπ] at e
        have h4 := dvd_rowGcd_scale_frozen (p := p) hB' f'
        rw [← e] at h4
        have : (p f' : ℤ) ∣ p f := (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).1 h4
        rw [hdiv f f' this]
    have hsum' : ∀ x, ∑ a, scale (lamG p) B x (Sum.inl a) = 0 := by
      intro x
      simp only [scale_apply, lamG_inl, mul_one]
      rw [← Finset.mul_sum, hsum, mul_zero]
    have hinc' : ∀ a, 2 ≤ ∑ b, pos (scale (lamG p) B (Sum.inl a) (Sum.inl b)) := by
      intro a; simpa [scale_apply] using hinc a
    have hnz' : ∀ f, ∃ a, scale (lamG p) B (Sum.inr f) (Sum.inl a) ≠ 0 := by
      intro f
      obtain ⟨a, ha⟩ := hnz f
      refine ⟨a, ?_⟩
      simp only [scale_apply, lamG_inr, lamG_inl, mul_one]
      exact mul_ne_zero (by have := hp0 f; positivity) ha
    have hQP' : ∀ f b, ∑ a, scale (lamG p) B' (Sum.inr f) (Sum.inl a) *
        scale (lamG p) B' (Sum.inl a) (Sum.inl b) = 0 := by
      intro f b
      simp only [scale_apply, lamG_inr, lamG_inl, mul_one, one_mul]
      have := hQP f b
      calc ∑ a, 2 * (p f : ℤ) * B' (Sum.inr f) (Sum.inl a) * B' (Sum.inl a) (Sum.inl b)
          = 2 * (p f : ℤ) * ∑ a, B' (Sum.inr f) (Sum.inl a) * B' (Sum.inl a) (Sum.inl b) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have hind' : ∀ w : β → ℤ, (∀ a, ∑ f, w f * scale (lamG p) B' (Sum.inr f) (Sum.inl a) = 0) →
        w = 0 := by
      intro w hw
      have h0 := hind (fun f => w f * (2 * p f)) (fun a => by
        have := hw a
        simp only [scale_apply, lamG_inr, lamG_inl, mul_one] at this
        rw [← this]
        exact Finset.sum_congr rfl fun f _ => by ring)
      funext f
      have := congrFun h0 f
      simp only [Pi.zero_apply] at this
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · have := hp0 f; omega
    exact unfreeze_self (scale_skew hB.skew p) (scale_even hB.even p) hsum' hinc' hnz'
      (scale_skew hB'.skew p) hQP' hind' h hfr
  · rintro ⟨ks, π, h⟩
    exact ⟨ks.map Sum.inl, π.sumCongr 1, h⟩

end Gcd3

end Tang

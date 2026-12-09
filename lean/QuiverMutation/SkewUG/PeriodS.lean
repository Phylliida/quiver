import QuiverMutation.SkewUG.AffineDescS

/-!
# A polynomial bound for affine root-string periods (SKEWUG, M4)

`period_le`: for affine data with a primitive `δ` and a real root `u` with root string `m ℤ`
(`root_string_periodS`), `m ≤ 4 (s+1)^{10}`. Classification-free: a long greedy descent from
`e_j + (m M) δ` has a class repeat `x_b = x_a - kδ` with `1 ≤ k ≤ 4 (s+1)^{10}` (`class_repeat`), and `k` lies in
the root string of `x_a`, which is that of `u`. (Classically `m ∈ {1,2,3}`; not proved here.)
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ} {e : ι → ℤ} {δ : ι → ℤ}

lemma ht_e (i : ι) : ht (UGFinite.e i) = 1 := by simp [ht, e_apply]

variable (hA : AffDataS C e δ)
include hA

/-- Long greedy descents exist from positive real roots of large height. -/
lemma exists_greedy (T : ℕ) :
    ∀ x : ι → ℤ, IsRR C x → (∀ k, 0 ≤ x k) → 4 * (T : ℤ) + 1 < ht x →
      ∃ (xs : ℕ → ι → ℤ) (j : ℕ → ι), xs 0 = x ∧ GreedyDesc C xs j T := by
  have h := hA.sgcm
  induction T with
  | zero =>
    intro x hx _ _
    obtain ⟨-, i, -⟩ := hx.exists_word
    exact ⟨fun _ => x, fun _ => i, rfl, ⟨fun t ht => absurd ht (Nat.not_lt_zero _),
      fun t ht => absurd ht (Nat.not_lt_zero _), fun t ht => absurd ht (Nat.not_lt_zero _)⟩⟩
  | succ T ih =>
    intro x hx hx0 hht
    have hns : ∀ i, x ≠ UGFinite.e i := by
      rintro i rfl; rw [ht_e] at hht; push_cast at hht; omega
    obtain ⟨k, hk, -⟩ := hx.len h
    obtain ⟨i, -, hpos⟩ := exists_pos_pair h hx0 (by rw [hk]; linarith [h.pos k])
    obtain ⟨h1, h2, -⟩ := desc_step h hx hx0 (hns i) hpos
    have h4 := pair_le4 hA hx i
    obtain ⟨ys, js, hy0, hg⟩ := ih (rr C i x) h1 h2 (by rw [ht_rr]; push_cast at hht ⊢; linarith)
    refine ⟨fun t => Nat.casesOn t x ys, fun t => Nat.casesOn t i js, rfl, ⟨?_, ?_, ?_⟩⟩
    · intro t ht
      cases t with
      | zero => show ys 0 = rr C i x; exact hy0
      | succ t => exact hg.step t (by omega)
    · intro t ht
      cases t with
      | zero => exact hpos
      | succ t => exact hg.pos t (by omega)
    · intro t ht
      cases t with
      | zero => exact hns
      | succ t => exact hg.nsimple t (by omega)

/-- **Root-string periods are polynomially bounded.** -/
theorem period_le {c : ι → ℤ} (hc : ∑ i, c i * δ i = 1) {u : ι → ℤ} (hu : IsRR C u) {m : ℤ} (hm0 : 0 < m)
    (hm : ∀ k : ℤ, IsRR C (u + k • δ) ↔ m ∣ k) : m ≤ 4 * (Fintype.card ι + 1) ^ 10 := by
  have h := hA.sgcm
  set N := (Fintype.card ι + 1) ^ 10
  obtain ⟨l0, j0, rfl⟩ := hu.exists_word
  -- the root string of `e_{j0}` is `m ℤ`
  have hmj : ∀ k : ℤ, IsRR C (UGFinite.e j0 + k • δ) ↔ m ∣ k := fun k =>
    (string_rrW hA l0 k).symm.trans (hm k)
  have hhtδ : 1 ≤ ht δ := by
    have : δ j0 ≤ ht δ := Finset.single_le_sum (fun i _ => (hA.pos i).le) (Finset.mem_univ j0)
    linarith [hA.pos j0]
  set M : ℤ := m * (4 * N + 1)
  obtain ⟨x, hxdef⟩ : ∃ x : ι → ℤ, x = UGFinite.e j0 + M • δ := ⟨_, rfl⟩
  have hx : IsRR C x := by rw [hxdef]; exact (hmj M).2 ⟨4 * N + 1, rfl⟩
  have hx0 : ∀ k, 0 ≤ x k := fun k => by
    rw [hxdef]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := e_nonneg j0 k
    have := hA.pos k
    positivity
  have e1 : ht x = 1 + M * ht δ := by
    rw [hxdef]
    simp only [ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show ∑ i, UGFinite.e j0 i = ht (UGFinite.e j0) from rfl, ht_e]
  have hM : 4 * (N : ℤ) + 1 ≤ M := by
    have : (1 : ℤ) * (4 * N + 1) ≤ m * (4 * N + 1) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by positivity)
    simpa [M] using this
  have hMh : M ≤ M * ht δ := le_mul_of_one_le_right (by positivity) hhtδ
  obtain ⟨xs, js, hxs0, hg⟩ := exists_greedy hA N x hx hx0 (by rw [e1]; linarith)
  subst hxs0
  obtain ⟨a, b, hab, hbN, k, hk1, hk4, -, l, hl⟩ := class_repeat hA hc hg hx hx0 le_rfl
  -- `k` lies in the root string of `x_a`, hence of `x`, hence of `e_{j0}`
  obtain ⟨l', hl'⟩ := hg.word 0 a (by omega)
  simp only [zero_add] at hl'
  have hxa : IsRR C (xs a) := ((hg.roots h hx hx0) a (by omega)).1
  have hk : IsRR C (xs a + (-k) • δ) := by
    have := hxa.app l
    rwa [hl, sub_eq_add_neg, ← neg_smul] at this
  rw [← hl', string_rrW hA] at hk
  have : IsRR C (UGFinite.e j0 + (M + -k) • δ) := by
    convert hk using 1
    rw [hxdef, add_smul]; abel
  have hdvd := (hmj _).1 this
  have hdk : m ∣ k := by
    have h1 : m ∣ M := ⟨4 * N + 1, rfl⟩
    have := (Int.dvd_add_right h1).1 hdvd
    exact (Int.dvd_neg).1 this
  have := Int.le_of_dvd (by omega) hdk
  linarith

end SkewUG

end QuiverMutation

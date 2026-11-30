import QuiverMutation.UserImpl.ZEmptyLate

/-!
# Bounded pairings when Pair and Flip are silent (WP7, bounded Gram, part 3)

`PROVER-INSIGHTS.md` R6.2 ("`Z = ∅` with Pair + flip only"), a variant of COMPLETENESS.md Theorem 20.1 steps 1–3.
For a particle chain with heights `≥ c > 0` from some time on and Pair silent, late moves are `α = 1` or `α = 2`
flips (`pchain_late`); a move changes only the pairings `A(r, s)` of the mover `s`:
* `α = 2`: `A(r, s') ≥ min(A(r, s), −2 − K)` (Flip silent: if `A(p, r) ≤ −2` then `A(2s − 2p, r) ≤ 0`, as
  `A(2s − 2p, p) = 0`; otherwise `A(p, r) ≥ −1` and `A(r, s) < K`);
* `α = 1`: `A(r, s') = A(r, p) − A(r, s) > A(r, p) − K`, where `plim s < plim p`.
With `N q = #{q' : plim q < plim q'}` (so `N p < N s` at an `α = 1` move), induction on time gives
`A_t(a, b) ≥ β − K (N a + N b)` (`pchain_bounded`).
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

lemma bil_smul_sub_left (S : Mat n) (a : ℤ) (x y z : Vec n) :
    bil S (a • x - y) z = a * bil S x z - bil S y z := by
  simp only [bil, sub_dotProduct, smul_dotProduct, smul_eq_mul]

lemma bil_flip_expand (S : Mat n) (a : ℤ) (x y z : Vec n) :
    bil S (2 • x - a • y) (y + z) = 2 * bil S x y + 2 * bil S x z - a * bil S y y - a * bil S y z := by
  simp only [bil, mulVec_add, dotProduct_add, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring

/-- The number of particles with a strictly larger limit. -/
noncomputable def nAbove (L : Fin n → ℝ) (q : Fin n) : ℕ := (Finset.univ.filter fun q' => L q < L q').card

lemma nAbove_lt {L : Fin n → ℝ} {a b : Fin n} (h : L a < L b) : nAbove L b < nAbove L a := by
  apply Finset.card_lt_card
  refine ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; linarith
  · have : b ∈ Finset.univ.filter fun q' => L b < L q' := hsub (by simp [h])
    simp at this

lemma nAbove_le (L : Fin n → ℝ) (q : Fin n) : nAbove L q ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- **The pairings of a particle chain are eventually bounded.** -/
theorem pchain_bounded {U : Mat n} {ψ : Fin n → ℝ} {Φ : ℕ → Fin n → Vec n} {s p : ℕ → Fin n}
    (hch : PChain U ψ Φ s p) (hnn : ∀ t k, 0 ≤ ev ψ (Φ t k)) {c : ℝ} (hc : 0 < c) {T : ℕ}
    (hT : ∀ t, T ≤ t → ∀ k, c ≤ ev ψ (Φ t k))
    (hpair : ∀ t a b, a ≠ b → 0 < ev ψ (Φ t a) ^ 2 + ev ψ (Φ t b) ^ 2 -
      bil (U + Uᵀ) (Φ t a) (Φ t b) * ev ψ (Φ t a) * ev ψ (Φ t b)) :
    ∃ (T₁ : ℕ) (B : ℝ), ∀ t, T₁ ≤ t → ∀ a b, a ≠ b → |(bil (U + Uᵀ) (Φ t a) (Φ t b) : ℝ)| ≤ B := by
  obtain ⟨T₁, hTT₁, hlate⟩ := pchain_late hch hnn hc hT hpair
  set H := ∑ k, ev ψ (Φ 0 k)
  have hH : ∀ t k, ev ψ (Φ t k) ≤ H := fun t k =>
    (pchain_anti hch k (Nat.zero_le t)).trans
      (Finset.single_le_sum (f := fun j => ev ψ (Φ 0 j)) (fun j _ => hnn 0 j) (Finset.mem_univ k))
  set K := 2 * H ^ 2 / c ^ 2 + 1
  have hK0 : 0 < K := by positivity
  have hKb : ∀ t, T ≤ t → ∀ a b, a ≠ b → (bil (U + Uᵀ) (Φ t a) (Φ t b) : ℝ) < K := fun t ht a b hab =>
    pair_bound hc (hT t ht a) (hT t ht b) (hH t a) (hH t b) (hpair t a b hab)
  set L := plim ψ Φ
  set N : Fin n → ℝ := fun q => (nAbove L q : ℝ)
  set S0 := ∑ a, ∑ b, |(bil (U + Uᵀ) (Φ T₁ a) (Φ T₁ b) : ℝ)|
  set β : ℝ := -S0 - 2 - K
  have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  have hN0 : ∀ q, 0 ≤ N q := fun q => Nat.cast_nonneg _
  have hNn : ∀ q, N q ≤ n := fun q => by
    show (nAbove L q : ℝ) ≤ n
    exact_mod_cast nAbove_le L q
  have hKN : ∀ a b, 0 ≤ K * (N a + N b) := fun a b => mul_nonneg hK0.le (add_nonneg (hN0 a) (hN0 b))
  have key : ∀ t, T₁ ≤ t → ∀ a b, a ≠ b → β - K * (N a + N b) ≤ (bil (U + Uᵀ) (Φ t a) (Φ t b) : ℝ) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro a b hab
      have h1 := neg_abs_le (bil (U + Uᵀ) (Φ T₁ a) (Φ T₁ b) : ℝ)
      have h2 : |(bil (U + Uᵀ) (Φ T₁ a) (Φ T₁ b) : ℝ)| ≤ S0 :=
        (Finset.single_le_sum (f := fun b => |(bil (U + Uᵀ) (Φ T₁ a) (Φ T₁ b) : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, |(bil (U + Uᵀ) (Φ T₁ a) (Φ T₁ b) : ℝ)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))
      have := hKN a b
      linarith
    | succ t ht ih =>
      have htT : T ≤ t := hTT₁.trans ht
      have hl := hlate t ht
      have hsp : s t ≠ p t := hch.ne t
      have hpp : bil (U + Uᵀ) (Φ t (p t)) (Φ t (p t)) = 2 := hch.diag t (p t)
      -- the move is a flip
      have hneg : ev ψ (Φ t (s t) - bil (U + Uᵀ) (Φ t (s t)) (Φ t (p t)) • Φ t (p t)) < 0 := by
        rw [ev_sub_smul]
        rcases hl with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
        · rw [h1]; push_cast; linarith
        · rw [h1]; push_cast; linarith
      have hnew : Φ (t + 1) (s t) =
          bil (U + Uᵀ) (Φ t (s t)) (Φ t (p t)) • Φ t (p t) - Φ t (s t) := by
        rw [hch.next t, Function.update_self]
        unfold normalize
        rw [if_pos hneg, neg_sub]
      have hold : ∀ k, k ≠ s t → Φ (t + 1) k = Φ t k := fun k hk => by
        rw [hch.next t, Function.update_of_ne hk]
      -- the new pairings of the mover
      have hmover : ∀ r, r ≠ s t →
          β - K * (N (s t) + N r) ≤ (bil (U + Uᵀ) (Φ (t + 1) (s t)) (Φ t r) : ℝ) := by
        intro r hrs
        rw [hnew, bil_smul_sub_left]
        by_cases hrp : r = p t
        · rw [hrp, hpp]
          have hα1 : (1 : ℝ) ≤ bil (U + Uᵀ) (Φ t (s t)) (Φ t (p t)) := by exact_mod_cast hch.apos t
          push_cast
          have := hKN (s t) (p t)
          linarith
        · have hKsr := hKb t htT (s t) r (Ne.symm hrs)
          rcases hl with ⟨h1, -, hlim⟩ | ⟨h1, -⟩
          · -- `α = 1`
            have hN : N (p t) + 1 ≤ N (s t) := by
              have := nAbove_lt hlim
              show (nAbove L (p t) : ℝ) + 1 ≤ nAbove L (s t)
              exact_mod_cast this
            have hpr := ih (p t) r (Ne.symm hrp)
            rw [h1]; push_cast
            have : K * (N (p t) + N r) + K ≤ K * (N (s t) + N r) := by nlinarith
            linarith
          · -- `α = 2`
            by_cases hpr : bil (U + Uᵀ) (Φ t (p t)) (Φ t r) ≤ -2
            · have hfl := hch.flip t hneg (by rw [h1]) r hrs hrp hpr
              rw [bil_flip_expand, hpp, h1] at hfl
              have hsr := ih (s t) r (Ne.symm hrs)
              have hfl' : (bil (U + Uᵀ) (Φ t (s t)) (Φ t r) : ℝ) ≤ bil (U + Uᵀ) (Φ t (p t)) (Φ t r) := by
                have : bil (U + Uᵀ) (Φ t (s t)) (Φ t r) ≤ bil (U + Uᵀ) (Φ t (p t)) (Φ t r) := by linarith
                exact_mod_cast this
              rw [h1]; push_cast
              linarith
            · push Not at hpr
              have hpr' : (-1 : ℝ) ≤ bil (U + Uᵀ) (Φ t (p t)) (Φ t r) := by
                have : (-1 : ℤ) ≤ bil (U + Uᵀ) (Φ t (p t)) (Φ t r) := by omega
                exact_mod_cast this
              rw [h1]; push_cast
              have := hKN (s t) r
              linarith
      intro a b hab
      by_cases ha : a = s t
      · subst ha
        rw [hold b (Ne.symm hab)]
        exact hmover b (Ne.symm hab)
      · by_cases hb : b = s t
        · subst hb
          rw [bilA_symm, hold a hab, add_comm (N a)]
          exact hmover a hab
        · rw [hold a ha, hold b hb]
          exact ih a b hab
  refine ⟨T₁, max K (-β + 2 * n * K), fun t ht a b hab => ?_⟩
  have h1 := key t ht a b hab
  have h2 := hKb t (hTT₁.trans ht) a b hab
  have h3 : K * (N a + N b) ≤ K * (2 * n) := by
    have := hNn a; have := hNn b
    exact mul_le_mul_of_nonneg_left (by linarith) hK0.le
  rw [abs_le]
  constructor
  · have := le_max_right K (-β + 2 * n * K)
    nlinarith
  · exact h2.le.trans (le_max_left _ _)

end QuiverMutation.UserImpl

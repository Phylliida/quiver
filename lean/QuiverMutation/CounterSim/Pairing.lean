import QuiverMutation.CounterSim.SiteMove
import QuiverMutation.Tang.Normalize

/-!
# Backward pairing (P6 proof, §4.4, Lemma 8, abstract part)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §4.4.

`m` is a fixed fixed-point-free involution of the active set. `PairInv m σ`: mates have opposite
principal rows (inside the active set) and equal transported coordinates.

* `budget_mate`, `entry_mate_zero`: mates have equal budgets and a zero mutual entry.
* `pairInv_pair`: the invariant survives the double step at a mate pair.
* `pairing` (**Lemma 8, backward pairing**): a strictly increasing word whose endpoint satisfies the
  invariant can be rewritten, with the same endpoint and length, as a word of consecutive mate pairs.
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Mates have opposite principal rows and equal coordinates. -/
structure PairInv (act : ι → Prop) (m : ι → ι) (σ : St ι) : Prop where
  rows : ∀ i k, act i → act k → σ.B (m i) k = -σ.B i k
  coords : ∀ i, act i → σ.v (m i) = σ.v i

/-- `m` is a fixed-point-free involution of the active set. -/
structure IsMate (act : ι → Prop) (m : ι → ι) : Prop where
  act_m : ∀ i, act i → act (m i)
  invol : ∀ i, act i → m (m i) = i
  ne : ∀ i, act i → m i ≠ i

variable {act : ι → Prop} {m : ι → ι}

lemma entry_mate_zero {σ : St ι} (hg : Good act σ) (hm : IsMate act m) (hI : PairInv act m σ)
    {i : ι} (hi : act i) : σ.B i (m i) = 0 ∧ σ.B (m i) i = 0 := by
  have h1 := hI.rows i (m i) hi (hm.act_m i hi)
  have h2 := hI.rows i i hi hi
  have hd1 : σ.B (m i) (m i) = 0 := hg.skew.diag _
  have hd2 : σ.B i i = 0 := hg.skew.diag _
  constructor <;> linarith

lemma budget_mate {σ : St ι} (hg : Good act σ) (hm : IsMate act m) (hI : PairInv act m σ)
    {i : ι} (hi : act i) : budget σ.B σ.v (m i) = budget σ.B σ.v i := by
  rw [budget_eq_neg (hg.ker i hi)]
  unfold budget
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : act j
  · rw [hI.rows i j hi hj]
  · rw [hg.frz j hj, mul_zero, mul_zero]

/-- The invariant survives the double step at a mate pair. -/
theorem pairInv_pair {σ : St ι} (hg : Good act σ) (hm : IsMate act m) (hI : PairInv act m σ)
    {i : ι} (hi : act i) : PairInv act m ((σ.mut i).mut (m i)) := by
  obtain ⟨hz1, hz2⟩ := entry_mate_zero hg hm hI hi
  have hne : i ≠ m i := (hm.ne i hi).symm
  have hmi := hm.act_m i hi
  constructor
  · intro a k ha hk
    simp only [St.mut_B]
    rw [gmutate_pair_eq hne hz1 hz2, gmutate_pair_eq hne hz1 hz2]
    have hma : act (m a) := hm.act_m a ha
    have hiff : (m a = i ∨ m a = m i) ↔ (a = i ∨ a = m i) := by
      constructor
      · rintro (h | h)
        · right; rw [← h, hm.invol a ha]
        · left; rw [← hm.invol a ha, h, hm.invol i hi]
      · rintro (rfl | rfl)
        · right; rfl
        · left; exact hm.invol i hi
    by_cases hA : (a = i ∨ a = m i) ∨ (k = i ∨ k = m i)
    · have hA' : (m a = i ∨ m a = m i) ∨ (k = i ∨ k = m i) := by rwa [hiff]
      rw [if_pos hA, if_pos hA', hI.rows a k ha hk]
    · have hA' : ¬ ((m a = i ∨ m a = m i) ∨ (k = i ∨ k = m i)) := by rwa [hiff]
      rw [if_neg hA, if_neg hA', hI.rows a k ha hk]
      have e1 : σ.B (m a) i = -σ.B a i := hI.rows a i ha hi
      have e3 : σ.B a (m i) = -σ.B a i := by
        linarith [hg.skew (m i) a, hI.rows i a hi ha, hg.skew i a]
      have e2 : σ.B (m a) (m i) = σ.B a i := by
        linarith [hI.rows a (m i) ha hmi, e3]
      have e4 : σ.B (m i) k = -σ.B i k := hI.rows i k hi hk
      rw [e1, e2, e3, e4]
      have c1 := corr_neg_neg (σ.B a i) (σ.B i k)
      have c2 := corr_neg_neg (-σ.B a i) (σ.B i k)
      simp only [neg_neg] at c2
      linear_combination c1 + c2
  · intro a ha
    have hvi : ((σ.mut i).mut (m i)).v i = budget σ.B σ.v i - σ.v i := by
      rw [St.mut_v_of_ne hne (σ.mut i), St.mut_v_self]
    have hvmi : ((σ.mut i).mut (m i)).v (m i) = budget σ.B σ.v (m i) - σ.v (m i) := by
      rw [St.mut_v_self, St.budget_mut_of_zero hne hz2, St.mut_v_of_ne hne.symm]
    have heq : ((σ.mut i).mut (m i)).v (m i) = ((σ.mut i).mut (m i)).v i := by
      rw [hvi, hvmi, budget_mate hg hm hI hi, hI.coords i hi]
    by_cases hA : a = i ∨ a = m i
    · rcases hA with rfl | rfl
      · exact heq
      · rw [hm.invol i hi]; exact heq.symm
    · have h1 : m a ≠ i ∧ m a ≠ m i := by
        constructor
        · intro h; apply hA; right; rw [← h, hm.invol a ha]
        · intro h; apply hA; left; rw [← hm.invol a ha, h, hm.invol i hi]
      have hai : a ≠ i ∧ a ≠ m i := not_or.1 hA
      rw [St.mut_v_of_ne h1.2, St.mut_v_of_ne h1.1, St.mut_v_of_ne hai.2, St.mut_v_of_ne hai.1,
        hI.coords a ha]

/-- Words of consecutive mate pairs. -/
inductive PairWord (act : ι → Prop) (m : ι → ι) : List ι → Prop
  | nil : PairWord act m []
  | snoc {w : List ι} (j : ι) : act j → PairWord act m w → PairWord act m (w ++ [j, m j])

/-- **Lemma 8 (backward pairing).** A strictly increasing word whose endpoint satisfies the mate
invariant has a rewriting of the same length and endpoint into consecutive mate pairs. -/
theorem pairing {s0 : St ι} (hs : Good act s0) (hnn : ∀ i, 0 ≤ s0.v i)
    (hb : ∀ k, act k → Inc s0 k) (hm : IsMate act m) (w : List ι) (hw : StrictPath act w s0)
    (hI : PairInv act m (s0.run w)) :
    ∃ w', PairWord act m w' ∧ s0.run w' = s0.run w ∧ w'.length = w.length := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases List.eq_nil_or_concat' w with rfl | ⟨w0, i, rfl⟩
    · exact ⟨[], PairWord.nil, rfl, by simpa using hn⟩
    rw [StrictPath.append_iff, StrictPath.singleton_iff] at hw
    obtain ⟨hp0, hi, hsi⟩ := hw
    set τ := s0.run w0 with hτ
    have hgτ : Good act τ := hs.run hp0.nonDecPath.active
    have hσ : s0.run (w0 ++ [i]) = τ.mut i := St.run_concat _ _ _
    rw [hσ] at hI
    have hgσ : Good act (τ.mut i) := hgτ.mut hi
    have hmi := hm.act_m i hi
    have hne : i ≠ m i := (hm.ne i hi).symm
    obtain ⟨_, hz2⟩ := entry_mate_zero hgσ hm hI hi
    -- `i`, hence its mate, is strictly decreasing at the end
    have hdec_i : budget (τ.mut i).B (τ.mut i).v i < 2 * (τ.mut i).v i := by
      have := St.excess_mut hgτ hi; unfold SInc at hsi; linarith
    have hdec_mi : budget (τ.mut i).B (τ.mut i).v (m i) < 2 * (τ.mut i).v (m i) := by
      rw [budget_mate hgσ hm hI hi, hI.coords i hi]; exact hdec_i
    -- undo `i`: the mate is still strictly decreasing
    have hback : (τ.mut i).mut i = τ := St.mut_mut hgτ hi
    have hdecτ : budget τ.B τ.v (m i) < 2 * τ.v (m i) := by
      have e1 := St.budget_mut_of_zero (s := τ.mut i) hne hz2
      have e2 := St.mut_v_of_ne hne.symm (τ.mut i)
      rw [hback] at e1 e2
      rw [e1, e2]; exact hdec_mi
    obtain ⟨w1, hp1, hrun1, hlen1⟩ := pull_last hs hnn hb w0 (m i) hp0 hmi hdecτ
    have hτ1 : τ = (s0.run w1).mut (m i) := by rw [← St.run_concat]; exact hrun1.symm
    have hρ : s0.run w1 = ((τ.mut i).mut i).mut (m i) := by
      rw [hback, hτ1, St.mut_mut (hs.run (StrictPath.append_left hp1).nonDecPath.active) hmi]
    have hIρ : PairInv act m (s0.run w1) := by
      rw [hρ]
      exact pairInv_pair hgσ hm hI hi
    have hlt : w1.length < n := by rw [← hn]; simp; omega
    obtain ⟨w1', hpw, hrun', hl'⟩ := ih _ hlt w1 (StrictPath.append_left hp1) hIρ rfl
    refine ⟨w1' ++ [m i, m (m i)], PairWord.snoc (m i) hmi hpw, ?_, ?_⟩
    · rw [hm.invol i hi, hσ, St.run_append, hrun', St.run_cons, St.run_cons, St.run_nil, ← hτ1]
    · rw [List.length_append, hl']; simp only [List.length_append, List.length_cons,
        List.length_nil] at hn ⊢; omega

end CounterSim

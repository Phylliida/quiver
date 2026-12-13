import QuiverMutation.CounterSim.Pairing
import QuiverMutation.CounterSim.SiteMove

/-!
# Marker supports along pair words (P6 proof, §4.4)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §4.4, proof of Lemma 8, third paragraph.

`MarkQ`: every marker row (indexed by `mk`, outside the active set) has opposite entries on each mate
pair. It survives a double step at a mate pair (`markQ_pair`), the double step is an involution
(`dstep_invol`), and therefore `PairInv ∧ MarkQ` at the end of a pair word holds at its start
(`pair_back`).
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
variable {act : ι → Prop} {m : ι → ι}

/-- The double step at the mate pair of `i`. -/
def dstep (m : ι → ι) (i : ι) (σ : St ι) : St ι := (σ.mut i).mut (m i)

/-- Marker rows have opposite entries on mates. -/
def MarkQ (act : ι → Prop) (m : ι → ι) (mk : κ → ι) (σ : St ι) : Prop :=
  ∀ b x, act x → σ.B (mk b) (m x) = -σ.B (mk b) x

lemma gmutate_pair_self (B : Matrix ι ι ℤ) (i j : ι) : gmutate j (gmutate i B) i j = B i j := by
  rw [gmutate_apply, if_pos (Or.inr rfl), gmutate_apply, if_pos (Or.inl rfl), neg_neg]

lemma pairWord_act (hm : IsMate act m) {w : List ι} (hw : PairWord act m w) : ∀ k ∈ w, act k := by
  induction hw with
  | nil => intro k hk; simp at hk
  | @snoc w j hj _ ih =>
    intro k hk
    rcases List.mem_append.1 hk with hk | hk
    · exact ih k hk
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact hj
      · exact hm.act_m j hj

theorem markQ_pair {mk : κ → ι} {σ : St ι} (hg : Good act σ) (hm : IsMate act m)
    (hI : PairInv act m σ) (hQ : MarkQ act m mk σ) (hmk : ∀ b, ¬ act (mk b)) {i : ι} (hi : act i) :
    MarkQ act m mk (dstep m i σ) := by
  obtain ⟨hz1, hz2⟩ := entry_mate_zero hg hm hI hi
  have hne : i ≠ m i := (hm.ne i hi).symm
  have hmi := hm.act_m i hi
  intro b x hx
  have h1 : ¬ (mk b = i ∨ mk b = m i) := by
    rintro (h | h)
    · exact hmk b (h ▸ hi)
    · exact hmk b (h ▸ hmi)
  simp only [dstep, St.mut_B]
  rw [gmutate_pair_eq hne hz1 hz2, gmutate_pair_eq hne hz1 hz2]
  by_cases hx2 : x = i ∨ x = m i
  · have hmx : m x = i ∨ m x = m i := by
      rcases hx2 with h | h
      · rw [h]; exact Or.inr rfl
      · rw [h, hm.invol i hi]; exact Or.inl rfl
    rw [if_pos (Or.inr hmx), if_pos (Or.inr hx2), hQ b x hx]
  · have hmx : ¬ (m x = i ∨ m x = m i) := by
      rintro (h | h)
      · apply hx2; right; rw [← h, hm.invol x hx]
      · apply hx2; left; rw [← hm.invol x hx, h, hm.invol i hi]
    rw [if_neg (not_or.2 ⟨h1, hmx⟩), if_neg (not_or.2 ⟨h1, hx2⟩)]
    have hmxa := hm.act_m x hx
    rw [hQ b i hi, hI.rows i (m x) hi hmxa, hI.rows i x hi hx, corr_neg_neg, corr_neg_neg,
      hQ b x hx]
    ring

theorem dstep_invol {σ : St ι} (hg : Good act σ) {i : ι} (hi : act i) (hmi : act (m i))
    (hne : i ≠ m i) (hz : σ.B i (m i) = 0) : dstep m i (dstep m i σ) = σ := by
  unfold dstep
  have hz' : (σ.mut i).B (m i) i = 0 := by
    simp only [St.mut_B]
    rw [gmutate_apply, if_pos (Or.inr rfl), hg.skew, hz, neg_zero, neg_zero]
  rw [St.mut_comm (hg.mut hi).skew (Ne.symm hne) hz', St.mut_mut hg hi, St.mut_mut hg hmi]

theorem back_one {mk : κ → ι} {σ : St ι} (hg : Good act σ) (hm : IsMate act m) (hmk : ∀ b, ¬ act (mk b))
    {j : ι} (hj : act j) (hI : PairInv act m (dstep m j σ)) (hQ : MarkQ act m mk (dstep m j σ)) :
    PairInv act m σ ∧ MarkQ act m mk σ := by
  have hmj := hm.act_m j hj
  have hg' : Good act (dstep m j σ) := (hg.mut hj).mut hmj
  have hz : σ.B j (m j) = 0 := by
    have := (entry_mate_zero hg' hm hI hj).1
    simp only [dstep, St.mut_B] at this
    rwa [gmutate_pair_self] at this
  have hinv := dstep_invol hg hj hmj (hm.ne j hj).symm hz
  refine ⟨?_, ?_⟩
  · rw [← hinv]; exact pairInv_pair hg' hm hI hj
  · rw [← hinv]; exact markQ_pair hg' hm hI hQ hmk hj

/-- `PairInv ∧ MarkQ` at the end of a pair word holds at its start. -/
theorem pair_back {mk : κ → ι} (hm : IsMate act m) (hmk : ∀ b, ¬ act (mk b)) {w : List ι}
    (hw : PairWord act m w) : ∀ s0 : St ι, Good act s0 → PairInv act m (s0.run w) →
      MarkQ act m mk (s0.run w) → PairInv act m s0 ∧ MarkQ act m mk s0 := by
  induction hw with
  | nil => intro s0 _ hI hQ; exact ⟨hI, hQ⟩
  | @snoc w j hj hw ih =>
    intro s0 hs hI hQ
    have hrun : s0.run (w ++ [j, m j]) = dstep m j (s0.run w) := by
      rw [St.run_append]; rfl
    rw [hrun] at hI hQ
    have hg := hs.run (pairWord_act hm hw)
    obtain ⟨h1, h2⟩ := back_one hg hm hmk hj hI hQ
    exact ih s0 hs h1 h2

end CounterSim

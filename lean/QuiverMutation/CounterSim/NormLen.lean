import QuiverMutation.Tang.Normalize

/-!
# Normalization with a length bound (P6 proof, §4.1, Lemma 6)

`Tang.normalize` (Tang, Lemma 4.1) without the length statement is in `Tang/Normalize.lean`; P6 needs
`|w'| ≤ |w|` (the edits only cancel pairs and commute). Same proof, tracking the length, reusing
`Tang.bubble`.
-/

namespace CounterSim

open Tang

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 6 (non-strict), with length.** -/
theorem normalize_len {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hb : ∀ k, act k → Inc s k) (ks : List ι) (hks : ∀ k ∈ ks, act k) :
    ∃ ks', NonDecPath act ks' s ∧ s.run ks' = s.run ks ∧ ks'.length ≤ ks.length := by
  induction hn : ks.length using Nat.strong_induction_on generalizing ks with
  | _ n ih =>
    rcases nonDec_or_split ks s hks with h | ⟨pre, k, post, heq, hp, hd⟩
    · exact ⟨ks, h, rfl, hn.le⟩
    · have hk : act k := hks k (by simp [heq])
      obtain ⟨pre', hlen, hact, hrun⟩ := bubble hs hnn hb pre k hp hk hd
      have hks' : ∀ x ∈ pre' ++ post, act x := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hact x hx
        · exact hks x (by simp [heq, hx])
      have hlt : (pre' ++ post).length < n := by
        rw [← hn, heq]; simp; omega
      obtain ⟨ks', hp', hrun', hl'⟩ := ih _ hlt (pre' ++ post) hks' rfl
      refine ⟨ks', hp', ?_, by omega⟩
      rw [hrun', St.run_append, hrun, heq, ← St.run_append]
      simp

/-- **Lemma 6 (strict), with length.** -/
theorem normalize_strict_len {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hpos : ∀ i, act i → 0 < s.v i) (hb : ∀ k, act k → SInc s k) (ks : List ι)
    (hks : ∀ k ∈ ks, act k) :
    ∃ ks', StrictPath act ks' s ∧ s.run ks' = s.run ks ∧ ks'.length ≤ ks.length := by
  obtain ⟨ks', hp, hrun, hl⟩ := normalize_len hs hnn (fun k hk => le_of_lt (hb k hk)) ks hks
  exact ⟨ks', hp.strictPath hs hnn (fun i hi => ⟨hpos i hi, ne_of_gt (hb i hi)⟩), hrun, hl⟩

end CounterSim

import QuiverMutation.SignCoherence.KerLemma

/-!
# Shortest words to checkpoints are block-letter descents (sign-coherence counterexample, S2)

`docs/sign-coherence/ESC-COUNTEREXAMPLE-PROOF.md`, Step 3. Instead of the commutation arguments (d)–(f), we use
Theorem A (`KDesc.descent_theorem`): from the state `S.run w` (`S = (B₀, 𝟏)`), every descent path has length
`≤ |w|` (`desc_len`, via a length-tracking `normalize_len`), and every terminating one ends at `S`.

At a checkpoint with `det X ≠ 0` the transported vector is block-constant (`ker_blockConst`), so budgets are
block-constant (`budget_blockConst`): if some vertex is a descent, its whole block is, and the four pairwise
non-adjacent vertices form a descent path (`descPath_indep`) leading to the next checkpoint (`letter16`). Iterating
(`block_path`) gives a terminating descent path made of block letters.

**`shortest_block`**: if `mutateSeq w B₀ = ck16 X π` then some block word `bs` with `4 |bs| ≤ |w|` takes `(X, π)` back
to `(4I, ·)`.
-/

namespace SignCoherence

open QuiverMutation Tang Matrix KDesc

/-! ### Normalization with lengths -/

section Norm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem normalize_len {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hb : ∀ k, act k → Inc s k) (ks : List ι) (hks : ∀ k ∈ ks, act k) :
    ∃ ks', NonDecPath act ks' s ∧ s.run ks' = s.run ks ∧ ks'.length ≤ ks.length := by
  induction hn : ks.length using Nat.strong_induction_on generalizing ks with
  | _ n ih =>
    rcases nonDec_or_split ks s hks with h | ⟨pre, k, post, heq, hp, hd⟩
    · exact ⟨ks, h, rfl, le_of_eq hn⟩
    · have hk : act k := hks k (by simp [heq])
      obtain ⟨pre', hlen, hact, hrun⟩ := bubble hs hnn hb pre k hp hk hd
      have hks' : ∀ x ∈ pre' ++ post, act x := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hact x hx
        · exact hks x (by simp [heq, hx])
      have hlt : (pre' ++ post).length < n := by
        rw [← hn, heq]; simp; omega
      obtain ⟨ks', hp', hrun', hlen'⟩ := ih _ hlt (pre' ++ post) hks' rfl
      refine ⟨ks', hp', ?_, by omega⟩
      rw [hrun', St.run_append, hrun, heq, ← St.run_append]
      simp

end Norm

/-! ### Descent paths from reachable states are no longer than the word -/

section Len

variable {n : ℕ} {B : Mat n} {v : Vec n}

theorem desc_len (hS : IsStrictSource B v) (ws ds : List (Fin n))
    (hds : DescPath allAct ds ((⟨B, v⟩ : St (Fin n)).run ws)) : ds.length ≤ ws.length := by
  obtain ⟨ks, hp, hrun, hlen⟩ := normalize_len hS.good hS.nonneg (fun k _ => le_of_lt (hS.sInc k)) ws
    (allAct_mem ws)
  have hks : StrictPath allAct ks ⟨B, v⟩ :=
    hp.strictPath hS.good hS.nonneg (fun i hi => ⟨hS.pos i, ne_of_gt (hS.sInc i)⟩)
  rw [← hrun] at hds
  obtain ⟨ks', -, -, hlen'⟩ := desc_exchange hS.good hS.nonneg (fun k _ => hS.sInc k) ds ks hks hds
  omega

end Len

/-! ### Firing pairwise non-adjacent descents -/

section Fire

variable {n : ℕ}

theorem budget_mut_of_zero (s : St (Fin n)) {k j : Fin n} (hjk : j ≠ k) (h : s.B j k = 0) :
    budget (s.mut k).B (s.mut k).v j = budget s.B s.v j := by
  simp only [St.mut_B, St.mut_v, budget]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x = k
  · subst hx
    rw [gmutate_apply_right, h, neg_zero, pos_zero, zero_mul, zero_mul]
  · rw [gmutate_apply, if_neg (by tauto), h, corr_zero_left, add_zero, transport_apply_of_ne _ _ hx]

theorem descPath_append {act : Fin n → Prop} : ∀ (l₁ l₂ : List (Fin n)) (s : St (Fin n)),
    DescPath act (l₁ ++ l₂) s ↔ DescPath act l₁ s ∧ DescPath act l₂ (s.run l₁)
  | [], l₂, s => by simp
  | k :: l₁, l₂, s => by
    simp only [List.cons_append, descPath_cons, St.run_cons]
    rw [descPath_append l₁ l₂ (s.mut k)]
    tauto

/-- **Pairwise non-adjacent descents form a descent path.** -/
theorem descPath_indep : ∀ (ks : List (Fin n)) (s : St (Fin n)), ks.Nodup → (∀ a ∈ ks, ∀ b ∈ ks, s.B a b = 0) →
    (∀ k ∈ ks, IsDesc s k) → DescPath allAct ks s
  | [], _, _, _, _ => trivial
  | k :: ks, s, hnd, hz, hd => by
    have hkks : k ∉ ks := (List.nodup_cons.1 hnd).1
    refine ⟨trivial, hd k (by simp), descPath_indep ks (s.mut k) (List.nodup_cons.1 hnd).2 ?_ ?_⟩
    · intro a ha b hb
      have hak : a ≠ k := fun h => hkks (h ▸ ha)
      have hbk : b ≠ k := fun h => hkks (h ▸ hb)
      rw [St.mut_B, gmutate_apply, if_neg (by tauto), hz a (by simp [ha]) b (by simp [hb]),
        hz a (by simp [ha]) k (by simp), corr_zero_left, add_zero]
    · intro j hj
      have hjk : j ≠ k := fun h => hkks (h ▸ hj)
      have := hd j (by simp [hj])
      unfold IsDesc at this ⊢
      rw [budget_mut_of_zero s hjk (hz j (by simp [hj]) k (by simp)), St.mut_v, transport_apply_of_ne _ _ hjk]
      exact this

end Fire

/-! ### Block words -/

/-- The vertices of a block word. -/
def flatB (bs : List (Fin 2 × Fin 2)) : List (Fin 16) := bs.flatMap fun b => blk16 b.1 b.2

/-- The checkpoint parameters after a block word. -/
def applyB : List (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℤ × (Fin 2 → ℤ) → Matrix (Fin 2) (Fin 2) ℤ × (Fin 2 → ℤ)
  | [], p => p
  | b :: bs, p => applyB bs (stepX b.1 b.2 p.1, stepπ b.1 p.2)

theorem length_flatB (bs : List (Fin 2 × Fin 2)) : (flatB bs).length = 4 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [flatB, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]; simp [blk16]; ring

theorem pm_abs {π : Fin 2 → ℤ} (hπ : ∀ Q, π Q = 1 ∨ π Q = -1) : ∀ Q, |π Q| = 1 := fun Q => by
  rcases hπ Q with h | h <;> simp [h]

theorem stepπ_pm {π : Fin 2 → ℤ} (hπ : ∀ Q, π Q = 1 ∨ π Q = -1) (P : Fin 2) : ∀ Q, stepπ P π Q = 1 ∨ stepπ P π Q = -1 := by
  intro Q; unfold stepπ; split_ifs
  · rcases hπ Q with h | h <;> simp [h]
  · exact hπ Q

theorem mutateSeq_flatB : ∀ (bs : List (Fin 2 × Fin 2)) (X : Matrix (Fin 2) (Fin 2) ℤ) (π : Fin 2 → ℤ),
    (∀ Q, π Q = 1 ∨ π Q = -1) → mutateSeq (flatB bs) (ck16 X π) = ck16 (applyB bs (X, π)).1 (applyB bs (X, π)).2
  | [], X, π, _ => rfl
  | b :: bs, X, π, hπ => by
    simp only [flatB, List.flatMap_cons] at *
    rw [mutateSeq, List.foldl_append, ← mutateSeq, ← mutateSeq, letter16 X (pm_abs hπ)]
    exact mutateSeq_flatB bs _ _ (stepπ_pm hπ _)

theorem det_Rm (i : Fin 2) : (Rm i).det = -1 := by
  fin_cases i <;> simp [Rm, Matrix.det_fin_two]

theorem det_stepX (P i : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℤ) : (stepX P i X).det = -X.det := by
  unfold stepX
  split_ifs
  · rw [Matrix.det_mul, det_Rm]; ring
  · rw [Matrix.det_mul, Matrix.det_transpose, det_Rm]; ring

theorem blk16_nodup (P i : Fin 2) : (blk16 P i).Nodup := by
  have h := blkL_nodup P i
  rw [blkL_eq] at h
  exact List.Nodup.of_map _ h

theorem mem_blk16 {P i : Fin 2} {k : Fin 16} (h : k ∈ blk16 P i) : ∃ s e, k = enc16 (P, i, s, e) := by
  simp only [blk16, List.mem_map] at h
  obtain ⟨⟨s, e⟩, -, rfl⟩ := h
  exact ⟨s, e, rfl⟩

/-! ### The block descent path -/

/-- The strict source `(B₀, 𝟏)`. -/
def S0 : St (Fin 16) := ⟨B0, fun _ => 1⟩

theorem run_B (ws : List (Fin 16)) : (S0.run ws).B = mutateSeq ws B0 := run_B_eq_mutateSeq _ _

theorem block_path : ∀ (L : ℕ) (ws : List (Fin 16)) (X : Matrix (Fin 2) (Fin 2) ℤ) (π : Fin 2 → ℤ),
    mutateSeq ws B0 = ck16 X π → X.det ≠ 0 → (∀ Q, π Q = 1 ∨ π Q = -1) →
    (∀ ds, DescPath allAct ds (S0.run ws) → ds.length ≤ L) →
    ∃ bs, DescPath allAct (flatB bs) (S0.run ws) ∧ NoDesc allAct ((S0.run ws).run (flatB bs)) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro ws X π hw hdet hπ hbound
  set s := S0.run ws with hs
  have hB : s.B = ck16 X π := by rw [hs, run_B, hw]
  have hker : s.B *ᵥ s.v = 0 := run_ker isStrictSource_B0 ws
  rw [hB] at hker
  have hconst := ker_blockConst X π hdet hπ s.v hker
  by_cases hno : NoDesc allAct s
  · exact ⟨[], trivial, hno⟩
  · simp only [NoDesc, not_forall, not_not] at hno
    obtain ⟨k, -, hk⟩ := hno
    set P := (dec16 k).1
    set i := (dec16 k).2.1
    -- every vertex of the block is a descent
    have hall : ∀ k' ∈ blk16 P i, IsDesc s k' := by
      intro k' hk'
      obtain ⟨s', e', rfl⟩ := mem_blk16 hk'
      have hk0 : k = enc16 (P, i, (dec16 k).2.2.1, (dec16 k).2.2.2) := (enc16_dec16 k).symm
      have hb := budget_blockConst X π hπ s.v (fun P i => s.v (enc16 (P, i, 0, 0)))
        (fun P i s e => hconst (P, i, s, e))
      unfold IsDesc at hk ⊢
      rw [hB] at hk ⊢
      rw [hk0, hb, hconst] at hk
      rw [hb, hconst]
      exact hk
    have hz : ∀ a ∈ blk16 P i, ∀ b ∈ blk16 P i, s.B a b = 0 := by
      intro a ha b hb
      obtain ⟨s1, e1, rfl⟩ := mem_blk16 ha
      obtain ⟨s2, e2, rfl⟩ := mem_blk16 hb
      rw [hB, ck16_enc]; simp [mm]
    have hblk : DescPath allAct (blk16 P i) s := descPath_indep _ s (blk16_nodup P i) hz hall
    have hlen4 : 4 ≤ L := by
      have := hbound _ hblk
      simpa [blk16] using this
    have hw' : mutateSeq (ws ++ blk16 P i) B0 = ck16 (stepX P i X) (stepπ P π) := by
      rw [mutateSeq, List.foldl_append, ← mutateSeq, ← mutateSeq, hw, letter16 X (pm_abs hπ)]
    have hbound' : ∀ ds, DescPath allAct ds (S0.run (ws ++ blk16 P i)) → ds.length ≤ L - 4 := by
      intro ds hds
      rw [St.run_append] at hds
      have := hbound (blk16 P i ++ ds) ((descPath_append _ _ _).2 ⟨hblk, hds⟩)
      simp [blk16] at this
      omega
    obtain ⟨bs, hbs, hno'⟩ := ih (L - 4) (by omega) (ws ++ blk16 P i) _ _ hw'
      (by rw [det_stepX]; exact neg_ne_zero.2 hdet) (stepπ_pm hπ P) hbound'
    refine ⟨(P, i) :: bs, ?_, ?_⟩
    · show DescPath allAct (blk16 P i ++ flatB bs) s
      rw [descPath_append]
      refine ⟨hblk, ?_⟩
      rw [hs, ← St.run_append]
      exact hbs
    · show NoDesc allAct (s.run (blk16 P i ++ flatB bs))
      have e : s.run (blk16 P i ++ flatB bs) = (S0.run (ws ++ blk16 P i)).run (flatB bs) := by
        rw [hs, St.run_append, St.run_append]
      rw [e]
      exact hno'

/-- **A word reaching a checkpoint gives a block word of at most a quarter of its length, ending at `4I`.** -/
theorem shortest_block (ws : List (Fin 16)) (X : Matrix (Fin 2) (Fin 2) ℤ) (π : Fin 2 → ℤ)
    (hw : mutateSeq ws B0 = ck16 X π) (hdet : X.det ≠ 0) (hπ : ∀ Q, π Q = 1 ∨ π Q = -1) :
    ∃ bs, 4 * bs.length ≤ ws.length ∧ (applyB bs (X, π)).1 = X0 := by
  obtain ⟨bs, hbs, hno⟩ := block_path ws.length ws X π hw hdet hπ
    (fun ds hds => desc_len isStrictSource_B0 ws ds hds)
  refine ⟨bs, ?_, ?_⟩
  · rw [← length_flatB]; exact desc_len isStrictSource_B0 ws _ hbs
  · obtain ⟨L, -, h2, -, -⟩ := descent_theorem isStrictSource_B0 ws
    have hend := (h2 _ hbs hno).2
    have hmat := congrArg St.B hend
    rw [run_B_eq_mutateSeq, run_B_eq_mutateSeq] at hmat
    change mutateSeq (flatB bs) (mutateSeq ws B0) = B0 at hmat
    rw [hw, mutateSeq_flatB bs X π hπ] at hmat
    ext a b
    have := congrFun (congrFun hmat (enc16 (0, a, 0, 0))) (enc16 (1, b, 0, 0))
    simpa [B0, mm] using this

end SignCoherence

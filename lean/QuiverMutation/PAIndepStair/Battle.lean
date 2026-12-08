import QuiverMutation.PAIndepStair.Greedy

/-!
# Battles of the Stair26 word process

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md` §2; agent MIRA2S. The word process `nextW` on canonical
states. A word `W` is a *canonical state* if `0 :: W` is a zero-led canonical word (`Canon W`).

* `canon_next_pos`, `canon_next_zero`: canonical states stay canonical (positive cut / restart);
* `battle_terminates`: from a canonical state the process reaches an all-zero word (well-foundedness of
  `ε₀`; Kapila hexagonmath.org 2611.00281v1 §4.3, Mira-Cult `PROOF.md` §3 "each battle is externally finite");
* `battle_long`: **comparison principle** (our analogue of Kapila, Theorem 6.14, for a process whose size
  grows by exactly one per step): a strictly decreasing sequence of canonical words with positive last digits,
  starting below `0 :: W₀`, whose `(j+1)`-th word costs at most `cost W₀ + j + 2`, cannot outlast the battle.
-/

namespace PAIndepStair

open PAIndep PAIndep.CNF

/-- Canonical states: `0 :: W` is a zero-led canonical word. -/
def Canon (W : Word) : Prop := ∃ α, NF α ∧ sz α = 0 :: W

/-- Words with a positive last digit. -/
def EndsPos (V : Word) : Prop := ∃ P x, V = P ++ [x] ∧ 0 < x

theorem replicate_zero_lt : ∀ (z : ℕ) (V : Word), (∃ x ∈ V, 0 < x) → List.replicate z 0 < V
  | _, [], h => by simp at h
  | 0, v :: V, _ => List.nil_lt_cons _ _
  | z + 1, v :: V, h => by
      rw [List.replicate_succ, List.cons_lt_cons_iff]
      rcases Nat.eq_zero_or_pos v with rfl | hv
      · refine .inr ⟨rfl, replicate_zero_lt z V ?_⟩
        obtain ⟨x, hx, hx0⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact ⟨x, hx, hx0⟩
      · exact .inl hv

theorem EndsPos.exists_pos {V : Word} (h : EndsPos V) : ∃ x ∈ V, 0 < x := by
  obtain ⟨P, x, rfl, hx⟩ := h
  exact ⟨x, by simp, hx⟩

theorem lex_prefix_cases : ∀ {Y V : Word}, Y < V → (∀ X, Y ++ X < V) ∨ ∃ V', V = Y ++ V' ∧ V' ≠ []
  | [], [], h => absurd h (List.lt_irrefl _)
  | [], v :: V, _ => .inr ⟨v :: V, rfl, by simp⟩
  | y :: Y, [], h => absurd h (List.not_lt_nil _)
  | y :: Y, v :: V, h => by
      rw [List.cons_lt_cons_iff] at h
      rcases h with h | ⟨rfl, h⟩
      · exact .inl fun X => List.Lex.rel h
      · rcases lex_prefix_cases h with h' | ⟨V', rfl, hV'⟩
        · exact .inl fun X => List.Lex.cons (h' X)
        · exact .inr ⟨V', rfl, hV'⟩

/-- A word with a positive last digit that is not above `Y ++ 0^z` is not above `Y`. -/
theorem not_lt_of_endsPos {V Y : Word} {z : ℕ} (hV : EndsPos V) (h : ¬ Y ++ List.replicate z 0 < V) :
    ¬ Y < V := by
  intro hY
  rcases lex_prefix_cases hY with h1 | ⟨V', rfl, hV'⟩
  · exact h (h1 _)
  · apply h
    refine List.append_left_lt (replicate_zero_lt z V' ?_)
    obtain ⟨P, x, hPx, hx⟩ := hV
    rcases List.eq_nil_or_concat V' with h0 | ⟨Q, y, hQ⟩
    · exact absurd h0 hV'
    · simp only [List.concat_eq_append] at hQ
      rw [hQ, ← List.append_assoc] at hPx
      have := (List.append_inj' hPx rfl).2
      simp only [List.cons.injEq, and_true] at this
      exact ⟨y, by rw [hQ]; simp, this ▸ hx⟩

theorem lt_of_lt_of_not_lt {a b c : Word} (h1 : a < b) (h2 : ¬ c < b) : a < c := by
  by_contra h3
  rcases (List.le_iff_lt_or_eq).1 h3 with h4 | rfl
  · exact h2 (List.lt_trans h4 h1)
  · exact h2 h1

/-! ### One step -/

theorem nextW_of_pos {W : Word} (h : allZero W = false) :
    nextW W = cutCore (decompRev W.reverse).2.2.reverse (decompRev W.reverse).2.1
      (decompRev W.reverse).1 := by
  simp [nextW, h]

/-- **A positive cut** keeps canonical states canonical, raises the cost by one, and is the greedy
predecessor of the stripped state `Y` (`0 :: W = Y ++ 0^z`, `Y` with a positive last digit). -/
theorem canon_next_pos {W : Word} (hW : Canon W) (h : allZero W = false) :
    Canon (nextW W) ∧ cost (nextW W) = cost W + 1 ∧ 0 :: nextW W < 0 :: W ∧
    ∃ Y z, 0 :: W = Y ++ List.replicate z 0 ∧ EndsPos Y ∧
      ∀ δ, NF δ → sz δ < Y → cost (sz δ) ≤ cost W + 2 → ¬ 0 :: nextW W < sz δ := by
  obtain ⟨α, hα, hαW⟩ := hW
  obtain ⟨hc, hdec⟩ := decomp_of_not_allZero h
  set z := (decompRev W.reverse).1
  set c := (decompRev W.reverse).2.1
  set U := (decompRev W.reverse).2.2.reverse
  have hcost := cost_nextW W
  rw [h] at hcost
  simp only [Bool.false_eq_true, ↓reduceIte] at hcost
  have hsz : sz α = ((0 :: U) ++ [c]) ++ List.replicate z 0 := by rw [hαW, hdec]; simp
  obtain ⟨lam, hlam, hlamq⟩ := prefix_closed' hα hsz
  obtain ⟨⟨γ, hγ, hγq⟩, hlt, hgr⟩ := greedy hlam hlamq.symm hc (z + 1)
  have hnext : 0 :: nextW W = (0 :: U) ++ (c - 1) :: clip (cyc (blockB (0 :: U) c)) 0 (z + 1 + 1) := by
    rw [nextW_of_pos h, blockB_zero_cons U hc]
    simp only [cutCore, List.append_assoc, List.singleton_append, List.cons_append]
    rfl
  refine ⟨⟨γ, hγ, by rw [hγq, hnext]⟩, hcost, ?_, (0 :: U) ++ [c], z, by rw [← hαW, hsz], ⟨0 :: U, c, rfl, hc⟩,
    ?_⟩
  · rw [hnext, ← hαW, hsz]
    have h1 : (0 :: U) ++ (c - 1) :: clip (cyc (blockB (0 :: U) c)) 0 (z + 1 + 1) < (0 :: U) ++ [c] := by
      rw [hlamq]; exact hlt
    exact lt_of_lt_of_not_lt h1 (List.prefix_append _ _).le
  · intro δ hδ hδlt hδc
    rw [hnext]
    refine hgr δ hδ (by rw [← hlamq]; exact hδlt) ?_
    rw [← hlamq]
    have := congrArg cost hdec
    simp only [cost_append, cost_cons, cost_nil, cost_replicate_zero] at this hδc ⊢
    omega

theorem sz_tau : ∀ k, sz (E0.tau k).1 = List.range k
  | 0 => rfl
  | k + 1 => by
      show sz (term (E0.tau k).1 0 zero) = _
      rw [sz_term, sz_tau k, List.range_succ_eq_map]
      simp [lift]

theorem zero_cons_spre_succ (k : ℕ) : 0 :: spre (fun i => i + 1) 0 k = List.range (k + 1) := by
  rw [spre_eq_map, List.range_succ_eq_map]
  simp

/-- The staircase is a canonical state. -/
theorem canon_stair {r : ℕ} (hr : 0 < r) : Canon (stair r) := by
  obtain ⟨k, d, hk, hd⟩ := clip_struct (fun i => i + 1) r 0 hr
  have hw : 0 :: stair r = List.range (k + 1) ++ [d] := by
    rw [stair, hk, ← zero_cons_spre_succ]; simp
  have hτ : sz (E0.tau (k + 2)).1 = List.range (k + 1) ++ [k + 1] := by
    rw [sz_tau]; exact List.range_succ (n := k + 1)
  simp only [Nat.zero_add] at hd
  rcases Nat.lt_or_eq_of_le hd with hd | rfl
  · obtain ⟨β, hβ, hβq⟩ := lower_closed (E0.tau (k + 2)).2 hτ hd
    exact ⟨β, hβ, by rw [hβq, hw]⟩
  · exact ⟨_, (E0.tau (k + 2)).2, by rw [hτ, hw]⟩

/-- **A restart** yields a canonical state. -/
theorem canon_next_zero {W : Word} (h : allZero W = true) : Canon (nextW W) := by
  simp only [nextW, h, ↓reduceIte]
  exact canon_stair (by omega)

/-- Canonical states stay canonical. -/
theorem canon_next {W : Word} (hW : Canon W) : Canon (nextW W) := by
  cases h : allZero W
  · exact (canon_next_pos hW h).1
  · exact canon_next_zero h

theorem canon_iterate {W : Word} (hW : Canon W) : ∀ k, Canon (nextW^[k] W)
  | 0 => hW
  | k + 1 => by rw [Function.iterate_succ_apply']; exact canon_next (canon_iterate hW k)

theorem canon_zero : Canon [0] := ⟨term zero 1 zero, .cons .nil .nil trivial, by simp [sz_term]⟩

/-! ### Termination -/

/-- **Every battle ends**: from a canonical state, the process reaches an all-zero word. -/
theorem battle_terminates {W : Word} (hW : Canon W) : ∃ k, allZero (nextW^[k] W) = true := by
  obtain ⟨α, hα, hαW⟩ := hW
  suffices H : ∀ a : E0, ∀ W, sz a.1 = 0 :: W → ∃ k, allZero (nextW^[k] W) = true from
    H ⟨α, hα⟩ W hαW
  intro a
  induction a using E0.wf.induction with
  | _ a ih =>
    intro W hW
    cases h : allZero W
    · obtain ⟨⟨β, hβ, hβq⟩, -, hlt, -⟩ := canon_next_pos ⟨a.1, a.2, hW⟩ h
      have hβa : (⟨β, hβ⟩ : E0) < a := lt_of_sz_lt hβ a.2 (by rw [hβq, hW]; exact hlt)
      obtain ⟨k, hk⟩ := ih _ hβa (nextW W) hβq
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
    · exact ⟨0, h⟩

/-! ### The comparison principle -/

/-- **No descent outlasts the battle** (our analogue of Kapila, Theorem 6.14, with limit words): let
`V 0 > V 1 > … > V L` be canonical words with positive last digits, `V 0 ≤ 0 :: W₀`, and
`cost (V (j+1)) ≤ cost W₀ + j + 2`. Then the first `L+1` states of the battle from `W₀` are positive. -/
theorem battle_long {W₀ : Word} (h₀ : Canon W₀) (V : ℕ → Word) (L : ℕ)
    (hV : ∀ j ≤ L, ∃ δ, NF δ ∧ sz δ = V j) (hpos : ∀ j ≤ L, EndsPos (V j))
    (hdec : ∀ j < L, V (j + 1) < V j) (hstart : ¬ 0 :: W₀ < V 0)
    (hcost : ∀ j < L, cost (V (j + 1)) ≤ cost W₀ + j + 2) :
    ∀ j ≤ L, allZero (nextW^[j] W₀) = false ∧ ¬ 0 :: nextW^[j] W₀ < V j ∧
      cost (nextW^[j] W₀) = cost W₀ + j := by
  have hz : ∀ (W : Word) (j : ℕ), j ≤ L → ¬ 0 :: W < V j → allZero W = false := by
    intro W j hj h
    cases hZ : allZero W
    · rfl
    · exfalso; apply h
      have : 0 :: W = List.replicate (W.length + 1) 0 := by
        rw [List.replicate_succ]
        congr 1
        exact List.eq_replicate_iff.2 ⟨rfl, (allZero_iff W).1 hZ⟩
      rw [this]
      exact replicate_zero_lt _ _ (hpos j hj).exists_pos
  intro j
  induction j with
  | zero => intro hj; exact ⟨hz W₀ 0 hj hstart, hstart, rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨hzj, hlej, hcj⟩ := ih (by omega)
    obtain ⟨-, hc1, -, Y, z, hYz, hYpos, hgr⟩ := canon_next_pos (canon_iterate h₀ j) hzj
    have hle : ¬ Y < V j := not_lt_of_endsPos (hpos j (by omega)) (by rw [← hYz]; exact hlej)
    have hlt : V (j + 1) < Y := lt_of_lt_of_not_lt (hdec j (by omega)) hle
    obtain ⟨δ, hδ, hδq⟩ := hV (j + 1) hj
    have hnot : ¬ 0 :: nextW^[j + 1] W₀ < V (j + 1) := by
      rw [Function.iterate_succ_apply', ← hδq]
      exact hgr δ hδ (by rw [hδq]; exact hlt) (by rw [hδq, hcj]; have := hcost j (by omega); omega)
    exact ⟨hz _ (j + 1) hj hnot, hnot, by rw [Function.iterate_succ_apply', hc1, hcj]; ring⟩

end PAIndepStair

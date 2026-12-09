import QuiverMutation.PAIndepStair.StairCut

/-!
# Stair26: restart, blank start, and the cut law

Agent MIRA2S2 (skeleton: Mira-Cult/math `PROOF.md` §1–2, "Authentic restart, and the only marked cluster";
own proofs).

* `restart`: from `settled 0^ζ` (`ζ ≥ 1`) to `settled (stair (ζ+2))` with exactly two beeps: the collector
  turns the `ζ+1` glyphs `U` and the guard into coupons, the marked cluster (rows 11,2,22,10,11,2) plants a
  seed `U`, and the terminal FIFO (`termBlocks`) writes the staircase;
* `blank_law`: from the blank tape (`Turing.TM0.init []`) to `settled [0]` with exactly two beeps;
* `cut_law`: for every smooth nonempty word, `settled W` reaches `settled (nextW W)` with `2` beeps if `W` is
  all zeros and none otherwise.
-/

namespace PAIndepStair

open Turing

theorem gsw_zero_rep (ζ : ℕ) : gsw (0 :: List.replicate ζ 0) = List.replicate (ζ + 1) .U := by
  rw [← List.replicate_succ, gsw_rep_zero]

theorem gsw_zero_stair (ζ : ℕ) :
    gsw (0 :: stair (ζ + 2)) = [.U] ++ blk 1 ++ gsw (clip (fun i => i + 1) 1 ζ) := by
  rw [gsw_cons, stair, show ζ + 2 = (ζ + 1) + 1 by omega, clip_succ, if_pos (by omega), gsw_cons]
  simp [blk]

theorem app_O_comm (k : ℕ) (L : LB) :
    app (encL (List.replicate k .O)) ((L.cons 0).cons 1) = ((app (encL (List.replicate k .O)) L).cons 0).cons 1 := by
  have h := congrArg (fun l => app (encL l) L) (cons_rep Gl.O k)
  simp only [encL_append, encL_cons, encL_nil, app_append, app_cons, app_nil, Gl.t_O, Gl.v_O] at h
  exact h.symm

/-- **Restart.** -/
theorem restart (ζ : ℕ) : Go (settled (List.replicate ζ 0)) (settled (stair (ζ + 2))) 2 := by
  unfold settled
  rw [gsw_zero_rep, List.reverse_replicate]
  tnorm
  stp; stp; stp; stp; stp; stp; stp; stp; stp; stp
  refine (collect (ζ + 1) _ _).trans0 ?_
  stp
  show Go _ _ (1 + 1)
  refine go1b ?_
  nrm
  stp; stp; stp
  show Go _ _ (0 + 1)
  refine go1b ?_
  nrm
  have h1 := termU2 [] [] (List.replicate ζ .O) (by simp)
  have h2 := termBlocks ζ 1 [.U]
  have h3 := finish ([.U] ++ blk 1 ++ gsw (clip (fun i => i + 1) 1 ζ))
  refine Go.mono ?_ ?_ (h1.trans0 (h2.trans0 h3))
  · unfold S2
    rw [encL_rep_cons ζ Gl.O]
    tnorm
    rw [app_O_comm]
    simp only [bl_cons]
  · rw [gsw_zero_stair]

/-- **Blank start**: the blank tape reaches `settled [0]` with two beeps. -/
theorem blank_law : Go (Turing.TM0.init []) (settled [0]) 2 := by
  show Go (C 0 bl bl) _ _
  stp; stp; stp; stp; stp; stp; stp; stp; stp; stp; stp
  show Go _ _ (1 + 1)
  refine go1b ?_
  nrm
  stp; stp; stp
  show Go _ _ (0 + 1)
  refine go1b ?_
  nrm
  have h1 := termU1 [] [] (by simp)
  have h2 := extRun [.U] (by simp [Tru]) [.U]
  have h3 := finish [.U, .U]
  refine Go.mono ?_ ?_ (h1.trans0 (h2.trans0 h3))
  · unfold S2; tnorm; simp only [bl_cons]
  · simp [settled, blk, gsw]

/-- **The cut law** (Mira-Cult/math `PROOF.md` §1; own proof). -/
theorem cut_law (W : Word) (hs : Smooth W) :
    Go (settled W) (settled (nextW W)) (if allZero W then 2 else 0) := by
  by_cases hz : allZero W = true
  · rw [if_pos hz]
    have hW : W = List.replicate W.length 0 :=
      List.eq_replicate_iff.2 ⟨rfl, fun x hx => (allZero_iff W).1 hz x hx⟩
    have hn : nextW W = stair (W.length + 2) := by unfold nextW; rw [if_pos hz]
    rw [hn]
    have := restart W.length
    rwa [← hW] at this
  · have hz' : allZero W = false := by simpa using hz
    rw [if_neg hz]
    obtain ⟨hc, hW⟩ := decomp_of_not_allZero hz'
    have hn : nextW W = cutCore (decompRev W.reverse).2.2.reverse (decompRev W.reverse).2.1
        (decompRev W.reverse).1 := by unfold nextW; rw [if_neg hz]
    rw [hn]
    generalize (decompRev W.reverse).2.2.reverse = U at hW ⊢
    generalize (decompRev W.reverse).1 = z at hW ⊢
    generalize hcd : (decompRev W.reverse).2.1 = c at hc hW ⊢
    obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
    rw [hW] at hs ⊢
    exact cut_pos' U e z hs

end PAIndepStair

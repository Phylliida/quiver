import QuiverMutation.PAIndepStair.StairCmp

/-!
# Stair26: the positive cut law

Agent MIRA2S2. **Cut law, positive case** (Mira-Cult/math `PROOF.md` §1–2, own proof): for a smooth word
`W = U c 0^z` with `c > 0`, the machine goes from `settled W` to `settled (nextW W)` without a beep.

The word side: `U = U₀ ++ H` where `H` is the maximal suffix of digits `≥ c` (so `blockB U c = H ++ [c-1]`),
and by smoothness the digit before `H` (the implicit leading `0` if `U₀ = []`) is exactly `c - 1`.
-/

namespace PAIndepStair

open Turing

/-- Split off the maximal suffix of digits `≥ c`. -/
theorem split_high (c : ℕ) (hc : 0 < c) (U : Word) :
    ∃ U₀ H : Word, U = U₀ ++ H ∧ (∀ u ∈ H, c ≤ u) ∧ (0 :: U₀).getLast (by simp) < c ∧
      blockB U c = H ++ [c - 1] := by
  induction U using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, by simp, by simpa using hc, by simp [blockB]⟩
  | append_singleton V x ih =>
    obtain ⟨V₀, H, hV, hH, hlast, hB⟩ := ih
    by_cases hx : c ≤ x
    · refine ⟨V₀, H ++ [x], by rw [hV, List.append_assoc], ?_, hlast, ?_⟩
      · intro u hu
        rcases List.mem_append.1 hu with h | h
        · exact hH u h
        · rw [List.mem_singleton.1 h]; exact hx
      · unfold blockB at hB ⊢
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.takeWhile_cons,
          if_pos (by simpa using hx), List.reverse_cons]
        have := congrArg (fun l => l.take (l.length - 1)) hB
        simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at this
        rw [List.take_left' rfl, List.take_left' rfl] at this
        rw [this]
    · refine ⟨V ++ [x], [], by simp, by simp, ?_, ?_⟩
      · simp only [← List.cons_append, List.getLast_append_singleton]; omega
      · unfold blockB
        rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.takeWhile_cons,
          if_neg (by simpa using hx)]
        simp

/-- Smoothness bounds a digit by its predecessor plus one. -/
theorem smooth_step : ∀ (p : ℕ) (A B : Word) (y : ℕ), SmoothFrom p (A ++ y :: B) →
    y ≤ (p :: A).getLast (by simp) + 1
  | p, [], B, y, h => by simpa [SmoothFrom] using h.1
  | p, a :: A, B, y, h => by
      rw [List.getLast_cons (by simp)]
      exact smooth_step a A B y h.2

theorem win_self (B : Word) : win B 0 B.length = B := by
  apply List.ext_getElem (by simp [win])
  intro i h1 h2
  simp only [win, List.getElem_map, List.getElem_range, Nat.zero_add, cyc]
  rw [Nat.mod_eq_of_lt h2, List.getD_eq_getElem _ _ h2]

theorem clip_shift (f g : ℕ → ℕ) : ∀ (r i j : ℕ), (∀ k, f (i + k) = g (j + k)) → clip f i r = clip g j r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro i j hfg
    cases r with
    | zero => rw [clip_zero, clip_zero]
    | succ r =>
      have h0 : f i = g j := by simpa using hfg 0
      rw [clip_succ, clip_succ, h0]
      split_ifs
      · rw [ih (r - g j) (by omega) (i + 1) (j + 1) (fun k => by
          rw [show i + 1 + k = i + (k + 1) by omega, show j + 1 + k = j + (k + 1) by omega, hfg])]
      · rfl

/-- Determinism: a run that leaves `c` passes through its successor. -/
theorem Go.next {c c' : Turing.TM0.Cfg ℕ ℕ} {m : ℕ} (h : Go c c' m) (hne : c' ≠ c) (hmk : markAt c = 0) :
    Go (tstep c) c' m := by
  obtain ⟨n, hn, hm⟩ := h
  cases n with
  | zero => exact absurd hn.symm hne
  | succ n =>
    refine ⟨n, by rw [← hn, run_succ], ?_⟩
    rw [marks, hmk, Nat.zero_add] at hm
    exact hm

theorem tstep_Sx_U (A L : List Gl) : tstep (Sx A (.U :: L)) = S2 A L := by
  rw [Sx_cons, Gl.t_U, Gl.v_U, tstep_C 5 _ 1 _ (by decide) (by decide)]
  simp [nxt, tb, S2]

theorem app_encL_G (L : List Gl) : app (encL (L ++ [.G])) bl = app (encL L) bl := by
  rw [encL_append, app_append]; simp [bl_cons]

/-- **Positive cut law** for `W = U (e+1) 0^z`. -/
theorem cut_pos' (U : Word) (e z : ℕ) (hs : Smooth (U ++ [e + 1] ++ List.replicate z 0)) :
    Go (settled (U ++ [e + 1] ++ List.replicate z 0)) (settled (cutCore U (e + 1) z)) 0 := by
  obtain ⟨U₀, H, hU, hH, hlast, hB⟩ := split_high (e + 1) (by omega) U
  simp only [Nat.add_sub_cancel] at hB
  -- the digit before `H` is `e`
  have hx : (0 :: U₀).getLast (by simp) = e := by
    have hstep := smooth_step 0 U₀ ((H ++ [e + 1]).tail ++ List.replicate z 0)
      ((H ++ [e + 1]).head (by simp))
      (by
        have : U ++ [e + 1] ++ List.replicate z 0 =
            U₀ ++ (H ++ [e + 1]).head (by simp) :: ((H ++ [e + 1]).tail ++ List.replicate z 0) := by
          rw [← List.cons_append, List.cons_head_tail, hU]; simp
        rw [← this]; exact hs)
    have hy : e + 1 ≤ (H ++ [e + 1]).head (by simp) := by
      cases H with
      | nil => simp
      | cons h H => exact hH h (by simp)
    omega
  set P := (0 :: U₀).dropLast with hP
  have hPU : 0 :: U = P ++ [e] ++ H := by
    rw [hU, ← List.cons_append, ← hx, hP, List.dropLast_append_getLast]
  -- the run
  have h1 := opening U e z
  obtain ⟨L, hL, h2⟩ := comparator e z P H hH 0 0 .O (Or.inr rfl) (List.replicate (z + 1) .O) [e]
    (by simp [blk, List.replicate_succ])
  set B := H ++ [e] with hBdef
  have hBne : B ≠ [] := by simp [hBdef]
  have h3 := posBlocks B hBne (z + 2) 0 (gsw (P ++ [e]))
  rw [win_self, Nat.zero_add,
    clip_shift (cyc B) (cyc B) (z + 2) B.length 0 (fun k => by
      rw [Nat.zero_add, Nat.add_comm B.length k, cyc_add_len])] at h3
  have h4 := finish (gsw (P ++ [e]) ++ gsw B ++ gsw (clip (cyc B) 0 (z + 2)))
  have hfin : C 0 bl (((app (encR (gsw (P ++ [e]) ++ gsw B ++ gsw (clip (cyc B) 0 (z + 2))).reverse)
      bl).cons 0).cons 0) = settled (cutCore U (e + 1) z) := by
    unfold settled cutCore
    simp only [Nat.add_sub_cancel]
    rw [hB]
    rw [show 0 :: (U ++ [e] ++ clip (cyc B) 0 (z + 2)) = (0 :: U) ++ [e] ++ clip (cyc B) 0 (z + 2) by simp,
      hPU, hBdef]
    simp [List.append_assoc]
  have h34 := (h3.trans0 h4).of_eq hfin
  have hstart : Sx (gsw (P ++ [e])) (gsw B ++ List.replicate (z + 2) .O ++ [.G]) =
      Sx (gsw (P ++ [e])) (.U :: (L ++ [.G])) := by
    rw [← List.cons_append, hL]
  rw [hstart] at h34
  have h5 := Go.next h34 (by simp [settled, Sx_cons]) (by simp [Sx_cons, markAt])
  rw [tstep_Sx_U] at h5
  have h5' : Go (S2 (gsw (P ++ [e])) L) (settled (cutCore U (e + 1) z)) 0 := by
    unfold S2 at h5 ⊢; rwa [app_encL_G] at h5
  have h12 : Go (settled (U ++ [e + 1] ++ List.replicate z 0)) (S2 (gsw (P ++ [e])) L) 0 := by
    refine h1.trans0 (Go.mono ?_ rfl h2)
    simp only [Cmp]
    rw [hPU]
    simp
  exact h12.trans0 h5'

end PAIndepStair

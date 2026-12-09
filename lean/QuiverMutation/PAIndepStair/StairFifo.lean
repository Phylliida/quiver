import QuiverMutation.PAIndepStair.StairCopy

/-!
# Stair26: the two FIFO copy regimes, block by block

Agent MIRA2S2. Iterating the copy loop of `StairCopy.lean`:

* `extRun`: with no coupon left the source runs through the window without publishing, then settles;
* `copyRun`, `posBlocks`: the positive regime (identity FIFO, one coupon per glyph). With the window
  `gsw (B_j … B_{j+|B|-1})` (digits of the periodic stream `cyc B`) and `r` coupons, the final chronological
  string is the window followed by `gsw (clip (cyc B) (j+|B|) r)`;
* `termXRun`, `termBlocks`: the terminal regime after a restart (frontier `G`; a source `U` publishes `U X`,
  a source `X` publishes `X`). From the window `blk k` with `r` coupons the final string is `blk k` followed
  by `gsw (clip (· + 1) k r)` (the staircase).
-/

namespace PAIndepStair

open Turing

theorem Sx_congr {A A' L L' : List Gl} (hA : A = A') (hL : L = L') : Sx A L = Sx A' L' := by
  rw [hA, hL]

theorem Go.mono {c c₁ c₂ c' : Turing.TM0.Cfg ℕ ℕ} {m : ℕ} (h₁ : c = c₁) (h₂ : c₂ = c') (h : Go c₁ c₂ m) :
    Go c c' m := h₁ ▸ h₂ ▸ h

theorem tru_append {l₁ l₂ : List Gl} (h₁ : ∀ g ∈ l₁, Tru g) (h₂ : ∀ g ∈ l₂, Tru g) :
    ∀ g ∈ l₁ ++ l₂, Tru g := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem tru_repX (k : ℕ) : ∀ g ∈ List.replicate k Gl.X, Tru g := by
  intro g hg; rw [List.eq_of_mem_replicate hg]; exact Or.inl rfl

theorem tru_blk (d : ℕ) : ∀ g ∈ blk d, Tru g := by
  intro g hg
  rcases List.mem_cons.1 hg with h | h
  · exact Or.inr h
  · exact tru_repX d g h

theorem tru_gsw (W : Word) : ∀ g ∈ gsw W, Tru g := by
  induction W with
  | nil => simp
  | cons w W ih => rw [gsw_cons]; exact tru_append (tru_blk w) ih

/-- Exterior regime: no coupon left. -/
theorem extRun (W : List Gl) (hW : ∀ g ∈ W, Tru g) :
    ∀ A, Go (Sx A (W ++ [.G])) (Sx (A ++ W) [.G]) 0 := by
  induction W with
  | nil => intro A; simpa using Go.refl _
  | cons g W ih =>
    intro A
    have ih' := ih (fun x hx => hW x (List.mem_cons_of_mem _ hx))
    have h1 : Go (Sx A (g :: (W ++ [.G]))) (Sx (A ++ [g]) (W ++ [.G])) 0 := by
      rcases hW g (by simp) with rfl | rfl
      · exact extX A W (fun x hx => hW x (List.mem_cons_of_mem _ hx))
      · exact toS2 _ _ (extU2 A W (fun x hx => hW x (List.mem_cons_of_mem _ hx)))
    exact h1.trans0 ((ih' (A ++ [g])).of_eq (by simp))

/-- Positive regime: copy the list `l` glyph by glyph into `|l|` of the `r` coupons. -/
theorem copyRun (l : List Gl) (hl : ∀ g ∈ l, Tru g) : ∀ (A W : List Gl) (r : ℕ), (∀ g ∈ W, Tru g) →
    l.length ≤ r →
    Go (Sx A (l ++ W ++ List.replicate r .O ++ [.G]))
      (Sx (A ++ l) (W ++ l ++ List.replicate (r - l.length) .O ++ [.G])) 0 := by
  induction l with
  | nil => intro A W r _ _; simpa using Go.refl _
  | cons g l ih =>
    intro A W r hW hr
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    have hl' : ∀ x ∈ l, Tru x := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hQ : ∀ x ∈ l ++ W, Tru x := tru_append hl' hW
    have h1 : Go (Sx A (g :: ((l ++ W) ++ .O :: (List.replicate r .O ++ [.G]))))
        (Sx (A ++ [g]) ((l ++ W) ++ g :: (List.replicate r .O ++ [.G]))) 0 := by
      rcases hl g (by simp) with rfl | rfl
      · exact copyX A (l ++ W) _ hQ
      · exact copyU A (l ++ W) _ hQ
    have h2 := ih hl' (A ++ [g]) (W ++ [g]) r (tru_append hW (by simpa using hl g (by simp)))
      (by simp at hr; omega)
    refine Go.mono (Sx_congr rfl ?_) ?_ (h1.trans0 (Go.mono (Sx_congr rfl ?_) rfl h2))
    · simp [List.replicate_succ]
    · apply Sx_congr (by simp)
      simp [Nat.add_sub_add_right]
    · simp

/-- Terminal regime: a run of source `X`'s, each publishing one `X`. -/
theorem termXRun (j : ℕ) : ∀ (A W : List Gl) (r : ℕ), (∀ g ∈ W, Tru g) → j ≤ r →
    Go (Sx A (List.replicate j .X ++ W ++ .G :: List.replicate r .O))
      (Sx (A ++ List.replicate j .X) (W ++ List.replicate j .X ++ .G :: List.replicate (r - j) .O)) 0 := by
  induction j with
  | zero => intro A W r _ _; simpa using Go.refl _
  | succ j ih =>
    intro A W r hW hr
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hQ : ∀ x ∈ List.replicate j Gl.X ++ W, Tru x := tru_append (tru_repX j) hW
    have h1 := termX A (List.replicate j .X ++ W) (List.replicate r .O) hQ
    have h2 := ih (A ++ [.X]) (W ++ [.X]) r (tru_append hW (by simp [Tru])) (by omega)
    refine Go.mono (Sx_congr rfl ?_) ?_ (h1.trans0 (Go.mono (Sx_congr rfl ?_) rfl h2))
    · simp [List.replicate_succ]
    · apply Sx_congr (by simp [List.replicate_succ])
      simp [List.replicate_succ, Nat.add_sub_add_right]
    · simp

/-! ### The positive regime, block by block -/

/-- The window of `n` digits of the periodic stream `cyc B` starting at index `j`. -/
def win (B : Word) (j n : ℕ) : Word := (List.range n).map (fun i => cyc B (j + i))

theorem win_succ_cons (B : Word) (j n : ℕ) : win B j (n + 1) = cyc B j :: win B (j + 1) n := by
  simp only [win, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.add_assoc, Nat.add_comm 1 i]

theorem win_succ_snoc (B : Word) (j n : ℕ) : win B j (n + 1) = win B j n ++ [cyc B (j + n)] := by
  simp [win, List.range_succ]

theorem cyc_add_len (B : Word) (j : ℕ) : cyc B (j + B.length) = cyc B j := by
  simp [cyc, Nat.add_mod_right]

theorem gsw_blk (d : ℕ) : gsw [d] = blk d := by simp

/-- **Positive regime.** -/
theorem posBlocks (B : Word) (hB : B ≠ []) : ∀ (r j : ℕ) (A : List Gl),
    Go (Sx A (gsw (win B j B.length) ++ List.replicate r .O ++ [.G]))
      (Sx (A ++ gsw (win B j B.length) ++ gsw (clip (cyc B) (j + B.length) r)) [.G]) 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro j A
    obtain ⟨n, hn⟩ : ∃ n, B.length = n + 1 := ⟨B.length - 1, by
      have := List.length_pos_iff.2 hB; omega⟩
    set d := cyc B j with hd
    have hper : cyc B (j + (n + 1)) = d := by rw [← hn, cyc_add_len]
    have hwin : gsw (win B j B.length) = blk d ++ gsw (win B (j + 1) n) := by
      rw [hn, win_succ_cons, gsw_cons]
    have hwin' : gsw (win B (j + 1) B.length) = gsw (win B (j + 1) n) ++ blk d := by
      rw [hn, win_succ_snoc, gsw_append, gsw_blk, show j + 1 + n = j + (n + 1) by omega, hper]
    have htW : ∀ g ∈ gsw (win B (j + 1) n), Tru g := tru_gsw _
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · -- no coupon: exterior run
      have := extRun (gsw (win B j B.length)) (tru_gsw _) A
      refine Go.mono (Sx_congr rfl (by simp)) (Sx_congr ?_ rfl) this
      simp [clip_zero]
    · by_cases hdr : d + 1 ≤ r
      · -- a whole block fits
        have h1 := copyRun (blk d) (tru_blk d) A (gsw (win B (j + 1) n)) r htW (by simp [blk]; omega)
        have h2 := ih (r - (d + 1)) (by omega) (j + 1) (A ++ blk d)
        refine Go.mono (Sx_congr rfl ?_) ?_ (h1.trans0 (Go.mono (Sx_congr rfl ?_) rfl h2))
        · rw [hwin, List.append_assoc]
        · apply Sx_congr _ rfl
          obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          rw [hn, clip_succ, if_pos (by rw [hper]; omega), hper]
          rw [← hn, hwin, hwin']
          simp only [gsw_cons, List.append_assoc, show j + 1 + B.length = j + B.length + 1 by omega]
          congr 4
          simp [hn]
        · rw [hwin']
          simp [blk]
      · -- the block is cut: publish `U X^(r-1)`, then exterior
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have hsplit : blk d = blk r' ++ List.replicate (d - r') .X := by
          simp only [blk, List.cons_append, ← List.replicate_add]
          congr 2; omega
        have hW2 : ∀ g ∈ List.replicate (d - r') Gl.X ++ gsw (win B (j + 1) n), Tru g :=
          tru_append (tru_repX _) htW
        have h1 := copyRun (blk r') (tru_blk r') A _ (r' + 1) hW2 (by simp [blk])
        have h2 := extRun _ (tru_append hW2 (tru_blk r')) (A ++ blk r')
        refine Go.mono (Sx_congr rfl ?_) ?_ (h1.trans0 (Go.mono (Sx_congr rfl ?_) rfl h2))
        · rw [hwin, hsplit]; simp
        · apply Sx_congr _ rfl
          rw [hn, clip_succ, if_neg (by rw [hper]; omega)]
          rw [← hn, hwin, hsplit]
          simp
        · simp [blk]

/-! ### The terminal regime, block by block -/

/-- **Terminal regime.** -/
theorem termBlocks : ∀ (r k : ℕ) (A : List Gl),
    Go (Sx A (blk k ++ .G :: List.replicate r .O))
      (Sx (A ++ blk k ++ gsw (clip (fun i => i + 1) k r)) [.G]) 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro k A
    rcases Nat.lt_or_ge r 2 with hr | hr
    · rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · have := extRun (blk k) (tru_blk k) A
        exact Go.mono (Sx_congr rfl (by simp)) (Sx_congr (by simp [clip_zero]) rfl) this
      · have h1 := termU1 A (List.replicate k .X) (tru_repX k)
        have h2 := extRun (List.replicate k .X ++ [.U]) (tru_append (tru_repX k) (by simp [Tru]))
          (A ++ [.U])
        refine Go.mono ?_ (Sx_congr ?_ rfl) (toS2 _ _ (h1.trans0 (Go.mono (Sx_congr rfl ?_) rfl h2)))
        · simp [blk]
        · rw [clip_succ, if_neg (by omega)]; simp [blk]
        · simp
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      have h1 := termU2 A (List.replicate k .X) (List.replicate s .O) (tru_repX k)
      by_cases hks : k ≤ s
      · -- the whole block is processed
        have h2 := termXRun k (A ++ [.U]) [.U, .X] s (by simp [Tru]) hks
        have h3 := ih (s - k) (by omega) (k + 1) (A ++ blk k)
        refine Go.mono ?_ ?_ (toS2 _ _ (h1.trans0 (Go.mono (Sx_congr rfl ?_) rfl
          (h2.trans0 (Go.mono (Sx_congr ?_ ?_) rfl h3)))))
        · simp [blk, List.replicate_succ]
        · apply Sx_congr _ rfl
          rw [show s + 2 = (s + 1) + 1 by omega, clip_succ, if_pos (by omega)]
          simp only [gsw_cons, List.append_assoc, show s + 1 - (k + 1) = s - k by omega]
        · simp
        · simp [blk]
        · simp only [blk, List.cons_append, List.nil_append]
          rw [List.replicate_succ, List.cons_append]
      · -- the block is cut after `s` further `X`'s
        have h2 := termXRun s (A ++ [.U]) (List.replicate (k - s) .X ++ [.U, .X]) s
          (tru_append (tru_repX _) (by simp [Tru])) le_rfl
        have h3 := extRun (List.replicate (k - s) .X ++ [.U, .X] ++ List.replicate s .X)
          (tru_append (tru_append (tru_repX _) (by simp [Tru])) (tru_repX _))
          (A ++ [.U] ++ List.replicate s .X)
        refine Go.mono ?_ ?_ (toS2 _ _ (h1.trans0 (Go.mono (Sx_congr rfl ?_) rfl
          (h2.trans0 (Go.mono (Sx_congr rfl ?_) rfl h3)))))
        · simp [blk, List.replicate_succ]
        · apply Sx_congr _ rfl
          rw [show s + 2 = (s + 1) + 1 by omega, clip_succ, if_neg (by omega)]
          simp only [blk, gsw_cons, gsw_nil, List.append_nil, List.append_assoc, List.cons_append,
            List.nil_append, List.singleton_append]
          rw [← List.append_assoc (List.replicate s Gl.X), ← List.replicate_add,
            show s + (k - s) = k by omega, List.replicate_succ]
        · rw [← List.append_assoc (List.replicate s Gl.X), ← List.replicate_add,
            show s + (k - s) = k by omega]
          simp
        · simp

end PAIndepStair

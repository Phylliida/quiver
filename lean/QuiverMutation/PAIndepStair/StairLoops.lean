import QuiverMutation.PAIndepStair.StairSem

/-!
# Stair26: the elementary sweeps

Agent MIRA2S2. Each lemma is one elementary loop of Stair26 (literal row numbers; historical names of
Mira-Cult/math `PROOF.md` in brackets), proved by induction on the number of crossed glyphs.

* `collect` (rows 22/10 [48/22]): `U → O` over `U^k`;
* `loans` (rows 11/12 [26/27]): `X → G` over `X^k`;
* `scanG` (row 13 [28]): right over `G^j`; `backG` (row 14 [30]): left over a cleared tag and `G^j`;
* `skipX` (rows 1,16/15 [1,35/33]): left over `X^k` to the first other glyph;
* `walkV0` (rows 18/17 [37/36]): right over glyphs with value bit `0`;
* `restoreG` (rows 1/19 [1/0]): left over `G^k`, turning them into `X`;
* `upath` (rows 2,9,21/8 [10,18,46/17]) and `xpath` (rows 0,7/6,23 [38,16/15,49]): the two backward copy
  paths over true glyphs;
* `fwd` (rows 4/3 [13/12]): the forward scan over true glyphs;
* `sweep` (rows 15,20 [33,39]): right over `X^k U` (the high-branch promotion sweep).
-/

namespace PAIndepStair

open Turing

/-- Normalization of tapes. -/
macro "tnorm" : tactic => `(tactic| try simp only [encL_append, encR_append, encL_cons, encR_cons, encL_nil,
  encR_nil, app_append, app_cons, app_nil, Gl.t_X, Gl.t_U, Gl.t_O, Gl.t_G, Gl.v_X, Gl.v_U, Gl.v_O,
  Gl.v_G, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
  List.append_assoc, List.singleton_append, List.replicate_zero, List.reverse_reverse, List.reverse_replicate, ListBlank.head_cons, ListBlank.tail_cons,
  bl_head, bl_tail] at *)

theorem Go.pre {c c₀ c₁ c' : Turing.TM0.Cfg ℕ ℕ} {m : ℕ} (hc : c = c₀) (h : Go c₀ c₁ 0)
    (h' : Go c₁ c' m) : Go c c' m := hc ▸ h.trans0 h'


theorem collect (k : ℕ) : ∀ (L R : LB),
    Go (C 22 L (app (encR (List.replicate k .U)) R)) (C 22 (app (encL (List.replicate k .O)) L) R) 0 := by
  induction k with
  | zero => intro L R; exact Go.refl _
  | succ k ih =>
    intro L R
    rw [encR_rep_cons, encL_rep_snoc]
    tnorm
    stp; stp
    have := ih ((L.cons 0).cons 1) R
    tnorm
    exact this

theorem loans (k : ℕ) : ∀ (L R : LB),
    Go (C 11 L (app (encR (List.replicate k .X)) R)) (C 11 (app (encL (List.replicate k .G)) L) R) 0 := by
  induction k with
  | zero => intro L R; exact Go.refl _
  | succ k ih =>
    intro L R
    rw [encR_rep_cons, encL_rep_snoc]
    tnorm
    stp; stp
    have := ih ((L.cons 0).cons 0) R
    tnorm
    exact this

theorem scanG (k : ℕ) : ∀ (L R : LB),
    Go (C 13 L (app (encR (List.replicate k .G)) R)) (C 13 (app (encL (List.replicate k .G)) L) R) 0 := by
  induction k with
  | zero => intro L R; exact Go.refl _
  | succ k ih =>
    intro L R
    rw [encR_rep_cons, encL_rep_snoc]
    tnorm
    stp; stp
    have := ih ((L.cons 0).cons 0) R
    tnorm
    exact this

/-- Row 14 at the value bit of a just-cleared candidate: left over the cleared tag and `G^j` to the value bit
of the separator. -/
theorem backG (j : ℕ) : ∀ (L R : LB),
    Go (C 14 ((app (encL (List.replicate j .G)) (L.cons 1)).cons 0) (R.cons 0))
      (C 14 L ((app (encR (List.replicate (j + 1) .G)) R).cons 1)) 0 := by
  induction j with
  | zero => intro L R; simp only [List.replicate]; tnorm; stp; stp; exact Go.refl _
  | succ j ih =>
    intro L R
    have := ih L ((R.cons 0).cons 0)
    rw [encL_rep_cons, encR_rep_snoc]
    tnorm
    stp; stp
    exact this

/-- Rows 1/16 (tag `1`, move left) then 15/16: left over `X^k` to the value bit `b` of the next glyph. -/
theorem skipX (k : ℕ) : ∀ (q : ℕ), (q = 1 ∨ q = 16) → ∀ (a b : ℕ) (L R : LB),
    Go (C q (app (encL (List.replicate k .X)) ((L.cons a).cons b)) (R.cons 1))
      (C 15 (L.cons a) ((app (encR (List.replicate k .X)) (R.cons 1)).cons b)) 0 := by
  induction k with
  | zero =>
    intro q hq a b L R
    tnorm
    rcases hq with rfl | rfl <;> (stp; exact Go.refl _)
  | succ k ih =>
    intro q hq a b L R
    have := ih 16 (Or.inr rfl) a b L ((R.cons 1).cons 0)
    rw [encR_rep_snoc, encL_rep_cons]
    tnorm
    rcases hq with rfl | rfl <;> (stp; stp; exact this)

/-- Rows 18/17: right over glyphs with value bit `0`, preserving them. -/
theorem walkV0 (P : List Gl) (hP : ∀ g ∈ P, g = .X ∨ g = .G) : ∀ (L R : LB),
    Go (C 18 L (app (encR P) R)) (C 18 (app (encL P.reverse) L) R) 0 := by
  induction P with
  | nil => intro L R; exact Go.refl _
  | cons g P ih =>
    intro L R
    have := ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))
    rcases hP g (by simp) with rfl | rfl
    · have := this ((L.cons 1).cons 0) R; tnorm; stp; stp; exact this
    · have := this ((L.cons 0).cons 0) R; tnorm; stp; stp; exact this

/-- Rows 1/19: from a cleared tag, left over `G^k` (restored to `X`) to the value bit `b` of the next glyph. -/
theorem restoreG (k : ℕ) : ∀ (a b : ℕ) (L R : LB),
    Go (C 1 (app (encL (List.replicate k .G)) ((L.cons a).cons b)) (R.cons 0))
      (C 19 (L.cons a) ((app (encR (List.replicate k .X)) (R.cons 1)).cons b)) 0 := by
  induction k with
  | zero => intro a b L R; tnorm; stp; exact Go.refl _
  | succ k ih =>
    intro a b L R
    have := ih a b L ((R.cons 1).cons 0)
    rw [encR_rep_snoc, encL_rep_cons]
    tnorm
    stp; stp
    exact this

/-- The backward `U` path: from a tag `1` read by row 2 (writing `0`) or rows 9/21 (writing `1`), left over
the true glyphs `Q` (chronological) to the value bit `b` of the frontier glyph. -/
theorem upath (Q : List Gl) (hQ : ∀ g ∈ Q, Tru g) : ∀ (q w : ℕ), ((q = 2 ∧ w = 0) ∨ (q = 9 ∧ w = 1) ∨
    (q = 21 ∧ w = 1)) → ∀ (a b : ℕ) (L R : LB),
    Go (C q (app (encL Q) ((L.cons a).cons b)) (R.cons 1))
      (C 8 (L.cons a) ((app (encR Q.reverse) (R.cons w)).cons b)) 0 := by
  induction Q with
  | nil =>
    intro q w hq a b L R
    tnorm
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (stp; exact Go.refl _)
  | cons g Q ih =>
    intro q w hq a b L R
    have ih' := ih (fun x hx => hQ x (List.mem_cons_of_mem _ hx))
    rcases hQ g (by simp) with rfl | rfl
    · have := ih' 9 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) a b L ((R.cons w).cons 0)
      tnorm
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (stp; stp; exact this)
    · have := ih' 21 1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) a b L ((R.cons w).cons 1)
      tnorm
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (stp; stp; exact this)

/-- The backward `X` path: from a tag `1` read by row 0 (writing `0`) or row 7 (writing `1`), left over
the true glyphs `Q` to the value bit `b` of the frontier glyph (a crossed `U` loses and regains its value). -/
theorem xpath (Q : List Gl) (hQ : ∀ g ∈ Q, Tru g) : ∀ (q w : ℕ), ((q = 0 ∧ w = 0) ∨ (q = 7 ∧ w = 1)) →
    ∀ (a b : ℕ) (L R : LB),
    Go (C q (app (encL Q) ((L.cons a).cons b)) (R.cons 1))
      (C 6 (L.cons a) ((app (encR Q.reverse) (R.cons w)).cons b)) 0 := by
  induction Q with
  | nil =>
    intro q w hq a b L R
    tnorm
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (stp; exact Go.refl _)
  | cons g Q ih =>
    intro q w hq a b L R
    have ih' := ih (fun x hx => hQ x (List.mem_cons_of_mem _ hx))
    rcases hQ g (by simp) with rfl | rfl
    · have := ih' 7 1 (Or.inr ⟨rfl, rfl⟩) a b L ((R.cons w).cons 0)
      tnorm
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (stp; stp; exact this)
    · have := ih' 7 1 (Or.inr ⟨rfl, rfl⟩) a b L ((R.cons w).cons 1)
      tnorm
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (stp; stp; stp; stp; exact this)

/-- The forward scan (rows 4/3): right over true glyphs. -/
theorem fwd (P : List Gl) (hP : ∀ g ∈ P, Tru g) : ∀ (L R : LB),
    Go (C 4 L (app (encR P) R)) (C 4 (app (encL P.reverse) L) R) 0 := by
  induction P with
  | nil => intro L R; exact Go.refl _
  | cons g P ih =>
    intro L R
    have ih' := ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))
    rcases hP g (by simp) with rfl | rfl
    · have := ih' ((L.cons 1).cons 0) R; tnorm; stp; stp; exact this
    · have := ih' ((L.cons 1).cons 1) R; tnorm; stp; stp; exact this

/-- The promotion sweep (rows 15/20 at a tag `1`): right over `X^k U`. -/
theorem sweep (k : ℕ) : ∀ (q : ℕ), (q = 15 ∨ q = 20) → ∀ (L R : LB),
    Go (C q L (app (encR (List.replicate k .X ++ [.U])) R))
      (C 20 (app (encL (.U :: List.replicate k .X)) L) R) 0 := by
  induction k with
  | zero =>
    intro q hq L R
    tnorm
    rcases hq with rfl | rfl <;> (stp; stp; exact Go.refl _)
  | succ k ih =>
    intro q hq L R
    have := ih 15 (Or.inl rfl) ((L.cons 1).cons 0) R
    rw [List.replicate_succ, show (Gl.U :: (Gl.X :: List.replicate k Gl.X)) =
      (Gl.U :: List.replicate k Gl.X) ++ [Gl.X] by rw [List.cons_append, cons_rep]]
    tnorm
    rcases hq with rfl | rfl <;> (stp; stp; exact this)

/-- `sweep` in normal form. -/
theorem sweep' (k : ℕ) (q : ℕ) (hq : q = 15 ∨ q = 20) (L R : LB) :
    Go (C q L (app (encR (List.replicate k .X)) ((R.cons 1).cons 1)))
      (C 20 (((app (encL (List.replicate k .X)) L).cons 1).cons 1) R) 0 := by
  have := sweep k q hq L R
  tnorm
  exact this

end PAIndepStair

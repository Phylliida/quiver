import QuiverMutation.PAIndepStair.Table
import QuiverMutation.PAIndepStair.Word

/-!
# Stair26: run semantics, glyph encodings, the stepping tactic

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md` §1; agents MIRA2S/MIRA2S2. The machine half follows the
proof skeleton of Mira-Cult/math `pa-independent-beepers/machines/M26/PROOF.md` §2 (after A. Kapila's
51-state beeper, hexagon:2611.00281); all statements and proofs here are our own.

* `C q L R`: the configuration in state `q` with tape `Tape.mk' L R` (head = `R.head`, `L` = cells to the
  left, nearest first).
* `tstep c := (stairTM.step c).getD c` (Stair26 has no halting entry), `run n`, `markAt` (state `11`
  reading `0`, the beep), `marks n c` (number of beeps among the first `n` transitions).
* `Go c c' m`: `c` reaches `c'` with exactly `m` beeps.
* Glyphs `X = 10, U = 11, O = 01, G = 00` (tag bit `t`, value bit `v`); `encL` encodes a chronological
  glyph list as a left tape, `encR` a physical glyph list as a right tape.
* `stp`: one symbolic unmarked step.
-/

namespace PAIndepStair

open Turing WordProblem

/-- Tapes. -/
abbrev LB := ListBlank ℕ

/-- The blank half tape. -/
def bl : LB := ListBlank.mk []

/-- Prefixing a list to a half tape. -/
abbrev app (l : List ℕ) (L : LB) : LB := ListBlank.append l L

@[simp] theorem bl_head : bl.head = 0 := rfl
@[simp] theorem bl_tail : bl.tail = bl := rfl
theorem bl_cons : bl.cons 0 = bl := ListBlank.cons_head_tail bl

@[simp] theorem app_nil (L : LB) : app [] L = L := rfl
@[simp] theorem app_cons (a : ℕ) (l : List ℕ) (L : LB) : app (a :: l) L = (app l L).cons a := rfl
theorem app_append (l₁ l₂ : List ℕ) (L : LB) : app (l₁ ++ l₂) L = app l₁ (app l₂ L) :=
  (ListBlank.append_assoc l₁ l₂ L)

theorem app_zeros_bl : ∀ n : ℕ, app (List.replicate n 0) bl = bl
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, app_cons, app_zeros_bl n, bl_cons]

/-- Configurations. -/
abbrev C (q : ℕ) (L R : LB) : Turing.TM0.Cfg ℕ ℕ := ⟨q, Tape.mk' L R⟩

/-- One total step of Stair26. -/
def tstep (c : Turing.TM0.Cfg ℕ ℕ) : Turing.TM0.Cfg ℕ ℕ := (stairTM.step c).getD c

/-- `n` steps. -/
def run (n : ℕ) (c : Turing.TM0.Cfg ℕ ℕ) : Turing.TM0.Cfg ℕ ℕ := tstep^[n] c

/-- The beep: state `11` reading `0`. -/
def markAt (c : Turing.TM0.Cfg ℕ ℕ) : ℕ := if c.q = 11 ∧ c.Tape.head = 0 then 1 else 0

/-- Number of beeps among the first `n` transitions from `c`. -/
def marks : ℕ → Turing.TM0.Cfg ℕ ℕ → ℕ
  | 0, _ => 0
  | n + 1, c => markAt c + marks n (tstep c)

theorem run_succ (n : ℕ) (c : Turing.TM0.Cfg ℕ ℕ) : run (n + 1) c = run n (tstep c) :=
  Function.iterate_succ_apply tstep n c

theorem run_add (n k : ℕ) (c : Turing.TM0.Cfg ℕ ℕ) : run (n + k) c = run k (run n c) := by
  unfold run; rw [Nat.add_comm, Function.iterate_add_apply]

theorem marks_add : ∀ (n k : ℕ) (c : Turing.TM0.Cfg ℕ ℕ),
    marks (n + k) c = marks n c + marks k (run n c)
  | 0, k, c => by simp [marks, run]
  | n + 1, k, c => by
    rw [Nat.add_right_comm, marks, marks, marks_add n k, run_succ]; omega

/-- `c` reaches `c'` with exactly `m` beeps. -/
def Go (c c' : Turing.TM0.Cfg ℕ ℕ) (m : ℕ) : Prop := ∃ n, run n c = c' ∧ marks n c = m

theorem Go.refl (c : Turing.TM0.Cfg ℕ ℕ) : Go c c 0 := ⟨0, rfl, rfl⟩

theorem Go.trans {c c' c'' : Turing.TM0.Cfg ℕ ℕ} {m m' : ℕ} (h : Go c c' m) (h' : Go c' c'' m') :
    Go c c'' (m + m') := by
  obtain ⟨n, hn, hm⟩ := h
  obtain ⟨k, hk, hk'⟩ := h'
  exact ⟨n + k, by rw [run_add, hn, hk], by rw [marks_add, hm, hn, hk']⟩

theorem Go.trans0 {c c' c'' : Turing.TM0.Cfg ℕ ℕ} {m : ℕ} (h : Go c c' 0) (h' : Go c' c'' m) :
    Go c c'' m := by simpa using h.trans h'

theorem Go.trans0' {c c' c'' : Turing.TM0.Cfg ℕ ℕ} {m : ℕ} (h : Go c c' m) (h' : Go c' c'' 0) :
    Go c c'' m := by simpa using h.trans h'

theorem Go.of_eq {c c' c'' : Turing.TM0.Cfg ℕ ℕ} {m : ℕ} (h : Go c c' m) (he : c' = c'') : Go c c'' m :=
  he ▸ h

theorem Go.step (c : Turing.TM0.Cfg ℕ ℕ) {c' : Turing.TM0.Cfg ℕ ℕ} {m : ℕ} (h : Go (tstep c) c' m) :
    Go c c' (markAt c + m) := by
  obtain ⟨n, hn, hm⟩ := h
  exact ⟨n + 1, by rw [run_succ, hn], by rw [marks, hm]⟩

/-! ### The table as a function -/

/-- The Stair26 table (`stairStd`), entry for state `q` reading `s` (`s ≠ 0` read as `1`). -/
def tb : ℕ → ℕ → ℕ × Dir × ℕ
  | 0, 0 => (1, .left, 7)   | 0, _ => (0, .left, 6)
  | 1, 0 => (1, .left, 19)  | 1, _ => (1, .left, 15)
  | 2, 0 => (0, .right, 22) | 2, _ => (0, .left, 8)
  | 3, 0 => (0, .right, 4)  | 3, _ => (1, .right, 4)
  | 4, 0 => (1, .left, 5)   | 4, _ => (1, .right, 3)
  | 5, 0 => (0, .left, 0)   | 5, _ => (1, .left, 2)
  | 6, 0 => (0, .left, 7)   | 6, _ => (0, .left, 23)
  | 7, 0 => (0, .left, 24)  | 7, _ => (1, .left, 6)
  | 8, 0 => (0, .left, 9)   | 8, _ => (1, .left, 21)
  | 9, 0 => (1, .left, 24)  | 9, _ => (1, .left, 8)
  | 10, 0 => (1, .right, 11) | 10, _ => (1, .right, 22)
  | 11, 0 => (1, .left, 2)  | 11, _ => (0, .right, 12)
  | 12, 0 => (0, .right, 11) | 12, _ => (1, .left, 16)
  | 13, 0 => (0, .right, 13) | 13, _ => (0, .right, 14)
  | 14, 0 => (0, .left, 14) | 14, _ => (1, .left, 1)
  | 15, 0 => (0, .left, 16) | 15, _ => (1, .right, 20)
  | 16, 0 => (1, .right, 17) | 16, _ => (1, .left, 15)
  | 17, 0 => (0, .right, 18) | 17, _ => (1, .right, 13)
  | 18, 0 => (0, .right, 17) | 18, _ => (1, .right, 17)
  | 19, 0 => (0, .left, 1)  | 19, _ => (1, .left, 2)
  | 20, 0 => (0, .right, 15) | 20, _ => (1, .right, 20)
  | 21, 0 => (1, .right, 3) | 21, _ => (1, .left, 8)
  | 22, 0 => (0, .right, 11) | 22, _ => (0, .right, 10)
  | 23, 0 => (1, .right, 3) | 23, _ => (1, .right, 0)
  | 24, 0 => (0, .right, 25) | 24, _ => (0, .right, 23)
  | 25, 0 => (0, .right, 3) | 25, _ => (0, .right, 3)
  | _, _ => (0, .left, 0)

theorem tb_spec : ∀ q < 26, ∀ s < 2, stairTM.δ q s = some (tb q s) := by decide

/-- The successor configuration of `C q L (R.cons s)`. -/
def nxt (q : ℕ) (L : LB) (s : ℕ) (R : LB) : Turing.TM0.Cfg ℕ ℕ :=
  match tb q s with
  | (w, .left, q') => C q' L.tail ((R.cons w).cons L.head)
  | (w, .right, q') => C q' (L.cons w) R

theorem step_C (q : ℕ) (L : LB) (s : ℕ) (R : LB) (hq : q < 26) (hs : s < 2) :
    stairTM.step (C q L (R.cons s)) = some (nxt q L s R) := by
  have h := tb_spec q hq s hs
  simp only [StdTM.step, Tape.mk'_head, ListBlank.head_cons, h, Option.map_some, nxt]
  rcases tb q s with ⟨w, D, q'⟩
  cases D <;> simp [Tape.write_mk', Tape.move_left_mk', Tape.move_right_mk']

theorem tstep_C (q : ℕ) (L : LB) (s : ℕ) (R : LB) (hq : q < 26) (hs : s < 2) :
    tstep (C q L (R.cons s)) = nxt q L s R := by
  rw [tstep, step_C q L s R hq hs, Option.getD_some]

/-- The mark indicator of a concrete transition. -/
def mk (q s : ℕ) : ℕ := if q = 11 ∧ s = 0 then 1 else 0

theorem markAt_C (q : ℕ) (L : LB) (s : ℕ) (R : LB) : markAt (C q L (R.cons s)) = mk q s := by
  simp [markAt, mk]

/-- One unmarked step (the stepping lemma behind `stp`). -/
theorem go0 {q s : ℕ} {L R : LB} {c' : Turing.TM0.Cfg ℕ ℕ} {m : ℕ} (hq : q < 26) (hs : s < 2)
    (hm : mk q s = 0) (h : Go (nxt q L s R) c' m) : Go (C q L (R.cons s)) c' m := by
  have := Go.step (C q L (R.cons s)) (tstep_C q L s R hq hs ▸ h)
  rwa [markAt_C, hm, Nat.zero_add] at this

/-- One unmarked step on the blank right end. -/
theorem go0b {q : ℕ} {L : LB} {c' : Turing.TM0.Cfg ℕ ℕ} {m : ℕ} (hq : q < 26)
    (hm : mk q 0 = 0) (h : Go (nxt q L 0 bl) c' m) : Go (C q L bl) c' m := by
  have := go0 (s := 0) (R := bl) hq (by decide) hm h
  rwa [bl_cons] at this

/-- The marked step (state `11` reading `0`). -/
theorem go1 {L R : LB} {c' : Turing.TM0.Cfg ℕ ℕ} {m : ℕ} (h : Go (nxt 11 L 0 R) c' m) :
    Go (C 11 L (R.cons 0)) c' (m + 1) := by
  have := Go.step (C 11 L (R.cons 0)) (tstep_C 11 L 0 R (by decide) (by decide) ▸ h)
  rw [markAt_C] at this
  simpa [mk, Nat.add_comm] using this

theorem go1b {L : LB} {c' : Turing.TM0.Cfg ℕ ℕ} {m : ℕ} (h : Go (nxt 11 L 0 bl) c' m) :
    Go (C 11 L bl) c' (m + 1) := by
  have := go1 (R := bl) h
  rwa [bl_cons] at this

/-- Normalize a goal after a step. -/
macro "nrm" : tactic => `(tactic| simp only [nxt, tb, ListBlank.head_cons, ListBlank.tail_cons, bl_head,
  bl_tail, app_cons, app_nil])

/-- One symbolic unmarked step. -/
macro "stp" : tactic => `(tactic| first
  | (refine go0 (by decide) (by decide) (by decide) ?_; nrm)
  | (refine go0b (by decide) (by decide) ?_; nrm))

/-! ### Glyphs -/

/-- Glyphs: `X = 10`, `U = 11`, `O = 01`, `G = 00` (tag, value). -/
inductive Gl
  | X | U | O | G
  deriving DecidableEq

namespace Gl
/-- The tag bit. -/
def t : Gl → ℕ
  | X => 1 | U => 1 | O => 0 | G => 0
/-- The value bit. -/
def v : Gl → ℕ
  | X => 0 | U => 1 | O => 1 | G => 0
end Gl

@[simp] theorem Gl.t_X : Gl.X.t = 1 := rfl
@[simp] theorem Gl.t_U : Gl.U.t = 1 := rfl
@[simp] theorem Gl.t_O : Gl.O.t = 0 := rfl
@[simp] theorem Gl.t_G : Gl.G.t = 0 := rfl
@[simp] theorem Gl.v_X : Gl.X.v = 0 := rfl
@[simp] theorem Gl.v_U : Gl.U.v = 1 := rfl
@[simp] theorem Gl.v_O : Gl.O.v = 1 := rfl
@[simp] theorem Gl.v_G : Gl.G.v = 0 := rfl

/-- True glyphs (`X` or `U`). -/
def Tru (g : Gl) : Prop := g = .X ∨ g = .U

/-- Left-tape encoding of a chronological glyph list (nearest glyph first, value bit first). -/
def encL : List Gl → List ℕ
  | [] => []
  | g :: l => g.v :: g.t :: encL l

/-- Right-tape encoding of a physical glyph list (nearest glyph first, tag bit first). -/
def encR : List Gl → List ℕ
  | [] => []
  | g :: l => g.t :: g.v :: encR l

@[simp] theorem encL_nil : encL [] = [] := rfl
@[simp] theorem encL_cons (g : Gl) (l : List Gl) : encL (g :: l) = g.v :: g.t :: encL l := rfl
@[simp] theorem encR_nil : encR [] = [] := rfl
@[simp] theorem encR_cons (g : Gl) (l : List Gl) : encR (g :: l) = g.t :: g.v :: encR l := rfl

@[simp] theorem encL_append (l₁ l₂ : List Gl) : encL (l₁ ++ l₂) = encL l₁ ++ encL l₂ := by
  induction l₁ <;> simp_all

@[simp] theorem encR_append (l₁ l₂ : List Gl) : encR (l₁ ++ l₂) = encR l₁ ++ encR l₂ := by
  induction l₁ <;> simp_all

theorem encR_reverse (l : List Gl) : encR l.reverse = (encL l).reverse := by
  induction l with
  | nil => rfl
  | cons g l ih => simp [ih]

theorem encL_reverse (l : List Gl) : encL l.reverse = (encR l).reverse := by
  induction l with
  | nil => rfl
  | cons g l ih => simp [ih]

theorem cons_rep {α : Type*} (a : α) (k : ℕ) : a :: List.replicate k a = List.replicate k a ++ [a] := by
  rw [← List.replicate_succ, List.replicate_succ']

theorem encL_rep_cons (k : ℕ) (g : Gl) :
    encL (List.replicate (k + 1) g) = g.v :: g.t :: encL (List.replicate k g) := by
  rw [List.replicate_succ, encL_cons]

theorem encR_rep_cons (k : ℕ) (g : Gl) :
    encR (List.replicate (k + 1) g) = g.t :: g.v :: encR (List.replicate k g) := by
  rw [List.replicate_succ, encR_cons]

theorem encL_rep_snoc (k : ℕ) (g : Gl) :
    encL (List.replicate (k + 1) g) = encL (List.replicate k g) ++ [g.v, g.t] := by
  rw [List.replicate_succ', encL_append]; rfl

theorem encR_rep_snoc (k : ℕ) (g : Gl) :
    encR (List.replicate (k + 1) g) = encR (List.replicate k g) ++ [g.t, g.v] := by
  rw [List.replicate_succ', encR_append]; rfl

theorem encL_replicate_G (n : ℕ) : encL (List.replicate n .G) = List.replicate (2 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, Gl.t, Gl.v, Nat.mul_succ]

theorem encR_replicate_G (n : ℕ) : encR (List.replicate n .G) = List.replicate (2 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih, Gl.t, Gl.v, Nat.mul_succ]

/-! ### Words as glyph strings -/

/-- The glyph block of one digit: a separator `U` followed by `X^w`. -/
def blk (w : ℕ) : List Gl := .U :: List.replicate w .X

/-- The chronological glyph string of a zero-led word `0 :: W`: the protected `UU` are the separators of the
implicit digit `0` and of `w_1`. -/
def gsw (W : Word) : List Gl := (W.map blk).flatten

@[simp] theorem gsw_nil : gsw [] = [] := rfl
@[simp] theorem gsw_cons (w : ℕ) (W : Word) : gsw (w :: W) = blk w ++ gsw W := by simp [gsw]
@[simp] theorem gsw_append (V W : Word) : gsw (V ++ W) = gsw V ++ gsw W := by simp [gsw]

/-- **Settled configuration** of a word `W`: state `0` on the guard glyph `G`, then the reversed glyph string
of `0 :: W` (which ends with the protected `UU`), blank elsewhere. -/
def settled (W : Word) : Turing.TM0.Cfg ℕ ℕ :=
  C 0 bl (app (0 :: 0 :: encR (gsw (0 :: W)).reverse) bl)

end PAIndepStair

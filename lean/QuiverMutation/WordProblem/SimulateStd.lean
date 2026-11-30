import QuiverMutation.WordProblem.StdTM

/-!
# Simulating a standard Turing machine by a modular machine (milestone S-C2)

`docs/size-reduction/BLUEPRINT-S.md`, §4.2–4.3. The analogue of `WordProblem/Simulate.lean` for a
standard (write-and-move) machine `T : StdTM`: one TM step is **one** modular step from either
representation, so the back states of `Simulate.lean` disappear. The modulus is `MS = nS + nQ + 3`:

| digit | meaning |
|---|---|
| `0` | virgin cell (reads as blank) |
| `s + 1` (`s < nS`) | cell holding symbol `s` |
| `stD q = nS + 1 + q` | TM state `q` |
| `glD = nS + 1 + nQ` | cleanup phase 1 (walk left) |
| `erD = nS + 2 + nQ` | cleanup phase 2 (erase rightwards) |

A configuration `⟨q, ⟨d - 1, mk L, mk R⟩⟩` is represented by `(⟦L⟧ MS + stD q, ⟦R⟧ MS + d)` (normal
form) or `(⟦L⟧ MS + d, ⟦R⟧ MS + stD q)` (mirrored form), `⟦·⟧ = tapeValS`. The rule for state `q` on
head digit `d` is `stdRule q d = ((w + 1) MS + stD q', D)` for `δ q (d - 1) = some (w, D, q')`, and
starts the cleanup of `Simulate.lean` when `δ q (d - 1) = none`.

* `simStd_halts_iff : ((stD T 0, tapeValS T l)) ∈ (simStd T).Halting ↔ T.Halts l` (Theorem C);
* `simStd_quads_length : (simStd T).quads.length = (2 nQ + 2)(nS + 1)`.

The digit lemmas of `Simulate.lean` are tied to `UnivTable` and are restated here for `MS`.
-/

namespace StdSim

open WordProblem (StdTM ModMachine hdD headI_eq hdD_eq_zero mk_headI_tail natPair_eq)

variable (T : StdTM)

/-! ### Digits and tape values -/

/-- The modulus. -/
def MS : ℕ := T.nS + T.nQ + 3
/-- Digit of TM state `q`. -/
def stD (q : ℕ) : ℕ := T.nS + 1 + q
/-- Cleanup phase 1: walk left to the left end. -/
def glD : ℕ := T.nS + 1 + T.nQ
/-- Cleanup phase 2: erase rightwards. -/
def erD : ℕ := T.nS + 2 + T.nQ

/-- Base-`MS` value of a list of symbols, symbol `s` as digit `s + 1`, first element least
significant. -/
def tapeValS (L : List ℕ) : ℕ := L.foldr (fun s acc => s + 1 + MS T * acc) 0

/-- The rule of TM state `q` on head digit `d` (symbol `d - 1`). -/
def stdRule (q d : ℕ) : Option (ℕ × Turing.Dir) :=
  match T.δ q (d - 1) with
  | none => some ((d - 1 + 1) * MS T + glD T, .left)
  | some (w, D, q') => some ((w + 1) * MS T + stD T q', D)

/-- The modular machine table. -/
def δS (a b : ℕ) : Option (ℕ × Turing.Dir) :=
  if T.nS < a ∧ a < T.nS + 1 + T.nQ ∧ b ≤ T.nS then stdRule T (a - (T.nS + 1)) b
  else if a ≤ T.nS ∧ T.nS < b ∧ b < T.nS + 1 + T.nQ then stdRule T (b - (T.nS + 1)) a
  else if a ≤ T.nS ∧ b = glD T then
    (if a = 0 then some (erD T, .right) else some (a * MS T + glD T, .left))
  else if a = erD T ∧ b ≤ T.nS then
    (if b = 0 then some (0, .right) else some (erD T, .right))
  else none

/-- Arithmetic on digits: unfold the digit definitions and call `omega`. -/
local macro "dig" : tactic =>
  `(tactic| first
    | omega
    | ((try simp only [glD, erD, stD, MS, and_true, true_and] at *) <;> omega))

theorem δS_zero_zero : δS T 0 0 = none := by
  unfold δS
  split_ifs <;> first | (exfalso; dig) | rfl

theorem MS_pos : 0 < MS T := by dig

/-- The simulating modular machine (computable in `T`). -/
def simStd : ModMachine where
  M := MS T
  δ := δS T
  M_pos := MS_pos T
  δ00 := δS_zero_zero T

theorem nS_lt_MS : T.nS < MS T := by dig
theorem stD_lt {q : ℕ} (hq : q < T.nQ) : stD T q < MS T := by dig
theorem glD_lt : glD T < MS T := by dig
theorem erD_lt : erD T < MS T := by dig

@[simp] theorem tapeValS_nil : tapeValS T [] = 0 := rfl

theorem tapeValS_cons (s : ℕ) (L : List ℕ) : tapeValS T (s :: L) = s + 1 + MS T * tapeValS T L :=
  rfl

theorem tapeValS_eq (L : List ℕ) : tapeValS T L = tapeValS T L.tail * MS T + hdD L := by
  cases L with
  | nil => simp [hdD]
  | cons s L => rw [tapeValS_cons, List.tail_cons, hdD]; ring

theorem hdD_le {n : ℕ} {L : List ℕ} (hL : ∀ s ∈ L, s < n) : hdD L ≤ n := by
  cases L with
  | nil => exact Nat.zero_le _
  | cons s L => exact hL s List.mem_cons_self

theorem cons_bound {n s : ℕ} {L : List ℕ} (hs : s < n) (hL : ∀ s ∈ L, s < n) :
    ∀ x ∈ s :: L, x < n := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hs
  · exact hL x hx

theorem tail_bound {n : ℕ} {L : List ℕ} (hL : ∀ s ∈ L, s < n) : ∀ x ∈ L.tail, x < n :=
  fun x hx => hL x (List.mem_of_mem_tail hx)

/-! ### One modular step on digit-split configurations -/

theorem digit_split (x a : ℕ) (ha : a < MS T) :
    ((x * MS T + a : ℕ) : ℤ) % (MS T : ℤ) = a ∧ ((x * MS T + a : ℕ) : ℤ) / (MS T : ℤ) = x := by
  have hM0 : ((MS T : ℕ) : ℤ) ≠ 0 := by have := MS_pos T; omega
  have e : ((x * MS T + a : ℕ) : ℤ) = a + (MS T : ℤ) * x := by push_cast; ring
  rw [e]
  constructor
  · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha)]
  · rw [Int.add_mul_ediv_left _ _ hM0, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast ha),
      zero_add]

/-- The effect of a table entry on `(x MS + a, y MS + b)`. -/
def applyRule (x y : ℕ) : Option (ℕ × Turing.Dir) → Option (ℤ × ℤ)
  | none => none
  | some (c, .right) => some ((x * MS T ^ 2 + c : ℕ), (y : ℤ))
  | some (c, .left) => some ((x : ℤ), (y * MS T ^ 2 + c : ℕ))

theorem step_nat (x y a b : ℕ) (ha : a < MS T) (hb : b < MS T) :
    (simStd T).step (((x * MS T + a : ℕ) : ℤ), ((y * MS T + b : ℕ) : ℤ)) =
      applyRule T x y (δS T a b) := by
  obtain ⟨e1, f1⟩ := digit_split T x a ha
  obtain ⟨e2, f2⟩ := digit_split T y b hb
  simp only [ModMachine.step, simStd, e1, e2, f1, f2, Int.toNat_natCast]
  rcases δS T a b with _ | ⟨c, _ | _⟩
  · rfl
  · simp [applyRule]
  · simp [applyRule]

/-! ### Evaluating the table -/

section Table

variable {T}

theorem δS_normal {q d : ℕ} (hq : q < T.nQ) (hd : d ≤ T.nS) : δS T (stD T q) d = stdRule T q d := by
  have e : stD T q - (T.nS + 1) = q := by dig
  unfold δS
  split_ifs <;> first | (exfalso; dig) | rw [e]

theorem δS_mirror {q d : ℕ} (hq : q < T.nQ) (hd : d ≤ T.nS) : δS T d (stD T q) = stdRule T q d := by
  have e : stD T q - (T.nS + 1) = q := by dig
  unfold δS
  split_ifs <;> first | (exfalso; dig) | rw [e]

theorem δS_gl_zero : δS T 0 (glD T) = some (erD T, .right) := by
  unfold δS
  split_ifs <;> first | (exfalso; dig) | rfl

theorem δS_gl_succ {s : ℕ} (hs : s < T.nS) :
    δS T (s + 1) (glD T) = some ((s + 1) * MS T + glD T, .left) := by
  unfold δS
  split_ifs <;> first | (exfalso; dig) | rfl

theorem δS_er_zero : δS T (erD T) 0 = some (0, .right) := by
  unfold δS
  split_ifs <;> first | (exfalso; dig) | rfl

theorem δS_er_succ {s : ℕ} (hs : s < T.nS) : δS T (erD T) (s + 1) = some (erD T, .right) := by
  unfold δS
  split_ifs <;> first | (exfalso; dig) | rfl

theorem stdRule_none {q d : ℕ} (h : T.δ q (d - 1) = none) :
    stdRule T q d = some ((d - 1 + 1) * MS T + glD T, .left) := by
  simp [stdRule, h]

theorem stdRule_some {q d w q' : ℕ} {D : Turing.Dir} (h : T.δ q (d - 1) = some (w, D, q')) :
    stdRule T q d = some ((w + 1) * MS T + stD T q', D) := by
  simp [stdRule, h]

end Table

/-! ### The representation relation -/

/-- `p` represents the configuration `c` (normal or mirrored form). -/
def Rep (c : Turing.TM0.Cfg ℕ ℕ) (p : ℤ × ℤ) : Prop :=
  c.q < T.nQ ∧ ∃ (L R : List ℕ) (d : ℕ), (∀ s ∈ L, s < T.nS) ∧ (∀ s ∈ R, s < T.nS) ∧ d ≤ T.nS ∧
    c.Tape = ⟨d - 1, Turing.ListBlank.mk L, Turing.ListBlank.mk R⟩ ∧
    (p = (↑(tapeValS T L * MS T + stD T c.q), ↑(tapeValS T R * MS T + d)) ∨
     p = (↑(tapeValS T L * MS T + d), ↑(tapeValS T R * MS T + stD T c.q)))

variable {T}

/-- In both forms, one modular step applies `stdRule q d` to `(tapeValS L, tapeValS R)`. -/
theorem rep_core {q d : ℕ} {L R : List ℕ} (hq : q < T.nQ) (hd : d ≤ T.nS) {p : ℤ × ℤ}
    (hp : p = (↑(tapeValS T L * MS T + stD T q), ↑(tapeValS T R * MS T + d)) ∨
      p = (↑(tapeValS T L * MS T + d), ↑(tapeValS T R * MS T + stD T q))) :
    (simStd T).step p = applyRule T (tapeValS T L) (tapeValS T R) (stdRule T q d) := by
  have hdM : d < MS T := lt_of_le_of_lt hd (nS_lt_MS T)
  rcases hp with rfl | rfl
  · rw [step_nat T _ _ _ _ (stD_lt T hq) hdM, δS_normal hq hd]
  · rw [step_nat T _ _ _ _ hdM (stD_lt T hq), δS_mirror hq hd]

/-- **Lemma C.1**: one standard step is one modular step, from either form. -/
theorem rep_step {c c' : Turing.TM0.Cfg ℕ ℕ} {p : ℤ × ℤ} (hrep : Rep T c p)
    (hc : T.step c = some c') :
    ∃ p', Rep T c' p' ∧ StateTransition.Reaches₁ (simStd T).step p p' := by
  obtain ⟨q, tape⟩ := c
  obtain ⟨hq, L, R, d, hL, hR, hd, htape, hp⟩ := hrep
  simp only at hq htape hp
  subst htape
  have hcore := rep_core hq hd hp
  rcases hδ : T.δ q (d - 1) with _ | ⟨w, D, q'⟩
  · simp [StdTM.step, hδ] at hc
  · obtain ⟨hw, hq'⟩ := T.δ_bound q (d - 1) w D q' hδ
    simp only [StdTM.step, hδ, Option.map_some, Option.some.injEq] at hc
    subst hc
    rw [stdRule_some hδ] at hcore
    cases D with
    | left =>
      refine ⟨((tapeValS T L.tail * MS T + hdD L : ℕ), (tapeValS T (w :: R) * MS T + stD T q' : ℕ)),
        ⟨hq', L.tail, w :: R, hdD L, tail_bound hL, cons_bound hw hR, hdD_le hL, ?_,
          Or.inr rfl⟩, ?_⟩
      · simp [Turing.Tape.write, Turing.Tape.move, headI_eq]
      · apply Relation.TransGen.single
        show (simStd T).step p = some _
        have e2 : tapeValS T R * MS T ^ 2 + ((w + 1) * MS T + stD T q') =
            tapeValS T (w :: R) * MS T + stD T q' := by rw [tapeValS_cons]; ring
        rw [hcore]
        simp only [applyRule]
        rw [natPair_eq (tapeValS_eq T L) e2]
    | right =>
      refine ⟨((tapeValS T (w :: L) * MS T + stD T q' : ℕ), (tapeValS T R.tail * MS T + hdD R : ℕ)),
        ⟨hq', w :: L, R.tail, hdD R, cons_bound hw hL, tail_bound hR, hdD_le hR, ?_,
          Or.inl rfl⟩, ?_⟩
      · simp [Turing.Tape.write, Turing.Tape.move, headI_eq]
      · apply Relation.TransGen.single
        show (simStd T).step p = some _
        have e1 : tapeValS T L * MS T ^ 2 + ((w + 1) * MS T + stD T q') =
            tapeValS T (w :: L) * MS T + stD T q' := by rw [tapeValS_cons]; ring
        rw [hcore]
        simp only [applyRule]
        rw [natPair_eq e1 (tapeValS_eq T R)]

/-! ### Cleanup (as in `Simulate.lean`) -/

/-- Phase 2: erasing rightwards from `(erD, tapeValS R)` reaches `(0, 0)`. -/
theorem cleanup_er (R : List ℕ) (hR : ∀ s ∈ R, s < T.nS) :
    StateTransition.Reaches (simStd T).step (↑(erD T), ↑(tapeValS T R)) (0, 0) := by
  induction R with
  | nil =>
    apply Relation.ReflTransGen.single
    show (simStd T).step _ = some _
    have e : ((↑(erD T), ↑(tapeValS T [])) : ℤ × ℤ) = (↑(0 * MS T + erD T), ↑(0 * MS T + 0)) := by
      simp
    rw [e, step_nat T _ _ _ _ (erD_lt T) (MS_pos T), δS_er_zero]
    simp [applyRule]
  | cons s R ih =>
    have hs : s < T.nS := hR s List.mem_cons_self
    refine Relation.ReflTransGen.head ?_ (ih (tail_bound hR))
    show (simStd T).step _ = some _
    have e : ((↑(erD T), ↑(tapeValS T (s :: R))) : ℤ × ℤ) =
        (↑(0 * MS T + erD T), ↑(tapeValS T R * MS T + (s + 1))) :=
      natPair_eq (by ring) (by rw [tapeValS_cons]; ring)
    rw [e, step_nat T _ _ _ _ (erD_lt T) (by have := nS_lt_MS T; omega), δS_er_succ hs]
    simp [applyRule]

/-- Phase 1: walking left from `(tapeValS L, tapeValS R · MS + glD)` and then erasing reaches
`(0, 0)`. -/
theorem cleanup_gl (L R : List ℕ) (hL : ∀ s ∈ L, s < T.nS) (hR : ∀ s ∈ R, s < T.nS) :
    StateTransition.Reaches (simStd T).step (↑(tapeValS T L), ↑(tapeValS T R * MS T + glD T))
      (0, 0) := by
  induction L generalizing R with
  | nil =>
    refine Relation.ReflTransGen.head ?_ (cleanup_er R hR)
    show (simStd T).step _ = some _
    have e : ((↑(tapeValS T []), ↑(tapeValS T R * MS T + glD T)) : ℤ × ℤ) =
        (↑(0 * MS T + 0), ↑(tapeValS T R * MS T + glD T)) := by simp
    rw [e, step_nat T _ _ _ _ (MS_pos T) (glD_lt T), δS_gl_zero]
    simp [applyRule]
  | cons s L ih =>
    have hs : s < T.nS := hL s List.mem_cons_self
    refine Relation.ReflTransGen.head ?_
      (ih (s :: R) (fun x hx => hL x (List.mem_cons_of_mem _ hx)) (cons_bound hs hR))
    show (simStd T).step _ = some _
    have e : ((↑(tapeValS T (s :: L)), ↑(tapeValS T R * MS T + glD T)) : ℤ × ℤ) =
        (↑(tapeValS T L * MS T + (s + 1)), ↑(tapeValS T R * MS T + glD T)) :=
      natPair_eq (by rw [tapeValS_cons]; ring) rfl
    have e2 : tapeValS T R * MS T ^ 2 + ((s + 1) * MS T + glD T) =
        tapeValS T (s :: R) * MS T + glD T := by
      rw [tapeValS_cons]; ring
    rw [e, step_nat T _ _ _ _ (by have := nS_lt_MS T; omega) (glD_lt T), δS_gl_succ hs]
    simp only [applyRule]
    rw [natPair_eq rfl e2]

/-- From a representation of a halted configuration the machine reaches `(0, 0)`. -/
theorem rep_halt {c : Turing.TM0.Cfg ℕ ℕ} {p : ℤ × ℤ} (hrep : Rep T c p) (hc : T.step c = none) :
    StateTransition.Reaches (simStd T).step p (0, 0) := by
  obtain ⟨q, tape⟩ := c
  obtain ⟨hq, L, R, d, hL, hR, hd, htape, hp⟩ := hrep
  simp only at hq htape hp
  subst htape
  have hδ : T.δ q (d - 1) = none := by
    simpa [StdTM.step] using hc
  have hcore := rep_core hq hd hp
  rw [stdRule_none hδ] at hcore
  have hh : d - 1 < T.nS := by have := T.nS_pos; omega
  refine Relation.ReflTransGen.head ?_ (cleanup_gl L ((d - 1) :: R) hL (cons_bound hh hR))
  show (simStd T).step p = some _
  have e2 : tapeValS T R * MS T ^ 2 + ((d - 1 + 1) * MS T + glD T) =
      tapeValS T ((d - 1) :: R) * MS T + glD T := by rw [tapeValS_cons]; ring
  rw [hcore]
  simp only [applyRule]
  rw [natPair_eq rfl e2]

/-! ### Assembling with the refinement API -/

variable (T) in
/-- Running configurations are represented; halted ones correspond to `(0, 0)`. -/
def trRel (c : Turing.TM0.Cfg ℕ ℕ) (p : ℤ × ℤ) : Prop :=
  (T.step c ≠ none ∧ Rep T c p) ∨ (T.step c = none ∧ p = (0, 0))

variable (T) in
theorem respects : StateTransition.Respects T.step (simStd T).step (trRel T) := by
  intro c p hcp
  rcases hc : T.step c with _ | c'
  · show (simStd T).step p = none
    rcases hcp with ⟨hne, _⟩ | ⟨_, rfl⟩
    · exact absurd hc hne
    · exact (simStd T).step_zero
  · show ∃ b₂, trRel T c' b₂ ∧ StateTransition.Reaches₁ (simStd T).step p b₂
    rcases hcp with ⟨_, hrep⟩ | ⟨h0, _⟩
    · obtain ⟨p', hrep', hreach⟩ := rep_step hrep hc
      by_cases h' : T.step c' = none
      · exact ⟨(0, 0), Or.inr ⟨h', rfl⟩, Relation.TransGen.trans_left hreach (rep_halt hrep' h')⟩
      · exact ⟨p', Or.inl ⟨h', hrep'⟩, hreach⟩
    · rw [h0] at hc
      cases hc

variable (T) in
theorem rep_init (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    Rep T (Turing.TM0.init l) (↑(stD T 0), ↑(tapeValS T l)) := by
  refine ⟨T.nQ_pos, [], l.tail, hdD l, by simp, tail_bound hl, hdD_le hl, ?_, Or.inl ?_⟩
  · simp [Turing.TM0.init, Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.Tape.mk', headI_eq]
  · exact natPair_eq (by simp; rfl) (tapeValS_eq T l)

/-- **Theorem C**: the modular machine `simStd T` reaches `(0, 0)` from the configuration of the
tape `l` iff the standard machine `T` halts on `l`. -/
theorem simStd_halts_iff (T : StdTM) (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    ((↑(stD T 0), ↑(tapeValS T l)) : ℤ × ℤ) ∈ (simStd T).Halting ↔ T.Halts l := by
  have hrep := rep_init T l hl
  show StateTransition.Reaches (simStd T).step _ (0, 0) ↔
    (StateTransition.eval T.step (Turing.TM0.init l)).Dom
  by_cases h0 : T.step (Turing.TM0.init l) = none
  · constructor
    · intro _
      exact Part.dom_iff_mem.2 ⟨_, StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, h0⟩⟩
    · intro _
      exact rep_halt hrep h0
  · have htr : trRel T (Turing.TM0.init l) (↑(stD T 0), ↑(tapeValS T l)) := Or.inl ⟨h0, hrep⟩
    constructor
    · intro h
      have hmem : ((0, 0) : ℤ × ℤ) ∈
          StateTransition.eval (simStd T).step (↑(stD T 0), ↑(tapeValS T l)) :=
        StateTransition.mem_eval.2 ⟨h, (simStd T).step_zero⟩
      exact (StateTransition.tr_eval_dom (respects T) htr).1 (Part.dom_iff_mem.2 ⟨_, hmem⟩)
    · intro h
      obtain ⟨b₁, hb₁⟩ := Part.dom_iff_mem.1 h
      obtain ⟨b₂, hb₂, hb₂'⟩ := StateTransition.tr_eval (respects T) htr hb₁
      have hstop := (StateTransition.mem_eval.1 hb₁).2
      rcases hb₂ with ⟨hne, _⟩ | ⟨_, rfl⟩
      · exact absurd hstop hne
      · exact (StateTransition.mem_eval.1 hb₂').1

/-! ### The number of quadruples -/

section Quads

variable (T)

/-- The digit pairs on which `δS T` is defined (its four cases, digit names unfolded). -/
def DefdS (a b : ℕ) : Prop :=
  (T.nS < a ∧ a < T.nS + 1 + T.nQ ∧ b ≤ T.nS) ∨
  (a ≤ T.nS ∧ T.nS < b ∧ b < T.nS + 1 + T.nQ) ∨
  (a ≤ T.nS ∧ b = T.nS + 1 + T.nQ) ∨
  (a = T.nS + 2 + T.nQ ∧ b ≤ T.nS)

instance (a b : ℕ) : Decidable (DefdS T a b) := by unfold DefdS; infer_instance

theorem stdRule_isSome (q d : ℕ) : (stdRule T q d).isSome = true := by
  unfold stdRule
  split <;> rfl

theorem isSome_δS (a b : ℕ) : (δS T a b).isSome = decide (DefdS T a b) := by
  have hs := stdRule_isSome T
  unfold δS DefdS
  simp only [glD, erD]
  split_ifs <;> simp_all

/-- The digits `0 … MS-1` in four blocks: symbols, states, `glD`, `erD`. -/
theorem range_MS_split : List.range (MS T) =
    List.range' 0 (T.nS + 1) ++ List.range' (T.nS + 1) T.nQ ++
      List.range' (T.nS + 1 + T.nQ) 1 ++ List.range' (T.nS + 2 + T.nQ) 1 := by
  have h1 := List.range'_append (s := 0) (m := T.nS + 1) (n := T.nQ) (step := 1)
  have h3 := List.range'_append (s := 0) (m := T.nS + 1 + T.nQ) (n := 1) (step := 1)
  have h4 := List.range'_append (s := 0) (m := T.nS + 1 + T.nQ + 1) (n := 1) (step := 1)
  simp only [Nat.zero_add, Nat.one_mul] at h1 h3 h4
  rw [h1, h3, show T.nS + 2 + T.nQ = T.nS + 1 + T.nQ + 1 by ring, h4, List.range_eq_range']
  congr 1
  simp only [MS]; ring

theorem rowCountS (a : ℕ) : (List.range (MS T)).countP (fun b => (δS T a b).isSome) =
    if a ≤ T.nS then T.nQ + 1
    else if a < T.nS + 1 + T.nQ then T.nS + 1
    else if a = T.nS + 2 + T.nQ then T.nS + 1 else 0 := by
  simp only [range_MS_split, List.countP_append, isSome_δS]
  split_ifs with h1 h2 h3
  · rw [Exec.countP_range'_none (by intro x _ _; simp only [DefdS, decide_eq_false_iff_not]; omega),
      Exec.countP_range'_all (by intro x _ _; simp only [DefdS, decide_eq_true_eq]; omega),
      Exec.countP_range'_all (by intro x _ _; simp only [DefdS, decide_eq_true_eq]; omega),
      Exec.countP_range'_none (by intro x _ _; simp only [DefdS, decide_eq_false_iff_not]; omega)]
    omega
  · rw [Exec.countP_range'_all (by intro x _ _; simp only [DefdS, decide_eq_true_eq]; omega),
      Exec.countP_range'_none (by intro x _ _; simp only [DefdS, decide_eq_false_iff_not]; omega),
      Exec.countP_range'_none (by intro x _ _; simp only [DefdS, decide_eq_false_iff_not]; omega),
      Exec.countP_range'_none (by intro x _ _; simp only [DefdS, decide_eq_false_iff_not]; omega)]
  · rw [Exec.countP_range'_all (by intro x _ _; simp only [DefdS, decide_eq_true_eq]; omega),
      Exec.countP_range'_none (by intro x _ _; simp only [DefdS, decide_eq_false_iff_not]; omega),
      Exec.countP_range'_none (by intro x _ _; simp only [DefdS, decide_eq_false_iff_not]; omega),
      Exec.countP_range'_none (by intro x _ _; simp only [DefdS, decide_eq_false_iff_not]; omega)]
  · rw [Exec.countP_range'_none (by intro x _ _; simp only [DefdS, decide_eq_false_iff_not]; omega),
      Exec.countP_range'_none (by intro x _ _; simp only [DefdS, decide_eq_false_iff_not]; omega),
      Exec.countP_range'_none (by intro x _ _; simp only [DefdS, decide_eq_false_iff_not]; omega),
      Exec.countP_range'_none (by intro x _ _; simp only [DefdS, decide_eq_false_iff_not]; omega)]

/-- **Number of quadruples** of `simStd T`: `nQ (nS + 1)` normal and mirrored rules each, and
`nS + 1` rules each for the two cleanup phases. -/
theorem simStd_quads_length : (simStd T).quads.length = (2 * T.nQ + 2) * (T.nS + 1) := by
  have hrow := rowCountS T
  simp only [ModMachine.quads, List.length_filterMap_eq_countP, Option.isSome_map, SProd.sprod,
    List.product, List.countP_flatMap, Function.comp_def, List.countP_map]
  show ((List.range (MS T)).map fun a => (List.range (MS T)).countP fun b => (δS T a b).isSome).sum
    = _
  simp only [hrow]
  rw [range_MS_split]
  simp only [List.map_append, List.sum_append]
  rw [Exec.sum_range'_const (c := T.nQ + 1) (by intro x _ _; rw [if_pos (by omega)]),
    Exec.sum_range'_const (c := T.nS + 1)
      (by intro x _ _; rw [if_neg (by omega), if_pos (by omega)]),
    Exec.sum_range'_const (c := 0)
      (by intro x _ _; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]),
    Exec.sum_range'_const (c := T.nS + 1)
      (by intro x _ _; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])]
  ring

end Quads

end StdSim

/-
Axiom check (`lean/scratch-SC/Axioms2.lean`, 2026-11-30): `simStd_halts_iff`, `simStd_quads_length`,
`rep_step` depend on [propext, Classical.choice, Quot.sound].
-/

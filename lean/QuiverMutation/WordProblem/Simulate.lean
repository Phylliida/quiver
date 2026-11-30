import QuiverMutation.WordProblem.Defs
import QuiverMutation.WordProblem.ModMachine

/-!
# Simulating a TM0 machine by a modular machine, with cleanup

Milestone N3 of `docs/tang-undecidability/BLUEPRINT-N.md`, §2.3–2.5.

Given `T : UnivTable` (states `< nQ`, symbols `< nS`), `simMachine T` is a modular machine with
modulus `M = nS + 2 nQ + 3` and digit layout

| digit | meaning |
|---|---|
| `0` | virgin cell (reads as blank) |
| `s + 1` (`s < nS`) | cell holding symbol `s` |
| `stD q = nS + 1 + q` | TM state `q` |
| `bkD q = nS + 1 + nQ + q` | "back" state after a write |
| `glD = nS + 1 + 2 nQ` | cleanup phase 1 (walk left) |
| `erD = nS + 2 + 2 nQ` | cleanup phase 2 (erase rightwards) |

A TM0 configuration `⟨q, ⟨d - 1, mk L, mk R⟩⟩` is represented by
`(tapeVal L · M + stD q, tapeVal R · M + d)` (normal form) or `(tapeVal L · M + d, tapeVal R · M + stD q)`
(mirrored form). A move step is one modular step, a write step is two. When the TM halts, the cleanup
walks to the left end and erases everything, ending exactly at `(0, 0)`.

Main result: `sim_halts_iff`.
-/

namespace WordProblem

variable (T : UnivTable)

/-! ### Digits and tape values -/

/-- The modulus. -/
def M : ℕ := T.nS + 2 * T.nQ + 3
/-- Digit of TM state `q`. -/
def stD (q : ℕ) : ℕ := T.nS + 1 + q
/-- Digit of the "back" state `q` (after a write, step left into state `q`). -/
def bkD (q : ℕ) : ℕ := T.nS + 1 + T.nQ + q
/-- Cleanup phase 1: walk left to the left end. -/
def glD : ℕ := T.nS + 1 + 2 * T.nQ
/-- Cleanup phase 2: erase rightwards. -/
def erD : ℕ := T.nS + 2 + 2 * T.nQ

/-- Base-`M` value of a list of symbols, symbol `s` as digit `s + 1`, first element least
significant. -/
def tapeVal (L : List ℕ) : ℕ := L.foldr (fun s acc => s + 1 + M T * acc) 0

/-- The bottom digit of `tapeVal L`: `0` for `[]`, `s + 1` for `s :: _`. -/
def hdD : List ℕ → ℕ
  | [] => 0
  | s :: _ => s + 1

/-- The table entry for TM state `q` reading head digit `d` (symbol `d - 1`). -/
def stateRule (q d : ℕ) : Option (ℕ × Turing.Dir) :=
  match T.δ q (d - 1) with
  | none => some ((d - 1 + 1) * M T + glD T, .left)
  | some (q', .move dir) => some ((d - 1 + 1) * M T + stD T q', dir)
  | some (q', .write s') => some ((s' + 1) * M T + bkD T q', .right)

/-- The modular machine table. -/
def δ (a b : ℕ) : Option (ℕ × Turing.Dir) :=
  if T.nS < a ∧ a < T.nS + 1 + T.nQ ∧ b ≤ T.nS then stateRule T (a - (T.nS + 1)) b
  else if a ≤ T.nS ∧ T.nS < b ∧ b < T.nS + 1 + T.nQ then stateRule T (b - (T.nS + 1)) a
  else if T.nS + 1 + T.nQ ≤ a ∧ a < glD T ∧ b ≤ T.nS then
    some ((b - 1 + 1) * M T + stD T (a - (T.nS + 1 + T.nQ)), .left)
  else if a ≤ T.nS ∧ b = glD T then
    (if a = 0 then some (erD T, .right) else some (a * M T + glD T, .left))
  else if a = erD T ∧ b ≤ T.nS then
    (if b = 0 then some (0, .right) else some (erD T, .right))
  else none

/-- Arithmetic on digits: unfold the digit definitions and call `omega`. -/
local macro "dig" : tactic =>
  `(tactic| first
    | omega
    | ((try simp only [glD, erD, stD, bkD, M, and_true, true_and] at *) <;> omega))

theorem δ_zero_zero : δ T 0 0 = none := by
  unfold δ
  split_ifs <;> first | (exfalso; dig) | rfl

theorem M_pos : 0 < M T := by dig

/-- The simulating modular machine (computable in `T`). -/
def simMachine : ModMachine where
  M := M T
  δ := δ T
  M_pos := M_pos T
  δ00 := δ_zero_zero T

theorem nS_lt_M : T.nS < M T := by dig
theorem stD_lt {q : ℕ} (hq : q < T.nQ) : stD T q < M T := by dig
theorem bkD_lt {q : ℕ} (hq : q < T.nQ) : bkD T q < M T := by dig
theorem glD_lt : glD T < M T := by dig
theorem erD_lt : erD T < M T := by dig

@[simp] theorem tapeVal_nil : tapeVal T [] = 0 := rfl

theorem tapeVal_cons (s : ℕ) (L : List ℕ) : tapeVal T (s :: L) = s + 1 + M T * tapeVal T L := rfl

theorem tapeVal_eq (L : List ℕ) : tapeVal T L = tapeVal T L.tail * M T + hdD L := by
  cases L with
  | nil => simp [hdD]
  | cons s L => rw [tapeVal_cons, List.tail_cons, hdD]; ring

theorem headI_eq (L : List ℕ) : L.headI = hdD L - 1 := by
  cases L with
  | nil => rfl
  | cons s L => simp [hdD]

theorem hdD_eq_zero (L : List ℕ) : hdD L = 0 ↔ L = [] := by
  cases L <;> simp [hdD]

variable {T} in
theorem hdD_le {L : List ℕ} (hL : ∀ s ∈ L, s < T.nS) : hdD L ≤ T.nS := by
  cases L with
  | nil => exact Nat.zero_le _
  | cons s L => exact hL s List.mem_cons_self

variable {T} in
theorem headI_lt {R : List ℕ} (hR : ∀ s ∈ R, s < T.nS) : R.headI < T.nS := by
  cases R with
  | nil => exact T.nS_pos
  | cons s R => exact hR s List.mem_cons_self

theorem mk_headI_tail (R : List ℕ) :
    Turing.ListBlank.mk (R.headI :: R.tail) = Turing.ListBlank.mk R :=
  Turing.ListBlank.cons_head_tail (Turing.ListBlank.mk R)

/-! ### One modular step on digit-split configurations -/

/-- **digit_split**: `(x M + d) mod M = d` and `(x M + d) div M = x` for `d < M`. -/
theorem digit_split (x a : ℕ) (ha : a < M T) :
    ((x * M T + a : ℕ) : ℤ) % (M T : ℤ) = a ∧ ((x * M T + a : ℕ) : ℤ) / (M T : ℤ) = x := by
  have hM0 : ((M T : ℕ) : ℤ) ≠ 0 := by have := M_pos T; omega
  have e : ((x * M T + a : ℕ) : ℤ) = a + (M T : ℤ) * x := by push_cast; ring
  rw [e]
  constructor
  · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha)]
  · rw [Int.add_mul_ediv_left _ _ hM0, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast ha),
      zero_add]

/-- The effect of a table entry on `(x M + a, y M + b)`. -/
def applyRule (x y : ℕ) : Option (ℕ × Turing.Dir) → Option (ℤ × ℤ)
  | none => none
  | some (c, .right) => some ((x * M T ^ 2 + c : ℕ), (y : ℤ))
  | some (c, .left) => some ((x : ℤ), (y * M T ^ 2 + c : ℕ))

theorem step_nat (x y a b : ℕ) (ha : a < M T) (hb : b < M T) :
    (simMachine T).step (((x * M T + a : ℕ) : ℤ), ((y * M T + b : ℕ) : ℤ)) =
      applyRule T x y (δ T a b) := by
  obtain ⟨e1, f1⟩ := digit_split T x a ha
  obtain ⟨e2, f2⟩ := digit_split T y b hb
  simp only [ModMachine.step, simMachine, e1, e2, f1, f2, Int.toNat_natCast]
  rcases δ T a b with _ | ⟨c, _ | _⟩
  · rfl
  · simp [applyRule]
  · simp [applyRule]

/-! ### Evaluating the table -/

section Table

variable {T}

theorem δ_normal {q d : ℕ} (hq : q < T.nQ) (hd : d ≤ T.nS) : δ T (stD T q) d = stateRule T q d := by
  have e : stD T q - (T.nS + 1) = q := by dig
  unfold δ
  split_ifs <;> first | (exfalso; dig) | rw [e]

theorem δ_mirror {q d : ℕ} (hq : q < T.nQ) (hd : d ≤ T.nS) : δ T d (stD T q) = stateRule T q d := by
  have e : stD T q - (T.nS + 1) = q := by dig
  unfold δ
  split_ifs <;> first | (exfalso; dig) | rw [e]

theorem δ_back {q b : ℕ} (hq : q < T.nQ) (hb : b ≤ T.nS) :
    δ T (bkD T q) b = some ((b - 1 + 1) * M T + stD T q, .left) := by
  have e : bkD T q - (T.nS + 1 + T.nQ) = q := by dig
  unfold δ
  split_ifs <;> first | (exfalso; dig) | rw [e]

theorem δ_gl_zero : δ T 0 (glD T) = some (erD T, .right) := by
  unfold δ
  split_ifs <;> first | (exfalso; dig) | rfl

theorem δ_gl_succ {s : ℕ} (hs : s < T.nS) :
    δ T (s + 1) (glD T) = some ((s + 1) * M T + glD T, .left) := by
  unfold δ
  split_ifs <;> first | (exfalso; dig) | rfl

theorem δ_er_zero : δ T (erD T) 0 = some (0, .right) := by
  unfold δ
  split_ifs <;> first | (exfalso; dig) | rfl

theorem δ_er_succ {s : ℕ} (hs : s < T.nS) : δ T (erD T) (s + 1) = some (erD T, .right) := by
  unfold δ
  split_ifs <;> first | (exfalso; dig) | rfl

theorem stateRule_none {q d : ℕ} (h : T.δ q (d - 1) = none) :
    stateRule T q d = some ((d - 1 + 1) * M T + glD T, .left) := by
  simp [stateRule, h]

theorem stateRule_move {q d q' : ℕ} {dir : Turing.Dir}
    (h : T.δ q (d - 1) = some (q', .move dir)) :
    stateRule T q d = some ((d - 1 + 1) * M T + stD T q', dir) := by
  simp [stateRule, h]

theorem stateRule_write {q d q' s' : ℕ} (h : T.δ q (d - 1) = some (q', .write s')) :
    stateRule T q d = some ((s' + 1) * M T + bkD T q', .right) := by
  simp [stateRule, h]

end Table

/-! ### The representation relation -/

/-- `p` represents the TM0 configuration `c` (normal or mirrored form). -/
def Rep (c : Turing.TM0.Cfg ℕ ℕ) (p : ℤ × ℤ) : Prop :=
  c.q < T.nQ ∧ ∃ (L R : List ℕ) (d : ℕ), (∀ s ∈ L, s < T.nS) ∧ (∀ s ∈ R, s < T.nS) ∧ d ≤ T.nS ∧
    c.Tape = ⟨d - 1, Turing.ListBlank.mk L, Turing.ListBlank.mk R⟩ ∧
    (p = (↑(tapeVal T L * M T + stD T c.q), ↑(tapeVal T R * M T + d)) ∨
     p = (↑(tapeVal T L * M T + d), ↑(tapeVal T R * M T + stD T c.q)))

variable {T}

/-- **rep_core**: in both forms, one modular step applies `stateRule q d` to
`(tapeVal L, tapeVal R)`. -/
theorem rep_core {q d : ℕ} {L R : List ℕ} (hq : q < T.nQ) (hd : d ≤ T.nS) {p : ℤ × ℤ}
    (hp : p = (↑(tapeVal T L * M T + stD T q), ↑(tapeVal T R * M T + d)) ∨
      p = (↑(tapeVal T L * M T + d), ↑(tapeVal T R * M T + stD T q))) :
    (simMachine T).step p = applyRule T (tapeVal T L) (tapeVal T R) (stateRule T q d) := by
  have hdM : d < M T := lt_of_le_of_lt hd (nS_lt_M T)
  rcases hp with rfl | rfl
  · rw [step_nat T _ _ _ _ (stD_lt T hq) hdM, δ_normal hq hd]
  · rw [step_nat T _ _ _ _ hdM (stD_lt T hq), δ_mirror hq hd]

theorem cons_bound {s : ℕ} {L : List ℕ} (hs : s < T.nS) (hL : ∀ s ∈ L, s < T.nS) :
    ∀ x ∈ s :: L, x < T.nS := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hs
  · exact hL x hx

theorem tail_bound {L : List ℕ} (hL : ∀ s ∈ L, s < T.nS) : ∀ x ∈ L.tail, x < T.nS :=
  fun x hx => hL x (List.mem_of_mem_tail hx)

theorem natPair_eq {a b c d : ℕ} (h1 : a = c) (h2 : b = d) :
    (((a : ℤ), (b : ℤ)) : ℤ × ℤ) = ((c : ℤ), (d : ℤ)) := by
  subst h1; subst h2; rfl

/-- **rep_step**: a TM0 step is simulated by one or two modular steps. -/
theorem rep_step {c c' : Turing.TM0.Cfg ℕ ℕ} {p : ℤ × ℤ} (hrep : Rep T c p)
    (hc : Turing.TM0.step T.δ c = some c') :
    ∃ p', Rep T c' p' ∧ StateTransition.Reaches₁ (simMachine T).step p p' := by
  obtain ⟨q, tape⟩ := c
  obtain ⟨hq, L, R, d, hL, hR, hd, htape, hp⟩ := hrep
  simp only at hq htape hp
  subst htape
  have hcore := rep_core hq hd hp
  have hh : d - 1 < T.nS := by have := T.nS_pos; omega
  rcases hδ : T.δ q (d - 1) with _ | ⟨q', st⟩
  · simp [Turing.TM0.step, hδ] at hc
  · obtain ⟨hq', hst⟩ := T.δ_bound q (d - 1) q' st hδ
    simp only [Turing.TM0.step, hδ, Option.map_some, Option.some.injEq] at hc
    subst hc
    cases st with
    | move dir =>
      rw [stateRule_move hδ] at hcore
      cases dir with
      | left =>
        refine ⟨((tapeVal T L.tail * M T + hdD L : ℕ), (tapeVal T ((d - 1) :: R) * M T + stD T q' : ℕ)),
          ⟨hq', L.tail, (d - 1) :: R, hdD L, tail_bound hL, cons_bound hh hR, hdD_le hL, ?_,
            Or.inr rfl⟩, ?_⟩
        · simp [Turing.Tape.move, headI_eq]
        · apply Relation.TransGen.single
          show (simMachine T).step p = some _
          have e2 : tapeVal T R * M T ^ 2 + ((d - 1 + 1) * M T + stD T q') =
              tapeVal T ((d - 1) :: R) * M T + stD T q' := by rw [tapeVal_cons]; ring
          rw [hcore]
          simp only [applyRule]
          rw [natPair_eq (tapeVal_eq T L) e2]
      | right =>
        refine ⟨((tapeVal T ((d - 1) :: L) * M T + stD T q' : ℕ), (tapeVal T R.tail * M T + hdD R : ℕ)),
          ⟨hq', (d - 1) :: L, R.tail, hdD R, cons_bound hh hL, tail_bound hR, hdD_le hR, ?_,
            Or.inl rfl⟩, ?_⟩
        · simp [Turing.Tape.move, headI_eq]
        · apply Relation.TransGen.single
          show (simMachine T).step p = some _
          have e1 : tapeVal T L * M T ^ 2 + ((d - 1 + 1) * M T + stD T q') =
              tapeVal T ((d - 1) :: L) * M T + stD T q' := by rw [tapeVal_cons]; ring
          rw [hcore]
          simp only [applyRule]
          rw [natPair_eq e1 (tapeVal_eq T R)]
    | write s' =>
      have hs' : s' < T.nS := hst s' rfl
      rw [stateRule_write hδ] at hcore
      refine ⟨((tapeVal T L * M T + (s' + 1) : ℕ), (tapeVal T (R.headI :: R.tail) * M T + stD T q' : ℕ)),
        ⟨hq', L, R.headI :: R.tail, s' + 1, hL, cons_bound (headI_lt hR) (tail_bound hR),
          by omega, ?_, Or.inr rfl⟩, ?_⟩
      · simp [Turing.Tape.write, mk_headI_tail]
      · have e1 : tapeVal T L * M T ^ 2 + ((s' + 1) * M T + bkD T q') =
            tapeVal T (s' :: L) * M T + bkD T q' := by rw [tapeVal_cons]; ring
        have h1 : (simMachine T).step p =
            some (((tapeVal T (s' :: L) * M T + bkD T q' : ℕ) : ℤ),
              ((tapeVal T R.tail * M T + hdD R : ℕ) : ℤ)) := by
          rw [hcore]
          simp only [applyRule]
          rw [natPair_eq e1 (tapeVal_eq T R)]
        have e2 : tapeVal T (s' :: L) = tapeVal T L * M T + (s' + 1) := by rw [tapeVal_cons]; ring
        have e3 : tapeVal T R.tail * M T ^ 2 + ((hdD R - 1 + 1) * M T + stD T q') =
            tapeVal T (R.headI :: R.tail) * M T + stD T q' := by rw [tapeVal_cons, headI_eq]; ring
        have h2 : (simMachine T).step
            (((tapeVal T (s' :: L) * M T + bkD T q' : ℕ) : ℤ), ((tapeVal T R.tail * M T + hdD R : ℕ) : ℤ)) =
            some (((tapeVal T L * M T + (s' + 1) : ℕ) : ℤ),
              ((tapeVal T (R.headI :: R.tail) * M T + stD T q' : ℕ) : ℤ)) := by
          rw [step_nat T _ _ _ _ (bkD_lt T hq') (lt_of_le_of_lt (hdD_le hR) (nS_lt_M T)),
            δ_back hq' (hdD_le hR)]
          simp only [applyRule]
          rw [natPair_eq e2 e3]
        exact Relation.TransGen.head h1 (Relation.TransGen.single h2)

/-! ### Cleanup -/

/-- Phase 2: erasing rightwards from `(erD, tapeVal R)` reaches `(0, 0)`. -/
theorem cleanup_er (R : List ℕ) (hR : ∀ s ∈ R, s < T.nS) :
    StateTransition.Reaches (simMachine T).step (↑(erD T), ↑(tapeVal T R)) (0, 0) := by
  induction R with
  | nil =>
    apply Relation.ReflTransGen.single
    show (simMachine T).step _ = some _
    have e : ((↑(erD T), ↑(tapeVal T [])) : ℤ × ℤ) = (↑(0 * M T + erD T), ↑(0 * M T + 0)) := by simp
    rw [e, step_nat T _ _ _ _ (erD_lt T) (M_pos T), δ_er_zero]
    simp [applyRule]
  | cons s R ih =>
    have hs : s < T.nS := hR s List.mem_cons_self
    refine Relation.ReflTransGen.head ?_ (ih (tail_bound hR))
    show (simMachine T).step _ = some _
    have e : ((↑(erD T), ↑(tapeVal T (s :: R))) : ℤ × ℤ) =
        (↑(0 * M T + erD T), ↑(tapeVal T R * M T + (s + 1))) :=
      natPair_eq (by ring) (by rw [tapeVal_cons]; ring)
    rw [e, step_nat T _ _ _ _ (erD_lt T) (by have := nS_lt_M T; omega), δ_er_succ hs]
    simp [applyRule]

/-- Phase 1: walking left from `(tapeVal L, tapeVal R · M + glD)` and then erasing reaches `(0, 0)`. -/
theorem cleanup_gl (L R : List ℕ) (hL : ∀ s ∈ L, s < T.nS) (hR : ∀ s ∈ R, s < T.nS) :
    StateTransition.Reaches (simMachine T).step (↑(tapeVal T L), ↑(tapeVal T R * M T + glD T))
      (0, 0) := by
  induction L generalizing R with
  | nil =>
    refine Relation.ReflTransGen.head ?_ (cleanup_er R hR)
    show (simMachine T).step _ = some _
    have e : ((↑(tapeVal T []), ↑(tapeVal T R * M T + glD T)) : ℤ × ℤ) =
        (↑(0 * M T + 0), ↑(tapeVal T R * M T + glD T)) := by simp
    rw [e, step_nat T _ _ _ _ (M_pos T) (glD_lt T), δ_gl_zero]
    simp [applyRule]
  | cons s L ih =>
    have hs : s < T.nS := hL s List.mem_cons_self
    refine Relation.ReflTransGen.head ?_
      (ih (s :: R) (fun x hx => hL x (List.mem_cons_of_mem _ hx)) (cons_bound hs hR))
    show (simMachine T).step _ = some _
    have e : ((↑(tapeVal T (s :: L)), ↑(tapeVal T R * M T + glD T)) : ℤ × ℤ) =
        (↑(tapeVal T L * M T + (s + 1)), ↑(tapeVal T R * M T + glD T)) :=
      natPair_eq (by rw [tapeVal_cons]; ring) rfl
    have e2 : tapeVal T R * M T ^ 2 + ((s + 1) * M T + glD T) = tapeVal T (s :: R) * M T + glD T := by
      rw [tapeVal_cons]; ring
    rw [e, step_nat T _ _ _ _ (by have := nS_lt_M T; omega) (glD_lt T), δ_gl_succ hs]
    simp only [applyRule]
    rw [natPair_eq rfl e2]

/-- **rep_halt**: from a representation of a halted configuration the machine reaches `(0, 0)`. -/
theorem rep_halt {c : Turing.TM0.Cfg ℕ ℕ} {p : ℤ × ℤ} (hrep : Rep T c p)
    (hc : Turing.TM0.step T.δ c = none) :
    StateTransition.Reaches (simMachine T).step p (0, 0) := by
  obtain ⟨q, tape⟩ := c
  obtain ⟨hq, L, R, d, hL, hR, hd, htape, hp⟩ := hrep
  simp only at hq htape hp
  subst htape
  have hδ : T.δ q (d - 1) = none := by
    simpa [Turing.TM0.step] using hc
  have hcore := rep_core hq hd hp
  rw [stateRule_none hδ] at hcore
  have hh : d - 1 < T.nS := by have := T.nS_pos; omega
  refine Relation.ReflTransGen.head ?_ (cleanup_gl L ((d - 1) :: R) hL (cons_bound hh hR))
  show (simMachine T).step p = some _
  have e2 : tapeVal T R * M T ^ 2 + ((d - 1 + 1) * M T + glD T) =
      tapeVal T ((d - 1) :: R) * M T + glD T := by rw [tapeVal_cons]; ring
  rw [hcore]
  simp only [applyRule]
  rw [natPair_eq rfl e2]

/-! ### Assembling with the refinement API -/

variable (T) in
/-- Running TM configurations are represented; halted ones correspond to `(0, 0)`. -/
def trRel (c : Turing.TM0.Cfg ℕ ℕ) (p : ℤ × ℤ) : Prop :=
  (Turing.TM0.step T.δ c ≠ none ∧ Rep T c p) ∨ (Turing.TM0.step T.δ c = none ∧ p = (0, 0))

variable (T) in
theorem respects :
    StateTransition.Respects (Turing.TM0.step T.δ) (simMachine T).step (trRel T) := by
  intro c p hcp
  rcases hc : Turing.TM0.step T.δ c with _ | c'
  · show (simMachine T).step p = none
    rcases hcp with ⟨hne, _⟩ | ⟨_, rfl⟩
    · exact absurd hc hne
    · exact (simMachine T).step_zero
  · show ∃ b₂, trRel T c' b₂ ∧ StateTransition.Reaches₁ (simMachine T).step p b₂
    rcases hcp with ⟨_, hrep⟩ | ⟨h0, _⟩
    · obtain ⟨p', hrep', hreach⟩ := rep_step hrep hc
      by_cases h' : Turing.TM0.step T.δ c' = none
      · exact ⟨(0, 0), Or.inr ⟨h', rfl⟩, Relation.TransGen.trans_left hreach (rep_halt hrep' h')⟩
      · exact ⟨p', Or.inl ⟨h', hrep'⟩, hreach⟩
    · rw [h0] at hc
      cases hc

variable (T) in
theorem rep_init (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    Rep T (Turing.TM0.init l) (↑(stD T 0), ↑(tapeVal T l)) := by
  refine ⟨T.nQ_pos, [], l.tail, hdD l, by simp, tail_bound hl, hdD_le hl, ?_, Or.inl ?_⟩
  · simp [Turing.TM0.init, Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.Tape.mk', headI_eq]
  · exact natPair_eq (by simp; rfl) (tapeVal_eq T l)

/-- **Main theorem of N3.** -/
theorem sim_halts_iff (T : UnivTable) (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    ((↑(stD T 0), ↑(tapeVal T l)) : ℤ × ℤ) ∈ (simMachine T).Halting ↔ T.Halts l := by
  have hrep := rep_init T l hl
  show StateTransition.Reaches (simMachine T).step _ (0, 0) ↔
    (StateTransition.eval (Turing.TM0.step T.δ) (Turing.TM0.init l)).Dom
  by_cases h0 : Turing.TM0.step T.δ (Turing.TM0.init l) = none
  · constructor
    · intro _
      exact Part.dom_iff_mem.2 ⟨_, StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, h0⟩⟩
    · intro _
      exact rep_halt hrep h0
  · have htr : trRel T (Turing.TM0.init l) (↑(stD T 0), ↑(tapeVal T l)) := Or.inl ⟨h0, hrep⟩
    constructor
    · intro h
      have hmem : ((0, 0) : ℤ × ℤ) ∈ StateTransition.eval (simMachine T).step (↑(stD T 0), ↑(tapeVal T l)) :=
        StateTransition.mem_eval.2 ⟨h, (simMachine T).step_zero⟩
      exact (StateTransition.tr_eval_dom (respects T) htr).1 (Part.dom_iff_mem.2 ⟨_, hmem⟩)
    · intro h
      obtain ⟨b₁, hb₁⟩ := Part.dom_iff_mem.1 h
      obtain ⟨b₂, hb₂, hb₂'⟩ := StateTransition.tr_eval (respects T) htr hb₁
      have hstop := (StateTransition.mem_eval.1 hb₁).2
      rcases hb₂ with ⟨hne, _⟩ | ⟨_, rfl⟩
      · exact absurd hstop hne
      · exact (StateTransition.mem_eval.1 hb₂').1

/-- Input tapes are bounded by `nS`. -/
theorem input_lt (T : UnivTable) (m : ℕ) : ∀ s ∈ T.input m, s < T.nS := by
  intro s hs
  simp only [UnivTable.input, List.mem_cons, List.mem_reverse, List.mem_map] at hs
  rcases hs with rfl | ⟨b, _, rfl⟩
  · exact T.d₀_lt
  · cases b
    · exact T.dBit0_lt
    · exact T.dBit1_lt

end WordProblem

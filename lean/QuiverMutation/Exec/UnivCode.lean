import QuiverMutation.Exec.TPLib
import QuiverMutation.Exec.PCMachine

/-!
# An explicit universal `ToPartrec` program (milestone E3)

Milestone E3 of `docs/executable/BLUEPRINT-E.md`, §1.2(iii). `univCodeE` interprets
`Nat.Partrec.Code` programs given by their Mathlib code number, by running the continuation
machine `Exec.PC.step` of E2 inside one `Code.fix` loop.

* Serialisation `ser : PC.Cfg → List ℕ`:
  `eval c n k ↦ 0 :: n :: encode c :: serK k` (input before code), `ret k x ↦ 1 :: x :: serK k`,
  `halt x ↦ [2, x]`; frames `serK`: `halt ↦ []`, `pair₁ cg n ↦ 1, enc cg, n`, `pair₂ x ↦ 2, x`,
  `comp cf ↦ 3, enc cf`, `prec cg a y d ↦ 4, enc cg, a, y, d`, `rfind cf a s ↦ 5, enc cf, a, s`
  (each followed by the rest). The tag of the empty stack reads as `0`, the tag of `halt`.
* The step body `body = caseN [evalB, retB] zero'` dispatches on the mode.
  - `eval` mode: a pre-step computes `unpair n` once (`preE`); the code number is decoded by
    `caseNs` (tags `0..3`; larger numbers arrive as `encode c - 4`) and, for composite codes, by one
    `divmod4C` loop and one `unpairC` (`preC`); each branch is one stack operation `pushOp`.
  - `ret` mode: dispatch on the frame tag; each branch is one `pushOp` (two for `prec`/`rfind`,
    which first `case` on the counter / the test value). All pairings are done by one shared
    loop `post` (the head counts the pending pairings; operands are an RPN stack), so `pairC`
    occurs once.
  Simulation: `body_step : step s = some s' → body.eval (ser s) = pure (1 :: ser s')`,
  `body_halt : body.eval [2, x] = pure [0, x]`; then `fix_body_eval` via `fix_eval_machine`.
* `univCodeE := comp (fix body) init` with `init [m] = [0, m.unpair.2, m.unpair.1]`, and
  `univCodeE_eval : univCodeE.eval [m] = pure <$> U m`, where `U` is literally the definition of
  `WordProblem.Universal.U` (so `WordProblem.Universal.univCode_eval` follows by
  `Exec.univCodeE_eval m`, definitionally).

## Size

`csize univCodeE = 1199` (checked by `rfl` at the end of the file): `body` 1093 (`evalB` 600,
`retB` 488 including `post` 148), `init` 104. Arithmetic subroutines in the whole program:
`unpairC` ×3 (`init`, `preE`, `preC`), `pairC` ×1 (`post`), `divmod4C` ×1.
-/

open Turing ToPartrec

namespace Exec

open Code

/-! ## Head-only stack operations

`cons f fs` only reads the head of `f`'s output, so a pushed value only needs a code whose output
has the right head: a variable `i` is then `tails i` (instead of `head ∘ tails i`). -/

/-- `constH n` outputs a list with head `n`. -/
def constH : ℕ → Code
  | 0 => zero'
  | n + 1 => comp succ (constH n)

/-- Head-only compilation of an expression. -/
def compileH : E → Code
  | .var i => tails i
  | .const n => constH n
  | .succ e => comp succ (compileH e)
  | .pair a b => comp pairC (cons (compileH a) (E.compile b))
  | e => E.compile e

theorem headI_drop (i : ℕ) (env : List ℕ) : (env.drop i).headI = env.getD i 0 := by
  induction i generalizing env with
  | zero => cases env <;> simp
  | succ i ih => cases env <;> simp [ih]

theorem constH_eval (n : ℕ) (env : List ℕ) :
    ∃ l, (constH n).eval env = pure l ∧ l.headI = n := by
  cases n with
  | zero => exact ⟨0 :: env, by simp [constH], rfl⟩
  | succ n =>
    obtain ⟨l, hl, hh⟩ := constH_eval n env
    exact ⟨[n + 1], by simp [constH, hl, hh], rfl⟩

theorem compileH_eval (e : E) (env : List ℕ) :
    ∃ l, (compileH e).eval env = pure l ∧ l.headI = e.eval env := by
  induction e with
  | var i => exact ⟨_, tails_eval i env, headI_drop i env⟩
  | const n => exact constH_eval n env
  | succ e ih =>
    obtain ⟨l, hl, hh⟩ := ih
    exact ⟨[e.eval env + 1], by simp [compileH, hl, hh], by simp [E.eval]⟩
  | pair a b iha _ =>
    obtain ⟨l, hl, hh⟩ := iha
    exact ⟨[Nat.pair (a.eval env) (b.eval env)],
      by simp [compileH, hl, hh, E.compile_eval, pairC_eval], by simp [E.eval]⟩
  | _ => exact ⟨_, E.compile_eval _ env, rfl⟩

/-- Pop `d` cells and push the values of `es` (head-only pushes). -/
def pushOp (d : ℕ) : List E → Code
  | [] => tails d
  | e :: es => cons (compileH e) (pushOp d es)

theorem pushOp_eval (d : ℕ) (es : List E) (env : List ℕ) :
    (pushOp d es).eval env = pure (es.map (·.eval env) ++ env.drop d) := by
  induction es with
  | nil => simp [pushOp]
  | cons e es ih =>
    obtain ⟨l, hl, hh⟩ := compileH_eval e env
    simp [pushOp, ih, hl, hh]

/-- Dispatch on the head among `cs`; values `≥ cs.length` go to `d` with `cs.length` subtracted. -/
def caseNs : List Code → Code → Code
  | [], d => d
  | c :: cs, d => case c (caseNs cs d)

theorem caseNs_eval_lt (cs : List Code) (d : Code) (i : ℕ) (v : List ℕ) (h : i < cs.length) :
    (caseNs cs d).eval (i :: v) = (cs.getD i d).eval v := by
  induction cs generalizing i with
  | nil => simp at h
  | cons c cs ih =>
    cases i with
    | zero => simp [caseNs]
    | succ i => simp [caseNs, ih i (by simpa using h)]

theorem caseNs_eval_add (cs : List Code) (d : Code) (j : ℕ) (v : List ℕ) :
    (caseNs cs d).eval ((j + cs.length) :: v) = d.eval (j :: v) := by
  induction cs with
  | nil => simp [caseNs]
  | cons c cs ih =>
    rw [List.length_cons, ← Nat.add_assoc]
    simp [caseNs, ih]

/-! ## Division by 4 -/

/-- One step on `r :: q :: v`: `r ↦ r + 1` for `r < 3`, and `3 :: q ↦ 0 :: q + 1`. -/
def dm4Body : Code :=
  case (comp (cons succ tail) zero')
    (case (comp (cons (comp succ succ) tail) zero')
      (case (comp (cons (comp succ (comp succ succ)) tail) zero')
        (cons zero' (cons (comp succ tail) (comp tail tail)))))

/-- Register preserving: `divmod4C (n :: v) = n % 4 :: n / 4 :: v` (54 nodes). -/
def divmod4C : Code := comp (iter dm4Body) (cons Code.id (comp zero' (comp zero' tail)))

theorem divmod4C_eval (n : ℕ) (v : List ℕ) :
    divmod4C.eval (n :: v) = pure (n % 4 :: n / 4 :: v) := by
  have := iter_eval_seq (s := dm4Body) (fun i => i % 4 :: i / 4 :: v) (fun i => ?_) n 0
  · simpa [divmod4C] using this
  beta_reduce
  have h4 : i % 4 < 4 := Nat.mod_lt _ (by omega)
  obtain h | h | h | h : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  · rw [h, show (i + 1) % 4 = 1 by omega, show (i + 1) / 4 = i / 4 by omega]; simp [dm4Body]
  · rw [h, show (i + 1) % 4 = 2 by omega, show (i + 1) / 4 = i / 4 by omega]; simp [dm4Body]
  · rw [h, show (i + 1) % 4 = 3 by omega, show (i + 1) / 4 = i / 4 by omega]; simp [dm4Body]; rfl
  · rw [h, show (i + 1) % 4 = 0 by omega, show (i + 1) / 4 = i / 4 + 1 by omega]; simp [dm4Body]; rfl

/-! ## Serialisation -/

/-- Serialisation of continuations (frames, innermost first). -/
def serK : PC.K → List ℕ
  | .halt => []
  | .pair₁ cg n k => 1 :: Encodable.encode cg :: n :: serK k
  | .pair₂ x k => 2 :: x :: serK k
  | .comp cf k => 3 :: Encodable.encode cf :: serK k
  | .prec cg a y d k => 4 :: Encodable.encode cg :: a :: y :: d :: serK k
  | .rfind cf a s k => 5 :: Encodable.encode cf :: a :: s :: serK k

/-- Serialisation of configurations (in `eval` mode the input comes before the code). -/
def ser : PC.Cfg → List ℕ
  | .eval c n k => 0 :: n :: Encodable.encode c :: serK k
  | .ret k x => 1 :: x :: serK k
  | .halt x => [2, x]

/-- The output of a final configuration. -/
def out : PC.Cfg → List ℕ
  | .halt x => [x]
  | _ => []

/-! ## The step body -/

/-- `n :: ec :: rest ↦ ec :: a :: b :: n :: ec :: rest` with `(a, b) = unpair n`. -/
def preE : Code := comp (pushOp 0 [.var 3]) (comp unpairC (pushOp 0 [.var 0]))

/-- Branches for the codes `zero, succ, left, right` (env `a :: b :: n :: ec :: rest`). -/
def baseB : List Code :=
  [pushOp 4 [.const 1, .const 1, .const 0],
   pushOp 4 [.const 1, .const 1, .succ (.var 2)],
   pushOp 4 [.const 1, .const 1, .var 0],
   pushOp 4 [.const 1, .const 1, .var 1]]

/-- `m :: env ↦ r :: x :: y :: r :: q :: env` with `(r, q) = (m % 4, m / 4)`,
`(x, y) = unpair q`. -/
def preC : Code := comp (pushOp 0 [.var 2]) (comp unpairC (comp (pushOp 0 [.var 1]) divmod4C))

/-- Branches for `pair, prec, comp, rfind'` (indexed by `(encode c - 4) % 4`;
env `x :: y :: r :: q :: a :: b :: n :: ec :: rest`). -/
def compB : List Code :=
  [pushOp 8 [.const 1, .const 0, .var 6, .var 0, .const 1, .var 1, .var 6],
   pushOp 8 [.const 1, .const 0, .var 4, .var 0, .const 4, .var 1, .var 4, .const 0, .var 5],
   pushOp 8 [.const 1, .const 0, .var 6, .var 1, .const 3, .var 0],
   pushOp 8 [.const 1, .const 0, .var 6, .var 3, .const 5, .var 3, .var 4, .var 5]]

/-- `eval` mode (input `n :: encode c :: serK k`). -/
def evalB : Code := comp (caseNs baseB (comp (caseN compB tail) preC)) preE

/-- The shared pairing post-step of `ret` mode, a loop: the head `s` counts the pairings still
to do; `0 :: w ↦ w` and `(s+1) :: f :: md :: t :: u :: w ↦ s :: f :: md :: pair u t :: w`. -/
def post : Code := fix (case zero' (pushOp 5 [.const 1, .var 0, .var 1, .var 2, .pair (.var 4) (.var 3)]))

/-- `ret` to a `prec` frame (env `i :: 4 :: g :: a :: y :: d :: rest`). -/
def retPrec : Code :=
  comp (case (pushOp 6 [.const 0, .const 1, .const 1, .var 0])
      (pushOp 7 [.const 2, .const 1, .const 0, .var 1, .var 5, .var 4, .var 3, .const 4,
        .var 3, .var 4, .succ (.var 5), .var 0]))
    (pushOp 0 [.var 5])

/-- `ret` to an `rfind` frame (env `v :: 5 :: f :: a :: s :: rest`). -/
def retRfind : Code :=
  case (pushOp 4 [.const 0, .const 1, .const 1, .var 3])
    (pushOp 5 [.const 1, .const 1, .const 0, .succ (.var 4), .var 3, .var 2, .const 5, .var 2,
      .var 3, .succ (.var 4)])

/-- Branches of `ret` mode, by frame tag (env `x :: tag :: fields ++ rest`); each output starts
with the selector of `post`. -/
def retBs : List Code :=
  [pushOp 1 [.const 0, .const 1, .const 2, .var 0],
   pushOp 4 [.const 0, .const 1, .const 0, .var 3, .var 2, .const 2, .var 0],
   pushOp 3 [.const 1, .const 1, .const 1, .var 0, .var 2],
   pushOp 3 [.const 0, .const 1, .const 0, .var 0, .var 2],
   retPrec,
   retRfind]

/-- `ret` mode (input `x :: serK k`). -/
def retB : Code := comp post (comp (caseN retBs tail) (pushOp 0 [.var 1]))

/-- The loop body: `ser s ↦ 1 :: ser s'` if `step s = some s'`, `[2, x] ↦ [0, x]`. -/
def body : Code := caseN [evalB, retB] zero'

/-- `[m] ↦ [0, m.unpair.2, m.unpair.1] = ser (eval (ofNat m.unpair.1) m.unpair.2 halt)`. -/
def init : Code := comp (pushOp 2 [.const 0, .var 1, .var 0]) unpairC

/-- The explicit universal program. -/
def univCodeE : Code := comp (fix body) init


/-! ## Correctness of the pieces -/

theorem post_zero (w : List ℕ) : post.eval (0 :: w) = pure w :=
  fix_eval_stop (by simp)

theorem post_succ (s f md t u : ℕ) (w : List ℕ) :
    post.eval ((s + 1) :: f :: md :: t :: u :: w) = post.eval (s :: f :: md :: Nat.pair u t :: w) :=
  fix_eval_cont (n := 0) (by simp [pushOp_eval, E.eval])

theorem post_one (f md t u : ℕ) (w : List ℕ) :
    post.eval (1 :: f :: md :: t :: u :: w) = pure (f :: md :: Nat.pair u t :: w) := by
  rw [post_succ 0, post_zero]

theorem post_two (f md t u v : ℕ) (w : List ℕ) :
    post.eval (2 :: f :: md :: t :: u :: v :: w) = pure (f :: md :: Nat.pair v (Nat.pair u t) :: w) := by
  rw [post_succ 1, post_one]

/-- The composite-code part of `evalB`. -/
def compPart : Code := comp (caseN compB tail) preC

theorem evalB_eval (n ec : ℕ) (rest : List ℕ) :
    evalB.eval (n :: ec :: rest) =
      (caseNs baseB compPart).eval (ec :: n.unpair.1 :: n.unpair.2 :: n :: ec :: rest) := by
  simp [evalB, compPart, preE, pushOp_eval, unpairC_eval, E.eval]

theorem compPart_eval (m : ℕ) (env : List ℕ) :
    compPart.eval (m :: env) = (compB.getD (m % 4) tail).eval
      ((m / 4).unpair.1 :: (m / 4).unpair.2 :: m % 4 :: m / 4 :: env) := by
  simp [compPart, preC, pushOp_eval, unpairC_eval, divmod4C_eval, E.eval, caseN_eval]

theorem caseNs_baseB_add (j : ℕ) (v : List ℕ) :
    (caseNs baseB compPart).eval ((j + 4) :: v) = compPart.eval (j :: v) :=
  caseNs_eval_add baseB compPart j v

theorem caseNs_baseB_lt (i : ℕ) (h : i < 4) (v : List ℕ) :
    (caseNs baseB compPart).eval (i :: v) = (baseB.getD i compPart).eval v :=
  caseNs_eval_lt baseB compPart i v h

theorem encode_pair (cf cg : Nat.Partrec.Code) : Encodable.encode (Nat.Partrec.Code.pair cf cg) =
    2 * (2 * Nat.pair (Encodable.encode cf) (Encodable.encode cg)) + 4 := rfl
theorem encode_comp (cf cg : Nat.Partrec.Code) : Encodable.encode (Nat.Partrec.Code.comp cf cg) =
    2 * (2 * Nat.pair (Encodable.encode cf) (Encodable.encode cg) + 1) + 4 := rfl
theorem encode_prec (cf cg : Nat.Partrec.Code) : Encodable.encode (Nat.Partrec.Code.prec cf cg) =
    2 * (2 * Nat.pair (Encodable.encode cf) (Encodable.encode cg)) + 1 + 4 := rfl
theorem encode_rfind' (cf : Nat.Partrec.Code) : Encodable.encode (Nat.Partrec.Code.rfind' cf) =
    2 * (2 * Encodable.encode cf + 1) + 1 + 4 := rfl

theorem body_eval_mode (n ec : ℕ) (rest : List ℕ) :
    body.eval (0 :: n :: ec :: rest) = evalB.eval (n :: ec :: rest) := by
  simp [body, caseN_eval]

theorem body_ret_mode (x : ℕ) (rest : List ℕ) :
    body.eval (1 :: x :: rest) =
      (caseN retBs tail).eval (rest.headI :: x :: rest) >>= post.eval := by
  cases rest <;> simp [body, caseN_eval, retB, pushOp_eval, E.eval]

/-! ## The simulation lemma -/

theorem body_halt (x : ℕ) : body.eval (ser (.halt x)) = pure (0 :: out (.halt x)) := by
  simp [body, caseN_eval, ser, out]

theorem body_step {s s' : PC.Cfg} (h : PC.step s = some s') :
    body.eval (ser s) = pure (1 :: ser s') := by
  match s, h with
  | .eval .zero n k, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_eval_mode, evalB_eval, show Encodable.encode Nat.Partrec.Code.zero = 0 from rfl,
      caseNs_baseB_lt 0 (by omega)]
    simp [baseB, pushOp_eval, E.eval]
  | .eval .succ n k, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_eval_mode, evalB_eval, show Encodable.encode Nat.Partrec.Code.succ = 1 from rfl,
      caseNs_baseB_lt 1 (by omega)]
    simp [baseB, pushOp_eval, E.eval]
  | .eval .left n k, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_eval_mode, evalB_eval, show Encodable.encode Nat.Partrec.Code.left = 2 from rfl,
      caseNs_baseB_lt 2 (by omega)]
    simp [baseB, pushOp_eval, E.eval]
  | .eval .right n k, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_eval_mode, evalB_eval, show Encodable.encode Nat.Partrec.Code.right = 3 from rfl,
      caseNs_baseB_lt 3 (by omega)]
    simp [baseB, pushOp_eval, E.eval]
  | .eval (.pair cf cg) n k, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_eval_mode, evalB_eval, encode_pair, caseNs_baseB_add, compPart_eval]
    have h1 : 2 * (2 * Nat.pair (Encodable.encode cf) (Encodable.encode cg)) % 4 = 0 := by omega
    have h2 : 2 * (2 * Nat.pair (Encodable.encode cf) (Encodable.encode cg)) / 4 =
      Nat.pair (Encodable.encode cf) (Encodable.encode cg) := by omega
    rw [h1, h2, Nat.unpair_pair]
    simp [compB, pushOp_eval, E.eval, serK]
  | .eval (.comp cf cg) n k, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_eval_mode, evalB_eval, encode_comp, caseNs_baseB_add, compPart_eval]
    have h1 : 2 * (2 * Nat.pair (Encodable.encode cf) (Encodable.encode cg) + 1) % 4 = 2 := by omega
    have h2 : 2 * (2 * Nat.pair (Encodable.encode cf) (Encodable.encode cg) + 1) / 4 =
      Nat.pair (Encodable.encode cf) (Encodable.encode cg) := by omega
    rw [h1, h2, Nat.unpair_pair]
    simp [compB, pushOp_eval, E.eval, serK]
  | .eval (.prec cf cg) n k, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_eval_mode, evalB_eval, encode_prec, caseNs_baseB_add, compPart_eval]
    have h1 : (2 * (2 * Nat.pair (Encodable.encode cf) (Encodable.encode cg)) + 1) % 4 = 1 := by
      omega
    have h2 : (2 * (2 * Nat.pair (Encodable.encode cf) (Encodable.encode cg)) + 1) / 4 =
      Nat.pair (Encodable.encode cf) (Encodable.encode cg) := by omega
    rw [h1, h2, Nat.unpair_pair]
    simp [compB, pushOp_eval, E.eval, serK]
  | .eval (.rfind' cf) n k, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_eval_mode, evalB_eval, encode_rfind', caseNs_baseB_add, compPart_eval]
    have h1 : (2 * (2 * Encodable.encode cf + 1) + 1) % 4 = 3 := by omega
    have h2 : (2 * (2 * Encodable.encode cf + 1) + 1) / 4 = Encodable.encode cf := by omega
    rw [h1, h2]
    simp [compB, pushOp_eval, E.eval, serK]
  | .ret .halt x, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_ret_mode]
    simp [serK, caseN_eval, retBs, pushOp_eval, E.eval, post_zero]
  | .ret (.pair₁ cg n k) x, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_ret_mode]
    simp [serK, caseN_eval, retBs, pushOp_eval, E.eval, post_zero]
  | .ret (.pair₂ x k) y, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_ret_mode]
    simp [serK, caseN_eval, retBs, pushOp_eval, E.eval, post_one]
  | .ret (.comp cf k) y, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_ret_mode]
    simp [serK, caseN_eval, retBs, pushOp_eval, E.eval, post_zero]
  | .ret (.prec cg a y 0 k) i, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_ret_mode]
    simp [serK, caseN_eval, retBs, retPrec, pushOp_eval, E.eval, post_zero]
  | .ret (.prec cg a y (d + 1) k) i, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_ret_mode]
    simp [serK, caseN_eval, retBs, retPrec, pushOp_eval, E.eval, post_two]
  | .ret (.rfind cf a s k) 0, h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_ret_mode]
    simp [serK, caseN_eval, retBs, retRfind, pushOp_eval, E.eval, post_zero]
  | .ret (.rfind cf a s k) (v + 1), h =>
    simp [PC.step] at h; subst h
    simp only [ser]
    rw [body_ret_mode]
    simp [serK, caseN_eval, retBs, retRfind, pushOp_eval, E.eval, post_one]
  | .halt x, h => simp [PC.step] at h


/-! ## The loop and the universal program -/

/-- The `fix` loop runs the machine `PC.step`. -/
theorem fix_body_eval (s : PC.Cfg) :
    (fix body).eval (ser s) = (StateTransition.eval PC.step s).map out :=
  fix_eval_machine ser out PC.step
    (fun s hs => by obtain ⟨x, rfl⟩ := PC.step_eq_none hs; exact body_halt x)
    (fun _ _ hs => ⟨0, body_step hs⟩) s

theorem init_eval (m : ℕ) : init.eval [m] =
    pure (ser (.eval (Denumerable.ofNat Nat.Partrec.Code m.unpair.1) m.unpair.2 .halt)) := by
  simp [init, unpairC_eval, pushOp_eval, E.eval, ser, serK, Denumerable.encode_ofNat]

/-- The universal partial recursive function; literally the same definition as
`WordProblem.Universal.U`. -/
noncomputable def U : ℕ →. ℕ :=
  fun m => (Denumerable.ofNat Nat.Partrec.Code m.unpair.1).eval m.unpair.2

/-- **The explicit universal program computes the universal function.** -/
theorem univCodeE_eval (m : ℕ) : univCodeE.eval [m] = pure <$> U m := by
  rw [univCodeE, comp_eval]
  beta_reduce
  rw [init_eval, pure_bind, fix_body_eval, PC.eval_step_eval_halt]
  simp only [U, Part.map_eq_map, Part.map_map]
  rfl

example : csize univCodeE = 1199 := rfl

end Exec

import Mathlib

/-!
# A verified programming library for `Turing.ToPartrec.Code` (milestone E1)

Milestone E1 of `docs/executable/BLUEPRINT-E.md`, §1.2(i). Everything here is computable data
(`def`s of type `ToPartrec.Code`) together with evaluation lemmas. No axioms beyond the standard
ones.

## Contents

* **Loop lemmas.** `fix_eval_stop`, `fix_eval_cont` (one step of Mathlib's `Code.fix`), the
  counted loop `iter s` (`(iter s).eval (n :: v) = pure (S^[n] v)`, also in the "explicit state
  sequence" form `iter_eval_seq`), and `fix_eval_machine`, which identifies `(fix body).eval`
  with `StateTransition.eval` of any step function simulated by `body` (for E3).
* **Mathlib's `prec` and `rfind`.** Standalone evaluation lemmas `prec_eval`, `rfind_eval`,
  `rfind_eval_of`, extracted from the proof of `ToPartrec.Code.exists_code`.
* **Arithmetic codes.** These evaluate on exact lists:
  `addC [a, b] = [a + b]`, `subC [a, b] = [a - b]`, `mulC [a, b] = [a * b]`,
  `leC [a, b] = [a ≤ b ? 1 : 0]`, `eqC [a, b] = [a = b ? 1 : 0]`, `div2C [n] = [n / 2]`,
  `boddC [n] = [n % 2]`, `sqrtC [n] = [Nat.sqrt n]`, `pairC [a, b] = [Nat.pair a b]`.
  Two are *register preserving*: `divmod2C (n :: v) = n % 2 :: n / 2 :: v` and
  `unpairC (n :: v) = n.unpair.1 :: n.unpair.2 :: v`.
  None of them uses Mathlib's `prec`/`rfind` (whose fixed overhead is 62 nodes); they are
  counted `fix` loops, which keeps them small (see the size table below).
* **Expression language.** `E` (variables = positions in the input list, constants, `succ`,
  `pred`, `add`, `sub`, `mul`, `le`, `eq`, `pair`, `fst`, `snd`, `div2`, `bodd`, `sqrt`, `ifz`,
  and the sharing binders `let1`, `letU` (one `unpairC` for both halves), `letD` (one
  `divmod2C` for `n % 2` and `n / 2`)), `E.eval`, the compiler `E.compile` with `E.compile_eval :
  (E.compile e).eval env = pure [e.eval env]`, and the stack operation `stackOp d es` with
  `stackOp_eval : (stackOp d es).eval env = pure (es.map (·.eval env) ++ env.drop d)`.
  Also `caseN` (dispatch on the head among a list of branches) for E3.

## ToPartrec quirks (blueprint §6.2)

`succ v = [v.headI + 1]` drops the tail; `cons f fs v = (f v).headI :: fs v`; `case` passes
`n :: v.tail` to the successor branch; `fix` always runs its body at least once. All codes below
are written so that the exact list shapes are controlled; the lemmas state exact outputs.

## Sizes (`csize`, number of constructor nodes; checked by `rfl` at the end of the file)

| code | nodes | | code | nodes |
|---|---|---|---|---|
| `addC` | 12 | | `div2C` | 38 |
| `subC` | 28 | | `boddC` | 44 |
| `leC` | 28 | | `divmod2C` | 36 |
| `eqC` | 32 | | `sqrtC` | 38 |
| `mulC` | 41 | | `pairC` | 99 |
| `cmpLoop` | 18 | | `unpairC` | 92 |
-/

open Turing ToPartrec

namespace Exec

open Code

/-- Number of constructor nodes of a `ToPartrec.Code`. -/
def csize : Code → ℕ
  | .zero' | .succ | .tail => 1
  | .cons f g | .comp f g | .case f g => csize f + csize g + 1
  | .fix f => csize f + 1

/-! ## Loops -/

/-- One stopping step of `fix`: if the body returns `0 :: w`, the loop returns `w`. -/
theorem fix_eval_stop {f : Code} {v w : List ℕ} (h : f.eval v = pure (0 :: w)) :
    f.fix.eval v = pure w := by
  rw [fix_eval]
  apply Part.eq_some_iff.2
  apply PFun.fix_stop
  rw [h]
  simp

/-- One continuing step of `fix`: if the body returns `(n+1) :: w`, the loop continues on `w`. -/
theorem fix_eval_cont {f : Code} {v w : List ℕ} {n : ℕ} (h : f.eval v = pure ((n + 1) :: w)) :
    f.fix.eval v = f.fix.eval w := by
  rw [fix_eval]
  apply PFun.fix_fwd_eq
  rw [h]
  simp

/-- Counted loop: `iter s (n :: v) = s^n v` (the state is the tail; the head is the counter).
Size `csize s + 11`. -/
def iter (s : Code) : Code := fix (case zero' (cons succ (cons Code.id (comp s tail))))

/-- `iter` along an explicit sequence of states. -/
theorem iter_eval_seq {s : Code} (st : ℕ → List ℕ) (hs : ∀ i, s.eval (st i) = pure (st (i + 1)))
    (n m : ℕ) : (iter s).eval (n :: st m) = pure (st (m + n)) := by
  induction n generalizing m with
  | zero => exact fix_eval_stop (by simp)
  | succ n ih =>
    rw [iter, fix_eval_cont (w := n :: st (m + 1)) (n := n) (by simp [hs]), ← iter, ih]
    congr 2; omega

/-- `iter` for a body computing a total function `S`. -/
theorem iter_eval {s : Code} {S : List ℕ → List ℕ} (hs : ∀ v, s.eval v = pure (S v)) (n : ℕ)
    (v : List ℕ) : (iter s).eval (n :: v) = pure (S^[n] v) := by
  have := iter_eval_seq (s := s) (fun i => S^[i] v)
    (fun i => by rw [hs]; exact congrArg pure (Function.iterate_succ_apply' S i v).symm) n 0
  simpa using this

/-- `fix body` runs a state machine: if `body` maps the encoding of every state `s` to
`0 :: out s` when `step s = none` and to `(n+1) :: enc s'` when `step s = some s'`, then
`fix body` computes `out` of the final state of `StateTransition.eval step` (both halting
and divergence are transferred). -/
theorem fix_eval_machine {σ : Type*} {body : Code} (enc : σ → List ℕ) (out : σ → List ℕ)
    (step : σ → Option σ)
    (h_halt : ∀ s, step s = none → body.eval (enc s) = pure (0 :: out s))
    (h_step : ∀ s s', step s = some s' → ∃ n, body.eval (enc s) = pure ((n + 1) :: enc s'))
    (s : σ) : (fix body).eval (enc s) = (StateTransition.eval step s).map out := by
  ext x
  constructor
  · intro hx
    rw [fix_eval] at hx
    suffices H : ∀ l, x ∈ PFun.fix (fun v => Part.map (fun v => if v.headI = 0 then Sum.inl v.tail
        else Sum.inr v.tail) (body.eval v)) l → ∀ s, l = enc s →
        ∃ t ∈ StateTransition.eval step s, out t = x by
      obtain ⟨t, ht, rfl⟩ := H _ hx s rfl
      exact Part.mem_map out ht
    intro l hl
    refine PFun.fixInduction hl (fun l hl ih => ?_)
    rintro s rfl
    cases hs : step s with
    | none =>
      refine ⟨s, StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, hs⟩, ?_⟩
      rw [PFun.mem_fix_iff, h_halt s hs] at hl
      simp at hl
      exact hl.symm
    | some s' =>
      obtain ⟨n, hn⟩ := h_step s s' hs
      obtain ⟨t, ht, hx⟩ := ih (enc s') (by rw [hn]; simp) s' rfl
      refine ⟨t, ?_, hx⟩
      rwa [StateTransition.reaches_eval (Relation.ReflTransGen.single (show s' ∈ step s from hs))]
  · intro hx
    obtain ⟨t, ht, rfl⟩ := Part.mem_map_iff _ |>.1 hx
    obtain ⟨hr, hnone⟩ := StateTransition.mem_eval.1 ht
    clear hx ht
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => rw [fix_eval_stop (h_halt t hnone)]; exact Part.mem_some _
    | head hab _ ih =>
      obtain ⟨n, hn⟩ := h_step _ _ hab
      rw [fix_eval_cont hn]
      exact ih

/-! ## Mathlib's `prec` and `rfind` -/

/-- The loop body inside Mathlib's `Code.prec`. -/
def precG (g : Code) : Code :=
  cons tail <| cons succ <| cons (comp pred tail) <|
    cons (comp g <| cons Code.id <| comp tail tail) <| comp tail <| comp tail tail

theorem prec_eq (f g : Code) :
    prec f g = cons (comp (case Code.id (comp (comp (comp tail tail) (fix (precG g))) zero'))
      (cons head (cons (comp f tail) tail))) nil := rfl

/-- Standalone semantics of Mathlib's `Code.prec` for total `f`, `g`:
`prec f g (n :: v) = [Nat.rec (f v) (fun k y => g (k :: y :: v)) n]`. -/
theorem prec_eval {f g : Code} {v : List ℕ} {x : ℕ} {G : ℕ → ℕ → ℕ}
    (hf : f.eval v = pure [x]) (hg : ∀ k y, g.eval (k :: y :: v) = pure [G k y]) (n : ℕ) :
    (prec f g).eval (n :: v) = pure [Nat.rec (motive := fun _ => ℕ) x G n] := by
  set R : ℕ → ℕ := fun a => Nat.rec (motive := fun _ => ℕ) x G a with hR
  have hG : ∀ a b, (precG g).eval (a :: b :: R a :: v) =
      pure (b :: (a + 1) :: b.pred :: R (a + 1) :: v) := by
    intro a b
    simp [precG, hg, hR]
  have loop : ∀ b a, (fix (precG g)).eval (a :: b :: R a :: v) =
      pure ((a + b + 1) :: 0 :: R (a + b + 1) :: v) := by
    intro b
    induction b with
    | zero => intro a; exact fix_eval_stop (by simpa using hG a 0)
    | succ b ih =>
      intro a
      rw [fix_eval_cont (hG a (b + 1)), Nat.pred_eq_sub_one, Nat.add_sub_cancel, ih (a + 1),
        show a + 1 + b + 1 = a + (b + 1) + 1 by omega]
  cases n with
  | zero => simp [prec_eq, hf]
  | succ n =>
    have h0 : (fix (precG g)).eval (0 :: n :: x :: v) =
        pure ((n + 1) :: 0 :: G n (R n) :: v) := by
      simpa using loop n 0
    simp [prec_eq, hf, h0, -fix_eval, hR]

/-- The loop body inside Mathlib's `Code.rfind`. -/
def rfindB (f : Code) : Code := cons f (cons succ tail)

theorem rfind_eq (f : Code) : rfind f = comp pred (comp (fix (rfindB f)) zero') := rfl

/-- Mathlib's `Code.rfind`, terminating case. -/
theorem rfind_eval_of {f : Code} {v : List ℕ} {F : ℕ → ℕ} (hf : ∀ n, f.eval (n :: v) = pure [F n])
    {k : ℕ} (hk : F k = 0) (hlt : ∀ m < k, F m ≠ 0) : (rfind f).eval v = pure [k] := by
  have hB : ∀ n, (rfindB f).eval (n :: v) = pure (F n :: (n + 1) :: v) := by
    intro n; simp [rfindB, hf]
  have loop : ∀ j, j ≤ k → (fix (rfindB f)).eval ((k - j) :: v) = pure ((k + 1) :: v) := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.sub_zero]; exact fix_eval_stop (by rw [hB, hk])
    | succ j ih =>
      intro hj
      obtain ⟨c, hc⟩ : ∃ c, F (k - (j + 1)) = c + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_ne_zero (hlt _ (by omega))).symm⟩
      rw [fix_eval_cont (by rw [hB, hc]), show k - (j + 1) + 1 = k - j by omega]
      exact ih (by omega)
  have h := loop k le_rfl
  rw [Nat.sub_self] at h
  simp [rfind_eq, h, -fix_eval]

/-- Standalone semantics of Mathlib's `Code.rfind` for a total test `f`:
`rfind f v` is the least `n` with `f (n :: v) = [0]` (and diverges if there is none). -/
theorem rfind_eval {f : Code} {v : List ℕ} {F : ℕ → ℕ} (hf : ∀ n, f.eval (n :: v) = pure [F n]) :
    (rfind f).eval v = (fun n => [n]) <$> Nat.rfind (fun n => Part.some (decide (F n = 0))) := by
  have hB : ∀ n, (rfindB f).eval (n :: v) = pure (F n :: (n + 1) :: v) := by
    intro n; simp [rfindB, hf]
  ext x
  constructor
  · intro hx
    simp only [rfind_eq, comp_eval, zero'_eval, pure_bind] at hx
    obtain ⟨w, hw, hx⟩ := Part.mem_bind_iff.1 hx
    rw [fix_eval] at hw
    suffices H : ∀ l, w ∈ PFun.fix (fun v => Part.map (fun v => if v.headI = 0 then Sum.inl v.tail
        else Sum.inr v.tail) ((rfindB f).eval v)) l → ∀ m, l = m :: v → (∀ j < m, F j ≠ 0) →
        ∃ n, F n = 0 ∧ (∀ j < n, F j ≠ 0) ∧ w = (n + 1) :: v by
      obtain ⟨n, hn, hlt, rfl⟩ := H _ hw 0 rfl (by intro j hj; omega)
      rw [pred_eval] at hx
      simp only [List.headI_cons, Nat.pred_succ] at hx
      have hx' : x = [n] := Part.mem_some_iff.1 hx
      subst hx'
      exact Part.mem_map _ (Nat.mem_rfind.2 ⟨by simp [hn], fun {m} hm => by simp [hlt m hm]⟩)
    intro l hl
    refine PFun.fixInduction hl (fun l hl ih => ?_)
    rintro m rfl hm
    rw [PFun.mem_fix_iff, hB] at hl
    by_cases h : F m = 0
    · refine ⟨m, h, hm, ?_⟩
      simpa [h] using hl
    · refine ih ((m + 1) :: v) ?_ (m + 1) rfl ?_
      · rw [hB]; simp [h]
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        exacts [hm j hj, h]
  · intro hx
    obtain ⟨n, hn, rfl⟩ := Part.mem_map_iff _ |>.1 hx
    obtain ⟨h1, h2⟩ := Nat.mem_rfind.1 hn
    rw [rfind_eval_of hf (k := n) (by simpa using h1) (fun m hm => by simpa using h2 hm)]
    exact Part.mem_some _

/-! ## Small helpers -/

/-- `v ↦ v.drop d`. Size `max 1 (2d - 1)` (`tails 0 = id` has size 3). -/
def tails : ℕ → Code
  | 0 => Code.id
  | 1 => tail
  | d + 2 => comp tail (tails (d + 1))

@[simp] theorem tails_eval (d : ℕ) (v : List ℕ) : (tails d).eval v = pure (v.drop d) := by
  induction d using Nat.strongRecOn generalizing v with
  | ind d ih =>
    match d, ih with
    | 0, _ => simp [tails]
    | 1, _ => simp [tails]
    | d + 2, ih => simp [tails, ih (d + 1) (by omega), List.tail_drop]

/-- Dispatch on the head: `caseN cs d (i :: v) = (cs.getD i d) v`. -/
def caseN : List Code → Code → Code
  | [], d => comp d tail
  | c :: cs, d => case c (caseN cs d)

theorem caseN_eval (cs : List Code) (d : Code) (i : ℕ) (v : List ℕ) :
    (caseN cs d).eval (i :: v) = (cs.getD i d).eval v := by
  induction cs generalizing i with
  | nil => simp [caseN]
  | cons c cs ih => cases i <;> simp [caseN, ih]

/-- On singletons: `[x] ↦ [if x = 0 then 1 else 0]`; also `[] ↦ [1]`. -/
def flipC : Code := case succ zero

/-- On singletons: `[x] ↦ [x - 1]`. -/
def predC : Code := case zero' Code.id

theorem predC_eval (x : ℕ) : predC.eval [x] = pure [x - 1] := by
  cases x <;> simp [predC]

/-! ## Addition, comparison, subtraction -/

/-- `addC [a, b] = [a + b]` (12 nodes). -/
def addC : Code := iter succ

theorem addC_eval (a b : ℕ) : addC.eval [a, b] = pure [a + b] := by
  have := iter_eval_seq (s := succ) (fun i => [b + i]) (fun i => by simp; rfl) a 0
  simpa [Nat.add_comm] using this

/-- One step of `cmpLoop`: `0 :: r ↦ [0, r.headI + 1]`, `(k+1) :: r ↦ k :: r`. -/
def cmpStep : Code := case (comp zero' succ) Code.id

/-- `cmpLoop [a, b] = if a ≤ b then [b - a] else [0, a - b]` (decrement `b` `a` times, counting
the underflows in a second cell). -/
def cmpLoop : Code := iter cmpStep

/-- The output of `cmpLoop [i, b]`. -/
def cmpSt (b : ℕ) (i : ℕ) : List ℕ := if i ≤ b then [b - i] else [0, i - b]

theorem cmpLoop_eval (a b : ℕ) : cmpLoop.eval [a, b] = pure (cmpSt b a) := by
  have := iter_eval_seq (s := cmpStep) (cmpSt b) (fun i => ?_) a 0
  · simpa [cmpSt] using this
  unfold cmpSt
  by_cases h : i + 1 ≤ b
  · have h' : i ≤ b := by omega
    obtain ⟨k, hk⟩ : ∃ k, b - i = k + 1 := ⟨b - i - 1, by omega⟩
    simp [cmpStep, h, h', hk]
    omega
  · by_cases h' : i ≤ b
    · have : b - i = 0 := by omega
      simp [cmpStep, h, h', this]
      omega
    · simp [cmpStep, h, h']
      omega

/-- `subC [a, b] = [a - b]` (truncated; 28 nodes). -/
def subC : Code := comp (comp head tail) cmpLoop

/-- `rsubC [a, b] = [b - a]` (26 nodes). -/
def rsubC : Code := comp head cmpLoop

/-- `leC [a, b] = [1]` if `a ≤ b`, else `[0]` (28 nodes). -/
def leC : Code := comp (comp flipC tail) cmpLoop

/-- `eqC [a, b] = [1]` if `a = b`, else `[0]` (32 nodes). -/
def eqC : Code := comp (case flipC zero) cmpLoop

theorem subC_eval (a b : ℕ) : subC.eval [a, b] = pure [a - b] := by
  by_cases h : a ≤ b
  · simp [subC, cmpLoop_eval, cmpSt, h]
  · simp [subC, cmpLoop_eval, cmpSt, h]

theorem rsubC_eval (a b : ℕ) : rsubC.eval [a, b] = pure [b - a] := by
  by_cases h : a ≤ b
  · simp [rsubC, cmpLoop_eval, cmpSt, h]
  · simp [rsubC, cmpLoop_eval, cmpSt, h]; omega

theorem leC_eval (a b : ℕ) : leC.eval [a, b] = pure [if a ≤ b then 1 else 0] := by
  by_cases h : a ≤ b
  · simp [leC, flipC, cmpLoop_eval, cmpSt, h]
  · obtain ⟨k, hk⟩ : ∃ k, a - b = k + 1 := ⟨a - b - 1, by omega⟩
    simp [leC, flipC, cmpLoop_eval, cmpSt, h, hk]

theorem eqC_eval (a b : ℕ) : eqC.eval [a, b] = pure [if a = b then 1 else 0] := by
  by_cases h : a ≤ b
  · by_cases h' : a = b
    · subst h'; simp [eqC, flipC, cmpLoop_eval, cmpSt]
    · obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - a - 1, by omega⟩
      simp [eqC, flipC, cmpLoop_eval, cmpSt, h, hk, h']
  · obtain ⟨k, hk⟩ : ∃ k, a - b = k + 1 := ⟨a - b - 1, by omega⟩
    have h' : a ≠ b := by omega
    simp [eqC, flipC, cmpLoop_eval, cmpSt, h, hk, h']

/-! ## Multiplication -/

/-- Multiply-accumulate loop: `maLoop [n, y, x] = [y + n * x, x]` (25 nodes). -/
def maLoop : Code := iter (cons addC tail)

theorem maLoop_eval (n y x : ℕ) : maLoop.eval [n, y, x] = pure [y + n * x, x] := by
  have := iter_eval_seq (s := cons addC tail) (fun i => [y + i * x, x])
    (fun i => by simp [addC_eval]; ring) n 0
  simpa using this

/-- `mulC [a, b] = [a * b]` (41 nodes). -/
def mulC : Code := comp head (comp maLoop (cons Code.id (comp zero' tail)))

theorem mulC_eval (a b : ℕ) : mulC.eval [a, b] = pure [a * b] := by
  simp [mulC, maLoop_eval]

/-! ## Halving and parity -/

/-- One step of the parity loop on `b :: q :: v`: `0 :: q :: v ↦ 1 :: q :: v`,
`1 :: q :: v ↦ 0 :: (q+1) :: v`. -/
def dmBody : Code :=
  case (comp (cons succ tail) zero') (comp zero' (cons (comp succ tail) (comp tail tail)))

/-- Register preserving: `divmod2C (n :: v) = n % 2 :: n / 2 :: v` (36 nodes). -/
def divmod2C : Code := comp (iter dmBody) (cons Code.id (comp zero' (comp zero' tail)))

theorem divmod2C_eval (n : ℕ) (v : List ℕ) :
    divmod2C.eval (n :: v) = pure (n % 2 :: n / 2 :: v) := by
  have := iter_eval_seq (s := dmBody) (fun i => i % 2 :: i / 2 :: v) (fun i => ?_) n 0
  · simpa [divmod2C] using this
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · simp [dmBody, h]; omega
  · have h1 : (i + 1) % 2 = 0 := by omega
    have h2 : (i + 1) / 2 = i / 2 + 1 := by omega
    beta_reduce
    rw [h, h1, h2]
    simp [dmBody]

/-- `div2C [n] = [n / 2]` (38 nodes). -/
def div2C : Code := comp tail divmod2C

/-- `boddC [n] = [n % 2]` (44 nodes). -/
def boddC : Code := comp head divmod2C

theorem div2C_eval (n : ℕ) : div2C.eval [n] = pure [n / 2] := by
  simp [div2C, divmod2C_eval]

theorem boddC_eval (n : ℕ) : boddC.eval [n] = pure [n % 2] := by
  simp [boddC, divmod2C_eval]

/-! ## Square root

The loop state after `m ≥ 1` steps is `[2s - r, s, 2s]` where `m = s² + r`, `0 ≤ r ≤ 2s`
(so `s = Nat.sqrt m`); the first cell counts down to the next square. -/

/-- One step: `0 :: s :: t :: _ ↦ [t+2, s+1, t+2]`, `(k+1) :: r ↦ k :: r`. -/
def sqBody : Code :=
  case (cons (comp succ (comp succ tail)) (cons succ (comp succ (comp succ tail)))) Code.id

/-- `sqrtC [n] = [Nat.sqrt n]` (38 nodes). -/
def sqrtC : Code := comp (comp head tail) (iter sqBody)

/-- The loop state of `sqrtC` after `m ≥ 1` steps. -/
def sqSt (m : ℕ) : List ℕ := [2 * m.sqrt - (m - m.sqrt * m.sqrt), m.sqrt, 2 * m.sqrt]

theorem sqSt_eq (s r : ℕ) (h : r ≤ 2 * s) : sqSt (s * s + r) = [2 * s - r, s, 2 * s] := by
  have : Nat.sqrt (s * s + r) = s := Nat.sqrt_add_eq s (by omega)
  simp [sqSt, this]

/-- The loop states of `sqrtC` (`[]` before the first step). -/
def sqSeq : ℕ → List ℕ
  | 0 => []
  | m + 1 => sqSt (m + 1)

theorem sqBody_step (i : ℕ) : sqBody.eval (sqSeq i) = pure (sqSeq (i + 1)) := by
  cases i with
  | zero =>
    have : sqSt 1 = [2, 1, 2] := by simpa using sqSt_eq 1 0 (by omega)
    simp [sqSeq, sqBody, this]
  | succ m =>
    simp only [sqSeq]
    set s := Nat.sqrt (m + 1)
    have h1 : s * s ≤ m + 1 := Nat.sqrt_le _
    have h2 : m + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
    obtain ⟨r, hr⟩ : ∃ r, m + 1 = s * s + r := ⟨m + 1 - s * s, by omega⟩
    have hr2 : r ≤ 2 * s := by nlinarith
    rw [hr, sqSt_eq s r hr2]
    rcases Nat.lt_or_ge r (2 * s) with h | h
    · obtain ⟨k, hk⟩ : ∃ k, 2 * s - r = k + 1 := ⟨2 * s - r - 1, by omega⟩
      rw [show s * s + r + 1 = s * s + (r + 1) by ring, sqSt_eq s (r + 1) (by omega), hk]
      simp [sqBody]
      omega
    · have hr' : r = 2 * s := by omega
      rw [show s * s + r + 1 = (s + 1) * (s + 1) + 0 by subst hr'; ring,
        sqSt_eq (s + 1) 0 (by omega), hr']
      simp [sqBody]
      omega

theorem sqrtC_eval (n : ℕ) : sqrtC.eval [n] = pure [n.sqrt] := by
  have := iter_eval_seq (s := sqBody) sqSeq sqBody_step n 0
  simp only [Nat.zero_add] at this
  cases n with
  | zero => simp [sqrtC, sqSeq] at this ⊢; simp [this]
  | succ m => simp [sqrtC, sqSeq] at this ⊢; simp [this, sqSt]

/-! ## Pairing

`Nat.pair a b = if a < b then b * b + a else a * a + a + b`. We compute `[x, y, x]` with
`(x, y) = (b, a)` if `a < b` and `(a, a + b)` otherwise, then `x * x + y` with `maLoop`. -/

/-- `pairC [a, b] = [Nat.pair a b]` (99 nodes). -/
def pairC : Code :=
  comp (comp head maLoop)
    (comp (case (cons Code.id (cons addC head)) (cons (comp tail tail) (cons tail (comp tail tail))))
      (cons rsubC Code.id))

theorem pairC_eval (a b : ℕ) : pairC.eval [a, b] = pure [Nat.pair a b] := by
  by_cases h : a < b
  · obtain ⟨k, hk⟩ : ∃ k, b - a = k + 1 := ⟨b - a - 1, by omega⟩
    simp [pairC, rsubC_eval, hk, maLoop_eval, Nat.pair, h]
    ring
  · have hk : b - a = 0 := by omega
    simp [pairC, rsubC_eval, hk, maLoop_eval, Nat.pair, h, addC_eval]
    ring

/-! ## Unpairing

`unpairC` walks through `ℕ × ℕ` in the order of `Nat.pair`: shell `s` is
`(0, s), …, (s-1, s)` (phase A) followed by `(s, 0), …, (s, s)` (phase B). The loop state is
`p :: c :: a :: b :: v`: the phase `p` (0 = A, 1 = B), the number `c` of steps left in the
phase, the current pair `(a, b)`, and the untouched registers `v`. -/

/-- `unpair (n+1)` in terms of `unpair n`. -/
theorem unpair_succ (n : ℕ) : (n + 1).unpair =
    if n.unpair.1 < n.unpair.2 then
      (if n.unpair.1 + 1 < n.unpair.2 then (n.unpair.1 + 1, n.unpair.2) else (n.unpair.2, 0))
    else (if n.unpair.2 < n.unpair.1 then (n.unpair.1, n.unpair.2 + 1) else (0, n.unpair.1 + 1)) := by
  set a := n.unpair.1
  set b := n.unpair.2
  have hn : n = Nat.pair a b := (Nat.pair_unpair n).symm
  by_cases h : a < b
  · rw [if_pos h]
    by_cases h' : a + 1 < b
    · rw [if_pos h', ← Nat.unpair_pair (a + 1) b]
      congr 1
      simp [Nat.pair, h, h', hn]; ring
    · rw [if_neg h', ← Nat.unpair_pair b 0]
      congr 1
      have : b = a + 1 := by omega
      simp [Nat.pair, h, hn]; rw [this]; ring
  · rw [if_neg h]
    by_cases h' : b < a
    · rw [if_pos h', ← Nat.unpair_pair a (b + 1)]
      congr 1
      have : ¬ a < b + 1 := by omega
      simp [Nat.pair, h, this, hn]; ring
    · rw [if_neg h', ← Nat.unpair_pair 0 (a + 1)]
      congr 1
      have : b = a := by omega
      simp [Nat.pair, h, hn]; rw [this]; ring

/-- Any input ↦ `[1]` (head `1`). -/
def oneC : Code := comp succ zero'

/-- Phase A, end: `a :: b :: v ↦ 1 :: b :: b :: 0 :: v`. -/
def uA0 : Code := cons oneC (cons tail (cons tail (comp zero' (comp tail tail))))
/-- Phase A, inside: `k :: a :: b :: v ↦ 0 :: k :: (a+1) :: b :: v`. -/
def uA1 : Code := comp zero' (cons Code.id (cons (comp succ tail) (comp tail tail)))
/-- Phase B, end: `a :: b :: v ↦ 0 :: a :: 0 :: (a+1) :: v`. -/
def uB0 : Code := comp zero' (cons Code.id (cons zero' (cons succ (comp tail tail))))
/-- Phase B, inside: `k :: a :: b :: v ↦ 1 :: k :: a :: (b+1) :: v`. -/
def uB1 : Code :=
  cons oneC (cons Code.id (cons tail (cons (comp succ (comp tail tail)) (comp tail (comp tail tail)))))
/-- One step of the walk. -/
def uBody : Code := case (case uA0 uA1) (comp (case uB0 uB1) tail)

/-- Register preserving: `unpairC (n :: v) = n.unpair.1 :: n.unpair.2 :: v` (92 nodes).
It starts from `0 :: 0 :: 0 :: 0 :: v` (the virtual end of phase A of shell 0) and takes
`n + 1` steps. -/
def unpairC : Code :=
  comp (comp tail tail)
    (comp (iter uBody) (cons succ (comp zero' (comp zero' (comp zero' (comp zero' tail))))))

theorem uBody_A0 (a b : ℕ) (v : List ℕ) :
    uBody.eval (0 :: 0 :: a :: b :: v) = pure (1 :: b :: b :: 0 :: v) := by
  simp [uBody, uA0, oneC]

theorem uBody_A1 (k a b : ℕ) (v : List ℕ) :
    uBody.eval (0 :: (k + 1) :: a :: b :: v) = pure (0 :: k :: (a + 1) :: b :: v) := by
  simp [uBody, uA1]

theorem uBody_B0 (a b : ℕ) (v : List ℕ) :
    uBody.eval (1 :: 0 :: a :: b :: v) = pure (0 :: a :: 0 :: (a + 1) :: v) := by
  simp [uBody, uB0]

theorem uBody_B1 (k a b : ℕ) (v : List ℕ) :
    uBody.eval (1 :: (k + 1) :: a :: b :: v) = pure (1 :: k :: a :: (b + 1) :: v) := by
  simp [uBody, uB1, oneC]

/-- The walk's state after visiting `n`. -/
def uSt (v : List ℕ) (n : ℕ) : List ℕ :=
  if n.unpair.1 < n.unpair.2 then
    0 :: (n.unpair.2 - 1 - n.unpair.1) :: n.unpair.1 :: n.unpair.2 :: v
  else 1 :: (n.unpair.1 - n.unpair.2) :: n.unpair.1 :: n.unpair.2 :: v

theorem uBody_step (v : List ℕ) (n : ℕ) : uBody.eval (uSt v n) = pure (uSt v (n + 1)) := by
  have hs := unpair_succ n
  unfold uSt
  rw [hs]
  set a := n.unpair.1
  set b := n.unpair.2
  by_cases h : a < b
  · by_cases h' : a + 1 < b
    · obtain ⟨k, hk⟩ : ∃ k, b - 1 - a = k + 1 := ⟨b - 2 - a, by omega⟩
      simp only [h, h', if_true, hk, uBody_A1]
      congr 3; omega
    · have hk : b - 1 - a = 0 := by omega
      have : ¬ b < 0 := by omega
      simp only [h, h', if_true, if_false, hk, uBody_A0, this]
      simp
  · by_cases h' : b < a
    · obtain ⟨k, hk⟩ : ∃ k, a - b = k + 1 := ⟨a - b - 1, by omega⟩
      have : ¬ a < b + 1 := by omega
      simp only [h, h', if_true, if_false, hk, uBody_B1, this]
      congr 3; omega
    · have hk : a - b = 0 := by omega
      simp only [h, h', if_false, hk, uBody_B0]
      simp

/-- The walk's states, starting from the virtual state `0 :: 0 :: 0 :: 0 :: v`. -/
def uSeq (v : List ℕ) : ℕ → List ℕ
  | 0 => 0 :: 0 :: 0 :: 0 :: v
  | n + 1 => uSt v n

theorem unpairC_eval (n : ℕ) (v : List ℕ) :
    unpairC.eval (n :: v) = pure (n.unpair.1 :: n.unpair.2 :: v) := by
  have := iter_eval_seq (s := uBody) (uSeq v) (fun i => ?_) (n + 1) 0
  · simp only [uSeq] at this
    simp only [unpairC, comp_eval, cons_eval, succ_eval, zero'_eval, tail_eval, List.headI_cons,
      List.tail_cons, Nat.succ_eq_add_one, pure_bind, this]
    unfold uSt
    split_ifs <;> simp
  cases i with
  | zero => simp [uSeq, uSt, uBody_A0]
  | succ i => exact uBody_step v i

theorem unpairC_eval_single (n : ℕ) : unpairC.eval [n] = pure [n.unpair.1, n.unpair.2] :=
  unpairC_eval n []

/-! ## The expression language `E` -/

/-- First-order expressions over an environment `env : List ℕ` (variables are positions). -/
inductive E
  | var : ℕ → E
  | const : ℕ → E
  | succ : E → E
  | pred : E → E
  | add : E → E → E
  | sub : E → E → E
  | mul : E → E → E
  /-- `1` if `a ≤ b`, else `0` -/
  | le : E → E → E
  /-- `1` if `a = b`, else `0` -/
  | eq : E → E → E
  | pair : E → E → E
  | fst : E → E
  | snd : E → E
  | div2 : E → E
  | bodd : E → E
  | sqrt : E → E
  /-- `ifz c t f = if c = 0 then t else f` (only the chosen branch is run) -/
  | ifz : E → E → E → E
  /-- `let1 e b`: evaluate `b` in `e :: env` (sharing; the old variables shift by one) -/
  | let1 : E → E → E
  /-- `letU e b`: evaluate `b` in `e.unpair.1 :: e.unpair.2 :: env` (one shared `unpairC`) -/
  | letU : E → E → E
  /-- `letD e b`: evaluate `b` in `e % 2 :: e / 2 :: env` (one shared `divmod2C`) -/
  | letD : E → E → E
  deriving DecidableEq, Repr

namespace E

/-- The constant `0`. -/
abbrev zero : E := const 0

/-- Semantics: `var i` reads `env.getD i 0`. -/
def eval : E → List ℕ → ℕ
  | var i, env => env.getD i 0
  | const n, _ => n
  | succ e, env => e.eval env + 1
  | pred e, env => e.eval env - 1
  | add a b, env => a.eval env + b.eval env
  | sub a b, env => a.eval env - b.eval env
  | mul a b, env => a.eval env * b.eval env
  | le a b, env => if a.eval env ≤ b.eval env then 1 else 0
  | eq a b, env => if a.eval env = b.eval env then 1 else 0
  | pair a b, env => Nat.pair (a.eval env) (b.eval env)
  | fst e, env => (e.eval env).unpair.1
  | snd e, env => (e.eval env).unpair.2
  | div2 e, env => e.eval env / 2
  | bodd e, env => e.eval env % 2
  | sqrt e, env => (e.eval env).sqrt
  | ifz c t f, env => if c.eval env = 0 then t.eval env else f.eval env
  | let1 e b, env => b.eval (e.eval env :: env)
  | letU e b, env => b.eval ((e.eval env).unpair.1 :: (e.eval env).unpair.2 :: env)
  | letD e b, env => b.eval (e.eval env % 2 :: e.eval env / 2 :: env)

/-- Code for `var i`: `env ↦ [env.getD i 0]` (size `7 + 2i`). -/
def varC : ℕ → Code
  | 0 => head
  | i + 1 => comp (varC i) tail

/-- Code for `const n`: `env ↦ [n]` (size `5 + 2n`). -/
def constC : ℕ → Code
  | 0 => Code.zero
  | n + 1 => comp Code.succ (constC n)

theorem varC_eval (i : ℕ) (env : List ℕ) : (varC i).eval env = pure [env.getD i 0] := by
  induction i generalizing env with
  | zero => cases env <;> simp [varC]
  | succ i ih => cases env <;> simp [varC, ih]

theorem constC_eval (n : ℕ) (env : List ℕ) : (constC n).eval env = pure [n] := by
  induction n with
  | zero => simp [constC]
  | succ n ih => simp [constC, ih]

/-- The compiler. Binary operations run their code on `[a, b]` (built by `cons`). -/
def compile : E → Code
  | var i => varC i
  | const n => constC n
  | succ e => comp Code.succ (compile e)
  | pred e => comp predC (compile e)
  | add a b => comp addC (cons (compile a) (compile b))
  | sub a b => comp subC (cons (compile a) (compile b))
  | mul a b => comp mulC (cons (compile a) (compile b))
  | le a b => comp leC (cons (compile a) (compile b))
  | eq a b => comp eqC (cons (compile a) (compile b))
  | pair a b => comp pairC (cons (compile a) (compile b))
  | fst e => comp head (comp unpairC (compile e))
  | snd e => comp tail (comp unpairC (compile e))
  | div2 e => comp div2C (compile e)
  | bodd e => comp boddC (compile e)
  | sqrt e => comp sqrtC (compile e)
  | ifz c t f => comp (case (compile t) (comp (compile f) tail)) (cons (compile c) Code.id)
  | let1 e b => comp (compile b) (cons (compile e) Code.id)
  | letU e b => comp (compile b) (comp unpairC (cons (compile e) Code.id))
  | letD e b => comp (compile b) (comp divmod2C (cons (compile e) Code.id))

theorem compile_eval (e : E) (env : List ℕ) : (compile e).eval env = pure [e.eval env] := by
  induction e generalizing env with
  | var i => exact varC_eval i env
  | const n => exact constC_eval n env
  | succ e ih => simp [compile, eval, ih]
  | pred e ih => simp [compile, eval, ih, predC_eval]
  | add a b iha ihb => simp [compile, eval, iha, ihb, addC_eval]
  | sub a b iha ihb => simp [compile, eval, iha, ihb, subC_eval]
  | mul a b iha ihb => simp [compile, eval, iha, ihb, mulC_eval]
  | le a b iha ihb => simp [compile, eval, iha, ihb, leC_eval]
  | eq a b iha ihb => simp [compile, eval, iha, ihb, eqC_eval]
  | pair a b iha ihb => simp [compile, eval, iha, ihb, pairC_eval]
  | fst e ih => simp [compile, eval, ih, unpairC_eval]
  | snd e ih => simp [compile, eval, ih, unpairC_eval]
  | div2 e ih => simp [compile, eval, ih, div2C_eval]
  | bodd e ih => simp [compile, eval, ih, boddC_eval]
  | sqrt e ih => simp [compile, eval, ih, sqrtC_eval]
  | ifz c t f ihc iht ihf =>
    rcases h : c.eval env with _ | k
    · simp [compile, eval, ihc, iht, h]
    · simp [compile, eval, ihc, ihf, h]
  | let1 e b ihe ihb => simp [compile, eval, ihe, ihb]
  | letU e b ihe ihb => simp [compile, eval, ihe, ihb, unpairC_eval]
  | letD e b ihe ihb => simp [compile, eval, ihe, ihb, divmod2C_eval]

end E

/-- Stack operation: pop `d` cells and push the values of `es`:
`stackOp d es env = es.map (·.eval env) ++ env.drop d`. -/
def stackOp (d : ℕ) : List E → Code
  | [] => tails d
  | e :: es => cons e.compile (stackOp d es)

theorem stackOp_eval (d : ℕ) (es : List E) (env : List ℕ) :
    (stackOp d es).eval env = pure (es.map (·.eval env) ++ env.drop d) := by
  induction es with
  | nil => simp [stackOp]
  | cons e es ih => simp [stackOp, ih, E.compile_eval]

/-! ## Sizes (checked) -/

example : csize addC = 12 := rfl
example : csize cmpLoop = 18 := rfl
example : csize subC = 28 := rfl
example : csize rsubC = 26 := rfl
example : csize leC = 28 := rfl
example : csize eqC = 32 := rfl
example : csize maLoop = 25 := rfl
example : csize mulC = 41 := rfl
example : csize divmod2C = 36 := rfl
example : csize div2C = 38 := rfl
example : csize boddC = 44 := rfl
example : csize sqrtC = 38 := rfl
example : csize pairC = 99 := rfl
example : csize unpairC = 92 := rfl

end Exec

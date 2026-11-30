import Mathlib

open Turing ToPartrec

namespace TPLibScratch
open Code

def csize : Code → ℕ
  | .zero' | .succ | .tail => 1
  | .cons f g | .comp f g | .case f g => csize f + csize g + 1
  | .fix f => csize f + 1

theorem fix_eval_stop {f : Code} {v w : List ℕ} (h : f.eval v = pure (0 :: w)) :
    f.fix.eval v = pure w := by
  rw [fix_eval]
  apply Part.eq_some_iff.2
  apply PFun.fix_stop
  rw [h]
  simp

theorem fix_eval_cont {f : Code} {v w : List ℕ} {n : ℕ} (h : f.eval v = pure ((n + 1) :: w)) :
    f.fix.eval v = f.fix.eval w := by
  rw [fix_eval]
  apply PFun.fix_fwd_eq
  rw [h]
  simp

def iter (s : Code) : Code := fix (case zero' (cons succ (cons Code.id (comp s tail))))

theorem iter_eval_seq {s : Code} (st : ℕ → List ℕ) (hs : ∀ i, s.eval (st i) = pure (st (i + 1)))
    (n m : ℕ) : (iter s).eval (n :: st m) = pure (st (m + n)) := by
  induction n generalizing m with
  | zero => exact fix_eval_stop (by simp)
  | succ n ih =>
    rw [iter, fix_eval_cont (w := n :: st (m + 1)) (n := n) (by simp [hs]), ← iter, ih]
    congr 2; omega

theorem iter_eval {s : Code} {S : List ℕ → List ℕ} (hs : ∀ v, s.eval v = pure (S v)) (n : ℕ)
    (v : List ℕ) : (iter s).eval (n :: v) = pure (S^[n] v) := by
  have := iter_eval_seq (s := s) (fun i => S^[i] v)
    (fun i => by rw [hs]; exact congrArg pure (Function.iterate_succ_apply' S i v).symm) n 0
  simpa using this

/-- `cmpLoop [a, b] = if a ≤ b then [b - a] else [0, a - b]`. -/
def cmpStep : Code := case (comp zero' succ) Code.id
def cmpLoop : Code := iter cmpStep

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

def addC : Code := iter succ

theorem addC_eval (a b : ℕ) : addC.eval [a, b] = pure [a + b] := by
  have := iter_eval_seq (s := succ) (fun i => [b + i]) (fun i => by simp; rfl) a 0
  simpa [Nat.add_comm] using this

def subC : Code := comp (comp head tail) cmpLoop
def flipC : Code := case succ zero
def leC : Code := comp (comp flipC tail) cmpLoop
def eqC : Code := comp (case flipC zero) cmpLoop

theorem subC_eval (a b : ℕ) : subC.eval [a, b] = pure [a - b] := by
  by_cases h : a ≤ b
  · simp [subC, cmpLoop_eval, cmpSt, h]
  · simp [subC, cmpLoop_eval, cmpSt, h]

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

#eval (csize addC, csize subC, csize leC, csize eqC)

end TPLibScratch

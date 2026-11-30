import Mathlib

open Turing ToPartrec

namespace TPLibScratch3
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

def addC : Code := iter succ

theorem addC_eval (a b : ℕ) : addC.eval [a, b] = pure [a + b] := by
  have := iter_eval_seq (s := succ) (fun i => [b + i]) (fun i => by simp; rfl) a 0
  simpa [Nat.add_comm] using this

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

def rsubC : Code := comp head cmpLoop

theorem rsubC_eval (a b : ℕ) : rsubC.eval [a, b] = pure [b - a] := by
  by_cases h : a ≤ b
  · simp [rsubC, cmpLoop_eval, cmpSt, h]
  · simp [rsubC, cmpLoop_eval, cmpSt, h]; omega

def maLoop : Code := iter (cons addC tail)

theorem maLoop_eval (n y x : ℕ) : maLoop.eval [n, y, x] = pure [y + n * x, x] := by
  have := iter_eval_seq (s := cons addC tail) (fun i => [y + i * x, x])
    (fun i => by simp [addC_eval]; ring) n 0
  simpa using this

/-! ### pair -/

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

/-! ### unpair -/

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

def oneC : Code := comp succ zero'

def uA0 : Code := cons oneC (cons tail (cons tail (comp zero' (comp tail tail))))
def uA1 : Code := comp zero' (cons Code.id (cons (comp succ tail) (comp tail tail)))
def uB0 : Code := comp zero' (cons Code.id (cons zero' (cons succ (comp tail tail))))
def uB1 : Code :=
  cons oneC (cons Code.id (cons tail (cons (comp succ (comp tail tail)) (comp tail (comp tail tail)))))
def uBody : Code := case (case uA0 uA1) (comp (case uB0 uB1) tail)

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

/-- loop state after visiting `n` -/
def uSt (v : List ℕ) (n : ℕ) : List ℕ :=
  if n.unpair.1 < n.unpair.2 then 0 :: (n.unpair.2 - 1 - n.unpair.1) :: n.unpair.1 :: n.unpair.2 :: v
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
      have hab : b = a := by omega
      simp only [h, h', if_false, hk, uBody_B0]
      simp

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

#eval (csize rsubC, csize pairC, csize unpairC)

end TPLibScratch3

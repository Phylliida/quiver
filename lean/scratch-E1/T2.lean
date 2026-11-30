import Mathlib

open Turing ToPartrec

namespace TPLibScratch2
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

/-! ### multiplication -/

def maLoop : Code := iter (cons addC tail)

theorem maLoop_eval (n y x : ℕ) : maLoop.eval [n, y, x] = pure [y + n * x, x] := by
  have := iter_eval_seq (s := cons addC tail) (fun i => [y + i * x, x])
    (fun i => by simp [addC_eval]; ring) n 0
  simpa using this

def mulC : Code := comp head (comp maLoop (cons Code.id (comp zero' tail)))

theorem mulC_eval (a b : ℕ) : mulC.eval [a, b] = pure [a * b] := by
  simp [mulC, maLoop_eval]

/-! ### div2 / bodd -/

def dmBody : Code :=
  case (comp (cons succ tail) zero') (comp zero' (cons (comp succ tail) (comp tail tail)))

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

def div2C : Code := comp tail divmod2C
def boddC : Code := comp head divmod2C

theorem div2C_eval (n : ℕ) : div2C.eval [n] = pure [n / 2] := by
  simp [div2C, divmod2C_eval]

theorem boddC_eval (n : ℕ) : boddC.eval [n] = pure [n % 2] := by
  simp [boddC, divmod2C_eval]

/-! ### sqrt -/

def sqBody : Code :=
  case (cons (comp succ (comp succ tail)) (cons succ (comp succ (comp succ tail)))) Code.id

def sqrtC : Code := comp (comp head tail) (iter sqBody)

def sqSt (m : ℕ) : List ℕ := [2 * m.sqrt - (m - m.sqrt * m.sqrt), m.sqrt, 2 * m.sqrt]

theorem sqSt_eq (s r : ℕ) (h : r ≤ 2 * s) : sqSt (s * s + r) = [2 * s - r, s, 2 * s] := by
  have : Nat.sqrt (s * s + r) = s := Nat.sqrt_add_eq s (by omega)
  simp [sqSt, this]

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

#eval (csize mulC, csize divmod2C, csize div2C, csize boddC, csize sqrtC)

end TPLibScratch2

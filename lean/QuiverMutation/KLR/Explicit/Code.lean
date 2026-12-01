import QuiverMutation.KLR.Thue.FixedSeed
import QuiverMutation.Exec.Table

/-!
# Explicit seed, part 1: the explicit universal code and binary block code (KLR port, milestone B1)

New file (not backported). The backported Kegel–Li–Ren library (`QuiverMutation/KLR/`, MIT License,
© 2026 Qiuyu Ren) obtains its universal code from `ToPartrec.Code.exists_code` and its binary block code from
`Classical.choice`. Here both are replaced by explicit data:

* `univ_halting_not_computable`: the explicit universal program `Exec.univCodeE` has undecidable halting;
* `postHalting_not_computable`, `oneTapeHalting_not_computable`: their machine-level undecidability, for any code
  with undecidable halting (their versions assume the specific universal function `fixedUniversalEval`);
* `toBits`, `ofBits`, `ofBits_toBits`, and the explicit 11-bit code `codeΓ₁ : TM1BinaryAdapter.Code Γ₁` built from
  `Exec.encΓ`, `Exec.decΓ` (`Γ₁ = TapeSymbol`, 1250 letters, blank ↦ 0).
-/

namespace Undecidability
namespace Explicit

open Turing

/-! ### The explicit universal program -/

/-- **The explicit universal program has undecidable halting.** -/
theorem univ_halting_not_computable :
    ¬ ComputablePred fun n : ℕ => (Exec.univCodeE.eval [n]).Dom := by
  intro h
  apply ComputablePred.halting_problem 0
  have hred : (fun p : Nat.Partrec.Code => (Nat.Partrec.Code.eval p 0).Dom) ≤₀
      (fun n : ℕ => (Exec.univCodeE.eval [n]).Dom) := by
    refine ⟨fun p => Nat.pair (Encodable.encode p) 0,
      Computable.pair Computable.encode (Computable.const 0), fun p => ?_⟩
    show (p.eval 0).Dom ↔ (Exec.univCodeE.eval [Nat.pair (Encodable.encode p) 0]).Dom
    rw [Exec.univCodeE_eval]
    simp [Exec.U, Nat.unpair_pair, Denumerable.ofNat_encode]
  exact ComputablePred.computable_of_manyOneReducible hred h

/-- Their Post-machine undecidability, for any code with undecidable halting. -/
theorem postHalting_not_computable (c : ToPartrec.Code)
    (hund : ¬ ComputablePred fun n : ℕ => (c.eval [n]).Dom) :
    ¬ ComputablePred fun input : List FixedMachine.TapeSymbol =>
      (@TM0.eval FixedMachine.TapeSymbol FixedMachine.PostState (FixedMachine.postStateInhabited c)
        inferInstance (FixedMachine.postMachine c) input).Dom := by
  intro hhalting
  apply hund
  have h := ComputablePred.computable_of_manyOneReducible
    ⟨FixedMachine.postInput, FixedMachine.postInput_computable, fun _ => Iff.rfl⟩ hhalting
  exact h.of_eq fun n => FixedMachine.post_eval_dom_iff c n

/-- Their one-tape undecidability, for any code with undecidable halting. -/
theorem oneTapeHalting_not_computable (c : ToPartrec.Code)
    (hund : ¬ ComputablePred fun n : ℕ => (c.eval [n]).Dom) :
    ¬ ComputablePred fun input : List FixedMachine.TapeSymbol =>
      (@TM1.eval FixedMachine.TapeSymbol FixedMachine.OneTapeState (Option FixedMachine.Symbol)
        (FixedMachine.oneTapeStateInhabited c) inferInstance inferInstance
        FixedMachine.oneTapeProgram input).Dom := by
  intro hhalting
  apply postHalting_not_computable c hund
  exact hhalting.of_eq fun input => by
    let : Inhabited FixedMachine.OneTapeState := FixedMachine.oneTapeStateInhabited c
    let : Inhabited FixedMachine.PostState := FixedMachine.postStateInhabited c
    rw [FixedMachine.postMachine, TM1to0.tr_eval]

/-! ### Bits -/

/-- The `w` lowest bits of `n`, least significant first. -/
def toBits (w n : ℕ) : List Bool := List.ofFn fun i : Fin w => n.testBit i

/-- The number with the given bits, least significant first. -/
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * ofBits l

lemma toBits_succ (w n : ℕ) : toBits (w + 1) n = n.testBit 0 :: toBits w (n / 2) := by
  simp only [toBits, List.ofFn_succ, Fin.val_zero, Fin.val_succ]
  exact congrArg _ (congrArg List.ofFn (funext fun i => Nat.testBit_succ n i))

lemma ofBits_toBits (w n : ℕ) : ofBits (toBits w n) = n % 2 ^ w := by
  induction w generalizing n with
  | zero => simp [toBits, ofBits, Nat.mod_one]
  | succ w ih =>
    rw [toBits_succ, ofBits, ih, Nat.testBit_zero, pow_succ, mul_comm (2 ^ w) 2, Nat.mod_mul]
    have : (decide (n % 2 = 1)).toNat = n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [this]

lemma toBits_length (w n : ℕ) : (toBits w n).length = w := by simp [toBits]

/-! ### The explicit binary block code -/

/-- The explicit 11-bit block code of the TM1 alphabet `Γ₁` (blank ↦ `0`). -/
def codeΓ₁ : TM1BinaryAdapter.Code Exec.Γ₁ where
  width := 11
  enc x := ⟨toBits 11 (Exec.encΓ x), toBits_length _ _⟩
  dec v := Exec.decΓ (ofBits v.toList)
  enc_blank := Subtype.ext rfl
  dec_enc x := by
    show Exec.decΓ (ofBits (toBits 11 (Exec.encΓ x))) = x
    rw [ofBits_toBits, Nat.mod_eq_of_lt (by have := Exec.encΓ_lt x; norm_num; omega)]
    exact Exec.decΓ_encΓ x

end Explicit
end Undecidability

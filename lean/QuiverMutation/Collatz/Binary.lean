import QuiverMutation.Collatz.FiniteQuotients

/-!
# A binary spelling of `[c, b_n]`

In `G_C` the relator `t⁻¹ a² t = a` gives `t a t⁻¹ = a²`, hence `t a^m t⁻¹ = a^{2m}`. The Horner word

`W(0) = 1`, `W(1) = a`, `W(n) = a^{n mod 2} · t · W(⌊n/2⌋) · t⁻¹` (`n ≥ 2`)

therefore equals `a^n` in `G_C` (`evalW_binW`; it is the free reduction of `∏_{ε_j = 1} t^j a t^{-j}` for
`n = Σ ε_j 2^j`). It is freely reduced, of length `≤ 3 log₂ n + 1` (`binW_length_le`).

* `collatzWordBin n = [c, W(n) b W(n)⁻¹]`, of length `4 |W(n)| + 4` (`collatzWordBin_length`);
* `mk_collatzWordBin : mk (collatzWordBin n) = mk (collatzWord n)` (both are `⁅c, b_n⁆`);
* **`isTrivial_collatzWordBin_iff : IsTrivial collatzRels (collatzWordBin n) ↔ ∃ k, collatz^[k] n = 1`**.
-/

namespace Collatz

open WordProblem
open scoped commutatorElement

/-- The Horner binary spelling of `a^n`. -/
def binW : ℕ → Word 5
  | 0 => []
  | 1 => [(ga, true)]
  | n + 2 => (if n % 2 = 0 then [] else [(ga, true)]) ++
      ((gt, true) :: (binW ((n + 2) / 2) ++ [(gt, false)]))
decreasing_by omega

/-- `W(n) b W(n)⁻¹`, the binary spelling of `b_n`. -/
def bnWordBin (n : ℕ) : Word 5 := binW n ++ ((gb, true) :: invWord (binW n))

/-- `[c, W(n) b W(n)⁻¹]`, the binary spelling of `[c, b_n]`. -/
def collatzWordBin (n : ℕ) : Word 5 := commC (bnWordBin n)

theorem binW_length_le (n : ℕ) : (binW n).length ≤ 3 * Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 => simp [binW]
  | 1 => simp [binW]
  | n + 2 =>
    rw [binW]
    have h := ih ((n + 2) / 2) (by omega)
    have hlog := Nat.log_div_base 2 (n + 2)
    have hpos : 0 < Nat.log 2 (n + 2) := Nat.log_pos (by norm_num) (by omega)
    split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

theorem collatzWordBin_length (n : ℕ) : (collatzWordBin n).length = 4 * (binW n).length + 4 := by
  simp only [collatzWordBin, commC, bnWordBin, invWord, List.length_cons, List.length_append,
    List.length_reverse, List.length_map]
  ring

/-- `W(n) = a^n` in every group where `t a = a² t`. -/
theorem evalW_binW {Q : Type*} [Group Q] (g : Fin 5 → Q) (h : g gt * g ga = g ga ^ 2 * g gt)
    (n : ℕ) : evalW g (binW n) = g ga ^ n := by
  have hc : ∀ m : ℕ, g gt * g ga ^ m * (g gt)⁻¹ = g ga ^ (2 * m) := by
    intro m
    have h1 : g gt * g ga * (g gt)⁻¹ = g ga ^ 2 := by rw [h, mul_inv_cancel_right]
    rw [← conj_pow, h1, ← pow_mul]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 => simp [binW]
  | 1 => simp [binW]
  | n + 2 =>
    rw [binW]
    have e := ih ((n + 2) / 2) (by omega)
    have e2 : g gt * (evalW g (binW ((n + 2) / 2)) * (g gt)⁻¹) = g ga ^ (2 * ((n + 2) / 2)) := by
      rw [e, ← hc, mul_assoc]
    split_ifs with hn
    · simp only [evalW_append, evalW_cons, evalW_nil, cond_true, cond_false, mul_one, one_mul, e2]
      congr 1
      omega
    · simp only [evalW_append, evalW_cons, evalW_nil, cond_true, cond_false, mul_one, e2]
      rw [← pow_succ']
      congr 1
      omega

/-- `W(n) b W(n)⁻¹ = a^n b a^{-n}`. -/
theorem evalW_bnWordBin {Q : Type*} [Group Q] (g : Fin 5 → Q) (h : g gt * g ga = g ga ^ 2 * g gt)
    (n : ℕ) : evalW g (bnWordBin n) = evalW g (bnWord n) := by
  simp only [bnWordBin, bnWord, aPow, evalW_append, evalW_cons, evalW_invWord, evalW_binW g h,
    evalW_replicate_true, evalW_replicate_false, cond_true]

theorem evalW_commC_congr {Q : Type*} [Group Q] (g : Fin 5 → Q) {u u' : Word 5}
    (h : evalW g u = evalW g u') : evalW g (commC u) = evalW g (commC u') := by
  simp only [commC, evalW_cons, evalW_append, evalW_invWord, h]

/-- The binary and unary spellings agree in `G_C`. -/
theorem mk_collatzWordBin (n : ℕ) :
    PresentedGroup.mk (relSet collatzRels) (FreeGroup.mk (collatzWordBin n)) =
      PresentedGroup.mk (relSet collatzRels) (FreeGroup.mk (collatzWord n)) := by
  rw [← evalW_of, ← evalW_of]
  exact evalW_commC_congr _ (evalW_bnWordBin _ pg_rels'.1 n)

/-- `mk (collatzWordBin n) = ⁅c, b_n⁆`. -/
theorem mk_collatzWordBin' (n : ℕ) :
    PresentedGroup.mk (relSet collatzRels) (FreeGroup.mk (collatzWordBin n)) = ⁅pg gc, bP n⁆ := by
  rw [mk_collatzWordBin, mk_collatzWord]

/-- **Collatz group theorem, binary spelling.** -/
theorem isTrivial_collatzWordBin_iff (n : ℕ) :
    IsTrivial collatzRels (collatzWordBin n) ↔ ∃ k, collatz^[k] n = 1 := by
  rw [isTrivial_iff_mk, mk_collatzWordBin, ← isTrivial_iff_mk]
  exact isTrivial_collatzWord_iff' n

end Collatz

/- `W(27) = a t a t t a t a t⁻¹ t⁻¹ t⁻¹ t⁻¹` (length `12`), and the lengths of `W(n)` for
`n = 1, 3, 27, 2^20, 10^9`: `[1, 4, 12, 41, 71]`. -/
#eval Collatz.binW 27
#eval [1, 3, 27, 2 ^ 20, 10 ^ 9].map fun n => (Collatz.binW n).length

/-
Axiom check (`lean/scratch-CZ/Axioms3.lean`, 2026-11-30): `isTrivial_collatzWordBin_iff`, `binW_length_le` depend on
[propext, Classical.choice, Quot.sound].
-/

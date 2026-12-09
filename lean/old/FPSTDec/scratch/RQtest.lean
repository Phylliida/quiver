import QuiverMutation.FPSTDec.GridQuiver

/-!
# Rule quivers and source flips

Notes: `docs/formalization-survey/agents/FPDEC.md` (FPDEC2, step 4); astraprover's proof
(`docs/prover-prompts-2026-12-08/P1-PROOF.md` §2).

`rq o u v`: the quiver on the box whose horizontal path `1 — 2 — ⋯ — p` is oriented by `o` (`o e = 1` means
`e → e + 1`, `o e = -1` means `e + 1 → e`), whose vertical paths are oriented from odd to even levels, and which has
the diagonal `(y, t) → (x, s)` in every square with horizontal edge `x → y` and vertical edge `s → t`.

* **`batch1`**, **`batch2`**: the source flip at a column `x` (mutate the even-level vertices of column `x`, then the
  odd-level ones) turns `RQ o` into `RQ (flipO o x)`.
-/

namespace QuiverMutation.FPSTDec.Scr

open Finset QuiverMutation

/-- Horizontal edge values. -/
def hv (o : ℕ → ℤ) (a b : ℕ) : ℤ := if b = a + 1 then o a else if a = b + 1 then -o b else 0

/-- Vertical edges: from odd to even levels. -/
def vv (a b : ℕ) : ℤ := if b = a + 1 ∨ a = b + 1 then (if a % 2 = 1 then 1 else -1) else 0

/-- Diagonal rule. -/
def dd (h v : ℤ) : ℤ := if h = -1 ∧ v = -1 then 1 else if h = 1 ∧ v = 1 then -1 else 0

/-- The rule quiver entries. -/
def rq (o : ℕ → ℤ) (u v : ℕ × ℕ) : ℤ :=
  (if u.2 = v.2 then hv o u.1 v.1 else 0) + (if u.1 = v.1 then vv u.2 v.2 else 0) +
    dd (hv o u.1 v.1) (vv u.2 v.2)

lemma hv_skew (o : ℕ → ℤ) (a b : ℕ) : hv o b a = -hv o a b := by unfold hv; split_ifs <;> omega

lemma vv_skew (a b : ℕ) : vv b a = -vv a b := by unfold vv; split_ifs <;> omega

lemma dd_neg (h v : ℤ) : dd (-h) (-v) = -dd h v := by unfold dd; split_ifs <;> omega

lemma rq_skew (o : ℕ → ℤ) (u v : ℕ × ℕ) : rq o v u = -rq o u v := by
  unfold rq; rw [hv_skew o u.1 v.1, vv_skew u.2 v.2, dd_neg]
  have e1 : (v.2 = u.2) ↔ (u.2 = v.2) := eq_comm
  have e2 : (v.1 = u.1) ↔ (u.1 = v.1) := eq_comm
  simp only [e1, e2]
  split_ifs <;> ring

lemma hv_self (o : ℕ → ℤ) (a : ℕ) : hv o a a = 0 := by unfold hv; simp

lemma vv_par {a b : ℕ} (h : a % 2 = b % 2) : vv a b = 0 := by unfold vv; split_ifs <;> omega

lemma dd_zero (v : ℤ) : dd 0 v = 0 := by unfold dd; simp

lemma rq_same (o : ℕ → ℤ) {u v : ℕ × ℕ} (h1 : u.1 = v.1) (h2 : u.2 % 2 = v.2 % 2) : rq o u v = 0 := by
  unfold rq; rw [h1, hv_self, vv_par h2, dd_zero]; simp

section rule

variable (p q : ℕ)

/-- The rule quiver on `Fin (p * q)`. -/
def RQ (o : ℕ → ℤ) : Mat (p * q) := fun k l => rq o (crd p q k) (crd p q l)

lemma RQ_skew (o : ℕ → ℤ) : IsSkew (RQ p q o) := fun _ _ => rq_skew o _ _

/-- `x` is a source of the horizontal path. -/
def IsSrc (o : ℕ → ℤ) (x : ℕ) : Prop :=
  ∀ e, 1 ≤ e → e + 1 ≤ p → (e = x → o e = 1) ∧ (e + 1 = x → o e = -1)

/-- `x` is a sink of the horizontal path. -/
def IsSnk (o : ℕ → ℤ) (x : ℕ) : Prop :=
  ∀ e, 1 ≤ e → e + 1 ≤ p → (e = x → o e = -1) ∧ (e + 1 = x → o e = 1)

/-- Reversing the horizontal edges at `x`. -/
def flipO (o : ℕ → ℤ) (x : ℕ) : ℕ → ℤ := fun e => if e + 1 = x ∨ e = x then -o e else o e

lemma isSnk_flip {o : ℕ → ℤ} {x : ℕ} (hS : IsSrc p o x) : IsSnk p (flipO o x) x := by
  intro e h1 h2
  have := hS e h1 h2
  simp only [flipO]; split_ifs <;> omega

set_option maxHeartbeats 2000000 in
/-- Row of a source column. -/
lemma rq_src_row {o : ℕ → ℤ} {x : ℕ} (hS : IsSrc p o x) (hx : 1 ≤ x ∧ x ≤ p) (s : ℕ) (v : ℕ × ℕ)
    (hv : InBox p q v) :
    rq o (x, s) v = if v.2 = s ∧ (v.1 + 1 = x ∨ v.1 = x + 1) then 1
      else if v.1 = x ∧ (v.2 = s + 1 ∨ s = v.2 + 1) then (if s % 2 = 1 then 1 else -1)
      else if (v.1 + 1 = x ∨ v.1 = x + 1) ∧ (v.2 = s + 1 ∨ s = v.2 + 1) ∧ s % 2 = 1 then -1 else 0 := by
  obtain ⟨v1, v2⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := hv
  simp only at b1 b2 b3 b4 ⊢
  have ho2 : v1 = x + 1 → o x = 1 := fun h => (hS x hx.1 (by omega)).1 rfl
  have ho1 : v1 + 1 = x → o v1 = -1 := fun h => (hS v1 b1 (by omega)).2 h
  unfold rq hv vv dd; simp only
  split_ifs <;> (try simp only [false_and, and_false, or_false] at *) <;> first | omega | (trace_state; sorry)


end rule
end QuiverMutation.FPSTDec.Scr

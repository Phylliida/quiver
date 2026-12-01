/-
Backported from https://github.com/32805433/Small-Groups, commit 4a302a9ce13b5aa39f1db413df511be39df4ef31,
original path `SmallPresentation/UniversalGroup/Host/PositiveEvaluation.lean`. MIT License, © 2026 SmallGroups contributors, © 2026 Qiuyu Ren,
© 2026 Universal Group contributors (see `QuiverMutation/Ren/LICENSE` and `QuiverMutation/Ren/LICENSES/`).
Adapted to Lean v4.30.0-rc2 / the Mathlib of this repository with minimal edits
(import paths; everything wrapped in an outer `namespace Ren` to avoid clashes with the KLR backport).
-/
module

public import QuiverMutation.Ren.Compat.Imports  -- port: import hub (see that file)
public import QuiverMutation.Ren.UniversalGroup.Simulator.Data
public import Mathlib.Tactic.Group

@[expose] public section

set_option autoImplicit true

namespace Ren

/-!
# Evaluation of positive words

Positive-word evaluation preserves conjugation and splits products of
commuting letters. Commutation also extends to a generated subgroup.
-/

namespace UniversalGroup

namespace PositiveEvaluation

def value {H : Type*} [Group H] (v : Fin 2 → H) (w : PositiveWord) : H := (w.map v).prod

@[simp] theorem value_nil {H : Type*} [Group H] (v : Fin 2 → H) : value v [] = 1 := rfl
@[simp] theorem value_cons {H : Type*} [Group H] (v : Fin 2 → H) (i : Fin 2) (w) :
    value v (i :: w) = v i * value v w := rfl

theorem value_commute {H : Type*} [Group H] (z : H) (v : Fin 2 → H)
    (hv : ∀ i, Commute z (v i)) (w : PositiveWord) : Commute z (value v w) := by
  induction w with
  | nil => exact Commute.one_right z
  | cons i w ih => exact (hv i).mul_right ih

theorem value_conj {H : Type*} [Group H] (z : H) (v : Fin 2 → H) (w : PositiveWord) :
    value (fun i => z * v i * z⁻¹) w = z * value v w * z⁻¹ := by
  induction w with
  | nil => simp
  | cons i w ih => rw [value_cons, value_cons, ih]; group

theorem value_mul {H : Type*} [Group H] (v v' : Fin 2 → H)
    (hc : ∀ i j, Commute (v' i) (v j)) (w : PositiveWord) :
    value (fun i => v i * v' i) w = value v w * value v' w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [value_cons, ih]
    have hh := value_commute (v' i) v (hc i) w
    calc
      (v i * v' i) * (value v w * value v' w) =
        v i * (v' i * value v w) * value v' w := by group
      _ = (v i * value v w) * (v' i * value v' w) := by rw [hh.eq]; group

theorem commute_closure {A H : Type*} [Group A] [Group H] (φ : A →* H)
    (z : H) (S : Set A) (hs : ∀ x ∈ S, Commute z (φ x))
    {x : A} (hx : x ∈ Subgroup.closure S) : Commute z (φ x) := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact hs x hx
  | one => simp
  | mul x y _ _ hx hy => simpa using hx.mul_right hy
  | inv x _ hx => simpa using hx.inv_right

end PositiveEvaluation

end UniversalGroup

end Ren

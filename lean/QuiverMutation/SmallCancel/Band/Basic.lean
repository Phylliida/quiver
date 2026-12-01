import QuiverMutation.SmallCancel.Corridor.Pinch
import QuiverMutation.Collatz.Tern.CUses
import QuiverMutation.Collatz.Tern.KStruct
import QuiverMutation.Collatz.Tern.ExtWalk

/-!
# The band count, part 1: basic notions

`docs/collatz/BAND-BLUEPRINT.md`, §8. Stable letters `t, s` (`stTS`) and `c` (`stC`); the weight `wtL` of a loop
(1 iff it contains `t` or `s`, so it is invariant under rotation and inversion); the `B3`-value `valB` of words in
`a, b, p`; derivations as lollipop lists.
-/

namespace SmallCancel.Band

open SmallCancel.Diagram Collatz Collatz.Tern WordProblem

/-- The letters `t, s`. -/
def stTS (q : Fin 6 × Bool) : Bool := q.1 = 2 || q.1 = 3

/-- The letter `c`. -/
def stC (q : Fin 6 × Bool) : Bool := q.1 = 4

theorem stTS_finv (a : Fin 6 × Bool) : stTS (finv a) = stTS a := rfl

theorem stC_finv (a : Fin 6 × Bool) : stC (finv a) = stC a := rfl

/-- The weight of a loop. -/
def wtL (l : Word 6) : ℕ := if l.countP stTS = 0 then 0 else 1

theorem countP_rinv {st : Fin 6 × Bool → Bool} (hst : ∀ a, st (finv a) = st a) (l : Word 6) :
    (rinv finv l).countP st = l.countP st := by
  simp only [rinv, List.countP_reverse, List.countP_map]
  exact List.countP_congr fun x _ => by simp [hst]

theorem countP_rotated {st : Fin 6 × Bool → Bool} {l l' : Word 6} (h : l.IsRotated l') :
    l.countP st = l'.countP st :=
  (h.perm).countP_eq _

theorem wtL_rot {l l' : Word 6} (h : l.IsRotated l') : wtL l = wtL l' := by
  simp only [wtL, countP_rotated (st := stTS) h]

theorem wtL_rinv (l : Word 6) : wtL (rinv finv l) = wtL l := by
  simp only [wtL, countP_rinv stTS_finv]

/-- The images of the base letters in `B3`. -/
noncomputable def vB : Fin 6 → B3 := ![A3, b3, 1, 1, 1, P3]

/-- The `B3`-value of a word. -/
noncomputable def valB (w : Word 6) : B3 := evalW vB w

theorem valB_append (w w' : Word 6) : valB (w ++ w') = valB w * valB w' := evalW_append _ _ _

/-- Words in `a, b, p`. -/
def IsBase (w : Word 6) : Prop := ∀ q ∈ w, q.1 = 0 ∨ q.1 = 1 ∨ q.1 = 5

theorem evalW_gT6_base : ∀ {w : Word 6}, IsBase w → evalW gT6 w = tern3Tower.emb (valB w)
  | [], _ => by simp [valB]
  | q :: w, hw => by
    have h1 := evalW_gT6_base (w := w) (fun p hp => hw p (List.mem_cons_of_mem _ hp))
    rcases q with ⟨j, b⟩
    simp only [valB, evalW_cons, map_mul] at h1 ⊢
    rw [h1]
    congr 1
    rcases hw (j, b) List.mem_cons_self with h | h | h <;> simp only at h <;> subst h <;>
      cases b <;> simp [gT6, vB]

/-- A base word trivial under `gT6` has trivial `B3`-value. -/
theorem valB_eq_one {w : Word 6} (hw : IsBase w) (h : evalW gT6 w = 1) : valB w = 1 := by
  rw [evalW_gT6_base hw] at h
  exact tern3Tower.inj (h.trans (map_one _).symm)

/-! ### Derivations as lollipop lists -/

/-- The cost of a lollipop list. -/
def costL (L : List (Word 6 × Word 6)) : ℕ := (L.map fun q => wtL q.2).sum

/-- A cval list as a lollipop list. -/
def toLol (out : List (FreeGroup (Fin 6) × Word 6 × ℕ)) : List (Word 6 × Word 6) :=
  out.map fun e => (e.1.toWord, rinv finv e.2.1)

theorem mk_rinv (l : Word 6) : FreeGroup.mk (rinv finv l) = (FreeGroup.mk l)⁻¹ := by
  rw [FreeGroup.inv_mk]; rfl

theorem mk_lolWord : ∀ (L : List (Word 6 × Word 6)),
    FreeGroup.mk (lolWord finv L) = (L.map fun q => FreeGroup.mk q.1 * FreeGroup.mk q.2 *
      (FreeGroup.mk q.1)⁻¹).prod
  | [] => rfl
  | q :: L => by
    rw [show lolWord finv (q :: L) = (q.1 ++ q.2 ++ rinv finv q.1) ++ lolWord finv L by simp [lolWord],
      ← FreeGroup.mul_mk, mk_lolWord L, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_rinv]
    simp

theorem mk_lolWord_toLol (out : List (FreeGroup (Fin 6) × Word 6 × ℕ)) :
    FreeGroup.mk (lolWord finv (toLol out)) = cval out := by
  rw [mk_lolWord, toLol, cval, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  show FreeGroup.mk e.1.toWord * FreeGroup.mk (rinv finv e.2.1) * (FreeGroup.mk e.1.toWord)⁻¹ =
    e.1 * (FreeGroup.mk e.2.1)⁻¹ * e.1⁻¹
  rw [FreeGroup.mk_toWord, mk_rinv]

theorem costL_toLol (out : List (FreeGroup (Fin 6) × Word 6 × ℕ)) :
    costL (toLol out) = (out.map fun e => wtL e.2.1).sum := by
  simp [costL, toLol, List.map_map, Function.comp_def, wtL_rinv]

end SmallCancel.Band

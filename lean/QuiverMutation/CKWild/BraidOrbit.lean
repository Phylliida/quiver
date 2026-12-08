import QuiverMutation.CKWild.Core
import QuiverMutation.BraidCompanion

/-!
# The signed braid orbit of a unipotent companion gives transport data

Conventions of `docs/note-braid-orbit-acyclic.md` §1 (Fomin–Neville, *Cyclically ordered quivers*,
arXiv:2406.03604, Defs. `def:Bn-action`, `def:signed-braid-group`): `B_n^±` acts on sequences
`V = (v_0, …, v_{n-1})` of vectors with the form `χ(x, y) = xᵀUy`; `σ_i` replaces `(v_i, v_{i+1})` by
`(s_{v_i}(v_{i+1}), v_i)` (`braidSig`), `σ_i⁻¹` replaces it by `(v_{i+1}, s_{v_{i+1}}(v_i))`
(`braidSigInv`), and `ρ_a` negates `v_a` (`braidRho`); here `s_v(x) = x − (χ(v,x) + χ(x,v)) v`
(`reflU`). The orbit of `U` is the set of Gram matrices `(χ(v_a, v_b))` of the sequences reached
from the standard basis (`InBraidOrbit`).

Main result: for `U = companion Q` (`Q` skew, upper labelled), every sequence in the orbit consists
of real roots of `Q` whose reflections generate `W` (`braidReach_roots`, `braidReach_gen`); hence
`U' ∈ B_n^±·U` gives transport data `IsTransport Q U' (colMat V)` (`isTransport_of_braidOrbit`).
-/

namespace QuiverMutation

namespace CKWild

open Matrix

variable {n : ℕ}

/-- The inverse braid generator `σ_i⁻¹` (`0`-indexed): positions `i, i+1` become
`v_{i+1}, s_{v_{i+1}}(v_i)`. -/
def braidSigInv (U : Mat n) (i : ℕ) (V : Fin n → Vec n) : Fin n → Vec n := fun a =>
  if h : a.val = i ∧ i + 1 < n then V ⟨i + 1, h.2⟩
  else if h' : a.val = i + 1 then reflU U (V a) (V ⟨i, by omega⟩) else V a

/-- One generator of the signed braid group `B_n^±` (or its inverse) acting on a sequence. -/
inductive BraidStep (U : Mat n) : (Fin n → Vec n) → (Fin n → Vec n) → Prop
  | sig (i : ℕ) (V : Fin n → Vec n) : BraidStep U V (braidSig U i V)
  | sigInv (i : ℕ) (V : Fin n → Vec n) : BraidStep U V (braidSigInv U i V)
  | rho (a : Fin n) (V : Fin n → Vec n) : BraidStep U V (braidRho a V)

/-- `U'` lies in the `B_n^±`-orbit of the upper unitriangular `U`: it is the Gram matrix of a
sequence reached from the standard basis by braid generators, their inverses and sign changes. -/
def InBraidOrbit (U U' : Mat n) : Prop :=
  ∃ V : Fin n → Vec n, Relation.ReflTransGen (BraidStep U) simple V ∧ gramSeq U V = U'

/-! ### The reflections `s_v` are those of the Cartan form -/

lemma bil_add_transpose (U : Mat n) (x y : Vec n) : bil (U + Uᵀ) x y = bil U x y + bil U y x := by
  simp only [bil, add_mulVec, dotProduct_add]
  congr 1
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]

lemma reflU_eq_reflMat {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) (v x : Vec n) :
    reflU (companion Q) v x = reflMat (cartan Q) v *ᵥ x := by
  rw [reflMat_mulVec, reflU, symb, cartan_eq_companion_add hskew hup, bil_add_transpose]

/-! ### Invariants along the orbit -/

section Invariants

variable {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q)
include hskew hup

lemma braidStep_roots {V V' : Fin n → Vec n} (h : BraidStep (companion Q) V V')
    (hV : ∀ a, IsRealRoot (cartan Q) (V a)) : ∀ a, IsRealRoot (cartan Q) (V' a) := by
  have hS := isCartanLike_cartan hskew
  cases h with
  | sig i V =>
    intro a
    unfold braidSig
    split_ifs
    · rw [reflU_eq_reflMat hskew hup]; exact ((hV a).reflMat_isW hS).isRealRoot (hV _)
    · exact hV _
    · exact hV a
  | sigInv i V =>
    intro a
    unfold braidSigInv
    split_ifs
    · exact hV _
    · rw [reflU_eq_reflMat hskew hup]; exact ((hV a).reflMat_isW hS).isRealRoot (hV _)
    · exact hV a
  | rho b V =>
    intro a
    unfold braidRho
    by_cases hab : a = b
    · subst hab; rw [Function.update_self]; exact (hV a).neg hS
    · rw [Function.update_of_ne hab]; exact hV a

omit hup in
/-- `s_{s_v(x)} = s_v s_x s_v` for a real root `v`. -/
lemma reflMat_refl_conj {v x : Vec n} (hv : IsRealRoot (cartan Q) v) :
    reflMat (cartan Q) (reflMat (cartan Q) v *ᵥ x) =
      reflMat (cartan Q) v * reflMat (cartan Q) x * reflMat (cartan Q) v := by
  have hS := isCartanLike_cartan hskew
  have hss := reflMat_mul_self (hv.bil_self hS)
  exact reflMat_mulVec_conj hS (hv.reflMat_isW hS) hss hss x

lemma braidStep_gen {V V' : Fin n → Vec n} (h : BraidStep (companion Q) V V')
    (hV : ∀ a, IsRealRoot (cartan Q) (V a)) :
    ∀ b, IsWgen (cartan Q) V' (reflMat (cartan Q) (V b)) := by
  have hS := isCartanLike_cartan hskew
  cases h with
  | sig i V =>
    intro b
    by_cases hi : i + 1 < n
    · set i0 : Fin n := ⟨i, by omega⟩
      set i1 : Fin n := ⟨i + 1, hi⟩
      have e0 : braidSig (companion Q) i V i0 = reflMat (cartan Q) (V i0) *ᵥ V i1 := by
        unfold braidSig; rw [dif_pos ⟨rfl, hi⟩, reflU_eq_reflMat hskew hup]
      have e1 : braidSig (companion Q) i V i1 = V i0 := by
        unfold braidSig; rw [dif_neg (by simp [i1]), dif_pos rfl]
      have eo : ∀ a : Fin n, a ≠ i0 → a ≠ i1 → braidSig (companion Q) i V a = V a := by
        intro a h0 h1
        unfold braidSig
        rw [dif_neg (fun h => h0 (Fin.ext h.1)), dif_neg (fun h => h1 (Fin.ext h))]
      by_cases hb0 : b = i0
      · rw [hb0, ← e1]; exact IsWgen.gen i1
      by_cases hb1 : b = i1
      · -- `s_{v_{i+1}} = s_{v_i} s_{v'_i} s_{v_i}`, with `v_i = v'_{i+1}`
        have hc := reflMat_refl_conj hskew (x := V i1) (hV i0)
        have hss := reflMat_mul_self ((hV i0).bil_self hS)
        have : reflMat (cartan Q) (V b) = reflMat (cartan Q) (V i0) *
            reflMat (cartan Q) (braidSig (companion Q) i V i0) * reflMat (cartan Q) (V i0) := by
          rw [e0, hc, hb1]
          simp only [← Matrix.mul_assoc]
          rw [hss, Matrix.one_mul, Matrix.mul_assoc, hss, Matrix.mul_one]
        rw [this, ← e1]
        exact ((IsWgen.gen i1).comp (IsWgen.gen i0)).comp (IsWgen.gen i1)
      · rw [← eo b hb0 hb1]; exact IsWgen.gen b
    · have hid : braidSig (companion Q) i V = V := by
        funext a
        unfold braidSig
        rw [dif_neg (fun h => hi h.2), dif_neg (fun h => by have := a.isLt; omega)]
      rw [hid]; exact IsWgen.gen b
  | sigInv i V =>
    intro b
    by_cases hi : i + 1 < n
    · set i0 : Fin n := ⟨i, by omega⟩
      set i1 : Fin n := ⟨i + 1, hi⟩
      have e0 : braidSigInv (companion Q) i V i0 = V i1 := by
        unfold braidSigInv; rw [dif_pos ⟨rfl, hi⟩]
      have e1 : braidSigInv (companion Q) i V i1 = reflMat (cartan Q) (V i1) *ᵥ V i0 := by
        unfold braidSigInv; rw [dif_neg (by simp [i1]), dif_pos rfl, reflU_eq_reflMat hskew hup]
      have eo : ∀ a : Fin n, a ≠ i0 → a ≠ i1 → braidSigInv (companion Q) i V a = V a := by
        intro a h0 h1
        unfold braidSigInv
        rw [dif_neg (fun h => h0 (Fin.ext h.1)), dif_neg (fun h => h1 (Fin.ext h))]
      by_cases hb1 : b = i1
      · rw [hb1, ← e0]; exact IsWgen.gen i0
      by_cases hb0 : b = i0
      · have hc := reflMat_refl_conj hskew (x := V i0) (hV i1)
        have hss := reflMat_mul_self ((hV i1).bil_self hS)
        have : reflMat (cartan Q) (V b) = reflMat (cartan Q) (V i1) *
            reflMat (cartan Q) (braidSigInv (companion Q) i V i1) * reflMat (cartan Q) (V i1) := by
          rw [e1, hc, hb0]
          simp only [← Matrix.mul_assoc]
          rw [hss, Matrix.one_mul, Matrix.mul_assoc, hss, Matrix.mul_one]
        rw [this, ← e0]
        exact ((IsWgen.gen i0).comp (IsWgen.gen i1)).comp (IsWgen.gen i0)
      · rw [← eo b hb0 hb1]; exact IsWgen.gen b
    · have hid : braidSigInv (companion Q) i V = V := by
        funext a
        unfold braidSigInv
        rw [dif_neg (fun h => hi h.2), dif_neg (fun h => by have := a.isLt; omega)]
      rw [hid]; exact IsWgen.gen b
  | rho c V =>
    intro b
    by_cases hbc : b = c
    · have : reflMat (cartan Q) (V b) = reflMat (cartan Q) (braidRho c V b) := by
        rw [hbc]; unfold braidRho; rw [Function.update_self, reflMat_neg]
      rw [this]; exact IsWgen.gen b
    · have : braidRho c V b = V b := by unfold braidRho; rw [Function.update_of_ne hbc]
      rw [← this]; exact IsWgen.gen b

lemma braidReach_inv {V : Fin n → Vec n}
    (h : Relation.ReflTransGen (BraidStep (companion Q)) simple V) :
    (∀ a, IsRealRoot (cartan Q) (V a)) ∧
      ∀ k, IsWgen (cartan Q) V (reflMat (cartan Q) (simple k)) := by
  induction h with
  | refl => exact ⟨fun a => .simple a, fun k => IsWgen.gen k⟩
  | tail _ hstep ih =>
    obtain ⟨hr, hg⟩ := ih
    exact ⟨braidStep_roots hskew hup hstep hr,
      fun k => IsWgen.of_gens (braidStep_gen hskew hup hstep hr) (hg k)⟩

/-- **The braid orbit gives transport data.** -/
theorem isTransport_of_braidOrbit {U' : Mat n} (h : InBraidOrbit (companion Q) U') :
    ∃ L : Mat n, IsTransport Q U' L := by
  obtain ⟨V, hV, hgram⟩ := h
  obtain ⟨hr, hg⟩ := braidReach_inv hskew hup hV
  have hcol : (fun a => colMat V *ᵥ simple a) = V := funext fun a => colMat_mulVec_simple V a
  refine ⟨colMat V, ?_, fun a => ?_, fun k => ?_⟩
  · rw [← hgram]; ext a b; rw [transpose_colMat_mul_mul_apply]; rfl
  · rw [colMat_mulVec_simple]; exact hr a
  · rw [hcol]; exact hg k

end Invariants

end CKWild

end QuiverMutation

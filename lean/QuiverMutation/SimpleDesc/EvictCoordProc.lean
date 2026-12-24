import QuiverMutation.SimpleDesc.EvictCoordModelsD
import Mathlib.Data.Fin.Tuple.Sort

/-!
# LEVICT coordinate sorts, part 4: the procedures for `A_m`, `D_m` (`LEVICT-PROOF.md` §6, Theorem 6.3)

Computable coordinate procedures returning the pair (sorted total, final functional):
* `coordA m p` (`A_m`): coordinates `λ = Σ_j p_j ω_j`, `λ'` = `λ` sorted increasingly (`Tuple.sort`);
* `coordD k p` (`D_{k+2}`): `λ'` = the `D` signed sort `dsort` (absolute values sorted decreasingly, all signs
  negative except possibly the last, fixed by the parity of the number of positive entries).
The total is `t_j = ω_j·(λ − λ')` (Lemma 6.4(a)), the final functional `q_i = λ'·α_i`.

**Theorem LEVICT item 4 (finite types)**: `coordA_spec`, `coordD_spec` — the total is a sorted total
(`EndTot`), and every sort of `p` has exactly this total and this final functional.
-/

namespace QuiverMutation.SimpleDesc.EvictCoord

open Finset Affine Phase UGFinite

set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [DecidableEq J] {r : ℕ}

/-- The coordinates `Σ_j p_j ω_j` of a functional. -/
def lamOf (ω : J → Fin r → ℚ) (p : J → ℤ) : Fin r → ℚ := ∑ j, (p j : ℚ) • ω j

lemma coord_lamOf {αZ : J → Fin r → ℤ} {ω : J → Fin r → ℚ} (hω : IsCoweight αZ ω) (p : J → ℤ) :
    (ofZ αZ 0).coord (lamOf ω p) = castF p := by
  funext i
  simp only [Model.coord, ofZ, lamOf, Pi.zero_apply, add_zero, dot_sum_left, dot_smul_left]
  rw [sum_eq_single i (fun b _ hb => by rw [hω i b, if_neg (Ne.symm hb), mul_zero]) (by simp),
    hω i i, if_pos rfl, mul_one]; rfl

/-- Floor-defined outputs equal the integer endpoint data. -/
lemma spec_of_endpoint {G : Matrix J J ℤ} {p t q : J → ℤ} (T Qv : J → ℚ) (hT : ∀ j, (t j : ℚ) = T j)
    (hQ : castF q = Qv) (hend : EndTot G p t) (hu : ∀ w, Sorted G p w → regG G p w = t ∧ playG G p w = q) :
    EndTot G p (fun j => ⌊T j⌋) ∧
      ∀ w, Sorted G p w → regG G p w = (fun j => ⌊T j⌋) ∧ playG G p w = (fun j => ⌊Qv j⌋) := by
  have e1 : (fun j => ⌊T j⌋) = t := funext fun j => by rw [← hT, Int.floor_intCast]
  have e2 : (fun j => ⌊Qv j⌋) = q := funext fun j => by rw [← hQ]; exact Int.floor_intCast (q j)
  rw [e1, e2]; exact ⟨hend, hu⟩

/-! ### `A_m` -/

/-- **Procedure `A_m`**: sort the coordinates increasingly. Returns (total, final functional). -/
def coordA (m : ℕ) (p : Fin m → ℤ) : (Fin m → ℤ) × (Fin m → ℤ) :=
  let l := lamOf (ωA m) p
  let μ := l ∘ Tuple.sort l
  (fun j => ⌊dot (ωA m j) (l - μ)⌋, fun j => ⌊(mA m).coord μ j⌋)

/-- **Theorem LEVICT item 4, `A_m`** (`LEVICT-PROOF.md` Theorem 6.3): the procedure returns the sorted total
`R*(p)` and the final functional of every sort. -/
theorem coordA_spec (m : ℕ) (p : Fin m → ℤ) :
    EndTot (gramZ (aZ m)) p (coordA m p).1 ∧
      ∀ w, Sorted (gramZ (aZ m)) p w → regG (gramZ (aZ m)) p w = (coordA m p).1 ∧
        playG (gramZ (aZ m)) p w = (coordA m p).2 := by
  set l := lamOf (ωA m) p
  set μ := l ∘ Tuple.sort l
  have hp : castF p = (mA m).coord l := (coord_lamOf (coweight_A m) p).symm
  have hμ : ∀ j, (mA m).coord μ j ≤ 0 := by
    intro i
    simp only [Model.coord, mA, ofZ, aZ, Pi.zero_apply, add_zero]
    rw [show (fun k => ((Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (m + 1) → ℤ) k : ℚ)) =
      Pi.single i.castSucc 1 - Pi.single i.succ 1 from castZ_ss _ _, dot_ss]
    have := Tuple.monotone_sort l (show i.castSucc ≤ i.succ from Fin.castSucc_le_succ i)
    simp only [μ]; linarith
  obtain ⟨t, q, hq, hl, -, hend, hu⟩ := Model.endpoint_pd (gcm_A m) (posDefZ_of_coweight (coweight_A m))
    (cutConn_A m) (isGram_ofZ _ _) hp (reach_A m _ l) hμ
  exact spec_of_endpoint _ _ (fun j => Model.tot_pd (M := mA m) (coweight_A m) hl j) hq hend hu

/-! ### The `D` signed sort -/

/-- **The `D` signed sort**: `v = −|l|` sorted increasingly; the last entry is negated when `l` has an odd number
of positive entries. -/
def dsort {k : ℕ} (l : Fin (k + 2) → ℚ) : Fin (k + 2) → ℚ :=
  let v : Fin (k + 2) → ℚ := fun t => -|l t|
  let s := v ∘ Tuple.sort v
  if Even (univ.filter fun t => 0 < l t).card then s
  else Function.update s (Fin.last (k + 1)) (-(s (Fin.last (k + 1))))

section DS

variable {k : ℕ} {M : Model J (k + 2)} {ν : Fin (k + 2) → J}

lemma reach_dsort (h : DStruct M ν) (l : Fin (k + 2) → ℚ) : M.Reach l (dsort l) := by
  set v : Fin (k + 2) → ℚ := fun t => -|l t| with hv
  set σ := Tuple.sort v
  set P := univ.filter fun t => 0 < l t with hP
  have hflip : flip P l = v := by
    funext t; simp only [flip, hP, mem_filter, mem_univ, true_and, hv]
    split_ifs with ht
    · rw [abs_of_pos ht]
    · rw [abs_of_nonpos (not_lt.1 ht), neg_neg]
  unfold dsort
  simp only
  split_ifs with he
  · have := (reach_DS_flipEven h P he l).trans (reach_DS_perm h σ _)
    rwa [hflip] at this
  · set j := σ (Fin.last (k + 1))
    set S := if j ∈ P then P.erase j else insert j P with hS
    have he' : ¬ Even P.card := he
    have hSe : Even S.card := by
      rw [Nat.not_even_iff_odd] at he'
      rw [hS]; split_ifs with hj
      · rw [card_erase_of_mem hj]; rcases he' with ⟨c, hc⟩; exact ⟨c, by omega⟩
      · rw [card_insert_of_notMem hj]; rcases he' with ⟨c, hc⟩; exact ⟨c + 1, by omega⟩
    have hfS : flip S l = Function.update v j (-v j) := by
      funext t
      rw [Function.update_apply]
      by_cases htj : t = j
      · rw [if_pos htj, htj]
        by_cases hj : j ∈ P
        · have hpos : 0 < l j := by simpa [hP] using hj
          simp only [flip, hS, if_pos hj, mem_erase, ne_eq, not_true_eq_false, false_and, if_false, hv,
            abs_of_pos hpos, neg_neg]
        · have hpos : ¬ 0 < l j := by simpa [hP] using hj
          simp only [flip, hS, if_neg hj, mem_insert, true_or, if_true, hv, abs_of_nonpos (not_lt.1 hpos), neg_neg]
      · rw [if_neg htj]
        have hmem : t ∈ S ↔ t ∈ P := by rw [hS]; split_ifs <;> simp [htj]
        simp only [flip, hmem]
        exact congrFun hflip t
    have := (reach_DS_flipEven h S hSe l).trans (reach_DS_perm h σ _)
    rw [hfS] at this
    convert this using 1
    funext t
    simp only [Function.comp_apply, Function.update_apply]
    by_cases ht : t = Fin.last (k + 1)
    · subst ht; simp only [j, σ, hv, Function.comp_apply, neg_neg, if_pos rfl]
    · rw [if_neg ht, if_neg (fun e => ht (σ.injective e))]

/-- The finite-part functional of the `D` signed sort is `≤ 0`. -/
lemma dsort_nonpos (l : Fin (k + 2) → ℚ) (i : Fin (k + 2)) :
    dot (dsort l) (fun t => (dZ k i t : ℚ)) ≤ 0 := by
  set v : Fin (k + 2) → ℚ := fun t => -|l t| with hv
  set s := v ∘ Tuple.sort v with hs
  have hmono : Monotone s := Tuple.monotone_sort v
  have hneg : ∀ t, s t ≤ 0 := fun t => by simp only [hs, hv, Function.comp_apply]; exact neg_nonpos.2 (abs_nonneg _)
  have hlast : ∀ x : Fin (k + 2), x ≠ Fin.last (k + 1) → dsort l x = s x := by
    intro x hx; unfold dsort; split_ifs
    · rfl
    · rw [Function.update_apply, if_neg hx]
  have hl : dsort l (Fin.last (k + 1)) = s (Fin.last (k + 1)) ∨
      dsort l (Fin.last (k + 1)) = -s (Fin.last (k + 1)) := by
    unfold dsort; split_ifs
    · left; rfl
    · right; simp only [hs, hv, Function.comp_apply, neg_neg, Function.update_self]
  have hkk : (⟨k, by omega⟩ : Fin (k + 2)) ≠ Fin.last (k + 1) := by rw [Ne, Fin.ext_iff]; simp
  have hsk : s ⟨k, by omega⟩ ≤ s (Fin.last (k + 1)) := hmono (Fin.le_last _)
  rw [castD]
  split_ifs with hi
  · rw [dot_ss]
    by_cases hik : i.val + 1 ≤ k
    · rw [hlast i (by rw [Ne, Fin.ext_iff]; simp; omega), hlast _ (by rw [Ne, Fin.ext_iff]; simp; omega)]
      have := hmono (show i ≤ ⟨i.val + 1, by omega⟩ from Fin.le_def.2 (by simp))
      linarith
    · have hik' : i = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
      have e : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := Fin.ext (by simp; omega)
      rw [e, hik', hlast _ hkk]
      have := hneg (Fin.last (k + 1))
      rcases hl with h | h <;> rw [h] <;> linarith
  · rw [dot_sa, hlast _ hkk]
    have := hneg (Fin.last (k + 1)); have := hneg ⟨k, by omega⟩
    rcases hl with h | h <;> rw [h] <;> linarith

end DS

/-! ### `D_{k+2}` -/

/-- **Procedure `D_{k+2}`**: the signed sort of the coordinates. Returns (total, final functional). -/
def coordD (k : ℕ) (p : Fin (k + 2) → ℤ) : (Fin (k + 2) → ℤ) × (Fin (k + 2) → ℤ) :=
  let l := lamOf (ωD k) p
  let μ := dsort l
  (fun j => ⌊dot (ωD k j) (l - μ)⌋, fun j => ⌊(mD k).coord μ j⌋)

/-- **Theorem LEVICT item 4, `D_m`** (`m = k + 2 ≥ 3`; `LEVICT-PROOF.md` Theorem 6.3). -/
theorem coordD_spec (k : ℕ) (hk : 1 ≤ k) (p : Fin (k + 2) → ℤ) :
    EndTot (gramZ (dZ k)) p (coordD k p).1 ∧
      ∀ w, Sorted (gramZ (dZ k)) p w → regG (gramZ (dZ k)) p w = (coordD k p).1 ∧
        playG (gramZ (dZ k)) p w = (coordD k p).2 := by
  set l := lamOf (ωD k) p
  have hp : castF p = (mD k).coord l := (coord_lamOf (coweight_D k) p).symm
  have hμ : ∀ j, (mD k).coord (dsort l) j ≤ 0 := fun i => by
    simp only [Model.coord, mD, ofZ, Pi.zero_apply, add_zero]; exact dsort_nonpos l i
  obtain ⟨t, q, hq, hl, -, hend, hu⟩ := Model.endpoint_pd (gcm_D k) (posDefZ_of_coweight (coweight_D k))
    (cutConn_D k hk) (isGram_ofZ _ _) hp (reach_dsort (dStruct_mD k) l) hμ
  exact spec_of_endpoint _ _ (fun j => Model.tot_pd (M := mD k) (coweight_D k) hl j) hq hend hu

end QuiverMutation.SimpleDesc.EvictCoord

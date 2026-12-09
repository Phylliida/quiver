import QuiverMutation.COQ2.TreeAlex

/-!
# General leaf recursion for Alexander polynomials ([FN, §10])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

For a quiver `B` on `{v_1, …, v_{m+2}}` (identity linear order) whose last vertex is joined only to
the vertex `p` (by `b = b_{p,last}` arrows),
`Δ_B(t) = (t - 1) Δ_{B - v_last}(t) + b² t Δ_{B - v_last - p}(t)`
(**`alexPoly_leaf_gen`**), where all subquivers carry the induced linear order. This generalizes
`COQ2.alexPoly_leaf` (where `p` is the second-to-last vertex).
-/

namespace QuiverMutation.COQ4

open Matrix QuiverMutation QuiverMutation.COQ Polynomial

variable {m k n : ℕ}

/-- The unipotent companion commutes with restriction along an increasing map. -/
lemma companion_submatrix_of_strictMono (B : Mat n) {e : Fin k → Fin n} (he : StrictMono e) :
    companion (B.submatrix e e) = (companion B).submatrix e e := by
  ext a b
  simp only [companion, submatrix_apply, he.injective.eq_iff, he.lt_iff_lt]

/-- `Δ` of the restriction along an increasing map is the corresponding principal minor of
`t U - Uᵀ`. -/
lemma alexPoly_submatrix_of_strictMono (B : Mat n) {e : Fin k → Fin n} (he : StrictMono e) :
    alexPoly (companion (B.submatrix e e)) =
      (((X : ℤ[X]) • (companion B).map (C : ℤ →+* ℤ[X]) - (companion B)ᵀ.map C).submatrix e e).det := by
  rw [companion_submatrix_of_strictMono B he, alexPoly]
  congr 1

lemma succAbove_castSucc_comp (p : Fin (m + 1)) :
    (p.castSucc.succAbove ∘ Fin.castSucc : Fin m → Fin (m + 2)) = Fin.castSucc ∘ p.succAbove := by
  funext i
  simp only [Function.comp_apply]
  by_cases h : i.castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_castSucc_of_lt _ _ h]
  · rw [not_lt] at h
    rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.succAbove_castSucc_of_le _ _ h]
    rfl

/-- **General leaf recursion** for Alexander polynomials (identity linear order): if the last
vertex is joined to no vertex other than `p`, then
`Δ_B = (t - 1) Δ_{B - last} + b² t Δ_{B - last - p}` with `b = b_{p,last}`. -/
theorem alexPoly_leaf_gen (B : Mat (m + 2)) (hB : IsSkew B) (p : Fin (m + 1))
    (hleaf : ∀ j : Fin (m + 2), j ≠ p.castSucc → B j (Fin.last (m + 1)) = 0) :
    alexPoly (companion B) =
      (X - 1) * alexPoly (companion (B.submatrix Fin.castSucc Fin.castSucc)) +
        X * (C (B p.castSucc (Fin.last (m + 1)))) ^ 2 *
          alexPoly (companion (B.submatrix (Fin.castSucc ∘ p.succAbove)
            (Fin.castSucc ∘ p.succAbove))) := by
  set U := companion B
  set M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ[X] := (X : ℤ[X]) • U.map C - Uᵀ.map C with hM
  set b := B p.castSucc (Fin.last (m + 1))
  have hMe : ∀ i j, M i j = X * C (U i j) - C (U j i) := fun i j => by
    simp [hM, map_apply, transpose_apply, smul_eq_mul]
  have hU : ∀ i j, U i j = if i = j then 1 else if i < j then -B i j else 0 := fun i j => rfl
  have hmono1 : StrictMono (Fin.castSucc : Fin (m + 1) → Fin (m + 2)) := Fin.strictMono_castSucc
  have hmono2 : StrictMono (Fin.castSucc ∘ p.succAbove : Fin m → Fin (m + 2)) :=
    Fin.strictMono_castSucc.comp (Fin.strictMono_succAbove p)
  rw [alexPoly_submatrix_of_strictMono B hmono1, alexPoly_submatrix_of_strictMono B hmono2, alexPoly]
  change M.det = (X - 1) * (M.submatrix _ _).det + X * C b ^ 2 * (M.submatrix _ _).det
  have hpl : p.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last p
  have hpl' : p.castSucc < Fin.last (m + 1) := Fin.castSucc_lt_last p
  rw [det_succ_row M (Fin.last (m + 1)),
    Fintype.sum_eq_add (Fin.last (m + 1)) p.castSucc hpl.symm]
  swap
  · intro j ⟨hj1, hj2⟩
    have hjl : j < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last j) hj1
    rw [hMe, hU, hU, if_neg (Ne.symm hj1), if_neg (not_lt.2 hjl.le), if_neg hj1, if_pos hjl,
      hleaf j hj2]
    simp
  have hlast : M (Fin.last (m + 1)) (Fin.last (m + 1)) = X - 1 := by
    rw [hMe, hU]; simp
  have hpen : M (Fin.last (m + 1)) p.castSucc = C b := by
    rw [hMe, hU, hU, if_neg (Ne.symm hpl), if_neg (not_lt.2 hpl'.le), if_neg hpl, if_pos hpl']
    simp [b]
  rw [hlast, hpen, Fin.succAbove_last]
  -- the minor at `p`: expand along its last column
  set N := M.submatrix Fin.castSucc p.castSucc.succAbove with hN
  have hs : p.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
    rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last p)]; rfl
  have hNcol : ∀ i : Fin (m + 1), N i (Fin.last m) = if i = p then -(X * C b) else 0 := by
    intro i
    simp only [hN, submatrix_apply, hs]
    have h1 : i.castSucc ≠ Fin.last (m + 1) := Fin.castSucc_ne_last i
    have h2 : i.castSucc < Fin.last (m + 1) := Fin.castSucc_lt_last i
    rw [hMe, hU, hU, if_neg h1, if_pos h2, if_neg (Ne.symm h1), if_neg (not_lt.2 h2.le)]
    by_cases hi : i = p
    · rw [if_pos hi, hi]; simp [b]
    · rw [if_neg hi, hleaf _ (fun e => hi (Fin.castSucc_injective _ e))]
      simp
  have hNdet : N.det = (-1) ^ ((p : ℕ) + m) * (-(X * C b)) *
      (M.submatrix (Fin.castSucc ∘ p.succAbove) (Fin.castSucc ∘ p.succAbove)).det := by
    rw [det_succ_column N (Fin.last m), Fintype.sum_eq_single p]
    · rw [hNcol, if_pos rfl, Fin.succAbove_last, Fin.val_last]
      congr 2
      ext a c
      simp only [hN, submatrix_apply, Function.comp_apply]
      rw [← Function.comp_apply (f := p.castSucc.succAbove) (g := Fin.castSucc),
        succAbove_castSucc_comp]
      rfl
    · intro i hi
      rw [hNcol, if_neg hi]; simp
  rw [hNdet]
  have e1 : ((-1 : ℤ[X]) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ))) = 1 := by
    rw [← two_mul, pow_mul]; simp
  have e2 : ((-1 : ℤ[X]) ^ ((Fin.last (m + 1) : ℕ) + (p.castSucc : ℕ))) *
      (-1) ^ ((p : ℕ) + m) = -1 := by
    rw [← pow_add, Fin.val_last, Fin.coe_castSucc,
      show m + 1 + (p : ℕ) + ((p : ℕ) + m) = 2 * ((p : ℕ) + m) + 1 by ring, pow_succ, pow_mul]
    simp
  rw [e1]
  linear_combination (-(X * C b ^ 2 *
    (M.submatrix (Fin.castSucc ∘ p.succAbove) (Fin.castSucc ∘ p.succAbove)).det)) * e2

end QuiverMutation.COQ4

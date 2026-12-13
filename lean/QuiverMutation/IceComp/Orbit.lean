import QuiverMutation.IceComp.Construct

/-!
# Block orbits of `X` and the subgroup `N` (`ICEC-PROOF.md` §7, (7.1), Lemma 7.3)

For a word `w` over the letters, with `Z = φ(w) X`:

* `reach_of_N`: if `w ∈ N` then some whole-block word `β` carries the data `ev(X)` to `ev(Z)`;
* `N_of_reach`: conversely, if a whole-block word carries `ev(X)` to `ev(Z)` then `w ∈ N`.

The second uses `Tang.RepJ.prod_mem_OmegaJ` (`W ⊆ Λ̂(M) ∪ Λ̂(M)·s`), `s(X) = X`, injectivity of `ev`
(Lemma 7.1) and the trivial stabilizer of `X` (`stab_X` + `stab_dv`, Lemma 7.3).
-/

namespace IceComp

open Matrix Tang QuiverMutation

lemma Lam_mulVec (a b Z : Matrix (Fin 2) (Fin 2) ℤ) : Lam a b *ᵥ vec2 Z = vec2 (a * Z * adj2 b) := by
  funext ⟨i, j⟩
  simp only [Lam, vec2, mulVec, dotProduct, sum_V4, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma vec2_injective : Function.Injective vec2 := by
  intro X Y h
  ext i j
  exact congrFun h (i, j)

lemma Smat_X : Smat *ᵥ vec2 Xm = vec2 Xm := by
  rw [Smat, refl_mulVec]
  funext q
  simp [Tang.bil, vec2, Xm]

/-- The stabilizer equation `P X = X Q` makes `d` an eigenvector of `P` and of `Q⁻¹`. -/
lemma stab_X {P Q : Matrix (Fin 2) (Fin 2) ℤ} (h : P * Xm = Xm * Q) :
    P *ᵥ dv = (Q 1 1 - Q 0 1) • dv ∧ adj2 Q *ᵥ dv = (Q 1 1 - Q 0 1) • dv := by
  have e : ∀ i j, (P * Xm) i j = (Xm * Q) i j := fun i j => by rw [h]
  have e00 := e 0 0
  have e01 := e 0 1
  have e11 := e 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Xm, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one] at e00 e01 e11
  constructor
  · funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, dv] <;> linarith
  · funext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, dv, adj2] <;> linarith

variable {k : ℕ} (R : List (WordProblem.Word k))

/-- `w ∈ N` ⇒ the data `ev(φ(w) X)` is reached from `ev(X)` by whole-block moves. -/
theorem reach_of_N (w : LW k) (hw : FreeGroup.mk w ∈ NsubJ (TL R)) (o : Fin (mP R) → Fin (mP R) → ℤ) :
    ∃ β : List (Fin (mP R)), (bst (AP R) (o, xP R) β).2 = evP R (vec2 ((Rk k).wmat w * Xm)) := by
  obtain ⟨l, hl⟩ := ((Rk k).mem_NJ_iff_refl (hasGens R) w).1 hw
  refine ⟨l.reverse, (ev_prod R o (vec2 Xm) l).trans ?_⟩
  congr 1
  have : (l.map fun i => refl (nv R i)) = l.map fun i => refl ((Rk k).vJ ([] :: TL R) i) := rfl
  rw [this, hl, Lam_mulVec, show adj2 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 by
    ext i j; fin_cases i <;> fin_cases j <;> rfl, Matrix.mul_one]

/-- The converse: if whole-block moves carry `ev(X)` to `ev(φ(w) X)`, then `w ∈ N`. -/
theorem N_of_reach (w : LW k) (o : Fin (mP R) → Fin (mP R) → ℤ) (β : List (Fin (mP R)))
    (h : (bst (AP R) (o, xP R) β).2 = evP R (vec2 ((Rk k).wmat w * Xm))) :
    FreeGroup.mk w ∈ NsubJ (TL R) := by
  rw [← List.reverse_reverse β, xP, ev_prod] at h
  have h1 := evP_injective R h
  have hl : ∀ y ∈ β.reverse.map (fun i => refl (nv R i)),
      y ∈ Set.range fun i => refl ((Rk k).vJ ([] :: TL R) i) := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨i, rfl⟩
  obtain ⟨m, hm, hcase⟩ := (Rk k).prod_mem_OmegaJ (TL R) _ hl
  -- in both cases `φ(m.1) X adj φ(m.2) = φ(w) X`
  have key : ((Rk k).phi m.1 : Matrix (Fin 2) (Fin 2) ℤ) * Xm *
      adj2 ((Rk k).phi m.2 : Matrix (Fin 2) (Fin 2) ℤ) = (Rk k).wmat w * Xm := by
    apply vec2_injective
    rw [← Lam_mulVec, ← h1]
    rcases hcase with hc | hc
    · rw [hc]; rfl
    · rw [hc, ← mulVec_mulVec, Smat_X]; rfl
  set P : Matrix (Fin 2) (Fin 2) ℤ := ((Rk k).phi ((FreeGroup.mk w)⁻¹ * m.1) : Matrix (Fin 2) (Fin 2) ℤ)
  set Q : Matrix (Fin 2) (Fin 2) ℤ := ((Rk k).phi m.2 : Matrix (Fin 2) (Fin 2) ℤ)
  have hPQ : P * Xm = Xm * Q := by
    have hw : (Rk k).wmat w = ((Rk k).phi (FreeGroup.mk w) : Matrix (Fin 2) (Fin 2) ℤ) :=
      (Rk k).wmat_eq_phi w
    have hQ : adj2 Q * Q = 1 := by
      rw [adj2_eq_adjugate, adjugate_mul, Matrix.SpecialLinearGroup.det_coe, one_smul]
    have hinv : ((Rk k).phi (FreeGroup.mk w)⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
        ((Rk k).phi (FreeGroup.mk w) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one,
        Matrix.SpecialLinearGroup.coe_one]
    calc P * Xm = ((Rk k).phi (FreeGroup.mk w)⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) *
          (((Rk k).phi m.1 : Matrix (Fin 2) (Fin 2) ℤ) * Xm * adj2 Q) * Q := by
          simp only [P, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, hQ, Matrix.mul_one]
      _ = Xm * Q := by
          rw [key, hw, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  obtain ⟨hP, hQ⟩ := stab_X hPQ
  have ha := stab_dv lidx_injective lidx_pos _ _ hP
  have hb : m.2⁻¹ = 1 := by
    refine stab_dv lidx_injective lidx_pos _ (Q 1 1 - Q 0 1) ?_
    have : ((Rk k).phi m.2⁻¹ : Matrix (Fin 2) (Fin 2) ℤ) = adj2 Q := (Rk k).coe_phi_inv m.2
    exact this ▸ hQ
  have e1 : m.1 = FreeGroup.mk w := (inv_mul_eq_one.1 ha).symm
  have e2 : m.2 = 1 := inv_eq_one.1 hb
  have hm' : (FreeGroup.mk w, (1 : FreeGroup (Ltr k))) ∈ MsubJ (TL R) := by
    rw [← e1, ← e2]; exact hm
  exact (mem_NJ_iff_mem_MJ (hasGens R) _).2 hm'

end IceComp

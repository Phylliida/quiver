import QuiverMutation.McMullen.EqCerts

/-!
# Strictness: a connected indefinite quiver not of type `E₁₀` has a root `> λ_L`

See `EqCerts.lean` for the proof outline and the certificates.
-/

namespace QuiverMutation

namespace McMullen

open Matrix LPattern UGFinite UGStrategy

variable {n : ℕ}

lemma exists_boundary {B : Mat n} {P : Fin n → Prop} {i j : Fin n} (h : Relation.ReflTransGen (Adj B) i j)
    (hi : P i) (hj : ¬ P j) : ∃ a b, P a ∧ ¬ P b ∧ Adj B a b := by
  induction h with
  | refl => exact absurd hi hj
  | tail _ hbc ih =>
    rename_i b c _
    by_cases hb : P b
    · exact ⟨b, c, hb, hj, hbc⟩
    · exact ih hb

lemma cartan_le_neg_one {B : Mat n} {p q : Fin n} (hpq : p ≠ q) (h : B p q ≠ 0) : cartan B p q ≤ -1 := by
  simp only [cartan, if_neg hpq]
  have := abs_pos.2 h
  omega

/-- **Strict Lehmer bound.** A connected skew-symmetric `B` with indefinite Cartan form that is not of type
`E₁₀` has a real root of its Coxeter polynomial strictly above `λ_L` (indeed `≥ 6/5`). -/
theorem rho_gt_lehmer {B : Mat n} (hskew : IsSkew B) (hconn : IsConnected B)
    (hnot : ∃ v : Vec n, bil (cartan B) v v < 0) (hne : ¬ IsE10 B) :
    ∃ r : ℝ, lehmer < r ∧ (coxPoly ℝ B).IsRoot r := by
  have hA := gcm_cartan hskew
  have key : ∃ S : Finset (Fin n), ∃ y, LWit (cartan B) S y (1 / 100) := by
    rcases pattern_lemma_or hA (le_refl _) Finset.univ (not_psdon_of_bil hnot) with ⟨S, -, y, hy⟩ | ⟨v, hv, hE⟩
    · exact ⟨S, y, hy⟩
    have hdomT : ∀ a b, a ≠ b → cartan B (v a) (v b) ≤ B_T126 a b := fun a b hab => by
      rcases T126_edge a b hab with h0 | h1 | h2
      · rw [h0]; exact hA.off _ _ (hv.ne hab)
      · exact hE _ h1
      · rw [hA.symm]; exact hE _ h2
    by_cases hsurj : Function.Surjective v
    · by_cases hex : ∃ a b : Fin 10, a < b ∧ cartan B (v a) (v b) < B_T126 a b
      · obtain ⟨a, b, hab, hlt⟩ := hex
        obtain ⟨hd, hw, hc⟩ := pair_ok a b hab
        refine wit_of_dom hA (by norm_num) hd hw hc v hv fun i j hij => ?_
        simp only [pairB]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · rw [hA.symm, T126_symm]; omega
        · simpa using hdomT i j hij
      · exfalso
        apply hne
        push Not at hex
        refine ⟨Equiv.ofBijective v ⟨hv, hsurj⟩, fun a b => ?_⟩
        simp only [Equiv.ofBijective_apply]
        rcases lt_trichotomy a b with h | rfl | h
        · exact le_antisymm (hdomT a b h.ne) (hex a b h)
        · rw [hA.diag, T126_diag]
        · rw [hA.symm, T126_symm]
          exact le_antisymm (hdomT b a h.ne) (hex b a h)
    · obtain ⟨j, hj⟩ : ∃ j, ∀ a, v a ≠ j := by
        unfold Function.Surjective at hsurj; push Not at hsurj; exact hsurj
      obtain ⟨p, x, ⟨a, rfl⟩, hx, hadj⟩ := exists_boundary (P := fun z => ∃ a, v a = z) (hconn (v 0) j)
        ⟨0, rfl⟩ (fun ⟨a, ha⟩ => hj a ha)
      push Not at hx
      obtain ⟨hd, hw, hc⟩ := pend_ok a
      set g : Fin 11 → Fin n := fun i => if h : i.val < 10 then v ⟨i.val, h⟩ else x with hgdef
      have hg10 : ∀ i : Fin 11, ¬ i.val < 10 → g i = x := fun i h => by simp only [hgdef, dif_neg h]
      have hgv : ∀ (i : Fin 11) (h : i.val < 10), g i = v ⟨i.val, h⟩ := fun i h => by simp only [hgdef, dif_pos h]
      have hg : Function.Injective g := by
        intro i j hij
        by_cases hi : i.val < 10 <;> by_cases hj : j.val < 10
        · rw [hgv i hi, hgv j hj] at hij
          exact Fin.ext (by simpa using hv hij)
        · rw [hgv i hi, hg10 j hj] at hij; exact absurd hij (hx _)
        · rw [hg10 i hi, hgv j hj] at hij; exact absurd hij.symm (hx _)
        · exact Fin.ext (by omega)
      refine wit_of_dom hA (by norm_num) hd hw hc g hg fun i j hij => ?_
      have hxa : x ≠ v a := fun h => hx a h.symm
      by_cases hi : i.val < 10 <;> by_cases hj : j.val < 10
      · rw [hgv i hi, hgv j hj]
        simp only [pendB, dif_pos (And.intro hi hj)]
        exact hdomT _ _ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
      · rw [hgv i hi, hg10 j hj]
        simp only [pendB, dif_neg (show ¬ (i.val < 10 ∧ j.val < 10) from fun h => hj h.2), if_neg hij]
        have hja : j.val ≠ a.val := by omega
        by_cases hia : i.val = a.val
        · rw [if_pos (Or.inl hia)]
          have : (⟨i.val, hi⟩ : Fin 10) = a := Fin.ext hia
          rw [this]
          exact cartan_le_neg_one hxa.symm hadj
        · rw [if_neg (by tauto)]
          exact hA.off _ _ (hx _)
      · rw [hg10 i hi, hgv j hj]
        simp only [pendB, dif_neg (show ¬ (i.val < 10 ∧ j.val < 10) from fun h => hi h.1), if_neg hij]
        have hia : i.val ≠ a.val := by omega
        by_cases hja : j.val = a.val
        · rw [if_pos (Or.inr hja)]
          have : (⟨j.val, hj⟩ : Fin 10) = a := Fin.ext hja
          rw [this]
          refine cartan_le_neg_one hxa ?_
          rw [hskew]; exact neg_ne_zero.2 hadj
        · rw [if_neg (by tauto)]
          exact hA.off _ _ (fun h => hx _ h.symm)
      · exact absurd (Fin.ext (by omega)) hij
  obtain ⟨S, y, hy⟩ := key
  obtain ⟨z, hz, ⟨k, hk⟩, hCz⟩ := vec_of_lwit hskew hy
  obtain ⟨r, hr, hroot⟩ := root_ge_of_vec hskew (a := 2 + 1 / 100) (t := 6 / 5) (by norm_num) (by norm_num)
    (by norm_num) hz hk (fun j => by have := hCz j; linarith)
  exact ⟨r, by linarith [lehmer_bounds.2], hroot⟩

end McMullen

end QuiverMutation

import QuiverMutation.COQ.Extras

/-!
# Four-vertex quivers: proper cyclic orderings ([FN, Prop 13.2])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

**`fn_prop_13_2`**: a `4`-vertex quiver has a proper cyclic ordering iff it is not a vortex.

Proof. `⇒` is [FN, Cor 13.3] (`COQ.fn_cor_13_3`). For `⇐`, properness at a vertex and vortices
depend only on the signs of the entries of `B`, so `B` may be replaced by its sign pattern
(`sgnMat`), one of `3^6 = 729` skew-symmetric `{0, ±1}`-matrices `mkS x`. For each of them that is
not a vortex, one of the six cyclic orderings `(0, π 1, π 2, π 3)` is proper at every vertex
(without wiggles); this finite statement (`check4`) is verified by `decide` (kernel reduction, no
`native_decide`).
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ

instance (B : Mat 4) (o : Equiv.Perm (Fin 4)) (j : Fin 4) : Decidable (IsProperAt B o j) := by
  unfold IsProperAt CycOrd opos; infer_instance

instance (B : Mat 4) : Decidable (ContainsVortex B) := by
  unfold ContainsVortex; infer_instance

/-- Sign code: `0 ↦ 0`, `1 ↦ 1`, `2 ↦ -1`. -/
def dec3 : Fin 3 → ℤ := ![0, 1, -1]

/-- The skew-symmetric sign matrix with upper entries `dec3 x_ij`. -/
def mkS (x01 x02 x03 x12 x13 x23 : Fin 3) : Mat 4 :=
  !![0, dec3 x01, dec3 x02, dec3 x03;
    -dec3 x01, 0, dec3 x12, dec3 x13;
    -dec3 x02, -dec3 x12, 0, dec3 x23;
    -dec3 x03, -dec3 x13, -dec3 x23, 0]

/-- The six cyclic orderings of `{0, 1, 2, 3}`, written with `0` first. -/
def ord6 : Fin 6 → Equiv.Perm (Fin 4) :=
  ![1, Equiv.swap 2 3, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 2 3,
    Equiv.swap 1 3 * Equiv.swap 2 3, Equiv.swap 1 3]

set_option maxRecDepth 100000 in
/-- **The finite check**: every non-vortex `{0, ±1}`-pattern on four vertices has a cyclic ordering
that is proper at every vertex. -/
theorem check4 : ∀ x01 x02 x03 x12 x13 x23 : Fin 3,
    ¬ ContainsVortex (mkS x01 x02 x03 x12 x13 x23) →
      ∃ k : Fin 6, ∀ j, IsProperAt (mkS x01 x02 x03 x12 x13 x23) (ord6 k) j := by
  decide +kernel

/-- The sign code of an integer. -/
def code3 (x : ℤ) : Fin 3 := if 0 < x then 1 else if x < 0 then 2 else 0

lemma dec3_code3 (x : ℤ) : dec3 (code3 x) = Int.sign x := by
  unfold code3 dec3
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [h, not_lt.2 h.le, Int.sign_eq_neg_one_of_neg h]
  · simp
  · simp [h, Int.sign_eq_one_of_pos h]

/-- The sign pattern of `B`. -/
def sgnMat {n : ℕ} (B : Mat n) : Mat n := fun i j => Int.sign (B i j)

lemma sgnMat_pos {n : ℕ} (B : Mat n) (i j : Fin n) : 0 < sgnMat B i j ↔ 0 < B i j := by
  unfold sgnMat; exact Int.sign_pos_iff

lemma isProperAt_sgnMat {n : ℕ} (B : Mat n) (o : Equiv.Perm (Fin n)) (j : Fin n) :
    IsProperAt (sgnMat B) o j ↔ IsProperAt B o j := by
  unfold IsProperAt; simp only [sgnMat_pos]

lemma containsVortex_sgnMat {n : ℕ} (B : Mat n) : ContainsVortex (sgnMat B) ↔ ContainsVortex B := by
  unfold ContainsVortex; simp only [sgnMat_pos]

lemma sgnMat_eq_mkS {B : Mat 4} (hB : IsSkew B) :
    sgnMat B = mkS (code3 (B 0 1)) (code3 (B 0 2)) (code3 (B 0 3)) (code3 (B 1 2)) (code3 (B 1 3))
      (code3 (B 2 3)) := by
  have hd : ∀ i, B i i = 0 := fun i => by have := hB i i; omega
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sgnMat, mkS, dec3_code3, hd, hB 0 1, hB 0 2, hB 0 3, hB 1 2, hB 1 3, hB 2 3, Int.sign_neg]

/-- **[FN, Prop 13.2]** A `4`-vertex quiver has a proper cyclic ordering if and only if it is not a
vortex. -/
theorem fn_prop_13_2 {B : Mat 4} (hB : IsSkew B) : (∃ o, IsProperCOQ B o) ↔ ¬ ContainsVortex B := by
  refine ⟨fun ⟨o, ho⟩ hv => fn_cor_13_3 hB hv o ho, fun hV => ?_⟩
  rw [← containsVortex_sgnMat, sgnMat_eq_mkS hB] at hV
  obtain ⟨k, hk⟩ := check4 _ _ _ _ _ _ hV
  refine ⟨ord6 k, fun j => ⟨ord6 k, WEquiv.refl _ _, ?_⟩⟩
  rw [← isProperAt_sgnMat, sgnMat_eq_mkS hB]
  exact hk j

end QuiverMutation.COQ2

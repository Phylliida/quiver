import QuiverMutation.Positivity.GCSD

/-!
# Lexicographic functionals and iterated decompositions (`docs/formalization-survey/pos/CSDPOS.md` A2)

For `z : Fin n → Γ`, `q : Fin n → Γ'` the functional `lexZ z q : Fin n → Γ ×ₗ Γ'` compares first by `z`, then by `q`.
**`zeroPart_lexZ`**: the middle factor of `g` at `lexZ z q` is the middle factor at `q` of the middle factor at `z`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ} {Γ Γ' : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']

/-- The ordered-group structure of `Γ ×ₗ Γ'` along the instance path used by `zeroPart`. -/
instance lexProdOrd : @IsOrderedAddMonoid (Γ ×ₗ Γ')
    (@AddCommGroup.toAddCommMonoid _ instAddCommGroupLex)
    (@PartialOrder.toPreorder _ (@LinearOrder.toPartialOrder _ (Prod.Lex.instLinearOrder Γ Γ'))) where
  add_le_add_left a b h c := (inferInstance : IsOrderedAddMonoid (Γ ×ₗ Γ')).add_le_add_left a b h c

/-- The lexicographic functional: first `z`, then `q`. -/
def lexZ (z : Fin n → Γ) (q : Fin n → Γ') : Fin n → Γ ×ₗ Γ' := fun i => toLex (z i, q i)

lemma sum_lex (z : Fin n → Γ) (q : Fin n → Γ') (a : Fin n →₀ ℕ) (s : Finset (Fin n)) :
    ∑ i ∈ s, a i • toLex (z i, q i) = toLex (∑ i ∈ s, a i • z i, ∑ i ∈ s, a i • q i) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ih]; rfl

lemma zval_lexZ (z : Fin n → Γ) (q : Fin n → Γ') (a : Fin n →₀ ℕ) :
    zval (lexZ z q) a = toLex (zval z a, zval q a) := sum_lex z q a _

lemma lex_pos_iff (x : Γ) (y : Γ') : (0 : Γ ×ₗ Γ') < toLex (x, y) ↔ 0 < x ∨ (x = 0 ∧ 0 < y) := by
  rw [show (0 : Γ ×ₗ Γ') = toLex ((0 : Γ), (0 : Γ')) from rfl, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩

lemma lex_neg_iff (x : Γ) (y : Γ') : toLex (x, y) < (0 : Γ ×ₗ Γ') ↔ x < 0 ∨ (x = 0 ∧ y < 0) := by
  rw [show (0 : Γ ×ₗ Γ') = toLex ((0 : Γ), (0 : Γ')) from rfl, Prod.Lex.toLex_lt_toLex]

lemma lex_zero_iff (x : Γ) (y : Γ') : toLex (x, y) = (0 : Γ ×ₗ Γ') ↔ x = 0 ∧ y = 0 := by
  rw [show (0 : Γ ×ₗ Γ') = toLex ((0 : Γ), (0 : Γ')) from rfl, toLex_inj, Prod.mk.injEq]

variable {S : Set (Fin n →₀ ℕ)}

lemma Spos_lexZ (z : Fin n → Γ) (q : Fin n → Γ') :
    Spos (lexZ z q) S = Spos z S ∪ Spos q (Szero z S) := by
  ext a
  simp only [Spos, Szero, Set.mem_union, Set.mem_setOf_eq, zval_lexZ, lex_pos_iff]
  tauto

lemma Szero_lexZ (z : Fin n → Γ) (q : Fin n → Γ') :
    Szero (lexZ z q) S = Szero q (Szero z S) := by
  ext a
  simp only [Szero, Set.mem_setOf_eq, zval_lexZ, lex_zero_iff]
  tauto

lemma Sneg_lexZ (z : Fin n → Γ) (q : Fin n → Γ') :
    Sneg (lexZ z q) S = Sneg z S ∪ Sneg q (Szero z S) := by
  ext a
  simp only [Sneg, Szero, Set.mem_union, Set.mem_setOf_eq, zval_lexZ, lex_neg_iff]
  tauto

variable (hS : AddClosed S) (hS0 : (0 : Fin n →₀ ℕ) ∉ S) {B : Mat n} (hB : IsSkew B)

include hS0 hB in
/-- **Iterated decomposition** (A2'): `g_0^{lex(z,q)} = (g_0^z)_0^q`. -/
theorem zeroPart_lexZ (z : Fin n → Γ) (q : Fin n → Γ') {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) :
    zeroPart B S hS (lexZ z q) g =
      zeroPart B (Szero z S) (hS.zero z) q (zeroPart B S hS z g) := by
  obtain ⟨hx, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart hS hS0 hB z hg
  set x := zeroPart B S hS z g
  have hS0' := zero_not_mem_Szero hS0 z
  obtain ⟨hy, hp, hhp, hm, hhm, e2⟩ := isZeroPart_zeroPart (hS.zero z) hS0' hB q hx
  refine zeroPart_eq hS hS0 (lexZ z q) ⟨?_, gp * hp, ?_, hm * gm, ?_, ?_⟩
  · refine G_mono _ _ ?_ hy
    rw [Szero_lexZ]
  · refine (G B _ _).mul_mem (G_mono _ _ ?_ hgp) (G_mono _ _ ?_ hhp)
    · rw [Spos_lexZ]; exact Set.subset_union_left
    · rw [Spos_lexZ]; exact Set.subset_union_right
  · refine (G B _ _).mul_mem (G_mono _ _ ?_ hhm) (G_mono _ _ ?_ hgm)
    · rw [Sneg_lexZ]; exact Set.subset_union_right
    · rw [Sneg_lexZ]; exact Set.subset_union_left
  · conv_lhs => rw [e, e2]
    simp only [mul_assoc]

end QuiverMutation.Positivity

import QuiverMutation.COQ4.SubsetRec
import QuiverMutation.COQ.AlexLattice

/-!
# Computable `(n-1) × (n-1)` minors of `t U - Uᵀ` and congruences on Alexander lattices

* `detL`: Laplace expansion along the first row on coefficient lists (zero entries skipped);
  `toPoly_detL`: it computes `det`.
* `minorL U r c`: the minor of `t U - Uᵀ` with row `r` and column `c` deleted.
* `orderEmb_eq_succAbove`: every increasing map `Fin m → Fin (m+1)` is `succAbove i`.
* **`alexLattice_dvd`**: if a linear functional `f ↦ Σ_k w_k c_k(f)` takes values in `pℤ` on all
  `(n-1)`-minors, it does so on the whole Alexander lattice `𝐝_{n-1}`.
-/

namespace QuiverMutation.COQ4

open Matrix QuiverMutation QuiverMutation.COQ Polynomial

/-! ### Products and determinants of coefficient lists -/

/-- Product of coefficient lists. -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, r => padd (r.map (fun b => a * b)) (0 :: pmul l r)

lemma toPoly_map_mul (a : ℤ) : ∀ r : List ℤ, toPoly (r.map (fun b => a * b)) = C a * toPoly r
  | [] => by simp
  | b :: r => by simp only [List.map_cons, toPoly_cons, toPoly_map_mul a r, C_mul]; ring

lemma toPoly_pmul : ∀ l r : List ℤ, toPoly (pmul l r) = toPoly l * toPoly r
  | [], r => by simp [pmul]
  | a :: l, r => by
    simp only [pmul, toPoly_padd, toPoly_map_mul, toPoly_cons, toPoly_pmul l r, C_0]; ring

/-- All coefficients vanish. -/
def isZeroL (l : List ℤ) : Bool := l.all (fun a => a == 0)

lemma toPoly_eq_zero_of_isZeroL : ∀ {l : List ℤ}, isZeroL l = true → toPoly l = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [isZeroL, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [toPoly_cons, h.1, toPoly_eq_zero_of_isZeroL (l := l) h.2]; simp

/-- Sign `(-1)^j`. -/
def sgnL (j : ℕ) (l : List ℤ) : List ℤ := if j % 2 = 0 then l else l.map (fun a => -a)

lemma toPoly_sgnL (j : ℕ) (l : List ℤ) : toPoly (sgnL j l) = (-1) ^ j * toPoly l := by
  unfold sgnL
  split_ifs with h
  · rw [(Nat.even_iff.2 h).neg_one_pow, one_mul]
  · rw [toPoly_neg, (Nat.odd_iff.2 (by omega)).neg_one_pow]; ring

/-- Determinant by Laplace expansion along the first row. -/
def detL : (k : ℕ) → (Fin k → Fin k → List ℤ) → List ℤ
  | 0, _ => [1]
  | k + 1, M => (List.finRange (k + 1)).foldr (fun j acc =>
      padd (if isZeroL (M 0 j) then [] else
        pmul (sgnL j (M 0 j)) (detL k (fun a b => M a.succ (j.succAbove b))))
        acc) []

lemma toPoly_foldr_padd {α : Type*} (f : α → List ℤ) : ∀ l : List α,
    toPoly (l.foldr (fun j acc => padd (f j) acc) []) = (l.map (fun j => toPoly (f j))).sum
  | [] => rfl
  | a :: l => by simp [toPoly_padd, toPoly_foldr_padd f l]

theorem toPoly_detL : ∀ (k : ℕ) (M : Fin k → Fin k → List ℤ),
    toPoly (detL k M) = (Matrix.of fun i j => toPoly (M i j)).det
  | 0, M => by simp [detL]
  | k + 1, M => by
    rw [detL, toPoly_foldr_padd, Matrix.det_succ_row_zero, Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro j _
    split_ifs with hz
    · rw [toPoly_nil, Matrix.of_apply, toPoly_eq_zero_of_isZeroL hz]; ring
    · rw [toPoly_pmul, toPoly_sgnL, toPoly_detL k]
      simp only [Matrix.of_apply]
      rfl

/-! ### Minors of `t U - Uᵀ` -/

/-- Coefficient list of the entry `(a, b)` of `t U - Uᵀ`. -/
def pcEntry {n : ℕ} (U : Mat n) (a b : Fin n) : List ℤ := [-(U b a), U a b]

lemma toPoly_pcEntry {n : ℕ} (U : Mat n) (a b : Fin n) :
    toPoly (pcEntry U a b) = paramComp U a b := by
  simp [pcEntry, paramComp, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.transpose_apply]
  ring

/-- The minor of `t U - Uᵀ` obtained by deleting row `r` and column `c`. -/
def minorL {m : ℕ} (U : Mat (m + 1)) (r c : Fin (m + 1)) : List ℤ :=
  detL m (fun i j => pcEntry U (r.succAbove i) (c.succAbove j))

lemma toPoly_minorL {m : ℕ} (U : Mat (m + 1)) (r c : Fin (m + 1)) :
    toPoly (minorL U r c) = ((paramComp U).submatrix r.succAbove c.succAbove).det := by
  rw [minorL, toPoly_detL]
  congr 1
  ext i j
  simp [toPoly_pcEntry]

/-! ### Linear functionals on coefficients -/

/-- `f ↦ Σ_k w_k c_k(f)`. -/
noncomputable def linP (w : List ℤ) (f : ℤ[X]) : ℤ :=
  ∑ k ∈ Finset.range w.length, w.getD k 0 * f.coeff k

/-- `Σ_k w_k l_k`. -/
def linL (w l : List ℤ) : ℤ :=
  ((List.range w.length).map (fun k => w.getD k 0 * l.getD k 0)).sum

lemma linP_toPoly (w l : List ℤ) : linP w (toPoly l) = linL w l := by
  simp only [linP, linL, coeff_toPoly, Finset.sum_range, Fin.sum_univ_def]
  congr 1
  rw [← List.map_coe_finRange, List.map_map]
  rfl

lemma linP_add (w : List ℤ) (f g : ℤ[X]) : linP w (f + g) = linP w f + linP w g := by
  simp only [linP, coeff_add, mul_add, Finset.sum_add_distrib]

lemma linP_smul (w : List ℤ) (a : ℤ) (f : ℤ[X]) : linP w (a • f) = a * linP w f := by
  simp only [linP]
  rw [Finset.mul_sum]
  congr 1; ext k; rw [zsmul_eq_mul, ← C_eq_intCast, coeff_C_mul, Int.cast_id]; ring

lemma linP_zero (w : List ℤ) : linP w 0 = 0 := by simp [linP]

/-- Every increasing map `Fin m → Fin (m+1)` omits exactly one value. -/
lemma orderEmb_eq_succAbove {m : ℕ} (f : Fin m ↪o Fin (m + 1)) : ∃ i, ⇑f = Fin.succAbove i := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range f := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective f (fun y => h y)
    simp at this
  refine ⟨i, (StrictMono.range_inj f.strictMono (Fin.strictMono_succAbove i)).1 ?_⟩
  rw [Fin.range_succAbove]
  have hsub : Finset.univ.image f ⊆ Finset.univ.erase i := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨x, rfl⟩ := hy
    exact Finset.mem_erase.2 ⟨fun e => hi ⟨x, e⟩, Finset.mem_univ _⟩
  have hcard : (Finset.univ.erase i).card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  ext y
  have := congrArg (fun s => y ∈ s) heq
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true] at this
  simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact Iff.of_eq this

/-- **Congruences on `𝐝_{n-1}`**: if `p ∣ Σ_k w_k c_k` for every `(n-1)`-minor of `t U - Uᵀ`, then
for every element of the Alexander lattice `𝐝_{n-1}(Q, t)`. -/
theorem alexLattice_dvd {m : ℕ} (U : Mat (m + 1)) (w : List ℤ) (p : ℤ)
    (h : ∀ r c : Fin (m + 1), p ∣ linL w (minorL U r c)) :
    ∀ f ∈ alexLattice U m, p ∣ linP w f := by
  intro f hf
  unfold alexLattice minorSpan at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g1, g2, rfl⟩ := hx
    obtain ⟨r, hr⟩ := orderEmb_eq_succAbove g1
    obtain ⟨c, hc⟩ := orderEmb_eq_succAbove g2
    rw [hr, hc, ← toPoly_minorL, linP_toPoly]
    exact h r c
  | zero => rw [linP_zero]; exact dvd_zero p
  | add x y _ _ hx hy => rw [linP_add]; exact dvd_add hx hy
  | smul a x _ hx => rw [linP_smul]; exact Dvd.dvd.mul_left hx a

/-- An `(n-1)`-minor belongs to `𝐝_{n-1}`. -/
lemma minor_mem_alexLattice {m : ℕ} (U : Mat (m + 1)) (r c : Fin (m + 1)) :
    toPoly (minorL U r c) ∈ alexLattice U m := by
  rw [toPoly_minorL]
  exact det_mem_minorSpan _ _ _

end QuiverMutation.COQ4

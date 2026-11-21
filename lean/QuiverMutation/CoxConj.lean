import QuiverMutation.Comb.RerootA
import QuiverMutation.Transjective
import QuiverMutation.SeedOrder
import QuiverMutation.TheoremA

/-!
# Conjugacy of Coxeter matrices

Pure linear algebra used to compare Coxeter polynomials: conjugate matrices, Gram matrices of
relabellings (`permMat_gram`) and of the roots of a partial source round (`frameP_gram`). Kept
apart from the files that use the spectral data so that the spectral data can be constructed
from these facts.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- Conjugate integer matrices have the same characteristic polynomial. -/
lemma charpoly_eq_of_conj {X Y P : Mat n} (hP : IsUnit P.det) (h : X * P = P * Y) :
    X.charpoly = Y.charpoly := by
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P hP
  have hX : X = P * (Y * P⁻¹) := by
    calc X = X * (P * P⁻¹) := by rw [hPP, Matrix.mul_one]
      _ = P * (Y * P⁻¹) := by rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
  rw [hX, Matrix.charpoly_mul_comm, Matrix.mul_assoc, nonsing_inv_mul P hP, Matrix.mul_one]

lemma coxPoly_eq_of_charpoly {B B' : Mat n} (h : (coxeter B).charpoly = (coxeter B').charpoly)
    (R : Type*) [CommRing R] : coxPoly R B = coxPoly R B' := by
  simp only [coxPoly, h]

lemma isWild_of_coxPoly_eq {B B' : Mat n} (h : coxPoly ℂ B = coxPoly ℂ B') (hw : IsWild B) :
    IsWild B' := by
  obtain ⟨μ, hμ, h1⟩ := hw; exact ⟨μ, h ▸ hμ, h1⟩

lemma det_isUnit_of_gram {L V W : Mat n} (hV : IsUnitri V) (hW : IsUnitri W)
    (h : Lᵀ * V * L = W) : IsUnit L.det := by
  have h1 : W.det = 1 := det_eq_one_of_unitri hW
  rw [← h, det_mul, det_mul, det_transpose, det_eq_one_of_unitri hV, mul_one] at h1
  exact IsUnit.of_mul_eq_one _ h1


/-- The permutation matrix `e_a ↦ e_{σ a}`. -/
def permMat (σ : Equiv.Perm (Fin n)) : Mat n := colMat fun a => simple (σ a)

lemma permMat_entry (σ : Equiv.Perm (Fin n)) (M : Mat n) (a b : Fin n) :
    ((permMat σ)ᵀ * M * permMat σ) a b = M (σ a) (σ b) := by
  simp [permMat, colMat, mul_apply, simple, Pi.single_apply]

lemma permMat_transpose_simple (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    (permMat σ)ᵀ *ᵥ simple (σ a) = simple a := by
  ext c
  simp [permMat, colMat, mulVec, dotProduct, simple, Pi.single_apply, σ.injective.eq_iff, eq_comm]

lemma permMat_gram {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (σ : Equiv.Perm (Fin n)) (hup' : UpperLabelled (relabel σ B)) :
    (permMat σ)ᵀ * companion B * permMat σ = companion (relabel σ B) := by
  ext a b
  rw [permMat_entry]
  simp only [companion, relabel_apply, σ.injective.eq_iff]
  by_cases hab : a = b
  · simp [hab]
  rw [if_neg hab, if_neg hab]
  have hσ : σ a ≠ σ b := fun h => hab (σ.injective h)
  rcases lt_trichotomy (B (σ a) (σ b)) 0 with hneg | h0 | hpos
  · have h1 : ¬ σ a < σ b := fun h => absurd (hup _ _ h) (not_le.2 hneg)
    have h2 : ¬ a < b := fun h => absurd (hup' _ _ h) (by rw [relabel_apply]; exact not_le.2 hneg)
    rw [if_neg h1, if_neg h2]
  · simp [h0]
  · have hn : B (σ b) (σ a) < 0 := by rw [hskew]; linarith
    have h1 : σ a < σ b := by
      rcases lt_or_gt_of_ne hσ with h | h
      · exact h
      · exact absurd (hup _ _ h) (not_le.2 hn)
    have h2 : a < b := by
      rcases lt_or_gt_of_ne hab with h | h
      · exact h
      · exact absurd (hup' _ _ h) (by rw [relabel_apply]; exact not_le.2 hn)
    rw [if_pos h1, if_pos h2]

lemma coxPoly_eq_of_gram {B B1 P : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hskew1 : IsSkew B1) (hup1 : UpperLabelled B1) (hgram : Pᵀ * companion B * P = companion B1) :
    coxPoly ℂ B = coxPoly ℂ B1 := by
  have hU0 := companion_isUnitri B
  have hU1 := companion_isUnitri B1
  have hcox : coxeter B * P = P * coxeter B1 := by
    have := coxeter_conj_of_gram hU0 hU1 hgram
    show reflProd (cartan B) simple * P = P * reflProd (cartan B1) simple
    rwa [cartan_eq_companion_add hskew hup, cartan_eq_companion_add hskew1 hup1]
  exact coxPoly_eq_of_charpoly (charpoly_eq_of_conj (det_isUnit_of_gram hU0 hU1 hgram) hcox) ℂ

/-- The Euler matrix of `R` in the order given by `key`, indexed by vertices. -/
def euP (R : Mat n) (key : Fin n → ℕ) : Mat n :=
  fun v w => if v = w then 1 else if key v < key w then -R v w else 0

lemma companion_relabel_sort {R : Mat n} (key : Fin n → ℕ) (hinj : Function.Injective key) :
    companion (relabel (Tuple.sort key) R) = relabel (Tuple.sort key) (euP R key) := by
  ext a b
  simp only [companion, relabel_apply, euP, (Tuple.sort key).injective.eq_iff]
  by_cases hab : a = b
  · simp [hab]
  · rw [if_neg hab, if_neg hab]
    have hiff : a < b ↔ key (Tuple.sort key a) < key (Tuple.sort key b) := by
      constructor
      · intro h
        exact lt_of_le_of_ne (Tuple.monotone_sort key h.le) fun he =>
          hab ((Tuple.sort key).injective (hinj he))
      · intro h
        by_contra hc; push Not at hc
        exact absurd (Tuple.monotone_sort key hc) (not_le.2 h)
    by_cases h : a < b
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]

/-- The matrix supported on row `k` with entries `g`. -/
def rowMat (k : Fin n) (g : Fin n → ℤ) : Mat n := fun a c => if a = k then g c else 0

/-- `(1 + G)ᵀ Y (1 + G)` for `G` supported on row `k`. -/
lemma rowOne_conj_apply (Y : Mat n) (k : Fin n) (g : Fin n → ℤ) (v w : Fin n) :
    ((1 + rowMat k g)ᵀ * Y * (1 + rowMat k g) : Mat n) v w =
      Y v w + g v * Y k w + g w * Y v k + g v * g w * Y k k := by
  simp only [transpose_add, transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, add_apply]
  have h1 : ∀ w', ((rowMat k g)ᵀ * Y : Mat n) v w' = g v * Y k w' := by
    intro w'
    rw [mul_apply, Finset.sum_eq_single k (fun a _ ha => by simp [rowMat, ha]) (by simp)]
    simp [rowMat]
  have h2 : (Y * rowMat k g : Mat n) v w = Y v k * g w := by
    rw [mul_apply, Finset.sum_eq_single k (fun a _ ha => by simp [rowMat, ha]) (by simp)]
    simp [rowMat]
  have h3 : ((rowMat k g)ᵀ * Y * rowMat k g : Mat n) v w = g v * Y k k * g w := by
    rw [mul_apply, Finset.sum_eq_single k (fun a _ ha => by simp [rowMat, ha]) (by simp), h1 k]
    simp [rowMat]
  rw [h1 w, h2, h3]; ring

/-- **The Gram matrix of the `c`-vectors of `r_j`** is the Euler matrix of `R_j` in the rotated
order. -/
theorem prefix_gram {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    ∀ j, j ≤ n → ((seedOf B0 (srcPrefix n j)).C)ᵀ * companion B0 * (seedOf B0 (srcPrefix n j)).C =
      euP (seedOf B0 (srcPrefix n j)).B (rotKey' j) := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : srcPrefix n 0 = [] := by simp [srcPrefix]
    rw [h0, show seedOf B0 [] = ⟨B0, 1⟩ from rfl]
    ext v w
    simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, euP, rotKey', Nat.not_lt_zero,
      if_false, companion]
    by_cases h : v = w
    · simp [h]
    · simp only [if_neg h, Fin.lt_def]
  | succ j ih =>
    intro hj
    have hjn : j < n := by omega
    set k : Fin n := ⟨j, hjn⟩
    set Γ := (seedOf B0 (srcPrefix n j)).C
    set R := (seedOf B0 (srcPrefix n j)).B
    have hsrc : srcPrefix n (j + 1) = srcPrefix n j ++ [k] := srcPrefix_succ hjn
    have hRk : ∀ c, 0 ≤ R k c := source_rot' hskew hup hjn
    have hRskew : IsSkew R := by simp only [R, seedOf_B]; exact mutateSeq_isSkew _ hskew
    have hRkk : R k k = 0 := by have := hRskew k k; omega
    have hF : 1 + rowE 1 k R = 1 + rowMat k (fun c => if c = k then -2 else R k c) := by
      congr 1; ext a c
      simp only [rowE, rowMat]
      split_ifs with h1 h2 <;> try rfl
      have := hRk c; unfold pos; simp; omega
    have hΓ' : (seedOf B0 (srcPrefix n (j + 1))).C = Γ * (1 + rowE 1 k R) := by
      rw [hsrc, seedOf_append_singleton]
      exact mutate_C_eq_mul _ k (Or.inl rfl) (fun i => by
        rw [one_mul]; exact (srcPrefix_inv' hskew hup j hjn.le).2.1 i k (le_refl j))
    have hR' : (seedOf B0 (srcPrefix n (j + 1))).B = mutate k R := by
      rw [hsrc, seedOf_append_singleton]; rfl
    rw [hΓ', hR', transpose_mul, show (1 + rowE 1 k R)ᵀ * Γᵀ * companion B0 * (Γ * (1 + rowE 1 k R))
      = (1 + rowE 1 k R)ᵀ * (Γᵀ * companion B0 * Γ) * (1 + rowE 1 k R) by
        simp only [Matrix.mul_assoc], ih hjn.le, hF]
    ext v w
    rw [rowOne_conj_apply]
    have hkey_k : ∀ w, w ≠ k → rotKey' j k < rotKey' j w := by
      intro w hw
      have : (w : ℕ) ≠ j := fun h => hw (Fin.ext h)
      simp only [rotKey', k, lt_irrefl, if_false]; split_ifs <;> omega
    have hkey1_k : ∀ w, w ≠ k → rotKey' (j + 1) w < rotKey' (j + 1) k := by
      intro w hw
      have : (w : ℕ) ≠ j := fun h => hw (Fin.ext h)
      have := w.isLt
      simp only [rotKey', k, Nat.lt_succ_self, if_true]; split_ifs <;> omega
    have hkey1 : ∀ v, v ≠ k → rotKey' (j + 1) v = rotKey' j v := by
      intro v hv
      have : (v : ℕ) ≠ j := fun h => hv (Fin.ext h)
      simp only [rotKey']; split_ifs <;> omega
    have hYkk : euP R (rotKey' j) k k = 1 := by simp [euP]
    have hYkw : ∀ w, w ≠ k → euP R (rotKey' j) k w = -R k w := fun w hw => by
      simp only [euP, if_neg (Ne.symm hw), if_pos (hkey_k w hw)]
    have hYvk : ∀ v, v ≠ k → euP R (rotKey' j) v k = 0 := fun v hv => by
      simp only [euP, if_neg hv, if_neg (not_lt.2 (hkey_k v hv).le)]
    by_cases hv : v = k <;> by_cases hw : w = k
    · subst hv hw; simp only [hYkk, if_true, euP]; norm_num
    · subst hv
      simp only [if_pos rfl, if_neg hw, hYkk, hYkw w hw, hYvk]
      simp only [euP, if_neg (Ne.symm hw), if_neg (not_lt.2 (hkey1_k w hw).le)]
      ring
    · subst hw
      simp only [if_pos rfl, if_neg hv, hYkk, hYvk v hv]
      simp only [euP, if_neg hv, if_pos (hkey1_k v hv), mutate, or_true, if_true]
      have := hRskew v k; linarith
    · simp only [if_neg hv, if_neg hw, hYkw w hw, hYvk v hv, hYkk]
      simp only [euP, hkey1 v hv, hkey1 w hw, mutate, hv, hw, or_self, if_false]
      have hp1 : pos (R v k) = 0 := by unfold pos; have := hRk v; have := hRskew v k; omega
      have hp2 : pos (-R k w) = 0 := by unfold pos; have := hRk w; omega
      by_cases hvw : v = w
      · subst hvw; simp
      · simp only [if_neg hvw]; split_ifs <;> simp [hp1, hp2] <;> ring

lemma bil_entry (M Q : Mat n) (a b : Fin n) :
    bil Q (fun i => M i a) (fun i => M i b) = (Mᵀ * Q * M) a b := by
  simp only [bil, dotProduct, mulVec, mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-! ### The frame of the root `r_j` -/

/-- The rotated order of the root `r_j`. -/
noncomputable abbrev rotPerm (j : ℕ) : Equiv.Perm (Fin n) := Tuple.sort (rotKey' j)

/-- The `c`-vectors of `r_j` in the rotated order, as a matrix. -/
noncomputable def frameP (B0 : Mat n) (j : ℕ) : Mat n :=
  colMat fun a i => (seedOf B0 (srcPrefix n j)).C i (rotPerm j a)

/-- **(F1)** `Pᵀ U₀ P` is the Euler matrix of the relabelled root quiver. -/
theorem frameP_gram {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j ≤ n) :
    (frameP B0 j)ᵀ * companion B0 * frameP B0 j =
      companion (relabel (rotPerm j) (seedOf B0 (srcPrefix n j)).B) := by
  rw [companion_relabel_sort _ (rotKey'_injective j), ← prefix_gram hskew hup j hj]
  ext a b
  simp only [relabel_apply]
  rw [← bil_entry, ← bil_entry]
  rfl


/-- The relabelled exchange matrix of the root `r_j` (upper labelled). -/
noncomputable abbrev rootQ (B0 : Mat n) (j : ℕ) : Mat n :=
  relabel (rotPerm j) (seedOf B0 (srcPrefix n j)).B

section RootQ

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j ≤ n)
include hskew hup hj

omit hup hj in
lemma rootQ_skew' : IsSkew (rootQ B0 j) := fun a b => by
  simp only [rootQ, relabel_apply, seedOf_B]; exact mutateSeq_isSkew _ hskew _ _

set_option linter.unusedVariables false in
lemma rootQ_skew : IsSkew (rootQ B0 j) := rootQ_skew' hskew

lemma rootQ_upper : UpperLabelled (rootQ B0 j) := upper_rot' hskew hup hj

end RootQ

end QuiverMutation

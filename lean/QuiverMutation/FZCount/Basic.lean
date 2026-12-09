import QuiverMutation.Comb.Reroot
import QuiverMutation.Comb.DualSign
import QuiverMutation.FiniteType.Potential
import QuiverMutation.FiniteType.SeedAct
import QuiverMutation.ST.Main

/-!
# FZCOUNT, basics: seeds of an acyclic quiver are determined by their `C`- or `d`-matrices

For a skew-symmetric upper labelled `Q` (the initial seed `(Q; I)` of a principal-coefficient pattern):

* `dvec_append_ne`, `dvec_append_avoid`: the `d`-vector `d_l` (right `χ₀`-dual of the `c`-vectors,
  `Comb/DualSign.lean`) does not change under mutations at positions `≠ l`;
* `seed_eq_perm_of_C`: a seed `seedOf Q p` is determined by its `C`-matrix (`B = Cᵀ Q C`);
* `seed_eq_perm_of_dvec`, `dvec_of_seed_eq_perm`: and equivalently by its `d`-vectors;
* small facts on the Euler form `χ₀ = bil (companion Q)`.
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType

variable {n : ℕ}

lemma seedOf_snoc (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    seedOf B0 (ks ++ [k]) = (seedOf B0 ks).mutate k := by
  simp [seedOf, List.foldl_append]

lemma seedOf_append' (B0 : Mat n) (ks ks' : List (Fin n)) :
    seedOf B0 (ks ++ ks') = ks'.foldl (fun t k => t.mutate k) (seedOf B0 ks) := by
  simp [seedOf, List.foldl_append]

lemma Seed.ext' {t t' : Seed n} (hB : t.B = t'.B) (hC : t.C = t'.C) : t = t' := by
  cases t; cases t'; simp_all

/-- For a sign-coherent column `k`, mutation at `k` adds a multiple of `c_k` to every other `c`-vector. -/
lemma cvec_mutate_ne_exists {t : Seed n} {k j : Fin n} (hjk : j ≠ k)
    (hs : Nonneg (t.cvec k) ∨ Nonpos (t.cvec k)) :
    ∃ c : ℤ, (t.mutate k).cvec j = t.cvec j + c • t.cvec k := by
  rcases hs with h | h
  · exact ⟨_, (ST.cvec_mutate_ne hjk).1 h⟩
  · exact ⟨_, (ST.cvec_mutate_ne hjk).2 h⟩

lemma bil_add_smul_right (U : Mat n) (x y z : Vec n) (c : ℤ) :
    bil U x (y + c • z) = bil U x y + c * bil U x z := by
  rw [bil, bil, bil, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]

lemma bil_add_left (U : Mat n) (x y z : Vec n) : bil U (x + y) z = bil U x z + bil U y z := by
  simp [bil, add_dotProduct]

lemma bil_add_right (U : Mat n) (x y z : Vec n) : bil U x (y + z) = bil U x y + bil U x z := by
  simp [bil, mulVec_add, dotProduct_add]

lemma bil_neg_right (U : Mat n) (x y : Vec n) : bil U x (-y) = -bil U x y := by
  simp [bil, mulVec_neg]

lemma bil_neg_left (U : Mat n) (x y : Vec n) : bil U (-x) y = -bil U x y := by
  simp [bil]

/-- `χ₀(x, [I_i]) = x_i`. -/
lemma bil_companion_injClass (Q : Mat n) (x : Vec n) (i : Fin n) :
    bil (companion Q) x (injClass Q i) = x i := by
  rw [bil, companion_mulVec_injClass]
  simp [simple, dotProduct, Pi.single_apply]

lemma bil_transpose (U : Mat n) (x y : Vec n) : bil Uᵀ x y = bil U y x := by
  simp only [bil]
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

section Acyclic

variable {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q)
include hQ hup

/-- `χ₀(c, c) = 1` for a real root `c` (`cartan Q = U + Uᵀ`). -/
lemma bil_companion_self_of_root {c : Vec n} (hc : IsRealRoot (cartan Q) c) :
    bil (companion Q) c c = 1 := by
  have h := hc.bil_self (isCartanLike_cartan hQ)
  rw [cartan_eq_companion_add hQ hup] at h
  have e : bil (companion Q + (companion Q)ᵀ) c c = bil (companion Q) c c + bil (companion Q)ᵀ c c := by
    simp [bil, add_mulVec, dotProduct_add]
  rw [e, bil_transpose] at h
  linarith

/-- **`d_l` is unchanged by a mutation at `k ≠ l`.** -/
theorem dvec_append_ne (p : List (Fin n)) {k l : Fin n} (h : l ≠ k) :
    dvec Q (p ++ [k]) l = dvec Q p l := by
  symm
  apply eq_dvec_of_bil hQ hup
  intro b
  rw [seedOf_snoc]
  by_cases hb : b = k
  · subst hb
    rw [ST.cvec_mutate_self, bil_neg_right, bil_dvec_cvec hQ hup, if_neg h, neg_zero]
  · obtain ⟨c, hc⟩ := cvec_mutate_ne_exists hb (ST.cvec_signCoherent' hQ hup p k)
    rw [hc, bil_add_smul_right, bil_dvec_cvec hQ hup, bil_dvec_cvec hQ hup, if_neg h]
    ring

/-- `d_l` is unchanged along any path avoiding `l`. -/
theorem dvec_append_avoid (p w : List (Fin n)) {l : Fin n} (hw : ∀ x ∈ w, x ≠ l) :
    dvec Q (p ++ w) l = dvec Q p l := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w k ih =>
    rw [← List.append_assoc, dvec_append_ne hQ hup _ (fun e => hw k (by simp) e.symm),
      ih fun x hx => hw x (by simp [hx])]

/-- The `c`-vectors of a seed are pairwise distinct. -/
theorem cvec_injective (p : List (Fin n)) : Function.Injective (seedOf Q p).cvec := by
  intro a b h
  by_contra hne
  have := bil_dvec_cvec hQ hup p a b
  rw [← h, bil_dvec_cvec hQ hup p a a, if_pos rfl, if_neg hne] at this
  exact one_ne_zero this

/-- **A seed is determined by its `C`-matrix** (`B = Cᵀ Q C`). -/
theorem seed_eq_perm_of_C {p p' : List (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : ∀ i j, (seedOf Q p).C i j = (seedOf Q p').C i (σ j)) :
    seedOf Q p = (seedOf Q p').perm σ := by
  have hC : (seedOf Q p).C = ((seedOf Q p').perm σ).C := by
    ext i j; rw [Seed.perm_C, h]
  refine Seed.ext' ?_ hC
  rw [ST.exchange_eq_cT_mul_mul_c' Q hQ hup p, Seed.perm_B, ST.exchange_eq_cT_mul_mul_c' Q hQ hup p', hC]
  ext a b
  simp [relabel, Matrix.mul_apply, Seed.perm_C, Finset.sum_mul]

/-- Perm-related seeds have perm-related `d`-vectors. -/
theorem dvec_of_seed_eq_perm {p p' : List (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : seedOf Q p = (seedOf Q p').perm σ) (a : Fin n) : dvec Q p a = dvec Q p' (σ a) := by
  symm
  apply eq_dvec_of_bil hQ hup
  intro b
  have : (seedOf Q p).cvec b = (seedOf Q p').cvec (σ b) := by
    ext i; simp only [Seed.cvec]; rw [h, Seed.perm_C]
  rw [this, bil_dvec_cvec hQ hup]
  simp [σ.injective.eq_iff]

/-- **A seed is determined by its `d`-vectors.** -/
theorem seed_eq_perm_of_dvec {p p' : List (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : ∀ a, dvec Q p a = dvec Q p' (σ a)) : seedOf Q p = (seedOf Q p').perm σ := by
  apply seed_eq_perm_of_C hQ hup
  set M := (colMat (dvec Q p))ᵀ * companion Q
  have h1 : M * colMat (seedOf Q p).cvec = 1 := by
    ext a b
    rw [transpose_colMat_mul_mul_colMat_apply, bil_dvec_cvec hQ hup, one_apply]
  have h2 : M * colMat (fun b => (seedOf Q p').cvec (σ b)) = 1 := by
    ext a b
    rw [transpose_colMat_mul_mul_colMat_apply, h, bil_dvec_cvec hQ hup, one_apply]
    simp [σ.injective.eq_iff]
  have e := eq_of_mul_eq_one h1 h2
  intro i j
  have := congrFun (congrFun e i) j
  simpa [colMat, Seed.cvec] using this

end Acyclic

end QuiverMutation.FZCount

import QuiverMutation.FiniteType.Theorem1
import QuiverMutation.Glue

/-!
# BGZ, part 1: 2-finite quivers have positive quasi-Cartan companions (FZFT, Theorem 3)

[BGZ] M. Barot, C. Geiss, A. Zelevinsky, *Cluster algebras of finite type and positive symmetrizable
matrices*, J. LMS 73 (2006), arXiv:math/0411341 (`docs/papers/bgz-math0411341/bgz.tex`).

* `IsQuasiCartanCompanion A B` [BGZ, §1]: for skew-symmetric `B`, a symmetric `A` with `A_ii = 2` and
  `|A_ij| = |B_ij|` (`i ≠ j`); it is *positive* if `A` is positive definite (`PosDef`).
* `twoFinite_iff_acyclicPD`: a (possibly disconnected) skew-symmetric `B` is 2-finite iff it is mutation
  equivalent to an acyclic quiver with positive definite Cartan form (the connected case is Theorem 1; a
  disconnected quiver is a gluing of smaller ones, `Glue.disconnected_split`).
* `posCompanion_of_twoFinite`: a 2-finite quiver has a positive quasi-Cartan companion (the Gram matrix of
  the c-vectors of an acyclic seed, Seven's companion `cGram`, relabelled).
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-- A quasi-Cartan companion of a skew-symmetric `B` [BGZ, §1]. -/
def IsQuasiCartanCompanion (A B : Mat n) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 2) ∧ ∀ i j, i ≠ j → |A i j| = |B i j|

/-! ### Gluing -/

section Glue

variable {k m : ℕ}

lemma mutateSeq_glue_maps' (M1 : Mat k) (M2 : Mat m) (p1 : List (Fin k)) (p2 : List (Fin m)) :
    mutateSeq (p1.map (Fin.castAdd m) ++ p2.map (Fin.natAdd k)) (glue M1 M2) =
      glue (mutateSeq p1 M1) (mutateSeq p2 M2) := by
  rw [mutateSeq_glue]
  congr 2
  · simp [List.filterMap_append, List.filterMap_map, projL, Function.comp_def]
  · simp [List.filterMap_append, List.filterMap_map, projR, Function.comp_def]

lemma glue_isSkew {M1 : Mat k} {M2 : Mat m} (h1 : IsSkew M1) (h2 : IsSkew M2) : IsSkew (glue M1 M2) := by
  intro i j
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simpa using h1 i j
    | right j => simp
  | right i => induction j using Fin.addCases with
    | left j => simp
    | right j => simpa using h2 i j

lemma glue_upper {M1 : Mat k} {M2 : Mat m} (h1 : UpperLabelled M1) (h2 : UpperLabelled M2) :
    UpperLabelled (glue M1 M2) := by
  intro i j hij
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j =>
      simp only [glue_ll]
      refine h1 i j ?_
      rw [Fin.lt_def, Fin.coe_castAdd, Fin.coe_castAdd] at hij; exact hij
    | right j => simp
  | right i => induction j using Fin.addCases with
    | left j => simp
    | right j =>
      simp only [glue_rr]
      refine h2 i j ?_
      rw [Fin.lt_def, Fin.coe_natAdd, Fin.coe_natAdd] at hij; rw [Fin.lt_def]; omega

lemma cartan_glue' (M1 : Mat k) (M2 : Mat m) : cartan (glue M1 M2) = glue (cartan M1) (cartan M2) := by
  ext i j
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simp [cartan, Fin.castAdd_inj]
    | right j => simp [cartan, castAdd_ne_natAdd]
  | right i => induction j using Fin.addCases with
    | left j => simp [cartan, natAdd_ne_castAdd]
    | right j => simp [cartan, Fin.natAdd_inj]

lemma bil_glue (S1 : Mat k) (S2 : Mat m) (x : Vec (k + m)) :
    bil (glue S1 S2) x x = bil S1 (fun a => x (Fin.castAdd m a)) (fun a => x (Fin.castAdd m a)) +
      bil S2 (fun a => x (Fin.natAdd k a)) (fun a => x (Fin.natAdd k a)) := by
  simp only [bil_eq_sum', Fin.sum_univ_add, glue_ll, glue_lr, glue_rl, glue_rr, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]

lemma posDef_glue {S1 : Mat k} {S2 : Mat m} (h1 : PosDef S1) (h2 : PosDef S2) : PosDef (glue S1 S2) := by
  intro x hx
  rw [bil_glue]
  have hp1 : 0 ≤ bil S1 (fun a => x (Fin.castAdd m a)) (fun a => x (Fin.castAdd m a)) := by
    by_cases h : (fun a => x (Fin.castAdd m a)) = 0
    · rw [h]; simp [bil]
    · exact (h1 _ h).le
  have hp2 : 0 ≤ bil S2 (fun a => x (Fin.natAdd k a)) (fun a => x (Fin.natAdd k a)) := by
    by_cases h : (fun a => x (Fin.natAdd k a)) = 0
    · rw [h]; simp [bil]
    · exact (h2 _ h).le
  by_cases h : (fun a => x (Fin.castAdd m a)) = 0
  · have h' : (fun a => x (Fin.natAdd k a)) ≠ 0 := by
      intro h'; apply hx; funext i
      induction i using Fin.addCases with
      | left i => exact congrFun h i
      | right i => exact congrFun h' i
    have := h2 _ h'; linarith
  · have := h1 _ h; linarith

end Glue

/-- **2-finite ⇔ mutation equivalent to an acyclic quiver with positive definite Cartan form** (any
number of components). -/
theorem twoFinite_iff_acyclicPD {B : Mat n} (hB : IsSkew B) :
    TwoFinite B ↔ ∃ Q0 : Mat n, IsSkew Q0 ∧ UpperLabelled Q0 ∧ PosDef (cartan Q0) ∧ MutEquiv B Q0 := by
  constructor
  · intro h2
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨B, hB, fun i => i.elim0, fun x hx => absurd (funext fun i => i.elim0) hx, mutEquiv_refl B⟩
    by_cases hconn : IsConnected B
    · obtain ⟨X, hX, hm⟩ := dynkin_of_twoFinite n B hB hconn hn h2
      exact ⟨X.quiver n, X.quiver_isSkew n, X.quiver_upper n, X.posDef_cartan hX, hm⟩
    obtain ⟨k, m, hkm, hk, hm0, π, hsplit⟩ := disconnected_split hconn
    subst hkm
    set Bt := relabel π B with hBt
    have hBts : IsSkew Bt := fun i j => hB _ _
    have hglue := eq_glue_of_split hBts hsplit
    set A1 : Mat k := fun a b => Bt (Fin.castAdd m a) (Fin.castAdd m b)
    set A2 : Mat m := fun a b => Bt (Fin.natAdd k a) (Fin.natAdd k b)
    have h2t : TwoFinite Bt := h2.relabel π
    have h21 : TwoFinite A1 := h2t.submatrix (f := Fin.castAdd m) (Fin.castAdd_injective k m)
    have h22 : TwoFinite A2 := h2t.submatrix (f := Fin.natAdd k) (Fin.natAdd_injective m k)
    obtain ⟨Q1, hQ1s, hQ1u, hQ1p, ks1, π1, h1⟩ := ih k (by omega) (fun a b => hBts _ _) h21
    obtain ⟨Q2, hQ2s, hQ2u, hQ2p, ks2, π2, h2'⟩ := ih m (by omega) (fun a b => hBts _ _) h22
    refine ⟨glue Q1 Q2, glue_isSkew hQ1s hQ2s, glue_upper hQ1u hQ2u,
      by rw [cartan_glue']; exact posDef_glue hQ1p hQ2p, ?_⟩
    refine (mutEquiv_relabel B π).symm.trans ?_
    refine ⟨ks1.map (Fin.castAdd m) ++ ks2.map (Fin.natAdd k), glueπ π1 π2, ?_⟩
    rw [← hBt, hglue, mutateSeq_glue_maps', h1, h2', relabel_glue]
  · rintro ⟨Q0, hQs, hQu, hQp, hm⟩
    exact (twoFinite_of_posDef hQs hQu hQp).of_mutEquiv hm.symm

/-- **2-finite quivers have positive quasi-Cartan companions** ([BGZ, Thm 1.2], direction (3) ⇒ (4),
second half). -/
theorem posCompanion_of_twoFinite {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) :
    ∃ A : Mat n, IsQuasiCartanCompanion A B ∧ PosDef A := by
  obtain ⟨Q0, hQs, hQu, hQp, hm⟩ := (twoFinite_iff_acyclicPD hB).1 h2
  obtain ⟨ks, π, hks⟩ := hm.symm
  -- `B = relabel π⁻¹ (seedOf Q0 ks).B`
  have hBeq : B = relabel π.symm (seedOf Q0 ks).B := by rw [seedOf_B, hks, relabel_symm]
  obtain ⟨hdiag, habs, -⟩ := cGram_admissible hQs hQu ks
  have hsym : ∀ a b, cGram Q0 ks a b = cGram Q0 ks b a := fun a b => by
    simp only [cGram]; exact bil_comm (isCartanLike_cartan hQs) _ _
  have hpdS : PosDef (cGram Q0 ks) := fun x hx => by
    rw [bil_cGram]; exact hQp _ fun h => hx (cvec_indep hQs hQu ks x h)
  refine ⟨relabel π.symm (cGram Q0 ks), ⟨fun i j => hsym _ _, fun i => hdiag _, fun i j hij => ?_⟩, ?_⟩
  · rw [hBeq]; simp only [relabel_apply]
    exact habs _ _ (fun e => hij (π.symm.injective e))
  · intro x hx
    rw [bil_relabel]
    exact hpdS _ fun h => hx (funext fun i => by
      have := congrFun h (π.symm i); simpa using this)

end FiniteType

end QuiverMutation

import QuiverMutation.ClusterStab
import QuiverMutation.DualRoots
import QuiverMutation.AxisFacts
import QuiverMutation.Perron

/-!
# `p < 0 < q` on the regular summands of cluster-tilting objects

For a summand `R` of `ctOf ks` that is a regular module, `[R] = -d_k` (Lemma D) is a real root
(`dvec_isRealRoot`), positive, and not `±` a transjective class (rigid objects of the fundamental
domain are determined by their classes, `cls_inj`, and the transjective lifts `cT y` are rigid,
`hom_cT_sh`, since `τ_C` preserves `Ext¹`). So `AxisFacts.perron` applies (`perron_regular_ct`).
This replaces de la Peña–Takane (`dlPT_±`) on the cluster-category path.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

/-- The transjective lifts are rigid: `Ext¹_C(cT y, cT y) = 0`. -/
lemma extC_cT (C : D.ClusterModel) (x : ℤ × Fin n) : D.extC (D.cT x) (D.cT x) = 0 := by
  have hstep : ∀ y : ℤ × Fin n, D.extC (D.cT (y.1 + 1, y.2)) (D.cT (y.1 + 1, y.2)) =
      D.extC (D.cT y) (D.cT y) := fun y => by
    rw [← tauC_cT]; exact C.tauC_ext _ _ (cT_fd y) (cT_fd y)
  have h0 : ∀ i, D.extC (D.cT (0, i)) (D.cT (0, i)) = 0 := fun i => by
    have : D.cT (0, i) = D.P i := by simp [cT, tobj_zero]
    rw [this]; exact isCT_P.rigid i i
  have hnat : ∀ m : ℕ, ∀ i, D.extC (D.cT ((m : ℤ), i)) (D.cT ((m : ℤ), i)) = 0 ∧
      D.extC (D.cT (-(m : ℤ), i)) (D.cT (-(m : ℤ), i)) = 0 := by
    intro m
    induction m with
    | zero => intro i; simp only [Nat.cast_zero, neg_zero]; exact ⟨h0 i, h0 i⟩
    | succ m ih =>
      intro i
      refine ⟨?_, ?_⟩
      · have := hstep ((m : ℤ), i)
        simp only at this
        rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring, this]; exact (ih i).1
      · have := hstep (-((m + 1 : ℕ) : ℤ), i)
        simp only at this
        rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring] at this
        rw [← this]; exact (ih i).2
  rcases Int.eq_nat_or_neg x.1 with ⟨m, hm | hm⟩
  · have := (hnat m x.2).1; rwa [show ((m : ℤ), x.2) = x from Prod.ext hm.symm rfl] at this
  · have := (hnat m x.2).2; rwa [show (-(m : ℤ), x.2) = x from Prod.ext hm.symm rfl] at this

lemma hom_cT_sh (C : D.ClusterModel) (x : ℤ × Fin n) : D.hom (D.cT x) (D.sh (D.cT x)) = 0 := by
  have := extC_cT C x
  simp only [extC] at this; omega

lemma cT_mod_of_le {y : ℤ × Fin n} (hy : y.1 ≤ 0) : D.IsMod (D.cT y) := by
  unfold cT; rw [if_pos hy]; exact D.T_mod y.1 y.2 hy

lemma cT_mod_of_two_le {y : ℤ × Fin n} (hy : 2 ≤ y.1) : D.IsMod (D.cT y) := by
  unfold cT; rw [if_neg (by omega)]; exact D.T_shmod (y.1 - 1) y.2 (by omega)

/-- **`p < 0 < q` on the classes of regular summands of cluster-tilting objects.** -/
theorem perron_regular_ct (C : D.ClusterModel) {sd : SpectralData B0} (hF : AxisFacts sd)
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (k : Fin n)
    (hR : D.IsRegular ((ctOf C.complement ks).1 k)) :
    ev (pF sd) (D.cls ((ctOf C.complement ks).1 k)) < 0 ∧
      0 < ev (qF sd) (D.cls ((ctOf C.complement ks).1 k)) := by
  set R := (ctOf C.complement ks).1 k
  set β := D.cls R
  have hβ : β = -dvec B0 ks k := by rw [C.lemmaD hskew hup ks k, neg_neg]
  have hroot : IsRealRoot (cartan B0) β := by
    rw [hβ]; exact (dvec_isRealRoot hskew hup ks k).neg (isCartanLike_cartan hskew)
  have hnn : Nonneg β := D.cls_mod_nonneg R hR.1
  have hne0 : β ≠ 0 := by
    intro h
    have := hroot.bil_self (isCartanLike_cartan hskew)
    rw [h] at this; simp [bil] at this
  have hT : ∀ y, β ≠ D.cls (D.cT y) := fun y h =>
    cT_ne_regular (D := D) y (C.cls_inj R (D.cT y) (ctOf_fd C ks k) (cT_fd y) (ctOf_rigid C ks k)
      (hom_cT_sh C y) h ▸ hR)
  have hzero : ∀ v : Vec n, Nonneg v → (∀ i, β i = -v i) → False := fun v hv h =>
    hne0 (funext fun i => by have a := hnn i; have b := hv i; rw [h i] at a ⊢; simp; linarith)
  refine hF.perron ⟨hroot, hnn⟩ (fun x hx => ?_) (fun x hx => ?_)
  · by_cases hx1 : x.1 ≤ 0
    · exact hT x (by rw [hx, cls_cT hskew hup x, if_pos hx1])
    · have hc : D.cls (D.cT (x.1 + 1, x.2)) = -tclass B0 x.1 x.2 := by
        rw [cls_cT hskew hup, if_neg (by simp only; omega)]; simp
      have hmod := D.cls_mod_nonneg _ (cT_mod_of_two_le (D := D) (y := (x.1 + 1, x.2))
        (by simp only; omega))
      rw [hc] at hmod
      exact hzero _ hmod (fun i => by rw [hx]; simp)
  · by_cases hx0 : 0 ≤ x.1
    · exact hT (x.1 + 1, x.2) (by rw [hx, cls_cT hskew hup, if_neg (by simp only; omega)]; simp)
    · have hc : D.cls (D.cT x) = tclass B0 x.1 x.2 := by
        rw [cls_cT hskew hup, if_pos (by omega)]
      have hmod := D.cls_mod_nonneg _ (cT_mod_of_le (D := D) (y := x) (by omega))
      rw [hc] at hmod
      exact hzero _ hmod (fun i => by rw [hx]; simp)

/-- `p < 0` on the summands of cluster-tilting objects that are modules outside the preprojective
component. -/
theorem pF_cls_neg_ct (C : D.ClusterModel) {sd : SpectralData B0} (hF : AxisFacts sd)
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (k : Fin n)
    (hN : D.IsMod ((ctOf C.complement ks).1 k)) (hnt : ∀ x, (ctOf C.complement ks).1 k ≠ D.tobj x) :
    ev (pF sd) (D.cls ((ctOf C.complement ks).1 k)) < 0 := by
  by_cases hsh : ∃ x, (ctOf C.complement ks).1 k = D.sh (D.tobj x)
  · obtain ⟨x, hx⟩ := hsh
    rw [hx, D.cls_sh, ev_neg, D.cls_tobj hskew hup]
    have := pF_tclass_pos hskew hup sd x.1 x.2
    linarith
  · push Not at hsh
    exact (perron_regular_ct C hF hskew hup ks k ⟨hN, hnt, hsh⟩).1

end DerivedModel

end QuiverMutation

import QuiverMutation.GenPSet
import QuiverMutation.Perron

/-!
# Two fields of `DerivedModel` are consequences of the others

For `B` skew, upper labelled, connected and wild (as in the former axiom `clusterModel_exists`), the fields `T_cls_inj`
(distinct transjective objects have distinct classes) and `T_ne_sh` (no preprojective object is a
shifted preinjective one) follow from `cls_tau` and `cls_P` alone (`[τ^m P_i] = Φ^m [P_i]`):
* `T_cls_inj`: the classes `Φ^m [P_i]` are pairwise distinct (`tclass_inj`, no axioms);
* `T_ne_sh`: `p = -ℓ⁺` is positive on every `Φ^m [P_i]` (`pF_tclass_pos`), so `Φ^x [P_i] ≠
  -Φ^y [P_j]`.
So these fields add nothing: a model satisfying the other fields satisfies them. They
stay fields because the files using them precede `GenPSet.lean` in the import order.
-/

namespace QuiverMutation

variable {n : ℕ} {B : Mat n}

namespace DerivedModel

/-- `T_cls_inj` follows from `cls_tau`, `cls_P` and `tclass_inj`. -/
theorem T_cls_inj_of_classes (D : DerivedModel B) (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (x y : ℤ × Fin n)
    (h : D.cls ((D.tau ^ x.1) (D.P x.2)) = D.cls ((D.tau ^ y.1) (D.P y.2))) : x = y := by
  have hx := D.cls_tobj hskew hup x
  have hy := D.cls_tobj hskew hup y
  simp only [tobj] at hx hy
  rw [hx, hy] at h
  exact tclass_inj hskew hup hconn hwild h

/-- `T_ne_sh` follows from `cls_sh`, `cls_tau`, `cls_P` and the positivity of `p` on `T`. -/
theorem T_ne_sh_of_classes (D : DerivedModel B) (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (x y : ℤ × Fin n) :
    (D.tau ^ x.1) (D.P x.2) ≠ D.sh ((D.tau ^ y.1) (D.P y.2)) := by
  intro h
  obtain ⟨sd⟩ := spectralData_nonempty hskew hup hconn hwild
  have h1 := congrArg D.cls h
  rw [D.cls_sh] at h1
  have hx := D.cls_tobj hskew hup x
  have hy := D.cls_tobj hskew hup y
  simp only [tobj] at hx hy
  rw [hx, hy] at h1
  have a := pF_tclass_pos hskew hup sd x.1 x.2
  have b := pF_tclass_pos hskew hup sd y.1 y.2
  rw [h1, ev_neg] at a
  linarith

end DerivedModel

end QuiverMutation

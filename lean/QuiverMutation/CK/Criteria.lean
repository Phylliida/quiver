import QuiverMutation.CK.Full
import QuiverMutation.Inv.Subdivision

/-!
# Isomorphism criteria for acyclic components (PAPER-DRAFT, "Upper bound", finite/affine components)

`docs/mutation-equivalence/PAPER-DRAFT.md`, section "Upper bound (reduction to GI)", bullet
"Finite/affine components", with Caldero–Keller (`calderoKeller`):
* `mutEquiv_forest_iff`: an acyclic quiver whose underlying graph is a forest is mutation equivalent
  to an acyclic `Q'` iff the weighted graphs `|Q|`, `|Q'|` are isomorphic (BGP: all orientations of a
  forest are reflection equivalent; reflections preserve `|Q|`). No type hypothesis is needed.
* `mutEquiv_cycle_iff`: two acyclic orientations of an `n`-cycle with weights `1` (`Ã_{n-1}`), with
  `p`, `p'` arrows in one direction, are mutation equivalent iff `p' = p` or `p' = n - p`.

The wild components are handled by `CK.mutEquiv_iff_rotation` and `CK.slopeRef_class_tau`.
-/

namespace QuiverMutation

namespace CK

variable {n : ℕ}

/-- **Forests** (PAPER-DRAFT, "Upper bound", finite/affine components; BGP with Caldero–Keller). An
acyclic quiver `Q` whose underlying graph is a forest is mutation equivalent to an acyclic `Q'` iff
`|Q'|` is a relabelling of `|Q|`. -/
theorem mutEquiv_forest_iff {Q Q' : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q)
    (hf : (CKFin.ugraph Q).IsAcyclic) (hQ' : IsSkew Q') (ha' : IsAcyclic Q') :
    MutEquiv Q Q' ↔ ∃ π : Equiv.Perm (Fin n), ∀ i j, |Q' (π i) (π j)| = |Q i j| := by
  constructor
  · intro h
    exact Inv.reflEquiv_abs hQ (calderoKeller n hQ ha ha' h)
  · rintro ⟨π, hπ⟩
    have h := CKFin.bgp hQ ha hf (CKFin.isSkew_relabel' hQ' π) (fun i j => by
      rw [relabel_apply]; exact hπ i j)
    exact CKFin.mutEquiv_of_reflEquiv
      ((CKFin.reflEquiv_relabel_right Q Q' π).1 (CKFin.reflEquiv_of_reflTransGen h))

/-- **`Ã` cycles** (PAPER-DRAFT, "Upper bound", finite/affine components). Two acyclic orientations
of an `n`-cycle with weights `1`, with `p` and `p'` clockwise arrows, are mutation equivalent iff
`{p, n - p} = {p', n - p'}`. -/
theorem mutEquiv_cycle_iff {Q Q' : Mat n} {p p' : ℕ} (hQ : CKFin.IsCycleQ Q p)
    (hQ' : CKFin.IsCycleQ Q' p') (ha : IsAcyclic Q) (ha' : IsAcyclic Q') :
    MutEquiv Q Q' ↔ (p' = p ∨ p' = n - p) := by
  have hsk : IsSkew Q := by
    obtain ⟨hn, σ, s, rfl, -⟩ := hQ
    exact CKFin.isSkew_relabel' (CKFin.cycQ_isSkew hn s) σ
  rw [mutEquiv_iff_reflEquiv hsk ha ha']
  exact CKFin.atilde_reflEquiv_iff hQ hQ' ha ha'

end CK

end QuiverMutation

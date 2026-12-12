import QuiverMutation.CKWild.Core
import QuiverMutation.Axioms.FiniteType
import QuiverMutation.SmallSeed

/-!
# The Caldero–Keller theorem for connected wild acyclic quivers (blueprint M7)

`docs/formalization-survey/ck-wild/BLUEPRINT.md`, Steps 0, 1, 2 and 9.

**Theorem** (`calderoKeller_wild`; P. Caldero, B. Keller, *From triangulated categories to cluster
algebras II*, Ann. Sci. ENS 39 (2006), Thm 4, wild case). Let `Q` be skew, acyclic and connected,
with Cartan form `cartan Q` not positive semidefinite, and let `Q'` be acyclic and mutation
equivalent to `Q`. Then `Q'` is obtained from `Q` by reflections at sinks and sources, up to
relabelling (`ReflEquiv Q Q'`).

Proof: relabel `Q` to an upper labelled `B` (wild by `isWild_of_not_psd`) and `Q'` to an upper
labelled `Q₁` (connected along mutations, wild since a transport map makes the Coxeter polynomials
equal). Source steps take `Q₁` to a slope reference `R` (`slopeRef_within`); `R` is a relabelled
section quiver of `B` (`slopeRef_eq_secQ`), and section quivers are reached from `B` by
sink/source reflections (`reflTrans_secQ`).
-/

namespace QuiverMutation

namespace CKWild

open Matrix

variable {n : ℕ}

/-- **Caldero–Keller, Theorem 4, connected wild case** (P. Caldero, B. Keller, *From triangulated
categories to cluster algebras II*, Ann. Sci. ENS 39 (2006), Thm 4; arXiv:math/0510251). Two
mutation-equivalent acyclic quivers, the first connected with indefinite Cartan form, are related
by reflections at sinks and sources, up to relabelling. -/
theorem calderoKeller_wild {Q Q' : Mat n} (hskew : IsSkew Q) (hQa : IsAcyclic Q)
    (hconn : IsConnected Q) (hnpsd : ¬ IsPSD (cartan Q)) (hQ'a : IsAcyclic Q')
    (h : MutEquiv Q Q') : ReflEquiv Q Q' := by
  -- Step 0: upper labelled representatives
  obtain ⟨τ, hτ⟩ := hQa
  set B := relabel τ Q with hBdef
  have hskB : IsSkew B := isSkew_relabel hskew τ
  have hconnB : IsConnected B := isConnected_relabel hconn τ
  have hnpsdB : ¬ IsPSD (cartan B) := by rw [CKFin.isPSD_cartan_relabel_iff]; exact hnpsd
  have hwildB : IsWild B := isWild_of_not_psd B hskB hτ hconnB hnpsdB
  have hQB : MutEquiv Q B := CKFin.mutEquiv_relabel_self Q τ
  have hBQ' : MutEquiv B Q' := hQB.symm.trans h
  have hskQ' : IsSkew Q' := CKFin.isSkew_of_mutEquiv hskew h
  obtain ⟨τ', hτ'⟩ := hQ'a
  set Q1 := relabel τ' Q' with hQ1def
  have hskQ1 : IsSkew Q1 := isSkew_relabel hskQ' τ'
  have hBQ1 : MutEquiv B Q1 := hBQ'.trans (CKFin.mutEquiv_relabel_self Q' τ')
  have hconnQ1 : IsConnected Q1 := by
    obtain ⟨ks, π, hks⟩ := hBQ1
    exact isConnected_of_mutateSeq_eq hconnB hks
  -- Step 1: `Q₁` is wild (a transport map makes the Coxeter polynomials equal)
  obtain ⟨sdB⟩ := spectralData_nonempty hskB hτ hconnB hwildB
  have hn := pos_of_spectralData sdB
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hwildQ1 : IsWild Q1 := by
    obtain ⟨ks, π, hks⟩ := hBQ1
    obtain ⟨L, hL⟩ := isTransport_of_inLambda' hskB hτ hks (inLambda_refl_of_upper hskQ1 hτ')
    have hUR : companionAt Q1 (Equiv.refl _) = companion Q1 := by
      have : relabel (Equiv.refl (Fin (m + 1))) Q1 = Q1 := by ext a b; rfl
      rw [companionAt, this]
    rw [hUR] at hL
    exact isWild_of_coxPoly_eq (coxPoly_eq_of_gram hskB hτ hskQ1 hτ' hL.1) hwildB
  obtain ⟨sdQ1⟩ := spectralData_nonempty hskQ1 hτ' hconnQ1 hwildQ1
  -- Step 2: a slope reference reflection equivalent to `Q₁`
  obtain ⟨R, sdR, hskR, hupR, hconnR, hwildR, hwin, hrefl⟩ :=
    slopeRef_within hskQ1 hτ' hconnQ1 hwildQ1 sdQ1
  have hBR : MutEquiv B R := hBQ1.trans hrefl.mutEquiv
  -- Steps 3–7: `R` is a relabelled section quiver of `B`
  obtain ⟨k, σ, hk, hR⟩ := slopeRef_eq_secQ hskB hτ hconnB hwildB hskR hupR hconnR hwildR sdR
    hwin hBR
  -- Steps 8–9: assemble
  have h1 : ReflEquiv Q B := CKFin.reflEquiv_relabel_self Q τ
  have h2 : ReflEquiv B (secQ B k) := CKFin.reflEquiv_of_reflTransGen (reflTrans_secQ hskB hτ hk)
  have h3 : ReflEquiv (secQ B k) R := by rw [hR]; exact CKFin.reflEquiv_relabel_self _ σ
  have h4 : ReflEquiv R Q1 := CKFin.reflEquiv_symm (reflWithin_reflEquiv hrefl)
  have h5 : ReflEquiv Q1 Q' := CKFin.reflEquiv_symm (CKFin.reflEquiv_relabel_self Q' τ')
  exact CKFin.reflEquiv_trans (CKFin.reflEquiv_trans (CKFin.reflEquiv_trans (CKFin.reflEquiv_trans h1 h2) h3) h4) h5

end CKWild

end QuiverMutation

import QuiverMutation.CKFin.Main
import QuiverMutation.CKWild.Main

/-!
# The Caldero–Keller theorem for all acyclic quivers

**`calderoKeller : ∀ n, CalderoKeller n`** (P. Caldero, B. Keller, *From triangulated categories to
cluster algebras II*, Ann. Sci. ENS 39 (2006), Thm 4; arXiv:math/0510251): two acyclic quivers that
are mutation equivalent are related by reflections at sinks and sources, up to relabelling. No
connectivity or type hypothesis.

Proof: strong induction on the number of vertices.
* `Q` connected: if `cartan Q` is positive semidefinite this is `CKFin.ck_connected` (finite and
  affine type); otherwise it is `CKWild.calderoKeller_wild`.
* `Q` disconnected: relabel `Q` as a gluing `glue A₁ A₂` (`disconnected_split`); mutations act on the
  two blocks separately (`mutateSeq_glue`), so the acyclic `Q'` is (a relabelling of) a gluing of
  mutations of `A₁` and `A₂`, which are acyclic; the induction hypothesis applies to each block, and
  reflection equivalence glues (`CKFin.reflEquiv_glue`). This matches components of mixed types.

Consequences: `cor_class'` (Corollary `class` without hypothesis) and `mutEquiv_iff_reflEquiv`.
-/

namespace QuiverMutation

namespace CK

variable {n : ℕ}

/-- Connected case of Caldero–Keller, any type. -/
theorem ck_connected_all {Q Q' : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q) (ha' : IsAcyclic Q')
    (hm : MutEquiv Q Q') (hconn : IsConnected Q) : ReflEquiv Q Q' := by
  by_cases hpsd : IsPSD (cartan Q)
  · exact CKFin.ck_connected hQ ha ha' hm hpsd hconn
  · exact CKWild.calderoKeller_wild hQ ha hconn hpsd ha' hm

/-- **The Caldero–Keller theorem** ([CK, Thm 4]; P. Caldero, B. Keller, *From triangulated categories
to cluster algebras II*, Ann. Sci. ENS 39 (2006); arXiv:math/0510251), for every number of vertices:
two acyclic quivers that are mutation equivalent are related by a sequence of reflections at sinks
and sources, up to relabelling. Connected or not, any types of components. -/
theorem calderoKeller : ∀ n, CalderoKeller n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q Q' hQ ha ha' hm
  by_cases hconn : IsConnected Q
  · exact ck_connected_all hQ ha ha' hm hconn
  obtain ⟨k, m, hkm, hk, hm0, π, hsplit⟩ := disconnected_split hconn
  subst hkm
  set Qt := relabel π Q with hQtdef
  have hQt : IsSkew Qt := CKFin.isSkew_relabel' hQ π
  have hglue := eq_glue_of_split hQt hsplit
  set A1 : Mat k := fun a b => Qt (Fin.castAdd m a) (Fin.castAdd m b)
  set A2 : Mat m := fun a b => Qt (Fin.natAdd k a) (Fin.natAdd k b)
  have hA1 : IsSkew A1 := fun a b => hQt _ _
  have hA2 : IsSkew A2 := fun a b => hQt _ _
  have haQt : IsAcyclic (glue A1 A2) := by
    rw [← hglue, hQtdef, isAcyclic_relabel_iff]; exact ha
  obtain ⟨ks, ρ, hks⟩ := CKFin.mutEquiv_relabel_left hm π
  rw [← hQtdef, hglue, mutateSeq_glue] at hks
  set M1 := mutateSeq (ks.filterMap projL) A1
  set M2 := mutateSeq (ks.filterMap projR) A2
  have hM1 : IsSkew M1 := mutateSeq_isSkew _ hA1
  have hM2 : IsSkew M2 := mutateSeq_isSkew _ hA2
  have haM : IsAcyclic (glue M1 M2) := by rw [hks, isAcyclic_relabel_iff]; exact ha'
  have h1 : ReflEquiv A1 M1 :=
    ih k (by omega) hA1 (isAcyclic_glue_left hA1 hA2 haQt) (isAcyclic_glue_left hM1 hM2 haM)
      ⟨ks.filterMap projL, 1, by simp [M1]⟩
  have h2 : ReflEquiv A2 M2 :=
    ih m (by omega) hA2 (isAcyclic_glue_right hA1 hA2 haQt) (isAcyclic_glue_right hM1 hM2 haM)
      ⟨ks.filterMap projR, 1, by simp [M2]⟩
  have h12 := CKFin.reflEquiv_glue h1 h2
  rw [← hglue, hks, hQtdef, CKFin.reflEquiv_relabel_left, CKFin.reflEquiv_relabel_right] at h12
  exact h12

/-- **Corollary `class`** (unconditional form of `cor_class`): the acyclic quiver `Q_Γ` certified by
Theorem A is reflection equivalent to every acyclic quiver in the mutation class of `B`. -/
theorem cor_class' {B Q' : Mat n} {G : Mat n} (hG1 : IsUnitri G)
    (hG2 : ∀ a b, a < b → G a b ≤ 0) (hcert : MutEquiv (quiverOfGram G) B) (hQ'a : IsAcyclic Q')
    (hQ' : MutEquiv B Q') : ReflEquiv (quiverOfGram G) Q' :=
  cor_class (calderoKeller n) hG1 hG2 hcert hQ'a hQ'

/-- For acyclic quivers, mutation equivalence is reflection equivalence. -/
theorem mutEquiv_iff_reflEquiv {Q Q' : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q)
    (ha' : IsAcyclic Q') : MutEquiv Q Q' ↔ ReflEquiv Q Q' :=
  ⟨calderoKeller n hQ ha ha', CKFin.mutEquiv_of_reflEquiv⟩

end CK

end QuiverMutation

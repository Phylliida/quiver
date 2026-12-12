import QuiverMutation.CKWild.Main
import QuiverMutation.CKWild.BraidOrbit
import QuiverMutation.CKWild.SliceTransport

/-!
# The braid-orbit Theorem A for connected wild acyclic quivers

`docs/note-braid-orbit-acyclic.md`, Theorem A, in the case where `Q` is connected with indefinite
Cartan form; blueprint `docs/formalization-survey/ck-wild/BLUEPRINT.md` §6. The note's proof is
derived-categorical (A∞ parity lemma and Happel's theorem); this one is combinatorial.

**Theorem** (`braidOrbit_theoremA_wild`). Let `Q` and `Q'` be acyclic quivers numbered so that arrows
go from smaller to larger labels (upper labelled), with `Q` connected and `cartan Q` not positive
semidefinite. If the unipotent companion `U_{Q'}` lies in the `B_n^±`-orbit of `U_Q`, then `Q'` is
obtained from `Q` by reflections at sinks and sources, up to relabelling.

Proof.
* The orbit gives transport data `L` from `Q` for `U_{Q'}` (`isTransport_of_braidOrbit`); so `Q'` is
  connected (`isConnected_of_transport`) and wild (equal Coxeter polynomials).
* In the frame of `Q'`, Theorem M at a generic `u'` gives a slice frame `w'` of `Q'` with
  `φ^{Q'}_{u'} > 0` on it; `L w' e` is transport data for the slice quiver `R` of `Q'`
  (`isTransport_frame`), and `φ^{Q'}_{u'}` transports to a positive multiple of `φ_u ∘ L`
  (`axis_transport`). So `transport_secQ` makes `R` a relabelled section quiver of `Q`.
* Section quivers are reflections (`reflTrans_secQ`), for `Q` and for `Q'`.
-/

namespace QuiverMutation

namespace CKWild

open Matrix

variable {n : ℕ}

/-- Some `u > 0` is generic. -/
lemma exists_generic_pos {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (sd : SpectralData B) : ∃ u : ℝ, 0 < u ∧ ∀ x, tu sd x ≠ u := by
  set S : Finset ℚ := (Finset.range (n + 1)).image (fun k : ℕ => ((k : ℚ) + 1)) with hSdef
  have hinj : Function.Injective (fun k : ℕ => ((k : ℚ) + 1)) := by
    intro a b h; simpa using h
  have hS : S.card = n + 1 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hSpos : ∀ s ∈ S, 0 < s := by
    intro s hs
    simp only [S, Finset.mem_image] at hs
    obtain ⟨k, -, rfl⟩ := hs
    positivity
  obtain ⟨s, hs, hgen⟩ := TF.exists_generic_s hskew hup sd one_pos S hS hSpos
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hSpos s hs
  exact ⟨1 / (s : ℝ) ^ 2, by positivity, hgen⟩

/-- **Slice to slice** (with `κ₊ > 0`): transport data from `B` for a connected wild upper labelled
`X` identify a slice quiver of `X` with a slice quiver of `B`. -/
theorem slice_to_slice_core {B X L : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n)
    (hskX : IsSkew X) (hupX : UpperLabelled X) (hconnX : IsConnected X) (hwildX : IsWild X)
    (sdX : SpectralData X) (hL : IsTransport B (companion X) L) {κp κm : ℝ}
    (hκ : κp * κm < 0) (hκp : 0 < κp)
    (hlp : ∀ z, ellP sdX ⬝ᵥ z = κp * (ellP sd ⬝ᵥ (toReal L *ᵥ z)))
    (hlm : ∀ z, (-ellM sdX) ⬝ᵥ z = κm * (ellM sd ⬝ᵥ (toReal L *ᵥ z))) :
    ∃ (k k' : Fin n → ℤ) (τ τ' : Equiv.Perm (Fin n)), IsSection B k ∧ IsSection X k' ∧
      relabel τ' (secQ X k') = relabel τ (secQ B k) := by
  obtain ⟨u', hu', hgen'⟩ := exists_generic_pos hskX hupX sdX
  obtain ⟨k', w', hk', -, hw'f, hpos', -, -⟩ := axis_chamber hskX hupX hconnX hwildX sdX hu' hgen'
  set σ' := Tuple.sort (secKey k') with hσ'
  obtain ⟨⟨hw'W, hG1, hG2, -⟩, hq'⟩ := hw'f.sliceChamber hskX hupX hk'
  set W := colMat fun a => w' *ᵥ simple (σ' a) with hWdef
  set G := Wᵀ * companion X * W with hGdef
  have hskR : IsSkew (quiverOfGram G) := quiverOfGram_isSkew G
  have hupR : UpperLabelled (quiverOfGram G) := quiverOfGram_upper hG2
  have hcompR : companion (quiverOfGram G) = G := companion_quiverOfGram hG1
  have hL2 : IsTransport B (companion (quiverOfGram G)) (L * W) := by
    rw [hcompR]; exact isTransport_frame hskew hup hskX hupX hL hw'W σ'
  have hκm : κm < 0 := by nlinarith
  set u := -(u' * κm) / κp with hudef
  have hu : 0 < u := div_pos (by nlinarith) hκp
  set ψ := precomp (phiU sdX u') W with hψdef
  have hψ : ∀ v : Vec n, ev ψ v = κp * ev (phiU sd u) ((L * W) *ᵥ v) := by
    intro v
    rw [ev_precomp, ← mulVec_mulVec, ev_eq_dotProduct, ev_eq_dotProduct, ← toReal_mulVec L]
    have h1 : phiU sdX u' ⬝ᵥ vR (W *ᵥ v) =
        ellP sdX ⬝ᵥ vR (W *ᵥ v) + u' * ((-ellM sdX) ⬝ᵥ vR (W *ᵥ v)) := by
      simp only [phiU, qF, pF, sub_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul]
      ring
    rw [h1, hlp, hlm]
    simp only [phiU, qF, pF, sub_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul, u]
    field_simp
    ring
  have hposψ : ∀ a, 0 < ev ψ (simple a) := by
    intro a
    rw [ev_precomp, colMat_mulVec_simple]
    exact hpos' (σ' a)
  obtain ⟨k, τ, hk, hR⟩ := transport_secQ hskew hup hconn hwild sd i0 hskR hupR hL2 hκp hu hψ
    hposψ
  refine ⟨k, k', τ, σ', hk, hk', ?_⟩
  rw [← hq']
  exact hR

/-- **Slice to slice.** -/
theorem slice_to_slice {B X L : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (hskX : IsSkew X) (hupX : UpperLabelled X)
    (hL : IsTransport B (companion X) L) : ReflEquiv B X := by
  have hconnX := isConnected_of_transport hskew hup hconn hwild hskX hL
  have hwildX : IsWild X := isWild_of_coxPoly_eq (coxPoly_eq_of_gram hskew hup hskX hupX hL.1) hwild
  obtain ⟨sd⟩ := spectralData_nonempty hskew hup hconn hwild
  obtain ⟨sdX⟩ := spectralData_nonempty hskX hupX hconnX hwildX
  have hn := pos_of_spectralData sd
  have i0 : Fin n := ⟨0, hn⟩
  obtain ⟨κp, κm, hκ, hlp, hlm⟩ :=
    axis_transport hskew hup hconn hwild sd i0 hskX hupX hconnX hwildX sdX hL.1
  have hκp0 : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  obtain ⟨k, k', τ, τ', hk, hk', heq⟩ :
      ∃ (k k' : Fin n → ℤ) (τ τ' : Equiv.Perm (Fin n)), IsSection B k ∧ IsSection X k' ∧
        relabel τ' (secQ X k') = relabel τ (secQ B k) := by
    rcases lt_or_gt_of_ne hκp0 with hneg | hpos
    · refine slice_to_slice_core hskew hup hconn hwild sd i0 hskX hupX hconnX hwildX sdX
        (isTransport_neg hskew hL) (κp := -κp) (κm := -κm) (by nlinarith) (by linarith)
        (fun z => ?_) (fun z => ?_)
      · rw [hlp z, toReal_neg, neg_mulVec, dotProduct_neg]; ring
      · rw [hlm z, toReal_neg, neg_mulVec, dotProduct_neg]; ring
    · exact slice_to_slice_core hskew hup hconn hwild sd i0 hskX hupX hconnX hwildX sdX hL hκ hpos
        hlp hlm
  have h1 : ReflEquiv B (secQ B k) := CKFin.reflEquiv_of_reflTransGen (reflTrans_secQ hskew hup hk)
  have h2 : ReflEquiv (secQ B k) (relabel τ (secQ B k)) := CKFin.reflEquiv_relabel_self _ τ
  have h3 : ReflEquiv (relabel τ' (secQ X k')) (secQ X k') :=
    CKFin.reflEquiv_symm (CKFin.reflEquiv_relabel_self _ τ')
  have h4 : ReflEquiv (secQ X k') X :=
    CKFin.reflEquiv_symm (CKFin.reflEquiv_of_reflTransGen (reflTrans_secQ hskX hupX hk'))
  rw [← heq] at h2
  exact CKFin.reflEquiv_trans (CKFin.reflEquiv_trans (CKFin.reflEquiv_trans h1 h2) h3) h4

/-- **Braid-orbit Theorem A, connected wild case** (`docs/note-braid-orbit-acyclic.md`, Theorem A;
conventions of S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604, section on the
braid group). Let `Q`, `Q'` be acyclic quivers with arrows from smaller to larger labels, `Q`
connected with indefinite Cartan form. If `U_{Q'} ∈ B_n^± · U_Q`, then `Q'` is obtained from `Q` by
reflections at sinks and sources, up to relabelling. -/
theorem braidOrbit_theoremA_wild {Q Q' : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hconn : IsConnected Q) (hnpsd : ¬ IsPSD (cartan Q)) (hskQ' : IsSkew Q')
    (hupQ' : UpperLabelled Q') (h : InBraidOrbit (companion Q) (companion Q')) :
    ReflEquiv Q Q' := by
  have hwild : IsWild Q := isWild_of_not_psd Q hskew hup hconn hnpsd
  obtain ⟨L, hL⟩ := isTransport_of_braidOrbit hskew hup h
  exact slice_to_slice hskew hup hconn hwild hskQ' hupQ' hL

end CKWild

end QuiverMutation

import QuiverMutation.CK.GlueT

/-!
# The braid-orbit Theorem A for all acyclic quivers

`docs/note-braid-orbit-acyclic.md`, Theorem A (the note's proof is derived-categorical; this one is
combinatorial). Conventions of S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604
(section on the braid group).

**`theoremA_transport`.** Let `Q` and `X` be skew and upper labelled (arrows from smaller to larger
labels). If there are transport data `L` from `Q` to the companion `U_X` (`Lᵀ U_Q L = U_X`, columns
real roots of `Q` whose reflections generate `W(Q)`), then `X` is obtained from `Q` by reflections
at sinks and sources, up to relabelling. No connectivity or type hypothesis.

**`braidOrbit_theoremA`.** If `U_X` lies in the signed braid orbit `B_n^± · U_Q`, then
`ReflEquiv Q X` (the orbit gives transport data, `CKWild.isTransport_of_braidOrbit`).

Proof of `theoremA_transport`, by strong induction on the number of vertices:
* `Q` connected, `cartan Q` positive semidefinite: `X` is connected (`isConnected_of_transport_gen`),
  Deodhar–Dyer gives the same weighted graph (`CKFin.same_graph`); for a forest BGP finishes
  (`CKFin.bgp`); otherwise both are `Ã` cycles, and the transport makes `det (2U + Uᵀ)` (the Coxeter
  polynomial at `2`) equal, which fixes `{p, q}` (`CKFin.pq_of_chi2`, `CKFin.atilde_reflEquiv_iff`);
* `Q` connected, `cartan Q` indefinite: `CKWild.slice_to_slice`;
* `Q` disconnected: relabel `Q` order-preservingly as `glue A₁ A₂` (`upper_split`); the transport
  columns live in one block each (`isRealRoot_glue`), which splits `X` the same way with blocks of the
  same sizes (`card_eq_of_block`), the transport becomes block diagonal and restricts to the blocks
  (`isTransport_glue`); the induction hypothesis and `CKFin.reflEquiv_glue` finish.
-/

namespace QuiverMutation

namespace CK

open Matrix

variable {n : ℕ}

/-! ### The connected positive semidefinite case -/

lemma atilde_of_chi2 {Q Q' : Mat n} {p p' : ℕ} (hQ : CKFin.IsCycleQ Q p)
    (hQ' : CKFin.IsCycleQ Q' p') (h : CKFin.chi2 Q = CKFin.chi2 Q') : p' = p ∨ p' = n - p := by
  obtain ⟨hn, σ, s, rfl, rfl⟩ := hQ
  obtain ⟨-, σ', s', rfl, rfl⟩ := hQ'
  rw [CKFin.chi2_relabel, CKFin.chi2_relabel] at h
  exact CKFin.pq_of_chi2 hn h

/-- Transport data preserve the Coxeter polynomial at `2`. -/
lemma chi2_eq_of_transport {Q X L : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q) (hX : IsSkew X)
    (hupX : UpperLabelled X) (hL : IsTransport Q (companion X) L) : CKFin.chi2 Q = CKFin.chi2 X := by
  have h1 := CKFin.det_two_add_transpose_of_gram (companion_isUnitri _) (companion_isUnitri _) hL.1
  rw [CKFin.chi2, CKFin.chi2, CKFin.chi2Mat_eq_companion hQ hup, CKFin.chi2Mat_eq_companion hX hupX]
  exact h1

/-- **Theorem A, connected finite or affine case** (transport form). -/
theorem theoremA_connected_psd {Q X L : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q)
    (hconn : IsConnected Q) (hpsd : IsPSD (cartan Q)) (hX : IsSkew X) (hupX : UpperLabelled X)
    (hL : IsTransport Q (companion X) L) : ReflEquiv Q X := by
  rcases n with _ | m
  · have : Q = X := by ext i; exact isEmptyElim i
    rw [this]; exact CKFin.reflEquiv_refl _
  have hcX := isConnected_of_transport_gen hQ hup hconn hX hupX hL
  obtain ⟨π', hπ'⟩ := CKFin.same_graph hQ hup hconn hpsd hX hupX hcX hL
  set Q2 := relabel π'.symm X with hQ2def
  have hQ2 : IsSkew Q2 := isSkew_relabel hX _
  have habs : ∀ a b, |Q2 a b| = |Q a b| := CKFin.abs_eq_of_cartan hQ hX hπ'
  have hA0 : IsAcyclic Q := hup.isAcyclic
  have hA2 : IsAcyclic Q2 := by rw [hQ2def, isAcyclic_relabel_iff]; exact hupX.isAcyclic
  suffices h : ReflEquiv Q Q2 by rwa [hQ2def, CKFin.reflEquiv_relabel_right] at h
  by_cases hf : (CKFin.ugraph Q).IsAcyclic
  · exact CKFin.reflEquiv_of_reflTransGen (CKFin.bgp hQ hA0 hf hQ2 habs)
  · obtain ⟨hn3, τ, s, hτ⟩ := CKFin.cycle_of_not_forest hQ hconn hpsd hf
    have habs' : ∀ i j, |relabel τ Q2 i j| = |CKFin.cycQ (m + 1) s i j| := by
      intro i j; rw [← hτ]; simp only [relabel_apply]; exact habs _ _
    have hτ2 := CKFin.eq_cycQ_of_abs hn3 (isSkew_relabel hQ2 τ) habs'
    set s' := fun k => decide (0 < relabel τ Q2 k (finRotate (m + 1) k))
    have hC0 : CKFin.IsCycleQ Q (CKFin.pcount s) :=
      ⟨hn3, τ.symm, s, by rw [← hτ, relabel_symm], rfl⟩
    have hC2 : CKFin.IsCycleQ Q2 (CKFin.pcount s') :=
      ⟨hn3, τ.symm, s', by rw [← hτ2, relabel_symm], rfl⟩
    have hchi : CKFin.chi2 Q = CKFin.chi2 Q2 := by
      rw [chi2_eq_of_transport hQ hup hX hupX hL, hQ2def, CKFin.chi2_relabel]
    exact (CKFin.atilde_reflEquiv_iff hC0 hC2 hA0 hA2).2 (atilde_of_chi2 hC0 hC2 hchi)

/-! ### The general case -/

lemma mulVec_simple_apply (L : Mat n) (a c : Fin n) : (L *ᵥ simple a) c = L c a := by
  simp [mulVec, dotProduct, simple, Pi.single_apply]

lemma mul_permMat_apply (L : Mat n) (π : Equiv.Perm (Fin n)) (c a : Fin n) :
    (L * permMat π) c a = L c (π a) := by
  simp [permMat, colMat, mul_apply, simple, Pi.single_apply]

/-- **Theorem A, transport form** (`docs/note-braid-orbit-acyclic.md`, Theorem A, all acyclic
quivers). For skew upper labelled `Q`, `X` and transport data from `Q` to `U_X`, `X` is obtained
from `Q` by reflections at sinks and sources, up to relabelling. -/
theorem theoremA_transport : ∀ (n : ℕ) {Q X L : Mat n}, IsSkew Q → UpperLabelled Q → IsSkew X →
    UpperLabelled X → IsTransport Q (companion X) L → ReflEquiv Q X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q X L hQ hup hX hupX hL
  by_cases hconn : IsConnected Q
  · by_cases hpsd : IsPSD (cartan Q)
    · exact theoremA_connected_psd hQ hup hconn hpsd hX hupX hL
    · exact CKWild.slice_to_slice hQ hup hconn (isWild_of_not_psd Q hQ hup hconn hpsd) hX hupX hL
  classical
  -- a connected component `S` of `Q`
  unfold IsConnected at hconn
  push Not at hconn
  obtain ⟨i, j, hij⟩ := hconn
  set S : Finset (Fin n) := Finset.univ.filter fun v => Relation.ReflTransGen (Adj Q) i v with hSdef
  have hiS : i ∈ S := by simp [S, Relation.ReflTransGen.refl]
  have hjS : j ∉ S := by simpa [S] using hij
  have hSQ : ∀ a b, a ∈ S → b ∉ S → Q a b = 0 := by
    intro a b ha hb
    by_contra h
    apply hb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha.tail h
  obtain ⟨k, m, hkm, hkS, π, -, hupt, hsplit⟩ := upper_split hup S hSQ
  subst hkm
  have hk : 0 < k := by rw [hkS]; exact Finset.card_pos.2 ⟨i, hiS⟩
  have hm : 0 < m := by
    have h1 : S.card < Finset.univ.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h => hjS (h ▸ Finset.mem_univ j)⟩)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  -- `Q = glue A₁ A₂` after an order-preserving relabelling
  set Qt := relabel π Q with hQtdef
  have hQt : IsSkew Qt := isSkew_relabel hQ π
  have hglue := eq_glue_of_split hQt hsplit
  set A1 : Mat k := fun a b => Qt (Fin.castAdd m a) (Fin.castAdd m b) with hA1def
  set A2 : Mat m := fun a b => Qt (Fin.natAdd k a) (Fin.natAdd k b) with hA2def
  have hA1 : IsSkew A1 := fun a b => hQt _ _
  have hA2 : IsSkew A2 := fun a b => hQt _ _
  have hupA1 : UpperLabelled A1 := fun a b hab => hupt _ _ ((castAdd_lt_castAdd_iff' a b).2 hab)
  have hupA2 : UpperLabelled A2 := fun a b hab => hupt _ _ ((natAdd_lt_natAdd_iff' a b).2 hab)
  have hP := isTransport_permMat hQt hupt π.symm (by rw [hQtdef, relabel_symm]; exact hup)
  rw [hQtdef, relabel_symm] at hP
  have hLt : IsTransport Qt (companion X) (permMat π.symm * L) :=
    IsTransport.comp' hQt hupt hQ hup hP hL
  set Lt := permMat π.symm * L with hLtdef
  have hskG : IsSkew (glue A1 A2) := hglue ▸ hQt
  have hupG : UpperLabelled (glue A1 A2) := hglue ▸ hupt
  rw [hglue] at hLt
  -- the columns of `Lt` live in one block each
  have hdich : ∀ a, (∀ b : Fin m, Lt (Fin.natAdd k b) a = 0) ∨
      (∀ a' : Fin k, Lt (Fin.castAdd m a') a = 0) := by
    intro a
    have hr := hLt.2.1 a
    rw [CKFin.cartan_glue] at hr
    rcases isRealRoot_glue hr with ⟨-, h2⟩ | ⟨h1, -⟩
    · left; intro b; have := congrFun h2 b; rwa [vr_apply, mulVec_simple_apply] at this
    · right; intro a'; have := congrFun h1 a'; rwa [vl_apply, mulVec_simple_apply] at this
  set S' : Finset (Fin (k + m)) := Finset.univ.filter fun a => ∀ b : Fin m, Lt (Fin.natAdd k b) a = 0
    with hS'def
  have h1 : ∀ a ∈ S', ∀ b, Lt (Fin.natAdd k b) a = 0 := fun a ha => by
    simpa [S'] using ha
  have h2 : ∀ a, a ∉ S' → ∀ a', Lt (Fin.castAdd m a') a = 0 := fun a ha =>
    (hdich a).resolve_left (by simpa [S'] using ha)
  have hdet := det_isUnit_of_gram (companion_isUnitri _) (companion_isUnitri _) hLt.1
  have hcard : S'.card = k :=
    card_eq_of_block (mul_nonsing_inv Lt hdet) (nonsing_inv_mul Lt hdet) S' h1 h2
  -- no arrows of `X` between `S'` and its complement
  have hgramE : ∀ a b, companion X a b =
      bil (glue (companion A1) (companion A2)) (Lt *ᵥ simple a) (Lt *ᵥ simple b) := by
    intro a b
    rw [← companion_glue, bil_mulVec_mulVec, hLt.1, bil_simple_simple_U]
  have hcz : ∀ a b, a ∈ S' → b ∉ S' → companion X a b = 0 ∧ companion X b a = 0 := by
    intro a b ha hb
    have hva : vr (Lt *ᵥ simple a) = 0 := by
      ext c; rw [vr_apply, mulVec_simple_apply]; exact h1 a ha c
    have hvb : vl (Lt *ᵥ simple b) = 0 := by
      ext c; rw [vl_apply, mulVec_simple_apply]; exact h2 b hb c
    rw [hgramE, hgramE, bil_glue, bil_glue, hva, hvb]
    simp [bil]
  have hSX : ∀ a b, a ∈ S' → b ∉ S' → X a b = 0 := by
    intro a b ha hb
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    obtain ⟨c1, c2⟩ := hcz a b ha hb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · simpa [companion, hab, hlt] using c1
    · have : X b a = 0 := by simpa [companion, Ne.symm hab, hgt] using c2
      rw [← neg_eq_zero, ← hX a b]; exact this
  obtain ⟨k', m', hkm', hk'S', π', hπ'S', hupXt, hsplitX⟩ := upper_split hupX S' hSX
  obtain rfl : k = k' := (hk'S'.trans hcard).symm
  obtain rfl : m = m' := by omega
  set Xt := relabel π' X with hXtdef
  have hXt : IsSkew Xt := isSkew_relabel hX π'
  have hglueX := eq_glue_of_split hXt hsplitX
  set X1 : Mat k := fun a b => Xt (Fin.castAdd m a) (Fin.castAdd m b) with hX1def
  set X2 : Mat m := fun a b => Xt (Fin.natAdd k a) (Fin.natAdd k b) with hX2def
  have hLt' : IsTransport (glue A1 A2) (companion Xt) (Lt * permMat π') :=
    IsTransport.comp' hskG hupG hX hupX hLt (isTransport_permMat hX hupX π' hupXt)
  -- the transport is block diagonal
  have hb1 : ∀ a b, (Lt * permMat π') (Fin.castAdd m a) (Fin.natAdd k b) = 0 := by
    intro a b
    rw [mul_permMat_apply]
    refine h2 _ (fun h => ?_) a
    have := (hπ'S' (Fin.natAdd k b)).1 h
    simp at this
  have hb2 : ∀ a b, (Lt * permMat π') (Fin.natAdd k b) (Fin.castAdd m a) = 0 := by
    intro a b
    rw [mul_permMat_apply]
    exact h1 _ ((hπ'S' (Fin.castAdd m a)).2 (by simp)) b
  have hLglue := eq_glue_of_blocks _ hb1 hb2
  rw [hLglue, hglueX] at hLt'
  obtain ⟨t1, t2⟩ := isTransport_glue hA1 hA2 hLt'
  have hX1 : IsSkew X1 := fun a b => hXt _ _
  have hX2 : IsSkew X2 := fun a b => hXt _ _
  have hupX1 : UpperLabelled X1 := fun a b hab => hupXt _ _ ((castAdd_lt_castAdd_iff' a b).2 hab)
  have hupX2 : UpperLabelled X2 := fun a b hab => hupXt _ _ ((natAdd_lt_natAdd_iff' a b).2 hab)
  have r1 : ReflEquiv A1 X1 := ih k (by omega) hA1 hupA1 hX1 hupX1 t1
  have r2 : ReflEquiv A2 X2 := ih m (by omega) hA2 hupA2 hX2 hupX2 t2
  have r12 := CKFin.reflEquiv_glue r1 r2
  rw [← hglue, ← hglueX, hQtdef, hXtdef, CKFin.reflEquiv_relabel_left,
    CKFin.reflEquiv_relabel_right] at r12
  exact r12

/-- **Braid-orbit Theorem A** (`docs/note-braid-orbit-acyclic.md`, Theorem A; conventions of
S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604). Let `Q`, `Q'` be acyclic
quivers with arrows from smaller to larger labels (no connectivity or type hypothesis). If the
unipotent companion `U_{Q'}` lies in the signed braid orbit `B_n^± · U_Q`, then `Q'` is obtained
from `Q` by reflections at sinks and sources, up to relabelling. -/
theorem braidOrbit_theoremA {Q Q' : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hskQ' : IsSkew Q') (hupQ' : UpperLabelled Q')
    (h : CKWild.InBraidOrbit (companion Q) (companion Q')) : ReflEquiv Q Q' := by
  obtain ⟨L, hL⟩ := CKWild.isTransport_of_braidOrbit hskew hup h
  exact theoremA_transport n hskew hup hskQ' hupQ' hL

/-- Theorem A, "in particular": `Q` and `Q'` are mutation equivalent. -/
theorem braidOrbit_mutEquiv {Q Q' : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hskQ' : IsSkew Q') (hupQ' : UpperLabelled Q')
    (h : CKWild.InBraidOrbit (companion Q) (companion Q')) : MutEquiv Q Q' :=
  CKFin.mutEquiv_of_reflEquiv (braidOrbit_theoremA hskew hup hskQ' hupQ' h)

end CK

end QuiverMutation

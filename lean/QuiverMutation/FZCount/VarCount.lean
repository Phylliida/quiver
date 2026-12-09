import QuiverMutation.FZCount.Bip
import QuiverMutation.FZCount.Dset

/-!
# FZCOUNT, the number of cluster variables (principal and coefficient-free)

For `B⁰` skew-symmetric and mutation equivalent to `X.quiver n` (`X` a Dynkin diagram), with `Q = X.quiver n`:

  `#{cluster variables, principal coefficients} = #{cluster variables, coefficient-free} = |Realized Q|`
  (`ncard_clusterVar`).

Chain of inequalities (blueprint §4):
`#prin(B⁰) ≤ |R(Q)|` (star theorem, joint states) `≤ |R(Q')|` (`Q'` bipartite, via `#prin(Q) = |R(Q)|`)
`≤ #cf(Q')` (coefficient-free variables of `Q'` determine `g`-vectors) `≤ #cf(B⁰)` (`ncard_cf_le`)
`≤ #prin(B⁰)` (specialisation `y = 1`).
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType QuiverMutation.Laurent

variable {m : ℕ}

/-- The trivial mutation equivalence. -/
def MEq.refl (Q : Mat (m + 1)) : MEq Q Q := ⟨[], 1, by simp [relabel]⟩

lemma MEq.refl_dQ (Q : Mat (m + 1)) (ks : List (Fin (m + 1))) (l : Fin (m + 1)) :
    (MEq.refl Q).dQ ks l = dvec Q ks l := by
  simp [MEq.dQ, MEq.qpath, MEq.pfx, MEq.refl]

/-- A mutation equivalence gives `MEq` data. -/
lemma nonempty_meq {B0 Q : Mat (m + 1)} (h : MutEquiv B0 Q) : Nonempty (MEq B0 Q) := by
  obtain ⟨ks, π, hks⟩ := h; exact ⟨⟨ks, π, hks⟩⟩

section Bounds

variable {B0 Q : Mat (m + 1)}

/-- **Upper bound**: `#prin(B⁰) ≤ |R(Q)|`. -/
theorem ncard_prin_le (hB0 : IsSkew B0) (hQ : IsSkew Q) (hup : UpperLabelled Q)
    (hpd : FiniteType.PosDef (cartan Q)) (E : MEq B0 Q) :
    {z | IsClusterVar B0 z}.ncard ≤ (Realized Q).ncard := by
  classical
  set G : Vec (m + 1) → Amb (m + 1) := fun d =>
    if h : ∃ (ks : List (Fin (m + 1))) (l : Fin (m + 1)), E.dQ ks l = d then
      (clusOf B0 h.choose).x h.choose_spec.choose else 0
  have hfin : (Realized Q).Finite := realized_finite hQ hup hpd
  refine (Set.ncard_le_ncard ?_ (hfin.image G)).trans (Set.ncard_image_le hfin)
  rintro z ⟨ks, l, rfl⟩
  refine ⟨E.dQ ks l, ⟨_, _, rfl⟩, ?_⟩
  have h : ∃ (ks' : List (Fin (m + 1))) (l' : Fin (m + 1)), E.dQ ks' l' = E.dQ ks l := ⟨ks, l, rfl⟩
  simp only [G, dif_pos h]
  exact E.clusterVar_eq_of_dQ hB0 hQ hup hpd h.choose_spec.choose_spec

/-- `#cf(B⁰) ≤ #prin(B⁰)`. -/
theorem ncard_cf_le_prin (hB0 : IsSkew B0) (hfin : {z | IsClusterVar B0 z}.Finite) :
    {z | IsCFClusterVar B0 z}.ncard ≤ {z | IsClusterVar B0 z}.ncard := by
  classical
  set F : Amb (m + 1) → Amb (m + 1) := fun z =>
    iX (rho (if h : ∃ g : SZ (m + 1), iS g = z then h.choose else 0))
  refine (Set.ncard_le_ncard ?_ (hfin.image F)).trans (Set.ncard_image_le hfin)
  rintro z ⟨ks, l, rfl⟩
  obtain ⟨g, hg1, hg2, -⟩ := cf_specialise hB0 ks l
  refine ⟨(clusOf B0 ks).x l, ⟨ks, l, rfl⟩, ?_⟩
  have h : ∃ g : SZ (m + 1), iS g = (clusOf B0 ks).x l := ⟨g, hg1⟩
  simp only [F, dif_pos h]
  rw [show h.choose = g from iS_injective (h.choose_spec.trans hg1.symm), hg2]

/-- For an acyclic seed, a principal cluster variable determines its `d`-vector (uniqueness of
`g`-vectors). -/
lemma dvec_eq_of_prin_eq (hQ : IsSkew Q) (hup : UpperLabelled Q) {ks ks' : List (Fin (m + 1))}
    {l l' : Fin (m + 1)} (h : (clusOf Q ks).x l = (clusOf Q ks').x l') : dvec Q ks l = dvec Q ks' l' := by
  have hsc : FK.RootSC Q := fun q a => ST.cvec_signCoherent' hQ hup q a
  have hg : gvecL Q ks l = gvecL Q ks' l' := by
    have h1 := hasGVecAt_init_gvecL hQ ks l
    rw [h] at h1
    exact hasGVecAt_init_unique h1 (hasGVecAt_init_gvecL hQ ks' l')
  apply companion_transpose_mulVec_injective Q
  rw [companion_transpose_mulVec_dvec, companion_transpose_mulVec_dvec]
  have e1 := gvecL_eq_gmat hQ ks (FK.coherentPath' hQ hsc ks) l
  have e2 := gvecL_eq_gmat hQ ks' (FK.coherentPath' hQ hsc ks') l'
  rw [hg] at e1
  funext i
  have := congrFun (e1.symm.trans e2) i
  exact this

/-- `|R(Q)| ≤ #prin(Q)` for an acyclic seed. -/
theorem ncard_realized_le_prin (hQ : IsSkew Q) (hup : UpperLabelled Q) (hpd : FiniteType.PosDef (cartan Q)) :
    (Realized Q).ncard ≤ {z | IsClusterVar Q z}.ncard := by
  classical
  have hfin : {z | IsClusterVar Q z}.Finite :=
    finite_clusterVar_of_twoFinite hQ (twoFinite_of_posDef_cartan hQ hpd)
  set G : Vec (m + 1) → Amb (m + 1) := fun d =>
    if h : ∃ (ks : List (Fin (m + 1))) (l : Fin (m + 1)), dvec Q ks l = d then
      (clusOf Q h.choose).x h.choose_spec.choose else 0
  refine Set.ncard_le_ncard_of_injOn G ?_ ?_ hfin
  · rintro d ⟨ks, l, rfl⟩
    have h : ∃ (ks' : List (Fin (m + 1))) (l' : Fin (m + 1)), dvec Q ks' l' = dvec Q ks l := ⟨ks, l, rfl⟩
    simp only [G, dif_pos h]; exact ⟨_, _, rfl⟩
  · rintro d ⟨ks, l, rfl⟩ d' ⟨ks', l', rfl⟩ he
    have h : ∃ (k1 : List (Fin (m + 1))) (l1 : Fin (m + 1)), dvec Q k1 l1 = dvec Q ks l := ⟨ks, l, rfl⟩
    have h' : ∃ (k1 : List (Fin (m + 1))) (l1 : Fin (m + 1)), dvec Q k1 l1 = dvec Q ks' l' := ⟨ks', l', rfl⟩
    simp only [G, dif_pos h, dif_pos h'] at he
    rw [← h.choose_spec.choose_spec, ← h'.choose_spec.choose_spec]
    exact dvec_eq_of_prin_eq hQ hup he

/-- `|R(Q)| ≤ #cf(Q)` when coefficient-free cluster variables determine `g`-vectors. -/
theorem ncard_realized_le_cf (hQ : IsSkew Q) (hup : UpperLabelled Q) (hpd : FiniteType.PosDef (cartan Q))
    (hdet : ∀ ks ks' l l', (cfClusOf Q ks).x l = (cfClusOf Q ks').x l' → gvecL Q ks l = gvecL Q ks' l') :
    (Realized Q).ncard ≤ {z | IsCFClusterVar Q z}.ncard := by
  classical
  have hfin : {z | IsCFClusterVar Q z}.Finite :=
    finite_cfClusterVar_of_twoFinite hQ (twoFinite_of_posDef_cartan hQ hpd)
  have hsc : FK.RootSC Q := fun q a => ST.cvec_signCoherent' hQ hup q a
  set G : Vec (m + 1) → Amb (m + 1) := fun d =>
    if h : ∃ (ks : List (Fin (m + 1))) (l : Fin (m + 1)), dvec Q ks l = d then
      (cfClusOf Q h.choose).x h.choose_spec.choose else 0
  refine Set.ncard_le_ncard_of_injOn G ?_ ?_ hfin
  · rintro d ⟨ks, l, rfl⟩
    have h : ∃ (ks' : List (Fin (m + 1))) (l' : Fin (m + 1)), dvec Q ks' l' = dvec Q ks l := ⟨ks, l, rfl⟩
    simp only [G, dif_pos h]; exact ⟨_, _, rfl⟩
  · rintro d ⟨ks, l, rfl⟩ d' ⟨ks', l', rfl⟩ he
    have h : ∃ (k1 : List (Fin (m + 1))) (l1 : Fin (m + 1)), dvec Q k1 l1 = dvec Q ks l := ⟨ks, l, rfl⟩
    have h' : ∃ (k1 : List (Fin (m + 1))) (l1 : Fin (m + 1)), dvec Q k1 l1 = dvec Q ks' l' := ⟨ks', l', rfl⟩
    simp only [G, dif_pos h, dif_pos h'] at he
    rw [← h.choose_spec.choose_spec, ← h'.choose_spec.choose_spec]
    have hg := hdet _ _ _ _ he
    apply companion_transpose_mulVec_injective Q
    rw [companion_transpose_mulVec_dvec, companion_transpose_mulVec_dvec]
    have e1 := gvecL_eq_gmat hQ _ (FK.coherentPath' hQ hsc h.choose) h.choose_spec.choose
    have e2 := gvecL_eq_gmat hQ _ (FK.coherentPath' hQ hsc h'.choose) h'.choose_spec.choose
    rw [hg] at e1
    funext i
    exact congrFun (e1.symm.trans e2) i

end Bounds

/-- For the zero quiver a coefficient-free cluster variable determines its `g`-vector. -/
lemma gvecL_eq_of_cf_eq_zero {n : ℕ} {B0 : Mat n} (hB0 : IsSkew B0) (h0 : B0 = 0)
    {ks ks' : List (Fin n)} {l l' : Fin n}
    (h : (cfClusOf B0 ks).x l = (cfClusOf B0 ks').x l') : gvecL B0 ks l = gvecL B0 ks' l' := by
  classical
  subst h0
  have key : ∀ ks l, ∀ b, b ≠ gvecL 0 ks l → rho (lrep (0 : Mat n) ks l) b = 0 := by
    intro ks l b hb
    change Finsupp.mapDomain (AddMonoidHom.fst _ _) (lrep (0 : Mat n) ks l) b = 0
    rw [mapDomain_apply_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [if_neg]
    intro he1
    apply hb
    have := lrep_support hB0 he
    rw [Matrix.zero_mulVec, add_zero] at this
    rw [← he1]; exact this
  have hne : ∀ ks l, rho (lrep (0 : Mat n) ks l) (gvecL 0 ks l) ≠ 0 := by
    intro ks l h1
    have hpos := aug_lrep_pos hB0 ks l
    have : rho (lrep (0 : Mat n) ks l) = 0 := by
      ext b
      by_cases hb : b = gvecL 0 ks l
      · rw [hb, h1]; rfl
      · rw [key ks l b hb]; rfl
    have h2 := augX_rho (lrep (0 : Mat n) ks l)
    rw [this, map_zero] at h2
    omega
  have hcf : ∀ ks l, (cfClusOf (0 : Mat n) ks).x l = iX (rho (lrep (0 : Mat n) ks l)) := fun ks l => by
    obtain ⟨g, hg1, hg2, -⟩ := cf_specialise hB0 ks l
    rw [← hg2, lrep_eq hB0 hg1]
  rw [hcf, hcf] at h
  have h' := iX_inj h
  by_contra hc
  apply hne ks' l'
  rw [← h']
  exact key ks l _ (Ne.symm hc)

/-- **The number of cluster variables** (principal and coefficient-free) of any seed `B⁰` mutation
equivalent to an orientation of a Dynkin diagram `X_n` is `|Realized (X.quiver n)|`. -/
theorem ncard_clusterVar {n : ℕ} {B0 : Mat n} (hB0 : IsSkew B0) {X : DynkinFamily} (hX : X.Valid n)
    (hm : MutEquiv B0 (X.quiver n)) :
    {z | IsClusterVar B0 z}.ncard = (Realized (X.quiver n)).ncard ∧
      {z | IsCFClusterVar B0 z}.ncard = (Realized (X.quiver n)).ncard := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by cases X <;> simp [DynkinFamily.Valid] at hX <;> omega⟩
  have hQ := X.quiver_isSkew (m + 1)
  have hup := X.quiver_upper (m + 1)
  have hpd := DynkinFamily.posDef_cartan hX
  have h2 : TwoFinite B0 := (twoFinite_of_posDef_cartan hQ hpd).of_mutEquiv hm.symm
  have hfinP := finite_clusterVar_of_twoFinite hB0 h2
  have hfinC := finite_cfClusterVar_of_twoFinite hB0 h2
  -- a reference seed `Q'` whose coefficient-free variables determine `g`-vectors
  obtain ⟨Q', hQ', hup', hpd', hm', hdet⟩ : ∃ Q' : Mat (m + 1), IsSkew Q' ∧ UpperLabelled Q' ∧
      FiniteType.PosDef (cartan Q') ∧ MutEquiv Q' (X.quiver (m + 1)) ∧
      ∀ ks ks' l l', (cfClusOf Q' ks).x l = (cfClusOf Q' ks').x l' → gvecL Q' ks l = gvecL Q' ks' l' := by
    by_cases hm2 : 2 ≤ m + 1
    · obtain ⟨Q', hs, hu, hp, hme, w, hw⟩ := dynkin_bip X hX hm2
      exact ⟨Q', hs, hu, hp, hme, fun ks ks' l l' h =>
        gvecL_eq_of_cf_eq hs (scnz_of_upper hs hu) hw h⟩
    · have hm0 : m = 0 := by omega
      subst hm0
      refine ⟨X.quiver (0 + 1), hQ, hup, hpd, ⟨[], 1, by simp [relabel]⟩, fun ks ks' l l' h => gvecL_eq_of_cf_eq_zero hQ ?_ h⟩
      ext i j
      have hi := i.isLt; have hj := j.isLt
      have : i = j := Fin.ext (by omega)
      subst this
      have := hQ i i; simp only [Matrix.zero_apply]; omega
  have E := (nonempty_meq hm).some
  have EQ := (nonempty_meq hm'.symm).some
  have a := ncard_prin_le hB0 hQ hup hpd E
  have b := ncard_cf_le_prin hB0 hfinP
  obtain ⟨p, σ, hpσ⟩ := hm.trans hm'.symm
  have c := ncard_cf_le hB0 hQ' p σ hpσ hfinC
  have d := ncard_realized_le_cf hQ' hup' hpd' hdet
  have e1 := ncard_realized_le_prin hQ hup hpd
  have e2 := ncard_prin_le hQ hQ' hup' hpd' EQ
  exact ⟨by omega, by omega⟩

end QuiverMutation.FZCount

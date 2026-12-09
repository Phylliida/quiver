import QuiverMutation.FZCount.VarCount

/-!
# FZCOUNT, the number of clusters equals the number of `C`-matrices of an acyclic seed

`B⁰` skew-symmetric, mutation equivalent to `X.quiver n`; `Q` any skew, upper labelled, positive definite
seed in the same class. Clusters are the sets `{x_{1;t}, …, x_{n;t}}`.

* `clusterVar_inj`: a cluster variable of `B⁰` determines the `Q`-side `d`-vector of any pair carrying it
  (injectivity of `d ↦ x` from `ncard_clusterVar`), and likewise for coefficient-free cluster variables;
* **`ncard_clusters`**: `#clusters(B⁰) = #cf-clusters(B⁰) = NQ Q`, the number of `C`-matrices of `Q` up to
  column permutation (equivalently of seeds of `Q` up to relabelling);
* `ncard_clusters` for two references shows that `NQ` is an invariant of the mutation class.
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType QuiverMutation.Laurent

variable {n : ℕ}

/-- The cluster of a seed, as a set. -/
noncomputable def clusterSet (t : CSeed n) : Finset (Amb n) := Finset.image t.x Finset.univ

/-- The clusters of the principal-coefficient pattern. -/
def Clusters (B0 : Mat n) : Set (Finset (Amb n)) := {S | ∃ ks, S = clusterSet (clusOf B0 ks)}

/-- The clusters of the coefficient-free pattern. -/
def CFClusters (B0 : Mat n) : Set (Finset (Amb n)) := {S | ∃ ks, S = clusterSet (cfClusOf B0 ks)}

/-- The set of `c`-vectors of a seed. -/
def colset (t : Seed n) : Finset (Vec n) := Finset.image t.cvec Finset.univ

/-- **The number of `C`-matrices of `Q` up to column permutation.** -/
noncomputable def NQ (Q : Mat n) : ℕ := {S | ∃ p, S = colset (seedOf Q p)}.ncard

/-- Two injective families with the same image differ by a permutation. -/
lemma exists_perm_of_image_eq {α : Type*} [DecidableEq α] {f g : Fin n → α} (hf : Function.Injective f)
    (hg : Function.Injective g) (h : Finset.image f Finset.univ = Finset.image g Finset.univ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a, f a = g (σ a) := by
  have hex : ∀ a, ∃ b, g b = f a := fun a => by
    have : f a ∈ Finset.image g Finset.univ := by rw [← h]; exact Finset.mem_image_of_mem _ (by simp)
    simpa using this
  choose s hs using hex
  have sinj : Function.Injective s := fun a b hab => hf (by rw [← hs, ← hs, hab])
  exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.1 sinj), fun a => (hs a).symm⟩

lemma dvec_injective {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q) (p : List (Fin n)) :
    Function.Injective (dvec Q p) := by
  intro a b h
  by_contra hne
  have := bil_dvec_cvec hQ hup p a b
  rw [h, bil_dvec_cvec hQ hup p b b, if_pos rfl, if_neg hne] at this
  exact one_ne_zero this

lemma colset_perm (t : Seed n) (σ : Equiv.Perm (Fin n)) : colset (t.perm σ) = colset t := by
  classical
  ext v
  simp only [colset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨σ a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨σ.symm a, by funext i; simp only [Seed.cvec, Seed.perm_C, Equiv.apply_symm_apply]⟩

lemma clusterSet_perm (t : CSeed n) (σ : Equiv.Perm (Fin n)) : clusterSet (t.perm σ) = clusterSet t := by
  classical
  ext v
  simp only [clusterSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨σ a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨σ.symm a, by simp [CSeed.perm]⟩

variable {m : ℕ}

/-- `|R(Q)|` is an invariant of the mutation class. -/
lemma ncard_realized_eq_of {Q : Mat (m + 1)} (hQ : IsSkew Q) (hup : UpperLabelled Q)
    (hpd : FiniteType.PosDef (cartan Q)) {X : DynkinFamily} (hX : X.Valid (m + 1))
    (hmQ : MutEquiv Q (X.quiver (m + 1))) :
    (Realized Q).ncard = (Realized (X.quiver (m + 1))).ncard := by
  have h1 := ncard_realized_le_prin hQ hup hpd
  have h2 := ncard_prin_le hQ hQ hup hpd (MEq.refl Q)
  have h3 := (ncard_clusterVar hQ hX hmQ).1
  omega

section Clusters

variable {B0 Q : Mat (m + 1)} (hB0 : IsSkew B0) (hQ : IsSkew Q) (hup : UpperLabelled Q)
  (hpd : FiniteType.PosDef (cartan Q)) {X : DynkinFamily} (hX : X.Valid (m + 1))
  (hm : MutEquiv B0 (X.quiver (m + 1))) (hmQ : MutEquiv Q (X.quiver (m + 1))) (E : MEq B0 Q)
include hB0 hQ hup hpd hX hm hmQ

/-- **A cluster variable of `B⁰` determines the `Q`-side `d`-vector.** -/
theorem dQ_eq_of_clusterVar_eq {ks ks' : List (Fin (m + 1))} {l l' : Fin (m + 1)}
    (h : (clusOf B0 ks).x l = (clusOf B0 ks').x l') : E.dQ ks l = E.dQ ks' l' := by
  classical
  set G : Vec (m + 1) → Amb (m + 1) := fun d =>
    if h : ∃ (ks : List (Fin (m + 1))) (l : Fin (m + 1)), E.dQ ks l = d then
      (clusOf B0 h.choose).x h.choose_spec.choose else 0 with hG
  have hGd : ∀ ks l, G (E.dQ ks l) = (clusOf B0 ks).x l := fun ks l => by
    have h : ∃ (ks' : List (Fin (m + 1))) (l' : Fin (m + 1)), E.dQ ks' l' = E.dQ ks l := ⟨ks, l, rfl⟩
    simp only [hG, dif_pos h]
    exact E.clusterVar_eq_of_dQ hB0 hQ hup hpd h.choose_spec.choose_spec
  have hfin : (Realized Q).Finite := realized_finite hQ hup hpd
  have himg : G '' Realized Q = {z | IsClusterVar B0 z} := by
    ext z; constructor
    · rintro ⟨d, ⟨p, a, rfl⟩, rfl⟩
      obtain ⟨ks, l, hkl⟩ := E.exists_dQ hQ hup p a
      rw [← hkl, hGd]; exact ⟨_, _, rfl⟩
    · rintro ⟨ks, l, rfl⟩; exact ⟨E.dQ ks l, ⟨_, _, rfl⟩, hGd ks l⟩
  have hcard : (G '' Realized Q).ncard = (Realized Q).ncard := by
    rw [himg, (ncard_clusterVar hB0 hX hm).1, ncard_realized_eq_of hQ hup hpd hX hmQ]
  have hinj := Set.injOn_of_ncard_image_eq hcard hfin
  exact hinj (show E.dQ ks l ∈ Realized Q from ⟨_, _, rfl⟩)
    (show E.dQ ks' l' ∈ Realized Q from ⟨_, _, rfl⟩) (by rw [hGd, hGd, h])

open Classical in
/-- The coefficient-free cluster variable is a function of the principal one. -/
lemma cf_eq_F (ks : List (Fin (m + 1))) (l : Fin (m + 1)) :
    (cfClusOf B0 ks).x l =
      iX (rho (if h : ∃ g : SZ (m + 1), iS g = (clusOf B0 ks).x l then h.choose else 0)) := by
  obtain ⟨g, hg1, hg2, -⟩ := cf_specialise hB0 ks l
  have h : ∃ g : SZ (m + 1), iS g = (clusOf B0 ks).x l := ⟨g, hg1⟩
  rw [dif_pos h, show h.choose = g from iS_injective (h.choose_spec.trans hg1.symm), hg2]

/-- **A coefficient-free cluster variable of `B⁰` determines the `Q`-side `d`-vector.** -/
theorem dQ_eq_of_cfVar_eq {ks ks' : List (Fin (m + 1))} {l l' : Fin (m + 1)}
    (h : (cfClusOf B0 ks).x l = (cfClusOf B0 ks').x l') : E.dQ ks l = E.dQ ks' l' := by
  classical
  apply dQ_eq_of_clusterVar_eq hB0 hQ hup hpd hX hm hmQ E
  set F : Amb (m + 1) → Amb (m + 1) := fun z =>
    iX (rho (if h : ∃ g : SZ (m + 1), iS g = z then h.choose else 0)) with hF
  have h2 : TwoFinite B0 := (twoFinite_of_posDef_cartan hQ hpd).of_mutEquiv (hm.trans hmQ.symm).symm
  have hfin := finite_clusterVar_of_twoFinite hB0 h2
  have himg : F '' {z | IsClusterVar B0 z} = {z | IsCFClusterVar B0 z} := by
    ext z; constructor
    · rintro ⟨w, ⟨ks, l, rfl⟩, rfl⟩; exact ⟨ks, l, (cf_eq_F hB0 hQ hup hpd hX hm hmQ ks l).symm⟩
    · rintro ⟨ks, l, rfl⟩; exact ⟨_, ⟨ks, l, rfl⟩, (cf_eq_F hB0 hQ hup hpd hX hm hmQ ks l).symm⟩
  have hcard : (F '' {z | IsClusterVar B0 z}).ncard = {z | IsClusterVar B0 z}.ncard := by
    rw [himg, (ncard_clusterVar hB0 hX hm).1, (ncard_clusterVar hB0 hX hm).2]
  have hinj := Set.injOn_of_ncard_image_eq hcard hfin
  exact hinj (show (clusOf B0 ks).x l ∈ {z | IsClusterVar B0 z} from ⟨_, _, rfl⟩)
    (show (clusOf B0 ks').x l' ∈ {z | IsClusterVar B0 z} from ⟨_, _, rfl⟩)
    (by simp only [hF]; rw [← cf_eq_F hB0 hQ hup hpd hX hm hmQ, ← cf_eq_F hB0 hQ hup hpd hX hm hmQ, h])

/-- Pairs whose `d`-vectors match position by position come from relabelled seeds. -/
lemma seed_perm_of_dQ {ks ks' : List (Fin (m + 1))}
    (h : ∀ l, ∃ l', E.dQ ks l = E.dQ ks' l') :
    ∃ σ, seedOf Q (E.qpath ks) = (seedOf Q (E.qpath ks')).perm σ := by
  classical
  have himg : Finset.image (dvec Q (E.qpath ks)) Finset.univ =
      Finset.image (dvec Q (E.qpath ks')) Finset.univ := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hv ⊢
      obtain ⟨a, rfl⟩ := hv
      obtain ⟨l', hl'⟩ := h (E.π0.symm a)
      simp only [MEq.dQ, Equiv.apply_symm_apply] at hl'
      exact ⟨_, hl'.symm⟩
    · rw [Finset.card_image_of_injective _ (dvec_injective hQ hup _),
        Finset.card_image_of_injective _ (dvec_injective hQ hup _)]
  obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq (dvec_injective hQ hup _) (dvec_injective hQ hup _) himg
  exact ⟨σ, seed_eq_perm_of_dvec hQ hup hσ⟩

/-- Relabelled `Q`-seeds give relabelled joint states, hence relabelled `B⁰`-seeds. -/
lemma clusOf_perm_of_seed {ks ks' : List (Fin (m + 1))} {σ : Equiv.Perm (Fin (m + 1))}
    (h : seedOf Q (E.qpath ks) = (seedOf Q (E.qpath ks')).perm σ) :
    ∃ ρ, clusOf B0 ks = (clusOf B0 ks').perm ρ := by
  have hsnd : (E.jstate ks).2 = ((E.jstate ks').2).perm (E.π0.symm * σ * E.π0) := by
    rw [MEq.jstate_snd, MEq.jstate_snd, h, Seed.perm_perm, Seed.perm_perm]
    congr 1; ext a; simp [Equiv.Perm.mul_apply]
  have hj := E.jstate_eq_of_snd hB0 hQ hup hpd hsnd
  refine ⟨E.π0.symm * σ * E.π0, ?_⟩
  have := congrArg Prod.fst hj
  simpa only [jact, MEq.jstate_fst] using this

end Clusters

lemma ncard_range_eq {ι α β : Type*} (f : ι → α) (g : ι → β) (h : ∀ i j, f i = f j ↔ g i = g j) :
    (Set.range f).ncard = (Set.range g).ncard := by
  classical
  refine Set.ncard_congr (fun a ha => g (Classical.choose ha)) (fun a ha => ⟨_, rfl⟩) ?_ ?_
  · intro a b ha hb he
    rw [← Classical.choose_spec ha, ← Classical.choose_spec hb]; exact (h _ _).2 he
  · rintro b ⟨i, rfl⟩
    have hi : f i ∈ Set.range f := ⟨i, rfl⟩
    exact ⟨f i, hi, (h _ _).1 (Classical.choose_spec hi)⟩

/-- **The number of clusters** (principal and coefficient-free) of `B⁰` is the number `NQ Q` of
`C`-matrices of any acyclic positive definite seed `Q` of the mutation class, up to column permutation. -/
theorem ncard_clusters {B0 Q : Mat (m + 1)} (hB0 : IsSkew B0) (hQ : IsSkew Q) (hup : UpperLabelled Q)
    (hpd : FiniteType.PosDef (cartan Q)) {X : DynkinFamily} (hX : X.Valid (m + 1))
    (hm : MutEquiv B0 (X.quiver (m + 1))) (hmQ : MutEquiv Q (X.quiver (m + 1))) :
    (Clusters B0).ncard = NQ Q ∧ (CFClusters B0).ncard = NQ Q := by
  classical
  obtain ⟨E⟩ := nonempty_meq (hm.trans hmQ.symm)
  have hNQ : {S | ∃ p, S = colset (seedOf Q p)} = Set.range fun ks => colset (seedOf Q (E.qpath ks)) := by
    ext S; constructor
    · rintro ⟨p, rfl⟩; exact ⟨(E.pfx.reverse ++ p).map E.π0.symm, by simp only; rw [E.qpath_of]⟩
    · rintro ⟨ks, rfl⟩; exact ⟨_, rfl⟩
  have hCl : Clusters B0 = Set.range fun ks => clusterSet (clusOf B0 ks) := by
    ext S; exact ⟨fun ⟨ks, h⟩ => ⟨ks, h.symm⟩, fun ⟨ks, h⟩ => ⟨ks, h.symm⟩⟩
  have hCF : CFClusters B0 = Set.range fun ks => clusterSet (cfClusOf B0 ks) := by
    ext S; exact ⟨fun ⟨ks, h⟩ => ⟨ks, h.symm⟩, fun ⟨ks, h⟩ => ⟨ks, h.symm⟩⟩
  -- equal `colset`s give relabelled seeds
  have hcol : ∀ ks ks', colset (seedOf Q (E.qpath ks)) = colset (seedOf Q (E.qpath ks')) →
      ∃ ρ, clusOf B0 ks = (clusOf B0 ks').perm ρ := by
    intro ks ks' he
    obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq (cvec_injective hQ hup _) (cvec_injective hQ hup _) he
    exact clusOf_perm_of_seed hB0 hQ hup hpd hX hm hmQ E (seed_eq_perm_of_C hQ hup fun i j => by
      have := congrFun (hσ j) i; simpa [Seed.cvec] using this)
  -- matching `d`-vectors give equal `colset`s
  have hdq : ∀ ks ks', (∀ l, ∃ l', E.dQ ks l = E.dQ ks' l') →
      colset (seedOf Q (E.qpath ks)) = colset (seedOf Q (E.qpath ks')) := by
    intro ks ks' h
    obtain ⟨σ, hσ⟩ := seed_perm_of_dQ hB0 hQ hup hpd hX hm hmQ E h
    rw [hσ, colset_perm]
  have hmem : ∀ (t t' : CSeed (m + 1)), clusterSet t = clusterSet t' → ∀ l, ∃ l', t.x l = t'.x l' := by
    intro t t' he l
    have : t.x l ∈ clusterSet t' := by rw [← he]; exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
    simpa [clusterSet, eq_comm] using this
  refine ⟨?_, ?_⟩
  · rw [hCl, NQ, hNQ]
    apply ncard_range_eq
    intro ks ks'
    constructor
    · intro he
      exact hdq ks ks' fun l => (hmem _ _ he l).imp fun l' h =>
        dQ_eq_of_clusterVar_eq hB0 hQ hup hpd hX hm hmQ E h
    · intro he
      obtain ⟨ρ, hρ⟩ := hcol ks ks' he
      simp only [hρ, clusterSet_perm]
  · rw [hCF, NQ, hNQ]
    apply ncard_range_eq
    intro ks ks'
    constructor
    · intro he
      exact hdq ks ks' fun l => (hmem _ _ he l).imp fun l' h =>
        dQ_eq_of_cfVar_eq hB0 hQ hup hpd hX hm hmQ E h
    · intro he
      obtain ⟨ρ, hρ⟩ := hcol ks ks' he
      ext z
      simp only [clusterSet, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨l, rfl⟩
        refine ⟨ρ l, ?_⟩
        rw [cf_eq_F hB0 hQ hup hpd hX hm hmQ, cf_eq_F hB0 hQ hup hpd hX hm hmQ, hρ]; rfl
      · rintro ⟨l, rfl⟩
        refine ⟨ρ.symm l, ?_⟩
        rw [cf_eq_F hB0 hQ hup hpd hX hm hmQ, cf_eq_F hB0 hQ hup hpd hX hm hmQ, hρ]
        simp [CSeed.perm]

/-- `NQ` is an invariant of the mutation class (for acyclic positive definite seeds). -/
theorem NQ_eq {Q Q' : Mat (m + 1)} (hQ : IsSkew Q) (hup : UpperLabelled Q) (hpd : FiniteType.PosDef (cartan Q))
    (hQ' : IsSkew Q') (hup' : UpperLabelled Q') (hpd' : FiniteType.PosDef (cartan Q'))
    {X : DynkinFamily} (hX : X.Valid (m + 1)) (hmQ : MutEquiv Q (X.quiver (m + 1)))
    (hmQ' : MutEquiv Q' (X.quiver (m + 1))) : NQ Q = NQ Q' := by
  rw [← (ncard_clusters hQ hQ hup hpd hX hmQ hmQ).1, (ncard_clusters hQ hQ' hup' hpd' hX hmQ hmQ').1]

end QuiverMutation.FZCount

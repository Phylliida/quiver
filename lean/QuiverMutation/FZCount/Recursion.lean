import QuiverMutation.FZCount.ClusterCount

/-!
# FZCOUNT, the cluster recursion `n · N(Q) = Σ_i rr_i · N(Q ∖ i)` (YGA Prop. 3.7, `k = n`)

`Q : Mat (m+1)` skew-symmetric, upper labelled, positive definite; `N = NQ`. Seeds up to relabelling are
encoded by their sets of `d`-vectors `dset p` (`NQ_eq_ncard_dset`). Double counting the pairs
`(seed, d-vector of a position)` (`sum_ncard_K`):

* each seed has `n` distinct `d`-vectors;
* the seeds containing `d` form `K d`; `|K (τ_D d)| = |K d|` (`ncard_K_tauD`, re-rooting by a source round);
* `|K [P_i]| = N(Q ∖ i)` (`ncard_K_projClass`): the seeds containing the initial variable `x_i` are those reached
  from the initial seed avoiding `i` (star theorem), and they correspond to the seeds of `Q ∖ i` by
  restriction (`star_res_inj` for injectivity);
* the segments `{τ_D^k [P_i] : k < rr_i}` partition the realized `d`-vectors (`Dset.lean`).

**`recursion`**: `(m+1) · NQ Q = Σ_i rr Q i · NQ (Qdel Q i)`.
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType

variable {m : ℕ} {Q : Mat (m + 1)}

/-- The `d`-vectors of a seed, as a set. -/
noncomputable def dset (Q : Mat (m + 1)) (p : List (Fin (m + 1))) : Finset (Vec (m + 1)) :=
  Finset.image (dvec Q p) Finset.univ

/-- The seeds containing the `d`-vector `d`. -/
def Kd (Q : Mat (m + 1)) (d : Vec (m + 1)) : Set (Finset (Vec (m + 1))) :=
  {D | D ∈ Set.range (dset Q) ∧ d ∈ D}

lemma extend_perm (l : Fin (m + 1)) (π : Equiv.Perm (Fin (m + 1))) (hπ : π l = l) :
    ∃ π' : Equiv.Perm (Fin m), ∀ c, π (l.succAbove c) = l.succAbove (π' c) := by
  have hne : ∀ c, π (l.succAbove c) ≠ l := fun c h =>
    Fin.succAbove_ne l c (π.injective (h.trans hπ.symm))
  choose f hf using fun c => Fin.exists_succAbove_eq (hne c)
  have finj : Function.Injective f := fun a b h => by
    have := congrArg l.succAbove h; rw [hf, hf] at this
    exact Fin.succAbove_right_injective (π.injective this)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj), fun c => (hf c).symm⟩

lemma resSeed_perm (i l : Fin (m + 1)) (t : Seed (m + 1)) {π : Equiv.Perm (Fin (m + 1))}
    {π' : Equiv.Perm (Fin m)} (hπ' : ∀ c, π (l.succAbove c) = l.succAbove (π' c)) :
    resSeed i l (t.perm π) = (resSeed i l t).perm π' := by
  refine Seed.ext' ?_ ?_
  · ext a b; simp [resSeed, relabel, hπ']
  · funext r c; simp [resSeed, Seed.perm_C, hπ']

lemma resSeed_init (i : Fin (m + 1)) : resSeed i i (seedOf Q []) = seedOf (Qdel Q i) [] := by
  refine Seed.ext' rfl ?_
  funext r c; simp [resSeed, Matrix.one_apply, Fin.succAbove_right_inj]

lemma resSeed_lift (i : Fin (m + 1)) (L : List (Fin m)) :
    resSeed i i (seedOf Q (L.map i.succAbove)) = seedOf (Qdel Q i) L := by
  show resSeed i i ((L.map i.succAbove).foldl (fun t k => t.mutate k) (seedOf Q [])) = _
  rw [resSeed_foldl, resSeed_init]; rfl

lemma list_avoid {i : Fin (m + 1)} : ∀ (L : List (Fin (m + 1))), (∀ x ∈ L, x ≠ i) →
    ∃ L' : List (Fin m), L = L'.map i.succAbove
  | [], _ => ⟨[], rfl⟩
  | x :: L, h => by
    obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq (h x (by simp))
    obtain ⟨L', hL'⟩ := list_avoid L fun y hy => h y (by simp [hy])
    exact ⟨c :: L', by simp [hc, hL']⟩

lemma colset_eq_iff' {n : ℕ} {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q) (p p' : List (Fin n)) :
    colset (seedOf Q p) = colset (seedOf Q p') → ∃ σ, seedOf Q p = (seedOf Q p').perm σ := by
  classical
  intro h
  obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq (cvec_injective hQ hup p) (cvec_injective hQ hup p') h
  exact ⟨σ, seed_eq_perm_of_C hQ hup fun i j => by have := congrFun (hσ j) i; simpa [Seed.cvec] using this⟩

variable (hQ : IsSkew Q) (hup : UpperLabelled Q)
include hQ hup

lemma dset_card (p : List (Fin (m + 1))) : (dset Q p).card = m + 1 := by
  rw [dset, Finset.card_image_of_injective _ (dvec_injective hQ hup p)]; simp

lemma dset_eq_iff (p p' : List (Fin (m + 1))) :
    dset Q p = dset Q p' ↔ ∃ σ, seedOf Q p = (seedOf Q p').perm σ := by
  classical
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq (dvec_injective hQ hup p) (dvec_injective hQ hup p') h
    exact ⟨σ, seed_eq_perm_of_dvec hQ hup hσ⟩
  · rintro ⟨σ, hσ⟩
    ext v
    simp only [dset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨σ a, (dvec_of_seed_eq_perm hQ hup hσ a).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨σ.symm a, by rw [dvec_of_seed_eq_perm hQ hup hσ, σ.apply_symm_apply]⟩

lemma colset_eq_iff (p p' : List (Fin (m + 1))) :
    colset (seedOf Q p) = colset (seedOf Q p') ↔ ∃ σ, seedOf Q p = (seedOf Q p').perm σ := by
  classical
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := exists_perm_of_image_eq (cvec_injective hQ hup p) (cvec_injective hQ hup p') h
    exact ⟨σ, seed_eq_perm_of_C hQ hup fun i j => by have := congrFun (hσ j) i; simpa [Seed.cvec] using this⟩
  · rintro ⟨σ, hσ⟩; rw [hσ, colset_perm]

/-- `NQ` counts the `d`-sets. -/
theorem NQ_eq_ncard_dset : NQ Q = (Set.range (dset Q)).ncard := by
  have e : {S | ∃ p, S = colset (seedOf Q p)} = Set.range fun p => colset (seedOf Q p) := by
    ext S; exact ⟨fun ⟨p, h⟩ => ⟨p, h.symm⟩, fun ⟨p, h⟩ => ⟨p, h.symm⟩⟩
  rw [NQ, e]
  exact ncard_range_eq _ _ fun p p' => by rw [colset_eq_iff hQ hup, dset_eq_iff hQ hup]

lemma dset_srcRound (p : List (Fin (m + 1))) :
    dset Q (srcRound (m + 1) ++ p) = (dset Q p).image (tauD Q) := by
  classical
  ext v; simp [dset, dvec_srcRound_append hQ hup]

lemma dset_revRound (p : List (Fin (m + 1))) :
    dset Q ((srcRound (m + 1)).reverse ++ p) = (dset Q p).image (tauInvD Q) := by
  classical
  ext v; simp [dset, dvec_revRound_append hQ hup]

lemma dset_sub (p : List (Fin (m + 1))) : ∀ d ∈ dset Q p, d ∈ Realized Q := by
  intro d hd; simp only [dset, Finset.mem_image] at hd; obtain ⟨a, -, rfl⟩ := hd; exact ⟨p, a, rfl⟩

/-- `|K (τ_D d)| = |K d|`. -/
theorem ncard_K_tauD {d : Vec (m + 1)} (hd : d ∈ Realized Q) : (Kd Q (tauD Q d)).ncard = (Kd Q d).ncard := by
  classical
  have himg : ∀ (D : Finset (Vec (m + 1))), (∀ x ∈ D, x ∈ Realized Q) → (D.image (tauD Q)).image (tauInvD Q) = D := by
    intro D hD; rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := D)]
    exact Finset.image_congr fun x hx => tauInvD_tauD_of_mem hQ hup (hD x hx)
  have hinj : Set.InjOn (fun D => D.image (tauD Q)) (Kd Q d) := by
    intro D hD D' hD' hDD
    obtain ⟨⟨p, rfl⟩, -⟩ := hD
    obtain ⟨⟨p', rfl⟩, -⟩ := hD'
    have e : (dset Q p).image (tauD Q) = (dset Q p').image (tauD Q) := hDD
    rw [← himg _ (dset_sub hQ hup p), e, himg _ (dset_sub hQ hup p')]
  have himage : (fun D => D.image (tauD Q)) '' Kd Q d = Kd Q (tauD Q d) := by
    ext E; constructor
    · rintro ⟨D, ⟨⟨p, rfl⟩, hdD⟩, rfl⟩
      exact ⟨⟨srcRound (m + 1) ++ p, dset_srcRound hQ hup p⟩, Finset.mem_image_of_mem _ hdD⟩
    · rintro ⟨⟨p, rfl⟩, hE⟩
      refine ⟨dset Q ((srcRound (m + 1)).reverse ++ p), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
      · rw [dset_revRound hQ hup, ← tauInvD_tauD_of_mem hQ hup hd]; exact Finset.mem_image_of_mem _ hE
      · show (dset Q ((srcRound (m + 1)).reverse ++ p)).image (tauD Q) = dset Q p
        rw [dset_revRound hQ hup, Finset.image_image]
        conv_rhs => rw [← Finset.image_id (s := dset Q p)]
        exact Finset.image_congr fun x hx => tauD_tauInvD_of_mem hQ hup (dset_sub hQ hup p x hx)
  rw [← himage, Set.ncard_image_of_injOn hinj]

lemma ncard_K_iter (i : Fin (m + 1)) (k : ℕ) :
    (Kd Q ((tauD Q)^[k] (projClass Q i))).ncard = (Kd Q (projClass Q i)).ncard := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ncard_K_tauD hQ hup (tauD_iter_mem hQ hup (projClass_mem hQ hup i) k), ih]

variable (hpd : FiniteType.PosDef (cartan Q))
include hpd

/-- Restriction to `Q ∖ i` is injective on the star of `x_i`. -/
theorem star_res_inj (i : Fin (m + 1)) (L1 L2 : List (Fin m)) (σ' : Equiv.Perm (Fin m))
    (h : seedOf (Qdel Q i) L1 = (seedOf (Qdel Q i) L2).perm σ') :
    dset Q (L1.map i.succAbove) = dset Q (L2.map i.succAbove) := by
  set q := L2.reverse.map σ'.symm with hq
  set w1 := q.map i.succAbove with hw1
  set P1 := L1.map i.succAbove
  have hres : resSeed i i (seedOf Q (P1 ++ w1)) = (seedOf (Qdel Q i) []).perm σ' := by
    rw [seedOf_append', hw1, resSeed_foldl, resSeed_lift, h, foldl_mutate_perm, hq, List.map_map]
    have e : (σ' ∘ σ'.symm) = id := by funext a; simp
    rw [e, List.map_id, ← seedOf_append', ← seedOf_append_reverse_append (Qdel Q i) L2 [], List.append_nil]
  have havoid : ∀ x ∈ P1 ++ w1, x ≠ i := by
    intro x hx
    rcases List.mem_append.1 hx with h | h <;>
    · rw [List.mem_map] at h; obtain ⟨a, -, rfl⟩ := h; exact Fin.succAbove_ne i a
  have hd : dvec Q (P1 ++ w1) i = projClass Q i := by
    rw [← List.nil_append (P1 ++ w1), dvec_append_avoid hQ hup [] _ havoid, dvec_nil hQ hup]
  obtain ⟨π, hπ, hπi⟩ := seed_eq_init_of_res hQ hup hpd (P1 ++ w1) i i σ' hd hres
  obtain ⟨π', hπ'⟩ := extend_perm i π hπi
  -- `π` restricts to `σ'`
  have hres' : resSeed i i (seedOf Q (P1 ++ w1)) = (seedOf (Qdel Q i) []).perm π' := by
    rw [hπ, resSeed_perm i i _ hπ', resSeed_init]
  have hσπ : ∀ c, σ' c = π' c := by
    intro c
    have := congrArg (fun t : Seed m => t.C (σ' c) c) (hres.symm.trans hres')
    simp only [Seed.perm_C, seedOf_nil, Matrix.one_apply, if_pos rfl] at this
    by_contra hne; rw [if_neg hne] at this; exact one_ne_zero this
  -- go back along `w1`
  have hmap : w1.reverse.map π = L2.map i.succAbove := by
    rw [hw1, hq, ← List.map_reverse, ← List.map_reverse, List.reverse_reverse, List.map_map, List.map_map]
    congr 1; funext c
    simp only [Function.comp_apply]
    rw [hπ', ← hσπ, Equiv.apply_symm_apply]
  have hback : seedOf Q P1 = (seedOf Q (L2.map i.succAbove)).perm π := by
    have e1 : seedOf Q (P1 ++ w1 ++ w1.reverse) = seedOf Q P1 := by
      rw [List.append_assoc, seedOf_append', foldl_mutate_append_reverse]
    rw [← e1, seedOf_append', hπ, foldl_mutate_perm, hmap]
    rfl
  exact (dset_eq_iff hQ hup _ _).2 ⟨π, hback⟩

/-- **`|K [P_i]| = N(Q ∖ i)`.** -/
theorem ncard_K_projClass (i : Fin (m + 1)) : (Kd Q (projClass Q i)).ncard = NQ (Qdel Q i) := by
  classical
  have hK : Kd Q (projClass Q i) = Set.range fun L : List (Fin m) => dset Q (L.map i.succAbove) := by
    ext D; constructor
    · rintro ⟨⟨p, rfl⟩, hP⟩
      simp only [dset, Finset.mem_image, Finset.mem_univ, true_and] at hP
      obtain ⟨l, hl⟩ := hP
      obtain ⟨w, hw, π, hπ, hπl⟩ := star_projClass hQ hup hpd p l i hl
      have hback : seedOf Q p = (seedOf Q (w.reverse.map π)).perm π := by
        have e1 : seedOf Q (p ++ w ++ w.reverse) = seedOf Q p := by
          rw [List.append_assoc, seedOf_append', foldl_mutate_append_reverse]
        rw [← e1, seedOf_append', hπ, foldl_mutate_perm]; rfl
      obtain ⟨L, hL⟩ := list_avoid (i := i) (w.reverse.map π) (by
        intro x hx
        rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
        rw [List.mem_reverse] at hy
        intro h; rw [← hπl] at h; exact hw y hy (π.injective h))
      exact ⟨L, ((dset_eq_iff hQ hup _ _).2 ⟨π, by rw [hback, hL]⟩).symm⟩
    · rintro ⟨L, rfl⟩
      refine ⟨⟨_, rfl⟩, ?_⟩
      simp only [dset, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨i, ?_⟩
      have havoid : ∀ x ∈ L.map i.succAbove, x ≠ i := by
        intro x hx; rw [List.mem_map] at hx; obtain ⟨a, -, rfl⟩ := hx; exact Fin.succAbove_ne i a
      rw [← List.nil_append (L.map i.succAbove), dvec_append_avoid hQ hup [] _ havoid, dvec_nil hQ hup]
  have hQd := Qdel_isSkew hQ i
  have hud := Qdel_upper hup i
  have hNQ : NQ (Qdel Q i) = (Set.range fun L : List (Fin m) => colset (seedOf (Qdel Q i) L)).ncard := by
    rw [NQ]; congr 1; ext S; exact ⟨fun ⟨p, h⟩ => ⟨p, h.symm⟩, fun ⟨p, h⟩ => ⟨p, h.symm⟩⟩
  rw [hK, hNQ]
  apply ncard_range_eq
  intro L1 L2
  constructor
  · intro he
    obtain ⟨σ, hσ⟩ := (dset_eq_iff hQ hup _ _).1 he
    have hσi : σ i = i := by
      have h1 := dvec_of_seed_eq_perm hQ hup hσ i
      have havoid : ∀ (L : List (Fin m)), ∀ x ∈ L.map i.succAbove, x ≠ i := by
        intro L x hx; rw [List.mem_map] at hx; obtain ⟨a, -, rfl⟩ := hx; exact Fin.succAbove_ne i a
      have hP : ∀ L : List (Fin m), dvec Q (L.map i.succAbove) i = projClass Q i := fun L => by
        rw [← List.nil_append (L.map i.succAbove), dvec_append_avoid hQ hup [] _ (havoid L), dvec_nil hQ hup]
      rw [hP, ← hP L2] at h1
      exact (dvec_injective hQ hup _ h1).symm
    obtain ⟨σ', hσ'⟩ := extend_perm i σ hσi
    have := congrArg (resSeed i i) hσ
    rw [resSeed_perm i i _ hσ', resSeed_lift, resSeed_lift] at this
    rw [this, colset_perm]
  · intro he
    obtain ⟨σ', hσ'⟩ := colset_eq_iff' hQd hud _ _ he
    exact star_res_inj hQ hup hpd i L1 L2 σ' hσ'

/-- **The cluster recursion** ([YGA, Prop. 3.7] for the number of clusters): with `rr Q i` the length of the
`τ`-segment of `[P_i]`, `(m+1) · N(Q) = Σ_i rr Q i · N(Q ∖ i)`. -/
theorem recursion : (m + 1) * NQ Q = ∑ i, rr Q i * NQ (Qdel Q i) := by
  classical
  have hRfin : (Realized Q).Finite := realized_finite hQ hup hpd
  set R := hRfin.toFinset with hR
  have hTfin : (Set.range (dset Q)).Finite := by
    refine (R.powerset.finite_toSet).subset ?_
    rintro D ⟨p, rfl⟩
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro d hd; rw [hR, Set.Finite.mem_toFinset]; exact dset_sub hQ hup p d hd
  set T := hTfin.toFinset with hT
  have hTR : ∀ D ∈ T, D ⊆ R := by
    intro D hD d hd
    rw [hT, Set.Finite.mem_toFinset] at hD; obtain ⟨p, rfl⟩ := hD
    rw [hR, Set.Finite.mem_toFinset]; exact dset_sub hQ hup p d hd
  have hTc : ∀ D ∈ T, D.card = m + 1 := by
    intro D hD; rw [hT, Set.Finite.mem_toFinset] at hD; obtain ⟨p, rfl⟩ := hD; exact dset_card hQ hup p
  have hNQ : NQ Q = T.card := by
    rw [NQ_eq_ncard_dset hQ hup, Set.ncard_eq_toFinset_card _ hTfin]
  have hK : ∀ d, (Kd Q d).ncard = (T.filter (fun D => d ∈ D)).card := by
    intro d
    rw [← Set.ncard_coe_finset]; congr 1; ext D
    simp only [Kd, Finset.coe_filter, hT, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  -- double counting
  have hdc : ∑ D ∈ T, D.card = ∑ d ∈ R, (T.filter (fun D => d ∈ D)).card := by
    have e1 : ∀ D ∈ T, D.card = ∑ d ∈ R, if d ∈ D then 1 else 0 := by
      intro D hD
      rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hTR D hD)]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  have hseg : ∑ d ∈ R, (Kd Q d).ncard = ∑ i, rr Q i * NQ (Qdel Q i) := by
    have hRimg : R = Finset.univ.image (segMap Q) := by
      ext d
      rw [hR, Set.Finite.mem_toFinset, Finset.mem_image]
      rw [← range_segMap hQ hup hpd]
      simp
    rw [hRimg, Finset.sum_image fun x _ y _ h => segMap_injective hQ hup hpd h, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [segMap]
    rw [Finset.sum_congr rfl fun k _ => by rw [ncard_K_iter hQ hup i k, ncard_K_projClass hQ hup hpd i]]
    simp
  rw [hNQ, ← hseg, Finset.sum_congr rfl fun d _ => hK d, ← hdc, Finset.sum_congr rfl hTc,
    Finset.sum_const, smul_eq_mul, mul_comm]

end QuiverMutation.FZCount

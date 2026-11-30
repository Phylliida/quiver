import QuiverMutation.UserImpl.SearchFin

/-!
# Halting with the search rule (SEARCH-RULE-BLUEPRINT C5, C6) and the end-to-end statements

* `cand_dies` (C5): on an infinite run no candidate stays compatible with every visited family (its coordinates
  `S Γ t` would be bounded integral vectors, so only finitely many families would occur, against the strict decrease
  of the total height).
* `sRunsTo_halts` (C6, **Theorem C**): on every input in the program's domain the loop with the search rule (and any
  extra rule `R`) returns. The survivors after time `0` form a finite set (`cand0_finite`), each of them dies at a
  finite time, and the surviving sets decrease, so some surviving set is empty and the rule fires.
* `adjS_halts`, `adjS_correct`, `adjS_false_of_cyclic`, `adjS_correct_best`: the program with the search rule halts on
  every input in the domain, its `True` answers are correct, on mutation-cyclic inputs it answers `False`, and at the
  best class it answers `True` and never `False`.
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

/-- **C5: each candidate dies on an infinite run.** -/
theorem cand_dies {U : Mat n} {ψ : Fin n → ℝ} {Γ : ℕ → Fin n → Vec n}
    (hrun : ∀ t, ∃ ab, adjStep U ψ (Γ t) = some (ab, Γ (t + 1))) (hvis : ∀ t, Visited U ψ (Γ t))
    {N S : Mat n} (h : IsCand U ψ N S) (hok : ∀ t, CandOK S (Γ t)) : False := by
  set H := ∑ j, |ψ j|
  set d := ψ ᵥ* toReal S⁻¹
  have hH : ∀ t k, ev ψ (Γ t k) ≤ H := fun t k => by
    obtain ⟨-, j, hj⟩ := (hvis t).heightInv k
    exact hj.trans (Finset.single_le_sum (f := fun j => |ψ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j))
  have hbox : ∀ t, (fun k => S *ᵥ Γ t k) ∈ {F : Fin n → Vec n | ∀ k i, 0 ≤ F k i ∧ (F k i : ℝ) ≤ H / d i} :=
    fun t k i => ⟨hok t k i, by
      rw [le_div_iff₀ (h.2.2.2.2 i), mul_comm]
      exact (cand_coord_le h (hok t k) i).trans (hH t k)⟩
  have hfin : (Set.range Γ).Finite := by
    refine ((fambox_finite fun k i => H / d i).image fun F => fun k => S⁻¹ *ᵥ F k).subset ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨_, hbox t, ?_⟩
    funext k
    simp only
    rw [mulVec_mulVec, nonsing_inv_mul S h.2.2.1, one_mulVec]
  have hinj : Function.Injective Γ := by
    intro t t' he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := run_totalHeight_lt hrun hlt; rw [he] at this; exact lt_irrefl _ this
    · have := run_totalHeight_lt hrun hlt; rw [he] at this; exact lt_irrefl _ this
  exact Set.infinite_range_of_injective hinj hfin

section Loop

variable {U : Mat n} {ψ : Fin n → ℝ} {mmax : ℕ} {R : (Fin n → Vec n) → Prop}

lemma loopBodyS_run {C C' : Fin n → Vec n} {K K' : Set (Mat n × Mat n)}
    (h : loopBodyS U ψ mmax R (.run C K) = .run C' K') :
    (K ∩ candOKSet C).Nonempty ∧ (∃ ab, adjStep U ψ C = some (ab, C')) ∧ K' = K ∩ candOKSet C := by
  classical
  simp only [loopBodyS] at h
  split_ifs at h with h1 h2
  cases hs : adjStep U ψ C with
  | none => rw [hs] at h; cases h
  | some r =>
    rw [hs] at h
    simp only [SState.run.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Set.nonempty_iff_ne_empty.2 h1, ⟨r.1, rfl⟩, rfl⟩

end Loop

/-- **Theorem C: the loop with the search rule halts** on every input in the program's domain, with any extra
rule `R` and any window. -/
theorem sRunsTo_halts {U : Mat n} (hU : IsUnitri U) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm) (hchk : EigenCheck U lp lm vp vm) {s : ℝ} (hs : 0 < s) {ψ : Fin n → ℝ}
    (hψ : ψ = beaconOfR U s vp vm) (mmax : ℕ) (R : (Fin n → Vec n) → Prop) : ∃ b, SRunsTo U ψ mmax R b := by
  classical
  by_contra hno
  push Not at hno
  have hall : ∀ k, ∃ C K, (loopBodyS U ψ mmax R)^[k] (sStart U ψ) = .run C K := by
    intro k
    cases h : (loopBodyS U ψ mmax R)^[k] (sStart U ψ) with
    | run C K => exact ⟨C, K, rfl⟩
    | done b => exact absurd ⟨k, h⟩ (hno b)
  choose Γ K hΓK using hall
  have h0 : Γ 0 = initFamily ψ ∧ K 0 = candSet U ψ := by
    have := hΓK 0; simp only [Function.iterate_zero, id, sStart, SState.run.injEq] at this
    exact ⟨this.1.symm, this.2.symm⟩
  have hstep : ∀ k, (K k ∩ candOKSet (Γ k)).Nonempty ∧ (∃ ab, adjStep U ψ (Γ k) = some (ab, Γ (k + 1))) ∧
      K (k + 1) = K k ∩ candOKSet (Γ k) := fun k => by
    have := hΓK (k + 1)
    rw [Function.iterate_succ_apply', hΓK k] at this
    exact loopBodyS_run this
  have hrun : ∀ t, ∃ ab, adjStep U ψ (Γ t) = some (ab, Γ (t + 1)) := fun t => (hstep t).2.1
  have hvis : ∀ t, Visited U ψ (Γ t) := fun t => sIter_run_visited t (Γ t) (K t) (hΓK t)
  have hanti : Antitone K := antitone_nat_of_succ_le fun k => by
    rw [(hstep k).2.2]; exact Set.inter_subset_left
  -- a candidate in every surviving set is compatible with every visited family
  have hforever : ∀ p, (∀ t, p ∈ K t) → False := by
    intro p hp
    have hc : IsCand U ψ p.1 p.2 := by have := hp 0; rw [h0.2] at this; exact this
    refine cand_dies hrun hvis hc fun t => ?_
    have := hp (t + 1); rw [(hstep t).2.2] at this; exact this.2
  -- the survivors after time `0` are finitely many
  have hK1 : (K 1).Finite := by
    refine (cand0_finite hU he hchk hs hψ).subset fun p hp => ?_
    rw [(hstep 0).2.2, h0.2, h0.1] at hp
    exact hp
  set f : Mat n × Mat n → ℕ := fun p => if hp : ∃ t, p ∉ K t then Nat.find hp else 0
  obtain ⟨B, hB⟩ := (hK1.image f).bddAbove
  obtain ⟨p, hp⟩ := (hstep (B + 1)).1
  have hp1 : p ∈ K 1 := hanti (by omega) hp.1
  have hex : ∃ t, p ∉ K t := by by_contra hc; push Not at hc; exact hforever p hc
  have hfp : f p ≤ B := hB ⟨p, hp1, rfl⟩
  have hdead : p ∉ K (f p) := by simp only [f, dif_pos hex]; exact Nat.find_spec hex
  exact hdead (hanti (by omega) hp.1)

/-! ### End to end -/

/-- **The program with the search rule halts** on every input in the program's domain (any extra rule `R`). -/
theorem adjS_halts {U : Mat n} (hU : IsUnitri U) {s : ℝ} (hs : 0 < s) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm) (ep : IsEchelon vp) (em : IsEchelon vm) (hchk : EigenCheck U lp lm vp vm)
    (hw : AdjWindowReturns s lp vp vm) (R : (Fin n → ℝ) → (Fin n → Vec n) → Prop) :
    ∃ b, AdjSRunsWith U s R b := by
  obtain ⟨b, hb⟩ := sRunsTo_halts hU he hchk hs rfl (adjWindow s lp vp vm) (R (beaconOfR U s vp vm))
  exact ⟨b, hs, lp, lm, vp, vm, he, ep, em, hchk, hw, hb⟩

/-- **The program with the search rule halts and its `True` answers are correct.** -/
theorem adjS_correct {U : Mat n} (hU : IsUnitri U) {s : ℝ} (hs : 0 < s) {lp lm : ℝ} {vp vm : Fin n → ℝ}
    (he : EigenOK U lp lm vp vm) (ep : IsEchelon vp) (em : IsEchelon vm) (hchk : EigenCheck U lp lm vp vm)
    (hw : AdjWindowReturns s lp vp vm) (R : (Fin n → ℝ) → (Fin n → Vec n) → Prop) :
    (∃ b, AdjSRunsWith U s R b) ∧ (AdjSRunsWith U s R true → MutationAcyclic (Uᵀ - U)) :=
  ⟨adjS_halts hU hs he ep em hchk hw R, adjSRunsWith_yes hU⟩

/-- **On a mutation-cyclic input the program with the search rule answers `False`** (and never `True`). -/
theorem adjS_false_of_cyclic {U : Mat n} (hU : IsUnitri U) {s : ℝ} (hs : 0 < s) {lp lm : ℝ}
    {vp vm : Fin n → ℝ} (he : EigenOK U lp lm vp vm) (ep : IsEchelon vp) (em : IsEchelon vm)
    (hchk : EigenCheck U lp lm vp vm) (hw : AdjWindowReturns s lp vp vm)
    (R : (Fin n → ℝ) → (Fin n → Vec n) → Prop) (hcyc : ¬ MutationAcyclic (Uᵀ - U)) :
    AdjSRunsWith U s R false ∧ ¬ AdjSRunsWith U s R true := by
  have hno : ¬ AdjSRunsWith U s R true := fun h => hcyc (adjSRunsWith_yes hU h)
  obtain ⟨b, hb⟩ := adjS_halts hU hs he ep em hchk hw R
  cases b with
  | false => exact ⟨hb, hno⟩
  | true => exact absurd hb hno

section Best

variable {B0 B : Mat n} (hskew0 : IsSkew B0) (hup0 : UpperLabelled B0) (hconn0 : IsConnected B0)
  (hwild0 : IsWild B0) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks B0 = relabel π B)
  {σ : Equiv.Perm (Fin n)} (hσ : InLambda B σ) (hsel : SageSelected (companionAt B σ))

include hskew0 hup0 hconn0 hwild0 hks hσ hsel

/-- **End to end at the best class** (search rule alone): the input is mutation-acyclic, and the program halts with
`True` and never answers `False`. -/
theorem adjS_correct_best :
    MutationAcyclic ((companionAt B σ)ᵀ - companionAt B σ) ∧
      AdjSRunsWith (companionAt B σ) (sageS n) (fun _ _ => False) true ∧
      ¬ AdjSRunsWith (companionAt B σ) (sageS n) (fun _ _ => False) false :=
  ⟨adjSRunsWith_yes (companion_isUnitri _) (adjSRunsWith_sage_true hskew0 hup0 hconn0 hwild0 hks hσ hsel),
    adjSRunsWith_sage_true hskew0 hup0 hconn0 hwild0 hks hσ hsel,
    adjSRunsWith_sage_not_false hskew0 hup0 hconn0 hwild0 hks hσ hsel⟩

end Best

end QuiverMutation.UserImpl

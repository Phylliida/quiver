import QuiverMutation.SkewUG.Pattern
import QuiverMutation.UGTest

/-!
# The PSD test for symmetrizable GCMs (SKEWAFF4)

The computable REDUCE needs to decide `PSDon (D·A) P` for the firing matrix `A` of a set of roots. As in
`UGTest.psdTest`, the test looks for a small witness set: `psdTestS A P` is `true` iff no `K ⊆ P` with
`1 ≤ |K| ≤ 10` carries a column witness `v ∈ [1, 2310]^K` (`Σ_{i∈K} v_i a_ij ≤ −1` for `j ∈ K`).

* `npsd_of_witnessS`: a witness defeats `PSDon (D·A)` (test vector `x_i = v_i·(∏ d)/d_i`);
* **`psdTestS_iff`**: for a symmetrizable GCM, `psdTestS A P = true ↔ PSDon (D·A) P` (completeness by
  `pattern_lemmaS`).
-/

namespace QuiverMutation.SkewUG

open UGStrategy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- All vectors with entries in `[1, M]` on the list `l` and `0` elsewhere. -/
def allVecsM (M : ℕ) : List ι → List (ι → ℤ)
  | [] => [fun _ => 0]
  | a :: l => (allVecsM M l).flatMap fun f => (List.range M).map fun (c : ℕ) => Function.update f a ((c : ℤ) + 1)

lemma mem_allVecsM (M : ℕ) : ∀ (l : List ι), l.Nodup → ∀ f : ι → ℤ,
    f ∈ allVecsM M l ↔ (∀ a ∈ l, 1 ≤ f a ∧ f a ≤ M) ∧ ∀ a, a ∉ l → f a = 0 := by
  intro l
  induction l with
  | nil =>
    intro _ f
    simp only [allVecsM, List.mem_singleton, List.not_mem_nil, false_imp_iff, implies_true, true_and,
      not_false_eq_true, forall_const]
    exact ⟨fun h => by subst h; simp, fun h => funext h⟩
  | cons a l ih =>
    intro hnd f
    rw [List.nodup_cons] at hnd
    simp only [allVecsM, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons]
    constructor
    · rintro ⟨g, hg, c, hc, rfl⟩
      obtain ⟨hg1, hg2⟩ := (ih hnd.2 g).1 hg
      refine ⟨fun b hb => ?_, fun b hb => ?_⟩
      · rcases hb with rfl | hb
        · simp only [Function.update_self]; constructor <;> omega
        · have hba : b ≠ a := fun e => hnd.1 (e ▸ hb)
          rw [Function.update_of_ne hba]; exact hg1 b hb
      · push Not at hb
        rw [Function.update_of_ne hb.1]; exact hg2 b hb.2
    · rintro ⟨h1, h2⟩
      refine ⟨Function.update f a 0, (ih hnd.2 _).2 ⟨fun b hb => ?_, fun b hb => ?_⟩,
        (f a - 1).toNat, ?_, ?_⟩
      · have hba : b ≠ a := fun e => hnd.1 (e ▸ hb)
        rw [Function.update_of_ne hba]; exact h1 b (Or.inr hb)
      · by_cases hba : b = a
        · subst hba; simp
        · rw [Function.update_of_ne hba]; exact h2 b (by push Not; exact ⟨hba, hb⟩)
      · have := h1 a (Or.inl rfl); omega
      · have := h1 a (Or.inl rfl)
        funext b
        by_cases hba : b = a
        · subst hba; simp; omega
        · simp [Function.update_of_ne hba]

variable [LinearOrder ι]

/-- The witness test on one set `K` with entry bound `M`. -/
def hasWitnessM (A : Matrix ι ι ℤ) (K : Finset ι) (M : ℕ) : Bool :=
  (allVecsM M (K.sort (· ≤ ·))).any fun v => decide (∀ j ∈ K, ∑ i ∈ K, v i * A i j ≤ -1)

lemma hasWitnessM_iff (A : Matrix ι ι ℤ) (K : Finset ι) (M : ℕ) :
    hasWitnessM A K M = true ↔ ∃ v, UGCharge.Witness A K v M := by
  have hnd := K.sort_nodup (· ≤ ·)
  unfold hasWitnessM
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hcol⟩
    obtain ⟨h1, -⟩ := (mem_allVecsM M _ hnd v).1 hv
    refine ⟨v, fun i hi => (h1 i ((K.mem_sort _).2 hi)).1, fun i hi => (h1 i ((K.mem_sort _).2 hi)).2,
      fun j hj => ?_⟩
    exact (decide_eq_true_iff.1 hcol) j hj
  · rintro ⟨v, hW⟩
    set v' : ι → ℤ := fun i => if i ∈ K then v i else 0
    refine ⟨v', (mem_allVecsM M _ hnd v').2 ⟨fun a ha => ?_, fun a ha => ?_⟩, decide_eq_true_iff.2 ?_⟩
    · rw [Finset.mem_sort] at ha
      simp only [v', if_pos ha]; exact ⟨hW.pos a ha, hW.le a ha⟩
    · rw [Finset.mem_sort] at ha
      simp [v', ha]
    · intro j hj
      have e : ∑ i ∈ K, v' i * A i j = ∑ i ∈ K, v i * A i j :=
        Finset.sum_congr rfl fun i hi => by simp only [v', if_pos hi]
      rw [e]; exact hW.col j hj

/-- **The symmetrizable PSD test.** -/
def psdTestS (A : Matrix ι ι ℤ) (P : Finset ι) : Bool :=
  !decide (∃ K ∈ (Finset.range 11).biUnion (fun k => P.powersetCard k),
    K.Nonempty ∧ hasWitnessM A K 2310 = true)

variable {A : Matrix ι ι ℤ} {d : ι → ℤ}

/-- **A witness defeats positive semidefiniteness of `D·A`.** -/
lemma npsd_of_witnessS (h : SGCM A d) {K : Finset ι} (hne : K.Nonempty) {v : ι → ℤ} {M : ℤ}
    (hW : UGCharge.Witness A K v M) : ¬ PSDon (DA A d) K := by
  intro hP
  set D : ℤ := ∏ k, d k with hD
  have hdvd : ∀ i, d i ∣ D := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hD0 : 0 < D := Finset.prod_pos fun k _ => h.pos k
  set x : ι → ℤ := fun i => if i ∈ K then v i * (D / d i) else 0 with hx
  have hxd : ∀ i, x i * d i = if i ∈ K then D * v i else 0 := by
    intro i; simp only [hx]; split_ifs
    · rw [mul_assoc, Int.ediv_mul_cancel (hdvd i), mul_comm]
    · simp
  have hxpos : ∀ j ∈ K, 1 ≤ x j := by
    intro j hj
    simp only [hx, if_pos hj]
    have h1 := hW.pos j hj
    have h2 : 1 ≤ D / d j := by
      obtain ⟨c, hc⟩ := hdvd j
      rw [hc, Int.mul_ediv_cancel_left _ (h.pos j).ne']
      by_contra hc'; push Not at hc'
      have : d j * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (h.pos j).le (by omega)
      omega
    nlinarith
  have hQ : UGFinite.Q (DA A d) x x = ∑ j ∈ K, x j * (D * ∑ i ∈ K, v i * A i j) := by
    unfold UGFinite.Q DA
    rw [Finset.sum_comm]
    rw [← Finset.sum_subset (Finset.subset_univ K) (fun j _ hj => by
      simp only [hx, if_neg hj, mul_zero, Finset.sum_const_zero])]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ K) (fun i _ hi => by
      simp only [hx, if_neg hi, zero_mul])]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hxd i; rw [if_pos hi] at this
    calc x i * (d i * A i j) * x j = (x i * d i) * A i j * x j := by ring
      _ = x j * (D * (v i * A i j)) := by rw [this]; ring
  have hneg : UGFinite.Q (DA A d) x x < 0 := by
    rw [hQ]
    obtain ⟨j0, hj0⟩ := hne
    have hle : ∀ j ∈ K, x j * (D * ∑ i ∈ K, v i * A i j) ≤ -D := by
      intro j hj
      have hc := hW.col j hj
      have hxj := hxpos j hj
      have h1 : x j * ∑ i ∈ K, v i * A i j ≤ -1 := by
        nlinarith [mul_le_mul_of_nonneg_left hc (show (0 : ℤ) ≤ x j by omega)]
      calc x j * (D * ∑ i ∈ K, v i * A i j) = D * (x j * ∑ i ∈ K, v i * A i j) := by ring
        _ ≤ D * (-1) := mul_le_mul_of_nonneg_left h1 hD0.le
        _ = -D := by ring
    calc ∑ j ∈ K, x j * (D * ∑ i ∈ K, v i * A i j) ≤ ∑ j ∈ K, (-D) := Finset.sum_le_sum hle
      _ = -(K.card * D) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ < 0 := by
        have : (1 : ℤ) ≤ K.card := by exact_mod_cast Finset.card_pos.2 ⟨j0, hj0⟩
        nlinarith
  have := hP x (fun i hi => by simp only [hx, if_neg hi])
  omega

omit [LinearOrder ι] in
lemma psdOn_mono' {M : Matrix ι ι ℤ} {K P : Finset ι} (hKP : K ⊆ P) (hP : PSDon M P) : PSDon M K :=
  fun x hx => hP x fun i hi => hx i fun hk => hi (hKP hk)

/-- **The symmetrizable PSD test is exact.** -/
theorem psdTestS_iff (h : SGCM A d) (P : Finset ι) : psdTestS A P = true ↔ PSDon (DA A d) P := by
  unfold psdTestS
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro hno
    by_contra hP
    obtain ⟨K, hKP, hne, hcard, v, hv⟩ := pattern_lemmaS h P hP
    refine hno ⟨K, ?_, hne, (hasWitnessM_iff A K 2310).2 ⟨v, by exact_mod_cast hv⟩⟩
    rw [Finset.mem_biUnion]
    exact ⟨K.card, Finset.mem_range.2 (by omega), Finset.mem_powersetCard.2 ⟨hKP, rfl⟩⟩
  · rintro hP ⟨K, hK, hne, hw⟩
    rw [Finset.mem_biUnion] at hK
    obtain ⟨k, -, hk⟩ := hK
    have hKP := (Finset.mem_powersetCard.1 hk).1
    obtain ⟨v, hv⟩ := (hasWitnessM_iff A K 2310).1 hw
    exact npsd_of_witnessS h hne hv (psdOn_mono' hKP hP)

end QuiverMutation.SkewUG

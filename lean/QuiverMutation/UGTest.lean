import QuiverMutation.UGPattern

/-!
# A computable PSD test for symmetric GCMs (stage B1 of the computable ACCEL-R)

By the pattern lemma, `A_P` is PSD iff no `K ⊆ P` with `1 ≤ |K| ≤ 10` carries a witness `v ∈ [1, 231]^K`.
`psdTest` searches all such `K` and `v`. That is polynomially many `K`, times a constant `231¹⁰` (huge, but a
constant) vectors.

* `npsd_of_witness`: a witness on `K` gives `vᵀAv < 0`, so `A_K` is not PSD.
* `mem_allVecs`: `allVecs l` lists the vectors with values in `[1, 231]` on `l` and `0` elsewhere.
* `psdTest_iff`: `psdTest A P = true ↔ PSDon A P`, for a symmetric GCM `A`.
-/

namespace QuiverMutation

namespace UGTest

open UGStrategy UGCharge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A witness makes the support non-PSD. -/
lemma npsd_of_witness {A : Matrix ι ι ℤ} {K : Finset ι} (hK : K.Nonempty) {v : ι → ℤ} {M : ℤ}
    (hW : Witness A K v M) : ¬ PSDon A K := by
  intro hpsd
  set x : ι → ℤ := fun i => if i ∈ K then v i else 0 with hx
  have hsupp : ∀ i, i ∉ K → x i = 0 := fun i hi => by simp [hx, hi]
  have h := hpsd x hsupp
  have hQ : UGFinite.Q A x x = ∑ j ∈ K, v j * ∑ i ∈ K, v i * A i j := by
    unfold UGFinite.Q
    rw [Finset.sum_comm]
    rw [← Finset.sum_subset (Finset.subset_univ K) (fun j _ hj => by
      simp [hx, hj])]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.sum_subset (Finset.subset_univ K) (fun i _ hi => by simp [hx, hi]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [hx, if_pos hi, if_pos hj]; ring
  have hneg : ∑ j ∈ K, v j * ∑ i ∈ K, v i * A i j < 0 := by
    obtain ⟨j0, hj0⟩ := hK
    have hle : ∀ j ∈ K, v j * ∑ i ∈ K, v i * A i j ≤ -1 := fun j hj => by
      have h1 := hW.col j hj
      have h2 := hW.pos j hj
      nlinarith
    calc ∑ j ∈ K, v j * ∑ i ∈ K, v i * A i j ≤ ∑ _j ∈ K, (-1 : ℤ) := Finset.sum_le_sum hle
      _ = -(K.card : ℤ) := by simp
      _ < 0 := by have := Finset.card_pos.2 ⟨j0, hj0⟩; omega
  rw [hQ] at h
  linarith

lemma psdOn_mono {A : Matrix ι ι ℤ} {K P : Finset ι} (hKP : K ⊆ P) (h : PSDon A P) : PSDon A K :=
  fun x hx => h x fun i hi => hx i (fun hk => hi (hKP hk))

/-- The vectors with values in `[1, 231]` on `l` and `0` elsewhere. -/
def allVecs : List ι → List (ι → ℤ)
  | [] => [fun _ => 0]
  | a :: l => (allVecs l).flatMap fun f => (List.range 231).map fun (c : ℕ) => Function.update f a ((c : ℤ) + 1)

lemma mem_allVecs : ∀ (l : List ι), l.Nodup → ∀ f : ι → ℤ,
    f ∈ allVecs l ↔ (∀ a ∈ l, 1 ≤ f a ∧ f a ≤ 231) ∧ ∀ a, a ∉ l → f a = 0 := by
  intro l
  induction l with
  | nil =>
    intro _ f
    simp only [allVecs, List.mem_singleton, List.not_mem_nil, false_imp_iff, implies_true, true_and,
      not_false_eq_true, forall_const]
    exact ⟨fun h => by subst h; simp, fun h => funext h⟩
  | cons a l ih =>
    intro hnd f
    rw [List.nodup_cons] at hnd
    simp only [allVecs, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons]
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

/-- The witness test on one set `K`. -/
def hasWitness (A : Matrix ι ι ℤ) (K : Finset ι) : Bool :=
  (allVecs (K.sort (· ≤ ·))).any fun v => decide (∀ j ∈ K, ∑ i ∈ K, v i * A i j ≤ -1)

lemma hasWitness_iff (A : Matrix ι ι ℤ) (K : Finset ι) :
    hasWitness A K = true ↔ ∃ v, Witness A K v 231 := by
  have hnd := K.sort_nodup (· ≤ ·)
  unfold hasWitness
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, hv, hcol⟩
    obtain ⟨h1, -⟩ := (mem_allVecs _ hnd v).1 hv
    refine ⟨v, fun i hi => (h1 i ((K.mem_sort _).2 hi)).1, fun i hi => (h1 i ((K.mem_sort _).2 hi)).2,
      fun j hj => ?_⟩
    exact (decide_eq_true_iff.1 hcol) j hj
  · rintro ⟨v, hW⟩
    set v' : ι → ℤ := fun i => if i ∈ K then v i else 0
    refine ⟨v', (mem_allVecs _ hnd v').2 ⟨fun a ha => ?_, fun a ha => ?_⟩, decide_eq_true_iff.2 ?_⟩
    · rw [Finset.mem_sort] at ha
      simp only [v', if_pos ha]; exact ⟨hW.pos a ha, hW.le a ha⟩
    · rw [Finset.mem_sort] at ha
      simp [v', ha]
    · intro j hj
      have e : ∑ i ∈ K, v' i * A i j = ∑ i ∈ K, v i * A i j :=
        Finset.sum_congr rfl fun i hi => by simp only [v', if_pos hi]
      rw [e]; exact hW.col j hj

/-- **The PSD test.** -/
def psdTest (A : Matrix ι ι ℤ) (P : Finset ι) : Bool :=
  !decide (∃ K ∈ (Finset.range 11).biUnion (fun k => P.powersetCard k),
    K.Nonempty ∧ hasWitness A K = true)

theorem psdTest_iff {A : Matrix ι ι ℤ} (hA : UGFinite.GCM A) (P : Finset ι) :
    psdTest A P = true ↔ PSDon A P := by
  unfold psdTest
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro h
    by_contra hP
    obtain ⟨K, hKP, hne, hcard, v, hv⟩ := UGPattern.pattern_lemma hA P hP
    refine h ⟨K, ?_, hne, (hasWitness_iff A K).2 ⟨v, hv⟩⟩
    rw [Finset.mem_biUnion]
    exact ⟨K.card, Finset.mem_range.2 (by omega), Finset.mem_powersetCard.2 ⟨hKP, rfl⟩⟩
  · rintro hP ⟨K, hK, hne, hw⟩
    rw [Finset.mem_biUnion] at hK
    obtain ⟨k, -, hk⟩ := hK
    have hKP := (Finset.mem_powersetCard.1 hk).1
    obtain ⟨v, hv⟩ := (hasWitness_iff A K).1 hw
    exact npsd_of_witness hne hv (psdOn_mono hKP hP)

end UGTest

end QuiverMutation

import QuiverMutation.Decide
import QuiverMutation.ReflClass

/-!
# Theorem D, last claim: mutation equivalence is decidable when one quiver is mutation-acyclic

Reflections at sinks and sources only change signs, so a reflection path stays in a finite box and
can be shortened (pigeonhole). `decideME B₁ B₂` searches bounded certificates for `B₁` and `B₂` and
tests, by a bounded search over reflection paths, whether their acyclic quivers are reflection
equivalent. Correctness: Theorem A, `smallSeed` and Caldero–Keller.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

instance (B : Mat n) (k : Fin n) : Decidable (IsSinkOrSource B k) := by
  unfold IsSinkOrSource; infer_instance

/-- Entrywise equality test. -/
def matEqB (M N : Mat n) : Bool := decide (∀ i j, M i j = N i j)

lemma matEqB_iff {M N : Mat n} : matEqB M N = true ↔ M = N := by
  simp only [matEqB, decide_eq_true_eq]
  exact ⟨fun h => Matrix.ext h, fun h i j => by rw [h]⟩

/-- Validity of a reflection path: every step is at a sink or a source. -/
def reflPathOK : Mat n → List (Fin n) → Bool
  | _, [] => true
  | B, k :: ks => decide (IsSinkOrSource B k) && reflPathOK (mutate k B) ks

lemma reflPathOK_append (B : Mat n) (l1 l2 : List (Fin n)) :
    reflPathOK B (l1 ++ l2) = (reflPathOK B l1 && reflPathOK (mutateSeq l1 B) l2) := by
  induction l1 generalizing B with
  | nil => simp [reflPathOK, mutateSeq]
  | cons k l ih => simp only [List.cons_append, reflPathOK, ih, mutateSeq_cons, Bool.and_assoc]

lemma reach_iff {Q B : Mat n} :
    Relation.ReflTransGen ReflStep Q B ↔ ∃ ks, reflPathOK Q ks = true ∧ mutateSeq ks Q = B := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], rfl, rfl⟩
    | head hstep _ ih =>
      obtain ⟨k, hk, rfl⟩ := hstep
      obtain ⟨ks, hok, heq⟩ := ih
      exact ⟨k :: ks, by simp [reflPathOK, hk, hok], heq⟩
  · rintro ⟨ks, hok, rfl⟩
    induction ks generalizing Q with
    | nil => exact .refl
    | cons k ks ih =>
      simp only [reflPathOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact Relation.ReflTransGen.head ⟨k, hok.1, rfl⟩ (ih hok.2)

/-- Reflections at sinks and sources preserve the absolute values of the entries. -/
lemma abs_mutate_of_sinkSource {B : Mat n} (hB : IsSkew B) {k : Fin n} (hk : IsSinkOrSource B k)
    (i j : Fin n) : |mutate k B i j| = |B i j| := by
  unfold mutate
  split_ifs with h
  · rw [abs_neg]
  · push Not at h
    have hik : B i k = -B k i := hB k i
    rcases hk with hk | hk
    · have h1 : pos (B i k) = 0 := by unfold pos; have := hk i; rw [hik]; simp; omega
      have h2 : pos (-B k j) = 0 := by unfold pos; have := hk j; simp; omega
      rw [h1, h2]; simp
    · have h1 : pos (B k j) = 0 := by unfold pos; have := hk j; simp; omega
      have h2 : pos (-B i k) = 0 := by unfold pos; have := hk i; rw [hik]; simp; omega
      rw [h1, h2]; simp

lemma reflPath_abs {Q : Mat n} (hQ : IsSkew Q) (ks : List (Fin n)) (hok : reflPathOK Q ks = true)
    (i j : Fin n) : |mutateSeq ks Q i j| = |Q i j| := by
  induction ks generalizing Q with
  | nil => rfl
  | cons k ks ih =>
    simp only [reflPathOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    rw [mutateSeq_cons, ih (mutate_isSkew hQ) hok.2, abs_mutate_of_sinkSource hQ hok.1]

/-- **Short reflection paths** (pigeonhole). -/
theorem short_refl_path {Q : Mat n} (hQ : IsSkew Q) (ks : List (Fin n))
    (hks : reflPathOK Q ks = true) :
    ∃ ks' : List (Fin n), ks'.length ≤ (2 * maxAbs Q + 1) ^ (n * n) ∧
      reflPathOK Q ks' = true ∧ mutateSeq ks' Q = mutateSeq ks Q := by
  induction h : ks.length using Nat.strong_induction_on generalizing ks with
  | _ N ih =>
  by_cases hN : N ≤ (2 * maxAbs Q + 1) ^ (n * n)
  · exact ⟨ks, h ▸ hN, hks, rfl⟩
  push Not at hN
  have hpre : ∀ m, reflPathOK Q (ks.take m) = true := by
    intro m
    have := hks
    rw [← List.take_append_drop m ks, reflPathOK_append, Bool.and_eq_true] at this
    exact this.1
  have hmaps : ∀ j ∈ Finset.range (N + 1),
      (fun j => (mutateSeq (ks.take j) Q : Fin n → Fin n → ℤ)) j ∈ matBox n (maxAbs Q) := by
    intro j _
    refine mem_matBox.2 fun a b => ?_
    rw [reflPath_abs hQ _ (hpre j)]; exact abs_le_maxAbs Q a b
  have hcard : (matBox n (maxAbs Q)).card < (Finset.range (N + 1)).card := by
    rw [Finset.card_range]; exact lt_of_le_of_lt (card_matBox_le n _) (by omega)
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [Finset.mem_range] at hi hj
  have key : ∀ i j, i < j → j ≤ N → mutateSeq (ks.take i) Q = mutateSeq (ks.take j) Q →
      ∃ ks' : List (Fin n), ks'.length ≤ (2 * maxAbs Q + 1) ^ (n * n) ∧
        reflPathOK Q ks' = true ∧ mutateSeq ks' Q = mutateSeq ks Q := by
    intro i j hij hjN he
    set l := ks.take i ++ ks.drop j
    have hl : l.length < N := by
      simp only [l, List.length_append, List.length_take, List.length_drop, h]; omega
    have hdrop : reflPathOK (mutateSeq (ks.take j) Q) (ks.drop j) = true := by
      have := hks
      rw [← List.take_append_drop j ks, reflPathOK_append, Bool.and_eq_true] at this
      exact this.2
    have hlok : reflPathOK Q l = true := by
      simp only [l, reflPathOK_append, Bool.and_eq_true]
      exact ⟨hpre i, by rw [he]; exact hdrop⟩
    have hml : mutateSeq l Q = mutateSeq ks Q := by
      simp only [l]
      rw [mutateSeq_append, he, ← mutateSeq_append, List.take_append_drop]
    obtain ⟨ks', h1, h2, h3⟩ := ih _ hl l hlok rfl
    exact ⟨ks', h1, h2, h3.trans hml⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact key i j hlt (by omega) heq
  · exact key j i hgt (by omega) heq.symm

/-- Bounded test for reflection equivalence (paths of length `≤ N`). -/
def reflBounded (N : ℕ) (Q Q' : Mat n) : Bool :=
  decide (∃ k : Fin (N + 1), ∃ f : Fin k.val → Fin n, ∃ π : Equiv.Perm (Fin n),
    reflPathOK Q (List.ofFn f) = true ∧ matEqB (mutateSeq (List.ofFn f) Q) (relabel π Q') = true)

lemma reflBounded_sound {N : ℕ} {Q Q' : Mat n} (h : reflBounded N Q Q' = true) : ReflEquiv Q Q' := by
  simp only [reflBounded, decide_eq_true_eq] at h
  obtain ⟨k, f, π, hok, heq⟩ := h
  exact ⟨π, reach_iff.2 ⟨_, hok, matEqB_iff.1 heq⟩⟩

lemma reflBounded_complete {Q Q' : Mat n} (hQ : IsSkew Q) (h : ReflEquiv Q Q') {N : ℕ}
    (hN : (2 * maxAbs Q + 1) ^ (n * n) ≤ N) : reflBounded N Q Q' = true := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨ks, hok, heq⟩ := reach_iff.1 hπ
  obtain ⟨ks', hlen, hok', heq'⟩ := short_refl_path hQ ks hok
  simp only [reflBounded, decide_eq_true_eq]
  refine ⟨⟨ks'.length, by omega⟩, fun i => ks'.get i, π, ?_, ?_⟩
  · rw [List.ofFn_get]; exact hok'
  · rw [List.ofFn_get, heq', heq]; exact matEqB_iff.2 rfl

lemma ReflEquiv.mutEquiv {Q Q' : Mat n} (h : ReflEquiv Q Q') : MutEquiv Q Q' := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨ks, -, heq⟩ := reach_iff.1 hπ
  exact ⟨ks, π, heq⟩

lemma maxAbs_le_of_mem_matBox {M : Mat n} {K : ℕ} (h : M ∈ matBox n K) : maxAbs M ≤ K := by
  unfold maxAbs
  refine Finset.sup_le fun p _ => ?_
  have := mem_matBox.1 h p.1 p.2
  rw [Int.abs_eq_natAbs] at this; exact_mod_cast this

lemma mem_matBox_mono {M : Fin n → Fin n → ℤ} {K K' : ℕ} (h : M ∈ matBox n K) (hK : K ≤ K') :
    M ∈ matBox n K' :=
  mem_matBox.2 fun i j => (mem_matBox.1 h i j).trans (by exact_mod_cast hK)

/-- **Decision procedure for mutation equivalence** (one quiver mutation-acyclic). -/
def decideME (B1 B2 : Mat n) : Bool :=
  decide (∃ B01 ∈ matBox n (certBound n (maxAbs B1) + certBound n (maxAbs B2)),
    ∃ r1 ∈ matBox n (certBound n (maxAbs B1) + certBound n (maxAbs B2)),
    ∃ σ1 : Equiv.Perm (Fin n), (Certificate.mk B01 r1 σ1).check B1 = true ∧
    ∃ B02 ∈ matBox n (certBound n (maxAbs B1) + certBound n (maxAbs B2)),
    ∃ r2 ∈ matBox n (certBound n (maxAbs B1) + certBound n (maxAbs B2)),
    ∃ σ2 : Equiv.Perm (Fin n), (Certificate.mk B02 r2 σ2).check B2 = true ∧
    reflBounded ((2 * (certBound n (maxAbs B1) + certBound n (maxAbs B2)) + 1) ^ (n * n))
      B01 B02 = true)

/-- **Theorem D, equivalence.** If `B₁` is mutation-acyclic, `decideME B₁ B₂ = true` iff `B₁` and
`B₂` are mutation equivalent. -/
theorem decideME_iff {B1 B2 : Mat n} (hB1 : IsSkew B1) (hB2 : IsSkew B2) (hMA : MutationAcyclic B1) :
    decideME B1 B2 = true ↔ MutEquiv B1 B2 := by
  set K := certBound n (maxAbs B1) + certBound n (maxAbs B2)
  constructor
  · intro h
    simp only [decideME, decide_eq_true_eq] at h
    obtain ⟨B01, -, r1, -, σ1, hc1, B02, -, r2, -, σ2, hc2, href⟩ := h
    obtain ⟨ks1, π1, h1⟩ := (Certificate.check_sound hc1).exists_seed
    obtain ⟨ks2, π2, h2⟩ := (Certificate.check_sound hc2).exists_seed
    have e1 : MutEquiv B01 B1 := ⟨ks1, π1, h1⟩
    have e2 : MutEquiv B02 B2 := ⟨ks2, π2, h2⟩
    exact (e1.symm.trans (reflBounded_sound href).mutEquiv).trans e2
  · intro h
    obtain ⟨Q0, ks, π, hQskew, hQup, hks, -⟩ := exists_acyclic_seed hB1 hMA
    have hQ2 : MutEquiv Q0 B2 := MutEquiv.trans (⟨ks, π, hks⟩ : MutEquiv Q0 B1) h
    obtain ⟨ks', π', hks'⟩ := hQ2
    have hMA2 : MutationAcyclic B2 := mutationAcyclic_of_mutateSeq hQup.isAcyclic ks' π' hks'
    obtain ⟨c1, hv1, hb1, hr1⟩ := exists_small_certificate hB1 hMA
    obtain ⟨c2, hv2, hb2, hr2⟩ := exists_small_certificate hB2 hMA2
    obtain ⟨l1, ρ1, hl1⟩ := hv1.exists_seed
    obtain ⟨l2, ρ2, hl2⟩ := hv2.exists_seed
    have hc12 : MutEquiv c1.B0 c2.B0 :=
      MutEquiv.trans (MutEquiv.trans (⟨l1, ρ1, hl1⟩ : MutEquiv c1.B0 B1) h)
        (MutEquiv.symm (⟨l2, ρ2, hl2⟩ : MutEquiv c2.B0 B2))
    have hrefl := calderoKeller hv1.skew hv1.upper.isAcyclic hv2.upper.isAcyclic hc12
    have hK1 : certBound n (maxAbs B1) ≤ K := Nat.le_add_right _ _
    have hK2 : certBound n (maxAbs B2) ≤ K := Nat.le_add_left _ _
    have hB01 : c1.B0 ∈ matBox n K := mem_matBox_mono hb1 hK1
    have hN : (2 * maxAbs c1.B0 + 1) ^ (n * n) ≤ (2 * K + 1) ^ (n * n) :=
      Nat.pow_le_pow_left (by have := maxAbs_le_of_mem_matBox hB01; omega) _
    simp only [decideME, decide_eq_true_eq]
    exact ⟨c1.B0, hB01, c1.r, mem_matBox_mono hr1 hK1, c1.σ, Certificate.check_complete hv1,
      c2.B0, mem_matBox_mono hb2 hK2, c2.r, mem_matBox_mono hr2 hK2, c2.σ,
      Certificate.check_complete hv2, reflBounded_complete hv1.skew hrefl hN⟩

end QuiverMutation

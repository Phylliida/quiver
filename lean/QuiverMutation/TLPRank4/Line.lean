import QuiverMutation.TLPRank4.Frozen

/-!
# One step along a line of two alternating centres (TLP3)

[P10-PROOF, "Acceleration for words on two indices in arbitrary rank", "Width lemma"].

Generic facts about one matrix `M` with a reference `G` (degrees of the totally proper class up to a
coboundary) and one formal plus step at a centre `c`.

* `EqOnArr M G G'`: agreement on the arrows of `M`; respected by `fstep`, `cost`, `PTest`, `IsRef`,
  `ftrans`.
* `fstep_fstep`: two formal plus steps at `k` give back the reference up to the potential `-1` at `k`
  (needs the triangle windings).
* Comparison-cost rules [P10-PROOF, "Width lemma"]: with a central arrow `c → c'` of formal degree `0`,
  `cost_second` (the two costs from `u` to `c` and `c'` agree except on `c → u → c'`, where the second
  is one less), `cost_mut_self` (across the reversal of the incidence of the mutated centre the cost
  drops by `[u ← c]`), `cost_mut_other` (the cost to the other centre is unchanged).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### Agreement on arrows -/

/-- `g` and `g'` agree on the arrows of `B`. -/
def EqOnArr (B : Mat n) (g g' : Fin n → Fin n → ℤ) : Prop := ∀ i j, 0 < B i j → g i j = g' i j

lemma EqOnArr.refl (B : Mat n) (g : Fin n → Fin n → ℤ) : EqOnArr B g g := fun _ _ _ => rfl

lemma EqOnArr.symm {B : Mat n} {g g' : Fin n → Fin n → ℤ} (h : EqOnArr B g g') : EqOnArr B g' g :=
  fun i j hij => (h i j hij).symm

lemma EqOnArr.trans {B : Mat n} {g g' g'' : Fin n → Fin n → ℤ} (h : EqOnArr B g g')
    (h' : EqOnArr B g' g'') : EqOnArr B g g'' := fun i j hij => (h i j hij).trans (h' i j hij)

lemma EqOnArr.cob {B : Mat n} {g g' : Fin n → Fin n → ℤ} (h : EqOnArr B g g') (p : Fin n → ℤ) :
    EqOnArr B (cob g p) (cob g' p) := fun i j hij => by simp only [TLP.cob, h i j hij]

lemma EqOnArr.fstep {B : Mat n} (hB : IsSkew B) {g g' : Fin n → Fin n → ℤ} (h : EqOnArr B g g')
    (k : Fin n) : EqOnArr (mutate k B) (fstep B k g) (fstep B k g') := by
  intro i j hij
  unfold TLP.fstep
  by_cases hi : i = k
  · subst hi
    have : 0 < B j i := by rw [mutate_apply_k_left] at hij; have := hB i j; omega
    simp only [if_true]; rw [h j i this]
  · by_cases hj : j = k
    · subst hj
      have : 0 < B j i := by rw [mutate_apply_k_right] at hij; have := hB j i; omega
      simp only [if_neg hi, if_true]; rw [h j i this]
    · simp only [if_neg hi, if_neg hj]
      split_ifs with h0
      · rw [h i j h0]
      · obtain ⟨a, b⟩ := path_of_mutate_pos hi hj (not_lt.1 h0) hij
        rw [h i k a, h k j b]

lemma EqOnArr.ftrans : ∀ (ks : List (Fin n)) {B : Mat n} (_ : IsSkew B) {g g' : Fin n → Fin n → ℤ},
    EqOnArr B g g' → EqOnArr (mutateSeq ks B) (TLP.ftrans B g ks) (TLP.ftrans B g' ks)
  | [], _, _, _, _, h => h
  | k :: ks, _, hB, _, _, h => EqOnArr.ftrans ks (mutate_isSkew hB) (h.fstep hB k)

lemma EqOnArr.cost_eq {B : Mat n} (hB : IsSkew B) {g g' : Fin n → Fin n → ℤ} (h : EqOnArr B g g')
    {u v : Fin n} (huv : B u v ≠ 0) : cost B g u v = cost B g' u v := by
  unfold cost
  split_ifs with h0
  · exact h u v h0
  · have : 0 < B v u := by have := hB u v; omega
    rw [h v u this]

lemma EqOnArr.ptest {B : Mat n} (hB : IsSkew B) {g g' : Fin n → Fin n → ℤ} (h : EqOnArr B g g')
    {i j : Fin n} {δ : ℤ} : PTest B g i j δ → PTest B g' i j δ := by
  rintro ⟨h1, h2, h3⟩
  refine ⟨fun hh => by rw [← h i j hh]; exact h1 hh, fun hh => by rw [← h j i hh]; exact h2 hh,
    fun v hv1 hv2 => ?_⟩
  obtain ⟨a, b, c⟩ := h3 v hv1 hv2
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [← h i v x, ← h v j y]; exact a x y
  · rw [← h j v x, ← h v i y]; exact b x y
  · rw [← h.cost_eq hB x, ← h.cost_eq hB y]; exact c x y

lemma EqOnArr.ptest_iff {B : Mat n} (hB : IsSkew B) {g g' : Fin n → Fin n → ℤ}
    (h : EqOnArr B g g') {i j : Fin n} {δ : ℤ} : PTest B g i j δ ↔ PTest B g' i j δ :=
  ⟨h.ptest hB, h.symm.ptest hB⟩

lemma EqOnArr.isRef {B : Mat n} {g g' : Fin n → Fin n → ℤ} (h : EqOnArr B g g') :
    IsRef B g → IsRef B g' := by
  rintro ⟨o, p, hT, hd⟩
  exact ⟨o, p, hT, fun i j hij => by rw [hd i j hij, h i j hij]⟩

/-! ### Two formal steps at the same vertex -/

/-- The potential `c` at `k` and `0` elsewhere. -/
def ind (k : Fin n) (c : ℤ) : Fin n → ℤ := fun v => if v = k then c else 0

lemma ind_self (k : Fin n) (c : ℤ) : ind k c k = c := by simp [ind]

lemma ind_ne {k v : Fin n} (h : v ≠ k) (c : ℤ) : ind k c v = 0 := by simp [ind, h]

/-- **Two formal plus steps at `k`** give back the reference with the potential of `k` lowered by
one (on the arrows; uses the winding of directed triangles through `k`). -/
lemma fstep_fstep {B : Mat n} (hB : IsSkew B) {g : Fin n → Fin n → ℤ} (hg : IsRef B g) (k : Fin n) :
    EqOnArr B (fstep (mutate k B) k (fstep B k g)) (cob g (ind k (-1))) := by
  intro i j hij
  unfold fstep TLP.cob
  by_cases hi : i = k
  · subst hi
    have hj : j ≠ i := (ne_of_pos hB hij).symm
    simp only [if_true, if_neg hj, ind_self, ind_ne hj]; ring
  · by_cases hj : j = k
    · subst hj
      simp only [if_neg hi, if_true, ind_self, ind_ne hi]; ring
    · simp only [if_neg hi, if_neg hj, ind_ne hi, ind_ne hj]
      by_cases h1 : 0 < mutate k B i j
      · rw [if_pos h1, if_pos hij]; ring
      · rw [if_neg h1]
        simp only [if_true, if_neg hi, if_neg hj]
        have hm : ¬ 0 < mutate k B i j := h1
        simp only [mutate, hi, hj, or_self, if_false] at hm
        by_cases c1 : B i k < 0 ∧ B k j < 0
        · have a1 : 0 < B k i := by have := hB i k; omega
          have a2 : 0 < B j k := by have := hB k j; omega
          have := hg.tri_fwd hB hij a2 a1
          linarith
        · exfalso
          have : pos (-B i k) * pos (-B k j) = 0 := by
            unfold pos
            by_cases d1 : B i k < 0
            · have d2 : ¬ B k j < 0 := fun e => c1 ⟨d1, e⟩
              rw [max_eq_right (by omega : -B k j ≤ 0)]; ring
            · rw [max_eq_right (by omega : -B i k ≤ 0)]; ring
          have : 0 ≤ pos (B i k) * pos (B k j) := mul_nonneg (le_max_right _ _) (le_max_right _ _)
          omega

/-! ### Comparison costs to the two centres -/

section Centres

variable {M : Mat n} {G : Fin n → Fin n → ℤ} {c c' u : Fin n}

/-- **Costs to the two centres** [P10-PROOF, "Width lemma"]: with a central arrow `c → c'` of formal
degree `0`, the comparison costs from `u` to `c` and to `c'` agree, except when `c → u → c'`, where
the second is one less. -/
lemma cost_second (hM : IsSkew M) (hG : IsRef M G) (hr : 0 < M c c') (hG0 : G c c' = 0)
    (hu1 : M u c ≠ 0) (hu2 : M c' u ≠ 0) :
    cost M G u c' = cost M G u c - (if M u c < 0 ∧ M c' u < 0 then 1 else 0) := by
  have s1 := hM u c; have s2 := hM c' u
  unfold cost
  rcases lt_or_gt_of_ne hu1 with a | a <;> rcases lt_or_gt_of_ne hu2 with b | b
  · -- `c → u → c'`
    have hcu : 0 < M c u := by omega
    have huc' : 0 < M u c' := by omega
    have := hG.tri_trans hM hcu huc' hr
    rw [if_pos huc', if_neg (by omega), if_pos ⟨a, b⟩]; linarith
  · -- `c → u`, `c' → u`
    have hcu : 0 < M c u := by omega
    have := hG.tri_trans hM hr b hcu
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; linarith
  · -- `u → c`, `u → c'`
    have huc' : 0 < M u c' := by omega
    have := hG.tri_trans hM a hr huc'
    rw [if_pos huc', if_pos a, if_neg (by omega)]; linarith
  · -- `u → c → c' → u`
    have := hG.tri_fwd hM a hr b
    rw [if_neg (by omega), if_pos a, if_neg (by omega)]; linarith

/-- **The cost to the mutated centre** [P10-PROOF, "Width lemma"]: it drops by one exactly when the
arrow went from the centre to `u`. -/
lemma cost_mut_self (hM : IsSkew M) (hu : u ≠ c) (h : M u c ≠ 0) :
    cost (mutate c M) (fstep M c G) u c = cost M G u c - (if M u c < 0 then 1 else 0) := by
  have s := hM u c
  unfold cost fstep
  rw [mutate_apply_k_right]
  rcases lt_or_gt_of_ne h with a | a
  · rw [if_pos (by omega), if_neg hu, if_pos rfl, if_neg (by omega), if_pos a]; ring
  · rw [if_neg (by omega), if_pos rfl, if_pos a, if_neg (by omega)]; ring

/-- The new entry towards the other centre. -/
lemma mutate_other (hr : 0 ≤ M c c') (hu : u ≠ c) (hc' : c' ≠ c) :
    mutate c M u c' = M u c' + M c c' * pos (M u c) := by
  have e0 : pos (-M c c') = 0 := max_eq_right (by omega)
  have e1 : pos (M c c') = M c c' := max_eq_left hr
  simp only [mutate, hu, hc', or_self, if_false, e0, e1]; ring

/-- **The cost to the other centre is unchanged** across a formal plus step at `c` (a change of
direction goes through the directed triangle `u → c → c' → u`). -/
lemma cost_mut_other (hM : IsSkew M) (hG : IsRef M G) (hr : 0 < M c c') (hG0 : G c c' = 0)
    (hu : u ≠ c) (hu' : u ≠ c') (hc' : c' ≠ c) (h1 : M u c' ≠ 0) (h2 : mutate c M u c' ≠ 0) :
    cost (mutate c M) (fstep M c G) u c' = cost M G u c' := by
  have e := mutate_other hr.le hu hc'
  have s := hM u c'
  have s' := mutate_isSkew (k := c) hM u c'
  have hp : 0 ≤ pos (M u c) := le_max_right _ _
  have hrp : 0 ≤ M c c' * pos (M u c) := mul_nonneg hr.le hp
  unfold cost fstep
  simp only [if_neg hu, if_neg hu', if_neg hc']
  rcases lt_or_gt_of_ne h1 with a | a
  · -- `c' → u` in `M`
    have a' : 0 < M c' u := by omega
    by_cases b : 0 < mutate c M u c'
    · -- reversed: new arrow `u → c'` from `u → c → c'`
      have huc : 0 < M u c := by
        by_contra hh
        have : pos (M u c) = 0 := max_eq_right (by omega)
        rw [this, mul_zero, add_zero] at e; omega
      have := hG.tri_fwd hM huc hr a'
      rw [if_pos b, if_neg (by omega : ¬ 0 < M u c'), if_neg (by omega : ¬ 0 < M u c')]
      linarith
    · rw [if_neg b, if_pos a', if_neg (by omega : ¬ 0 < M u c')]
  · rw [if_pos (by omega : 0 < mutate c M u c'), if_pos a, if_pos a]

end Centres

end QuiverMutation.TLP

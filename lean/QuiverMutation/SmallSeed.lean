import QuiverMutation.SmallWild
import QuiverMutation.SmallFinite
import QuiverMutation.Glue

/-!
# Small seeds (formerly the axiom `smallSeed`)

A mutation-acyclic quiver `B` is, up to relabelling, the exchange matrix of a seed of the cluster
pattern of an upper labelled acyclic quiver `B⁰`, with `B⁰` and the `C`-matrix of the seed bounded
in terms of `n` and `β = max |b_ij|`. Connected case: the wild case is `wild_small` (via
Speyer–Thomas), the Dynkin/affine case is `smallSeed_finite`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

lemma isSkew_relabel {B : Mat n} (hB : IsSkew B) (σ : Equiv.Perm (Fin n)) : IsSkew (relabel σ B) :=
  fun i j => hB (σ i) (σ j)

/-- From mutation-acyclicity to an acyclic initial quiver. -/
lemma exists_acyclic_seed {B : Mat n} (hB : IsSkew B) (h : MutationAcyclic B) :
    ∃ (Q0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), IsSkew Q0 ∧ UpperLabelled Q0 ∧
      mutateSeq ks Q0 = relabel π B ∧ MutEquiv B Q0 := by
  obtain ⟨ks0, σ0, hup0⟩ := h
  set Q0 := relabel σ0 (mutateSeq ks0 B)
  have hmut : MutEquiv B Q0 := ⟨ks0, σ0.symm, (relabel_symm σ0 _).symm⟩
  obtain ⟨ks, π, hks⟩ := hmut.symm
  exact ⟨Q0, ks, π, isSkew_relabel (mutateSeq_isSkew ks0 hB) σ0, hup0, hks, hmut⟩

/-- **Small seeds, connected case.** -/
theorem smallSeed_connected {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B)
    (h : MutationAcyclic B) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β) :
    ∃ (B0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)),
      IsSkew B0 ∧ UpperLabelled B0 ∧ (∀ i j, (|B0 i j| : ℝ) ≤ max (wT n β : ℝ) 2) ∧
      mutateSeq ks B0 = relabel π B ∧
      ∀ i j, (|(seedOf B0 ks).C i j| : ℝ) ≤ max (wR n β) ((3 ^ (5 ^ (n * n)) : ℕ) : ℝ) := by
  obtain ⟨Q0, ks, π, hQskew, hQup, hks, ks0, σ0, hmut⟩ := exists_acyclic_seed hB h
  have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn hmut
  by_cases hpsd : IsPSD (cartan Q0)
  · obtain ⟨ks', hQ2, hks', hC⟩ := smallSeed_finite hQskew hQup hpsd hks
    refine ⟨Q0, ks', π, hQskew, hQup, fun i j => ?_, hks', fun i j => ?_⟩
    · have := hQ2 i j
      exact le_trans (by exact_mod_cast this) (le_max_right _ _)
    · have := hC i j
      exact le_trans (by exact_mod_cast this) (le_max_right _ _)
  · have hw : IsWild Q0 := isWild_of_not_psd Q0 hQskew hQup hQconn hpsd
    obtain ⟨sd0⟩ := spectralData_nonempty hQskew hQup hQconn hw
    obtain ⟨D⟩ := derivedModel_nonempty hQskew hQup hQconn hw
    obtain ⟨c, hc, hB0, hr⟩ := D.wild_small hQskew hQup hQconn hw hks sd0 hB hβ
    obtain ⟨ks', π', hks', hC⟩ := hc.exists_seed_C
    refine ⟨c.B0, ks', π', hc.skew, hc.upper, fun i j => ?_, hks', fun i j => ?_⟩
    · have := hB0 i j
      exact le_trans (by exact_mod_cast this) (le_max_left _ _)
    · obtain ⟨a, ha⟩ := hC i j
      rw [ha]; exact (hr a i).trans (le_max_left _ _)

/-! ### A computable bound -/

/-- `max |b_ij|`. -/
def maxAbs (B : Mat n) : ℕ := Finset.univ.sup fun p : Fin n × Fin n => (B p.1 p.2).natAbs

lemma abs_le_maxAbs (B : Mat n) (i j : Fin n) : |B i j| ≤ maxAbs B := by
  have : (B i j).natAbs ≤ maxAbs B :=
    Finset.le_sup (f := fun p : Fin n × Fin n => (B p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

/-- `cBound` over `ℕ`. -/
def cBN (n β : ℕ) : ℕ := n * (1 + β) ^ n + (1 + β) ^ n + 1
/-- `n! cⁿ` over `ℕ`. -/
def cCN (n β : ℕ) : ℕ := n.factorial * cBN n β ^ n
/-- Upper bound for `Kc`. -/
def KcN (n β : ℕ) : ℕ := n * (1 + β) * cCN n β * (1 + n * cCN n β) ^ (n - 1)
/-- Upper bound for `1/Kg = 1/νlow`. -/
def KgInvN (n β : ℕ) : ℕ := (1 + n * (1 + β) * cCN n β) ^ (n - 1) * (n * cCN n β)
/-- `wB` over `ℕ`. -/
def wBN (n β : ℕ) : ℕ := n ^ 3 * (1 + β) * (n * (1 + β) ^ (2 * n)) ^ 2
/-- Upper bound for `1/etaW`. -/
def etaInvN (n β : ℕ) : ℕ :=
  (1 + 2 * wBN n β * cCN n β) ^ (n - 1) * (n * cCN n β) *
    (wBN n β * cCN n β * (1 + n * cCN n β) ^ (n - 1))
/-- Upper bound for `wR1`. -/
def R1N (n β : ℕ) : ℕ :=
  (n * (1 + β) ^ n + 1) * (2 * etaInvN n (wT n β) + 2) * (KcN n β * KgInvN n (wT n β) + 1)
/-- Upper bound for the window `wM`. -/
def MN (n β : ℕ) : ℕ := KcN n β * KgInvN n β * (n * (1 + β) ^ n + 1) ^ (n - 1) + 1
/-- Upper bound for `wR`. -/
def wRN (n β : ℕ) : ℕ := (n ^ 2 * (1 + wT n β) ^ n + 1) ^ MN n β * R1N n β

lemma cBound_eq (n β : ℕ) : cBound n β = (cBN n β : ℝ) := by simp [cBound, cBN]

lemma cC_eq (n β : ℕ) : cC n β = (cCN n β : ℝ) := by simp [cC, cCN, cBound_eq]

lemma wB_eq (n β : ℕ) : wB n β = (wBN n β : ℝ) := by simp [wB, vB, wBN]

lemma max_one_le_one_add {x : ℝ} (hx : 0 ≤ x) : max 1 x ≤ 1 + x :=
  max_le (by linarith) (by linarith)

lemma Kc_le (n β : ℕ) : Kc n β ≤ KcN n β := by
  unfold Kc KcN
  rw [show (n.factorial * cBound n β ^ n : ℝ) = cC n β from rfl, cC_eq]
  push_cast
  have h0 : (0 : ℝ) ≤ n * cCN n β := by positivity
  gcongr
  exact max_one_le_one_add h0

lemma inv_Kg_le (n β : ℕ) : 1 / Kg n β ≤ KgInvN n β := by
  unfold Kg KgInvN
  rw [one_div_one_div, show (n.factorial * cBound n β ^ n : ℝ) = cC n β from rfl, cC_eq]
  push_cast
  have h0 : (0 : ℝ) ≤ n * (1 + β) * cCN n β := by positivity
  gcongr
  exact max_one_le_one_add h0

lemma inv_nuLow_le (n β : ℕ) : 1 / nuLow n β ≤ KgInvN n β := by
  have : nuLow n β = Kg n β := rfl
  rw [this]; exact inv_Kg_le n β

lemma inv_etaW_le (n β : ℕ) : 1 / etaW n β ≤ etaInvN n β := by
  unfold etaW
  rw [one_div_div, div_div_eq_mul_div, div_one, cC_eq, wB_eq]
  have hN : (etaInvN n β : ℝ) = (1 + 2 * (wBN n β : ℝ) * cCN n β) ^ (n - 1) * (n * cCN n β) *
      ((wBN n β : ℝ) * cCN n β * (1 + n * cCN n β) ^ (n - 1)) := by
    simp [etaInvN]
  rw [hN]
  have h1 : (0 : ℝ) ≤ 2 * wBN n β * cCN n β := by positivity
  have h2 : (0 : ℝ) ≤ n * cCN n β := by positivity
  have e1 := max_one_le_one_add h1
  have e2 := max_one_le_one_add h2
  have p1 : (0 : ℝ) ≤ max 1 (2 * (wBN n β : ℝ) * cCN n β) := le_trans zero_le_one (le_max_left _ _)
  have p2 : (0 : ℝ) ≤ max 1 ((n : ℝ) * cCN n β) := le_trans zero_le_one (le_max_left _ _)
  calc (wBN n β : ℝ) * cCN n β * max 1 ((n : ℝ) * cCN n β) ^ (n - 1) *
        (max 1 (2 * (wBN n β : ℝ) * cCN n β) ^ (n - 1) * (n * cCN n β))
      ≤ (wBN n β : ℝ) * cCN n β * (1 + n * cCN n β) ^ (n - 1) *
        ((1 + 2 * wBN n β * cCN n β) ^ (n - 1) * (n * cCN n β)) := by gcongr
    _ = _ := by ring

lemma inv_Kg_nonneg (n β : ℕ) : 0 ≤ 1 / Kg n β := by
  unfold Kg; rw [one_div_one_div]
  exact mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
    (by have := one_le_cBound n β; positivity)

lemma Kc_nonneg (n β : ℕ) : 0 ≤ Kc n β := by
  unfold Kc
  have := one_le_cBound n β
  exact mul_nonneg (by positivity) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)

lemma sqrt_le_add_one {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
  calc Real.sqrt x ≤ Real.sqrt ((x + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = x + 1 := Real.sqrt_sq (by linarith)

lemma wR1_le (n β : ℕ) (hn : 0 < n) : wR1 n β ≤ R1N n β := by
  unfold wR1 R1N
  set T := wT n β
  have hη := etaW_pos n T hn
  have hKc : 0 ≤ Kc n β := Kc_nonneg n β
  have hnu : 0 < nuLow n T := nuLow_pos n T hn
  have e1 : ((n : ℝ) * (1 + β) ^ n + 1) / (etaW n T / (2 * (1 + etaW n T))) =
      ((n : ℝ) * (1 + β) ^ n + 1) * (2 * (1 / etaW n T) + 2) := by
    field_simp
  rw [e1]
  push_cast
  have h1 : 2 * (1 / etaW n T) + 2 ≤ 2 * (etaInvN n T : ℝ) + 2 := by
    have := inv_etaW_le n T; linarith
  have h2 : Real.sqrt (Kc n β / nuLow n T) ≤ (KcN n β : ℝ) * KgInvN n T + 1 := by
    refine (sqrt_le_add_one (div_nonneg hKc hnu.le)).trans ?_
    rw [div_eq_mul_one_div]
    have := mul_le_mul (Kc_le n β) (inv_nuLow_le n T) (inv_Kg_nonneg n T) (by positivity)
    linarith
  have h3 : (0 : ℝ) ≤ 2 * (1 / etaW n T) + 2 := by have := hη.le; positivity
  calc ((n : ℝ) * (1 + β) ^ n + 1) * (2 * (1 / etaW n T) + 2) * Real.sqrt (Kc n β / nuLow n T)
      ≤ ((n : ℝ) * (1 + β) ^ n + 1) * (2 * (etaInvN n T : ℝ) + 2) * ((KcN n β : ℝ) * KgInvN n T + 1) := by
        gcongr
    _ = _ := by ring

lemma wM_le (n β : ℕ) : wM n β ≤ MN n β := by
  unfold wM MN
  apply Nat.add_le_add_right
  apply Nat.ceil_le.2
  rw [div_eq_mul_one_div]
  push_cast
  have := mul_le_mul (Kc_le n β) (inv_Kg_le n β) (inv_Kg_nonneg n β) (by positivity)
  have hp : (0 : ℝ) ≤ ((n : ℝ) * (1 + β) ^ n + 1) ^ (n - 1) := by positivity
  calc Kc n β * (1 / Kg n β) * ((n : ℝ) * (1 + β) ^ n + 1) ^ (n - 1)
      ≤ (KcN n β : ℝ) * KgInvN n β * ((n : ℝ) * (1 + β) ^ n + 1) ^ (n - 1) :=
        mul_le_mul_of_nonneg_right this hp
    _ = _ := rfl

lemma wR_le (n β : ℕ) : wR n β ≤ wRN n β := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold wR; simp [wM]
  unfold wR wRN
  push_cast
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (1 + (wT n β : ℝ)) ^ n := by positivity
  have hb1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * (1 + (wT n β : ℝ)) ^ n + 1 := by linarith
  have hR1 := wR1_le n β hn
  have hR1' := wR1_nonneg n β hn
  calc ((n : ℝ) ^ 2 * (1 + (wT n β : ℝ)) ^ n) ^ wM n β * wR1 n β
      ≤ ((n : ℝ) ^ 2 * (1 + (wT n β : ℝ)) ^ n + 1) ^ MN n β * (R1N n β : ℝ) := by
        apply mul_le_mul _ hR1 hR1' (by positivity)
        calc ((n : ℝ) ^ 2 * (1 + (wT n β : ℝ)) ^ n) ^ wM n β
            ≤ ((n : ℝ) ^ 2 * (1 + (wT n β : ℝ)) ^ n + 1) ^ wM n β :=
              pow_le_pow_left₀ h0 (by linarith) _
          _ ≤ _ := pow_le_pow_right₀ hb1 (wM_le n β)
    _ = _ := by push_cast; ring

/-- The bound in the connected case. -/
def certG (n β : ℕ) : ℕ := wT n β + 2 + 3 ^ (5 ^ (n * n)) + wRN n β

/-- **The certificate bound**, monotone in `n`. -/
def certBound (n β : ℕ) : ℕ := ∑ j ∈ Finset.range (n + 1), certG j β

lemma certG_le_certBound (n β : ℕ) : certG n β ≤ certBound n β :=
  Finset.single_le_sum (f := fun j => certG j β) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_self n))

lemma certBound_mono {k n : ℕ} (h : k ≤ n) (β : ℕ) : certBound k β ≤ certBound n β :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))

lemma mutationAcyclic_relabel {n : ℕ} {B : Mat n} (h : MutationAcyclic B) (π : Equiv.Perm (Fin n)) :
    MutationAcyclic (relabel π B) := by
  obtain ⟨ks, hks⟩ := h
  refine ⟨ks.map π.symm, ?_⟩
  have := relabel_mutateSeq π (ks.map π.symm) B
  rw [List.map_map, show (π ∘ π.symm) = id from funext fun x => by simp, List.map_id] at this
  rw [← this]
  exact (isAcyclic_relabel_iff π _).2 hks

/-- **Small seeds** (formerly an axiom). -/
theorem smallSeed (n : ℕ) (B : Mat n) (hB : IsSkew B) (h : MutationAcyclic B) (β : ℕ)
    (hβ : ∀ i j, |B i j| ≤ β) :
    ∃ (B0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)),
      IsSkew B0 ∧ UpperLabelled B0 ∧ (∀ i j, |B0 i j| ≤ certBound n β) ∧
      mutateSeq ks B0 = relabel π B ∧ ∀ i j, |(seedOf B0 ks).C i j| ≤ certBound n β := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hc : IsConnected B
  · obtain ⟨B0, ks, π, h1, h2, h3, h4, h5⟩ := smallSeed_connected hB hc h hβ
    have hG := certG_le_certBound n β
    have hwR := wR_le n β
    refine ⟨B0, ks, π, h1, h2, fun i j => ?_, h4, fun i j => ?_⟩
    · have h3' := h3 i j
      have : (|B0 i j| : ℝ) ≤ certBound n β := by
        refine h3'.trans ?_
        have : max (wT n β : ℝ) 2 ≤ certG n β := by
          unfold certG; push_cast
          refine max_le ?_ ?_
          · have : (0 : ℝ) ≤ 2 + 3 ^ (5 ^ (n * n)) + (wRN n β : ℝ) := by positivity
            linarith
          · have : (0 : ℝ) ≤ (wT n β : ℝ) + 3 ^ (5 ^ (n * n)) + (wRN n β : ℝ) := by positivity
            linarith
        exact this.trans (by exact_mod_cast hG)
      exact_mod_cast this
    · have h5' := h5 i j
      have : (|(seedOf B0 ks).C i j| : ℝ) ≤ certBound n β := by
        refine h5'.trans ?_
        have : max (wR n β) ((3 ^ (5 ^ (n * n)) : ℕ) : ℝ) ≤ certG n β := by
          unfold certG; push_cast
          refine max_le ?_ ?_
          · have : (0 : ℝ) ≤ (wT n β : ℝ) + 2 + 3 ^ (5 ^ (n * n)) := by positivity
            linarith
          · have : (0 : ℝ) ≤ (wT n β : ℝ) + 2 + (wRN n β : ℝ) := by positivity
            linarith
        exact this.trans (by exact_mod_cast hG)
      exact_mod_cast this
  · obtain ⟨k, m, hkm, hk, hm, π, hsplit⟩ := disconnected_split hc
    subst hkm
    set B' := relabel π B
    have hB' : IsSkew B' := isSkew_relabel hB π
    have hglue := eq_glue_of_split hB' hsplit
    set B1 : Mat k := fun a b => B' (Fin.castAdd m a) (Fin.castAdd m b)
    set B2 : Mat m := fun a b => B' (Fin.natAdd k a) (Fin.natAdd k b)
    have hB1 : IsSkew B1 := fun a b => hB' _ _
    have hB2 : IsSkew B2 := fun a b => hB' _ _
    have hMA := mutationAcyclic_relabel h π
    rw [show relabel π B = B' from rfl, hglue] at hMA
    obtain ⟨hMA1, hMA2⟩ := mutationAcyclic_glue hB1 hB2 hMA
    obtain ⟨B01, ks1, π1, s1, u1, b1, e1, c1⟩ := ih k (by omega) B1 hB1 hMA1 (fun a b => hβ _ _)
    obtain ⟨B02, ks2, π2, s2, u2, b2, e2, c2⟩ := ih m (by omega) B2 hB2 hMA2 (fun a b => hβ _ _)
    have hk' := certBound_mono (show k ≤ k + m by omega) β
    have hm' := certBound_mono (show m ≤ k + m by omega) β
    have hX : (0 : ℤ) ≤ certBound (k + m) β := Nat.cast_nonneg _
    set ks := ks1.map (Fin.castAdd m) ++ ks2.map (Fin.natAdd k)
    have hseed := seedOf_glue B01 B02 ks1 ks2
    refine ⟨glue B01 B02, ks, (glueπ π1 π2).trans π, isSkew_glue s1 s2, upper_glue u1 u2,
      abs_glue_le hX (fun i j => (b1 i j).trans (by exact_mod_cast hk'))
        (fun i j => (b2 i j).trans (by exact_mod_cast hm')), ?_, ?_⟩
    · rw [← seedOf_B, hseed]
      show glue (seedOf B01 ks1).B (seedOf B02 ks2).B = _
      rw [seedOf_B, seedOf_B, e1, e2, ← relabel_glue, ← hglue, relabel_relabel]
    · intro i j
      rw [hseed]
      exact abs_glue_le hX (fun i j => (c1 i j).trans (by exact_mod_cast hk'))
        (fun i j => (c2 i j).trans (by exact_mod_cast hm')) i j

end QuiverMutation

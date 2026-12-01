import QuiverMutation.UGFinitePlay

/-!
# Theorem N, Lemma 2.1 (part 1): support-restricted roots, the mod-2 bound, splitting

`docs/lean-ug/LINN-BLUEPRINT.md` §1. `A` is a symmetric GCM on a finite type `ι`, positive definite on integer
vectors. `S A` (`UGFinitePlay`) is the set of nonnegative integer vectors of norm 2, i.e. the positive roots.
For `U : Finset ι`, `RS A U` is the set of those supported in `U`.

* `card_le_two_pow`: distinct positive roots are distinct mod 2, and none is `0` mod 2, so
  `|RS A U| ≤ 2^|U| − 1`. For `|U| ≤ 8` this is `≤ 4|U|²` (`two_pow_sub_one_le`: `255 ≤ 256`).
* `split_mem`: if `U = V ⊔ W` with `A = 0` across, every root supported in `U` is supported in `V` or in `W`.
* `card_RS_of_conn`: the bound `4|U|²` for all `U`, by strong induction on `|U|`, from the bound for connected
  `U` with `|U| ≥ 9` (proved in `RootCount.lean`).
-/

namespace QuiverMutation.LinN

open UGFinite Finset

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}

/-- Positive roots (nonnegative norm-2 vectors) supported in `U`. -/
def RS (A : Matrix ι ι ℤ) (U : Finset ι) : Set (ι → ℤ) := {v | v ∈ S A ∧ ∀ i, i ∉ U → v i = 0}

/-- `U` is connected: no splitting `U = V ⊔ (U \ V)` with `A = 0` across. -/
def Conn (A : Matrix ι ι ℤ) (U : Finset ι) : Prop :=
  ∀ V ⊆ U, V.Nonempty → V ≠ U → ∃ i ∈ V, ∃ j ∈ U, j ∉ V ∧ A i j ≠ 0

lemma RS_univ : RS A univ = S A := by ext v; simp [RS]

lemma ne_zero_of_S {v : ι → ℤ} (hv : v ∈ S A) : v ≠ 0 := by
  rintro rfl; simp [S, Q] at hv

lemma Q_two_smul (z : ι → ℤ) : Q A ((2 : ℤ) • z) ((2 : ℤ) • z) = 4 * Q A z z := by
  rw [Q_smul_left, Q_smul_right]; ring

/-- A vector all of whose entries are even is twice an integer vector. -/
lemma eq_two_smul {x : ι → ℤ} (h : ∀ i, (2 : ℤ) ∣ x i) : x = (2 : ℤ) • fun i => x i / 2 := by
  funext i; simp [Int.mul_ediv_cancel' (h i)]

/-- **Distinct positive roots are distinct mod 2.** -/
lemma S_mod_two_inj (hA : GCM A) (hpd : PosDefZ A) {v w : ι → ℤ} (hv : v ∈ S A) (hw : w ∈ S A)
    (h : ∀ i, (2 : ℤ) ∣ v i - w i) : v = w := by
  by_contra hne
  have hz := eq_two_smul (x := v - w) (fun i => by simpa using h i)
  set z : ι → ℤ := fun i => (v - w) i / 2
  have hz0 : z ≠ 0 := by
    intro h0; apply hne
    have : v - w = 0 := by rw [hz, h0, smul_zero]
    exact sub_eq_zero.1 this
  have h1 := two_le_Q hA hpd hz0
  have h2 := Q_pair hA hpd hv.1 hw.1 hv.2 hw.2 hne
  have h3 := Q_sub_self hA v w
  rw [hz, Q_two_smul, hv.2, hw.2] at h3
  omega

/-- **No positive root is `0` mod 2.** -/
lemma S_not_even {v : ι → ℤ} (hv : v ∈ S A) : ¬ ∀ i, (2 : ℤ) ∣ v i := by
  intro h
  have h3 := hv.2
  rw [eq_two_smul h, Q_two_smul] at h3
  omega

/-- **The mod-2 bound** `|RS A U| ≤ 2^|U| − 1`. -/
theorem card_le_two_pow (hA : GCM A) (hpd : PosDefZ A) (U : Finset ι) (T : Finset (ι → ℤ))
    (hT : ↑T ⊆ RS A U) : T.card ≤ 2 ^ U.card - 1 := by
  classical
  let f : (ι → ℤ) → (U → ZMod 2) := fun v i => (v i : ZMod 2)
  have hcast : ∀ a : ℤ, (a : ZMod 2) = 0 ↔ (2 : ℤ) ∣ a := fun a => by
    simpa using ZMod.intCast_zmod_eq_zero_iff_dvd a 2
  have hmaps : ∀ v ∈ T, f v ∈ (univ : Finset (U → ZMod 2)).erase 0 := by
    intro v hv
    have hvR := hT hv
    refine mem_erase.2 ⟨fun h0 => S_not_even hvR.1 fun i => ?_, mem_univ _⟩
    by_cases hi : i ∈ U
    · exact (hcast _).1 (congr_fun h0 ⟨i, hi⟩)
    · rw [hvR.2 i hi]; exact dvd_zero _
  have hinj : Set.InjOn f T := by
    intro v hv w hw hfw
    have hvR := hT hv; have hwR := hT hw
    refine S_mod_two_inj hA hpd hvR.1 hwR.1 fun i => ?_
    by_cases hi : i ∈ U
    · have := congr_fun hfw ⟨i, hi⟩
      simp only [f] at this
      exact (hcast _).1 (by push_cast; rw [this, sub_self])
    · rw [hvR.2 i hi, hwR.2 i hi, sub_self]; exact dvd_zero _
  have := Finset.card_le_card_of_injOn f hmaps hinj
  rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe] at this

lemma two_pow_sub_one_le {r : ℕ} (h : r ≤ 8) : 2 ^ r - 1 ≤ 4 * r ^ 2 := by
  interval_cases r <;> norm_num

/-! ### Splitting -/

/-- **Splitting.** If `A = 0` between `V` and `U \ V`, a root supported in `U` lives on `V` or on `U \ V`. -/
lemma split_mem (hA : GCM A) (hpd : PosDefZ A) {U V : Finset ι}
    (hsplit : ∀ i ∈ V, ∀ j ∈ U, j ∉ V → A i j = 0) {v : ι → ℤ} (hv : v ∈ RS A U) :
    v ∈ RS A V ∨ v ∈ RS A (U \ V) := by
  classical
  set a : ι → ℤ := fun i => if i ∈ V then v i else 0 with ha
  set b : ι → ℤ := v - a with hb
  have hab : v = a + b := by simp [hb]
  have hcross : Q A a b = 0 := by
    unfold Q
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hi : i ∈ V
    · by_cases hj : j ∈ V
      · simp [hb, ha, hj]
      · by_cases hjU : j ∈ U
        · rw [hsplit i hi j hjU hj]; ring
        · simp [hb, ha, hj, hv.2 j hjU]
    · simp [ha, hi]
  have hQ : Q A v v = Q A a a + Q A b b := by
    rw [hab, Q_add_self hA, hcross]; ring
  have ha0 : ∀ i, 0 ≤ a i := fun i => by simp only [ha]; split_ifs <;> simp [hv.1.1 i]
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    simp only [hb, ha, Pi.sub_apply]; split_ifs <;> simp [hv.1.1 i]
  by_cases haz : a = 0
  · right
    have hvb : v = b := by rw [hab, haz, zero_add]
    refine ⟨hv.1, fun i hi => ?_⟩
    rw [mem_sdiff, not_and, not_not] at hi
    by_cases hiU : i ∈ U
    · rw [hvb]; simp [hb, ha, hi hiU]
    · exact hv.2 i hiU
  by_cases hbz : b = 0
  · left
    have hva : v = a := by rw [hab, hbz, add_zero]
    refine ⟨hv.1, fun i hi => ?_⟩
    rw [hva]; simp [ha, hi]
  exfalso
  have h1 := two_le_Q hA hpd haz
  have h2 := two_le_Q hA hpd hbz
  have := hv.1.2
  omega

/-! ### The induction -/

/-- **The bound `4|U|²` for every `U`**, from the bound for connected `U` with `|U| ≥ 9`. -/
theorem card_RS_of_conn (hA : GCM A) (hpd : PosDefZ A)
    (hconn : ∀ U : Finset ι, 9 ≤ U.card → Conn A U → ∀ T : Finset (ι → ℤ), ↑T ⊆ RS A U →
      T.card ≤ 4 * U.card ^ 2) :
    ∀ (U : Finset ι) (T : Finset (ι → ℤ)), ↑T ⊆ RS A U → T.card ≤ 4 * U.card ^ 2 := by
  classical
  intro U
  induction hU : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    intro T hT
    rcases Nat.lt_or_ge k 9 with hk | hk
    · exact (card_le_two_pow hA hpd U T hT).trans (hU ▸ two_pow_sub_one_le (by omega))
    by_cases hc : Conn A U
    · exact hU ▸ hconn U (hU ▸ hk) hc T hT
    -- a splitting
    unfold Conn at hc
    push Not at hc
    obtain ⟨V, hVU, hVne, hVU', hsplit⟩ := hc
    have hVlt : V.card < k := hU ▸ card_lt_card (ssubset_of_subset_of_ne hVU hVU')
    have hWlt : (U \ V).card < k := by
      rw [← hU]; exact card_lt_card (sdiff_ssubset hVU hVne)
    have hsum : V.card + (U \ V).card = k := by rw [← hU, ← card_sdiff_add_card_eq_card hVU]; ring
    set T1 := T.filter (· ∈ RS A V)
    set T2 := T.filter (· ∉ RS A V)
    have h1 : T1.card ≤ 4 * V.card ^ 2 := ih _ hVlt V rfl T1 fun v hv => (mem_filter.1 hv).2
    have h2 : T2.card ≤ 4 * (U \ V).card ^ 2 := by
      refine ih _ hWlt (U \ V) rfl T2 fun v hv => ?_
      obtain ⟨hvT, hvV⟩ := mem_filter.1 hv
      exact (split_mem hA hpd hsplit (hT hvT)).resolve_left hvV
    have h3 := card_filter_add_card_filter_not (s := T) (· ∈ RS A V)
    rw [← hsum]
    nlinarith

end QuiverMutation.LinN

import QuiverMutation.AccelConcrete

/-!
# ACCEL-R: validity, reductions modulo one or two vectors, termination

* **Validity** (`fire_valid`, `macro_valid`): firings and the macro-moves of thick steps preserve
  the invariant of the descent. Firings and single macro-moves are descent steps (`DStep.inv`);
  the Euclidean division `(x, y) ↦ (β₁, β₂)` (`α = 2`) maps the pair to two later roots of the
  chain through `y, x`, and `s_{f m} = s_{f (m+1)} s_{f (m+2)} s_{f (m+1)}` along the chain.
* **Reductions** (`RedR`): macro-firings are single firings and `Ã₁`-runs (maximal plays against
  two vectors with pairing `-2`), the macro-firings of Conjecture UG in rank `≤ 2`. `U₁ = 1`
  (`red_one`) and `U₂ ≤ 2X + 3` (`red_two`).
* **Termination** (`accel_run`): from every valid state ACCEL-R has a complete run, and it ends at
  the simple system `Π_φ`.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

lemma det_update_add {Γ : Fin n → Vec n} {i j : Fin n} (hij : i ≠ j) (c : ℤ) :
    (colMat (Function.update Γ i (Γ i + c • Γ j))).det = (colMat Γ).det := by
  rw [colMat_update]
  have : (colMat Γ).updateCol i (Γ i + c • Γ j) =
      (colMat Γ).updateCol i (fun k => colMat Γ k i + c • colMat Γ k j) := by
    congr 1
  rw [this, det_updateCol_add_smul_self _ hij]

/-- The chain of a pair with pairing `2` is an arithmetic progression. -/
lemma chain_two {y x : Vec n} : ∀ m : ℕ, chain 2 y x m = y + (m : ℤ) • (x - y) := by
  have hd : ∀ m, chain 2 y x (m + 1) - chain 2 y x m = x - y := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      show ((2 : ℤ) • chain 2 y x (m + 1) - chain 2 y x m) - chain 2 y x (m + 1) = x - y
      rw [← ih]; ext i; simp; ring
  intro m
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    have := hd m
    rw [sub_eq_iff_eq_add] at this
    rw [this, ih]; push_cast; ext i; simp; ring

section Valid

variable {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ)
include hB hgen

/-- **Firings preserve validity.** -/
theorem fire_valid {Γ : Fin n → Vec n} (hinv : DInv B φ Γ) {y σ : Fin n} (hσy : σ ≠ y)
    (hp : 0 < bil (cartan B) (Γ y) (Γ σ))
    (hh : (bil (cartan B) (Γ y) (Γ σ) : ℝ) * ev φ (Γ σ) < ev φ (Γ y)) :
    DInv B φ (Function.update Γ y (Γ y - bil (cartan B) (Γ y) (Γ σ) • Γ σ)) := by
  have hev : ev φ (Γ y - bil (cartan B) (Γ y) (Γ σ) • Γ σ) =
      ev φ (Γ y) - bil (cartan B) (Γ y) (Γ σ) * ev φ (Γ σ) := by
    simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
  have hσ := (hinv.pos σ).2
  have hpR : (0 : ℝ) < bil (cartan B) (Γ y) (Γ σ) := by exact_mod_cast hp
  have hn : normPos φ (Γ y - bil (cartan B) (Γ y) (Γ σ) • Γ σ) =
      Γ y - bil (cartan B) (Γ y) (Γ σ) • Γ σ := by
    unfold normPos; rw [if_neg (by rw [hev]; linarith)]
  have hstep : DStep (cartan B) φ Γ
      (Function.update Γ y (normPos φ (Γ y - bil (cartan B) (Γ y) (Γ σ) • Γ σ))) :=
    .step Γ y σ (Ne.symm hσy) hp (by
      rw [abs_of_pos (by linarith)]
      nlinarith)
  rw [hn] at hstep
  exact hstep.inv hB hgen hinv

/-- **The macro-moves of thick steps preserve validity.** -/
theorem macro_valid {Γ : Fin n → Vec n} (hinv : DInv B φ Γ) {i j : Fin n}
    (hpp : PosPair B φ Γ i j) (ht : IsThick B φ (Γ i) (Γ j)) :
    DInv B φ (Function.update (Function.update Γ i (macroNew B φ (Γ i) (Γ j)).1) j
      (macroNew B φ (Γ i) (Γ j)).2) := by
  have hS := isCartanLike_cartan hB
  obtain ⟨hij, hα, hlt⟩ := hpp
  set x := Γ i
  set y := Γ j
  have hx0 := (hinv.pos i).2
  have hα' : 0 < bil (cartan B) y x := by rw [bil_comm hS]; exact hα
  by_cases hd : bil (cartan B) y x = 2 ∧ ev φ y < 2 * ev φ x
  · -- the division
    have hm : macroNew B φ x y =
        (x - divK φ x y • (y - x), (y - x) - (x - divK φ x y • (y - x))) := by
      unfold macroNew; rw [if_pos hd]
    rw [hm]
    simp only
    set k := divK φ x y with hkdef
    set δ := ev φ y - ev φ x with hδ
    have hδ0 : 0 < δ := by simp only [hδ]; linarith
    have hevd : ev φ (y - x) = δ := by simp only [hδ, sub_eq_add_neg, ev_add, ev_neg]
    have hfl : (k : ℝ) ≤ ev φ x / δ := by rw [hkdef]; unfold divK; rw [hevd]; exact Int.floor_le _
    have hfl2 : ev φ x / δ < k + 1 := by
      rw [hkdef]; unfold divK; rw [hevd]; exact Int.lt_floor_add_one _
    have hA : (k : ℝ) * δ ≤ ev φ x := by rw [le_div_iff₀ hδ0] at hfl; linarith
    have hB' : ev φ x < (k + 1) * δ := by rw [div_lt_iff₀ hδ0] at hfl2; linarith
    have hk0 : 0 ≤ k := by
      have : (0 : ℝ) ≤ k := by
        rw [hkdef]; unfold divK; rw [hevd]; exact_mod_cast Int.floor_nonneg.2 (div_pos hx0 hδ0).le
      exact_mod_cast this
    set β1 := x - k • (y - x)
    set β2 := (y - x) - β1
    -- the chain through `y, x`
    set f := chain (bil (cartan B) y x) y x
    have hpr := chain_props hB (hinv.pos i).1 (hinv.pos j).1
    have hf2 : ∀ m : ℕ, f m = y + (m : ℤ) • (x - y) := by
      intro m; simp only [f]; rw [hd.1]; exact chain_two m
    have hβ1 : β1 = f (k.toNat + 1) := by
      rw [hf2]; push_cast; rw [Int.toNat_of_nonneg hk0]; ext l; simp [β1]; ring
    have hβ2 : β2 = -f (k.toNat + 2) := by
      rw [hf2]; push_cast; rw [Int.toNat_of_nonneg hk0]; ext l; simp [β2, β1]; ring
    have hev1 : ev φ β1 = ev φ x - k * δ := by
      simp only [β1, sub_eq_add_neg, ev_add, ev_neg, ev_smul, ← hevd]
    have hev2 : ev φ β2 = δ - (ev φ x - k * δ) := by
      rw [show β2 = (y - x) - β1 from rfl, ev_sub' (φ := φ) β1 (y - x), hevd, hev1]
    have hr1 : IsRealRoot (cartan B) β1 := by rw [hβ1]; exact (hpr _).1
    have hr2 : IsRealRoot (cartan B) β2 := by rw [hβ2]; exact (hpr _).1.neg hS
    have hp1 : 0 < ev φ β1 := by
      have h0 := hgen _ hr1
      exact lt_of_le_of_ne (by rw [hev1]; linarith) (Ne.symm h0)
    have hp2 : 0 < ev φ β2 := by rw [hev2]; linarith
    set Γ' := Function.update (Function.update Γ i β1) j β2 with hΓ'
    have hΓ'i : Γ' i = β1 := by rw [hΓ', Function.update_of_ne hij, Function.update_self]
    have hΓ'j : Γ' j = β2 := by rw [hΓ', Function.update_self]
    have hΓ'l : ∀ l, l ≠ i → l ≠ j → Γ' l = Γ l := fun l hli hlj => by
      rw [hΓ', Function.update_of_ne hlj, Function.update_of_ne hli]
    refine ⟨fun l => ?_, ?_, fun k' => ?_⟩
    · by_cases hlj : l = j
      · subst hlj; rw [hΓ'j]; exact ⟨hr2, hp2⟩
      by_cases hli : l = i
      · subst hli; rw [hΓ'i]; exact ⟨hr1, hp1⟩
      rw [hΓ'l l hli hlj]; exact hinv.pos l
    · -- three column operations
      have hda := det_update_add (Γ := Γ) (Ne.symm hij) (-1)
      set Γa := Function.update Γ j (Γ j + (-1 : ℤ) • Γ i) with hΓa
      have hdb := det_update_add (Γ := Γa) hij (-k)
      set Γb := Function.update Γa i (Γa i + (-k) • Γa j) with hΓb
      have hdc := det_update_add (Γ := Γb) (Ne.symm hij) (-1)
      set Γc := Function.update Γb j (Γb j + (-1 : ℤ) • Γb i) with hΓc
      have hai : Γa i = x := by rw [hΓa, Function.update_of_ne hij]
      have haj : Γa j = y - x := by
        rw [hΓa, Function.update_self]; ext l; simp [x, y]; ring
      have hbi : Γb i = β1 := by
        rw [hΓb, Function.update_self, hai, haj]; ext l; simp [β1]; ring
      have hbj : Γb j = y - x := by rw [hΓb, Function.update_of_ne (Ne.symm hij), haj]
      have hc : Γc = Γ' := by
        funext l
        by_cases hlj : l = j
        · subst hlj; rw [hΓ'j, hΓc, Function.update_self, hbj, hbi]; ext m; simp [β2]; ring
        by_cases hli : l = i
        · subst hli; rw [hΓ'i, hΓc, Function.update_of_ne hlj, hbi]
        rw [hΓ'l l hli hlj, hΓc, Function.update_of_ne hlj, hΓb, Function.update_of_ne hli, hΓa,
          Function.update_of_ne hlj]
      rw [← hc, hdc, hdb, hda]; exact hinv.unimod
    · -- generation, along the chain
      have hRconj : ∀ m, reflMat (cartan B) (f m) = reflMat (cartan B) (f (m + 1)) *
          reflMat (cartan B) (f (m + 2)) * reflMat (cartan B) (f (m + 1)) := by
        intro m
        have hrm := (hpr (m + 1)).1
        have hinvm := reflMat_mul_self (hrm.bil_self hS)
        have hfm : f m = -(reflMat (cartan B) (f (m + 1)) *ᵥ f (m + 2)) := by
          rw [reflMat_mulVec, (hpr (m + 1)).2.2]
          show f m = -((bil (cartan B) y x • f (m + 1) - f m) - bil (cartan B) y x • f (m + 1))
          abel
        rw [hfm, reflMat_neg, reflMat_mulVec_conj hS (hrm.reflMat_isW hS) hinvm hinvm]
      have hdown : ∀ t, t ≤ k.toNat + 1 →
          IsWgen (cartan B) Γ' (reflMat (cartan B) (f (k.toNat + 1 - t))) ∧
          IsWgen (cartan B) Γ' (reflMat (cartan B) (f (k.toNat + 1 - t + 1))) := by
        intro t
        induction t with
        | zero =>
          intro _
          refine ⟨?_, ?_⟩
          · rw [Nat.sub_zero, ← hβ1, ← hΓ'i]; exact IsWgen.gen i
          · rw [Nat.sub_zero, show k.toNat + 1 + 1 = k.toNat + 2 by ring, ← reflMat_neg, ← hβ2,
              ← hΓ'j]
            exact IsWgen.gen j
        | succ t ih =>
          intro ht
          obtain ⟨h1, h2⟩ := ih (by omega)
          have e : k.toNat + 1 - (t + 1) + 1 = k.toNat + 1 - t := by omega
          refine ⟨?_, by rw [e]; exact h1⟩
          rw [hRconj, e, show k.toNat + 1 - (t + 1) + 2 = k.toNat + 1 - t + 1 by omega]
          exact (h1.comp h2).comp h1
      obtain ⟨hy', hx'⟩ := hdown (k.toNat + 1) le_rfl
      rw [Nat.sub_self] at hy' hx'
      refine (hinv.gen k').induction_mem .one (fun _ _ h1 h2 => h1.comp h2) fun l => ?_
      by_cases hlj : l = j
      · subst hlj; exact hy'
      by_cases hli : l = i
      · subst hli; exact hx'
      rw [← hΓ'l l hli hlj]; exact IsWgen.gen l
  · -- a single move is a descent step
    have hm : macroNew B φ x y = (x, normPos φ (y - bil (cartan B) y x • x)) := by
      unfold macroNew; rw [if_neg hd]
    rw [hm]
    simp only
    rw [Function.update_eq_self]
    unfold IsThick at ht
    rw [hm] at ht
    simp only at ht
    rw [ev_normPos] at ht
    have hev : ev φ (y - bil (cartan B) y x • x) = ev φ y - bil (cartan B) y x * ev φ x := by
      simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
    have hdec : |ev φ y - bil (cartan B) y x * ev φ x| < ev φ y := by
      rw [hev] at ht
      have hy0 := (hinv.pos j).2
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_left hc hx0.le
      nlinarith
    exact (DStep.step Γ j i (Ne.symm hij) hα' hdec).inv hB hgen hinv

end Valid

/-! ### Plays modulo two vectors: the fired values -/

/-- **Fired values modulo two vectors.** Positive integers with `V (t+2) = a V (t+1) - V t`,
`a ≠ 2`, all below `B`, number at most `2 log₂ B + 3`: for `a ∈ {0, 1}` the sequence turns
negative, for `a ≥ 3` it at least doubles away from its minimum. -/
lemma seq_bound {a : ℤ} (ha0 : 0 ≤ a) (ha2 : a ≠ 2) {V : ℕ → ℤ} {L : ℕ} {Bd : ℝ} (hB1 : 1 ≤ Bd)
    (hrec : ∀ t, t + 2 < L → V (t + 2) = a * V (t + 1) - V t)
    (hpos : ∀ t, t < L → 1 ≤ V t) (hbd : ∀ t, t < L → (V t : ℝ) < Bd) :
    (L : ℝ) ≤ 2 * Real.logb 2 Bd + 3 := by
  have hlog : 0 ≤ Real.logb 2 Bd := Real.logb_nonneg (by norm_num) hB1
  have hB0 : 0 < Bd := by linarith
  -- `2^j < B` gives `j < log₂ B`
  have hj : ∀ j : ℕ, ((2 : ℝ) ^ j < Bd) → (j : ℝ) < Real.logb 2 Bd := fun j h =>
    (Real.lt_logb_iff_rpow_lt (by norm_num) hB0).2 (by rw [Real.rpow_natCast]; exact h)
  rcases (show a = 0 ∨ a = 1 ∨ 3 ≤ a by omega) with h0 | h1 | h3
  · have : L ≤ 2 := by
      by_contra hc; push Not at hc
      have e := hrec 0 (by omega); rw [h0] at e; norm_num at e
      have := hpos 2 (by omega); have := hpos 0 (by omega); omega
    have : (L : ℝ) ≤ 2 := by exact_mod_cast this
    linarith
  · have : L ≤ 3 := by
      by_contra hc; push Not at hc
      have e2 := hrec 0 (by omega); have e3 := hrec 1 (by omega); rw [h1] at e2 e3
      norm_num at e2 e3
      have := hpos 3 (by omega); have := hpos 0 (by omega); omega
    have : (L : ℝ) ≤ 3 := by exact_mod_cast this
    linarith
  · rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp; linarith
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.range L) V ⟨0, by simp; omega⟩
    rw [Finset.mem_range] at hm
    -- forward doubling
    have hfwd : ∀ j, m + 1 + j < L → (2 : ℤ) ^ j ≤ V (m + 1 + j) ∧ V (m + j) ≤ V (m + 1 + j) := by
      intro j
      induction j with
      | zero =>
        intro h
        exact ⟨by simpa using hpos (m + 1) h, hmin _ (Finset.mem_range.2 (by omega))⟩
      | succ j ih =>
        intro h
        obtain ⟨h1, h2⟩ := ih (by omega)
        have e := hrec (m + j) (by omega)
        rw [show m + j + 2 = m + 1 + (j + 1) by ring, show m + j + 1 = m + 1 + j by ring] at e
        have hp := hpos (m + 1 + j) (by omega)
        constructor
        · rw [e, pow_succ]; nlinarith
        · rw [show m + (j + 1) = m + 1 + j by ring, e]; nlinarith
    -- backward doubling
    have hbwd : ∀ j, j + 1 ≤ m → (2 : ℤ) ^ j ≤ V (m - 1 - j) ∧ V (m - j) ≤ V (m - 1 - j) := by
      intro j
      induction j with
      | zero =>
        intro h
        exact ⟨by simpa using hpos (m - 1) (by omega), hmin _ (Finset.mem_range.2 (by omega))⟩
      | succ j ih =>
        intro h
        obtain ⟨h1, h2⟩ := ih (by omega)
        have e := hrec (m - 2 - j) (by omega)
        rw [show m - 2 - j + 2 = m - j by omega, show m - 2 - j + 1 = m - 1 - j by omega] at e
        have hp := hpos (m - 1 - j) (by omega)
        rw [show m - 1 - (j + 1) = m - 2 - j by omega, show m - (j + 1) = m - 1 - j by omega]
        constructor
        · rw [pow_succ]; nlinarith
        · nlinarith
    have hA : (L : ℝ) - m - 2 ≤ Real.logb 2 Bd := by
      by_cases hc : m + 1 < L
      · have h := (hfwd (L - m - 2) (by omega)).1
        rw [show m + 1 + (L - m - 2) = L - 1 by omega] at h
        have hb := hbd (L - 1) (by omega)
        have h2 : ((2 : ℝ) ^ (L - m - 2)) < Bd := by
          have : ((2 : ℤ) ^ (L - m - 2) : ℝ) ≤ V (L - 1) := by exact_mod_cast h
          push_cast at this; linarith
        have := hj _ h2
        have hc' : ((L - m - 2 : ℕ) : ℝ) = (L : ℝ) - m - 2 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        linarith
      · have : (L : ℝ) ≤ m + 1 := by exact_mod_cast (show L ≤ m + 1 by omega)
        linarith
    have hBk : (m : ℝ) - 1 ≤ Real.logb 2 Bd := by
      by_cases hc : 1 ≤ m
      · have h := (hbwd (m - 1) (by omega)).1
        rw [show m - 1 - (m - 1) = 0 by omega] at h
        have hb := hbd 0 (by omega)
        have h2 : ((2 : ℝ) ^ (m - 1)) < Bd := by
          have : ((2 : ℤ) ^ (m - 1) : ℝ) ≤ V 0 := by exact_mod_cast h
          push_cast at this; linarith
        have := hj _ h2
        have hc' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hc]; push_cast; ring
        linarith
      · have : (m : ℝ) = 0 := by exact_mod_cast (show m = 0 by omega)
        linarith
    linarith

/-! ### Reductions with the macro-firings of Conjecture UG -/

section Red

variable {B : Mat n} {φ : Fin n → ℝ}

/-- `y` is stuck against `J`: no firing is allowed. -/
def Stuck (J : Finset (Fin n)) (y : Fin n) (Γ : St B φ) : Prop := ∀ Γ', ¬ Fire B φ J y Γ Γ'

/-- An `Ã₁`-run: a maximal play of `y` against two vectors of `S` with pairing `-2`. -/
def AffRun (S : Finset (Fin n)) (y : Fin n) (Γ Γ' : St B φ) : Prop :=
  ∃ σ1 ∈ S, ∃ σ2 ∈ S, σ1 ≠ σ2 ∧ bil (cartan B) (Γ.1 σ1) (Γ.1 σ2) = -2 ∧
    Relation.TransGen (Fire B φ {σ1, σ2} y) Γ Γ' ∧ Stuck {σ1, σ2} y Γ'

/-- Macro-firings: single firings and `Ã₁`-runs. -/
def MacroR (S : Finset (Fin n)) (y : Fin n) (Γ Γ' : St B φ) : Prop :=
  Fire B φ S y Γ Γ' ∨ AffRun S y Γ Γ'

/-- Reductions with these macro-firings. -/
def RedR (S : Finset (Fin n)) (y : Fin n) (Γ Γ' : St B φ) (k : ℕ) : Prop :=
  Steps (MacroR S y) k Γ Γ' ∧ TPos B φ S y Γ'

lemma fire_subset {J S : Finset (Fin n)} (hJS : J ⊆ S) {y : Fin n} {Γ Γ' : St B φ}
    (h : Fire B φ J y Γ Γ') : Fire B φ S y Γ Γ' := by
  obtain ⟨σ, hσ, h1, h2, h3⟩ := h; exact ⟨σ, hJS hσ, h1, h2, h3⟩

lemma macroR_tg {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : St B φ} (h : MacroR S y Γ Γ') :
    Relation.TransGen (Fire B φ S y) Γ Γ' := by
  rcases h with h | ⟨σ1, h1, σ2, h2, -, -, htg, -⟩
  · exact .single h
  · refine Relation.TransGen.mono (fun _ _ hf => fire_subset ?_ hf) htg
    intro τ hτ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl <;> assumption

lemma steps_mono {σ : Type*} {R R' : σ → σ → Prop} (h : ∀ a b, R a b → R' a b) {k : ℕ} {a b : σ}
    (hs : Steps R k a b) : Steps R' k a b := by
  induction hs with
  | zero a => exact .zero a
  | succ hab _ ih => exact .succ (h _ _ hab) ih

/-- Reductions with restricted macro-firings are reductions. -/
lemma redR_red {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : St B φ} {k : ℕ}
    (h : RedR S y Γ Γ' k) : (sys B φ).red S y Γ Γ' k :=
  ⟨steps_mono (fun _ _ => macroR_tg) h.1, h.2⟩

lemma steps_snoc {σ : Type*} {R : σ → σ → Prop} {k : ℕ} {a b c : σ} (h : Steps R k a b)
    (hbc : R b c) : Steps R (k + 1) a c := by
  induction h with
  | zero a => exact .succ hbc (.zero c)
  | succ hab _ ih => exact .succ hab (ih hbc)

lemma play_steps {σ : Type*} {R : σ → σ → Prop} {g : ℕ → σ} :
    ∀ L, (∀ t, t < L → R (g t) (g (t + 1))) → Steps R L (g 0) (g L) := by
  intro L
  induction L with
  | zero => intro _; exact .zero _
  | succ L ih => intro h; exact steps_snoc (ih fun t ht => h t (by omega)) (h L (by omega))

lemma play_tg {σ : Type*} {R : σ → σ → Prop} {g : ℕ → σ} :
    ∀ L, 1 ≤ L → (∀ t, t < L → R (g t) (g (t + 1))) → Relation.TransGen R (g 0) (g L) := by
  intro L
  induction L with
  | zero => intro h; omega
  | succ L ih =>
    intro _ h
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; exact .single (h 0 (by omega))
    · exact (ih hL fun t ht => h t (by omega)).tail (h L (by omega))

lemma fire_eq {J : Finset (Fin n)} {y : Fin n} {Γ Γ' : St B φ} (h : Fire B φ J y Γ Γ') :
    ∃ σ ∈ J, 0 < bil (cartan B) (Γ.1 y) (Γ.1 σ) ∧
      (bil (cartan B) (Γ.1 y) (Γ.1 σ) : ℝ) * ev φ (Γ.1 σ) < ev φ (Γ.1 y) ∧
      Γ'.1 = Function.update Γ.1 y (Γ.1 y - bil (cartan B) (Γ.1 y) (Γ.1 σ) • Γ.1 σ) := h

variable {hmin : ℝ}

/-- A firing lowers the height of `y` by at least `h_min`. -/
lemma fire_drop (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) {J : Finset (Fin n)} {y : Fin n}
    {Γ Γ' : St B φ} (h : Fire B φ J y Γ Γ') : ev φ (Γ'.1 y) ≤ ev φ (Γ.1 y) - hmin := by
  obtain ⟨σ, -, hp, -, he⟩ := h
  rw [he, Function.update_self]
  simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
  have h1 := hmle _ (Γ.2.pos σ)
  have h2 : (1 : ℝ) ≤ bil (cartan B) (Γ.1 y) (Γ.1 σ) := by exact_mod_cast hp
  have h3 := (Γ.2.pos σ).2
  nlinarith

variable (hB : IsSkew B) (hgen : Generic B φ)
include hB hgen

lemma fire_exists {Γ : St B φ} {S : Finset (Fin n)} {y σ : Fin n} (hσ : σ ∈ S) (hσy : σ ≠ y)
    (hp : 0 < bil (cartan B) (Γ.1 y) (Γ.1 σ))
    (hh : (bil (cartan B) (Γ.1 y) (Γ.1 σ) : ℝ) * ev φ (Γ.1 σ) < ev φ (Γ.1 y)) :
    Fire B φ S y Γ ⟨_, fire_valid hB hgen Γ.2 hσy hp hh⟩ := ⟨σ, hσ, hp, hh, rfl⟩

/-- A stuck position is a T-position. -/
lemma tpos_of_stuck {Γ : St B φ} {S : Finset (Fin n)} {y : Fin n} (hyS : y ∉ S)
    (hst : Stuck S y Γ) : TPos B φ S y Γ := by
  by_contra hc
  unfold TPos at hc
  push Not at hc
  obtain ⟨⟨σ, hσ, hp⟩, hall⟩ := hc
  exact hst _ (fire_exists hB hgen hσ (fun e => hyS (by rw [← e]; exact hσ)) hp (hall σ hσ hp))

omit hB hgen in
/-- **Maximal plays exist.** -/
theorem exists_maxplay (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β)
    (J : Finset (Fin n)) (y : Fin n) (Γ : St B φ) :
    ∃ (L : ℕ) (g : ℕ → St B φ), g 0 = Γ ∧ (∀ t, t < L → Fire B φ J y (g t) (g (t + 1))) ∧
      Stuck J y (g L) := by
  suffices H : ∀ N : ℕ, ∀ Γ : St B φ, ev φ (Γ.1 y) < N * hmin →
      ∃ (L : ℕ) (g : ℕ → St B φ), g 0 = Γ ∧ (∀ t, t < L → Fire B φ J y (g t) (g (t + 1))) ∧
        Stuck J y (g L) by
    obtain ⟨N, hN⟩ := exists_nat_gt (ev φ (Γ.1 y) / hmin)
    exact H N Γ (by rw [div_lt_iff₀ hm] at hN; linarith)
  intro N
  induction N with
  | zero =>
    intro Γ h
    have := (Γ.2.pos y).2; simp at h; linarith
  | succ N ih =>
    intro Γ h
    by_cases hst : Stuck J y Γ
    · exact ⟨0, fun _ => Γ, rfl, fun t ht => absurd ht (Nat.not_lt_zero _), hst⟩
    · unfold Stuck at hst; push Not at hst
      obtain ⟨Γ1, hf⟩ := hst
      have hd := fire_drop hmle hf
      obtain ⟨L, g, hg0, hgp, hgs⟩ := ih Γ1 (by push_cast at h; linarith)
      refine ⟨L + 1, fun t => if t = 0 then Γ else g (t - 1), by simp, fun t ht => ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos t with rfl | htp
        · simp only [if_true, show (0 + 1 = 0) = False by simp, if_false, Nat.add_sub_cancel, hg0]
          exact hf
        · simp only [if_neg (show t ≠ 0 by omega), if_neg (show t + 1 ≠ 0 by omega),
            Nat.add_sub_cancel]
          have := hgp (t - 1) (by omega)
          rwa [show t - 1 + 1 = t by omega] at this
      · simp only [if_neg (show L + 1 ≠ 0 by omega), Nat.add_sub_cancel]; exact hgs

/-- **`U₁ = 1`**: a reduction modulo one vector takes at most one firing. -/
theorem red_one {Γ : St B φ} {y σ : Fin n} (hσy : σ ≠ y) :
    ∃ Γ' k, RedR {σ} y Γ Γ' k ∧ k ≤ 1 := by
  have hS := isCartanLike_cartan hB
  by_cases hT : TPos B φ {σ} y Γ
  · exact ⟨Γ, 0, ⟨.zero Γ, hT⟩, by omega⟩
  unfold TPos at hT
  push Not at hT
  obtain ⟨⟨σ', hσ', hp⟩, hall⟩ := hT
  rw [Finset.mem_singleton] at hσ'; subst hσ'
  have hh := hall σ' (Finset.mem_singleton_self _) hp
  have hf := fire_exists hB hgen (S := {σ'}) (Finset.mem_singleton_self _) hσy hp hh
  refine ⟨_, 1, ⟨.succ (Or.inl hf) (.zero _), Or.inl fun τ hτ => ?_⟩, le_rfl⟩
  rw [Finset.mem_singleton] at hτ; subst hτ
  show bil (cartan B) (Function.update Γ.1 y (Γ.1 y - bil (cartan B) (Γ.1 y) (Γ.1 τ) • Γ.1 τ) y)
    (Function.update Γ.1 y (Γ.1 y - bil (cartan B) (Γ.1 y) (Γ.1 τ) • Γ.1 τ) τ) ≤ 0
  rw [Function.update_self, Function.update_of_ne hσy]
  have e : bil (cartan B) (Γ.1 y - bil (cartan B) (Γ.1 y) (Γ.1 τ) • Γ.1 τ) (Γ.1 τ) =
      bil (cartan B) (Γ.1 y) (Γ.1 τ) - bil (cartan B) (Γ.1 y) (Γ.1 τ) *
        bil (cartan B) (Γ.1 τ) (Γ.1 τ) := by
    simp only [bil, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [e, (Γ.2.pos τ).1.bil_self hS]
  linarith

/-- **Plays modulo two vectors.** Along a play of `y` against `{σ₁, σ₂}` the fired nodes
alternate, and the fired values satisfy `V (t+2) = a V (t+1) - V t`, `a = -(σ₁, σ₂)`. -/
theorem play_two (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) {σ1 σ2 y : Fin n} (h12 : σ1 ≠ σ2)
    (h1y : σ1 ≠ y) (h2y : σ2 ≠ y) {L : ℕ} {g : ℕ → St B φ}
    (hplay : ∀ t, t < L → Fire B φ {σ1, σ2} y (g t) (g (t + 1))) :
    ∃ V : ℕ → ℤ, (∀ t, t < L → 1 ≤ V t ∧ (V t : ℝ) * hmin < ev φ ((g 0).1 y)) ∧
      ∀ t, t + 2 < L → V (t + 2) = -bil (cartan B) ((g 0).1 σ1) ((g 0).1 σ2) * V (t + 1) - V t := by
  have hS := isCartanLike_cartan hB
  set J : Finset (Fin n) := {σ1, σ2} with hJdef
  set Γ := g 0 with hΓ
  have hJ : ∀ x ∈ J, x = σ1 ∨ x = σ2 := fun x hx => by
    simpa [hJdef, Finset.mem_insert, Finset.mem_singleton] using hx
  have hJy : ∀ x ∈ J, x ≠ y := fun x hx => by rcases hJ x hx with rfl | rfl <;> assumption
  have hF : ∀ t, ∃ σ : Fin n, t < L → σ ∈ J ∧ 0 < bil (cartan B) ((g t).1 y) ((g t).1 σ) ∧
      (bil (cartan B) ((g t).1 y) ((g t).1 σ) : ℝ) * ev φ ((g t).1 σ) < ev φ ((g t).1 y) ∧
      (g (t + 1)).1 = Function.update (g t).1 y
        ((g t).1 y - bil (cartan B) ((g t).1 y) ((g t).1 σ) • (g t).1 σ) := by
    intro t
    by_cases ht : t < L
    · obtain ⟨σ, hσ, h1, h2, h3⟩ := hplay t ht
      exact ⟨σ, fun _ => ⟨hσ, h1, h2, h3⟩⟩
    · exact ⟨y, fun h => absurd h ht⟩
  choose nd hnd using hF
  have hfr : ∀ t, t ≤ L → ∀ τ, τ ≠ y → (g t).1 τ = Γ.1 τ := by
    intro t
    induction t with
    | zero => intro _ _ _; rfl
    | succ t ih =>
      intro ht τ hτ
      rw [(hnd t (by omega)).2.2.2, Function.update_of_ne hτ, ih (by omega) τ hτ]
  have hht : ∀ t, t ≤ L → ev φ ((g t).1 y) ≤ ev φ (Γ.1 y) := by
    intro t
    induction t with
    | zero => intro _; exact le_rfl
    | succ t ih =>
      intro ht
      exact (fire_frame (hplay t (by omega))).2.trans (ih (by omega))
  set V : ℕ → ℤ := fun t => bil (cartan B) ((g t).1 y) ((g t).1 (nd t)) with hV
  have hndJ : ∀ t, t < L → nd t ∈ J := fun t ht => (hnd t ht).1
  -- pairings with the fixed vectors
  set P : ℕ → Fin n → ℤ := fun t τ => bil (cartan B) ((g t).1 y) (Γ.1 τ) with hPdef
  have hVP : ∀ t, t < L → V t = P t (nd t) := fun t ht => by
    simp only [hV, hPdef]; rw [hfr t ht.le _ (hJy _ (hndJ t ht))]
  have hstep : ∀ t, t < L → ∀ τ, P (t + 1) τ = P t τ - V t * bil (cartan B) (Γ.1 (nd t)) (Γ.1 τ) := by
    intro t ht τ
    simp only [hPdef]
    rw [(hnd t ht).2.2.2, Function.update_self]
    rw [show (g t).1 (nd t) = Γ.1 (nd t) from hfr t ht.le _ (hJy _ (hndJ t ht))]
    simp only [hV, bil, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [show (g t).1 (nd t) = Γ.1 (nd t) from hfr t ht.le _ (hJy _ (hndJ t ht))]
  have hself : ∀ t, t < L → P (t + 1) (nd t) = -V t := by
    intro t ht
    rw [hstep t ht, ← hVP t ht, (Γ.2.pos (nd t)).1.bil_self hS]; ring
  have hVpos : ∀ t, t < L → 0 < V t := fun t ht => (hnd t ht).2.1
  have halt : ∀ t, t + 1 < L → nd (t + 1) ≠ nd t := by
    intro t ht he
    have h1 := hVpos (t + 1) ht
    rw [hVP (t + 1) ht, he, hself t (by omega)] at h1
    have := hVpos t (by omega); omega
  have hcross : ∀ t, t + 1 < L →
      bil (cartan B) (Γ.1 (nd (t + 1))) (Γ.1 (nd t)) = bil (cartan B) (Γ.1 σ1) (Γ.1 σ2) := by
    intro t ht
    have ha := halt t ht
    rcases hJ _ (hndJ (t + 1) ht) with h1 | h1 <;> rcases hJ _ (hndJ t (by omega)) with h2 | h2
    · exact absurd (h1.trans h2.symm) ha
    · rw [h1, h2]
    · rw [h1, h2, bil_comm hS]
    · exact absurd (h1.trans h2.symm) ha
  have hper : ∀ t, t + 2 < L → nd (t + 2) = nd t := by
    intro t ht
    have a1 := halt (t + 1) ht
    have a2 := halt t (by omega)
    rcases hJ _ (hndJ (t + 2) ht) with h1 | h1 <;> rcases hJ _ (hndJ (t + 1) (by omega)) with h2 | h2 <;>
      rcases hJ _ (hndJ t (by omega)) with h3 | h3
    all_goals first
      | exact h1.trans h3.symm
      | exact absurd (h1.trans h2.symm) a1
      | exact absurd (h2.trans h3.symm) a2
  refine ⟨V, fun t ht => ⟨hVpos t ht, ?_⟩, fun t ht => ?_⟩
  · have h1 := (hnd t ht).2.2.1
    have h2 := hmle _ ((g t).2.pos (nd t))
    have h3 : (1 : ℝ) ≤ V t := by exact_mod_cast hVpos t ht
    have h4 := hht t ht.le
    have h5 : (V t : ℝ) * hmin ≤ V t * ev φ ((g t).1 (nd t)) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    simp only [hV] at h1 h3 h5 ⊢
    linarith
  · rw [hVP (t + 2) ht, hper t ht, hstep (t + 1) (by omega), hself t (by omega), hcross t (by omega)]
    ring

/-- **`U₂ ≤ 2X + 3`**: a reduction modulo two vectors with nonpositive pairing takes at most
`2 log₂ (H₀/h_min) + 3` macro-firings (single firings and `Ã₁`-runs). -/
theorem red_two (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) {Γ : St B φ}
    {y σ1 σ2 : Fin n} (h12 : σ1 ≠ σ2) (h1y : σ1 ≠ y) (h2y : σ2 ≠ y)
    (hob : bil (cartan B) (Γ.1 σ1) (Γ.1 σ2) ≤ 0) {H0 : ℝ} (hH0 : ev φ (Γ.1 y) ≤ H0) :
    ∃ Γ' k, RedR {σ1, σ2} y Γ Γ' k ∧ (k : ℝ) ≤ 2 * L hmin H0 + 3 := by
  have hyJ : y ∉ ({σ1, σ2} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1y.symm, h2y.symm⟩
  obtain ⟨Lp, g, hg0, hplay, hst⟩ := exists_maxplay hm hmle {σ1, σ2} y Γ
  have hT := tpos_of_stuck hB hgen hyJ hst
  have hB1 : 1 ≤ H0 / hmin := by
    rw [le_div_iff₀ hm]; linarith [hmle _ (Γ.2.pos y)]
  have hX : 0 ≤ L hmin H0 := Real.logb_nonneg (by norm_num) hB1
  by_cases ha : bil (cartan B) (Γ.1 σ1) (Γ.1 σ2) = -2
  · rcases Nat.eq_zero_or_pos Lp with hL | hL
    · subst hL
      refine ⟨g 0, 0, ⟨by rw [hg0]; exact .zero _, ?_⟩, by simp; linarith⟩
      exact hT
    · refine ⟨g Lp, 1, ⟨.succ (Or.inr ?_) (.zero _), hT⟩, by push_cast; linarith⟩
      refine ⟨σ1, by simp, σ2, by simp, h12, ha, ?_, hst⟩
      have := play_tg Lp hL hplay
      rwa [hg0] at this
  · refine ⟨g Lp, Lp, ⟨?_, hT⟩, ?_⟩
    · have := play_steps (R := MacroR {σ1, σ2} y) (g := g) Lp (fun t ht => Or.inl (hplay t ht))
      rwa [hg0] at this
    · obtain ⟨V, hVb, hrec⟩ := play_two hB hgen hmle h12 h1y h2y hplay
      rw [hg0] at hVb hrec
      have := seq_bound (a := -bil (cartan B) (Γ.1 σ1) (Γ.1 σ2)) (by linarith) (by omega)
        hB1 hrec (fun t ht => (hVb t ht).1) (fun t ht => by
          have h1 := (hVb t ht).2
          rw [lt_div_iff₀ hm]; linarith)
      unfold L; exact this

end Red

/-! ### Termination and the end of ACCEL-R -/

section Term

variable {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ) {w0 : Mat n}
  (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0) {hmin : ℝ} (hm : 0 < hmin)
  (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) (H0 : ℝ)

omit hB hgen in
include hw0 hP in
lemma finite_low : {v | v ∈ PosSys B φ ∧ ev φ v ≤ H0}.Finite := by
  refine finite_posSys_le (w := w0) (fun i => ?_) hP H0
  have : w0 *ᵥ simple i ∈ PosSys B φ := by
    rw [hP]; exact ⟨simple i, ⟨.simple i, fun j => by simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩, rfl⟩
  exact this.2

/-- The number of roots of `P` of height `≤ H₀` below a given height. -/
noncomputable def cnt (hF : {v | v ∈ PosSys B φ ∧ ev φ v ≤ H0}.Finite) (t : ℝ) : ℕ :=
  (hF.toFinset.filter fun v => ev φ v < t).card

/-- The measure: `Σ_i cnt (h(γ_i))`. -/
noncomputable def meas (hF : {v | v ∈ PosSys B φ ∧ ev φ v ≤ H0}.Finite) (Γ : St B φ) : ℕ :=
  ∑ i, cnt H0 hF (ev φ (Γ.1 i))

omit hB hgen in
lemma cnt_mono (hF : {v | v ∈ PosSys B φ ∧ ev φ v ≤ H0}.Finite) {t t' : ℝ} (h : t ≤ t') :
    cnt H0 hF t ≤ cnt H0 hF t' :=
  Finset.card_le_card fun v hv => by
    simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.trans_le h⟩

omit hB hgen in
lemma cnt_strict (hF : {v | v ∈ PosSys B φ ∧ ev φ v ≤ H0}.Finite) {v : Vec n}
    (hv : v ∈ PosSys B φ) (hvH : ev φ v ≤ H0) {t : ℝ} (h : ev φ v < t) :
    cnt H0 hF (ev φ v) < cnt H0 hF t := by
  refine Finset.card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans h⟩
  · have hmem : v ∈ hF.toFinset.filter fun u => ev φ u < t := by
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]; exact ⟨⟨hv, hvH⟩, h⟩
    have := hsub hmem
    simp only [Finset.mem_filter] at this
    exact lt_irrefl _ this.2

omit hB hgen in
lemma meas_le (hF : {v | v ∈ PosSys B φ ∧ ev φ v ≤ H0}.Finite) {Γ Γ' : St B φ}
    (h : ∀ k, ev φ (Γ'.1 k) ≤ ev φ (Γ.1 k)) : meas H0 hF Γ' ≤ meas H0 hF Γ :=
  Finset.sum_le_sum fun k _ => cnt_mono H0 hF (h k)

omit hB hgen in
lemma meas_lt (hF : {v | v ∈ PosSys B φ ∧ ev φ v ≤ H0}.Finite) {Γ Γ' : St B φ}
    (h : ∀ k, ev φ (Γ'.1 k) ≤ ev φ (Γ.1 k)) (hH : ∀ k, ev φ (Γ.1 k) ≤ H0) {j : Fin n}
    (hj : ev φ (Γ'.1 j) < ev φ (Γ.1 j)) : meas H0 hF Γ' < meas H0 hF Γ :=
  Finset.sum_lt_sum (fun k _ => cnt_mono H0 hF (h k)) ⟨j, Finset.mem_univ _,
    cnt_strict H0 hF (Γ'.2.pos j) ((h j).trans (hH j)) hj⟩

include hB hgen hw0 hP hm hmle

/-- **ACCEL-R terminates**: from every valid state, a call on any index set has a complete run
(reductions by maximal plays, counted as one macro-firing each). Moreover the run either does
nothing or lowers the measure. -/
theorem accel_exists (hF : {v | v ∈ PosSys B φ ∧ ev φ v ≤ H0}.Finite) :
    ∀ (I : Finset (Fin n)) (Γ : St B φ), (∀ i, ev φ (Γ.1 i) ≤ H0) →
      ∃ (Γ' : St B φ) (c t d : ℕ) (s : Bool), Call (sys B φ) (fun _ => 1) I Γ Γ' c t d s ∧
        (Γ' = Γ ∨ meas H0 hF Γ' < meas H0 hF Γ) := by
  have hS := isCartanLike_cartan hB
  intro I
  induction hI : I.card using Nat.strong_induction_on generalizing I with
  | _ m ihI =>
  intro Γ
  induction hN : meas H0 hF Γ using Nat.strong_induction_on generalizing Γ with
  | _ N ihN =>
  intro hH
  by_cases hpos : (sys B φ).pos I Γ
  swap
  · exact ⟨Γ, 0, 0, 0, false, .done hpos, Or.inl rfl⟩
  by_cases hth : (sys B φ).hasThick I Γ
  · obtain ⟨i, hi, j, hj, hpp, ht⟩ := hth
    set Γ1 : St B φ := ⟨_, macro_valid hB hgen Γ.2 hpp ht⟩
    obtain ⟨hij, hα, hlt⟩ := hpp
    have hne : Γ.1 i ≠ Γ.1 j := ne_of_unimod Γ.2.unimod hij
    have hα' : 0 < bil (cartan B) (Γ.1 j) (Γ.1 i) := by rw [bil_comm hS]; exact hα
    obtain ⟨m1, m2⟩ := macro_le hB hgen hw0 hP (Γ.2.pos i) (Γ.2.pos j) hne hα' hlt
    have hi1 : Γ1.1 i = (macroNew B φ (Γ.1 i) (Γ.1 j)).1 := by
      show Function.update (Function.update Γ.1 i _) j _ i = _
      rw [Function.update_of_ne hij, Function.update_self]
    have hj1 : Γ1.1 j = (macroNew B φ (Γ.1 i) (Γ.1 j)).2 := by
      show Function.update (Function.update Γ.1 i _) j _ j = _
      rw [Function.update_self]
    have hk1 : ∀ k, k ≠ i → k ≠ j → Γ1.1 k = Γ.1 k := fun k hki hkj => by
      show Function.update (Function.update Γ.1 i _) j _ k = _
      rw [Function.update_of_ne hkj, Function.update_of_ne hki]
    have hle1 : ∀ k, ev φ (Γ1.1 k) ≤ ev φ (Γ.1 k) := fun k => by
      by_cases hkj : k = j
      · subst hkj; rw [hj1]; exact m2
      by_cases hki : k = i
      · subst hki; rw [hi1]; exact m1
      rw [hk1 k hki hkj]
    have hlt1 : meas H0 hF Γ1 < meas H0 hF Γ := by
      by_cases hs : ev φ (Γ1.1 j) < ev φ (Γ.1 j)
      · exact meas_lt H0 hF hle1 hH hs
      · have hs' : ev φ (Γ1.1 i) < ev φ (Γ.1 i) := by
          by_contra hc
          have e1 : ev φ (Γ1.1 i) = ev φ (Γ.1 i) := le_antisymm (hle1 i) (not_lt.1 hc)
          have e2 : ev φ (Γ1.1 j) = ev φ (Γ.1 j) := le_antisymm (hle1 j) (not_lt.1 hs)
          unfold IsThick at ht
          rw [← hi1, ← hj1, e1, e2] at ht
          have := mul_pos (Γ.2.pos i).2 (Γ.2.pos j).2
          linarith
        exact meas_lt H0 hF hle1 hH hs'
    obtain ⟨Γ', c, t, d, s, hrun, -⟩ := ihN _ (hN ▸ hlt1) Γ1 rfl
      (fun k => (hle1 k).trans (hH k))
    have hthick : (sys B φ).thick I Γ Γ1 := ⟨i, hi, j, hj, ⟨hij, hα, hlt⟩, ht, rfl⟩
    refine ⟨Γ', c + 1, t + 1, d, false, .thick hthick hrun, Or.inr ?_⟩
    exact lt_of_le_of_lt (meas_le H0 hF (call_frame hB hgen hw0 hP hrun).2) (hN ▸ hlt1)
  · -- an episode
    have hIne : I.Nonempty := by obtain ⟨i, hi, -⟩ := hpos; exact ⟨i, hi⟩
    obtain ⟨y, hy, htop⟩ := Finset.exists_max_image I (fun k => ev φ (Γ.1 k)) hIne
    have hcard : 2 ≤ I.card := by
      obtain ⟨i, hi, j, hj, hij, -⟩ := hpos
      exact Finset.one_lt_card.2 ⟨i, hi, j, hj, hij⟩
    have hlt : (I.erase y).card < m := by rw [Finset.card_erase_of_mem hy]; omega
    obtain ⟨Γ1, c1, t1, d1, s1, hsub, hprog⟩ := ihI _ hlt (I.erase y) rfl Γ hH
    obtain ⟨hfr1, hle1⟩ := call_frame hB hgen hw0 hP hsub
    have hH1 : ∀ k, ev φ (Γ1.1 k) ≤ H0 := fun k => (hle1 k).trans (hH k)
    have hyS : y ∉ I.erase y := Finset.notMem_erase y I
    obtain ⟨Lp, g, hg0, hplay, hst⟩ := exists_maxplay hm hmle (I.erase y) y Γ1
    have hT := tpos_of_stuck hB hgen hyS hst
    -- the play changes only `y` and never raises heights
    have hgfr : ∀ t, t ≤ Lp → (∀ k, k ≠ y → (g t).1 k = Γ1.1 k) ∧ ev φ ((g t).1 y) ≤ ev φ (Γ1.1 y) := by
      intro t
      induction t with
      | zero => intro _; rw [hg0]; exact ⟨fun _ _ => rfl, le_rfl⟩
      | succ t ih =>
        intro ht
        obtain ⟨f1, f2⟩ := fire_frame (hplay t (by omega))
        obtain ⟨g1, g2⟩ := ih (by omega)
        exact ⟨fun k hk => (f1 k hk).trans (g1 k hk), f2.trans g2⟩
    set Γ2 := g Lp
    have hle2 : ∀ k, ev φ (Γ2.1 k) ≤ ev φ (Γ1.1 k) := fun k => by
      by_cases hk : k = y
      · subst hk; exact (hgfr Lp le_rfl).2
      · rw [(hgfr Lp le_rfl).1 k hk]
    have hH2 : ∀ k, ev φ (Γ2.1 k) ≤ H0 := fun k => (hle2 k).trans (hH1 k)
    set kk : ℕ := if Lp = 0 then 0 else 1
    have hred : (sys B φ).red (I.erase y) y Γ1 Γ2 kk := by
      refine ⟨?_, hT⟩
      by_cases hL : Lp = 0
      · simp only [kk, if_pos hL]
        have : Γ2 = Γ1 := by simp only [Γ2, hL, hg0]
        rw [this]; exact .zero _
      · simp only [kk, if_neg hL]
        have := play_tg Lp (by omega) hplay
        rw [hg0] at this
        exact .succ this (.zero _)
    have hkk : kk ≤ 1 := by simp only [kk]; split_ifs <;> omega
    -- progress
    have hprog2 : meas H0 hF Γ2 < meas H0 hF Γ := by
      rcases hprog with he | hlt1
      · by_cases hL : Lp = 0
        · exfalso
          have hΓ2 : Γ2 = Γ := by simp only [Γ2, hL, hg0, he]
          have hst' : Stuck (I.erase y) y Γ := by rw [← hΓ2]; simpa [Γ2, hL] using hst
          have hdone := hsub.end_done
          rw [he] at hdone
          obtain ⟨σ, hσ, hpσ⟩ : ∃ σ ∈ I.erase y, 0 < bil (cartan B) (Γ.1 y) (Γ.1 σ) := by
            obtain ⟨i, hi, j, hj, hij, hp⟩ := hpos
            by_cases hiy : i = y
            · subst hiy; exact ⟨j, Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩, hp⟩
            by_cases hjy : j = y
            · subst hjy; exact ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, by rw [bil_comm hS]; exact hp⟩
            exact absurd ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, j, Finset.mem_erase.2 ⟨hjy, hj⟩, hij, hp⟩
              hdone
          have hσy : σ ≠ y := (Finset.mem_erase.1 hσ).1
          have hσI : σ ∈ I := (Finset.mem_erase.1 hσ).2
          have hge : ev φ (Γ.1 y) ≤ (bil (cartan B) (Γ.1 y) (Γ.1 σ) : ℝ) * ev φ (Γ.1 σ) := by
            by_contra hc; push Not at hc
            exact hst' _ (fire_exists hB hgen hσ hσy hpσ hc)
          have hz := Γ.2.pos σ
          have hx := Γ.2.pos y
          have hxz : Γ.1 y ≠ Γ.1 σ := ne_of_unimod Γ.2.unimod (Ne.symm hσy)
          have hne := heights_ne hB hw0 hP hgen hz hx (Ne.symm hxz) hpσ
          have hsl : ev φ (Γ.1 σ) < ev φ (Γ.1 y) := lt_of_le_of_ne (htop σ hσI) hne
          have hroot : IsRealRoot (cartan B) (Γ.1 y - bil (cartan B) (Γ.1 y) (Γ.1 σ) • Γ.1 σ) := by
            have := (hz.1.reflMat_isW hS).isRealRoot hx.1
            rwa [reflMat_mulVec, bil_comm hS] at this
          have hev : ev φ (Γ.1 y - bil (cartan B) (Γ.1 y) (Γ.1 σ) • Γ.1 σ) =
              ev φ (Γ.1 y) - bil (cartan B) (Γ.1 y) (Γ.1 σ) * ev φ (Γ.1 σ) := by
            simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
          have hneg : ev φ (Γ.1 y) - bil (cartan B) (Γ.1 y) (Γ.1 σ) * ev φ (Γ.1 σ) < 0 := by
            have h0 := hgen _ hroot
            rw [hev] at h0
            exact lt_of_le_of_ne (by linarith) h0
          have hp' : 0 < bil (cartan B) (Γ.1 σ) (Γ.1 y) := by rw [bil_comm hS]; exact hpσ
          exact hth ⟨σ, hσI, y, hy, ⟨hσy, hp', hsl⟩,
            thick_of_case2 hB hgen hw0 hP hz hx (Ne.symm hxz) hpσ hsl hneg⟩
        · have hstrict : ev φ (Γ2.1 y) < ev φ (Γ1.1 y) := by
            have h1 := fire_drop hmle (hplay 0 (by omega))
            rw [hg0] at h1
            have h2 := (hgfr Lp le_rfl).2
            have h3 : ev φ (Γ2.1 y) ≤ ev φ ((g 1).1 y) := by
              obtain ⟨-, h⟩ : (∀ k, k ≠ y → (g Lp).1 k = (g 1).1 k) ∧
                  ev φ ((g Lp).1 y) ≤ ev φ ((g 1).1 y) := by
                have key : ∀ t, 1 ≤ t → t ≤ Lp → (∀ k, k ≠ y → (g t).1 k = (g 1).1 k) ∧
                    ev φ ((g t).1 y) ≤ ev φ ((g 1).1 y) := by
                  intro t ht1 htL
                  induction t, ht1 using Nat.le_induction with
                  | base => exact ⟨fun _ _ => rfl, le_rfl⟩
                  | succ t ht ih =>
                    obtain ⟨f1, f2⟩ := fire_frame (hplay t (by omega))
                    obtain ⟨g1, g2⟩ := ih (by omega)
                    exact ⟨fun k hk => (f1 k hk).trans (g1 k hk), f2.trans g2⟩
                exact key Lp (by omega) le_rfl
              exact h
            linarith
          rw [he] at hstrict hle2
          exact meas_lt H0 hF hle2 hH hstrict
      · exact lt_of_le_of_lt (meas_le H0 hF hle2) hlt1
    obtain ⟨Γ3, c2, t2, d2, s2, hrest, -⟩ := ihN _ (hN ▸ hprog2) Γ2 rfl hH2
    refine ⟨Γ3, c1 + kk + c2, t1 + t2, d1 + d2 + if s2 then 1 else 0, true,
      .episode hpos hth htop hy hcard hsub hred (by simpa using hkk) hrest, Or.inr ?_⟩
    exact lt_of_le_of_lt (meas_le H0 hF (call_frame hB hgen hw0 hP hrest).2) (hN ▸ hprog2)

omit hgen hm hmle in
/-- **The end of ACCEL-R is `Π_φ`.** -/
theorem accel_end {U : ℕ → ℕ} {Γ Γ' : St B φ} {c t d : ℕ} {s : Bool}
    (h : Call (sys B φ) U Finset.univ Γ Γ' c t d s) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i) := by
  have hdone := h.end_done
  refine dyer_simple_system hB hw0 Γ'.1 (fun i => (Γ'.2.pos i).1)
    (fun i => hP ▸ Γ'.2.pos i) (fun i j hij => ?_) Γ'.2.gen Γ'.2.unimod
  by_contra hc; push Not at hc
  exact hdone ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hij, hc⟩

/-- **ACCEL-R runs to completion and ends at `Π_φ`.** -/
theorem accel_run (Γ : St B φ) (hH : ∀ i, ev φ (Γ.1 i) ≤ H0) :
    ∃ (Γ' : St B φ) (c t d : ℕ) (s : Bool), Call (sys B φ) (fun _ => 1) Finset.univ Γ Γ' c t d s ∧
      ∃ π : Equiv.Perm (Fin n), ∀ i, Γ'.1 i = w0 *ᵥ simple (π i) := by
  obtain ⟨Γ', c, t, d, s, h, -⟩ := accel_exists hB hgen hw0 hP hm hmle H0
    (finite_low hw0 hP H0) Finset.univ Γ hH
  exact ⟨Γ', c, t, d, s, h, accel_end hB hw0 hP h⟩

end Term

end Accel

end QuiverMutation

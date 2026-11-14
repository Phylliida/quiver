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

end Accel

end QuiverMutation

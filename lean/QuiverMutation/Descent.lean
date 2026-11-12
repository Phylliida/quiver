import QuiverMutation.NoStuck
import QuiverMutation.TheoremA

/-!
# The descent (writeup Algorithm 2 `Descent`, Proposition `descent`)

A descent step replaces `γ_i` by `±(γ_i - α γ_j)`, `α = (γ_i, γ_j) > 0`, when this lowers the height
`φ(γ_i)`, and normalizes the sign so that the height stays positive. We model the algorithm as a
relation `DStep` (any choice of the pair is allowed, not only the one maximizing the decrease).

For a generic functional `φ` with finite inversion set and a start inside `P_φ` (unimodular, with
reflections generating `W`):
* every descent terminates (`descent_terminates`): the heights only decrease and stay in the finite
  set of roots of `P_φ` below the initial heights;
* a terminal state is obtuse (`terminal_obtuse`, by Lemma `nostuck`), hence equal to the simple
  system of `P_φ` (`descent_terminal`, by Deodhar–Dyer).

`dstep_transport` moves descents along an isometry, which is how the algorithm (working with the
companion `U(B, σ)`) is compared with `B⁰` at a seed order.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- Normalize the sign so that the height is nonnegative. -/
noncomputable def normPos (φ : Fin n → ℝ) (v : Vec n) : Vec n := if ev φ v < 0 then -v else v

lemma ev_normPos (φ : Fin n → ℝ) (v : Vec n) : ev φ (normPos φ v) = |ev φ v| := by
  unfold normPos; split_ifs with h
  · rw [ev_neg, abs_of_neg h]
  · rw [abs_of_nonneg (not_lt.1 h)]

lemma normPos_eq (φ : Fin n → ℝ) (v : Vec n) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ normPos φ v = ε • v := by
  unfold normPos; split_ifs
  · exact ⟨-1, Or.inr rfl, by simp⟩
  · exact ⟨1, Or.inl rfl, by simp⟩

/-- One step of the descent for the form `S` and the functional `φ`. -/
inductive DStep (S : Mat n) (φ : Fin n → ℝ) : (Fin n → Vec n) → (Fin n → Vec n) → Prop
  | step (Γ : Fin n → Vec n) (i j : Fin n) (hij : i ≠ j) (hα : 0 < bil S (Γ i) (Γ j))
      (hdec : |ev φ (Γ i) - bil S (Γ i) (Γ j) * ev φ (Γ j)| < ev φ (Γ i)) :
      DStep S φ Γ (Function.update Γ i (normPos φ (Γ i - bil S (Γ i) (Γ j) • Γ j)))

/-- The invariant of the descent on the side of `B⁰`. -/
structure DInv (B : Mat n) (φ : Fin n → ℝ) (Γ : Fin n → Vec n) : Prop where
  pos : ∀ i, Γ i ∈ PosSys B φ
  unimod : IsUnit (colMat Γ).det
  gen : ∀ k, IsWgen (cartan B) Γ (reflMat (cartan B) (simple k))

lemma colMat_update (Γ : Fin n → Vec n) (i : Fin n) (x : Vec n) :
    colMat (Function.update Γ i x) = (colMat Γ).updateCol i x := by
  ext r c
  by_cases h : c = i
  · subst h; simp [colMat, updateCol_apply]
  · simp [colMat, updateCol_apply, h, Function.update_of_ne h]

lemma ne_of_unimod {Γ : Fin n → Vec n} (h : IsUnit (colMat Γ).det) {i j : Fin n} (hij : i ≠ j) :
    Γ i ≠ Γ j := by
  intro e
  have : (colMat Γ).det = 0 := det_zero_of_column_eq hij (fun k => by simp [colMat, e])
  rw [this] at h; exact not_isUnit_zero h

section Inv

variable {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ)
include hB hgen

/-- The descent step preserves the invariant. -/
lemma DStep.inv {Γ Γ' : Fin n → Vec n} (h : DStep (cartan B) φ Γ Γ') (hinv : DInv B φ Γ) :
    DInv B φ Γ' := by
  have hS := isCartanLike_cartan hB
  cases h with
  | step i j hij hα hdec =>
    set α := bil (cartan B) (Γ i) (Γ j)
    set x := Γ i - α • Γ j
    have hrefl : reflMat (cartan B) (Γ j) *ᵥ Γ i = x := by
      rw [reflMat_mulVec, bil_comm hS]
    obtain ⟨ε, hε, hnx⟩ := normPos_eq φ x
    have hxroot : IsRealRoot (cartan B) x := by
      rw [← hrefl]; exact ((hinv.pos j).1.reflMat_isW hS).isRealRoot (hinv.pos i).1
    refine ⟨fun l => ?_, ?_, fun k => ?_⟩
    · by_cases hl : l = i
      · subst hl
        rw [Function.update_self]
        refine ⟨?_, ?_⟩
        · rw [hnx]; exact smul_pm_isRealRoot hS hε hxroot
        · rw [ev_normPos]; exact abs_pos.2 (hgen x hxroot)
      · rw [Function.update_of_ne hl]; exact hinv.pos l
    · rw [colMat_update, hnx]
      rw [det_updateCol_smul]
      have : (colMat Γ).updateCol i x = (colMat Γ).updateCol i (fun k => colMat Γ k i + (-α) • colMat Γ k j) := by
        congr 1; ext k; simp [x, colMat, sub_eq_add_neg]
      rw [this, det_updateCol_add_smul_self _ hij]
      rcases hε with rfl | rfl
      · simpa using hinv.unimod
      · simpa using hinv.unimod
    · -- generation: `s_{γ_i} = s_{γ'_j} s_{γ'_i} s_{γ'_j}`
      set Γ' := Function.update Γ i (normPos φ x)
      have hj' : Γ' j = Γ j := by simp [Γ', Function.update_of_ne (Ne.symm hij)]
      have hi' : Γ' i = ε • x := by simp [Γ', hnx]
      have hsj : IsW (cartan B) (reflMat (cartan B) (Γ j)) := (hinv.pos j).1.reflMat_isW hS
      have hjj : bil (cartan B) (Γ j) (Γ j) = 2 := (hinv.pos j).1.bil_self hS
      have hinvj := reflMat_mul_self hjj
      have hγi : Γ i = ε • (reflMat (cartan B) (Γ' j) *ᵥ Γ' i) := by
        rw [hj', hi', mulVec_smul, ← hrefl, mulVec_mulVec, hinvj, one_mulVec, smul_smul]
        rcases hε with rfl | rfl <;> simp
      have hsi : IsWgen (cartan B) Γ' (reflMat (cartan B) (Γ i)) := by
        rw [hγi]
        rcases hε with rfl | rfl
        · rw [one_smul, reflMat_mulVec_conj hS (hj' ▸ hsj) (hj' ▸ hinvj) (hj' ▸ hinvj)]
          exact ((IsWgen.gen j).comp (IsWgen.gen i)).comp (IsWgen.gen j)
        · rw [neg_one_smul, reflMat_neg,
            reflMat_mulVec_conj hS (hj' ▸ hsj) (hj' ▸ hinvj) (hj' ▸ hinvj)]
          exact ((IsWgen.gen j).comp (IsWgen.gen i)).comp (IsWgen.gen j)
      refine (hinv.gen k).induction_mem .one (fun _ _ h1 h2 => h1.comp h2) fun l => ?_
      by_cases hl : l = i
      · subst hl; exact hsi
      · have : Γ' l = Γ l := by simp [Γ', Function.update_of_ne hl]
        rw [← this]; exact IsWgen.gen l

lemma DStep.ev_le {Γ Γ' : Fin n → Vec n} (h : DStep (cartan B) φ Γ Γ') (l : Fin n) :
    ev φ (Γ' l) ≤ ev φ (Γ l) := by
  cases h with
  | step i j hij hα hdec =>
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, ev_normPos]
      have : ev φ (Γ l - bil (cartan B) (Γ l) (Γ j) • Γ j) =
          ev φ (Γ l) - bil (cartan B) (Γ l) (Γ j) * ev φ (Γ j) := by
        rw [sub_eq_add_neg, ← neg_smul, ev_add, ev_smul]; push_cast; ring
      rw [this]; exact hdec.le
    · rw [Function.update_of_ne hl]

lemma DStep.sum_lt {Γ Γ' : Fin n → Vec n} (h : DStep (cartan B) φ Γ Γ') :
    ∑ l, ev φ (Γ' l) < ∑ l, ev φ (Γ l) := by
  have hle := fun l => h.ev_le hB hgen l
  cases h with
  | step i j hij hα hdec =>
    refine Finset.sum_lt_sum (fun l _ => hle l) ⟨i, Finset.mem_univ _, ?_⟩
    rw [Function.update_self, ev_normPos]
    have : ev φ (Γ i - bil (cartan B) (Γ i) (Γ j) • Γ j) =
        ev φ (Γ i) - bil (cartan B) (Γ i) (Γ j) * ev φ (Γ j) := by
      rw [sub_eq_add_neg, ← neg_smul, ev_add, ev_smul]; push_cast; ring
    rw [this]; exact hdec

end Inv

/-- **Termination of the descent.** -/
theorem descent_terminates {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ)
    (hfin : (InvSet B φ).Finite) (chain : ℕ → (Fin n → Vec n)) (hinv0 : DInv B φ (chain 0))
    (hstep : ∀ k, DStep (cartan B) φ (chain k) (chain (k + 1))) : False := by
  have hinv : ∀ k, DInv B φ (chain k) := by
    intro k; induction k with
    | zero => exact hinv0
    | succ k ih => exact (hstep k).inv hB hgen ih
  set H0 := ∑ l, ev φ (chain 0 l)
  have hle : ∀ k l, ev φ (chain k l) ≤ H0 := by
    intro k l
    have : ev φ (chain k l) ≤ ev φ (chain 0 l) := by
      induction k with
      | zero => exact le_refl _
      | succ k ih => exact ((hstep k).ev_le hB hgen l).trans ih
    exact this.trans (Finset.single_le_sum (f := fun l => ev φ (chain 0 l))
      (fun l _ => ((hinv0.pos l).2).le) (Finset.mem_univ l))
  obtain ⟨w, hw, hwpos, hP⟩ := tits hB _ φ hgen hfin rfl
  have hF := finite_posSys_le hwpos hP H0
  have hstates : Set.range chain ⊆ Set.pi Set.univ (fun _ => {v | v ∈ PosSys B φ ∧ ev φ v ≤ H0}) := by
    rintro _ ⟨k, rfl⟩ l -
    exact ⟨(hinv k).pos l, hle k l⟩
  have hanti : StrictAnti fun k => ∑ l, ev φ (chain k l) :=
    strictAnti_nat_of_succ_lt fun k => (hstep k).sum_lt hB hgen
  have hinj : Function.Injective chain := fun a b hab => hanti.injective (by simp only [hab])
  exact Set.infinite_range_of_injective hinj ((Set.Finite.pi (fun _ => hF)).subset hstates)

/-- A terminal state of the descent is obtuse (Lemma `nostuck`). -/
theorem terminal_obtuse {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ)
    (hfin : (InvSet B φ).Finite) {Γ : Fin n → Vec n} (hinv : DInv B φ Γ)
    (hterm : ∀ Γ', ¬ DStep (cartan B) φ Γ Γ') :
    ∀ i j, i ≠ j → bil (cartan B) (Γ i) (Γ j) ≤ 0 := by
  have hS := isCartanLike_cartan hB
  intro i j hij
  by_contra hpos
  push Not at hpos
  rcases nostuck hB hgen hfin (hinv.pos i) (hinv.pos j) (ne_of_unimod hinv.unimod hij) hpos with
    h | h
  · exact hterm _ (.step Γ i j hij hpos h)
  · have hc : bil (cartan B) (Γ j) (Γ i) = bil (cartan B) (Γ i) (Γ j) := bil_comm hS _ _
    exact hterm _ (.step Γ j i (Ne.symm hij) (hc ▸ hpos) (by rw [hc]; exact h))

/-- **The output of the descent** is the simple system of `P_φ` (Deodhar–Dyer). -/
theorem descent_terminal {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ)
    (hfin : (InvSet B φ).Finite) {Γ : Fin n → Vec n} (hinv : DInv B φ Γ)
    (hterm : ∀ Γ', ¬ DStep (cartan B) φ Γ Γ') :
    ∃ (w : Mat n) (π : Equiv.Perm (Fin n)), IsW (cartan B) w ∧ PosSys B φ = WPos B w ∧
      ∀ i, Γ i = w *ᵥ simple (π i) := by
  obtain ⟨w, hw, -, hP⟩ := tits hB _ φ hgen hfin rfl
  obtain ⟨π, hπ⟩ := dyer_simple_system hB hw Γ (fun i => (hinv.pos i).1)
    (fun i => hP ▸ hinv.pos i) (terminal_obtuse hB hgen hfin hinv hterm) hinv.gen hinv.unimod
  exact ⟨w, π, hw, hP, hπ⟩

/-! ### Transport along an isometry -/

/-- A descent step for `(S, ψ)` maps to a descent step for `(S₀, φ₀)` along an isometry `L`
(`Lᵀ S₀ L = S`) when `ψ = c (φ₀ ∘ L)` with `c > 0`. -/
lemma dstep_transport {S S0 L : Mat n} (hL : Lᵀ * S0 * L = S) {φ0 ψ : Fin n → ℝ} {c : ℝ}
    (hc : 0 < c) (hψ : ∀ v, ev ψ v = c * ev φ0 (L *ᵥ v)) {Γ Γ' : Fin n → Vec n}
    (h : DStep S ψ Γ Γ') : DStep S0 φ0 (fun i => L *ᵥ Γ i) (fun i => L *ᵥ Γ' i) := by
  have hbil : ∀ x y, bil S x y = bil S0 (L *ᵥ x) (L *ᵥ y) := by
    intro x y; rw [bil_mulVec_mulVec, hL]
  have hnorm : ∀ v, L *ᵥ normPos ψ v = normPos φ0 (L *ᵥ v) := by
    intro v; unfold normPos
    have : ev ψ v < 0 ↔ ev φ0 (L *ᵥ v) < 0 := by
      rw [hψ]; constructor
      · intro h'; by_contra h''; push Not at h''; nlinarith
      · intro h'; nlinarith
    by_cases h1 : ev φ0 (L *ᵥ v) < 0
    · rw [if_pos (this.2 h1), if_pos h1, mulVec_neg]
    · rw [if_neg (fun h2 => h1 (this.1 h2)), if_neg h1]
  cases h with
  | step i j hij hα hdec =>
    have e : (fun l => L *ᵥ Function.update Γ i (normPos ψ (Γ i - bil S (Γ i) (Γ j) • Γ j)) l) =
        Function.update (fun l => L *ᵥ Γ l) i
          (normPos φ0 ((L *ᵥ Γ i) - bil S0 (L *ᵥ Γ i) (L *ᵥ Γ j) • (L *ᵥ Γ j))) := by
      ext1 l
      by_cases hl : l = i
      · subst hl; simp only [Function.update_self, hnorm, mulVec_sub, mulVec_smul, hbil]
      · simp only [Function.update_of_ne hl]
    rw [e]
    refine .step _ i j hij (by rw [← hbil]; exact hα) ?_
    rw [← hbil]
    rw [hψ, hψ] at hdec
    have h1 : |c * ev φ0 (L *ᵥ Γ i) - (bil S (Γ i) (Γ j) : ℝ) * (c * ev φ0 (L *ᵥ Γ j))| =
        c * |ev φ0 (L *ᵥ Γ i) - (bil S (Γ i) (Γ j) : ℝ) * ev φ0 (L *ᵥ Γ j)| := by
      rw [show c * |ev φ0 (L *ᵥ Γ i) - (bil S (Γ i) (Γ j) : ℝ) * ev φ0 (L *ᵥ Γ j)| =
          |c * (ev φ0 (L *ᵥ Γ i) - (bil S (Γ i) (Γ j) : ℝ) * ev φ0 (L *ᵥ Γ j))| by
        rw [abs_mul, abs_of_pos hc]]
      congr 1; ring
    rw [h1] at hdec
    exact lt_of_mul_lt_mul_left hdec hc.le

end QuiverMutation

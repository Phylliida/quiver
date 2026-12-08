import QuiverMutation.PAIndep.Ord
import QuiverMutation.PAIndep.Syntax

/-!
# Term values and the ordinal lift for bounded quantifiers with term bounds

`docs/formalization-survey/mira2/BLUEPRINT.md`, §4 file 8 (support).

* `iterSP D k = stepParam^D k` and `val_le_iterSP`: a term of depth `D` takes values `≤ iterSP D k` under an
  assignment with values `≤ k`;
* `E0.shift α = ω·α` (exponents `e ↦ 1+e`) and `E0.lift d α = ω·α + (d+1)`;
* `E0.F_lift_step`: for `β < α`, `F (lift d β) x ≤ F (lift d α) k` whenever `x ≤ iterSP (d+1) k` and
  `N(β) ≤ iterSP d k` — the room needed to bound witnesses below bounded quantifiers `∀ x < t` with term
  bounds (the role of `liftOrd` in Mira-Cult/math, `CutElim/OrdinalProps.lean`; our formulation and proofs).
-/

namespace PAIndep

/-! ### Iterated parameter steps and term values -/

/-- Iterated `stepParam`. -/
def iterSP : ℕ → ℕ → ℕ
  | 0, k => k
  | D + 1, k => E0.stepParam (iterSP D k)

theorem le_iterSP (k : ℕ) : ∀ D, k ≤ iterSP D k
  | 0 => le_rfl
  | D + 1 => (le_iterSP k D).trans (E0.le_stepParam _)

theorem iterSP_mono (k : ℕ) {D D' : ℕ} (h : D ≤ D') : iterSP D k ≤ iterSP D' k := by
  induction D' with
  | zero => rw [Nat.le_zero.1 h]
  | succ D' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · exact (ih (Nat.lt_succ_iff.1 h')).trans (E0.le_stepParam _)
    · rw [h']

theorem iterSP_mono_k {k k' : ℕ} (h : k ≤ k') : ∀ D, iterSP D k ≤ iterSP D k'
  | 0 => h
  | D + 1 => E0.stepParam_mono (iterSP_mono_k h D)

theorem iterSP_succ' (k : ℕ) : ∀ m, iterSP (m + 1) k = iterSP m (E0.stepParam k)
  | 0 => rfl
  | m + 1 => by rw [iterSP, iterSP_succ' k m]; rfl

/-- Depth of a term. -/
def tdepth : Tm → ℕ
  | .var _ => 0
  | .zero => 0
  | .succ t => tdepth t + 1
  | .add t u => max (tdepth t) (tdepth u) + 1
  | .mul t u => max (tdepth t) (tdepth u) + 1

theorem val_le_iterSP {k : ℕ} (hk : 1 ≤ k) {ρ : ℕ → ℕ} (hρ : ∀ v, ρ v ≤ k) :
    ∀ t : Tm, t.val ρ ≤ iterSP (tdepth t) k
  | .var i => hρ i
  | .zero => Nat.zero_le _
  | .succ t => by
      have h := val_le_iterSP hk hρ t
      have h1 := (le_iterSP k (tdepth t))
      simp only [Tm.val_succ, tdepth, iterSP, E0.stepParam]; nlinarith
  | .add t u => by
      have h1 := (val_le_iterSP hk hρ t).trans (iterSP_mono k (le_max_left (tdepth t) (tdepth u)))
      have h2 := (val_le_iterSP hk hρ u).trans (iterSP_mono k (le_max_right (tdepth t) (tdepth u)))
      simp only [Tm.val_add, tdepth, iterSP, E0.stepParam]; nlinarith
  | .mul t u => by
      have h1 := (val_le_iterSP hk hρ t).trans (iterSP_mono k (le_max_left (tdepth t) (tdepth u)))
      have h2 := (val_le_iterSP hk hρ u).trans (iterSP_mono k (le_max_right (tdepth t) (tdepth u)))
      simp only [Tm.val_mul, tdepth, iterSP, E0.stepParam]
      have := Nat.mul_le_mul h1 h2
      nlinarith

/-! ### `ω·α` on Cantor normal forms -/

namespace CNF

/-- `1 + e`. -/
def onePlus : CNF → CNF
  | zero => one
  | term zero n a => term zero (n + 1) a
  | term (term f p b) n a => term (term f p b) n a

/-- `ω·α`: every exponent `e` becomes `1 + e`. -/
def shift : CNF → CNF
  | zero => zero
  | term e n a => term (onePlus e) n (shift a)

theorem onePlus_ne_zero : ∀ e : CNF, onePlus e ≠ zero
  | zero => by simp [onePlus, one]
  | term zero n a => by simp [onePlus]
  | term (term f p b) n a => by simp [onePlus]

theorem NF.onePlus : ∀ {e : CNF}, NF e → NF (CNF.onePlus e)
  | zero, _ => .cons .nil .nil trivial
  | term zero n a, h => by
      rw [h.expLt.eq_zero_of_zero]; exact .cons .nil .nil trivial
  | term (term f p b) n a, h => h

theorem onePlus_lt : ∀ {e e' : CNF}, NF e → NF e' → lt e e' → lt (onePlus e) (onePlus e')
  | zero, zero, _, _, h => absurd h (lt_irrefl _)
  | zero, term zero n' a', _, _, _ => .inr ⟨rfl, .inl (Nat.succ_pos n')⟩
  | zero, term (term f p b) n' a', _, _, _ => .inl trivial
  | term .., zero, _, _, h => absurd h (not_lt_zero _)
  | term zero n a, term zero n' a', he, he', h => by
      rw [he.expLt.eq_zero_of_zero, he'.expLt.eq_zero_of_zero] at *
      rcases h with h | ⟨-, h | ⟨rfl, h⟩⟩
      · exact absurd h (lt_irrefl _)
      · exact .inr ⟨rfl, .inl (by omega)⟩
      · exact absurd h (lt_irrefl _)
  | term zero n a, term (term f p b) n' a', _, _, _ => .inl trivial
  | term (term f p b) n a, term zero n' a', _, _, h => by
      rcases h with h | ⟨h, -⟩
      · exact absurd h (not_lt_zero _)
      · exact absurd h (by simp)
  | term (term f p b) n a, term (term f' p' b') n' a', _, _, h => h

theorem expLt_shift {a e : CNF} (ha : NF a) (he : NF e) (h : ExpLt a e) : ExpLt (shift a) (onePlus e) := by
  cases a with
  | zero => trivial
  | term f m c => exact onePlus_lt ha.exp he h

theorem NF.shift : ∀ {α : CNF}, NF α → NF (CNF.shift α)
  | zero, _ => .nil
  | term e n a, h => .cons h.exp.onePlus h.tail.shift (expLt_shift h.tail h.exp h.expLt)

theorem norm_onePlus_le : ∀ e : CNF, norm (onePlus e) ≤ norm e + 1
  | zero => by simp [onePlus, one, norm_term]
  | term zero n a => by simp only [onePlus, norm_term, norm_zero]; omega
  | term (term f p b) n a => by simp only [onePlus]; omega

theorem norm_shift_le : ∀ α : CNF, norm (shift α) ≤ norm α + 1
  | zero => by simp [shift]
  | term e n a => by
      have h1 := norm_onePlus_le e
      have h2 := norm_shift_le a
      simp only [shift, norm_term]; omega

/-- `α + m` on raw terms. -/
def addN (γ : CNF) : ℕ → CNF
  | 0 => γ
  | m + 1 => succ (addN γ m)

theorem addN_term {e : CNF} (he : e ≠ zero) (n : ℕ) (a : CNF) :
    ∀ m, addN (term e n a) m = term e n (addN a m)
  | 0 => rfl
  | m + 1 => by rw [addN, addN_term he n a m, addN]; simp [succ, he]

theorem addN_zero : ∀ m, addN zero m = ofNat m
  | 0 => rfl
  | m + 1 => by rw [addN, addN_zero m, succ_ofNat]

/-- `ω·β + m < ω·α` for `β < α`. -/
theorem addN_shift_lt (m : ℕ) : ∀ {β α : CNF}, NF β → NF α → lt β α → lt (addN (shift β) m) (shift α)
  | zero, zero, _, _, h => absurd h (lt_irrefl _)
  | zero, term e' n' a', _, _, _ => by
      rw [show shift zero = zero from rfl, addN_zero]
      cases m with
      | zero => trivial
      | succ m => exact .inl (lt_zero_iff_ne.2 (onePlus_ne_zero e'))
  | term .., zero, _, _, h => absurd h (not_lt_zero _)
  | term e n a, term e' n' a', hβ, hα, h => by
      simp only [shift]
      rw [addN_term (onePlus_ne_zero e)]
      rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
      · exact .inl (onePlus_lt hβ.exp hα.exp h)
      · exact .inr ⟨rfl, .inl h⟩
      · exact .inr ⟨rfl, .inr ⟨rfl, addN_shift_lt m hβ.tail hα.tail h⟩⟩

end CNF

namespace E0

open CNF

/-- `ω·α`. -/
def shift (α : E0) : E0 := ⟨CNF.shift α.1, α.2.shift⟩

theorem addNat_val (γ : E0) : ∀ m, (addNat γ m).1 = addN γ.1 m
  | 0 => rfl
  | m + 1 => by
      show CNF.succ (addNat γ m).1 = CNF.succ (addN γ.1 m)
      rw [addNat_val γ m]

theorem addNat_shift_lt {β α : E0} (h : β < α) (m : ℕ) : addNat (shift β) m < shift α := by
  show CNF.lt (addNat (shift β) m).1 (CNF.shift α.1)
  rw [addNat_val]; exact addN_shift_lt m β.2 α.2 h

theorem shift_pos {α : E0} (h : 0 < α) : 0 < shift α := by
  rw [pos_iff] at *
  obtain ⟨α, hα⟩ := α
  cases α with
  | zero => exact absurd rfl h
  | term e n a => simp [shift, CNF.shift]

theorem N_shift_le (α : E0) : N (shift α) ≤ N α + 1 := norm_shift_le α.1

/-- The lift `ω·α + (d+1)`. -/
def lift (d : ℕ) (α : E0) : E0 := addNat (shift α) (d + 1)

theorem stepParam_le_iter {δ : E0} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) : stepParam k ≤ (F δ)^[k] k := by
  have hit : ∀ j, (k + 1) * 2 ^ j ≤ (F δ)^[j] k + 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hge : k ≤ (F δ)^[j] k := iter_ge (lt_F δ) j k
      have := two_mul_add_one_le_F hδ (le_trans hk hge)
      rw [pow_succ]; nlinarith
  have h2 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have := hit k
  unfold stepParam; nlinarith

theorem F_succ_ge {δ : E0} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) : F δ (stepParam k) ≤ F (succ δ) k := by
  rw [F_succ, Function.iterate_succ_apply']
  exact F_mono δ (stepParam_le_iter hδ hk)

theorem F_addNat_iter {γ : E0} (hγ : 0 < γ) : ∀ (m : ℕ) {k : ℕ}, 1 ≤ k →
    F γ (iterSP m k) ≤ F (addNat γ m) k
  | 0, _, _ => le_rfl
  | m + 1, k, hk => by
      rw [iterSP_succ']
      refine (F_addNat_iter hγ m (hk.trans (le_stepParam k))).trans ?_
      exact F_succ_ge (_root_.lt_of_lt_of_le hγ (le_addNat γ m)) hk

/-- **Lift step**: the bound at a premise of height `β < α` with parameter `x ≤ iterSP (d+1) k`. -/
theorem F_lift_step {d k x : ℕ} {α β : E0} (hk : d + 2 ≤ k) (h : β < α) (hn : N β ≤ iterSP d k)
    (hx : x ≤ iterSP (d + 1) k) : F (lift d β) x ≤ F (lift d α) k := by
  have hK : iterSP d k ≥ k := le_iterSP k d
  have hNl : N (lift d β) ≤ iterSP (d + 1) k := by
    have h1 : N (lift d β) ≤ N (shift β) + (d + 1) := N_addNat_le (shift β) (d + 1)
    have h2 := N_shift_le β
    show _ ≤ stepParam (iterSP d k)
    unfold stepParam; nlinarith
  have hαpos : 0 < α := _root_.lt_of_le_of_lt (zero_le' β) h
  calc F (lift d β) x ≤ F (lift d β) (iterSP (d + 1) k) := F_mono _ hx
    _ ≤ F (shift α) (iterSP (d + 1) k) := F_le_of_lt (addNat_shift_lt h (d + 1)) hNl
    _ ≤ F (lift d α) k := F_addNat_iter (shift_pos hαpos) (d + 1) (by omega)

end E0

end PAIndep

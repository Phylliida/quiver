import QuiverMutation.Plane.Sound

/-! # When the outer loop of Algorithm 6.2 has enough fuel

Successes and rejections must both stabilize. No assumption that an earlier
sweep terminated at an obtuse system is made. In particular a stationary
crossing by a zero never pays for a restart.
-/
namespace QuiverMutation.Plane
open Matrix
variable {n : ℕ} {sg : Query n} {φ : Fin n → ℝ} {U : Mat n} {J : ℕ}
    {ref b b' : Basis n}

def ExactHeight (sg : Query n) (φ : Fin n → ℝ) := ∀ x, sg x = SignType.sign (ev φ x)
noncomputable def heights (φ : Fin n → ℝ) (b : Basis n) (i : Fin n) := ev φ (b.X i)

lemma ExactHeight.sub (h : ExactHeight sg φ) (x y : Vec n) :
    sg (x-y) ≠ -1 ↔ ev φ y ≤ ev φ x := by
  rw [h, sub_eq_add_neg, ev_add, ev_neg, Ne, sign_eq_neg_one_iff, not_lt]
  exact by constructor <;> intro he <;> linarith

lemma good_spec (h : ExactHeight sg φ) (g : good sg b b' = true) :
    ∀ i, 0 ≤ heights φ b' i ∧ heights φ b' i ≤ heights φ b i := by
  intro i
  have hg := (List.all_eq_true.mp g) i (List.mem_finRange i)
  simp only [decide_eq_true_eq] at hg
  exact ⟨by have := hg.1; rw [h, Ne, sign_eq_neg_one_iff, not_lt] at this; exact this,
    (h.sub _ _).mp hg.2.1⟩

lemma lost_spec (h : ExactHeight sg φ) (l : lost sg ref b' = true) :
    ∃ i, 0 < heights φ ref i ∧ 2 * heights φ b' i ≤ heights φ ref i := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp l
  simp only [decide_eq_true_eq] at hi
  obtain ⟨h1,h2⟩ := hi
  rw [h, sign_eq_one_iff] at h1
  rw [h.sub, ev_smul, Int.cast_ofNat] at h2
  exact ⟨i,h1,h2⟩

structure Safe (φ : Fin n → ℝ) (J : ℕ) (b : Basis n) : Prop where
  box : inBox J b = true
  pos : ∀ i, 0 ≤ heights φ b i

lemma walk_safe (h : ExactHeight sg φ) {t : Fin n} {d reset : Bool} {k : ℕ}
    (sb : Safe φ J b) (le : ∀ i, heights φ b i ≤ heights φ ref i)
    (hw : walk U sg J ref t d k b = some (reset,b')) :
    Safe φ J b' ∧ (∀ i, heights φ b' i ≤ heights φ ref i) ∧ (reset = true → lost sg ref b' = true) := by
  induction k generalizing b with
  | zero => cases hw; exact ⟨sb,le,by simp⟩
  | succ k ih =>
    simp only [walk, bind, Option.bind_eq_some_iff] at hw
    obtain ⟨_, _, _, _, s, _, he⟩ := hw
    split at he
    · cases he
    rename_i hc
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hc
    have hg := good_spec h hc.2
    have hs : Safe φ J s := ⟨hc.1, fun i => (hg i).1⟩
    have hl := fun i => (hg i).2.trans (le i)
    split at he
    · rename_i H; cases he; exact ⟨hs,hl,fun _ => H⟩
    · exact ih hs hl he

lemma epoch_restart (h : ExactHeight sg φ) {k : ℕ} (sb : Safe φ J b)
    (le : ∀ i, heights φ b i ≤ heights φ ref i)
    (he : epoch U sg J ref k b = some (.restart b')) :
    Safe φ J b' ∧ Restart (heights φ ref) (heights φ b') := by
  induction k generalizing b with
  | zero => cases he
  | succ k ih =>
    simp only [epoch] at he
    split at he
    · cases he
    simp only [bind, Option.bind_eq_some_iff] at he
    obtain ⟨⟨reset, s⟩, hs, he⟩ := he
    simp only [sweep, bind, Option.bind_eq_some_iff] at hs
    obtain ⟨⟨_,_⟩,_,hw⟩ := hs
    obtain ⟨safe,hl,hreset⟩ := walk_safe h sb le hw
    cases reset
    · exact ih safe hl he
    · cases he; exact ⟨safe,hl,lost_spec h (hreset rfl)⟩

/-- Every epoch beginning in the coordinate box that restarts consumes at
least one unit of the potential. The left-hand side may equally return `none`. -/
theorem run_stable (h : ExactHeight sg φ) {δ : ℝ} {levels : ℕ}
    (win : ∀ s, Safe φ J s → ∀ i, Window δ levels (heights φ s i))
    (sb : Safe φ J b) (fuel extra : ℕ) (hf : energy δ levels (heights φ b) < fuel) :
    run U sg J (fuel + extra) b = run U sg J fuel b := by
  induction fuel generalizing b with
  | zero => omega
  | succ k ih =>
    rw [Nat.succ_add,run,run]
    cases he : epoch U sg J b (n*(n-1)/2+1) b with
    | none => rfl
    | some res =>
      cases res with
      | done out => rfl
      | restart out =>
        obtain ⟨so,r⟩ := epoch_restart h sb (fun _ => le_rfl) he
        exact ih so (by have := r.lt (win b sb); omega)

/-- In particular the implemented epoch budget is sufficient whenever boxed
nonzero heights have dynamic range at most `2^levels`. -/
theorem run_fuel (h : ExactHeight sg φ) {δ : ℝ} {levels : ℕ}
    (win : ∀ s, Safe φ J s → ∀ i, Window δ levels (heights φ s i))
    (sb : Safe φ J b) (extra : ℕ) :
    run U sg J (1+n*(levels+1) + extra) b = run U sg J (1+n*(levels+1)) b :=
  run_stable h win sb _ _ (by have := energy_le δ levels (heights φ b); omega)

end QuiverMutation.Plane

import QuiverMutation.UGFinitePlay

/-!
# The phase strategy of the UG proof

The height-bounded numbers game on a symmetric GCM `A` with node heights `hα i > 0`: a state is a position
vector `p` and a height `h`. Firing `i` is allowed if `p i > 0` and `p i · hα i < h`. A T-position has all
`p i ≤ 0`, or some `p i > 0` with `h ≤ p i · hα i`.

The strategy keeps a set `P` and a mode. In *macro* mode it fires a positive node of `P` while there is one.
Otherwise it *selects*: it fires a positive node `i` and puts `P := insert i P`; if `A_P` is not positive
semidefinite, the phase ends (`P := ∅`), and otherwise the mode becomes macro. A macro run is a legal play
inside a set with `A_P` PSD, ending when `P` is exhausted or at a T-position.
-/

namespace QuiverMutation

namespace UGStrategy

set_option linter.unusedSectionVars false

open UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positive semidefinite on vectors supported in `P`. -/
def PSDon (A : Matrix ι ι ℤ) (P : Finset ι) : Prop :=
  ∀ x : ι → ℤ, (∀ i, i ∉ P → x i = 0) → 0 ≤ Q A x x

/-- T-positions. -/
def TPos (hα : ι → ℝ) (p : ι → ℤ) (h : ℝ) : Prop :=
  (∀ i, p i ≤ 0) ∨ ∃ i, 0 < p i ∧ h ≤ (p i : ℝ) * hα i

/-- Configurations of the strategy. -/
structure Cfg (ι : Type*) where
  p : ι → ℤ
  h : ℝ
  P : Finset ι
  mac : Bool

variable (A : Matrix ι ι ℤ) (hα : ι → ℝ)

open Classical in
/-- The node fired at a configuration that is not a T-position: in macro mode a positive node of `P` if
there is one, and otherwise a selected positive node. -/
noncomputable def node [Nonempty ι] (c : Cfg ι) : ι :=
  if h : c.mac = true ∧ ∃ j ∈ c.P, 0 < c.p j then Classical.choose h.2
  else if h' : ∃ i, 0 < c.p i then Classical.choose h' else Classical.arbitrary ι

open Classical in
/-- Whether the step at `c` is a selection. -/
noncomputable def isSel (c : Cfg ι) : Prop := ¬ (c.mac = true ∧ ∃ j ∈ c.P, 0 < c.p j)

open Classical in
/-- One step of the strategy (identity at T-positions). -/
noncomputable def step [Nonempty ι] (c : Cfg ι) : Cfg ι :=
  if TPos hα c.p c.h then c
  else
    let i := node c
    let p' := UGCharge.fire A c.p i
    let h' := c.h - (c.p i : ℝ) * hα i
    if isSel c then
      if PSDon A (insert i c.P) then ⟨p', h', insert i c.P, true⟩ else ⟨p', h', ∅, false⟩
    else ⟨p', h', c.P, true⟩

lemma exists_pos_of_not_TPos {p : ι → ℤ} {h : ℝ} (hT : ¬ TPos hα p h) : ∃ i, 0 < p i := by
  by_contra hc; push Not at hc; exact hT (Or.inl hc)

lemma node_pos [Nonempty ι] {c : Cfg ι} (hT : ¬ TPos hα c.p c.h) : 0 < c.p (node c) := by
  classical
  unfold node
  split_ifs with h1 h2
  · exact (Classical.choose_spec h1.2).2
  · exact Classical.choose_spec h2
  · exact absurd (exists_pos_of_not_TPos hα hT) h2

lemma node_allowed [Nonempty ι] {c : Cfg ι} (hT : ¬ TPos hα c.p c.h) :
    (c.p (node c) : ℝ) * hα (node c) < c.h := by
  by_contra hc; push Not at hc
  exact hT (Or.inr ⟨_, node_pos hα hT, hc⟩)

lemma node_mem_of_not_sel [Nonempty ι] {c : Cfg ι} (hs : ¬ isSel c) : node c ∈ c.P := by
  classical
  unfold isSel at hs; push Not at hs
  unfold node; rw [dif_pos hs]
  exact (Classical.choose_spec hs.2).1

lemma step_TPos [Nonempty ι] {c : Cfg ι} (hT : TPos hα c.p c.h) : step A hα c = c := by
  unfold step; rw [if_pos hT]

lemma step_p [Nonempty ι] {c : Cfg ι} (hT : ¬ TPos hα c.p c.h) :
    (step A hα c).p = UGCharge.fire A c.p (node c) := by
  unfold step; rw [if_neg hT]; dsimp only; split_ifs <;> rfl

lemma step_h [Nonempty ι] {c : Cfg ι} (hT : ¬ TPos hα c.p c.h) :
    (step A hα c).h = c.h - (c.p (node c) : ℝ) * hα (node c) := by
  unfold step; rw [if_neg hT]; dsimp only; split_ifs <;> rfl

/-- The run of the strategy from `c₀`. -/
noncomputable def run [Nonempty ι] (c0 : Cfg ι) : ℕ → Cfg ι
  | 0 => c0
  | t + 1 => step A hα (run c0 t)

/-! ### Termination -/

lemma h_drop [Nonempty ι] {m : ℝ} (hm : 0 < m) (hmin : ∀ i, m ≤ hα i) {c : Cfg ι}
    (hT : ¬ TPos hα c.p c.h) : (step A hα c).h ≤ c.h - m := by
  rw [step_h A hα hT]
  have h1 : (1 : ℝ) ≤ c.p (node c) := by exact_mod_cast node_pos hα hT
  have h2 := hmin (node c)
  nlinarith

lemma h_pos [Nonempty ι] {c : Cfg ι} (hc : 0 < c.h) : 0 < (step A hα c).h := by
  by_cases hT : TPos hα c.p c.h
  · rw [step_TPos A hα hT]; exact hc
  · rw [step_h A hα hT]; linarith [node_allowed hα hT]

/-- The run reaches a T-position within `h₀/m` steps. -/
theorem run_terminates [Nonempty ι] {m : ℝ} (hm : 0 < m) (hmin : ∀ i, m ≤ hα i) (c0 : Cfg ι)
    (hc0 : 0 < c0.h) : ∃ T : ℕ, (T : ℝ) * m ≤ c0.h ∧ TPos hα (run A hα c0 T).p (run A hα c0 T).h ∧
      ∀ t < T, ¬ TPos hα (run A hα c0 t).p (run A hα c0 t).h := by
  classical
  have hpos : ∀ t, 0 < (run A hα c0 t).h := by
    intro t; induction t with
    | zero => exact hc0
    | succ t ih => exact h_pos A hα ih
  -- while no T-position is met, the height drops by `m` per step
  have hdrop : ∀ t, (∀ s < t, ¬ TPos hα (run A hα c0 s).p (run A hα c0 s).h) →
      (run A hα c0 t).h ≤ c0.h - t * m := by
    intro t
    induction t with
    | zero => intro _; simp [run]
    | succ t ih =>
      intro hs
      have := ih (fun s hs' => hs s (by omega))
      have := h_drop A hα hm hmin (hs t (Nat.lt_succ_self t))
      show (step A hα (run A hα c0 t)).h ≤ _
      push_cast; linarith
  have hex : ∃ t, TPos hα (run A hα c0 t).p (run A hα c0 t).h := by
    by_contra hno; push Not at hno
    obtain ⟨t, ht⟩ := exists_nat_gt (c0.h / m)
    have := hdrop t (fun s _ => hno s)
    have := hpos t
    have : c0.h < t * m := by rwa [div_lt_iff₀ hm] at ht
    linarith
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩
  have := hdrop (Nat.find hex) (fun s hs => Nat.find_min hex hs)
  have := hpos (Nat.find hex)
  linarith

/-! ### Invariants -/

/-- Reset steps: selections whose new set is not PSD. -/
def IsReset [Nonempty ι] (c : Cfg ι) : Prop :=
  ¬ TPos hα c.p c.h ∧ isSel c ∧ ¬ PSDon A (insert (node c) c.P)

lemma step_nonsel [Nonempty ι] {c : Cfg ι} (hT : ¬ TPos hα c.p c.h) (hs : ¬ isSel c) :
    (step A hα c).P = c.P ∧ (step A hα c).mac = true := by
  unfold step; rw [if_neg hT]; dsimp only; rw [if_neg hs]; exact ⟨rfl, rfl⟩

lemma step_sel_psd [Nonempty ι] {c : Cfg ι} (hT : ¬ TPos hα c.p c.h) (hs : isSel c)
    (hp : PSDon A (insert (node c) c.P)) :
    (step A hα c).P = insert (node c) c.P ∧ (step A hα c).mac = true := by
  unfold step; rw [if_neg hT]; dsimp only; rw [if_pos hs, if_pos hp]; exact ⟨rfl, rfl⟩

lemma step_reset [Nonempty ι] {c : Cfg ι} (hT : ¬ TPos hα c.p c.h) (hs : isSel c)
    (hp : ¬ PSDon A (insert (node c) c.P)) :
    (step A hα c).P = ∅ ∧ (step A hα c).mac = false := by
  unfold step; rw [if_neg hT]; dsimp only; rw [if_pos hs, if_neg hp]; exact ⟨rfl, rfl⟩

/-- Invariant: outside macro mode `P` is empty, and in macro mode `A_P` is PSD. -/
def Good (c : Cfg ι) : Prop := (c.mac = false → c.P = ∅) ∧ (c.mac = true → PSDon A c.P)

lemma good_step [Nonempty ι] {c : Cfg ι} (hc : Good A c) : Good A (step A hα c) := by
  by_cases hT : TPos hα c.p c.h
  · rw [step_TPos A hα hT]; exact hc
  by_cases hs : isSel c
  · by_cases hp : PSDon A (insert (node c) c.P)
    · obtain ⟨h1, h2⟩ := step_sel_psd A hα hT hs hp
      exact ⟨fun h => absurd (h2.symm.trans h) (by decide), fun _ => h1 ▸ hp⟩
    · obtain ⟨h1, h2⟩ := step_reset A hα hT hs hp
      exact ⟨fun _ => h1, fun h => absurd (h2.symm.trans h) (by decide)⟩
  · obtain ⟨h1, h2⟩ := step_nonsel A hα hT hs
    have hmac : c.mac = true := by
      unfold isSel at hs; push Not at hs; exact hs.1
    exact ⟨fun h => absurd (h2.symm.trans h) (by decide), fun _ => h1 ▸ hc.2 hmac⟩

/-- At a selection the selected node is not in `P`. -/
lemma node_not_mem_of_sel [Nonempty ι] {c : Cfg ι} (hc : Good A c) (hT : ¬ TPos hα c.p c.h)
    (hs : isSel c) : node c ∉ c.P := by
  intro hmem
  have hpos := node_pos hα hT
  cases hm : c.mac
  · rw [hc.1 hm] at hmem; simp at hmem
  · unfold isSel at hs; exact hs ⟨hm, node c, hmem, hpos⟩

section Run

variable [Nonempty ι] (c0 : Cfg ι)

/-- The fired node at time `t`. -/
noncomputable def j (t : ℕ) : ι := node (run A hα c0 t)

lemma good_run (h0 : Good A c0) (t : ℕ) : Good A (run A hα c0 t) := by
  induction t with
  | zero => exact h0
  | succ t ih => exact good_step A hα ih

/-- Every node of `P` at time `t` was fired at some time `s < t` with no reset in `[s, t)`. -/
lemma fired_of_mem (h0 : c0.P = ∅) (t : ℕ) :
    ∀ i ∈ (run A hα c0 t).P, ∃ s < t, j A hα c0 s = i ∧
      ∀ u, s ≤ u → u < t → ¬ IsReset A hα (run A hα c0 u) := by
  induction t with
  | zero => intro i hi; simp [run, h0] at hi
  | succ t ih =>
    intro i hi
    set c := run A hα c0 t
    have hrun : run A hα c0 (t + 1) = step A hα c := rfl
    by_cases hT : TPos hα c.p c.h
    · rw [hrun, step_TPos A hα hT] at hi
      obtain ⟨s, hs, hjs, hno⟩ := ih i hi
      refine ⟨s, by omega, hjs, fun u h1 h2 => ?_⟩
      rcases Nat.lt_or_ge u t with h | h
      · exact hno u h1 h
      · have : u = t := by omega
        subst this; exact fun hr => hr.1 hT
    by_cases hs : isSel c
    · by_cases hp : PSDon A (insert (node c) c.P)
      · rw [hrun, (step_sel_psd A hα hT hs hp).1, Finset.mem_insert] at hi
        have hnr : ¬ IsReset A hα c := fun hr => hr.2.2 hp
        rcases hi with rfl | hi
        · refine ⟨t, Nat.lt_succ_self t, rfl, fun u h1 h2 => ?_⟩
          have : u = t := by omega
          subst this; exact hnr
        · obtain ⟨s, hs', hjs, hno⟩ := ih i hi
          refine ⟨s, by omega, hjs, fun u h1 h2 => ?_⟩
          rcases Nat.lt_or_ge u t with h | h
          · exact hno u h1 h
          · have : u = t := by omega
            subst this; exact hnr
      · rw [hrun, (step_reset A hα hT hs hp).1] at hi; simp at hi
    · rw [hrun, (step_nonsel A hα hT hs).1] at hi
      obtain ⟨s, hs', hjs, hno⟩ := ih i hi
      refine ⟨s, by omega, hjs, fun u h1 h2 => ?_⟩
      rcases Nat.lt_or_ge u t with h | h
      · exact hno u h1 h
      · have : u = t := by omega
        subst this; exact fun hr => hs hr.2.1

end Run

/-! ### Counting -/

section Count

open Classical

variable [Nonempty ι] (c0 : Cfg ι)

/-- The value fired at time `t`. -/
noncomputable def val (t : ℕ) : ℤ := (run A hα c0 t).p (j A hα c0 t)

lemma play_run {T : ℕ} (hT : ∀ t < T, ¬ TPos hα (run A hα c0 t).p (run A hα c0 t).h) :
    UGCharge.Play A (fun t => (run A hα c0 t).p) (j A hα c0) 0 T :=
  ⟨fun t _ ht => step_p A hα (hT t ht), fun t _ ht => node_pos hα (hT t ht)⟩

/-- The fired values sum to at most `h₀/m`. -/
lemma sum_val_le {m : ℝ} (hmin : ∀ i, m ≤ hα i) (hc0 : 0 < c0.h) {T : ℕ}
    (hT : ∀ t < T, ¬ TPos hα (run A hα c0 t).p (run A hα c0 t).h) :
    m * ((∑ t ∈ Finset.range T, val A hα c0 t : ℤ) : ℝ) ≤ c0.h := by
  have hpos : ∀ t, 0 < (run A hα c0 t).h := by
    intro t; induction t with
    | zero => exact hc0
    | succ t ih => exact h_pos A hα ih
  have key : ∀ t ≤ T, (run A hα c0 t).h ≤ c0.h - m * ((∑ u ∈ Finset.range t, val A hα c0 u : ℤ) : ℝ) := by
    intro t ht
    induction t with
    | zero => simp [run]
    | succ t ih =>
      have ih := ih (by omega)
      have hTt := hT t (by omega)
      have hstep : (run A hα c0 (t + 1)).h = (run A hα c0 t).h -
          ((run A hα c0 t).p (node (run A hα c0 t)) : ℝ) * hα (node (run A hα c0 t)) := step_h A hα hTt
      have hv : (0 : ℝ) < (run A hα c0 t).p (node (run A hα c0 t)) := by exact_mod_cast node_pos hα hTt
      have hh := hmin (node (run A hα c0 t))
      rw [Finset.sum_range_succ]
      simp only [val, j] at ih ⊢
      push_cast at ih ⊢
      rw [hstep]; nlinarith
  have := key T le_rfl
  have := hpos T
  linarith

/-- **Selections versus resets**, via the size of `P`. -/
lemma sel_le (hg : Good A c0) (h0 : c0.P = ∅) {T : ℕ}
    (hT : ∀ t < T, ¬ TPos hα (run A hα c0 t).p (run A hα c0 t).h) :
    ((Finset.range T).filter fun t => isSel (run A hα c0 t) ∧ ¬ IsReset A hα (run A hα c0 t)).card ≤
      (run A hα c0 T).P.card +
        Fintype.card ι * ((Finset.range T).filter fun t => IsReset A hα (run A hα c0 t)).card := by
  induction T with
  | zero => simp
  | succ T ih =>
    have ih := ih (fun t ht => hT t (by omega))
    have hTc := hT T (Nat.lt_succ_self T)
    have hgc := good_run A hα c0 hg T
    obtain ⟨c, hc⟩ : ∃ c, run A hα c0 T = c := ⟨_, rfl⟩
    have hrun : run A hα c0 (T + 1) = step A hα c := by rw [← hc]; rfl
    rw [hc] at ih hTc hgc
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert, hrun, hc]
    by_cases hs : isSel c
    · by_cases hp : PSDon A (insert (node c) c.P)
      · have hnr : ¬ IsReset A hα c := fun hr => hr.2.2 hp
        rw [if_pos ⟨hs, hnr⟩, if_neg hnr, (step_sel_psd A hα hTc hs hp).1,
          Finset.card_insert_of_notMem (node_not_mem_of_sel A hα hgc hTc hs),
          Finset.card_insert_of_notMem (by simp)]
        omega
      · have hr : IsReset A hα c := ⟨hTc, hs, hp⟩
        rw [if_neg (fun h => h.2 hr), if_pos hr, (step_reset A hα hTc hs hp).1,
          Finset.card_insert_of_notMem (by simp)]
        have := Finset.card_le_univ c.P
        simp only [Finset.card_empty]
        nlinarith
    · rw [if_neg (fun h => hs h.1), if_neg (fun h => hs h.2.1), (step_nonsel A hα hTc hs).1]
      exact ih

end Count

end UGStrategy

end QuiverMutation

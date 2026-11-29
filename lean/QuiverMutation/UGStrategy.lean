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

/-! ### Explicit constants -/

section Explicit

lemma bern (M n : ℕ) : M ^ n * (M + n) ≤ M * (M + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : M ^ n * (M + n) * (M + 1) = M ^ (n + 1) * (M + (n + 1)) + M ^ n * n := by ring
    calc M ^ (n + 1) * (M + (n + 1)) ≤ M ^ n * (M + n) * (M + 1) := by rw [e]; exact Nat.le_add_right _ _
      _ ≤ M * (M + 1) ^ n * (M + 1) := Nat.mul_le_mul_right _ ih
      _ = M * (M + 1) ^ (n + 1) := by ring

lemma two_pow_le (M k : ℕ) (hM : 1 ≤ M) : 2 ^ k * M ^ (M * k) ≤ (M + 1) ^ (M * k) := by
  have h1 : 2 * M ^ M ≤ (M + 1) ^ M := by
    have h : M * (2 * M ^ M) ≤ M * (M + 1) ^ M :=
      calc M * (2 * M ^ M) = M ^ M * (M + M) := by ring
        _ ≤ _ := bern M M
    exact Nat.le_of_mul_le_mul_left h (by omega)
  calc 2 ^ k * M ^ (M * k) = (2 * M ^ M) ^ k := by rw [mul_pow, pow_mul]
    _ ≤ ((M + 1) ^ M) ^ k := Nat.pow_le_pow_left h1 k
    _ = (M + 1) ^ (M * k) := by rw [pow_mul]

/-- The exponent `m = M·(⌊log₂(M·B)⌋ + 1)`. -/
def mexp (M B : ℕ) : ℕ := M * (Nat.log 2 (M * B) + 1)

lemma mexp_spec (M B : ℕ) (hM : 1 ≤ M) : M ^ (mexp M B + 1) * B < (M + 1) ^ mexp M B := by
  obtain ⟨k, hkd⟩ : ∃ k, k = Nat.log 2 (M * B) + 1 := ⟨_, rfl⟩
  have hk : M * B < 2 ^ k := hkd ▸ Nat.lt_pow_succ_log_self (by norm_num) _
  have hmk : mexp M B = M * k := by rw [hkd]; rfl
  have hpos : 0 < M ^ (M * k) := Nat.pow_pos (by omega)
  rw [hmk]
  calc M ^ (M * k + 1) * B = M ^ (M * k) * (M * B) := by ring
    _ < M ^ (M * k) * 2 ^ k := Nat.mul_lt_mul_of_pos_left hk hpos
    _ = 2 ^ k * M ^ (M * k) := by ring
    _ ≤ (M + 1) ^ (M * k) := two_pow_le M k hM

/-- There are at most `(n + 1)^d` sets of at most `d` nodes. -/
lemma card_small (d : ℕ) :
    ((Finset.univ : Finset (Finset ι)).filter fun K => K.card ≤ d).card ≤ (Fintype.card ι + 1) ^ d := by
  classical
  have hsub : ((Finset.univ : Finset (Finset ι)).filter fun K => K.card ≤ d) ⊆
      (Finset.univ : Finset (Fin d → Option ι)).image
        fun f => Finset.eraseNone (Finset.univ.image f) := by
    intro K hK
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun k => K.toList[k.1]?, ?_⟩
    ext x
    simp only [Finset.mem_eraseNone, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      exact Finset.mem_toList.1 (List.mem_of_getElem? hk)
    · intro hx
      obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem (Finset.mem_toList.2 hx)
      refine ⟨⟨k, lt_of_lt_of_le hk (by rw [Finset.length_toList]; exact hK)⟩, ?_⟩
      simp only [List.getElem?_eq_getElem hk, hkx]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin d → Option ι)).card := Finset.card_image_le
    _ = _ := by simp [Finset.card_univ, Fintype.card_option]

variable (A : Matrix ι ι ℤ)

open Classical in
/-- The witness family: nonempty sets of at most `d` nodes that carry a witness with bound `M`. -/
noncomputable def Wd (d : ℕ) (M : ℤ) : Finset (Finset ι) :=
  (Finset.univ : Finset (Finset ι)).filter fun K =>
    K.Nonempty ∧ K.card ≤ d ∧ ∃ v, UGCharge.Witness A K v M

open Classical in
/-- A chosen witness vector. -/
noncomputable def vWd (M : ℤ) (K : Finset ι) : ι → ℤ :=
  if h : ∃ v, UGCharge.Witness A K v M then Classical.choose h else 0

end Explicit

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
lemma sel_le (hg : Good A c0) {T : ℕ}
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

/-! ### Phases and resets -/

/-- Reset times before `T`. -/
noncomputable def resets (T : ℕ) : Finset ℕ :=
  (Finset.range T).filter fun t => IsReset A hα (run A hα c0 t)

/-- Start of the phase containing `t`: one past the last reset before `t` (or `0`). -/
noncomputable def g (T t : ℕ) : ℕ := ((resets A hα c0 T).filter (· < t)).sup (· + 1)

lemma g_mono (T : ℕ) : Monotone (g A hα c0 T) := by
  intro t t' h
  refine Finset.sup_mono fun u hu => ?_
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, lt_of_lt_of_le hu.2 h⟩

lemma g_le_of {T t s : ℕ} (h : ∀ u ∈ resets A hα c0 T, u < t → u < s) : g A hα c0 T t ≤ s := by
  unfold g
  refine Finset.sup_le fun u hu => ?_
  simp only [Finset.mem_filter] at hu
  exact h u hu.1 hu.2

lemma g_le (T t : ℕ) : g A hα c0 T t ≤ t := g_le_of A hα c0 fun _ _ h => h

lemma g_succ {T t : ℕ} (ht : t ∈ resets A hα c0 T) : g A hα c0 T (t + 1) = t + 1 := by
  refine le_antisymm (g_le A hα c0 T _) ?_
  unfold g
  exact Finset.le_sup (f := (· + 1)) (by simp only [Finset.mem_filter]; exact ⟨ht, by omega⟩)

lemma g_end (T : ℕ) : g A hα c0 T (T + 1) ≤ T :=
  g_le_of A hα c0 fun u hu _ => by
    simp only [resets, Finset.mem_filter, Finset.mem_range] at hu; exact hu.1

/-- **Reset count.** If every non-PSD set contains a witness of `W` (all with bound `M`), and the run
fires a total value of at most `Bn` before its first T-position, then there are at most `|W|·(2m + 2)`
resets, for any `m` with `M^(m+1)·Bn < (M+1)^m`. -/
theorem reset_count (hA : UGCharge.OffNonpos A) (hdiag : ∀ i, A i i = 2) {M : ℤ} (hM : 1 ≤ M)
    {W : Finset (Finset ι)} (vW : Finset ι → ι → ℤ)
    (hWit : ∀ K ∈ W, K.Nonempty ∧ UGCharge.Witness A K (vW K) M)
    (hPat : ∀ P, ¬ PSDon A P → ∃ K ∈ W, K ⊆ P) (h0 : c0.P = ∅) {T : ℕ}
    (hT : ∀ t < T, ¬ TPos hα (run A hα c0 t).p (run A hα c0 t).h)
    {Bn : ℤ} (hB : ∑ t ∈ Finset.range T, val A hα c0 t ≤ Bn)
    {m : ℕ} (hm : M ^ (m + 1) * Bn < (M + 1) ^ m) :
    (resets A hα c0 T).card ≤ W.card * (2 * m + 2) := by
  have hplay := play_run A hα c0 hT
  let w : ℕ → Finset ι := fun t =>
    if h : IsReset A hα (run A hα c0 t) then Classical.choose (hPat _ h.2.2) else ∅
  have hw : ∀ t ∈ resets A hα c0 T, w t ∈ W ∧ w t ⊆ insert (j A hα c0 t) (run A hα c0 t).P := by
    intro t ht
    simp only [resets, Finset.mem_filter] at ht
    simp only [w, dif_pos ht.2]
    exact Classical.choose_spec (hPat _ ht.2.2.2)
  have hcard : (resets A hα c0 T).card =
      ∑ K ∈ W, ((resets A hα c0 T).filter (fun t => w t = K)).card :=
    Finset.card_eq_sum_card_fiberwise fun t ht => (hw t ht).1
  have hle : ∀ K ∈ W, ((resets A hα c0 T).filter (fun t => w t = K)).card ≤ 2 * m + 2 := by
    intro K hK
    obtain ⟨hne, hWK⟩ := hWit K hK
    refine UGCharge.card_charged hA hdiag hne hM hWK hplay (R := T + 1) (g_mono A hα c0 T)
      (g_end A hα c0 T) ?_ ?_ ?_ hm
    · intro t ht
      simp only [Finset.mem_filter, resets, Finset.mem_range] at ht
      have := ht.1.1
      omega
    · intro t ht i hi
      simp only [Finset.mem_filter] at ht
      obtain ⟨htr, rfl⟩ := ht
      rw [g_succ A hα c0 htr]
      have hsub := (hw t htr).2 hi
      rw [Finset.mem_insert] at hsub
      rcases hsub with rfl | hiP
      · exact ⟨t, g_le A hα c0 T t, Nat.lt_succ_self t, rfl⟩
      · obtain ⟨s, hst, hjs, hno⟩ := fired_of_mem A hα c0 h0 t i hiP
        refine ⟨s, g_le_of A hα c0 fun u hu hut => ?_, by omega, hjs⟩
        by_contra hus; push Not at hus
        simp only [resets, Finset.mem_filter] at hu
        exact hno u hus hut hu.2
    · intro t ht
      have htT : t < T := by
        simp only [Finset.mem_filter, resets, Finset.mem_range] at ht; exact ht.1.1
      have h2 : g A hα c0 T (t + 1) ≤ T :=
        (g_mono A hα c0 T (show t + 1 ≤ T + 1 by omega)).trans (g_end A hα c0 T)
      refine (UGCharge.DK_le_sum (hplay.mono (Nat.zero_le _) h2) K).trans (le_trans ?_ hB)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro u hu
        simp only [Finset.mem_Ico, Finset.mem_range] at hu ⊢
        omega
      · intro u hu _
        simp only [Finset.mem_range] at hu
        exact (node_pos hα (hT u hu)).le
  have hsum := Finset.sum_le_sum hle
  rw [← hcard, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum

lemma isSel_zero (h0 : c0.P = ∅) : isSel (run A hα c0 0) := by
  simp [isSel, run, h0]

/-- **Selection count.** -/
theorem sel_count (hA : UGCharge.OffNonpos A) (hdiag : ∀ i, A i i = 2) {M : ℤ} (hM : 1 ≤ M)
    {W : Finset (Finset ι)} (vW : Finset ι → ι → ℤ)
    (hWit : ∀ K ∈ W, K.Nonempty ∧ UGCharge.Witness A K (vW K) M)
    (hPat : ∀ P, ¬ PSDon A P → ∃ K ∈ W, K ⊆ P) (h0 : c0.P = ∅) {T : ℕ}
    (hT : ∀ t < T, ¬ TPos hα (run A hα c0 t).p (run A hα c0 t).h)
    {Bn : ℤ} (hB : ∑ t ∈ Finset.range T, val A hα c0 t ≤ Bn)
    {m : ℕ} (hm : M ^ (m + 1) * Bn < (M + 1) ^ m) :
    ((Finset.range T).filter fun t => isSel (run A hα c0 t)).card ≤
      Fintype.card ι + (Fintype.card ι + 1) * (W.card * (2 * m + 2)) := by
  have hR := reset_count A hα c0 hA hdiag hM vW hWit hPat h0 hT hB hm
  have hg : Good A c0 := ⟨fun _ => h0, fun _ x hx => by
    have : x = 0 := funext fun i => hx i (by simp [h0])
    subst this; simp [Q]⟩
  have hS := sel_le A hα c0 hg hT
  have hP := Finset.card_le_univ (run A hα c0 T).P
  have hsub : ((Finset.range T).filter fun t => isSel (run A hα c0 t)) ⊆
      ((Finset.range T).filter fun t => isSel (run A hα c0 t) ∧ ¬ IsReset A hα (run A hα c0 t)) ∪
        resets A hα c0 T := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_union, resets] at ht ⊢
    by_cases hr : IsReset A hα (run A hα c0 t)
    · exact Or.inr ⟨ht.1, hr⟩
    · exact Or.inl ⟨ht.1, ht.2, hr⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : ((Finset.range T).filter fun t => IsReset A hα (run A hα c0 t)).card =
      (resets A hα c0 T).card := rfl
  rw [h2] at hS
  nlinarith

/-- **Macro blocks.** A macro block starts at a non-selection step whose predecessor is a selection;
there are at most as many blocks as selections. -/
theorem block_count (h0 : c0.P = ∅) (T : ℕ) :
    ((Finset.range T).filter fun t =>
        ¬ isSel (run A hα c0 t) ∧ (t = 0 ∨ isSel (run A hα c0 (t - 1)))).card ≤
      ((Finset.range T).filter fun t => isSel (run A hα c0 t)).card := by
  have hpos : ∀ t ∈ ((Finset.range T).filter fun t =>
      ¬ isSel (run A hα c0 t) ∧ (t = 0 ∨ isSel (run A hα c0 (t - 1)))), 0 < t ∧ t < T ∧
        isSel (run A hα c0 (t - 1)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    rcases ht.2.2 with h | h
    · subst h; exact absurd (isSel_zero A hα c0 h0) ht.2.1
    · refine ⟨Nat.pos_of_ne_zero fun h' => ?_, ht.1, h⟩
      subst h'; exact ht.2.1 (isSel_zero A hα c0 h0)
  refine Finset.card_le_card_of_injOn (fun t => t - 1) ?_ ?_
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := hpos t ht
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    exact ⟨by omega, h3⟩
  · intro t ht t' ht' he
    have := (hpos t ht).1; have := (hpos t' ht').1
    simp only at he
    omega

/-- **Uniform growth, strategy form.** Suppose every set `P` with `A_P` not PSD contains a nonempty set
of at most `d` nodes carrying a witness with bound `M`. From a configuration with `P = ∅`, height
`h₀ ≤ μ·B` and node heights at least `μ > 0`, the strategy reaches a T-position at some time `T`. Before
`T` it makes at most `n + (n+1)·(n+1)^d·(2m+2)` selections, where `m = M·(⌊log₂(M·B)⌋+1)`, and at most
as many macro blocks as selections. -/
theorem ug_strategy (hA : UGCharge.OffNonpos A) (hdiag : ∀ i, A i i = 2) {μ : ℝ} (hμ : 0 < μ)
    (hmin : ∀ i, μ ≤ hα i) {d M : ℕ} (hM : 1 ≤ M)
    (hPat : ∀ P, ¬ PSDon A P → ∃ K ⊆ P, K.Nonempty ∧ K.card ≤ d ∧ ∃ v, UGCharge.Witness A K v M)
    (h0 : c0.P = ∅) (hc0 : 0 < c0.h) {B : ℕ} (hB : c0.h ≤ μ * B) :
    ∃ T, TPos hα (run A hα c0 T).p (run A hα c0 T).h ∧
      (∀ t < T, ¬ TPos hα (run A hα c0 t).p (run A hα c0 t).h) ∧
      ((Finset.range T).filter fun t => isSel (run A hα c0 t)).card ≤
        Fintype.card ι + (Fintype.card ι + 1) * ((Fintype.card ι + 1) ^ d * (2 * mexp M B + 2)) ∧
      ((Finset.range T).filter fun t =>
          ¬ isSel (run A hα c0 t) ∧ (t = 0 ∨ isSel (run A hα c0 (t - 1)))).card ≤
        ((Finset.range T).filter fun t => isSel (run A hα c0 t)).card := by
  obtain ⟨T, -, hTT, hT⟩ := run_terminates A hα hμ hmin c0 hc0
  refine ⟨T, hTT, hT, ?_, block_count A hα c0 h0 T⟩
  have hWit : ∀ K ∈ Wd A d M, K.Nonempty ∧ UGCharge.Witness A K (vWd A M K) M := by
    intro K hK
    simp only [Wd, Finset.mem_filter, Finset.mem_univ, true_and] at hK
    refine ⟨hK.1, ?_⟩
    simp only [vWd, dif_pos hK.2.2]
    exact Classical.choose_spec hK.2.2
  have hPat' : ∀ P, ¬ PSDon A P → ∃ K ∈ Wd A d M, K ⊆ P := by
    intro P hP
    obtain ⟨K, hKP, h1, h2, h3⟩ := hPat P hP
    exact ⟨K, by simp only [Wd, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h1, h2, h3⟩, hKP⟩
  have hsum : ∑ t ∈ Finset.range T, val A hα c0 t ≤ (B : ℤ) := by
    have h := sum_val_le A hα c0 hmin hc0 hT
    have : ((∑ t ∈ Finset.range T, val A hα c0 t : ℤ) : ℝ) ≤ (B : ℝ) := by
      by_contra hc; push Not at hc; nlinarith
    exact_mod_cast this
  have hm : (M : ℤ) ^ (mexp M B + 1) * (B : ℤ) < ((M : ℤ) + 1) ^ mexp M B := by
    exact_mod_cast mexp_spec M B hM
  have hS := sel_count A hα c0 hA hdiag (by exact_mod_cast hM) (vWd A M) hWit hPat' h0 hT hsum hm
  have hW : (Wd A d M).card ≤ (Fintype.card ι + 1) ^ d := by
    refine le_trans (Finset.card_le_card fun K hK => ?_) (card_small d)
    simp only [Wd, Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
    exact hK.2.1
  calc _ ≤ _ := hS
    _ ≤ _ := by gcongr

end Count

end UGStrategy

end QuiverMutation

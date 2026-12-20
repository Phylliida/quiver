import QuiverMutation.TLPRank4.Main

/-!
# Finitely many positions of a line suffice (TLP3, decidability)

[P10-PROOF, "Acceleration for words on two indices": "Thus one can simply iterate to the permanent
positive interval", "For r = 1 … has order five"]. Along a line with central weight `r ≥ 1`, the
path tests at time `t` read (`ptest_line_iff`): the edge test, and the numeric centre tests
`CF (x_t(x)) (x_t(y)) D_t` and `CF (-x_{t-1}(x)) (-x_{t-1}(y)) D_{t+1}`.

* `window`: if every time has the same centre tests as a time of a finite set `W ∋ 0`, and every
  directed two-path is repeated at a time of `W`, then the tests at all times follow from those at
  `W` (a directed two-path pins the edge interval to `[S-1, S]`, `dirf_bound`, `etest_all`;
  otherwise the edge never changes, `etest_const`).
* `r ≥ 2`: beyond the stable times (`StabF`, `exists_stab`) the rows are positive and `D` is
  constant (`cf_step`).
* `r = 1`: the rows and `D` have period five (`cf_period`).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- The centre test in numeric form: entries `a, b` of `x, y` at the centre (`> 0`: arrow into the
centre), cost difference `D`. -/
def CF (a b D δ : ℤ) : Prop :=
  (0 < a → b < 0 → D ≤ δ ∧ δ ≤ D + 1) ∧ (0 < b → a < 0 → D - 1 ≤ δ ∧ δ ≤ D) ∧
    (a ≠ 0 → b ≠ 0 → D - 1 ≤ δ ∧ δ ≤ D + 1)

instance (a b D δ : ℤ) : Decidable (CF a b D δ) := by unfold CF; infer_instance

lemma cf_vacuous {a b D δ : ℤ} (h : a = 0 ∨ b = 0) : CF a b D δ := by
  rcases h with h | h <;> exact ⟨fun c d => by omega, fun c d => by omega, fun c d => by omega⟩

/-- The two numeric centre tests at time `t`. -/
def CFs (Bt : ℤ → Mat n) (Gt : ℤ → Fin n → Fin n → ℤ) (c : ℤ → Fin n) (x y : Fin n) (t δ : ℤ) :
    Prop :=
  CF (xs Bt c x t) (xs Bt c y t) (lam Bt Gt c x t - lam Bt Gt c y t) δ ∧
    CF (-xs Bt c x (t - 1)) (-xs Bt c y (t - 1)) (lam Bt Gt c x (t + 1) - lam Bt Gt c y (t + 1)) δ

/-! ### Stable times of the recurrence (`r ≥ 2`) -/

/-- Stable at `T`: zero, or a positive nondecreasing pair. -/
def StabF (f : ℤ → ℤ) (T : ℤ) : Prop := (f (T - 1) = 0 ∧ f T = 0) ∨ (0 < f (T - 1) ∧ f (T - 1) ≤ f T)

instance (f : ℤ → ℤ) (T : ℤ) : Decidable (StabF f T) := by unfold StabF; infer_instance

/-- Positive around `t` (or the zero sequence). -/
def PosAt (f : ℤ → ℤ) (t : ℤ) : Prop := (∀ s, f s = 0) ∨ (0 < f (t - 1) ∧ 0 < f t ∧ 0 < f (t + 1))

namespace RecSeq

variable {r : ℤ} {f : ℤ → ℤ}

lemma reflect (h : RecSeq r f) : RecSeq r (fun s => f (-s)) := by
  intro t
  have := h (-t)
  simp only
  rw [show -(t + 1) = -t - 1 by ring, show -(t - 1) = -t + 1 by ring]
  linarith

lemma stab_succ (h : RecSeq r f) (hr : 2 ≤ r) {T : ℤ} (hT : StabF f T) : StabF f (T + 1) := by
  have e := h T
  unfold StabF at hT ⊢
  rw [add_sub_cancel_right]
  rcases hT with ⟨a, b⟩ | ⟨a, b⟩
  · left; rw [a, b, pos_of_nonpos le_rfl, mul_zero] at e; exact ⟨b, by omega⟩
  · right
    have := rpos_two hr (show 0 < f T by omega)
    exact ⟨by omega, by omega⟩

lemma stab_ge (h : RecSeq r f) (hr : 2 ≤ r) {T : ℤ} (hT : StabF f T) :
    ∀ t, T ≤ t → StabF f t := fun t ht =>
  Int.le_induction hT (fun s _ hs => h.stab_succ hr hs) t ht

lemma posAt_of_stab (h : RecSeq r f) (hr : 2 ≤ r) {t : ℤ} (hT : StabF f t) : PosAt f t := by
  have h1 := h.stab_succ hr hT
  unfold StabF at hT h1
  rw [add_sub_cancel_right] at h1
  rcases hT with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl (h.eq_zero a b)
  · right; rcases h1 with ⟨c, d⟩ | ⟨c, d⟩ <;> omega

/-- **A stable time exists** (`r ≥ 2`). -/
lemma exists_stab (h : RecSeq r f) (hr : 2 ≤ r) : ∃ T : ℕ, StabF f T := by
  by_cases hz : f (-1) = 0 ∧ f 0 = 0
  · exact ⟨0, Or.inl (by simpa using hz)⟩
  have nz : ∀ t, ¬ (f (t - 1) = 0 ∧ f t = 0) := fun t ht => by
    have := h.eq_zero ht.1 ht.2; exact hz ⟨this _, this _⟩
  have rp := rpos_facts (show 1 ≤ r by omega)
  have at' : ∀ t, f (t + 1) = r * pos (f t) - f (t - 1) := h
  have key : ∀ t : ℤ, f t ≤ 0 → ∃ k : ℕ, StabF f (t + k) := by
    intro t ht0
    have e1 := at' t; have e2 := at' (t + 1); have e3 := at' (t + 1 + 1)
    have e4 := at' (t + 1 + 1 + 1)
    rw [add_sub_cancel_right] at e2 e3 e4
    have p0 := (rp (f t)).1 ht0
    by_cases c : 0 < f (t - 1)
    · have q1 : f (t + 1) < 0 := by omega
      have p1 := (rp (f (t + 1))).1 q1.le
      by_cases c' : f t < 0
      · have q2 : 0 < f (t + 1 + 1) := by omega
        have p2 := (rp (f (t + 1 + 1))).2.1 q2
        refine ⟨3, Or.inr ?_⟩
        push_cast
        rw [show t + 3 - 1 = t + 1 + 1 by ring, show t + 3 = t + 1 + 1 + 1 by ring]
        constructor <;> omega
      · have q2 : f (t + 1 + 1) = 0 := by omega
        have p2 := (rp (f (t + 1 + 1))).1 q2.le
        have q3 : 0 < f (t + 1 + 1 + 1) := by omega
        have p3 := (rp (f (t + 1 + 1 + 1))).2.1 q3
        refine ⟨4, Or.inr ?_⟩
        push_cast
        rw [show t + 4 - 1 = t + 1 + 1 + 1 by ring, show t + 4 = t + 1 + 1 + 1 + 1 by ring]
        constructor <;> omega
    · by_cases c' : f (t - 1) < 0
      · have q1 : 0 < f (t + 1) := by omega
        have p1 := (rp (f (t + 1))).2.1 q1
        refine ⟨2, Or.inr ?_⟩
        push_cast
        rw [show t + 2 - 1 = t + 1 by ring, show t + 2 = t + 1 + 1 by ring]
        constructor <;> omega
      · have z1 : f (t - 1) = 0 := by omega
        have q0 : f t < 0 := by
          rcases lt_or_eq_of_le ht0 with c'' | c''
          · exact c''
          · exact absurd ⟨z1, c''⟩ (nz t)
        have q1 : f (t + 1) = 0 := by omega
        have p1 := (rp (f (t + 1))).1 q1.le
        have q2 : 0 < f (t + 1 + 1) := by omega
        have p2 := (rp (f (t + 1 + 1))).2.1 q2
        refine ⟨3, Or.inr ?_⟩
        push_cast
        rw [show t + 3 - 1 = t + 1 + 1 by ring, show t + 3 = t + 1 + 1 + 1 by ring]
        constructor <;> omega
  by_cases hneg : ∃ t0 : ℕ, f t0 ≤ 0
  · obtain ⟨t0, ht0⟩ := hneg
    obtain ⟨k, hk⟩ := key t0 ht0
    exact ⟨t0 + k, by push_cast; exact hk⟩
  · push Not at hneg
    by_cases hd : ∃ t : ℕ, f t ≤ f (t + 1)
    · obtain ⟨t, ht⟩ := hd
      refine ⟨t + 1, Or.inr ⟨?_, ?_⟩⟩ <;> push_cast <;> rw [add_sub_cancel_right]
      · exact hneg t
      · exact_mod_cast ht
    · push Not at hd
      have dec : ∀ t : ℕ, f t ≤ f 0 - t := by
        intro t
        induction t with
        | zero => simp
        | succ t ih => have := hd t; push_cast at this ⊢; omega
      have := dec (f 0).toNat
      have := hneg (f 0).toNat
      omega

end RecSeq

lemma cf_congr {a b D D' δ : ℤ} (h : a ≠ 0 → b ≠ 0 → D = D') : CF a b D δ ↔ CF a b D' δ := by
  by_cases hz : a = 0 ∨ b = 0
  · exact ⟨fun _ => cf_vacuous hz, fun _ => cf_vacuous hz⟩
  push Not at hz
  rw [h hz.1 hz.2]

/-- Reduction modulo a period. -/
lemma int_period (P : ℤ → Prop) (h : ∀ t, P (t + 5) ↔ P t) (t : ℤ) : P t ↔ P (t % 5) := by
  have up : ∀ (s : ℤ) (k : ℕ), P (s + 5 * k) ↔ P s := by
    intro s k
    induction k with
    | zero => simp
    | succ k ih => push_cast; rw [show s + 5 * (k + 1) = s + 5 * k + 5 by ring, h]; exact ih
  have e := Int.emod_add_ediv t 5
  rcases le_or_gt 0 (t / 5) with hq | hq
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hq
    conv_lhs => rw [← e, hk]
    exact up _ k
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -(t / 5) by omega)
    have := up t k
    rw [show t + 5 * (k : ℤ) = t % 5 by omega] at this
    exact this.symm

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
  {r : ℤ} (hR : ∀ t, Bt t (c t) (c (t + 1)) = r) (hr : 0 < r)
  (hG0 : ∀ t, Gt t (c t) (c (t + 1)) = 0) {x y : Fin n} (hx : ∀ t, x ≠ c t) (hy : ∀ t, y ≠ c t)
include L hR hr hG0 hx hy

lemma ctest_first_iff (t δ : ℤ) : CTest (Bt t) (Gt t) x y (c t) δ ↔
    CF (xs Bt c x t) (xs Bt c y t) (lam Bt Gt c x t - lam Bt Gt c y t) δ := by
  rw [ctest_iff (L.skew t)]
  by_cases hz : xs Bt c x t = 0 ∨ xs Bt c y t = 0
  · have h0 : Bt t x (c t) = 0 ∨ Bt t y (c t) = 0 := hz
    refine ⟨fun _ => cf_vacuous hz, fun _ => ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩⟩ <;> omega
  push Not at hz
  rw [L.lam_of_ne hR hx hr hG0 hz.1, L.lam_of_ne hR hy hr hG0 hz.2]
  rfl

lemma ctest_second_iff (t δ : ℤ) : CTest (Bt t) (Gt t) x y (c (t + 1)) δ ↔
    CF (-xs Bt c x (t - 1)) (-xs Bt c y (t - 1)) (lam Bt Gt c x (t + 1) - lam Bt Gt c y (t + 1))
      δ := by
  rw [ctest_iff (L.skew t)]
  have ent : ∀ u, Bt t u (c (t + 1)) = -xs Bt c u (t - 1) := fun u => by
    have := L.skew t (c (t + 1)) u; rw [L.second] at this; linarith
  rw [ent x, ent y]
  by_cases hz : xs Bt c x (t - 1) = 0 ∨ xs Bt c y (t - 1) = 0
  · refine ⟨fun _ => cf_vacuous (by omega), fun _ => ⟨fun a b => ?_, fun a b => ?_,
      fun a b => ?_⟩⟩ <;> omega
  push Not at hz
  have e : ∀ u, (∀ t, u ≠ c t) → xs Bt c u (t - 1) ≠ 0 →
      cost (Bt t) (Gt t) u (c (t + 1)) = lam Bt Gt c u (t + 1) := fun u hu h => by
    rw [L.lam_of_prev hR hu hr hG0 (by rwa [show t + 1 - 2 = t - 1 by ring]), add_sub_cancel_right]
    rfl
  rw [e x hx hz.1, e y hy hz.2]
  rfl

/-- **The path tests at time `t` in numeric form.** -/
lemma ptest_line_iff (hall : ∀ t v, v ≠ x → v ≠ y → v = c t ∨ v = c (t + 1)) (t δ : ℤ) :
    PTest (Bt t) (Gt t) x y δ ↔ ETest (Bt t) (Gt t) x y δ ∧ CFs Bt Gt c x y t δ := by
  rw [ptest_iff]
  unfold CFs
  rw [← L.ctest_first_iff hR hr hG0 hx hy, ← L.ctest_second_iff hR hr hG0 hx hy]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2 _ (fun e => hx t e.symm) (fun e => hy t e.symm),
      h2 _ (fun e => hx (t + 1) e.symm) (fun e => hy (t + 1) e.symm)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun v h4 h5 => ?_⟩
    rcases hall t v h4 h5 with rfl | rfl
    · exact h2
    · exact h3

variable {S : ℤ} (hS : ∀ s, Inc Bt c x s → Inc Bt c y s →
    lam Bt Gt c x s - lam Bt Gt c y s = S ∨ lam Bt Gt c x s - lam Bt Gt c y s = S - 1)
include hS

/-- **A directed two-path pins the value**: it lies in `{S - 1, S}`. -/
lemma dirf_bound {t δ : ℤ} (hd : DirF Bt c x y t)
    (hc : CF (xs Bt c x t) (xs Bt c y t) (lam Bt Gt c x t - lam Bt Gt c y t) δ) :
    δ = S - 1 ∨ δ = S := by
  have inc2 : ∀ u, xs Bt c u t ≠ 0 → Inc Bt c u (t + 2) := fun u h =>
    Or.inr (by rwa [add_sub_cancel_right])
  rcases hd with ⟨a, b⟩ | ⟨a, b⟩
  · have e1 := L.lam_add_two hR hr hG0 hx hy hx a.ne'
    have e2 := L.lam_add_two hR hr hG0 hx hy hy b.ne
    rw [if_neg (by omega)] at e1; rw [if_pos b] at e2
    have h1 := hS t (Or.inl a.ne') (Or.inl b.ne)
    have h2 := hS (t + 2) (inc2 x a.ne') (inc2 y b.ne)
    have := hc.1 a b; omega
  · have e1 := L.lam_add_two hR hr hG0 hx hy hx b.ne
    have e2 := L.lam_add_two hR hr hG0 hx hy hy a.ne'
    rw [if_pos b] at e1; rw [if_neg (by omega)] at e2
    have h1 := hS t (Or.inl b.ne) (Or.inl a.ne')
    have h2 := hS (t + 2) (inc2 x b.ne) (inc2 y a.ne')
    have := hc.2.1 a b; omega

/-- With a directed two-path somewhere, the edge tests hold on `{S - 1, S}`. -/
lemma etest_all (h₀ : ∃ t₀, DirF Bt c x y t₀) :
    ∀ t δ, (δ = S - 1 ∨ δ = S) → ETest (Bt t) (Gt t) x y δ := by
  obtain ⟨t₀, h₀⟩ := h₀
  refine int_spread _ t₀ (fun δ hδ => L.etest_dp hR hr hG0 hx hy (Or.inl h₀) hS hδ)
    (fun t _ ih δ hδ => ?_) (fun t _ ih δ hδ => ?_)
  · by_cases hd : DirF Bt c x y t
    · exact L.etest_dp hR hr hG0 hx hy (Or.inr (by rwa [add_sub_cancel_right])) hS hδ
    · exact ((L.etest_step hR hr hG0 hx hy hd δ).2).2 (ih δ hδ)
  · by_cases hd : DirF Bt c x y t
    · exact L.etest_dp hR hr hG0 hx hy (Or.inl hd) hS hδ
    · exact ((L.etest_step hR hr hG0 hx hy hd δ).2).1 (ih δ hδ)

omit hS in
/-- Without directed two-paths the edge test never changes. -/
lemma etest_const (hA : ∀ t, ¬ DirF Bt c x y t) (t δ : ℤ) :
    ETest (Bt t) (Gt t) x y δ ↔ ETest (Bt 0) (Gt 0) x y δ := by
  refine int_spread (fun t => ETest (Bt t) (Gt t) x y δ ↔ ETest (Bt 0) (Gt 0) x y δ) 0 Iff.rfl
    (fun t _ ih => ?_) (fun t _ ih => ?_) t
  · exact ((L.etest_step hR hr hG0 hx hy (hA t) δ).2).trans ih
  · exact ((L.etest_step hR hr hG0 hx hy (hA t) δ).2).symm.trans ih

omit hS in
/-- **A finite window of the line suffices.** -/
theorem window (hall : ∀ t v, v ≠ x → v ≠ y → v = c t ∨ v = c (t + 1)) (W : Finset ℤ)
    (h0 : (0 : ℤ) ∈ W) (hW1 : ∀ t, ∃ t' ∈ W, ∀ δ, CFs Bt Gt c x y t δ ↔ CFs Bt Gt c x y t' δ)
    (hW2 : ∀ t, DirF Bt c x y t → ∃ t' ∈ W, DirF Bt c x y t') (δ : ℤ) :
    (∀ t, PTest (Bt t) (Gt t) x y δ) ↔ ∀ t ∈ W, PTest (Bt t) (Gt t) x y δ := by
  refine ⟨fun h t _ => h t, fun h t => ?_⟩
  have P := L.ptest_line_iff hR hr hG0 hx hy hall
  obtain ⟨t', ht', e⟩ := hW1 t
  refine (P t δ).2 ⟨?_, (e δ).2 ((P t' δ).1 (h t' ht')).2⟩
  by_cases hd : ∃ t₀, DirF Bt c x y t₀
  · obtain ⟨S, hS⟩ := L.exists_S hR hr hG0 hx hy
    obtain ⟨t₀, h₀⟩ := hd
    obtain ⟨t₁, ht₁, h₁⟩ := hW2 t₀ h₀
    have hδ := L.dirf_bound hR hr hG0 hx hy hS h₁ ((P t₁ δ).1 (h t₁ ht₁)).2.1
    exact L.etest_all hR hr hG0 hx hy hS ⟨t₁, h₁⟩ t δ hδ
  · push Not at hd
    exact (L.etest_const hR hr hG0 hx hy hd t δ).2 ((P 0 δ).1 (h 0 h0)).1

omit hS in
lemma not_dirF_of_pos {t : ℤ} (hpx : PosAt (xs Bt c x) t) (hpy : PosAt (xs Bt c y) t) :
    ¬ DirF Bt c x y t := by
  rintro (⟨a, b⟩ | ⟨a, b⟩)
  · rcases hpy with h | h
    · rw [h t] at b; omega
    · omega
  · rcases hpx with h | h
    · rw [h t] at b; omega
    · omega

omit hS in
/-- **The centre tests do not change in the positive regime.** -/
lemma cfs_step {t : ℤ} (hpx : PosAt (xs Bt c x) t) (hpy : PosAt (xs Bt c y) t) (δ : ℤ) :
    CFs Bt Gt c x y (t + 1) δ ↔ CFs Bt Gt c x y t δ := by
  unfold CFs
  rw [add_sub_cancel_right, show t + 1 + 1 = t + 2 by ring]
  rcases hpx with hz | ⟨a1, a2, a3⟩
  · simp only [hz]
    exact ⟨fun _ => ⟨cf_vacuous (Or.inl rfl), cf_vacuous (by simp)⟩,
      fun _ => ⟨cf_vacuous (Or.inl rfl), cf_vacuous (by simp)⟩⟩
  rcases hpy with hz | ⟨b1, b2, b3⟩
  · simp only [hz]
    exact ⟨fun _ => ⟨cf_vacuous (Or.inr rfl), cf_vacuous (by simp)⟩,
      fun _ => ⟨cf_vacuous (Or.inr rfl), cf_vacuous (by simp)⟩⟩
  have step : ∀ u, (∀ t, u ≠ c t) → 0 < xs Bt c u (t - 1) → 0 < xs Bt c u t →
      0 < xs Bt c u (t + 1) →
      lam Bt Gt c u (t + 1) = lam Bt Gt c u t ∧ lam Bt Gt c u (t + 2) = lam Bt Gt c u (t + 1) := by
    intro u hu h1 h2 h3
    have i0 : Inc Bt c u t := Or.inl h2.ne'
    have i1 : Inc Bt c u (t + 1) := Or.inl h3.ne'
    have i2 : Inc Bt c u (t + 2) := Or.inr (by rw [add_sub_cancel_right]; exact h2.ne')
    have e1 := L.lam_succ hR hu hr hG0 i0 i1
    have e2 := L.lam_succ hR hu hr hG0 i1 (by rwa [show t + 1 + 1 = t + 2 by ring])
    rw [if_neg (fun h => by have := h.1; omega)] at e1
    rw [if_neg (fun h => by have := h.1; rw [add_sub_cancel_right] at this; omega),
      show t + 1 + 1 = t + 2 by ring] at e2
    exact ⟨by omega, by omega⟩
  obtain ⟨ex1, ex2⟩ := step x hx a1 a2 a3
  obtain ⟨ey1, ey2⟩ := step y hy b1 b2 b3
  rw [ex2, ex1, ey2, ey1]
  unfold CF
  constructor <;> rintro ⟨⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩⟩ <;>
    exact ⟨⟨fun h h' => by omega, fun h h' => by omega, fun _ _ => c3 (by omega) (by omega)⟩,
      ⟨fun h h' => by omega, fun h h' => by omega, fun _ _ => c3 (by omega) (by omega)⟩⟩

omit hS in
/-- **Window for `r ≥ 2`**: outside `[lo, hi]` the rows are positive. -/
theorem window_pos (hall : ∀ t v, v ≠ x → v ≠ y → v = c t ∨ v = c (t + 1)) {lo hi : ℤ}
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
    (hPhi : ∀ t, hi ≤ t → PosAt (xs Bt c x) t ∧ PosAt (xs Bt c y) t)
    (hPlo : ∀ t, t ≤ lo → PosAt (xs Bt c x) t ∧ PosAt (xs Bt c y) t) (δ : ℤ) :
    (∀ t, PTest (Bt t) (Gt t) x y δ) ↔ ∀ t ∈ Finset.Icc lo hi, PTest (Bt t) (Gt t) x y δ := by
  refine L.window hR hr hG0 hx hy hall (Finset.Icc lo hi) (by simp [hlo, hhi]) (fun t => ?_)
    (fun t hd => ?_) δ
  · by_cases h1 : hi < t
    · refine ⟨hi, by simp; omega, fun δ => ?_⟩
      have : ∀ k : ℕ, CFs Bt Gt c x y (hi + k) δ ↔ CFs Bt Gt c x y hi δ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have := L.cfs_step hR hr hG0 hx hy (t := hi + k) (hPhi _ (by omega)).1
            (hPhi _ (by omega)).2 δ
          push_cast; rw [← add_assoc]; exact this.trans ih
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t - hi by omega)
      rw [show t = hi + k by omega]; exact this k
    by_cases h2 : t < lo
    · refine ⟨lo, by simp; omega, fun δ => ?_⟩
      have : ∀ k : ℕ, CFs Bt Gt c x y (lo - k) δ ↔ CFs Bt Gt c x y lo δ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          have := L.cfs_step hR hr hG0 hx hy (t := lo - (k + 1)) (hPlo _ (by omega)).1
            (hPlo _ (by omega)).2 δ
          push_cast
          rw [show lo - (k + 1) + 1 = lo - k by ring] at this
          exact this.symm.trans ih
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ lo - t by omega)
      rw [show t = lo - k by omega]; exact this k
    · exact ⟨t, by simp; omega, fun _ => Iff.rfl⟩
  · refine ⟨t, ?_, hd⟩
    simp only [Finset.mem_Icc]
    constructor
    · by_contra h; push Not at h
      exact L.not_dirF_of_pos hR hr hG0 hx hy (hPlo t h.le).1 (hPlo t h.le).2 hd
    · by_contra h; push Not at h
      exact L.not_dirF_of_pos hR hr hG0 hx hy (hPhi t h.le).1 (hPhi t h.le).2 hd

omit hS in
/-- **Period five of the centre tests** (`r = 1`). -/
lemma cfs_period (hr1 : r = 1) (t δ : ℤ) : CFs Bt Gt c x y (t + 5) δ ↔ CFs Bt Gt c x y t δ := by
  subst hr1
  have rx := L.recSeq hR hx hr.le
  have ry := L.recSeq hR hy hr.le
  have nz : ∀ {u : Fin n}, RecSeq 1 (xs Bt c u) → ∀ {s}, Inc Bt c u s →
      ∀ t, xs Bt c u (t - 1) ≠ 0 ∨ xs Bt c u t ≠ 0 := by
    intro u hu s hs t
    by_contra hc; push Not at hc
    have h0 := hu.eq_zero hc.1 hc.2
    rcases hs with h | h <;> exact h (h0 _)
  have dshift : ∀ {u : Fin n}, (∀ t, u ≠ c t) → RecSeq 1 (xs Bt c u) → ∀ {s : ℤ},
      Inc Bt c u s → lam Bt Gt c u (s + 5) = lam Bt Gt c u s - 1 := by
    intro u hu hrs s hs
    have hs5 : Inc Bt c u (s + 5) := by
      rcases hs with h | h
      · left; rwa [hrs.period]
      · right; rwa [show s + 5 - 2 = s - 2 + 5 by ring, hrs.period]
    have := L.lam_count hR hu hr hG0 5 hs (by exact_mod_cast hs5)
    rw [hrs.cnt_five (nz hrs hs)] at this
    push_cast at this; omega
  unfold CFs
  have px : xs Bt c x (t + 5) = xs Bt c x t := rx.period t
  have py : xs Bt c y (t + 5) = xs Bt c y t := ry.period t
  have px' : xs Bt c x (t + 5 - 1) = xs Bt c x (t - 1) := by
    rw [show t + 5 - 1 = t - 1 + 5 by ring, rx.period]
  have py' : xs Bt c y (t + 5 - 1) = xs Bt c y (t - 1) := by
    rw [show t + 5 - 1 = t - 1 + 5 by ring, ry.period]
  rw [px, py, px', py', show t + 5 + 1 = t + 1 + 5 by ring]
  refine and_congr (cf_congr fun a b => ?_) (cf_congr fun a b => ?_)
  · rw [dshift hx rx (Or.inl a), dshift hy ry (Or.inl b)]; ring
  · have ia : Inc Bt c x (t + 1) := Or.inr (by rw [show t + 1 - 2 = t - 1 by ring]; omega)
    have ib : Inc Bt c y (t + 1) := Or.inr (by rw [show t + 1 - 2 = t - 1 by ring]; omega)
    rw [dshift hx rx ia, dshift hy ry ib]; ring

omit hS in
/-- **Window for `r = 1`**: five consecutive times. -/
theorem window_one (hr1 : r = 1) (hall : ∀ t v, v ≠ x → v ≠ y → v = c t ∨ v = c (t + 1))
    (δ : ℤ) :
    (∀ t, PTest (Bt t) (Gt t) x y δ) ↔ ∀ t ∈ Finset.Icc (0 : ℤ) 4, PTest (Bt t) (Gt t) x y δ := by
  have mem : ∀ t : ℤ, t % 5 ∈ Finset.Icc (0 : ℤ) 4 := fun t => by
    simp only [Finset.mem_Icc]; omega
  refine L.window hR hr hG0 hx hy hall (Finset.Icc 0 4) (by simp) (fun t => ⟨t % 5, mem t,
    fun δ => int_period (fun t => CFs Bt Gt c x y t δ)
      (fun t => L.cfs_period hR hr hG0 hx hy hr1 t δ) t⟩) (fun t hd => ⟨t % 5, mem t, ?_⟩) δ
  subst hr1
  have rx := L.recSeq hR hx hr.le
  have ry := L.recSeq hR hy hr.le
  refine (int_period (fun t => DirF Bt c x y t) (fun t => ?_) t).1 hd
  unfold DirF
  simp only [rx.period, ry.period]

end IsLine

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
include L

/-- **Nonadjacent centres: the starting position suffices.** -/
theorem window_zero (hR : ∀ t, Bt t (c t) (c (t + 1)) = 0) {x y : Fin n} (hx : ∀ t, x ≠ c t)
    (hy : ∀ t, y ≠ c t) (hall : ∀ t v, v ≠ x → v ≠ y → v = c t ∨ v = c (t + 1)) (δ : ℤ) :
    (∀ t, PTest (Bt t) (Gt t) x y δ) ↔ PTest (Bt 0) (Gt 0) x y δ := by
  refine ⟨fun h => h 0, fun h0 t => ?_⟩
  have hv0 : ∀ v, v ≠ x → v ≠ y → v = c 0 ∨ v = c 1 := fun v h1 h2 => by
    simpa using hall 0 v h1 h2
  have hC : ∀ v, v ≠ x → v ≠ y → CTest (Bt t) (Gt t) x y v δ := fun v h1 h2 =>
    (L.ctest_const hR hx hy (hv0 v h1 h2) δ t).2 ((ptest_iff.1 h0).2 v h1 h2)
  refine ptest_iff.2 ⟨?_, hC⟩
  by_cases hd : ∃ v, (v = c 0 ∨ v = c 1) ∧ DirV (Bt 0) x y v
  · obtain ⟨v, hv, hdv⟩ := hd
    exact etest_of_ctest_dir (L.skew t) (L.ref t) ((L.dirV_const hR hx hy hv t).2 hdv)
      (hC v (fun e => by rcases hv with rfl | rfl <;> [exact hx 0 e.symm; exact hx 1 e.symm])
        (fun e => by rcases hv with rfl | rfl <;> [exact hy 0 e.symm; exact hy 1 e.symm]))
  · push Not at hd
    have hnd : ∀ t, ¬ DirV (Bt t) x y (c t) := fun t h => by
      rcases L.c_pair t with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1] at h; exact hd _ (Or.inl rfl) ((L.dirV_const hR hx hy (Or.inl rfl) t).1 h)
      · rw [h1] at h; exact hd _ (Or.inr rfl) ((L.dirV_const hR hx hy (Or.inr rfl) t).1 h)
    have hconst : ∀ t, ETest (Bt t) (Gt t) x y δ ↔ ETest (Bt 0) (Gt 0) x y δ := by
      refine int_spread _ 0 Iff.rfl (fun t _ ih => ?_) (fun t _ ih => ?_)
      · exact ((L.etest_step0 hR hx hy (hnd t) δ).2).trans ih
      · exact ((L.etest_step0 hR hx hy (hnd t) δ).2).symm.trans ih
    exact (hconst t).2 (ptest_iff.1 h0).1

end IsLine

end QuiverMutation.TLP

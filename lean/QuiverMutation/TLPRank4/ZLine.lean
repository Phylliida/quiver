import QuiverMutation.TLPRank4.Line
import QuiverMutation.TLPRank4.Seq

/-!
# The line of two alternating centres (TLP3)

[P10-PROOF, "Width lemma"]. A line `(Bt t, Gt t)_{t ∈ ℤ}` of formal plus steps at the centres `c t`
(alternating between two vertices): `Bt (t+1) = μ_{c t} (Bt t)` and `Gt (t+1) = fstep (Gt t)` on the
arrows. For an exterior vertex `u`:

* `xs u t = B_t(u, c t)`; `IsLine.second`: `B_t(c (t+1), u) = xs u (t-1)`; `IsLine.recSeq`:
  `xs u` satisfies `x_{t+1} = r [x_t]₊ - x_{t-1}` (`r` the constant central weight).
* `kap u t`, `kap' u t`: comparison costs from `u` to the first and second centre at time `t`;
  `IsLine.kap'_eq` (R1), `IsLine.kap'_succ` (R3), `IsLine.kap_succ` (R2).
* Slot costs `lam u s` (slot `s` is the centre mutated at time `s`, which is the second centre at
  time `s - 1`), incidence `Inc u s`; `IsLine.lam_count`: for incident slots `s ≤ s + m`,
  `lam u s - lam u (s+m)` is the number of block starts of `xs u` in `[s - 1, s + m - 1)`.
* **`IsLine.lam_diff`**: for two exterior vertices `x, y` and `r ≥ 1`, the differences
  `D s = lam x s - lam y s` at doubly incident slots vary by at most one [P10-PROOF: "L_s(u) is
  constant between marks and drops by one at each mark"].
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- A line of alternating formal plus steps at the centres `c t`. -/
structure IsLine (Bt : ℤ → Mat n) (Gt : ℤ → Fin n → Fin n → ℤ) (c : ℤ → Fin n) : Prop where
  skew : ∀ t, IsSkew (Bt t)
  ref : ∀ t, IsRef (Bt t) (Gt t)
  step : ∀ t, Bt (t + 1) = mutate (c t) (Bt t)
  gstep : ∀ t, EqOnArr (Bt (t + 1)) (Gt (t + 1)) (fstep (Bt t) (c t) (Gt t))
  alt : ∀ t, c (t + 2) = c t
  ne : ∀ t, c (t + 1) ≠ c t

section Defs

variable (Bt : ℤ → Mat n) (Gt : ℤ → Fin n → Fin n → ℤ) (c : ℤ → Fin n)

/-- `x_t(u) = B_t(u, c t)`. -/
def xs (u : Fin n) (t : ℤ) : ℤ := Bt t u (c t)

/-- Cost from `u` to the first centre at time `t`. -/
def kap (u : Fin n) (t : ℤ) : ℤ := cost (Bt t) (Gt t) u (c t)

/-- Cost from `u` to the second centre at time `t`. -/
def kap' (u : Fin n) (t : ℤ) : ℤ := cost (Bt t) (Gt t) u (c (t + 1))

/-- The slot cost: slot `s` is the first centre at time `s` and the second centre at time `s - 1`. -/
def lam (u : Fin n) (s : ℤ) : ℤ := if xs Bt c u s ≠ 0 then kap Bt Gt c u s else kap' Bt Gt c u (s - 1)

/-- `u` is incident to slot `s` in one of its two appearances. -/
def Inc (u : Fin n) (s : ℤ) : Prop := xs Bt c u s ≠ 0 ∨ xs Bt c u (s - 2) ≠ 0

end Defs

lemma int_const {α : Type*} (f : ℤ → α) (h : ∀ t, f (t + 1) = f t) : ∀ t, f t = f 0 := by
  intro t
  induction t using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [h, ih]
  | pred i ih => rw [← ih, ← h (-(i : ℤ) - 1), sub_add_cancel]

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
include L

lemma c_succ_succ (t : ℤ) : c (t + 1 + 1) = c t := by rw [add_assoc, one_add_one_eq_two, L.alt]

lemma c_succ_eq (t : ℤ) : c (t + 1) = c (t - 1) := by
  have := L.alt (t - 1); rwa [show t - 1 + 2 = t + 1 by ring] at this

lemma step' (t : ℤ) : Bt t = mutate (c (t - 1)) (Bt (t - 1)) := by
  have := L.step (t - 1); rwa [sub_add_cancel] at this

/-- The entry of the second centre. -/
lemma second (u : Fin n) (t : ℤ) : Bt t (c (t + 1)) u = xs Bt c u (t - 1) := by
  rw [L.step' t, L.c_succ_eq t, mutate_apply_k_left]
  have := L.skew (t - 1) u (c (t - 1))
  unfold xs; linarith

/-- The central weight is constant. -/
lemma central_const (t : ℤ) : Bt t (c t) (c (t + 1)) = Bt 0 (c 0) (c 1) := by
  have h := int_const (fun t => Bt t (c t) (c (t + 1))) (fun t => by
    simp only
    rw [L.c_succ_succ, L.step t, mutate_apply_k_right]
    have := L.skew t (c t) (c (t + 1))
    linarith) t
  simpa using h

section Exterior

variable {r : ℤ} (hR : ∀ t, Bt t (c t) (c (t + 1)) = r) {u : Fin n} (hu : ∀ t, u ≠ c t)
include hR hu

/-- **The recurrence** `x_{t+1} = r [x_t]₊ - x_{t-1}` [P10-PROOF]. -/
lemma recSeq (hr : 0 ≤ r) : RecSeq r (xs Bt c u) := by
  intro t
  have e := mutate_other (M := Bt t) (c := c t) (c' := c (t + 1)) (u := u) (by rw [hR]; exact hr)
    (hu t) (L.ne t)
  rw [← L.step t, hR] at e
  have s := L.skew t (c (t + 1)) u
  rw [L.second u t] at s
  show Bt (t + 1) u (c (t + 1)) = r * pos (Bt t u (c t)) - xs Bt c u (t - 1)
  rw [e, s]; ring

/-- The central formal degree stays `0`. -/
lemma central_deg (hr : 0 < r) (h0 : Gt 0 (c 0) (c 1) = 0) (t : ℤ) :
    Gt t (c t) (c (t + 1)) = 0 := by
  have rel : ∀ t, Gt (t + 1) (c (t + 1)) (c (t + 1 + 1)) = -Gt t (c t) (c (t + 1)) := by
    intro t
    rw [L.c_succ_succ]
    have harr : 0 < Bt (t + 1) (c (t + 1)) (c t) := by
      rw [L.step t, mutate_apply_k_right]
      have := L.skew t (c t) (c (t + 1)); rw [hR] at this; linarith
    rw [L.gstep t _ _ harr]
    unfold fstep
    rw [if_neg (L.ne t), if_pos rfl]
  have h := int_const (fun t => (Gt t (c t) (c (t + 1)))^2) (fun t => by simp only [rel]; ring) t
  simp only [Int.reduceAdd, h0] at h
  have : (Gt t (c t) (c (t + 1))) ^ 2 = 0 := by simpa using h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

variable (hr : 0 < r) (hG0 : ∀ t, Gt t (c t) (c (t + 1)) = 0)
include hr hG0

/-- **(R1)** costs to the two centres at one time. -/
lemma kap'_eq {t : ℤ} (h1 : xs Bt c u t ≠ 0) (h2 : xs Bt c u (t - 1) ≠ 0) :
    kap' Bt Gt c u t = kap Bt Gt c u t -
      (if xs Bt c u t < 0 ∧ xs Bt c u (t - 1) < 0 then 1 else 0) := by
  have := cost_second (M := Bt t) (G := Gt t) (c := c t) (c' := c (t + 1)) (u := u) (L.skew t)
    (L.ref t) (by rw [hR]; exact hr) (hG0 t) h1 (by rw [L.second]; exact h2)
  rw [L.second] at this
  exact this

/-- **(R3)** the cost to the mutated centre. -/
lemma kap'_succ {t : ℤ} (h : xs Bt c u t ≠ 0) :
    kap' Bt Gt c u (t + 1) = kap Bt Gt c u t - (if xs Bt c u t < 0 then 1 else 0) := by
  unfold kap' kap
  rw [L.c_succ_succ]
  have hne : Bt (t + 1) u (c t) ≠ 0 := by
    rw [L.step t, mutate_apply_k_right]; exact neg_ne_zero.2 h
  rw [(L.gstep t).cost_eq (L.skew (t + 1)) hne, L.step t]
  exact cost_mut_self (L.skew t) (hu t) h

/-- **(R2)** the cost to the other centre across a step. -/
lemma kap_succ {t : ℤ} (h1 : xs Bt c u (t - 1) ≠ 0) (h2 : xs Bt c u (t + 1) ≠ 0) :
    kap Bt Gt c u (t + 1) = kap' Bt Gt c u t := by
  unfold kap kap'
  have hne : Bt (t + 1) u (c (t + 1)) ≠ 0 := h2
  rw [(L.gstep t).cost_eq (L.skew (t + 1)) hne, L.step t]
  have hs := L.skew t (c (t + 1)) u
  rw [L.second] at hs
  refine cost_mut_other (L.skew t) (L.ref t) (by rw [hR]; exact hr) (hG0 t) (hu t) (hu (t + 1))
    (L.ne t) (by rw [hs]; exact neg_ne_zero.2 h1) ?_
  rw [← L.step t]; exact h2

lemma lam_of_ne {s : ℤ} (h : xs Bt c u s ≠ 0) : lam Bt Gt c u s = kap Bt Gt c u s := by
  unfold lam; rw [if_pos h]

lemma lam_of_prev {s : ℤ} (h : xs Bt c u (s - 2) ≠ 0) :
    lam Bt Gt c u s = kap' Bt Gt c u (s - 1) := by
  unfold lam
  split_ifs with h'
  · have := L.kap_succ hR hu hr hG0 (t := s - 1) (by rwa [show s - 1 - 1 = s - 2 by ring])
      (by rwa [sub_add_cancel])
    rwa [sub_add_cancel] at this
  · rfl

/-- **Local rule for consecutive incident slots.** -/
lemma lam_succ {σ : ℤ} (h1 : Inc Bt c u σ) (h2 : Inc Bt c u (σ + 1)) :
    lam Bt Gt c u (σ + 1) = lam Bt Gt c u σ - (if BSt (xs Bt c u) (σ - 1) then 1 else 0) := by
  have rs := L.recSeq hR hu hr.le
  have e1 := rs (σ - 1)
  rw [sub_add_cancel, show σ - 1 - 1 = σ - 2 by ring] at e1
  have e2 := rs σ
  have p1 := rpos_facts (show 1 ≤ r by omega) (xs Bt c u (σ - 1))
  have p2 := rpos_facts (show 1 ≤ r by omega) (xs Bt c u σ)
  unfold Inc at h1 h2
  rw [show σ + 1 - 2 = σ - 1 by ring] at h2
  unfold BSt
  simp only [show σ - 1 - 1 = σ - 2 by ring]
  by_cases a : xs Bt c u σ ≠ 0 <;> by_cases b : xs Bt c u (σ - 1) ≠ 0
  · -- (A)
    rw [L.lam_of_ne hR hu hr hG0 a, L.lam_of_prev hR hu hr hG0 (by rwa [show σ + 1 - 2 = σ - 1 by ring]),
      add_sub_cancel_right, L.kap'_eq hR hu hr hG0 a b]
    congr 1
    by_cases c1 : xs Bt c u (σ - 1) < 0 ∧ 0 ≤ xs Bt c u (σ - 2)
    · have := p1.1 c1.1.le
      rw [if_pos (show _ ∧ _ from ⟨by omega, c1.1⟩), if_pos c1]
    · rw [if_neg c1, if_neg (fun h => c1 ⟨h.2, by have := p1.1 h.2.le; omega⟩)]
  · -- (C): `x_{σ-1} = 0`, so `x_σ > 0`
    push Not at b
    have h3 : xs Bt c u (σ + 1) ≠ 0 := by rcases h2 with h | h; exact h; exact absurd b h
    have hpos : 0 < xs Bt c u σ := by
      rw [b] at e2; by_contra hh; have := p2.1 (by omega); omega
    rw [L.lam_of_ne hR hu hr hG0 a, L.lam_of_ne hR hu hr hG0 h3]
    have k1 := L.kap'_eq hR hu hr hG0 (t := σ + 1) h3 (by rwa [add_sub_cancel_right])
    have k3 := L.kap'_succ hR hu hr hG0 (t := σ) a
    rw [add_sub_cancel_right, if_neg (fun h => by omega)] at k1
    rw [if_neg (by omega)] at k3
    rw [if_neg (fun h => by omega)]
    omega
  · -- (B): `x_σ = 0`, so `x_{σ-1} > 0`
    push Not at a
    have h0 : xs Bt c u (σ - 2) ≠ 0 := by rcases h1 with h | h; exact absurd a h; exact h
    have hpos : 0 < xs Bt c u (σ - 1) := by
      rw [a] at e1; by_contra hh; have := p1.1 (by omega); omega
    rw [L.lam_of_prev hR hu hr hG0 h0, L.lam_of_prev hR hu hr hG0 (by rwa [show σ + 1 - 2 = σ - 1 by ring]),
      add_sub_cancel_right]
    have k1 := L.kap'_eq hR hu hr hG0 (t := σ - 1) b (by rwa [show σ - 1 - 1 = σ - 2 by ring])
    have k3 := L.kap'_succ hR hu hr hG0 (t := σ - 1) b
    rw [sub_add_cancel] at k3
    rw [if_neg (fun h => by omega)] at k1
    rw [if_neg (by omega)] at k3
    rw [if_neg (fun h => by omega)]
    omega
  · push Not at a b
    exfalso
    rcases h1 with h | h
    · exact h a
    · rw [a, b, pos_of_nonpos le_rfl, mul_zero] at e1; omega

/-- **Local rule across a slot without incidence** (the mark of a block `0, -, 0`). -/
lemma lam_skip {σ : ℤ} (h1 : Inc Bt c u σ) (h2 : ¬ Inc Bt c u (σ + 1)) :
    Inc Bt c u (σ + 2) ∧ lam Bt Gt c u (σ + 2) = lam Bt Gt c u σ - 1 ∧
      BSt (xs Bt c u) σ ∧ ¬ BSt (xs Bt c u) (σ - 1) := by
  have rs := L.recSeq hR hu hr.le
  have e1 := rs (σ - 1)
  rw [sub_add_cancel, show σ - 1 - 1 = σ - 2 by ring] at e1
  have e2 := rs σ
  have e3 := rs (σ + 1)
  rw [add_sub_cancel_right] at e3
  have p2 := rpos_facts (show 1 ≤ r by omega) (xs Bt c u σ)
  unfold Inc at h1 h2
  rw [show σ + 1 - 2 = σ - 1 by ring] at h2
  push Not at h2
  obtain ⟨z1, z0⟩ := h2
  rw [z0, pos_of_nonpos le_rfl, mul_zero, zero_sub] at e1
  rw [z0, sub_zero] at e2
  have hne : xs Bt c u σ ≠ 0 := by rcases h1 with h | h; exact h; omega
  have hneg : xs Bt c u σ < 0 := by
    by_contra hh; have := p2.2.1 (by omega); omega
  rw [z1, pos_of_nonpos le_rfl, mul_zero, zero_sub] at e3
  refine ⟨Or.inl (by rw [show σ + 2 = σ + 1 + 1 by ring, e3]; omega), ?_, ⟨hneg, by rw [z0]⟩,
    fun h => by have := h.1; omega⟩
  rw [L.lam_of_prev hR hu hr hG0 (by rwa [show σ + 2 - 2 = σ by ring]), L.lam_of_ne hR hu hr hG0 hne,
    show σ + 2 - 1 = σ + 1 by ring, L.kap'_succ hR hu hr hG0 hne, if_pos hneg]

/-- **Counting formula** [P10-PROOF: "L_s(u) is constant between marks and drops by one at each
mark"]: between incident slots the slot cost drops by the number of block starts. -/
lemma lam_count : ∀ (m : ℕ) {s : ℤ}, Inc Bt c u s → Inc Bt c u (s + m) →
    lam Bt Gt c u s - lam Bt Gt c u (s + m) = cnt (BSt (xs Bt c u)) (s - 1) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s hs hsm
    rcases m with _ | m
    · simp [cnt]
    by_cases hs1 : Inc Bt c u (s + 1)
    · have e := L.lam_succ hR hu hr hG0 hs hs1
      have ih' := ih m (by omega) hs1
        (by rwa [show s + 1 + (m : ℤ) = s + ((m + 1 : ℕ) : ℤ) by push_cast; ring])
      rw [show s + 1 + (m : ℤ) = s + ((m + 1 : ℕ) : ℤ) by push_cast; ring,
        show s + 1 - 1 = s by ring] at ih'
      rw [cnt_succ', show s - 1 + 1 = s by ring]
      by_cases hb : BSt (xs Bt c u) (s - 1)
      · rw [if_pos hb] at e ⊢; push_cast at ih' ⊢; omega
      · rw [if_neg hb] at e ⊢; push_cast at ih' ⊢; omega
    · obtain ⟨hs2, e, hb, hb'⟩ := L.lam_skip hR hu hr hG0 hs hs1
      rcases m with _ | m
      · exfalso; apply hs1; simpa using hsm
      have ih' := ih m (by omega) hs2
        (by rwa [show s + 2 + (m : ℤ) = s + ((m + 1 + 1 : ℕ) : ℤ) by push_cast; ring])
      rw [show s + 2 + (m : ℤ) = s + ((m + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
        show s + 2 - 1 = s + 1 by ring] at ih'
      rw [cnt_succ', cnt_succ', show s - 1 + 1 = s by ring, if_neg hb', if_pos hb]
      push_cast at ih' ⊢
      omega

end Exterior

/-- **The slot-cost differences of two exterior vertices vary by at most one** (`r ≥ 1`)
[P10-PROOF, "Width lemma": the difference is `S - 1` between the two drops and `S` otherwise]. -/
lemma lam_diff {r : ℤ} (hR : ∀ t, Bt t (c t) (c (t + 1)) = r) (hr : 0 < r)
    (hG0 : ∀ t, Gt t (c t) (c (t + 1)) = 0) {x y : Fin n} (hx : ∀ t, x ≠ c t)
    (hy : ∀ t, y ≠ c t) {s s' : ℤ} (hxs : Inc Bt c x s) (hys : Inc Bt c y s)
    (hxs' : Inc Bt c x s') (hys' : Inc Bt c y s') :
    (lam Bt Gt c x s - lam Bt Gt c y s) - (lam Bt Gt c x s' - lam Bt Gt c y s') ≤ 1 := by
  have nz : ∀ {u : Fin n}, (∀ t, u ≠ c t) → ∀ {s}, Inc Bt c u s →
      ∀ t, xs Bt c u (t - 1) ≠ 0 ∨ xs Bt c u t ≠ 0 := by
    intro u hu s hs t
    by_contra hc
    push Not at hc
    have h0 := (L.recSeq hR hu hr.le).eq_zero hc.1 hc.2
    rcases hs with h | h <;> exact h (h0 _)
  have key : ∀ {s s' : ℤ}, s ≤ s' → Inc Bt c x s → Inc Bt c y s → Inc Bt c x s' → Inc Bt c y s' →
      |(lam Bt Gt c x s - lam Bt Gt c y s) - (lam Bt Gt c x s' - lam Bt Gt c y s')| ≤ 1 := by
    intro s s' hle h1 h2 h3 h4
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle)
    have e : s' = s + m := by omega
    subst e
    have cx := L.lam_count hR hx hr hG0 m h1 h3
    have cy := L.lam_count hR hy hr hG0 m h2 h4
    have d := RecSeq.cnt_diff_le (L.recSeq hR hx hr.le) (L.recSeq hR hy hr.le) (by omega)
      (nz hx h1) (nz hy h2) (s - 1) m
    rw [abs_le]; constructor <;> omega
  rcases le_total s s' with h | h
  · exact (abs_le.1 (key h hxs hys hxs' hys')).2
  · have := abs_le.1 (key h hxs' hys' hxs hys); linarith

end IsLine

end QuiverMutation.TLP

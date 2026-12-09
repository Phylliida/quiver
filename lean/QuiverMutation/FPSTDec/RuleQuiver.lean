import QuiverMutation.FPSTDec.GridQuiver

/-!
# Rule quivers and source flips

Notes: `docs/formalization-survey/agents/FPDEC.md` (FPDEC2, step 4); astraprover's proof
(`docs/prover-prompts-2026-12-08/P1-PROOF.md` §2).

`rq o u v`: the quiver on the box whose horizontal path `1 — 2 — ⋯ — p` is oriented by `o` (`o e = 1` means
`e → e + 1`, `o e = -1` means `e + 1 → e`), whose vertical paths are oriented from odd to even levels, and which has
the diagonal `(y, t) → (x, s)` in every square with horizontal edge `x → y` and vertical edge `s → t`.

* **`batch1`**, **`batch2`**: the source flip at a column `x` (mutate the even-level vertices of column `x`, then the
  odd-level ones) turns `RQ o` into `RQ (flipO o x)`.
-/

namespace QuiverMutation.FPSTDec

open Finset QuiverMutation

/-- Horizontal edge values. -/
def hv (o : ℕ → ℤ) (a b : ℕ) : ℤ := if b = a + 1 then o a else if a = b + 1 then -o b else 0

/-- Vertical edges: from odd to even levels. -/
def vv (a b : ℕ) : ℤ := if b = a + 1 ∨ a = b + 1 then (if a % 2 = 1 then 1 else -1) else 0

/-- Diagonal rule. -/
def dd (h v : ℤ) : ℤ := if h = -1 ∧ v = -1 then 1 else if h = 1 ∧ v = 1 then -1 else 0

/-- The rule quiver entries. -/
def rq (o : ℕ → ℤ) (u v : ℕ × ℕ) : ℤ :=
  (if u.2 = v.2 then hv o u.1 v.1 else 0) + (if u.1 = v.1 then vv u.2 v.2 else 0) +
    dd (hv o u.1 v.1) (vv u.2 v.2)

lemma hv_skew (o : ℕ → ℤ) (a b : ℕ) : hv o b a = -hv o a b := by unfold hv; split_ifs <;> omega

lemma vv_skew (a b : ℕ) : vv b a = -vv a b := by unfold vv; split_ifs <;> omega

lemma dd_neg (h v : ℤ) : dd (-h) (-v) = -dd h v := by unfold dd; split_ifs <;> omega

lemma rq_skew (o : ℕ → ℤ) (u v : ℕ × ℕ) : rq o v u = -rq o u v := by
  unfold rq; rw [hv_skew o u.1 v.1, vv_skew u.2 v.2, dd_neg]
  have e1 : (v.2 = u.2) ↔ (u.2 = v.2) := eq_comm
  have e2 : (v.1 = u.1) ↔ (u.1 = v.1) := eq_comm
  simp only [e1, e2]
  split_ifs <;> ring

lemma hv_self (o : ℕ → ℤ) (a : ℕ) : hv o a a = 0 := by unfold hv; simp

lemma vv_par {a b : ℕ} (h : a % 2 = b % 2) : vv a b = 0 := by unfold vv; split_ifs <;> omega

lemma dd_zero (v : ℤ) : dd 0 v = 0 := by unfold dd; simp

lemma rq_same (o : ℕ → ℤ) {u v : ℕ × ℕ} (h1 : u.1 = v.1) (h2 : u.2 % 2 = v.2 % 2) : rq o u v = 0 := by
  unfold rq; rw [h1, hv_self, vv_par h2, dd_zero]; simp

section rule

variable (p q : ℕ)

/-- The rule quiver on `Fin (p * q)`. -/
def RQ (o : ℕ → ℤ) : Mat (p * q) := fun k l => rq o (crd p q k) (crd p q l)

lemma RQ_skew (o : ℕ → ℤ) : IsSkew (RQ p q o) := fun _ _ => rq_skew o _ _

/-- `x` is a source of the horizontal path. -/
def IsSrc (o : ℕ → ℤ) (x : ℕ) : Prop :=
  ∀ e, 1 ≤ e → e + 1 ≤ p → (e = x → o e = 1) ∧ (e + 1 = x → o e = -1)

/-- `x` is a sink of the horizontal path. -/
def IsSnk (o : ℕ → ℤ) (x : ℕ) : Prop :=
  ∀ e, 1 ≤ e → e + 1 ≤ p → (e = x → o e = -1) ∧ (e + 1 = x → o e = 1)

/-- Reversing the horizontal edges at `x`. -/
def flipO (o : ℕ → ℤ) (x : ℕ) : ℕ → ℤ := fun e => if e + 1 = x ∨ e = x then -o e else o e

lemma isSnk_flip {o : ℕ → ℤ} {x : ℕ} (hS : IsSrc p o x) : IsSnk p (flipO o x) x := by
  intro e h1 h2
  have := hS e h1 h2
  simp only [flipO]; split_ifs <;> omega

set_option maxHeartbeats 2000000 in
/-- Row of a source column. -/
lemma rq_src_row {o : ℕ → ℤ} {x : ℕ} (hS : IsSrc p o x) (hx : 1 ≤ x ∧ x ≤ p) (s : ℕ) (v : ℕ × ℕ)
    (hv : InBox p q v) :
    rq o (x, s) v = if v.2 = s ∧ (v.1 + 1 = x ∨ v.1 = x + 1) then 1
      else if v.1 = x ∧ (v.2 = s + 1 ∨ s = v.2 + 1) then (if s % 2 = 1 then 1 else -1)
      else if (v.1 + 1 = x ∨ v.1 = x + 1) ∧ (v.2 = s + 1 ∨ s = v.2 + 1) ∧ s % 2 = 1 then -1 else 0 := by
  obtain ⟨v1, v2⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := hv
  simp only at b1 b2 b3 b4 ⊢
  have ho2 : v1 = x + 1 → o x = 1 := fun h => (hS x hx.1 (by omega)).1 rfl
  have ho1 : v1 + 1 = x → o v1 = -1 := fun h => (hS v1 b1 (by omega)).2 h
  unfold rq hv vv dd; simp only
  split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false] at *) <;> omega

set_option maxHeartbeats 2000000 in
/-- Row of a sink column. -/
lemma rq_snk_row {o : ℕ → ℤ} {x : ℕ} (hS : IsSnk p o x) (hx : 1 ≤ x ∧ x ≤ p) (s : ℕ) (v : ℕ × ℕ)
    (hv : InBox p q v) :
    rq o (x, s) v = if v.2 = s ∧ (v.1 + 1 = x ∨ v.1 = x + 1) then -1
      else if v.1 = x ∧ (v.2 = s + 1 ∨ s = v.2 + 1) then (if s % 2 = 1 then 1 else -1)
      else if (v.1 + 1 = x ∨ v.1 = x + 1) ∧ (v.2 = s + 1 ∨ s = v.2 + 1) ∧ s % 2 = 0 then 1 else 0 := by
  obtain ⟨v1, v2⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := hv
  simp only at b1 b2 b3 b4 ⊢
  have ho2 : v1 = x + 1 → o x = -1 := fun h => (hS x hx.1 (by omega)).1 rfl
  have ho1 : v1 + 1 = x → o v1 = 1 := fun h => (hS v1 b1 (by omega)).2 h
  unfold rq hv vv dd; simp only
  split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false] at *) <;> omega

lemma hv_flip_away (o : ℕ → ℤ) {x a b : ℕ} (ha : a ≠ x) (hb : b ≠ x) : hv (flipO o x) a b = hv o a b := by
  unfold hv flipO; split_ifs <;> first | rfl | omega

lemma rq_away (o : ℕ → ℤ) {x : ℕ} {u v : ℕ × ℕ} (hu : u.1 ≠ x) (hv : v.1 ≠ x) :
    rq (flipO o x) u v = rq o u v := by
  unfold rq; rw [hv_flip_away o hu hv]

/-! ### First batch -/

/-- Even levels of column `x`. -/
def c1 (x : ℕ) : List (Fin (p * q)) := flt (fun k => (crd p q k).1 = x ∧ (crd p q k).2 % 2 = 0)

/-- Odd levels of column `x`. -/
def c2 (x : ℕ) : List (Fin (p * q)) := flt (fun k => (crd p q k).1 = x ∧ (crd p q k).2 % 2 = 1)

/-- New arrows of the first batch. -/
def al (x : ℕ) (u v : ℕ × ℕ) : ℤ :=
  if u.1 = x ∧ (v.1 + 1 = x ∨ v.1 = x + 1) ∧ v.2 % 2 = 0 ∧ (u.2 = v.2 + 1 ∨ v.2 = u.2 + 1) then 1 else 0

/-- The intermediate quiver. -/
def q1 (o : ℕ → ℤ) (x : ℕ) (u v : ℕ × ℕ) : ℤ :=
  if (u.1 = x ∧ u.2 % 2 = 0) ∨ (v.1 = x ∧ v.2 % 2 = 0) then -rq o u v else rq o u v + al x u v - al x v u

/-- The intermediate quiver on `Fin (p * q)`. -/
def Q1 (o : ℕ → ℤ) (x : ℕ) : Mat (p * q) := fun k l => q1 o x (crd p q k) (crd p q l)

lemma c1_nonadj (o : ℕ → ℤ) (x : ℕ) : ∀ k ∈ c1 p q x, ∀ k' ∈ c1 p q x, RQ p q o k k' = 0 := by
  intro k hk k' hk'
  simp only [c1, mem_flt] at hk hk'
  exact rq_same o (by omega) (by omega)

set_option maxHeartbeats 2000000 in
lemma sum1 {o : ℕ → ℤ} {x : ℕ} (hS : IsSrc p o x) (hx : 1 ≤ x ∧ x ≤ p) (u v w : ℕ × ℕ)
    (hu : InBox p q u) (hv : InBox p q v) :
    (if w.1 = x ∧ w.2 % 2 = 0 then pos (rq o u w) * pos (rq o w v) - pos (-rq o u w) * pos (-rq o w v) else 0) =
    (if w = (x, v.2) then al x u v else 0) - (if w = (x, u.2) then al x v u else 0) := by
  obtain ⟨w1, w2⟩ := w
  by_cases hw : w1 = x ∧ w2 % 2 = 0
  · have e : (w1, w2) = (x, w2) := by rw [hw.1]
    rw [if_pos hw, e, rq_skew o (x, w2) u, rq_src_row p q hS hx w2 u hu, rq_src_row p q hS hx w2 v hv]
    have hw2 := hw.2
    obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
    unfold al; simp only [Prod.mk.injEq] at hw2 ⊢
    split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false] at *) <;> first | omega | simp [pos]
  · rw [if_neg hw]; unfold al; simp only [Prod.mk.injEq]; split_ifs <;> omega

theorem batch1 {o : ℕ → ℤ} {x : ℕ} (hS : IsSrc p o x) (hx : 1 ≤ x ∧ x ≤ p) :
    mutateSeq (c1 p q x) (RQ p q o) = Q1 p q o x := by
  ext i j
  rw [mutateSeq_batch (RQ_skew p q o) (c1 p q x) (flt_nodup _) (c1_nonadj p q o x) i j]
  by_cases h : i ∈ c1 p q x ∨ j ∈ c1 p q x
  · rw [if_pos h]
    simp only [c1, mem_flt] at h
    simp only [Q1, q1, if_pos h, RQ]
  · rw [if_neg h]
    simp only [c1, mem_flt] at h
    simp only [Q1, q1, if_neg h, RQ]
    rw [c1, sum_flt]
    rw [Finset.sum_congr rfl fun k _ =>
      sum1 p q hS hx (crd p q i) (crd p q j) (crd p q k) (crd_box p q i) (crd_box p q j)]
    simp only [Finset.sum_sub_distrib, sum_crd_ite]
    have hi := crd_box p q i; have hj := crd_box p q j
    rw [dif_pos ⟨hx.1, hx.2, hj.2.2.1, hj.2.2.2⟩, dif_pos ⟨hx.1, hx.2, hi.2.2.1, hi.2.2.2⟩]
    ring

/-! ### Second batch -/

lemma q1_skew (o : ℕ → ℤ) (x : ℕ) (u v : ℕ × ℕ) : q1 o x v u = -q1 o x u v := by
  unfold q1; rw [rq_skew o u v]
  have e : ((v.1 = x ∧ v.2 % 2 = 0) ∨ (u.1 = x ∧ u.2 % 2 = 0)) ↔
      ((u.1 = x ∧ u.2 % 2 = 0) ∨ (v.1 = x ∧ v.2 % 2 = 0)) := or_comm
  simp only [e]; split_ifs <;> ring

lemma Q1_skew (o : ℕ → ℤ) (x : ℕ) : IsSkew (Q1 p q o x) := fun _ _ => q1_skew o x _ _

/-- New arrows of the second batch. -/
def al2 (x : ℕ) (u v : ℕ × ℕ) : ℤ :=
  if u.1 = x ∧ (v.1 + 1 = x ∨ v.1 = x + 1) ∧ v.2 % 2 = 1 ∧ (u.2 = v.2 + 1 ∨ v.2 = u.2 + 1) then 1 else 0

lemma c2_nonadj (o : ℕ → ℤ) (x : ℕ) : ∀ k ∈ c2 p q x, ∀ k' ∈ c2 p q x, Q1 p q o x k k' = 0 := by
  intro k hk k' hk'
  simp only [c2, mem_flt] at hk hk'
  simp only [Q1, q1]
  rw [if_neg (by omega), rq_same o (by omega) (by omega)]
  unfold al
  rw [if_neg (by omega), if_neg (by omega)]
  ring

set_option maxHeartbeats 4000000 in
/-- Column of the intermediate quiver at an odd level. -/
lemma q1_col {o : ℕ → ℤ} {x : ℕ} (hS : IsSrc p o x) (hx : 1 ≤ x ∧ x ≤ p) (s : ℕ) (hs : s % 2 = 1)
    (u : ℕ × ℕ) (hu : InBox p q u) :
    q1 o x u (x, s) = if u.1 = x ∧ (u.2 + 1 = s ∨ u.2 = s + 1) then 1
      else if u.2 = s ∧ (u.1 + 1 = x ∨ u.1 = x + 1) then -1 else 0 := by
  unfold q1
  rw [rq_skew o (x, s) u, rq_src_row p q hS hx s u hu]
  obtain ⟨u1, u2⟩ := u
  unfold al; simp only [hs]
  split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> omega

set_option maxHeartbeats 4000000 in
lemma sum2 {o : ℕ → ℤ} {x : ℕ} (hS : IsSrc p o x) (hx : 1 ≤ x ∧ x ≤ p) (u v w : ℕ × ℕ)
    (hu : InBox p q u) (hv : InBox p q v) :
    (if w.1 = x ∧ w.2 % 2 = 1 then
      pos (q1 o x u w) * pos (q1 o x w v) - pos (-q1 o x u w) * pos (-q1 o x w v) else 0) =
    (if w = (x, v.2) then al2 x u v else 0) - (if w = (x, u.2) then al2 x v u else 0) := by
  obtain ⟨w1, w2⟩ := w
  by_cases hw : w1 = x ∧ w2 % 2 = 1
  · have e : (w1, w2) = (x, w2) := by rw [hw.1]
    rw [if_pos hw, e, q1_skew o x v (x, w2), q1_col p q hS hx w2 hw.2 u hu, q1_col p q hS hx w2 hw.2 v hv]
    have hw2 := hw.2
    obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
    unfold al2; simp only [Prod.mk.injEq] at hw2 ⊢
    split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> first | omega | simp [pos]
  · rw [if_neg hw]; unfold al2; simp only [Prod.mk.injEq]; split_ifs <;> omega

set_option maxHeartbeats 8000000 in
lemma fin2_x {o : ℕ → ℤ} {x : ℕ} (hS : IsSrc p o x) (hx : 1 ≤ x ∧ x ≤ p) (s : ℕ) (v : ℕ × ℕ)
    (hv : InBox p q v) :
    (if (x = x ∧ s % 2 = 1) ∨ (v.1 = x ∧ v.2 % 2 = 1) then -q1 o x (x, s) v
      else q1 o x (x, s) v + al2 x (x, s) v - al2 x v (x, s)) = rq (flipO o x) (x, s) v := by
  rw [rq_snk_row p q (isSnk_flip p hS) hx s v hv]
  unfold q1
  rw [rq_src_row p q hS hx s v hv]
  obtain ⟨v1, v2⟩ := v
  unfold al al2
  simp only [true_and]
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs <;> simp only [hs] <;>
    split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true] at *) <;> omega

lemma fin2 {o : ℕ → ℤ} {x : ℕ} (hS : IsSrc p o x) (hx : 1 ≤ x ∧ x ≤ p) (u v : ℕ × ℕ)
    (hu : InBox p q u) (hv : InBox p q v) :
    (if (u.1 = x ∧ u.2 % 2 = 1) ∨ (v.1 = x ∧ v.2 % 2 = 1) then -q1 o x u v
      else q1 o x u v + al2 x u v - al2 x v u) = rq (flipO o x) u v := by
  by_cases hu1 : u.1 = x
  · obtain ⟨u1, u2⟩ := u; simp only at hu1; subst hu1
    exact fin2_x p q hS hx u2 v hv
  by_cases hv1 : v.1 = x
  · obtain ⟨v1, v2⟩ := v; simp only at hv1; subst hv1
    have h := fin2_x p q hS hx v2 u hu
    rw [rq_skew (flipO o v1) (v1, v2) u, ← h, q1_skew o v1 (v1, v2) u]
    by_cases hc : (u.1 = v1 ∧ u.2 % 2 = 1) ∨ (v1 = v1 ∧ v2 % 2 = 1)
    · rw [if_pos hc, if_pos hc.symm]; try ring
    · rw [if_neg hc, if_neg (fun h' => hc h'.symm)]; try ring
  · unfold q1 al al2
    rw [rq_away o hu1 hv1]
    simp only [hu1, hv1, false_and, or_self, if_false]
    ring

theorem batch2 {o : ℕ → ℤ} {x : ℕ} (hS : IsSrc p o x) (hx : 1 ≤ x ∧ x ≤ p) :
    mutateSeq (c2 p q x) (Q1 p q o x) = RQ p q (flipO o x) := by
  ext i j
  rw [mutateSeq_batch (Q1_skew p q o x) (c2 p q x) (flt_nodup _) (c2_nonadj p q o x) i j]
  have hfin := fin2 p q hS hx (crd p q i) (crd p q j) (crd_box p q i) (crd_box p q j)
  by_cases h : i ∈ c2 p q x ∨ j ∈ c2 p q x
  · rw [if_pos h]
    simp only [c2, mem_flt] at h
    rw [if_pos h] at hfin
    exact hfin
  · rw [if_neg h]
    simp only [c2, mem_flt] at h
    rw [if_neg h] at hfin
    rw [c2, sum_flt]
    simp only [Q1]
    rw [Finset.sum_congr rfl fun k _ =>
      sum2 p q hS hx (crd p q i) (crd p q j) (crd p q k) (crd_box p q i) (crd_box p q j)]
    simp only [Finset.sum_sub_distrib, sum_crd_ite]
    have hi := crd_box p q i; have hj := crd_box p q j
    rw [dif_pos ⟨hx.1, hx.2, hj.2.2.1, hj.2.2.2⟩, dif_pos ⟨hx.1, hx.2, hi.2.2.1, hi.2.2.2⟩]
    simp only [RQ]
    rw [← hfin]
    ring

/-- **Source flip.** -/
theorem flip_mutEquiv {o : ℕ → ℤ} {x : ℕ} (hS : IsSrc p o x) (hx : 1 ≤ x ∧ x ≤ p) :
    MutEquiv (RQ p q o) (RQ p q (flipO o x)) :=
  ⟨c1 p q x ++ c2 p q x, 1, by rw [mutateSeq_append, batch1 p q hS hx, batch2 p q hS hx]; rfl⟩

end rule

end QuiverMutation.FPSTDec

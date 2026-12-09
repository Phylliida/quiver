import QuiverMutation.FPSTDec.RuleQuiver

/-!
# From the forward rule quiver to the square grid

Notes: `docs/formalization-survey/agents/FPDEC.md` (FPDEC2, step 4); astraprover's proof
(`docs/prover-prompts-2026-12-08/P1-PROOF.md` §2).

* Orientation family `Ofam m j`: flipping the source `j + 1` gives `Ofam m (j + 1)`; `Ofam m (2m)` agrees with
  `Ofam (m - 1) 0` on all edges; `Ofam (p / 2) 0` is the forward orientation and `Ofam 0 0` the bipartite one
  (`bipO`: odd columns are sources). Hence **`fwd_bip`**: `RQ (fun _ => 1)` and `RQ bipO` are mutation equivalent.
* **`batchP`**: mutating the vertices `(i, j)` with `i` odd and `j` even of `RQ bipO` gives `gridBs 0`.
* **`rq_fwd_grid`**: `MutEquiv (RQ p q (fun _ => 1)) (gridBs p q 0)`.
-/

namespace QuiverMutation.FPSTDec

open Finset QuiverMutation

/-- The bipartite orientation: odd columns are sources. -/
def bipO (e : ℕ) : ℤ := if e % 2 = 1 then 1 else -1

/-- The orientation family of the flip sequence. -/
def Ofam (m j e : ℕ) : ℤ := if e < j then 1 else if e = j then -1 else if e ≤ 2 * m then 1 else bipO e

section seq

variable (p q : ℕ)

lemma hv_congr {o o' : ℕ → ℤ} (h : ∀ e, 1 ≤ e → e + 1 ≤ p → o e = o' e) {a b : ℕ}
    (ha : 1 ≤ a ∧ a ≤ p) (hb : 1 ≤ b ∧ b ≤ p) : hv o a b = hv o' a b := by
  unfold hv
  split_ifs
  · exact h a (by omega) (by omega)
  · rw [h b (by omega) (by omega)]
  · rfl

lemma RQ_congr {o o' : ℕ → ℤ} (h : ∀ e, 1 ≤ e → e + 1 ≤ p → o e = o' e) : RQ p q o = RQ p q o' := by
  ext k l
  have hk := crd_box p q k; have hl := crd_box p q l
  simp only [RQ, rq]
  rw [hv_congr p h ⟨hk.1, hk.2.1⟩ ⟨hl.1, hl.2.1⟩]

lemma Ofam_src (m j : ℕ) (hj : j < 2 * m) : IsSrc p (Ofam m j) (j + 1) := by
  intro e _ _
  unfold Ofam bipO
  constructor <;> intro h <;> split_ifs <;> omega

lemma Ofam_flip (m j : ℕ) (hj : j < 2 * m) : flipO (Ofam m j) (j + 1) = Ofam m (j + 1) := by
  funext e
  unfold flipO Ofam bipO
  split_ifs <;> omega

lemma Ofam_next (m : ℕ) : ∀ e, 1 ≤ e → e + 1 ≤ p → Ofam (m + 1) (2 * (m + 1)) e = Ofam m 0 e := by
  intro e h1 _
  unfold Ofam bipO
  split_ifs <;> omega

theorem stage_seq (m : ℕ) (hm : 2 * m ≤ p) :
    ∀ j, j ≤ 2 * m → MutEquiv (RQ p q (Ofam m 0)) (RQ p q (Ofam m j))
  | 0, _ => ⟨[], 1, rfl⟩
  | j + 1, hj => by
    have h := flip_mutEquiv p q (Ofam_src p m j (by omega)) (x := j + 1) ⟨by omega, by omega⟩
    rw [Ofam_flip m j (by omega)] at h
    exact (stage_seq m hm j (by omega)).trans h

theorem all_seq : ∀ M, 2 * M ≤ p → MutEquiv (RQ p q (Ofam M 0)) (RQ p q (Ofam 0 0))
  | 0, _ => ⟨[], 1, rfl⟩
  | M + 1, hM => by
    have h1 := stage_seq p q (M + 1) hM (2 * (M + 1)) le_rfl
    rw [RQ_congr p q (Ofam_next p M)] at h1
    exact h1.trans (all_seq M (by omega))

/-- **Forward to bipartite.** -/
theorem fwd_bip : MutEquiv (RQ p q (fun _ => 1)) (RQ p q bipO) := by
  have h := all_seq p q (p / 2) (by omega)
  rw [RQ_congr p q (o := Ofam (p / 2) 0) (o' := fun _ => 1) (fun e h1 h2 => by show Ofam (p / 2) 0 e = 1; unfold Ofam; split_ifs <;> omega),
    RQ_congr p q (o := Ofam 0 0) (o' := bipO) (fun e h1 _ => by unfold Ofam; split_ifs <;> omega)] at h
  exact h

/-! ### The parity mutation -/

/-- The class `(odd, even)`. -/
def cp : List (Fin (p * q)) := flt (fun k => (crd p q k).1 % 2 = 1 ∧ (crd p q k).2 % 2 = 0)

lemma rq_row' (o : ℕ → ℤ) {u v : ℕ × ℕ} (h : u.2 = v.2) : rq o u v = hv o u.1 v.1 := by
  unfold rq; rw [h, vv_par rfl]; unfold dd; simp

lemma rq_col' (o : ℕ → ℤ) {u v : ℕ × ℕ} (h1 : u.1 = v.1) (h2 : u.2 ≠ v.2) : rq o u v = vv u.2 v.2 := by
  unfold rq; rw [h1, hv_self, dd_zero]; simp [h2]

lemma rq_diag' (o : ℕ → ℤ) {u v : ℕ × ℕ} (h1 : u.1 ≠ v.1) (h2 : u.2 ≠ v.2) :
    rq o u v = dd (hv o u.1 v.1) (vv u.2 v.2) := by
  unfold rq; simp [h1, h2]

lemma rq_cp_zero {u v : ℕ × ℕ} (hu1 : u.1 % 2 = 1) (hu2 : u.2 % 2 = 0) (hv1 : v.1 % 2 = 1) (hv2 : v.2 % 2 = 0) :
    rq bipO u v = 0 := by
  unfold rq dd hv vv bipO
  split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true,
    not_true_eq_false, false_or, or_false] at *) <;> omega

lemma cp_nonadj : ∀ k ∈ cp p q, ∀ k' ∈ cp p q, RQ p q bipO k k' = 0 := by
  intro k hk k' hk'
  simp only [cp, mem_flt] at hk hk'
  exact rq_cp_zero hk.1 hk.2 hk'.1 hk'.2

lemma rq_C {x t : ℕ} (hx : x % 2 = 1) (ht : t % 2 = 0) (u : ℕ × ℕ) :
    rq bipO u (x, t) = if u.1 = x ∧ (u.2 + 1 = t ∨ u.2 = t + 1) then 1
      else if u.2 = t ∧ (u.1 + 1 = x ∨ u.1 = x + 1) then -1 else 0 := by
  obtain ⟨u1, u2⟩ := u
  unfold rq dd hv vv bipO; simp only
  split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true,
    not_true_eq_false, false_or, or_false] at *) <;> omega

/-- New arrows of the parity mutation. -/
def de (u v : ℕ × ℕ) : ℤ :=
  if u.1 % 2 = 1 ∧ v.2 % 2 = 0 ∧ (u.2 = v.2 + 1 ∨ v.2 = u.2 + 1) ∧ (u.1 = v.1 + 1 ∨ v.1 = u.1 + 1) then 1 else 0

set_option maxHeartbeats 4000000 in
lemma sumP (u v w : ℕ × ℕ) :
    (if w.1 % 2 = 1 ∧ w.2 % 2 = 0 then
      pos (rq bipO u w) * pos (rq bipO w v) - pos (-rq bipO u w) * pos (-rq bipO w v) else 0) =
    (if w = (u.1, v.2) then de u v else 0) - (if w = (v.1, u.2) then de v u else 0) := by
  obtain ⟨w1, w2⟩ := w
  by_cases hw : w1 % 2 = 1 ∧ w2 % 2 = 0
  · rw [if_pos hw, rq_skew bipO v (w1, w2), rq_C hw.1 hw.2 u, rq_C hw.1 hw.2 v]
    obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
    have hw1 := hw.1; have hw2 := hw.2
    unfold de; simp only [Prod.mk.injEq]
    split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true,
      not_true_eq_false, false_or, or_false] at *) <;> first | omega | simp [pos]
  · rw [if_neg hw]; unfold de; simp only [Prod.mk.injEq]; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma finP (u v : ℕ × ℕ) :
    (if (u.1 % 2 = 1 ∧ u.2 % 2 = 0) ∨ (v.1 % 2 = 1 ∧ v.2 % 2 = 0) then -rq bipO u v
      else rq bipO u v + de u v - de v u) = gB 0 u v := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  by_cases h2 : u2 = v2
  · rw [rq_row' bipO h2]; simp only at h2; subst h2
    unfold de hv bipO gB HN VN; simp only
    split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true,
      not_true_eq_false, false_or, or_false] at *) <;> omega
  by_cases h1 : u1 = v1
  · rw [rq_col' bipO h1 h2]; simp only at h1; subst h1
    unfold de vv gB HN VN; simp only
    split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true,
      not_true_eq_false, false_or, or_false] at *) <;> omega
  · rw [rq_diag' bipO h1 h2]
    simp only at h1 h2
    unfold de dd hv vv bipO gB HN VN; simp only
    split_ifs <;> (try simp only [false_and, and_false, and_true, true_and, not_false_eq_true,
      not_true_eq_false, false_or, or_false] at *) <;> omega

theorem batchP : mutateSeq (cp p q) (RQ p q bipO) = gridBs p q 0 := by
  ext i j
  rw [mutateSeq_batch (RQ_skew p q bipO) (cp p q) (flt_nodup _) (cp_nonadj p q) i j]
  have hfin := finP (crd p q i) (crd p q j)
  by_cases h : i ∈ cp p q ∨ j ∈ cp p q
  · rw [if_pos h]
    simp only [cp, mem_flt] at h
    rw [if_pos h] at hfin
    exact hfin
  · rw [if_neg h]
    simp only [cp, mem_flt] at h
    rw [if_neg h] at hfin
    rw [cp, sum_flt]
    simp only [RQ]
    rw [Finset.sum_congr rfl fun k _ => sumP (crd p q i) (crd p q j) (crd p q k)]
    simp only [Finset.sum_sub_distrib, sum_crd_ite]
    have hi := crd_box p q i; have hj := crd_box p q j
    rw [dif_pos ⟨hi.1, hi.2.1, hj.2.2.1, hj.2.2.2⟩, dif_pos ⟨hj.1, hj.2.1, hi.2.2.1, hi.2.2.2⟩]
    simp only [gridBs]
    rw [← hfin]
    ring

/-- **The forward rule quiver is mutation equivalent to the square grid** (P1-PROOF §2). -/
theorem rq_fwd_grid : MutEquiv (RQ p q (fun _ => 1)) (gridBs p q 0) :=
  (fwd_bip p q).trans ⟨cp p q, 1, by rw [batchP]; rfl⟩

end seq

end QuiverMutation.FPSTDec

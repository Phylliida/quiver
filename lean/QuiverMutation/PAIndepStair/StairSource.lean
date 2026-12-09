import QuiverMutation.PAIndepStair.StairCutLaw
import QuiverMutation.PAIndepStair.StairZip
import QuiverMutation.PAIndepStair.StairGrowth

/-!
# Stair26 as a growth source

Agent MIRA2S2. The blank run of Stair26 passes through `settled (Wq i)` for every `i`, where
`Wq i = nextW^[i] [0]` (`blank_law`, `cut_law`, smoothness of canonical words); at that moment exactly
`2 + 2·zc i` beeps have occurred (`zc i` = number of all-zero words among `Wq 0, …, Wq (i-1)`), and at least
`i` steps have passed.

* totality: every battle ends (`battle_terminates`), so `zc` is unbounded and Stair26 never stops beeping;
* domination: after a restart at an all-zero word `Wq ℓ`, the next word is `stair r` with `r ≥ ℓ + 3`, and the
  battle from `stair r` lasts more than `F α (2r)` steps (`stair_battle_long`); during that time the beep
  count stays at `n = 2 + 2·zc (ℓ+1)`, and `n ≤ 2r`.
-/

namespace PAIndepStair

open Turing PAIndep PAIndep.CNF PAIndep.E0

/-- The words of the blank run. -/
def Wq (i : ℕ) : Word := nextW^[i] [0]

theorem Wq_succ (i : ℕ) : Wq (i + 1) = nextW (Wq i) := Function.iterate_succ_apply' nextW i [0]

theorem Wq_add (i j : ℕ) : Wq (i + j) = nextW^[j] (Wq i) := by
  unfold Wq; rw [Nat.add_comm, Function.iterate_add_apply]

theorem canon_Wq (i : ℕ) : Canon (Wq i) := canon_iterate canon_zero i

theorem smooth_of_canon {W : Word} (h : Canon W) : Smooth W := by
  obtain ⟨α, _, hα⟩ := h
  have := (smooth_sz α).1 0
  rw [hα] at this
  exact this.2

/-- Number of all-zero words among `Wq 0, …, Wq (i-1)`. -/
def zc : ℕ → ℕ
  | 0 => 0
  | i + 1 => zc i + (if allZero (Wq i) then 1 else 0)

theorem zc_le : ∀ i, zc i ≤ i
  | 0 => le_rfl
  | i + 1 => by have := zc_le i; simp only [zc]; split_ifs <;> omega

theorem zc_mono {i j : ℕ} (h : i ≤ j) : zc i ≤ zc j := by
  induction j with
  | zero => rw [Nat.le_zero.1 h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := ih (by omega); simp only [zc]; split_ifs <;> omega
    · rw [Nat.le_antisymm h h']

theorem cost_Wq : ∀ i, i + 1 ≤ cost (Wq i)
  | 0 => by simp [Wq]
  | i + 1 => by
    have := cost_Wq i
    rw [Wq_succ, cost_nextW]
    split_ifs <;> omega

theorem marks_mono {a b : ℕ} (h : a ≤ b) (c : Turing.TM0.Cfg ℕ ℕ) : marks a c ≤ marks b c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [marks_add]; omega

theorem length_gsw (W : Word) : (gsw W).length = cost W := by
  induction W with
  | nil => rfl
  | cons w W ih => simp [blk, ih]; omega

theorem length_encR (l : List Gl) : (encR l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons g l ih => simp [ih]; omega

/-- Two finite tapes ending with a `1` that are blank-equal have the same length. -/
theorem len_eq_of_mk_eq {A B : List ℕ} (h : ListBlank.mk (A ++ [1]) = ListBlank.mk (B ++ [1])) :
    A.length = B.length := by
  have key : ∀ {A B : List ℕ}, ListBlank.mk (A ++ [1]) = ListBlank.mk (B ++ [1]) → ¬ A.length < B.length := by
    intro A B h hlt
    have := congrArg (fun L => ListBlank.nth L B.length) h
    simp only [ListBlank.nth_mk] at this
    rw [List.getI_eq_default _ (by simp; omega)] at this
    rw [List.getI_append_right _ _ _ (by omega), Nat.sub_self] at this
    simp at this
  rcases Nat.lt_trichotomy A.length B.length with hlt | heq | hgt
  · exact absurd hlt (key h)
  · exact heq
  · exact absurd hgt (key h.symm)

/-- Settled configurations of words of different cost differ. -/
theorem settled_ne {W W' : Word} (h : cost W ≠ cost W') : settled W ≠ settled W' := by
  intro he
  have hR : ∀ V : Word, (settled V).Tape.right₀ =
      ListBlank.mk ((0 :: 0 :: encR (gsw V).reverse ++ [1]) ++ [1]) := by
    intro V
    simp only [settled, Tape.mk'_right₀, gsw_cons, blk, List.replicate_zero, List.reverse_append,
      List.reverse_singleton, encR_append, encR_cons, encR_nil, Gl.t_U, Gl.v_U]
    simp only [app, bl, ListBlank.append_mk, List.append_nil, List.cons_append, List.append_assoc,
      List.nil_append]
  have := congrArg (fun c : Turing.TM0.Cfg ℕ ℕ => c.Tape.right₀) he
  simp only [hR] at this
  have hl := len_eq_of_mk_eq this
  simp only [List.length_cons, List.length_append, List.length_singleton, length_encR, List.length_reverse,
    length_gsw] at hl
  omega

/-- The blank run reaches every `settled (Wq i)`. -/
theorem reach (i : ℕ) : ∃ T, i ≤ T ∧ run T (Turing.TM0.init []) = settled (Wq i) ∧
    marks T (Turing.TM0.init []) = 2 + 2 * zc i := by
  induction i with
  | zero =>
    obtain ⟨n, hn, hm⟩ := blank_law
    exact ⟨n, Nat.zero_le _, hn, by simpa [zc] using hm⟩
  | succ i ih =>
    obtain ⟨T, hT, hr, hm⟩ := ih
    obtain ⟨n, hn, hm'⟩ := cut_law (Wq i) (smooth_of_canon (canon_Wq i))
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        exfalso
        refine settled_ne (W := Wq i) (W' := nextW (Wq i)) ?_ hn
        rw [cost_nextW]; split_ifs <;> omega
      · exact h0
    refine ⟨T + n, by omega, ?_, ?_⟩
    · rw [run_add, hr, hn, Wq_succ]
    · rw [marks_add, hm, hr, hm', zc]
      split_ifs <;> omega

/-- Infinitely many all-zero words. -/
theorem zc_unbounded (N : ℕ) : ∃ i, N ≤ zc i := by
  induction N with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨k, hk⟩ := battle_terminates (canon_Wq i)
    rw [← Wq_add] at hk
    refine ⟨i + k + 1, ?_⟩
    have := zc_mono (Nat.le_add_right i k)
    simp only [zc, hk, if_true]
    omega

/-- **Stair26 beeps unboundedly often** on the blank tape. -/
theorem marks_unbounded (N : ℕ) : ∃ t, N ≤ marks t (Turing.TM0.init []) := by
  obtain ⟨i, hi⟩ := zc_unbounded N
  obtain ⟨T, -, -, hm⟩ := reach i
  exact ⟨T, by omega⟩

theorem stairStage_total (n : ℕ) : ∃ t, stairStage n t = true := by
  obtain ⟨t, ht⟩ := marks_unbounded (n + 1)
  exact ⟨t, (stairStage_iff n t).2 (le_trans ht (marks_mono (Nat.le_succ t) _))⟩

/-- **Domination**: the `(n+1)`-th beep comes after time `F α n`, for infinitely many `n`. -/
theorem stairStage_dominates (α : E0) (K : ℕ) :
    ∃ n, K ≤ n ∧ ∀ t, t ≤ F α n → stairStage n t = false := by
  obtain ⟨R₀, hR⟩ := stair_battle_long α
  obtain ⟨i, hi⟩ := zc_unbounded (K + R₀)
  obtain ⟨k, hk⟩ := battle_terminates (canon_Wq i)
  rw [← Wq_add] at hk
  set ℓ := i + k with hℓ
  set r := (Wq ℓ).length + 2 with hr
  have hstair : Wq (ℓ + 1) = stair r := by
    rw [Wq_succ]; unfold nextW; rw [if_pos hk]
  have hcost : cost (Wq ℓ) = (Wq ℓ).length := cost_allZero hk
  have hcℓ := cost_Wq ℓ
  have hzi := zc_le i
  have hzℓ := zc_le (ℓ + 1)
  have hmono := zc_mono (show i ≤ ℓ + 1 by omega)
  have hrR : R₀ ≤ r := by omega
  set B := zc (ℓ + 1) with hB
  have hno : ∀ j, j ≤ F α (2 * r) + 1 → zc (ℓ + 1 + j) = B := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have hz : allZero (Wq (ℓ + 1 + j)) = false := by
        rw [Wq_add, hstair]; exact hR r hrR j (by omega)
      rw [← Nat.add_assoc, zc, ih (by omega), hz]
      simp
  refine ⟨2 + 2 * B, by omega, ?_⟩
  intro t ht
  obtain ⟨T, hT, -, hm⟩ := reach (ℓ + 1 + (F α (2 * r) + 1))
  rw [hno _ le_rfl] at hm
  have hF : F α (2 + 2 * B) ≤ F α (2 * r) := F_mono α (by omega)
  have hle : marks (t + 1) (Turing.TM0.init []) ≤ 2 + 2 * B := by
    rw [← hm]; exact marks_mono (by omega) _
  cases hs : stairStage (2 + 2 * B) t
  · rfl
  · have := (stairStage_iff _ t).1 hs
    omega

/-- **Stair26 as a growth source** (`stage n t`: the `(n+1)`-th beep has happened by time `t`). -/
def stairSource : GrowthSource where
  stage := stairStage
  computable := primrec_stairStage.to_comp
  total := stairStage_total
  dominates := stairStage_dominates

end PAIndepStair

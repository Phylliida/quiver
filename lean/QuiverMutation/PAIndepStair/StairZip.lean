import QuiverMutation.PAIndepStair.StairSem
import Mathlib.Computability.Primrec.List

/-!
# Stair26 as a primitive recursive list-zipper simulation

Agent MIRA2S2. A configuration `(q, L, R)` of lists (head = `R.headI`) is mapped to the Mathlib configuration
`C q (ListBlank.mk L) (ListBlank.mk R)`; `zstep` is one step (identity when Stair26 has no transition, exactly
as `tstep`), `toCfg_zstep` is the simulation, and `primrec_zstep`, `primrec_zmark` give primitive recursiveness.
`zit` iterates the step together with the beep counter; `zit_iter` identifies it with `run` and `marks`.
-/

namespace PAIndepStair

open Turing WordProblem

/-- Zipper configurations. -/
abbrev Zc := ℕ × List ℕ × List ℕ

/-- Written symbols, by entry `2q + s`. -/
def tW : List ℕ := [1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1,
  0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0]

/-- Directions (`1` = right), by entry `2q + s`. -/
def tD : List ℕ := [0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0,
  0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]

/-- Next states, by entry `2q + s`. -/
def tQ : List ℕ := [7, 6, 19, 15, 22, 8, 4, 4, 5, 3, 0, 2, 7, 23, 24, 6, 9, 21, 24, 8, 11, 22, 2, 12, 11, 16,
  13, 14, 14, 1, 16, 20, 17, 15, 18, 13, 17, 17, 1, 2, 15, 20, 3, 8, 11, 10, 3, 0, 25, 23, 3, 3]

theorem tb_lists : ∀ q < 26, ∀ s < 2, tb q s =
    (tW.getD (2 * q + s) 0, (if tD.getD (2 * q + s) 0 = 1 then Dir.right else Dir.left),
      tQ.getD (2 * q + s) 0) := by decide

/-- The zipper index of the current entry. -/
def zi (z : Zc) : ℕ := 2 * z.1 + z.2.2.headI

/-- One step of the zipper simulation. -/
def zstep (z : Zc) : Zc :=
  if z.1 < 26 ∧ z.2.2.headI < 2 then
    (if tD.getD (zi z) 0 = 1 then (tQ.getD (zi z) 0, tW.getD (zi z) 0 :: z.2.1, z.2.2.tail)
     else (tQ.getD (zi z) 0, z.2.1.tail, z.2.1.headI :: tW.getD (zi z) 0 :: z.2.2.tail))
  else z

/-- The beep indicator. -/
def zmark (z : Zc) : ℕ := if z.1 = 11 ∧ z.2.2.headI = 0 then 1 else 0

/-- The Mathlib configuration of a zipper. -/
def toCfg (z : Zc) : Turing.TM0.Cfg ℕ ℕ := C z.1 (ListBlank.mk z.2.1) (ListBlank.mk z.2.2)

theorem mk_eq_cons (R : List ℕ) : ListBlank.mk R = (ListBlank.mk R.tail).cons R.headI := by
  cases R with
  | nil => exact bl_cons.symm
  | cons a R => rw [ListBlank.cons_mk]; rfl

theorem step_toCfg (z : Zc) (h : z.1 < 26 ∧ z.2.2.headI < 2) :
    stairTM.step (toCfg z) = some (toCfg (zstep z)) := by
  rcases z with ⟨q, L, R⟩
  have hst := step_C q (ListBlank.mk L) R.headI (ListBlank.mk R.tail) h.1 h.2
  rw [← mk_eq_cons] at hst
  simp only [toCfg] at hst ⊢
  rw [hst]
  simp only [zstep, if_pos h, nxt, tb_lists q h.1 R.headI h.2, zi]
  split_ifs with hd
  · simp [ListBlank.cons_mk]
  · simp [ListBlank.cons_mk, ListBlank.head_mk, ListBlank.tail_mk]

theorem toCfg_zstep (z : Zc) : toCfg (zstep z) = tstep (toCfg z) := by
  by_cases h : z.1 < 26 ∧ z.2.2.headI < 2
  · rw [tstep, step_toCfg z h, Option.getD_some]
  · rcases z with ⟨q, L, R⟩
    have hnone : stairTM.step (toCfg (q, L, R)) = none := by
      simp only [toCfg, StdTM.step, ListBlank.head_mk, Option.map_eq_none_iff]
      show stdδ 26 2 stairStd q R.headI = none
      unfold stdδ
      rw [if_neg h]
    simp only [zstep, if_neg h, tstep, hnone, Option.getD_none]

/-- Zippers with a valid state and binary cells. -/
def Good (z : Zc) : Prop := z.1 < 26 ∧ (∀ x ∈ z.2.1, x < 2) ∧ (∀ x ∈ z.2.2, x < 2)

theorem headI_lt {l : List ℕ} (h : ∀ x ∈ l, x < 2) : l.headI < 2 := by
  cases l with
  | nil => simp
  | cons a l => exact h a (by simp)

theorem tail_good {l : List ℕ} (h : ∀ x ∈ l, x < 2) : ∀ x ∈ l.tail, x < 2 :=
  fun x hx => h x (List.mem_of_mem_tail hx)

theorem getD_lt {l : List ℕ} {b : ℕ} (hall : ∀ x ∈ l, x < b) (hb : 0 < b) (i : ℕ) : l.getD i 0 < b := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simpa using hb
  | some x => exact hall x (List.mem_of_getElem? h)

theorem tW_lt (i : ℕ) : tW.getD i 0 < 2 := getD_lt (by decide) (by decide) i

theorem tQ_lt (i : ℕ) : tQ.getD i 0 < 26 := getD_lt (by decide) (by decide) i

theorem good_zstep {z : Zc} (h : Good z) : Good (zstep z) := by
  rcases z with ⟨q, L, R⟩
  obtain ⟨hq, hL, hR⟩ := h
  have hc : q < 26 ∧ R.headI < 2 := ⟨hq, headI_lt hR⟩
  simp only [zstep, if_pos hc]
  split_ifs
  · refine ⟨tQ_lt _, ?_, tail_good hR⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact tW_lt _
    · exact hL x hx
  · refine ⟨tQ_lt _, tail_good hL, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact headI_lt hL
    rcases List.mem_cons.1 hx with rfl | hx
    · exact tW_lt _
    · exact tail_good hR x hx

theorem markAt_toCfg (z : Zc) : markAt (toCfg z) = zmark z := by
  rcases z with ⟨q, L, R⟩
  simp [markAt, zmark, toCfg, ListBlank.head_mk]

/-- Step and beep counter together. -/
def zit (p : Zc × ℕ) : Zc × ℕ := (zstep p.1, p.2 + zmark p.1)

theorem zit_iter (n : ℕ) : ∀ (z : Zc) (k : ℕ),
    zit^[n] (z, k) = (zstep^[n] z, k + marks n (toCfg z)) ∧ toCfg (zstep^[n] z) = run n (toCfg z) := by
  induction n with
  | zero => intro z k; simp [marks, run]
  | succ n ih =>
    intro z k
    obtain ⟨h1, h2⟩ := ih (zstep z) (k + zmark z)
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      show zit^[n] (zstep z, k + zmark z) = _
      rw [h1, marks, markAt_toCfg, toCfg_zstep, Nat.add_assoc]
    · rw [Function.iterate_succ_apply, h2, toCfg_zstep, run_succ]

/-! ### Primitive recursiveness -/

theorem primrec_zi : Primrec zi :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
    (Primrec.list_headI.comp (Primrec.snd.comp Primrec.snd))

theorem primrec_zstep : Primrec zstep := by
  have hq : Primrec fun z : Zc => z.1 := Primrec.fst
  have hL : Primrec fun z : Zc => z.2.1 := Primrec.fst.comp Primrec.snd
  have hR : Primrec fun z : Zc => z.2.2 := Primrec.snd.comp Primrec.snd
  have hs : Primrec fun z : Zc => z.2.2.headI := Primrec.list_headI.comp hR
  have hget : ∀ l : List ℕ, Primrec fun z : Zc => l.getD (zi z) 0 :=
    fun l => (Primrec.list_getD 0).comp (Primrec.const l) primrec_zi
  have hc : PrimrecPred fun z : Zc => z.1 < 26 ∧ z.2.2.headI < 2 :=
    (Primrec.nat_lt.comp hq (Primrec.const 26)).and (Primrec.nat_lt.comp hs (Primrec.const 2))
  have hd : PrimrecPred fun z : Zc => tD.getD (zi z) 0 = 1 :=
    Primrec.eq.comp (hget tD) (Primrec.const 1)
  have hright : Primrec fun z : Zc => (tQ.getD (zi z) 0, tW.getD (zi z) 0 :: z.2.1, z.2.2.tail) :=
    (hget tQ).pair ((Primrec.list_cons.comp (hget tW) hL).pair (Primrec.list_tail.comp hR))
  have hleft : Primrec fun z : Zc =>
      (tQ.getD (zi z) 0, z.2.1.tail, z.2.1.headI :: tW.getD (zi z) 0 :: z.2.2.tail) :=
    (hget tQ).pair ((Primrec.list_tail.comp hL).pair (Primrec.list_cons.comp (Primrec.list_headI.comp hL)
      (Primrec.list_cons.comp (hget tW) (Primrec.list_tail.comp hR))))
  exact Primrec.ite hc (Primrec.ite hd hright hleft) Primrec.id

theorem primrec_zmark : Primrec zmark := by
  have hc : PrimrecPred fun z : Zc => z.1 = 11 ∧ z.2.2.headI = 0 :=
    (Primrec.eq.comp Primrec.fst (Primrec.const 11)).and
      (Primrec.eq.comp (Primrec.list_headI.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0))
  exact Primrec.ite hc (Primrec.const 1) (Primrec.const 0)

theorem primrec_zit : Primrec zit :=
  (primrec_zstep.comp Primrec.fst).pair (Primrec.nat_add.comp Primrec.snd (primrec_zmark.comp Primrec.fst))

/-- The blank start as a zipper. -/
def zinit : Zc := (0, [], [])

theorem toCfg_zinit : toCfg zinit = Turing.TM0.init [] := rfl

theorem good_zinit : Good zinit := ⟨by decide, by simp [zinit], by simp [zinit]⟩

/-- **Stair26 never halts on the blank tape**: `run` is the genuine `stairTM.step` sequence. -/
theorem step_run (t : ℕ) :
    stairTM.step (run t (Turing.TM0.init [])) = some (run (t + 1) (Turing.TM0.init [])) := by
  have hg : ∀ t, Good (zstep^[t] zinit) := by
    intro t
    induction t with
    | zero => exact good_zinit
    | succ t ih => rw [Function.iterate_succ_apply']; exact good_zstep ih
  rw [← toCfg_zinit, ← (zit_iter t zinit 0).2, ← (zit_iter (t + 1) zinit 0).2,
    step_toCfg _ ⟨(hg t).1, headI_lt (hg t).2.2⟩, Function.iterate_succ_apply']

/-- **The stage predicate**: the `(n+1)`-th beep has happened among the transitions at times `0, …, t`. -/
def stairStage (n t : ℕ) : Bool := decide (n + 1 ≤ (zit^[t + 1] (zinit, 0)).2)

theorem primrec_stairStage : Primrec₂ stairStage := by
  have hit : Primrec fun p : ℕ × ℕ => zit^[p.2 + 1] (zinit, 0) :=
    Primrec.nat_iterate (Primrec.succ.comp Primrec.snd) (Primrec.const (zinit, 0))
      (primrec_zit.comp Primrec.snd)
  exact (Primrec.nat_le.decide.comp (Primrec.succ.comp Primrec.fst) (Primrec.snd.comp hit)).of_eq
    fun p => rfl

theorem stairStage_iff (n t : ℕ) :
    stairStage n t = true ↔ n + 1 ≤ marks (t + 1) (Turing.TM0.init []) := by
  rw [stairStage, (zit_iter (t + 1) zinit 0).1, toCfg_zinit]
  simp

end PAIndepStair

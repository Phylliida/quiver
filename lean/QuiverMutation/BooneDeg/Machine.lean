import QuiverMutation.WordProblem.Universal
import QuiverMutation.WordProblem.Simulate

/-!
# BOONEDEG, part B1: the universal modular machine and its input family

`docs/formalization-survey/boonedeg/BLUEPRINT.md`, §2 (B).

* `W e n`: the c.e. set with index `e` (Mathlib codes, the convention of `CEFam/Sigma3.lean`).
* `mEnc n e`: the number whose binary digits, least significant first, are `1^e 0 1^(n+1)`.
* `V`: a `ToPartrec.Code` (chosen via `Turing.ToPartrec.Code.exists_code`) that on input `mEnc n e` halts iff
  `W e n`; `T := Exec.tableOf V` (an explicit TM0 table), `U := simMachine T` (a modular machine).
* `halting_iff`: `U` reaches `(0, 0)` from `Y n e = (stD 0, tapeVal (input (mEnc n e)))` iff `W e n`.
* `input_mEnc`: the input tape is `d₀ :: 1^(n+1) 0 1^e` (most significant first), so it is obtained from
  `[d₀]` by inserting bits right after `d₀` (`tapeVal_ins`: an affine map of the tape value).
* `runU`: the step-counted run of `U`, `halting_iff_run`, `run_zero_unique`.
-/

namespace BooneDeg

open WordProblem

/-! ### The c.e. sets -/

/-- The c.e. set with index `e`: `n ∈ W_e` iff the `e`-th code halts on `n`. -/
def W (e n : ℕ) : Prop := ((Denumerable.ofNat Nat.Partrec.Code e).eval n).Dom

/-! ### The input numbers -/

/-- `mEnc n e` has binary digits (least significant first) `1^e 0 1^(n+1)`. -/
def mEnc (n e : ℕ) : ℕ := (Nat.bit true)^[e] (Nat.bit false ((Nat.bit true)^[n + 1] 0))

theorem bits_bit_true (x : ℕ) : (Nat.bit true x).bits = true :: x.bits :=
  Nat.bits_append_bit x true (fun _ => rfl)

theorem bits_iter_true (k x : ℕ) : ((Nat.bit true)^[k] x).bits = List.replicate k true ++ x.bits := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', bits_bit_true, ih, List.replicate_succ, List.cons_append]

theorem iter_true_pos (k : ℕ) : 0 < (Nat.bit true)^[k + 1] 0 := by
  rw [Function.iterate_succ_apply']
  simp [Nat.bit]

theorem bits_mEnc (n e : ℕ) :
    (mEnc n e).bits = List.replicate e true ++ false :: List.replicate (n + 1) true := by
  rw [mEnc, bits_iter_true, Nat.bits_append_bit _ false (fun h => absurd h (iter_true_pos n).ne'),
    bits_iter_true]
  simp

theorem replicate_true_append_false {e e' : ℕ} {X Y : List Bool}
    (h : List.replicate e true ++ false :: X = List.replicate e' true ++ false :: Y) : e = e' ∧ X = Y := by
  induction e generalizing e' with
  | zero =>
    cases e' with
    | zero => simpa using h
    | succ e' => simp [List.replicate_succ] at h
  | succ e ih =>
    cases e' with
    | zero => simp [List.replicate_succ] at h
    | succ e' =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by omega, h2⟩

theorem mEnc_inj {n e n' e' : ℕ} (h : mEnc n e = mEnc n' e') : n = n' ∧ e = e' := by
  have hb := congrArg Nat.bits h
  rw [bits_mEnc, bits_mEnc] at hb
  obtain ⟨he, hX⟩ := replicate_true_append_false hb
  have hl := congrArg List.length hX
  simp only [List.length_replicate] at hl
  exact ⟨by omega, he⟩

theorem primrec_bit_true : Primrec (Nat.bit true) := by
  refine (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
    (Primrec.const 1)).of_eq fun x => ?_
  simp [Nat.bit]

theorem primrec_mEnc : Primrec₂ mEnc := by
  have hb : Primrec (Nat.bit false) := by
    refine (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun x => ?_
    simp [Nat.bit]
  have hin : Primrec fun n : ℕ => (Nat.bit true)^[n + 1] 0 :=
    Primrec.nat_iterate Primrec.succ (Primrec.const 0) (primrec_bit_true.comp Primrec.snd).to₂
  exact Primrec.nat_iterate Primrec.snd (hb.comp (hin.comp Primrec.fst))
    (primrec_bit_true.comp Primrec.snd).to₂

/-! ### The partial recursive function run by the machine -/

/-- On `m = mEnc n e`: run code `e` on `n` (found by an unbounded search for `⟨n, e⟩`). -/
noncomputable def fV : ℕ →. ℕ := fun m =>
  (Nat.rfind fun k => Part.some (decide (mEnc k.unpair.1 k.unpair.2 = m))).bind fun k =>
    (Denumerable.ofNat Nat.Partrec.Code k.unpair.2).eval k.unpair.1

theorem fV_partrec : Partrec fV := by
  have hp : Primrec₂ fun (m k : ℕ) => decide (mEnc k.unpair.1 k.unpair.2 = m) :=
    Primrec.eq.decide.comp (primrec_mEnc.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))) Primrec.fst
  have hr : Partrec fun m => Nat.rfind fun k => Part.some (decide (mEnc k.unpair.1 k.unpair.2 = m)) :=
    Partrec.rfind hp.to_comp.partrec₂
  refine hr.bind ?_
  exact Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat _).comp (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
    (Computable.fst.comp (Computable.unpair.comp Computable.snd))

theorem fV_dom (n e : ℕ) : (fV (mEnc n e)).Dom ↔ W e n := by
  have hspec : ∀ k ∈ Nat.rfind (fun k => Part.some (decide (mEnc k.unpair.1 k.unpair.2 = mEnc n e))),
      k.unpair = (n, e) := by
    intro k hk
    have := Nat.rfind_spec hk
    simp only [Part.mem_some_iff] at this
    obtain ⟨h1, h2⟩ := mEnc_inj (of_decide_eq_true this.symm)
    exact Prod.ext h1 h2
  have hdom : (Nat.rfind fun k => Part.some (decide (mEnc k.unpair.1 k.unpair.2 = mEnc n e))).Dom :=
    Nat.rfind_dom'.2 ⟨Nat.pair n e, by simp, fun _ => trivial⟩
  obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 hdom
  rw [fV, Part.eq_some_iff.2 hk, Part.bind_some, hspec k hk]
  rfl

/-- The `ToPartrec` program. -/
noncomputable def V : Turing.ToPartrec.Code :=
  Classical.choose (Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 fV_partrec))

theorem V_eval (m : ℕ) : V.eval [m] = pure <$> fV m :=
  Classical.choose_spec (Turing.ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 fV_partrec))
    ⟨[m], rfl⟩

/-- The explicit TM0 table of `V`. -/
noncomputable def T : UnivTable := Exec.tableOf V

/-- The modular machine simulating `T`. -/
noncomputable def U : ModMachine := simMachine T

/-- The start configuration on input `mEnc n e`. -/
noncomputable def Y (n e : ℕ) : ℤ × ℤ := ((stD T 0 : ℕ), (tapeVal T (T.input (mEnc n e)) : ℕ))

theorem halting_iff (n e : ℕ) : Y n e ∈ U.Halting ↔ W e n := by
  rw [Y, U, sim_halts_iff T _ (input_lt T _), T, ← Exec.tableOf_spec, V_eval, ← fV_dom]
  simp [Part.map_Dom]

/-! ### The input tape -/

theorem input_mEnc (n e : ℕ) : T.input (mEnc n e) =
    T.d₀ :: (List.replicate (n + 1) T.dBit1 ++ T.dBit0 :: List.replicate e T.dBit1) := by
  rw [UnivTable.input, bits_mEnc]
  simp [List.map_replicate, List.reverse_replicate]

/-- Inserting a symbol right after the first cell is affine in the tape value. -/
theorem tapeVal_ins (a s : ℕ) (L : List ℕ) :
    tapeVal T (a :: s :: L) = a + 1 + M T * (s + 1) + M T ^ 2 * tapeVal T L := by
  simp only [tapeVal_cons]; ring

theorem tapeVal_one (a : ℕ) (L : List ℕ) : tapeVal T (a :: L) = a + 1 + M T * tapeVal T L := by
  simp only [tapeVal_cons]

/-! ### Step-counted runs -/

/-- `runU t p`: the configuration after exactly `t` steps (if the machine does not stop before). -/
noncomputable def runU : ℕ → ℤ × ℤ → Option (ℤ × ℤ)
  | 0, p => some p
  | t + 1, p => (U.step p).bind (runU t)

theorem runU_succ' (t : ℕ) (p : ℤ × ℤ) : runU (t + 1) p = (runU t p).bind U.step := by
  induction t generalizing p with
  | zero => simp [runU]
  | succ t ih =>
    rw [runU, runU]
    cases h : U.step p with
    | none => simp
    | some q => simp [ih q]

theorem halting_iff_run (p : ℤ × ℤ) : p ∈ U.Halting ↔ ∃ t, runU t p = some (0, 0) := by
  constructor
  · intro h
    change StateTransition.Reaches U.step p (0, 0) at h
    have key : ∀ q, StateTransition.Reaches U.step p q → ∃ t, runU t p = some q := by
      intro q hq
      induction hq with
      | refl => exact ⟨0, rfl⟩
      | tail _ hbc ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨t + 1, by rw [runU_succ', ht]; exact hbc⟩
    exact key _ h
  · rintro ⟨t, ht⟩
    change StateTransition.Reaches U.step p (0, 0)
    induction t generalizing p with
    | zero => cases ht; exact Relation.ReflTransGen.refl
    | succ t ih =>
      rw [runU] at ht
      cases h : U.step p with
      | none => rw [h] at ht; cases ht
      | some q =>
        rw [h, Option.bind_some] at ht
        exact Relation.ReflTransGen.head h (ih q ht)

theorem runU_none_of_zero {t : ℕ} {p : ℤ × ℤ} (h : runU t p = some (0, 0)) (t' : ℕ) (ht : t < t') :
    runU t' p = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt ht
  induction k with
  | zero => rw [runU_succ', h]; exact U.step_zero
  | succ k ih => rw [show t + (k + 1) + 1 = t + k + 1 + 1 by omega, runU_succ', ih (by omega)]; rfl

/-- The halting time is unique. -/
theorem run_zero_unique {t t' : ℕ} {p : ℤ × ℤ} (h : runU t p = some (0, 0)) (h' : runU t' p = some (0, 0)) :
    t = t' := by
  rcases lt_trichotomy t t' with hlt | heq | hgt
  · rw [runU_none_of_zero h t' hlt] at h'; cases h'
  · exact heq
  · rw [runU_none_of_zero h' t hgt] at h; cases h

end BooneDeg

import Mathlib
import QuiverMutation.WordProblem.Defs

/-!
# The universal table (Mathlib's compiler chain)

Milestone N1 of `docs/tang-undecidability/BLUEPRINT-N.md`, §2.1.

Chain: the universal partial recursive function `U m = (ofNat Code m.unpair.1).eval m.unpair.2`;
one fixed `ToPartrec.Code` program `univCode` computing it; `PartrecToTM2.tr` (TM2); `TM2to1.tr`
(TM1); `TM1to0.tr` (TM0); `TM0.Machine.map` onto symbols `ℕ` and states `ℕ` (blank ↦ 0, start ↦ 0).
Exports: `univTable : UnivTable` and `univTable_spec`.

## Noncomputable data (for the later explicit-table project)

Everything downstream of `univTable` (`simMachine`, `presRels`, words) is a computable function of
a `UnivTable`. The only noncomputable ingredients are here:
* `univCode` — `Classical.choose` of `ToPartrec.Code.exists_code` (an existence proof, no program
  is extracted). Consequently the `Inhabited UΛ` instance (start label `trNormal univCode halt`)
  and everything built from `univCode` are noncomputable.
* `U` — marked noncomputable for convenience (`Nat.Partrec.Code.eval` is a `Part`-valued function;
  `U` is used only in proofs).
* `M₁ = TM2to1.tr M₂`, `M₀ = TM1to0.tr M₁` — they take the `Inhabited UΛ` instance (start label
  built from `univCode`). (`M₂ = PartrecToTM2.tr` itself is computable.)
* `S₁ = TM2to1.trSupp …`, `S₀ = TM1to0.trStmts …` — finite supports computed with classical
  decidability (the state types contain function-valued statements, no `DecidableEq`).
* `eΓ = Fintype.equivFin Γ₁` — `Fintype.equivFin` is noncomputable (`Trunc.out`); hence
  `encΓ`, `decΓ`, `f₁`, `f₂`.
* `eS = S₀.equivFin`, `encS`, `decS` — classical membership `q ∈ S₀` and `Finset.equivFin`.
* `δℕ = M₀.map f₁ f₂ encS decS` and hence `univTable`.

Replacing `univTable` by an explicit literal table with a proof of `univTable_spec` makes the whole
pipeline executable (see §2.12 of the blueprint).
-/

open Turing PartrecToTM2

deriving instance Fintype for Turing.PartrecToTM2.K'

namespace WordProblem

namespace Universal

/-! ### The universal function and one fixed program -/

/-- The universal partial recursive function. -/
noncomputable def U : ℕ →. ℕ :=
  fun m => (Denumerable.ofNat Nat.Partrec.Code m.unpair.1).eval m.unpair.2

theorem U_partrec : Partrec U := by
  unfold U
  exact Nat.Partrec.Code.eval_part.comp
    ((Computable.ofNat _).comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp Computable.unpair)

theorem U_pair_dom (c : Nat.Partrec.Code) (n : ℕ) :
    (U (Nat.pair (Encodable.encode c) n)).Dom ↔ (c.eval n).Dom := by
  simp [U, Nat.unpair_pair, Denumerable.ofNat_encode]

theorem exists_univ : ∃ c : ToPartrec.Code, ∀ v : List.Vector ℕ 1, c.eval v.1 = pure <$> U v.head :=
  ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 U_partrec)

/-- One fixed `ToPartrec.Code` program computing `U`. -/
noncomputable def univCode : ToPartrec.Code := Classical.choose exists_univ

theorem univCode_eval (m : ℕ) : univCode.eval [m] = pure <$> U m := by
  have := Classical.choose_spec exists_univ ⟨[m], rfl⟩
  simpa using this

/-! ### TM2 -/

/-- Type synonym for the TM2 labels, with start label `trNormal univCode halt` (avoids the
`Inhabited Λ'` diamond). -/
def UΛ : Type := PartrecToTM2.Λ'

noncomputable instance : Inhabited UΛ := ⟨trNormal univCode Cont'.halt⟩

/-- The TM2 machine. -/
def M₂ : UΛ → TM2.Stmt (fun _ : K' => Γ') UΛ (Option Γ') := PartrecToTM2.tr

theorem M₂_supports : TM2.Supports M₂ (codeSupp univCode Cont'.halt) :=
  PartrecToTM2.tr_supports _ _

theorem init_eq (m : ℕ) :
    (TM2.init K'.main (trList [m]) : TM2.Cfg (fun _ : K' => Γ') UΛ (Option Γ')) =
      PartrecToTM2.init univCode [m] := by
  simp only [TM2.init, PartrecToTM2.init]
  congr 1
  funext k; cases k <;> rfl

theorem tm2_dom (m : ℕ) : (TM2.eval M₂ K'.main (trList [m])).Dom ↔ (U m).Dom := by
  unfold TM2.eval
  rw [Part.map_Dom, init_eq]
  have := PartrecToTM2.tr_eval univCode [m]
  change (StateTransition.eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init univCode [m])).Dom ↔ _
  rw [this, univCode_eval]
  simp

/-! ### TM1 and TM0 -/

/-- The TM1 alphabet. -/
abbrev Γ₁ := TM2to1.Γ' K' (fun _ : K' => Γ')
/-- The TM1 labels. -/
abbrev Λ₁ := TM2to1.Λ' K' (fun _ : K' => Γ') UΛ (Option Γ')

/-- The TM1 machine. -/
noncomputable def M₁ : Λ₁ → TM1.Stmt Γ₁ Λ₁ (Option Γ') := TM2to1.tr M₂

theorem tm1_dom (m : ℕ) :
    (TM1.eval M₁ (TM2to1.trInit K'.main (trList [m]))).Dom ↔ (U m).Dom :=
  (TM2to1.tr_eval_dom M₂ K'.main (trList [m])).trans (tm2_dom m)

/-- The TM1 support. -/
noncomputable def S₁ : Finset Λ₁ := TM2to1.trSupp M₂ (codeSupp univCode Cont'.halt)

theorem M₁_supports : TM1.Supports M₁ S₁ := TM2to1.tr_supports M₂ M₂_supports

/-- The TM0 labels. -/
abbrev Λ₀ := TM1to0.Λ' M₁

/-- The TM0 machine. -/
noncomputable def M₀ : TM0.Machine Γ₁ Λ₀ := TM1to0.tr M₁

/-- The TM0 support. -/
noncomputable def S₀ : Finset Λ₀ := TM1to0.trStmts M₁ S₁

theorem M₀_supports : TM0.Supports M₀ ↑S₀ := TM1to0.tr_supports M₁ M₁_supports

theorem tm0_dom (m : ℕ) :
    (TM0.eval M₀ (TM2to1.trInit K'.main (trList [m]))).Dom ↔ (U m).Dom := by
  rw [M₀, TM1to0.tr_eval]
  exact tm1_dom m

/-! ### The input tape -/

/-- The `Γ₁` symbol `(b, main ↦ some a)` used on the input tape. -/
def inSym (b : Bool) (a : Γ') : Γ₁ := (b, Function.update (fun _ => none) K'.main (some a))

theorem trInit_eq (m : ℕ) : TM2to1.trInit K'.main (trList [m]) =
    inSym true Γ'.cons :: (trNat m).reverse.map (inSym false) := by
  simp only [TM2to1.trInit, trList, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons, List.headI_cons,
    List.tail_cons, List.map_reverse]
  rfl

theorem trNat_eq_bits (n : ℕ) : trNat n = n.bits.map (fun b => cond b Γ'.bit1 Γ'.bit0) := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.map_cons, ← ih]
    simp only [trNat, ← Num.ofNat'_eq, Num.ofNat'_bit]
    cases b
    · have hn : n ≠ 0 := by intro h; simp_all
      rcases h : Num.ofNat' n with _ | p
      · rw [Num.ofNat'_eq] at h
        have h0 : ((n : Num) : ℕ) = ((0 : Num) : ℕ) := congrArg _ h
        simp at h0; exact absurd h0 hn
      · rfl
    · rcases Num.ofNat' n with _ | p <;> rfl

/-! ### Transport of the alphabet to `ℕ` -/

/-- An enumeration of the TM1 alphabet. -/
noncomputable def eΓ : Γ₁ ≃ Fin (Fintype.card Γ₁) := Fintype.equivFin Γ₁

theorem card_pos : 0 < Fintype.card Γ₁ := Fintype.card_pos

/-- Encoding of symbols (blank ↦ 0). -/
noncomputable def encΓ (x : Γ₁) : ℕ := Equiv.swap ((eΓ default : ℕ)) 0 (eΓ x : ℕ)

/-- Decoding of symbols. -/
noncomputable def decΓ (n : ℕ) : Γ₁ :=
  if h : Equiv.swap ((eΓ default : ℕ)) 0 n < Fintype.card Γ₁ then eΓ.symm ⟨_, h⟩ else default

theorem decΓ_encΓ (x : Γ₁) : decΓ (encΓ x) = x := by
  simp [decΓ, encΓ]

theorem encΓ_lt (x : Γ₁) : encΓ x < Fintype.card Γ₁ := by
  unfold encΓ
  rcases (eΓ x) with ⟨i, hi⟩
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all [card_pos]

/-- `encΓ` as a pointed map. -/
noncomputable def f₁ : PointedMap Γ₁ ℕ := ⟨encΓ, by simp [encΓ]⟩
/-- `decΓ` as a pointed map. -/
noncomputable def f₂ : PointedMap ℕ Γ₁ := ⟨decΓ, by simp [decΓ]⟩

/-! ### Transport of the (supported) states to `ℕ` -/

/-- An enumeration of the support `S₀`. -/
noncomputable def eS : ↥S₀ ≃ Fin S₀.card := S₀.equivFin

/-- The index of the start state. -/
noncomputable def i₀ : Fin S₀.card := eS ⟨default, M₀_supports.1⟩

theorem S₀_card_pos : 0 < S₀.card := Finset.card_pos.2 ⟨default, M₀_supports.1⟩

open Classical in
/-- Encoding of states (start ↦ 0; states outside `S₀` ↦ 0). -/
noncomputable def encS (q : Λ₀) : ℕ :=
  if h : q ∈ S₀ then Equiv.swap (i₀ : ℕ) 0 (eS ⟨q, h⟩ : ℕ) else 0

/-- Decoding of states. -/
noncomputable def decS (n : ℕ) : Λ₀ :=
  if h : Equiv.swap (i₀ : ℕ) 0 n < S₀.card then (eS.symm ⟨_, h⟩).1 else default

theorem encS_default : encS default = 0 := by
  rw [encS, dif_pos (Finset.mem_coe.1 M₀_supports.1)]
  show Equiv.swap (i₀ : ℕ) 0 (i₀ : ℕ) = 0
  exact Equiv.swap_apply_left _ _

theorem decS_encS {q : Λ₀} (hq : q ∈ S₀) : decS (encS q) = q := by
  rw [encS, dif_pos hq, decS, Equiv.swap_apply_self, dif_pos (eS ⟨q, hq⟩).2]
  simp

theorem encS_lt (q : Λ₀) : encS q < S₀.card := by
  unfold encS
  split_ifs with hq
  · rcases (eS ⟨q, hq⟩) with ⟨i, hi⟩
    have h0 := (i₀).2
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  · exact S₀_card_pos

/-- `encS` as a pointed map. -/
noncomputable def g₁ : PointedMap Λ₀ ℕ := ⟨encS, encS_default⟩

-- Prevent the unifier from unfolding the encodings (which would try to evaluate the enumeration
-- of the huge alphabet / support).
attribute [irreducible] encΓ decΓ encS decS

/-! ### The TM0 machine over `ℕ` -/

/-- The TM0 machine over symbols `ℕ` and states `ℕ`. -/
noncomputable def δℕ : TM0.Machine ℕ ℕ := TM0.Machine.map M₀ f₁ f₂ g₁ decS

theorem map_respects :
    StateTransition.Respects (TM0.step M₀) (TM0.step δℕ)
      (fun a b => a.q ∈ (S₀ : Set Λ₀) ∧ TM0.Cfg.map f₁ g₁ a = b) := by
  have h1 : Function.RightInverse f₁ f₂ := decΓ_encΓ
  have h2 : ∀ q ∈ (S₀ : Set Λ₀), decS (g₁ q) = q := fun _ hq => decS_encS hq
  exact TM0.Machine.map_respects M₀ f₁ f₂ g₁ decS M₀_supports h1 h2

theorem map_init_rel (l : List Γ₁) :
    (TM0.init l : TM0.Cfg Γ₁ Λ₀).q ∈ (S₀ : Set Λ₀) ∧
      TM0.Cfg.map f₁ g₁ (TM0.init l : TM0.Cfg Γ₁ Λ₀) = TM0.init (l.map f₁) :=
  ⟨M₀_supports.1, TM0.map_init f₁ g₁ l⟩

theorem map_dom (l : List Γ₁) :
    (StateTransition.eval (TM0.step δℕ) (TM0.init (l.map f₁))).Dom ↔
      (StateTransition.eval (TM0.step M₀) (TM0.init l)).Dom :=
  StateTransition.tr_eval_dom map_respects (map_init_rel l)

theorem δℕ_bound (q s q' : ℕ) (st : TM0.Stmt ℕ) (h : δℕ q s = some (q', st)) :
    q' < S₀.card ∧ ∀ s', st = TM0.Stmt.write s' → s' < Fintype.card Γ₁ := by
  simp only [δℕ, TM0.Machine.map, Option.map_eq_some_iff] at h
  obtain ⟨⟨q₀, st₀⟩, -, he⟩ := h
  simp only [Prod.map, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨encS_lt q₀, fun s' hs' => ?_⟩
  cases st₀ with
  | move d => simp [TM0.Stmt.map] at hs'
  | write a =>
    simp only [TM0.Stmt.map, TM0.Stmt.write.injEq] at hs'
    rw [← hs']
    exact encΓ_lt a

/-! ### The universal table -/

/-- **The universal table.** -/
noncomputable def table : UnivTable where
  nQ := S₀.card
  nS := Fintype.card Γ₁
  δ := δℕ
  d₀ := encΓ (inSym true Γ'.cons)
  dBit0 := encΓ (inSym false Γ'.bit0)
  dBit1 := encΓ (inSym false Γ'.bit1)
  nQ_pos := S₀_card_pos
  nS_pos := card_pos
  δ_bound := δℕ_bound
  d₀_lt := encΓ_lt _
  dBit0_lt := encΓ_lt _
  dBit1_lt := encΓ_lt _

theorem input_eq (m : ℕ) : (TM2to1.trInit K'.main (trList [m])).map f₁ = table.input m := by
  simp only [trInit_eq, trNat_eq_bits, List.map_cons, List.map_reverse, List.map_map]
  refine List.cons_eq_cons.2 ⟨rfl, ?_⟩
  congr 1
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

end Universal

open Universal in
/-- **The universal table** (N1 export). -/
noncomputable def univTable : UnivTable := Universal.table

/-- **N1 main theorem**: `c` halts on `n` iff the universal table halts on the input tape of
`⟨c, n⟩`. -/
theorem univTable_spec (c : Nat.Partrec.Code) (n : ℕ) :
    (c.eval n).Dom ↔ univTable.Halts (univTable.input (Nat.pair (Encodable.encode c) n)) := by
  rw [← Universal.U_pair_dom, ← Universal.tm0_dom]
  show _ ↔ (StateTransition.eval (TM0.step Universal.δℕ)
    (TM0.init (Universal.table.input (Nat.pair (Encodable.encode c) n)))).Dom
  rw [← Universal.input_eq, Universal.map_dom, TM0.eval, Part.map_Dom]

end WordProblem

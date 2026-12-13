import Mathlib.Computability.Halting
import QuiverMutation.Ren.UniversalGroup.Computability.Enumerable

/-!
# Σ⁰₃ and a Σ⁰₃-hard family of c.e. sets (recursiveness)

`docs/mutation-equivalence/COMPUTABLE-FAMILIES.md`, §3, last paragraph (input to Consequences 2–3).

* `Sigma3 p`: `p x ↔ ∃ a, ∀ b, ∃ c, R (x, a, b, c)` with `R` primitive recursive (Kleene normal form).
* For a Σ⁰₃ predicate `P e ↔ ∃ a ∀ b ∃ c R(e,a,b,c)` we build c.e. sets `A_e` (uniformly in `e`,
  `Aset_re`) with **`A_e` recursive iff `P e`** (`Aset_computable_iff`). This proves the Σ⁰₃-hardness
  of `REC = {e : W_e recursive}` without the detour through cofiniteness (no movable markers):
  `ℓ(e,j,s)` is the longest initial segment of `b` verified with witnesses `< s` for some `a ≤ j`
  (capped at `s`); column `j` of `A_e` is `{x : ∃ s, x < ℓ(e,j,s)}`, filled completely if `j ∈ K`.
  If some `a` succeeds, all columns `j ≥ a` are full and the finitely many others are full or finite
  initial segments; otherwise every column not in `K` is a finite initial segment, so
  `j ∉ K ↔ ∃ x, ⟨j,x⟩ ∉ A_e` and a decision procedure for `A_e` would decide `K`.
-/

namespace CEFam

open Nat.Partrec Encodable

/-- **Σ⁰₃** (Kleene normal form, primitive recursive matrix). -/
def Sigma3 {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  ∃ R : α × ℕ × ℕ × ℕ → Prop, PrimrecPred R ∧ ∀ x, p x ↔ ∃ a, ∀ b, ∃ c, R (x, a, b, c)

/-- **Σ⁰₃-completeness** under many-one reductions. -/
def Sigma3Complete {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  Sigma3 p ∧ ∀ q : ℕ → Prop, Sigma3 q → ManyOneReducible q p

/-! ### Bounded quantifiers with parameters -/

theorem computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β] {p : β → Prop}
    (hp : ComputablePred p) {f : α → β} (hf : Computable f) : ComputablePred fun x => p (f x) := by
  obtain ⟨d, hd⟩ := hp
  exact ⟨fun x => d (f x), hd.comp hf⟩

theorem primrecPred_bex {β : Type*} [Primcodable β] {p : β → ℕ → Prop}
    (hp : PrimrecPred fun z : β × ℕ => p z.1 z.2) {f : β → ℕ} (hf : Primrec f) :
    PrimrecPred fun z => ∃ c < f z, p z c := by
  have h1 : PrimrecRel fun (c : ℕ) (z : β) => p z c := hp.comp (Primrec.pair Primrec.snd Primrec.fst)
  have h2 := PrimrecRel.exists_mem_list h1
  exact (PrimrecRel.comp h2 (Primrec.list_range.comp hf) Primrec.id).of_eq fun z => by simp [List.mem_range]

theorem primrecPred_ball {β : Type*} [Primcodable β] {p : β → ℕ → Prop}
    (hp : PrimrecPred fun z : β × ℕ => p z.1 z.2) {f : β → ℕ} (hf : Primrec f) :
    PrimrecPred fun z => ∀ c < f z, p z c := by
  have h1 : PrimrecRel fun (c : ℕ) (z : β) => p z c := hp.comp (Primrec.pair Primrec.snd Primrec.fst)
  have h2 := PrimrecRel.forall_mem_list h1
  exact (PrimrecRel.comp h2 (Primrec.list_range.comp hf) Primrec.id).of_eq fun z => by simp [List.mem_range]

/-! ### The halting set on `ℕ` -/

/-- `K = {j : φ_j(0)↓}`. -/
def Kset (j : ℕ) : Prop := ((Denumerable.ofNat Code j).eval 0).Dom

theorem Kset_re : REPred Kset :=
  Partrec.dom_re (Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0))

theorem Kset_not_computable : ¬ ComputablePred Kset := by
  intro h
  apply ComputablePred.halting_problem 0
  have hr : (fun c : Code => (c.eval 0).Dom) ≤₀ Kset :=
    ⟨encode, Computable.encode, fun c => by simp [Kset]⟩
  exact ComputablePred.computable_of_manyOneReducible hr h

/-! ### The construction -/

section Construction

variable (R : ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred R]

/-- The verification predicate at stage `s`: some `a ≤ j` has all `b < L` witnessed below `s`. -/
def verP (e j s L : ℕ) : Prop := ∃ a < j + 1, ∀ b < L, ∃ c < s, R (e, a, b, c)

instance (e j s L : ℕ) : Decidable (verP R e j s L) := by unfold verP; infer_instance

/-- `ℓ(e,j,s)`: the longest verified length, capped at `s`. -/
def ell (e j s : ℕ) : ℕ := Nat.findGreatest (verP R e j s) s

/-- `A_e`: column `j` is `{x : ∃ s, x < ℓ(e,j,s)}`, or everything if `j ∈ K`. -/
def Aset (e n : ℕ) : Prop := (∃ s, n.unpair.2 < ell R e n.unpair.1 s) ∨ Kset n.unpair.1

variable {R}

omit [DecidablePred R] in
theorem verP_zero (e j s : ℕ) : verP R e j s 0 := ⟨0, by omega, fun b hb => absurd hb (by omega)⟩

theorem ell_mono (e j : ℕ) {s s' : ℕ} (h : s ≤ s') : ell R e j s ≤ ell R e j s' :=
  Nat.findGreatest_mono (fun L ⟨a, ha, hb⟩ => ⟨a, ha, fun b hbL => by
    obtain ⟨c, hc, hR⟩ := hb b hbL
    exact ⟨c, by omega, hR⟩⟩) h

theorem ell_unbounded {e j a : ℕ} (ha : a ≤ j) (hall : ∀ b, ∃ c, R (e, a, b, c)) (M : ℕ) :
    ∃ s, M ≤ ell R e j s := by
  choose w hw using hall
  refine ⟨M + ∑ b ∈ Finset.range M, (w b + 1), Nat.le_findGreatest (by omega) ⟨a, by omega, fun b hb => ?_⟩⟩
  refine ⟨w b, ?_, hw b⟩
  have := Finset.single_le_sum (f := fun b => w b + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hb)
  simp only at this
  omega

theorem ell_bounded {e j : ℕ} (hno : ∀ a, ∃ b, ∀ c, ¬ R (e, a, b, c)) : ∃ M, ∀ s, ell R e j s ≤ M := by
  choose w hw using hno
  refine ⟨∑ a ∈ Finset.range (j + 1), w a, fun s => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, hb⟩ := Nat.findGreatest_spec (Nat.zero_le s) (verP_zero (R := R) e j s)
  have hwa := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 ha)
  obtain ⟨c, -, hc⟩ := hb (w a) (by unfold ell at hlt; omega)
  exact hw a c hc

/-- A downward closed set of naturals is everything or an initial segment. -/
theorem downClosed_cases (D : ℕ → Prop) (hD : ∀ x y, y ≤ x → D x → D y) :
    (∀ x, D x) ∨ ∃ m, ∀ x, D x ↔ x < m := by
  classical
  by_cases h : ∀ x, D x
  · exact Or.inl h
  · push Not at h
    refine Or.inr ⟨Nat.find h, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · by_contra hge
      push Not at hge
      exact Nat.find_spec h (hD _ _ hge hx)
    · by_contra hx'
      exact absurd (Nat.find_min' h hx') (by omega)

variable (hR : PrimrecPred R)
include hR

theorem primrec_ell : Primrec fun x : ℕ × ℕ × ℕ => ell R x.1 x.2.1 x.2.2 := by
  -- `R (e, a, b, c)` as a predicate of `((((e,j,s),L),a),b),c)`
  have h0 : PrimrecPred fun z : ((((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
      R (z.1.1.1.1.1, z.1.1.2, z.1.2, z.2) :=
    hR.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp
      Primrec.fst)))) (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
  have h1 : PrimrecPred fun z : (((ℕ × ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      ∃ c < z.1.1.1.2.2, R (z.1.1.1.1, z.1.2, z.2, c) :=
    primrecPred_bex h0 (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  have h2 : PrimrecPred fun z : ((ℕ × ℕ × ℕ) × ℕ) × ℕ =>
      ∀ b < z.1.2, ∃ c < z.1.1.2.2, R (z.1.1.1, z.2, b, c) :=
    primrecPred_ball h1 (Primrec.snd.comp Primrec.fst)
  have h3 : PrimrecPred fun z : (ℕ × ℕ × ℕ) × ℕ => verP R z.1.1 z.1.2.1 z.1.2.2 z.2 :=
    (primrecPred_bex h2 (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).of_eq
      fun z => Iff.rfl
  exact Primrec.nat_findGreatest (Primrec.snd.comp Primrec.snd) h3

theorem Aset_re : REPred fun p : ℕ × ℕ => Aset R p.1 p.2 := by
  have h1 : PrimrecPred fun z : (ℕ × ℕ) × ℕ => z.1.2.unpair.2 < ell R z.1.1 z.1.2.unpair.1 z.2 :=
    Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))
      ((primrec_ell hR).comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd)))
  have h2 := Ren.UniversalGroup.RecursiveEnumerable.exists_of_primrec h1
  have h3 : REPred fun p : ℕ × ℕ => Kset p.2.unpair.1 :=
    Ren.UniversalGroup.RecursiveEnumerable.comp Kset_re
      (Computable.fst.comp (Computable.unpair.comp Computable.snd))
  exact (Ren.UniversalGroup.RecursiveEnumerable.or h2 h3).of_eq fun p => Iff.rfl

omit hR in
/-- **`A_e` is recursive iff `P e`.** -/
theorem Aset_computable_iff (e : ℕ) : ComputablePred (Aset R e) ↔ ∃ a, ∀ b, ∃ c, R (e, a, b, c) := by
  classical
  constructor
  · intro hA
    by_contra hP
    push Not at hP
    apply Kset_not_computable
    rw [ComputablePred.computable_iff_re_compl_re']
    refine ⟨Kset_re, ?_⟩
    have hA' : ComputablePred fun z : ℕ × ℕ => ¬ Aset R e (Nat.pair z.1 z.2) :=
      computablePred_comp (ComputablePred.not hA)
        (Primrec₂.natPair.comp Primrec.fst Primrec.snd).to_comp
    refine (Ren.UniversalGroup.RecursiveEnumerable.exists_nat hA').of_eq fun j => ?_
    obtain ⟨M, hM⟩ := ell_bounded (R := R) (e := e) (j := j) hP
    constructor
    · rintro ⟨x, hx⟩ hK
      exact hx (Or.inr (by simpa [Aset] using hK))
    · intro hK
      refine ⟨M, fun h => ?_⟩
      simp only [Aset, Nat.unpair_pair] at h
      rcases h with ⟨s, hs⟩ | h
      · exact absurd (hM s) (by omega)
      · exact hK h
  · rintro ⟨a0, ha0⟩
    let D : ℕ → ℕ → Prop := fun j x => (∃ s, x < ell R e j s) ∨ Kset j
    have hDdown : ∀ j x y, y ≤ x → D j x → D j y := by
      rintro j x y hyx (⟨s, hs⟩ | hK)
      · exact Or.inl ⟨s, by omega⟩
      · exact Or.inr hK
    let t : ℕ → Option ℕ := fun j => if h : ∃ m, ∀ x, D j x ↔ x < m then some (Classical.choose h) else none
    have ht : ∀ j x, D j x ↔ (t j).elim True fun m => x < m := by
      intro j x
      by_cases h : ∃ m, ∀ x, D j x ↔ x < m
      · simp only [t, h, dif_pos, Option.elim_some]
        exact Classical.choose_spec h x
      · simp only [t, h, dif_neg, not_false_eq_true, Option.elim_none, iff_true]
        rcases downClosed_cases (D j) (hDdown j) with hall | hm
        · exact hall x
        · exact absurd hm h
    have hfull : ∀ j, a0 ≤ j → ∀ x, D j x := fun j hj x => by
      obtain ⟨s, hs⟩ := ell_unbounded (R := R) hj ha0 (x + 1)
      exact Or.inl ⟨s, by omega⟩
    let tbl : List (Option ℕ) := (List.range a0).map t
    let g : ℕ → Bool := fun n => if a0 ≤ n.unpair.1 then true else
      (tbl.getD n.unpair.1 none).elim true fun m => decide (n.unpair.2 < m)
    have hg : Computable g := by
      have h1 : Primrec fun n : ℕ => tbl.getD n.unpair.1 none :=
        (Primrec.list_getD none).comp (Primrec.const tbl) (Primrec.fst.comp Primrec.unpair)
      have h2 : Primrec fun n : ℕ => (tbl.getD n.unpair.1 none).elim true fun m => decide (n.unpair.2 < m) := by
        refine (Primrec.option_casesOn h1 (Primrec.const true)
          (Primrec.nat_lt.decide.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd).to₂).of_eq
          fun n => ?_
        cases tbl.getD n.unpair.1 none <;> rfl
      exact (Primrec.ite (Primrec.nat_le.comp (Primrec.const a0) (Primrec.fst.comp Primrec.unpair))
        (Primrec.const true) h2).to_comp
    refine ComputablePred.computable_iff.2 ⟨g, hg, funext fun n => propext ?_⟩
    show D n.unpair.1 n.unpair.2 ↔ g n = true
    by_cases hj : a0 ≤ n.unpair.1
    · simp only [g, hj, if_true, iff_true]
      exact hfull _ hj _
    · have hget : tbl.getD n.unpair.1 none = t n.unpair.1 := by
        simp only [tbl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : n.unpair.1 < a0),
          Option.map_some, Option.getD_some]
      simp only [g, hj, if_false, hget]
      rw [ht]
      cases t n.unpair.1 <;> simp

end Construction

end CEFam

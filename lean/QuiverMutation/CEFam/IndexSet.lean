import QuiverMutation.CEFam.Arith
import QuiverMutation.CEFam.Main

/-!
# The index set of decidable 38-vertex families with recursive restricted equivalence is Σ⁰₃-complete

`docs/mutation-equivalence/COMPUTABLE-FAMILIES.md`, §3, Consequence 2 (version for indices of total
computable characteristic functions; the doc states that this version holds as well).

A code `c : Nat.Partrec.Code` specifies the family `famT c = {B : Mat 38 | φ_c(⌜B⌝) = 1}`.
`IdxT c` holds iff `φ_c` is total and the two-sided restricted problem
`(B, C) ↦ B ∈ famT c ∧ C ∈ famT c ∧ B ∼ C` is recursive. **`idxT_sigma3Complete`**: `IdxT` is Σ⁰₃-complete.

* upper bound (`sigma3_idxT`): totality is Π⁰₂; a recursive predicate `Q` with `Q` Σ⁰₁ and `¬Q` Π⁰₁ is
  witnessed by a code `d` with `∀ p, (Q p ∧ φ_d(p) = 1) ∨ (¬Q p ∧ φ_d(p) = 0)` (`computablePred_iff_code`),
  a Π⁰₂ condition on `d`;
* lower bound: `Aset_computable_iff` (Σ⁰₃-hard c.e. sets `A_e`), one global c.e. equivalence relation
  on labels `⟨e, i⟩` (`2n ∼ 2n+1` in block `e` iff `n ∈ A_e`), `ce_equivalence_family`, and the
  uniform family test "decoded block = `e`" (`hard_iff`).
-/

namespace CEFam

open Encodable Nat.Partrec QuiverMutation Tang

/-! ### Mutation equivalence is Σ⁰₁ in both arguments -/

theorem primrec_mutEquivTest₂ (N : ℕ) :
    Primrec fun z : (Mat N × Mat N) × ℕ => mutEquivTest z.1.1 z.1.2 z.2 := by
  have hbij : Primrec fun σ : Fin N → Fin N => decide (Function.Bijective σ) := Primrec.dom_finite _
  have hrel : Primrec fun y : ((Mat N × Mat N) × ℕ) × (List (Fin N) × (Fin N → Fin N)) =>
      ((fun a b => y.1.1.2 (y.2.2 a) (y.2.2 b)) : Mat N) := by
    refine primrec_mat_of_entry ?_
    have hσ : Primrec fun r : ((((Mat N × Mat N) × ℕ) × (List (Fin N) × (Fin N → Fin N))) × Fin N) × Fin N =>
        r.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    exact primrec_mat_entry (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.fin_app.comp hσ (Primrec.snd.comp Primrec.fst)) (Primrec.fin_app.comp hσ Primrec.snd)
  have hseq : Primrec fun y : ((Mat N × Mat N) × ℕ) × (List (Fin N) × (Fin N → Fin N)) =>
      mutateSeq y.2.1 y.1.1.1 :=
    (primrec_mutateSeq N).comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have heq : Primrec fun y : ((Mat N × Mat N) × ℕ) × (List (Fin N) × (Fin N → Fin N)) =>
      decide (mutateSeq y.2.1 y.1.1.1 = fun a b => y.1.1.2 (y.2.2 a) (y.2.2 b)) :=
    PrimrecPred.decide (Primrec.eq.comp hseq hrel)
  have hg : Primrec₂ fun (p : (Mat N × Mat N) × ℕ) (x : List (Fin N) × (Fin N → Fin N)) =>
      decide (Function.Bijective x.2) && decide (mutateSeq x.1 p.1.1 = fun a b => p.1.2 (x.2 a) (x.2 b)) :=
    (Primrec.and.comp (hbij.comp (Primrec.snd.comp Primrec.snd)) heq).to₂
  have h := Primrec.option_casesOn
    (o := fun p : (Mat N × Mat N) × ℕ => decodeWP N p.2)
    (Primrec.decode.comp Primrec.snd) (Primrec.const false) hg
  refine h.of_eq fun p => ?_
  simp only [mutEquivTest]
  rcases decodeWP N p.2 with _ | ⟨_, _⟩ <;> rfl

theorem sig1_mutEquiv (N : ℕ) : Sig1P fun p : Mat N × Mat N => MutEquiv p.1 p.2 :=
  ⟨fun z => mutEquivTest z.1.1 z.1.2 z.2 = true,
    Primrec.eq.comp (primrec_mutEquivTest₂ N) (Primrec.const true), fun _ => mutEquiv_iff_test _ _⟩

/-! ### Evaluation is Σ⁰₁ -/

theorem sig1_eval (v : ℕ) : Sig1P fun z : Code × ℕ => v ∈ z.1.eval z.2 := by
  refine ⟨fun w => Code.evaln w.2 w.1.1 w.1.2 = some v, ?_, fun z => ?_⟩
  · exact Primrec.eq.comp (Code.primrec_evaln.comp (Primrec.pair (Primrec.pair Primrec.snd
      (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))) (Primrec.const _)
  · beta_reduce
    rw [Code.evaln_complete]; rfl

theorem sig1_dom : Sig1P fun z : Code × ℕ => (z.1.eval z.2).Dom := by
  refine ⟨fun w => (Code.evaln w.2 w.1.1 w.1.2).isSome = true, ?_, fun z => ?_⟩
  · exact Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp (Primrec.pair
      (Primrec.pair Primrec.snd (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))))
      (Primrec.const true)
  · constructor
    · intro h
      obtain ⟨k, hk⟩ := Code.evaln_complete.1 (Part.get_mem h)
      exact ⟨k, Option.isSome_iff_exists.2 ⟨_, hk⟩⟩
    · rintro ⟨k, hk⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk
      exact Part.dom_iff_mem.2 ⟨v, Code.evaln_sound hv⟩

theorem Sig1P.re {α : Type} [Primcodable α] {q : α → Prop} (h : Sig1P q) : REPred q := by
  obtain ⟨M, hM, hq⟩ := h
  exact (Ren.UniversalGroup.RecursiveEnumerable.exists_of_primrec (q := M) hM).of_eq fun x => (hq x).symm

/-- **Recursive predicates via codes.** -/
theorem computablePred_iff_code {β : Type} [Primcodable β] (Q : β → Prop) :
    ComputablePred Q ↔ ∃ d : Code, ∀ p, (Q p ∧ 1 ∈ d.eval (encode p)) ∨ (¬ Q p ∧ 0 ∈ d.eval (encode p)) := by
  constructor
  · rintro ⟨inst, hc⟩
    have hf : Computable fun p => cond (decide (Q p)) 1 0 :=
      Computable.cond hc (Computable.const 1) (Computable.const 0)
    obtain ⟨d, hd⟩ := Code.exists_code.1 hf
    refine ⟨d, fun p => ?_⟩
    have he : d.eval (encode p) = Part.some (cond (decide (Q p)) 1 0) := by
      rw [hd]; simp [encodek]
    rw [he]
    by_cases hq : Q p
    · exact Or.inl ⟨hq, by simp [hq]⟩
    · exact Or.inr ⟨hq, by simp [hq]⟩
  · rintro ⟨d, hd⟩
    have h1 : ∀ p, Q p ↔ 1 ∈ d.eval (encode p) := fun p => by
      rcases hd p with ⟨hq, h⟩ | ⟨hq, h⟩
      · exact ⟨fun _ => h, fun _ => hq⟩
      · exact ⟨fun h' => absurd h' hq, fun h' => absurd (Part.mem_unique h h') (by decide)⟩
    have h0 : ∀ p, ¬ Q p ↔ 0 ∈ d.eval (encode p) := fun p => by
      rcases hd p with ⟨hq, h⟩ | ⟨hq, h⟩
      · exact ⟨fun h' => absurd hq h', fun h' => absurd (Part.mem_unique h h') (by decide)⟩
      · exact ⟨fun _ => h, fun _ => hq⟩
    have hs : Primrec fun p : β => (d, encode p) := Primrec.pair (Primrec.const d) Primrec.encode
    rw [ComputablePred.computable_iff_re_compl_re']
    exact ⟨(((sig1_eval 1).comp hs).of_iff fun p => (h1 p).symm).re,
      (((sig1_eval 0).comp hs).of_iff fun p => (h0 p).symm).re⟩

/-- **Robustness of `Sigma3`**: a recursive (not necessarily primitive recursive) matrix gives the same
class, so `Sigma3Complete` also covers every `∃∀∃`-predicate with a recursive matrix. -/
theorem Sigma3.of_computable {α : Type} [Primcodable α] (R : α × ℕ × ℕ × ℕ → Prop) (hR : ComputablePred R) :
    Sigma3 fun x => ∃ a, ∀ b, ∃ c, R (x, a, b, c) := by
  obtain ⟨d, hd⟩ := (computablePred_iff_code R).1 hR
  have h1 : ∀ z, R z ↔ 1 ∈ d.eval (encode z) := fun z => by
    rcases hd z with ⟨hq, h⟩ | ⟨hq, h⟩
    · exact ⟨fun _ => h, fun _ => hq⟩
    · exact ⟨fun h' => absurd h' hq, fun h' => absurd (Part.mem_unique h h') (by decide)⟩
  refine ⟨fun z => Code.evaln z.2.2.2.unpair.2 d (encode (z.1, z.2.1, z.2.2.1, z.2.2.2.unpair.1)) = some 1,
    ?_, fun x => ?_⟩
  · have hn : Primrec fun z : α × ℕ × ℕ × ℕ => z.2.2.2.unpair :=
      Primrec.unpair.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact Primrec.eq.comp (Code.primrec_evaln.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp hn)
      (Primrec.const d)) (Primrec.encode.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp hn)))))))
      (Primrec.const _)
  · refine exists_congr fun a => forall_congr' fun b => ?_
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨k, hk⟩ := Code.evaln_complete.1 ((h1 _).1 hc)
      exact ⟨Nat.pair c k, by simpa using hk⟩
    · rintro ⟨n, hn⟩
      exact ⟨n.unpair.1, (h1 _).2 (Code.evaln_sound hn)⟩

/-! ### The index set -/

/-- The family of a code: `{B : φ_c(⌜B⌝) = 1}`. -/
def famT (c : Code) (B : Mat 38) : Prop := 1 ∈ c.eval (encode B)

/-- The restricted two-sided problem of a family. -/
def resT (c : Code) (p : Mat 38 × Mat 38) : Prop := famT c p.1 ∧ famT c p.2 ∧ MutEquiv p.1 p.2

/-- **The index set**: `φ_c` total and the restricted equivalence on `famT c` recursive. -/
def IdxT (c : Code) : Prop := (∀ n, (c.eval n).Dom) ∧ ComputablePred (resT c)

theorem sig1_resT : Sig1P fun z : Code × (Mat 38 × Mat 38) => resT z.1 z.2 := by
  have hf1 : Sig1P fun z : Code × (Mat 38 × Mat 38) => famT z.1 z.2.1 :=
    (sig1_eval 1).comp (Primrec.pair Primrec.fst (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))
  have hf2 : Sig1P fun z : Code × (Mat 38 × Mat 38) => famT z.1 z.2.2 :=
    (sig1_eval 1).comp (Primrec.pair Primrec.fst (Primrec.encode.comp (Primrec.snd.comp Primrec.snd)))
  have hm : Sig1P fun z : Code × (Mat 38 × Mat 38) => MutEquiv z.2.1 z.2.2 :=
    (sig1_mutEquiv 38).comp Primrec.snd
  exact hf1.and (hf2.and hm)

/-- Recursiveness of the restricted problem is Σ⁰₃ in the code. -/
theorem sigma3_comp_resT : Sigma3 fun c : Code => ComputablePred (resT c) := by
  -- the inner condition on `((c, d), p)`
  have hQ : Sig1P fun z : (Code × Code) × (Mat 38 × Mat 38) => resT z.1.1 z.2 :=
    sig1_resT.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hE : ∀ v, Sig1P fun z : (Code × Code) × (Mat 38 × Mat 38) => v ∈ z.1.2.eval (encode z.2) := fun v =>
    (sig1_eval v).comp (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.encode.comp Primrec.snd))
  have hin : Pi2P fun z : (Code × Code) × (Mat 38 × Mat 38) =>
      (resT z.1.1 z.2 ∧ 1 ∈ z.1.2.eval (encode z.2)) ∨ (¬ resT z.1.1 z.2 ∧ 0 ∈ z.1.2.eval (encode z.2)) :=
    ((hQ.and (hE 1)).pi2).or ((hQ.not.pi2).and (hE 0).pi2)
  exact (Sigma3.of_exists (Pi2P.forall hin)).of_iff fun c => (computablePred_iff_code (resT c)).symm

/-- **Upper bound**: `IdxT` is Σ⁰₃. -/
theorem sigma3_idxT : Sigma3 IdxT :=
  (Sigma3.and_pi2 (Pi2P.forall_sig1 sig1_dom) sigma3_comp_resT).of_iff fun _ => Iff.rfl

/-! ### Lower bound -/

section Hard

variable (R : ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred R]

/-- One global c.e. equivalence relation on labels `⟨e, i⟩`: `⟨e, 2n⟩ ∼ ⟨e, 2n+1⟩` iff `n ∈ A_e`. -/
def Gce (m m' : ℕ) : Prop :=
  m = m' ∨ (m.unpair.1 = m'.unpair.1 ∧ m.unpair.2 / 2 = m'.unpair.2 / 2 ∧ Aset R m.unpair.1 (m.unpair.2 / 2))

theorem Gce_equiv : Equivalence (Gce R) where
  refl _ := Or.inl rfl
  symm := by
    rintro m m' (rfl | ⟨h1, h2, h3⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h1.symm, h2.symm, h1 ▸ h2 ▸ h3⟩
  trans := by
    rintro m m' m'' (rfl | ⟨h1, h2, h3⟩) (rfl | ⟨h4, h5, h6⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h4, h5, h6⟩
    · exact Or.inr ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1.trans h4, h2.trans h5, h3⟩

theorem Gce_re (hR : PrimrecPred R) : REPred fun p : ℕ × ℕ => Gce R p.1 p.2 := by
  have h1 : REPred fun p : ℕ × ℕ => p.1 = p.2 :=
    ComputablePred.to_re (PrimrecPred.computablePred (Primrec.eq.comp Primrec.fst Primrec.snd))
  have hu1 : Primrec fun p : ℕ × ℕ => p.1.unpair := Primrec.unpair.comp Primrec.fst
  have hu2 : Primrec fun p : ℕ × ℕ => p.2.unpair := Primrec.unpair.comp Primrec.snd
  have h2 : REPred fun p : ℕ × ℕ => p.1.unpair.1 = p.2.unpair.1 ∧ p.1.unpair.2 / 2 = p.2.unpair.2 / 2 :=
    ComputablePred.to_re (PrimrecPred.computablePred ((Primrec.eq.comp (Primrec.fst.comp hu1)
      (Primrec.fst.comp hu2)).and (Primrec.eq.comp (Primrec.nat_div.comp (Primrec.snd.comp hu1) (Primrec.const 2))
        (Primrec.nat_div.comp (Primrec.snd.comp hu2) (Primrec.const 2)))))
  have h3 : REPred fun p : ℕ × ℕ => Aset R p.1.unpair.1 (p.1.unpair.2 / 2) :=
    Ren.UniversalGroup.RecursiveEnumerable.comp (Aset_re hR)
      (Primrec.pair (Primrec.fst.comp hu1) (Primrec.nat_div.comp (Primrec.snd.comp hu1) (Primrec.const 2))).to_comp
  exact (Ren.UniversalGroup.RecursiveEnumerable.or h1 (Ren.UniversalGroup.RecursiveEnumerable.and h2 h3)).of_eq
    fun p => by simp only [Gce, and_assoc]

/-- The family test of block `e`. -/
def blockS (f : ℕ → Mat 38) (dec : Mat 38 → ℕ) (e : ℕ) (B : Mat 38) : Prop :=
  B ∈ Set.range f ∧ (dec B).unpair.1 = e

theorem block_restricted_iff {f : ℕ → Mat 38} {dec : Mat 38 → ℕ} (hfp : Computable f) (hdec : Computable dec)
    (hdecf : ∀ i, dec (f i) = i) (hrange : ComputablePred (· ∈ Set.range f))
    (hE : ∀ i j, MutEquiv (f i) (f j) ↔ Gce R i j) (e : ℕ) :
    ComputablePred (fun p : Mat 38 × Mat 38 => blockS f dec e p.1 ∧ blockS f dec e p.2 ∧ MutEquiv p.1 p.2) ↔
      ComputablePred (Aset R e) := by
  classical
  constructor
  · intro h
    have hred : Aset R e ≤₀ fun p : Mat 38 × Mat 38 => blockS f dec e p.1 ∧ blockS f dec e p.2 ∧ MutEquiv p.1 p.2 := by
      refine ⟨fun n => (f (Nat.pair e (2 * n)), f (Nat.pair e (2 * n + 1))), ?_, fun n => ?_⟩
      · exact (hfp.comp (Primrec₂.natPair.comp (Primrec.const e) Primrec.nat_double).to_comp).pair
          (hfp.comp (Primrec₂.natPair.comp (Primrec.const e) Primrec.nat_double_succ).to_comp)
      · simp only [blockS, Set.mem_range_self, hdecf, Nat.unpair_pair, and_self, true_and, hE, Gce]
        have h1 : Nat.pair e (2 * n) ≠ Nat.pair e (2 * n + 1) := fun h => by
          have := congrArg (fun m => m.unpair.2) h; simp at this
        have h2 : 2 * n / 2 = n := by omega
        have h3 : (2 * n + 1) / 2 = n := by omega
        simp [h1, h2, h3]
    exact ComputablePred.computable_of_manyOneReducible hred h
  · intro h
    obtain ⟨a, ha, hA⟩ := ComputablePred.computable_iff.1 h
    obtain ⟨r, hr, hrng⟩ := ComputablePred.computable_iff.1 hrange
    have hA' : ∀ n, Aset R e n ↔ a n = true := fun n => Iff.of_eq (congrFun hA n)
    have hr' : ∀ B, B ∈ Set.range f ↔ r B = true := fun B => Iff.of_eq (congrFun hrng B)
    have deq : Computable₂ fun x y : ℕ => decide (x = y) := Primrec.eq.decide.to_comp
    have hband : Computable₂ (· && ·) := Primrec.and.to_comp
    have hbor : Computable₂ (· || ·) := Primrec.or.to_comp
    have hd1 : Computable fun p : Mat 38 × Mat 38 => dec p.1 := hdec.comp Computable.fst
    have hd2 : Computable fun p : Mat 38 × Mat 38 => dec p.2 := hdec.comp Computable.snd
    have hu1 := Computable.unpair.comp hd1
    have hu2 := Computable.unpair.comp hd2
    have hh1 : Computable fun p : Mat 38 × Mat 38 => (dec p.1).unpair.2 / 2 :=
      Primrec.nat_div.to_comp.comp (Computable.snd.comp hu1) (Computable.const 2)
    have hh2 : Computable fun p : Mat 38 × Mat 38 => (dec p.2).unpair.2 / 2 :=
      Primrec.nat_div.to_comp.comp (Computable.snd.comp hu2) (Computable.const 2)
    let b : Mat 38 × Mat 38 → Bool := fun p =>
      (r p.1 && decide ((dec p.1).unpair.1 = e)) && ((r p.2 && decide ((dec p.2).unpair.1 = e)) &&
        (decide (dec p.1 = dec p.2) ||
          (decide ((dec p.1).unpair.2 / 2 = (dec p.2).unpair.2 / 2) && a ((dec p.1).unpair.2 / 2))))
    have hb : Computable b :=
      hband.comp (hband.comp (hr.comp Computable.fst) (deq.comp (Computable.fst.comp hu1) (Computable.const e)))
        (hband.comp (hband.comp (hr.comp Computable.snd) (deq.comp (Computable.fst.comp hu2) (Computable.const e)))
          (hbor.comp (deq.comp hd1 hd2) (hband.comp (deq.comp hh1 hh2) (ha.comp hh1))))
    refine ComputablePred.computable_iff.2 ⟨b, hb, funext fun p => propext ?_⟩
    obtain ⟨B, C⟩ := p
    by_cases hB : B ∈ Set.range f
    · by_cases hC : C ∈ Set.range f
      · have hrB := (hr' B).1 hB
        have hrC := (hr' C).1 hC
        obtain ⟨i, rfl⟩ := hB
        obtain ⟨j, rfl⟩ := hC
        simp only [blockS, Set.mem_range_self, true_and, hdecf, hE, Gce, b, hrB, hrC, Bool.true_and,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        by_cases hi : i.unpair.1 = e
        · by_cases hj : j.unpair.1 = e
          · rw [hi, hj, hA']
            simp only [true_and]
          · simp [hj]
        · simp [hi]
      · have hrC : r C = false := by simpa [hr'] using hC
        simp [blockS, hC, b, hrC]
    · have hrB : r B = false := by simpa [hr'] using hB
      simp [blockS, hB, b, hrB]

end Hard

/-- **The hard families, uniformly**: for a Σ⁰₃ matrix `R` there is a primitive recursive
`g : ℕ → ℕ` such that for any code `c₀` of `g`, the family of `curry c₀ e` has recursive restricted
equivalence iff `∃ a ∀ b ∃ c, R (e, a, b, c)`. -/
theorem hard_family (R : ℕ × ℕ × ℕ × ℕ → Prop) (hR : PrimrecPred R) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ c0 : Code, c0.eval = (fun n => Part.some (g n)) → ∀ e,
      (ComputablePred (resT (Code.curry c0 e)) ↔ ∃ a, ∀ b, ∃ c, R (e, a, b, c)) := by
  classical
  obtain ⟨f, hfp, -, hrange, ⟨dec, hdec, hdecf⟩, -, -, -, hE, -⟩ :=
    ce_equivalence_family (Gce R) (Gce_equiv R) (Gce_re R hR)
  have hS : PrimrecPred fun z : ℕ × Mat 38 => blockS f dec z.1.unpair.1 z.2 :=
    (hrange.comp Primrec.snd).and (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp (hdec.comp Primrec.snd)))
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))
  let g : ℕ → ℕ := fun n => (decode (α := Mat 38) n.unpair.2).elim 0 fun B =>
    if blockS f dec n.unpair.1 B then 1 else 0
  have hg : Primrec g := by
    refine (Primrec.option_casesOn (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair)) (Primrec.const 0)
      (Primrec.ite hS (Primrec.const 1) (Primrec.const 0)).to₂).of_eq fun n => ?_
    show _ = Option.elim (decode (α := Mat 38) n.unpair.2) 0 fun B => if blockS f dec n.unpair.1 B then 1 else 0
    cases decode (α := Mat 38) n.unpair.2 <;> rfl
  refine ⟨g, hg, fun c0 hc0 e => ?_⟩
  have hev : ∀ n, (Code.curry c0 e).eval n = Part.some (g (Nat.pair e n)) := fun n => by
    rw [Code.eval_curry, hc0]
  have hfam : ∀ B, famT (Code.curry c0 e) B ↔ blockS f dec e B := fun B => by
    simp only [famT, hev, g, Nat.unpair_pair, encodek, Option.elim_some]
    split_ifs with h <;> simp [h]
  have hres : resT (Code.curry c0 e) = fun p => blockS f dec e p.1 ∧ blockS f dec e p.2 ∧ MutEquiv p.1 p.2 := by
    funext p; simp only [resT, hfam]
  rw [hres, block_restricted_iff R hfp.to_comp hdec.to_comp hdecf hrange.computablePred hE e,
    Aset_computable_iff]

/-- **Consequence 2 (Σ⁰₃-completeness of the family index set), total-code version.** The set of codes
`c` of total computable characteristic functions (of families `famT c` of `38 × 38` matrices) for which
mutation equivalence restricted to `famT c × famT c` is recursive is Σ⁰₃-complete under many-one
reductions. -/
theorem idxT_sigma3Complete : Sigma3Complete IdxT := by
  refine ⟨sigma3_idxT, fun q hq => ?_⟩
  obtain ⟨R, hR, hqR⟩ := hq
  obtain ⟨g, hg, hfam⟩ := hard_family R hR
  obtain ⟨c0, hc0⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hg.to_comp)
  refine ⟨fun e => Code.curry c0 e, (Code.primrec₂_curry.comp (Primrec.const c0) Primrec.id).to_comp,
    fun e => ?_⟩
  rw [hqR e, IdxT, hfam c0 hc0 e]
  refine ⟨fun h => ⟨fun n => ?_, h⟩, fun h => h.2⟩
  rw [Code.eval_curry, hc0]; trivial

end CEFam

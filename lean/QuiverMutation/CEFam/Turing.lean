import QuiverMutation.CEFam.Main
import Mathlib.Computability.TuringDegree

/-!
# All c.e. Turing degrees on decidable 38-vertex families

`docs/mutation-equivalence/COMPUTABLE-FAMILIES.md`, §3, Consequence 1.

For a c.e. set `W ⊆ ℕ` use two labels `2n, 2n+1` per natural `n`, identified exactly when `n ∈ W`
(`EW`). The family of `ce_equivalence_family` for `EW` is decidable, and its restricted equivalence
problem `R(B, C) :⟺ B, C ∈ range f ∧ B ∼ C` is Turing equivalent to `W` (`ce_degree_family`).

Formulation: Mathlib's Turing degrees are defined for partial functions `ℕ →. ℕ`; a predicate
`p` on a `Primcodable` type is represented by the total characteristic function `chiP p` of its codes
(`chiP p n = 1` iff `n` decodes to some `a` with `p a`, else `0`).
-/

namespace CEFam

open Encodable QuiverMutation

/-- The characteristic function of `p` on codes (`0` on non-codes). -/
noncomputable def chi {α : Type*} [Primcodable α] (p : α → Prop) (n : ℕ) : ℕ := by
  classical exact (decode (α := α) n).elim 0 fun a => if p a then 1 else 0

/-- `chi p` as a partial function `ℕ →. ℕ`, for Mathlib's Turing reducibility. -/
noncomputable def chiP {α : Type*} [Primcodable α] (p : α → Prop) : ℕ →. ℕ := fun n => Part.some (chi p n)

open Classical in
theorem chi_encode {α : Type*} [Primcodable α] (p : α → Prop) (a : α) :
    chi p (encode a) = if p a then 1 else 0 := by
  classical
  simp only [chi, encodek, Option.elim_some]

open Classical in
theorem chi_nat (p : ℕ → Prop) (n : ℕ) : chi p n = if p n then 1 else 0 := by
  have := chi_encode p n
  rwa [encode_nat] at this

/-- **One oracle query**: if `F n = h n (G (q n))` with `q`, `h` computable, then `F ≤ᵀ G`. -/
theorem reducible_one_query {F G q : ℕ → ℕ} {h : ℕ → ℕ → ℕ} (hq : Computable q) (hh : Computable₂ h)
    (H : ∀ n, F n = h n (G (q n))) :
    TuringReducible (fun n => Part.some (F n)) (fun n => Part.some (G n)) := by
  rw [TuringReducible, RecursiveIn.iff_nat]
  have hQ : Nat.RecursiveIn {fun n => Part.some (G n)} fun n => Part.some (q n) :=
    Nat.Partrec.recursiveIn (Partrec.nat_iff.1 hq)
  have hGQ := Nat.RecursiveIn.comp (Nat.RecursiveIn.oracle _ (Set.mem_singleton _)) hQ
  have hI : Nat.RecursiveIn {fun n => Part.some (G n)} fun n => Part.some n :=
    Nat.Partrec.recursiveIn (Partrec.nat_iff.1 Computable.id)
  have hP := Nat.RecursiveIn.pair hI hGQ
  have hH' : Computable fun m : ℕ => h m.unpair.1 m.unpair.2 :=
    hh.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)
  have hH : Nat.RecursiveIn {fun n => Part.some (G n)} fun m => Part.some (h m.unpair.1 m.unpair.2) :=
    Nat.Partrec.recursiveIn (Partrec.nat_iff.1 hH')
  refine (Nat.RecursiveIn.comp hH hP).of_eq fun n => ?_
  simp [H, Seq.seq]

/-! ### Two labels per natural -/

/-- `2n` and `2n+1` are identified iff `n ∈ W`; no other identifications. -/
def EW (W : ℕ → Prop) (i j : ℕ) : Prop := i = j ∨ (i / 2 = j / 2 ∧ W (i / 2))

theorem EW_equiv (W : ℕ → Prop) : Equivalence (EW W) where
  refl _ := Or.inl rfl
  symm := by
    rintro i j (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h1.symm, h1 ▸ h2⟩
  trans := by
    rintro i j k (rfl | ⟨h1, h2⟩) (rfl | ⟨h3, h4⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h3, h4⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨h1.trans h3, h2⟩

theorem EW_re {W : ℕ → Prop} (hW : REPred W) : REPred fun p : ℕ × ℕ => EW W p.1 p.2 := by
  have hd : Primrec fun p : ℕ × ℕ => p.1 / 2 := Primrec.nat_div.comp Primrec.fst (Primrec.const 2)
  have hd' : Primrec fun p : ℕ × ℕ => p.2 / 2 := Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  have h1 : REPred fun p : ℕ × ℕ => p.1 = p.2 :=
    ComputablePred.to_re (PrimrecPred.computablePred (Primrec.eq.comp Primrec.fst Primrec.snd))
  have h2 : REPred fun p : ℕ × ℕ => p.1 / 2 = p.2 / 2 :=
    ComputablePred.to_re (PrimrecPred.computablePred (Primrec.eq.comp hd hd'))
  have h3 : REPred fun p : ℕ × ℕ => W (p.1 / 2) := Ren.UniversalGroup.RecursiveEnumerable.comp hW hd.to_comp
  exact (Ren.UniversalGroup.RecursiveEnumerable.or h1 (Ren.UniversalGroup.RecursiveEnumerable.and h2 h3)).of_eq
    fun p => Iff.rfl

theorem EW_pair (W : ℕ → Prop) (n : ℕ) : EW W (2 * n) (2 * n + 1) ↔ W n := by
  have h1 : (2 * n) / 2 = n := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  simp only [EW, h1, h2, true_and]
  constructor
  · rintro (h | h)
    · omega
    · exact h
  · exact Or.inr

/-- **Consequence 1 (all c.e. Turing degrees).** For every c.e. set `W` there is a primitive recursive,
injective family of skew, connected, all-even `38 × 38` matrices with primitive recursive range,
whose restricted mutation equivalence identifies exactly `2n ∼ 2n+1` for `n ∈ W` (so classes inside the
family have at most two members), and such that the restricted equivalence problem
`R(B, C) :⟺ B ∈ range f ∧ C ∈ range f ∧ B ∼ C` is Turing equivalent to `W`. -/
theorem ce_degree_family (W : ℕ → Prop) (hW : REPred W) :
    ∃ f : ℕ → Mat 38, Primrec f ∧ Function.Injective f ∧ PrimrecPred (· ∈ Set.range f) ∧
      (∀ i, IsSkew (f i)) ∧
      (∀ i a b, Relation.ReflTransGen (fun x y => f i x y ≠ 0) a b) ∧
      (∀ i a b, Even (f i a b)) ∧
      (∀ i j, MutEquiv (f i) (f j) ↔ EW W i j) ∧
      TuringEquivalent
        (chiP fun p : Mat 38 × Mat 38 => p.1 ∈ Set.range f ∧ p.2 ∈ Set.range f ∧ MutEquiv p.1 p.2)
        (chiP W) := by
  classical
  obtain ⟨f, hfp, hinj, hrange, ⟨dec, hdec, hdecf⟩, hsk, hconn, hev, hE, -⟩ :=
    ce_equivalence_family (EW W) (EW_equiv W) (EW_re hW)
  set R : Mat 38 × Mat 38 → Prop := fun p => p.1 ∈ Set.range f ∧ p.2 ∈ Set.range f ∧ MutEquiv p.1 p.2
    with hRdef
  refine ⟨f, hfp, hinj, hrange, hsk, hconn, hev, hE, ⟨?_, ?_⟩⟩
  · -- `R ≤ᵀ W`: decode, then one query `W (i / 2)`
    let c : Mat 38 × Mat 38 → Prop := fun p => p.1 ∈ Set.range f ∧ p.2 ∈ Set.range f
    have hc : PrimrecPred c := (hrange.comp Primrec.fst).and (hrange.comp Primrec.snd)
    let qq : Mat 38 × Mat 38 → ℕ := fun p => dec p.1 / 2
    let hq2 : Mat 38 × Mat 38 → ℕ → ℕ := fun p b =>
      if c p then (if dec p.1 = dec p.2 then 1 else if dec p.1 / 2 = dec p.2 / 2 then b else 0) else 0
    have hqq : Primrec qq := Primrec.nat_div.comp (hdec.comp Primrec.fst) (Primrec.const 2)
    have hhq2 : Primrec₂ hq2 := by
      have hd1 : Primrec fun z : (Mat 38 × Mat 38) × ℕ => dec z.1.1 := hdec.comp (Primrec.fst.comp Primrec.fst)
      have hd2 : Primrec fun z : (Mat 38 × Mat 38) × ℕ => dec z.1.2 := hdec.comp (Primrec.snd.comp Primrec.fst)
      have h2 := Primrec.nat_div.comp hd1 (Primrec.const 2)
      have h3 := Primrec.nat_div.comp hd2 (Primrec.const 2)
      exact Primrec.ite (hc.comp Primrec.fst)
        (Primrec.ite (Primrec.eq.comp hd1 hd2) (Primrec.const 1)
          (Primrec.ite (Primrec.eq.comp h2 h3) Primrec.snd (Primrec.const 0))) (Primrec.const 0)
    let q : ℕ → ℕ := fun m => (decode (α := Mat 38 × Mat 38) m).elim 0 qq
    let h : ℕ → ℕ → ℕ := fun m b => (decode (α := Mat 38 × Mat 38) m).elim 0 fun p => hq2 p b
    have hq : Computable q := by
      refine (Primrec.option_casesOn Primrec.decode (Primrec.const 0) (hqq.comp Primrec.snd).to₂).to_comp.of_eq
        fun m => ?_
      show _ = Option.elim (decode (α := Mat 38 × Mat 38) m) 0 qq
      cases decode (α := Mat 38 × Mat 38) m <;> rfl
    have hh : Computable₂ h := by
      refine (Primrec.option_casesOn (Primrec.decode.comp Primrec.fst) (Primrec.const 0)
        (hhq2.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to_comp.of_eq fun z => ?_
      show _ = Option.elim (decode (α := Mat 38 × Mat 38) z.1) 0 fun p => hq2 p z.2
      cases decode (α := Mat 38 × Mat 38) z.1 <;> rfl
    refine reducible_one_query hq hh fun m => ?_
    simp only [q, h, chi]
    rcases decode (α := Mat 38 × Mat 38) m with _ | ⟨B, C⟩
    · rfl
    · simp only [Option.elim_some, hq2, qq, c]
      by_cases hBC : B ∈ Set.range f ∧ C ∈ Set.range f
      · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := hBC
        simp only [Set.mem_range_self, and_self, if_true, hdecf, true_and, hE]
        by_cases hij : i = j
        · subst hij; simp [EW]
        · by_cases h2 : i / 2 = j / 2
          · simp [EW, hij, h2]
          · simp [EW, hij, h2]
      · rw [if_neg hBC, if_neg]
        exact fun h' => hBC ⟨h'.1, h'.2.1⟩
  · -- `W ≤ᵀ R`: `n ∈ W ↔ f (2n) ∼ f (2n+1)`
    have hq : Computable fun n : ℕ => encode (f (2 * n), f (2 * n + 1)) :=
      Computable.encode.comp (Computable.pair (hfp.to_comp.comp (Primrec.nat_double.to_comp))
        (hfp.to_comp.comp (Primrec.nat_double_succ.to_comp)))
    refine reducible_one_query (h := fun _ b => b) hq Computable.snd fun n => ?_
    rw [chi_nat, chi_encode]
    simp only [Set.mem_range_self, true_and, hE, EW_pair]

end CEFam

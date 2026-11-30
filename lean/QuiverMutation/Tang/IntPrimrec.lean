import Mathlib.Computability.Primrec.List
import QuiverMutation.Basic

/-!
# Primitive recursive integer arithmetic

Milestone Q10 (first half) of `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.9.2. Mathlib has no
`Primrec` lemmas for `ℤ`. The instance `Primcodable ℤ` comes from `Denumerable.int`, whose encoding is
`Equiv.intEquivNat = intEquivNatSumNat.trans natSumNatEquivNat`; since `Primcodable (ℕ ⊕ ℕ)` encodes
`inl n ↦ 2n`, `inr n ↦ 2n+1` exactly like `natSumNatEquivNat`, the equivalence `ℤ ≃ ℕ ⊕ ℕ` preserves
codes (`encode_int_eq`), so both directions are primrec.

Arithmetic is reduced to `ℕ` through `z = z.toNat − (−z).toNat` and `natSub a b = (a : ℤ) − b`.

For Q12 (computability of `tangQuiver`) we also provide finite sums `∑ i : Fin n, f a i`
(`primrec_int_sum`) and the product of square integer matrices given as functions
(`primrec_finMatMul`).
-/

namespace Tang

open Encodable

/-! ### `ℤ ≃ ℕ ⊕ ℕ` preserves codes -/

theorem encode_int_eq (z : ℤ) : encode z = encode (Equiv.intEquivNatSumNat z) := by
  cases z with
  | ofNat n =>
    show Equiv.natSumNatEquivNat (Sum.inl n) = encode (Sum.inl n : ℕ ⊕ ℕ)
    rw [Equiv.natSumNatEquivNat_apply, Encodable.encode_inl]
    rfl
  | negSucc n =>
    show Equiv.natSumNatEquivNat (Sum.inr n) = encode (Sum.inr n : ℕ ⊕ ℕ)
    rw [Equiv.natSumNatEquivNat_apply, Encodable.encode_inr]
    rfl

theorem primrec_int_toSum : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => encode_int_eq z)

theorem primrec_int_ofSum : Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun s => by
    rw [encode_int_eq, Equiv.apply_symm_apply])

/-! ### Basic maps between `ℕ` and `ℤ` -/

theorem primrec_int_ofNat : Primrec (fun n : ℕ => (n : ℤ)) :=
  (primrec_int_ofSum.comp Primrec.sumInl).of_eq fun _ => rfl

theorem primrec_int_negSucc : Primrec Int.negSucc :=
  (primrec_int_ofSum.comp Primrec.sumInr).of_eq fun _ => rfl

theorem primrec_int_toNat : Primrec Int.toNat := by
  refine (Primrec.sumCasesOn primrec_int_toSum (Primrec.snd (α := ℤ) (β := ℕ)).to₂
    (Primrec.const (α := ℤ × ℕ) 0).to₂).of_eq fun z => ?_
  cases z <;> rfl

/-- `(−z).toNat`, the negative part of `z`. -/
theorem primrec_int_negPart : Primrec (fun z : ℤ => (-z).toNat) := by
  refine (Primrec.sumCasesOn primrec_int_toSum (Primrec.const (α := ℤ × ℕ) 0).to₂
    (Primrec.succ.comp (Primrec.snd (α := ℤ) (β := ℕ))).to₂).of_eq fun z => ?_
  cases z with
  | ofNat n => show 0 = (-(n : ℤ)).toNat; omega
  | negSucc n => show n + 1 = (-Int.negSucc n).toNat; omega

/-- `(a : ℤ) − b` for natural numbers. -/
theorem primrec_int_natSub : Primrec₂ (fun a b : ℕ => (a : ℤ) - (b : ℤ)) := by
  have h : Primrec fun p : ℕ × ℕ =>
      if p.2 ≤ p.1 then ((p.1 - p.2 : ℕ) : ℤ) else Int.negSucc (p.2 - p.1 - 1) :=
    Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (primrec_int_negSucc.comp (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
  refine h.of_eq fun p => ?_
  try dsimp only
  split_ifs with hp
  · push_cast [hp]; ring
  · rw [Int.negSucc_eq]; omega

/-! ### Ring operations -/

theorem primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  refine (primrec_int_natSub.comp
    (Primrec.nat_add.comp (primrec_int_toNat.comp Primrec.fst) (primrec_int_toNat.comp Primrec.snd))
    (Primrec.nat_add.comp (primrec_int_negPart.comp Primrec.fst)
      (primrec_int_negPart.comp Primrec.snd))).of_eq fun p => ?_
  try dsimp only
  omega

theorem primrec_int_neg : Primrec (fun z : ℤ => -z) := by
  refine (primrec_int_natSub.comp primrec_int_negPart primrec_int_toNat).of_eq fun z => ?_
  try dsimp only
  omega

theorem primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) := by
  refine (primrec_int_natSub.comp
    (Primrec.nat_add.comp (primrec_int_toNat.comp Primrec.fst) (primrec_int_negPart.comp Primrec.snd))
    (Primrec.nat_add.comp (primrec_int_negPart.comp Primrec.fst)
      (primrec_int_toNat.comp Primrec.snd))).of_eq fun p => ?_
  try dsimp only
  omega

theorem primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have hp := primrec_int_toNat
  have hn := primrec_int_negPart
  refine (primrec_int_natSub.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (hp.comp Primrec.fst) (hp.comp Primrec.snd))
      (Primrec.nat_mul.comp (hn.comp Primrec.fst) (hn.comp Primrec.snd)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (hp.comp Primrec.fst) (hn.comp Primrec.snd))
      (Primrec.nat_mul.comp (hn.comp Primrec.fst) (hp.comp Primrec.snd)))).of_eq fun p => ?_
  obtain ⟨z, w⟩ := p
  try dsimp only
  conv_rhs => rw [← Int.toNat_sub_toNat_neg z, ← Int.toNat_sub_toNat_neg w]
  push_cast
  ring

theorem primrec_int_pos : Primrec QuiverMutation.pos :=
  (primrec_int_ofNat.comp primrec_int_toNat).of_eq fun z => by
    rw [QuiverMutation.pos]; exact Int.toNat_eq_max z

/-! ### Composition forms -/

section Comp

variable {α : Type*} [Primcodable α] {f g : α → ℤ}

theorem Primrec.int_add (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  primrec_int_add.comp hf hg

theorem Primrec.int_sub (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a - g a :=
  primrec_int_sub.comp hf hg

theorem Primrec.int_mul (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  primrec_int_mul.comp hf hg

theorem Primrec.int_neg (hf : Primrec f) : Primrec fun a => -f a :=
  primrec_int_neg.comp hf

theorem Primrec.int_pos (hf : Primrec f) : Primrec fun a => QuiverMutation.pos (f a) :=
  primrec_int_pos.comp hf

end Comp

/-! ### Finite sums and matrix products (for Q12) -/

/-- `∑ i : Fin n, f a i` is primrec in `a` if `f` is. -/
theorem primrec_int_sum {α : Type*} [Primcodable α] {n : ℕ} {f : α → Fin n → ℤ}
    (hf : Primrec₂ f) : Primrec fun a => ∑ i, f a i := by
  have hl : Primrec fun a => List.ofFn fun i => f a i :=
    Primrec.list_ofFn fun i => hf.comp Primrec.id (Primrec.const i)
  have h := Primrec.list_foldl (h := fun (_ : α) (p : ℤ × ℤ) => p.1 + p.2) hl (Primrec.const 0)
    (primrec_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun a => ?_
  rw [← List.sum_ofFn, List.sum_eq_foldl]

/-- The product of square integer matrices, given as functions. -/
theorem primrec_finMatMul {n : ℕ} :
    Primrec₂ (fun (A B : Fin n → Fin n → ℤ) => fun i j => ∑ l, A i l * B l j) := by
  -- curry the two output indices
  refine Primrec.fin_curry.2 (Primrec.fin_curry.2 ?_)
  -- the entry `(i, j)` as a function of `((A, B), i), j)`
  have hA : Primrec fun r : ((Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ)) × Fin n => r.1.1 := by
    exact Primrec.fst.comp Primrec.fst
  refine (primrec_int_sum (f := fun (r : (((Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ)) × Fin n) × Fin n)
      (l : Fin n) => r.1.1.1 r.1.2 l * r.1.1.2 l r.2) ?_).to₂
  refine primrec_int_mul.comp ?_ ?_
  · exact Primrec.fin_app.comp
      (Primrec.fin_app.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd
  · exact Primrec.fin_app.comp
      (Primrec.fin_app.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd) (Primrec.snd.comp Primrec.fst)

end Tang

/-
Axiom check (`lean/scratch-Q10/Axioms.lean`, 2026-11-29): `primrec_int_toSum`, `primrec_int_ofSum`,
`primrec_int_neg`, `primrec_int_add`, `primrec_int_sub`, `primrec_int_mul`, `primrec_int_pos`,
`primrec_int_sum`, `primrec_finMatMul` all depend on [propext, Classical.choice, Quot.sound].
-/

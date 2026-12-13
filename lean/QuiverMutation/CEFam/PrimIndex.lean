import QuiverMutation.CEFam.IndexSet

/-!
# Σ⁰₃-completeness for primitive recursive families (the main formulation of Consequence 2)

`docs/mutation-equivalence/COMPUTABLE-FAMILIES.md`, §3, Consequence 2: *for primitive recursive
predicates specifying families of 38-vertex quivers, the index set for which the two-sided
restriction is recursive is Σ⁰₃-complete.*

Indices of primitive recursive predicates: codes without `rfind'` (`IsPrim`). Every primitive
recursive function has such a code (`exists_primCode`), `curry` preserves them, and `IsPrim` is
primitive recursive. `IdxP c :⟺ IsPrim c ∧ (restricted problem of famT c recursive)`;
**`idxP_sigma3Complete`**.
-/

namespace CEFam

open Encodable Nat.Partrec QuiverMutation

/-- A code without minimisation. -/
def isPrimB : Code → Bool
  | .zero | .succ | .left | .right => true
  | .pair a b | .comp a b | .prec a b => isPrimB a && isPrimB b
  | .rfind' _ => false

/-- **Codes of primitive recursive functions**: no `rfind'`. -/
def IsPrim (c : Code) : Prop := isPrimB c = true

theorem primrec_isPrimB : Primrec isPrimB := by
  have h := Code.primrec_recOn (α := Code) (σ := Bool) (c := id) Primrec.id (z := fun _ => true)
    (Primrec.const true) (s := fun _ => true) (Primrec.const true) (l := fun _ => true) (Primrec.const true)
    (r := fun _ => true) (Primrec.const true) (pr := fun _ _ _ b1 b2 => b1 && b2)
    (Primrec.and.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (co := fun _ _ _ b1 b2 => b1 && b2)
    (Primrec.and.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (pc := fun _ _ _ b1 b2 => b1 && b2)
    (Primrec.and.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (rf := fun _ _ _ => false) (Primrec.const false)
  refine h.of_eq fun c => ?_
  simp only [id]
  induction c with
  | zero => rfl
  | succ => rfl
  | left => rfl
  | right => rfl
  | pair a b iha ihb => simp only [isPrimB, ← iha, ← ihb]
  | comp a b iha ihb => simp only [isPrimB, ← iha, ← ihb]
  | prec a b iha ihb => simp only [isPrimB, ← iha, ← ihb]
  | rfind' a _ => rfl

theorem isPrim_const (n : ℕ) : IsPrim (Code.const n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [IsPrim, Code.const, isPrimB, Bool.true_and]; exact ih

theorem isPrim_curry {c : Code} (hc : IsPrim c) (n : ℕ) : IsPrim (Code.curry c n) := by
  simp only [IsPrim, Code.curry, isPrimB, Code.id, Bool.and_true, Bool.and_eq_true]
  exact ⟨hc, isPrim_const n⟩

/-- **Every primitive recursive function has a code without `rfind'`.** -/
theorem exists_primCode {g : ℕ → ℕ} (hg : Nat.Primrec g) :
    ∃ c : Code, IsPrim c ∧ c.eval = fun n => Part.some (g n) := by
  induction hg with
  | zero => exact ⟨.zero, rfl, rfl⟩
  | succ => exact ⟨.succ, rfl, rfl⟩
  | left => exact ⟨.left, rfl, rfl⟩
  | right => exact ⟨.right, rfl, rfl⟩
  | pair _ _ ihf ihg =>
    obtain ⟨cf, hf1, hf2⟩ := ihf
    obtain ⟨cg, hg1, hg2⟩ := ihg
    refine ⟨.pair cf cg, by simp [IsPrim, isPrimB, show isPrimB cf = true from hf1,
      show isPrimB cg = true from hg1], ?_⟩
    funext n
    simp [Code.eval, hf2, hg2, Seq.seq]
  | comp _ _ ihf ihg =>
    obtain ⟨cf, hf1, hf2⟩ := ihf
    obtain ⟨cg, hg1, hg2⟩ := ihg
    refine ⟨.comp cf cg, by simp [IsPrim, isPrimB, show isPrimB cf = true from hf1,
      show isPrimB cg = true from hg1], ?_⟩
    funext n
    simp [Code.eval, hf2, hg2]
  | @prec f g _ _ ihf ihg =>
    obtain ⟨cf, hf1, hf2⟩ := ihf
    obtain ⟨cg, hg1, hg2⟩ := ihg
    refine ⟨.prec cf cg, by simp [IsPrim, isPrimB, show isPrimB cf = true from hf1,
      show isPrimB cg = true from hg1], ?_⟩
    funext p
    simp only [Code.eval, Nat.unpaired, hf2, hg2]
    induction p.unpair.2 with
    | zero => rfl
    | succ y ih => dsimp only; rw [ih]; simp

/-- **The index set for primitive recursive families.** -/
def IdxP (c : Code) : Prop := IsPrim c ∧ ComputablePred (resT c)

theorem sigma3_idxP : Sigma3 IdxP :=
  (Sigma3.and_pi2 (Sig1P.of_primrecPred (Primrec.eq.comp primrec_isPrimB (Primrec.const true))).pi2
    sigma3_comp_resT).of_iff fun _ => Iff.rfl

/-- **Consequence 2 (Σ⁰₃-completeness), primitive recursive version.** The set of codes `c` of
primitive recursive functions for which mutation equivalence restricted to the family
`famT c = {B : Mat 38 | φ_c(⌜B⌝) = 1}` is recursive is Σ⁰₃-complete under many-one reductions. -/
theorem idxP_sigma3Complete : Sigma3Complete IdxP := by
  refine ⟨sigma3_idxP, fun q hq => ?_⟩
  obtain ⟨R, hR, hqR⟩ := hq
  obtain ⟨g, hg, hfam⟩ := hard_family R hR
  obtain ⟨c0, hp, hc0⟩ := exists_primCode (Primrec.nat_iff.1 hg)
  refine ⟨fun e => Code.curry c0 e, (Code.primrec₂_curry.comp (Primrec.const c0) Primrec.id).to_comp,
    fun e => ?_⟩
  rw [hqR e, IdxP, hfam c0 hc0 e]
  exact ⟨fun h => ⟨isPrim_curry hp e, h⟩, fun h => h.2⟩

/-! ### The same with natural-number indices -/

theorem Sigma3.comp {α β : Type*} [Primcodable α] [Primcodable β] {q : β → Prop} (h : Sigma3 q)
    {f : α → β} (hf : Primrec f) : Sigma3 fun x => q (f x) := by
  obtain ⟨M, hM, hq⟩ := h
  exact ⟨fun z => M (f z.1, z.2), hM.comp (Primrec.pair (hf.comp Primrec.fst) Primrec.snd), fun x => hq (f x)⟩

/-- `IdxP` on natural-number indices (`e ↦ φ_e` via the standard numbering of codes). -/
def IdxPN (e : ℕ) : Prop := IdxP (Denumerable.ofNat Code e)

/-- **Consequence 2, indices in `ℕ`.** -/
theorem idxPN_sigma3Complete : Sigma3Complete IdxPN := by
  refine ⟨sigma3_idxP.comp (Primrec.ofNat Code), fun q hq => ?_⟩
  obtain ⟨f, hf, hqf⟩ := (idxP_sigma3Complete.2 q hq)
  exact ⟨fun e => encode (f e), Computable.encode.comp hf, fun e => by simp [IdxPN, hqf e]⟩

end CEFam

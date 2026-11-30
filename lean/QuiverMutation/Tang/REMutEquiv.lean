import Mathlib.Computability.RE
import QuiverMutation.ReflClass
import QuiverMutation.Tang.IntPrimrec

/-!
# Mutation equivalence to a fixed quiver is r.e.

Milestone Q10 (second half) of `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.9.4.

* `instance : Primcodable (Mat N)` (as `Fin N → Fin N → ℤ`, `Primcodable.finArrow` twice); Track Q owns
  this instance (INTERFACE.md, BLUEPRINT-Q §0.1).
* `primrec_mutate`, `primrec_mutateSeq`.
* `mutEquivTest B₀ B n`: decode `n` as a pair (word, map `Fin N → Fin N`) and test bijectivity and the
  equation `mutateSeq ks B₀ = B_σ`.
* `rePred_mutEquiv : REPred (fun B => MutEquiv B₀ B)`, by unbounded search (`Nat.rfind`).
-/

namespace Tang

open QuiverMutation Encodable

/-- `Mat N` is `Fin N → Fin N → ℤ`. -/
instance instPrimcodableMat (N : ℕ) : Primcodable (Mat N) := Primcodable.finArrow

section MatPrimrec

variable {N : ℕ} {α : Type*} [Primcodable α]

/-- Entries of a primrec matrix at primrec indices. -/
theorem primrec_mat_entry {B : α → Mat N} {i j : α → Fin N} (hB : Primrec B) (hi : Primrec i)
    (hj : Primrec j) : Primrec fun a => B a (i a) (j a) :=
  Primrec.fin_app.comp (Primrec.fin_app.comp hB hi) hj

/-- A matrix-valued function is primrec if its entries are primrec in (argument, row, column). -/
theorem primrec_mat_of_entry {B : α → Mat N}
    (h : Primrec fun p : (α × Fin N) × Fin N => B p.1.1 p.1.2 p.2) : Primrec B :=
  Primrec.fin_curry.2 (Primrec.fin_curry.2 h)

end MatPrimrec

theorem primrec_mutate (N : ℕ) : Primrec₂ (fun (k : Fin N) (B : Mat N) => mutate k B) := by
  refine primrec_mat_of_entry (B := fun q : Fin N × Mat N => mutate q.1 q.2) ?_
  -- r = ((⟨k, B⟩, i), j)
  have hk : Primrec fun r : ((Fin N × Mat N) × Fin N) × Fin N => r.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hB : Primrec fun r : ((Fin N × Mat N) × Fin N) × Fin N => r.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hi : Primrec fun r : ((Fin N × Mat N) × Fin N) × Fin N => r.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec fun r : ((Fin N × Mat N) × Fin N) × Fin N => r.2 := Primrec.snd
  have hBij := primrec_mat_entry hB hi hj
  have hBik := primrec_mat_entry hB hi hk
  have hBkj := primrec_mat_entry hB hk hj
  have hc : PrimrecPred fun r : ((Fin N × Mat N) × Fin N) × Fin N => r.1.2 = r.1.1.1 ∨ r.2 = r.1.1.1 :=
    PrimrecPred.or (Primrec.eq.comp hi hk) (Primrec.eq.comp hj hk)
  have h := Primrec.ite hc (Primrec.int_neg hBij)
    (Primrec.int_sub (Primrec.int_add hBij (Primrec.int_mul (Primrec.int_pos hBik) (Primrec.int_pos hBkj)))
      (Primrec.int_mul (Primrec.int_pos (Primrec.int_neg hBik)) (Primrec.int_pos (Primrec.int_neg hBkj))))
  exact h.of_eq fun r => rfl

theorem primrec_mutateSeq (N : ℕ) :
    Primrec₂ (fun (ks : List (Fin N)) (B : Mat N) => mutateSeq ks B) := by
  have h := Primrec.list_foldl (f := fun p : List (Fin N) × Mat N => p.1) (g := fun p => p.2)
    (h := fun _ q => mutate q.2 q.1) Primrec.fst Primrec.snd
    ((primrec_mutate N).comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
  exact h.of_eq fun p => rfl

/-! ### The test and the search -/

/-- Decoding with the `Primcodable` structure of `List (Fin N) × (Fin N → Fin N)` (this differs from
the `Encodable` instance found by instance search for function types). -/
def decodeWP (N : ℕ) (n : ℕ) : Option (List (Fin N) × (Fin N → Fin N)) :=
  @decode (List (Fin N) × (Fin N → Fin N)) Primcodable.toEncodable n

/-- Encoding with the same structure. -/
def encodeWP (N : ℕ) (x : List (Fin N) × (Fin N → Fin N)) : ℕ :=
  @encode (List (Fin N) × (Fin N → Fin N)) Primcodable.toEncodable x

theorem decodeWP_encodeWP (N : ℕ) (x : List (Fin N) × (Fin N → Fin N)) :
    decodeWP N (encodeWP N x) = some x :=
  @encodek _ Primcodable.toEncodable x

/-- Decode `n` as `(ks, σ)` and test whether `σ` is bijective and `mutateSeq ks B₀ = B_σ`. -/
def mutEquivTest {N : ℕ} (B₀ B : Mat N) (n : ℕ) : Bool :=
  match decodeWP N n with
  | some (ks, σ) =>
    decide (Function.Bijective σ) && decide (mutateSeq ks B₀ = fun a b => B (σ a) (σ b))
  | none => false

theorem mutEquiv_iff_test {N : ℕ} (B₀ B : Mat N) : MutEquiv B₀ B ↔ ∃ n, mutEquivTest B₀ B n = true := by
  constructor
  · rintro ⟨ks, π, h⟩
    refine ⟨encodeWP N (ks, (π : Fin N → Fin N)), ?_⟩
    simp only [mutEquivTest, decodeWP_encodeWP, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨π.bijective, h⟩
  · rintro ⟨n, hn⟩
    unfold mutEquivTest at hn
    rcases hd : decodeWP N n with _ | ⟨ks, σ⟩
    · rw [hd] at hn; exact absurd hn (by simp)
    · rw [hd] at hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
      exact ⟨ks, Equiv.ofBijective σ hn.1, hn.2⟩

theorem primrec_mutEquivTest {N : ℕ} (B₀ : Mat N) :
    Primrec₂ (fun (B : Mat N) (n : ℕ) => mutEquivTest B₀ B n) := by
  -- the inner test, as a function of `(B, n)` and `(ks, σ)`
  have hbij : Primrec fun σ : Fin N → Fin N => decide (Function.Bijective σ) :=
    Primrec.dom_finite _
  -- the relabelled matrix `B_σ`
  have hrel : Primrec fun y : (Mat N × ℕ) × (List (Fin N) × (Fin N → Fin N)) =>
      ((fun a b => y.1.1 (y.2.2 a) (y.2.2 b)) : Mat N) := by
    refine primrec_mat_of_entry ?_
    have hσ : Primrec fun r : (((Mat N × ℕ) × (List (Fin N) × (Fin N → Fin N))) × Fin N) × Fin N =>
        r.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    exact primrec_mat_entry (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.fin_app.comp hσ (Primrec.snd.comp Primrec.fst)) (Primrec.fin_app.comp hσ Primrec.snd)
  have hseq : Primrec fun y : (Mat N × ℕ) × (List (Fin N) × (Fin N → Fin N)) =>
      mutateSeq y.2.1 B₀ :=
    (primrec_mutateSeq N).comp (Primrec.fst.comp Primrec.snd) (Primrec.const B₀)
  have heq : Primrec fun y : (Mat N × ℕ) × (List (Fin N) × (Fin N → Fin N)) =>
      decide (mutateSeq y.2.1 B₀ = fun a b => y.1.1 (y.2.2 a) (y.2.2 b)) :=
    PrimrecPred.decide (Primrec.eq.comp hseq hrel)
  have hg : Primrec₂ fun (p : Mat N × ℕ) (x : List (Fin N) × (Fin N → Fin N)) =>
      decide (Function.Bijective x.2) && decide (mutateSeq x.1 B₀ = fun a b => p.1 (x.2 a) (x.2 b)) :=
    (Primrec.and.comp (hbij.comp (Primrec.snd.comp Primrec.snd)) heq).to₂
  have h := Primrec.option_casesOn
    (o := fun p : Mat N × ℕ => decodeWP N p.2)
    (Primrec.decode.comp Primrec.snd) (Primrec.const false) hg
  refine h.of_eq fun p => ?_
  simp only [mutEquivTest]
  rcases decodeWP N p.2 with _ | ⟨ks, σ⟩ <;> rfl

/-- **Mutation equivalence to a fixed quiver is r.e.** -/
theorem rePred_mutEquiv {N : ℕ} (B₀ : Mat N) : REPred (fun B : Mat N => MutEquiv B₀ B) := by
  have hp : Partrec fun B : Mat N => Nat.rfind fun n => Part.some (mutEquivTest B₀ B n) :=
    Partrec.rfind (primrec_mutEquivTest B₀).to_comp.partrec₂
  refine (Partrec.dom_re hp).of_eq fun B => ?_
  rw [Nat.rfind_dom, mutEquiv_iff_test]
  constructor
  · rintro ⟨n, hn, -⟩
    exact ⟨n, Part.mem_some_iff.1 hn |>.symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, Part.mem_some_iff.2 hn.symm, fun _ => trivial⟩

end Tang

/-
Axiom check (`lean/scratch-Q10/Axioms.lean`, 2026-11-29): `primrec_mutate`, `primrec_mutateSeq`,
`mutEquiv_iff_test`, `rePred_mutEquiv` all depend on [propext, Classical.choice, Quot.sound].
`#eval mutEquivTest …` returns the expected values on small examples.
-/

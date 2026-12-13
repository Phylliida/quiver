import QuiverMutation.KDesc.BusyBeaver

/-!
# The distance/height criterion (COMPUTABLE-FAMILIES.md §1)

`docs/mutation-equivalence/COMPUTABLE-FAMILIES.md`, §1 "Distance/height criterion". Mutation
equivalence is up to relabelling (`MutEquiv`), paths may leave the input family. Inputs are
coded by Mathlib's `Primcodable` structure, and the "encoding length at most `s`" of the text is
`encode x ≤ s`.

Generic form (`distance_criterion`): a decidable domain `P` on a `Primcodable` type `α` of inputs,
with computable source and target maps `src tgt : α → Mat n`. Put
`R x :⟺ P x ∧ src x ∼ tgt x`. The following are equivalent:

1. `R` is decidable (`ComputablePred`);
2. a computable `F : α → ℕ` bounds the length of a connecting word for every YES input;
3. a computable `f : ℕ → ℕ` with: every YES input of code `≤ s` has a connecting word of length
   `≤ f s` (the formulation of the text);
4. as 2, with the *peak* `max |b_ij|` along some connecting path (`MutEquivBounded`);
5. as 3, with the peak;
6. non-equivalence on `P` is c.e. (`REPred`).

Specializations: `class_criterion` (fixed source `B₀`, arbitrary target: `[B₀]` is decidable iff
there is a computable distance bound in terms of the target iff a computable peak bound iff `[B₀]`
is co-c.e.), and `pairs_criterion` (decidable domains of pairs, e.g. `S × S`, `S × All`).

Proof: `1 → 2` searches the shortest word (`Computable.find`); `2 → 3`, `4 → 5` maximize over
codes `≤ s`; `2 → 4` uses the growth bound `|b'_ij| ≤ M + M²` per step from `matSize`; `4 → 2`
is the box shortening `KDesc.within_of_bounded`; `2 → 1` is bounded search
(`computablePred_within2`); `1 ↔ 6` is Post's theorem with the enumeration of words.
-/

namespace CEFam

open Encodable QuiverMutation KDesc
open _root_.Tang

variable {n : ℕ}

/-! ### Small computability helpers -/

section helpers
variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem cp_comp {p : β → Prop} (hp : ComputablePred p) {f : α → β} (hf : Computable f) :
    ComputablePred fun a => p (f a) := by
  obtain ⟨b, hb, rfl⟩ := ComputablePred.computable_iff.1 hp
  exact ComputablePred.computable_iff.2 ⟨b ∘ f, hb.comp hf, rfl⟩

theorem cp_and {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∧ q a := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.1 hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 hq
  exact ComputablePred.computable_iff.2 ⟨fun a => f a && g a, Primrec.and.to_comp.comp hf hg,
    by funext a; simp⟩

theorem cp_or {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∨ q a := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.1 hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.1 hq
  exact ComputablePred.computable_iff.2 ⟨fun a => f a || g a, Primrec.or.to_comp.comp hf hg,
    by funext a; simp⟩

/-- The maximum of `h` over all codes `≤ c` (non-codes count `0`). -/
def maxCode (h : α → ℕ) (c : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) ((decode (α := α) 0).elim 0 h)
    (fun y IH => max IH ((decode (α := α) (y+1)).elim 0 h)) c

theorem le_maxCode (h : α → ℕ) {x : α} {c : ℕ} (hc : encode x ≤ c) : h x ≤ maxCode h c := by
  induction c with
  | zero =>
    have hd : decode (α := α) 0 = some x := by rw [← encodek x]; congr 1; omega
    show h x ≤ (decode (α := α) 0).elim 0 h
    rw [hd]; rfl
  | succ c ih =>
    show h x ≤ max (maxCode h c) ((decode (α := α) (c+1)).elim 0 h)
    rcases Nat.lt_or_ge (encode x) (c+1) with h1|h1
    · exact (ih (by omega)).trans (le_max_left _ _)
    · have hd : decode (α := α) (c+1) = some x := by rw [← encodek x]; congr 1; omega
      rw [hd]; exact le_max_right _ _

theorem computable_maxCode {h : α → ℕ} (hh : Computable h) : Computable (maxCode h) := by
  have hd : Computable fun c : ℕ => (decode (α := α) c).elim 0 h :=
    (Computable.option_casesOn Computable.decode (Computable.const 0) (hh.comp Computable.snd).to₂).of_eq
      fun c => by cases decode (α := α) c <;> rfl
  have hstep : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) => max q.2 ((decode (α := α) (q.1+1)).elim 0 h) :=
    (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (hd.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  exact (Computable.nat_rec Computable.id (Computable.const _) hstep).of_eq fun c => rfl

end helpers

/-! ### Bounded-length equivalence with varying source -/

theorem primrec_withinTest2 :
    Primrec fun p : (Mat n × Mat n) × ℕ => withinTest p.1.1 (p.1.2, p.2) := by
  have hσ : ∀ σ : Fin n → Fin n, Primrec fun x : ((Mat n × Mat n) × ℕ) × List (Fin n) =>
      (decide (Function.Bijective σ) &&
        decide (mutateSeq x.2 x.1.1.1 = fun a b => x.1.1.2 (σ a) (σ b))) := by
    intro σ
    have hrel : Primrec fun x : ((Mat n × Mat n) × ℕ) × List (Fin n) =>
        ((fun a b => x.1.1.2 (σ a) (σ b)) : Mat n) :=
      primrec_mat_of_entry (primrec_mat_entry
        (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        ((Primrec.dom_finite σ).comp (Primrec.snd.comp Primrec.fst))
        ((Primrec.dom_finite σ).comp Primrec.snd))
    have hseq : Primrec fun x : ((Mat n × Mat n) × ℕ) × List (Fin n) => mutateSeq x.2 x.1.1.1 :=
      (primrec_mutateSeq n).comp Primrec.snd
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    exact Primrec.and.comp (Primrec.const _) (PrimrecPred.decide (Primrec.eq.comp hseq hrel))
  have hQ := primrec_exists_fintype _ hσ
  have h := Primrec.list_foldl (f := fun p : (Mat n × Mat n) × ℕ => wordsUpTo n p.2)
    (g := fun _ => false)
    (h := fun p (q : Bool × List (Fin n)) => q.1 || decide (∃ σ : Fin n → Fin n,
      (decide (Function.Bijective σ) &&
        decide (mutateSeq q.2 p.1.1 = fun a b => p.1.2 (σ a) (σ b))) = true))
    (primrec_wordsUpTo.comp Primrec.snd) (Primrec.const false)
    (Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hQ.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)))).to₂
  exact h.of_eq fun p => rfl

/-- `((B, B'), L) ↦ MutEquivWithin L B B'` is computable. -/
theorem computablePred_within2 :
    ComputablePred fun p : (Mat n × Mat n) × ℕ => MutEquivWithin p.2 p.1.1 p.1.2 := by
  classical
  refine ⟨inferInstance, (primrec_withinTest2 (n := n)).to_comp.of_eq fun p => ?_⟩
  exact Bool.eq_iff_iff.2 (by rw [withinTest_iff, decide_eq_true_iff])

/-! ### Growth of entries along a word -/

/-- One mutation step from the box `M` stays in the box `M + M²`. -/
def grow1 (M : ℕ) : ℕ := M + M * M

theorem corr_cases (x y : ℤ) :
    pos x * pos y - pos (-x) * pos (-y) = x * y ∨ pos x * pos y - pos (-x) * pos (-y) = 0 ∨
      pos x * pos y - pos (-x) * pos (-y) = -(x * y) := by
  unfold pos
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · left; rw [max_eq_left hx, max_eq_left hy, max_eq_right (by omega : -x ≤ 0),
      max_eq_right (by omega : -y ≤ 0)]; ring
  · right; left; rw [max_eq_right hy, max_eq_right (by omega : -x ≤ 0)]; ring
  · right; left; rw [max_eq_right hx, max_eq_right (by omega : -y ≤ 0)]; ring
  · right; right; rw [max_eq_right hx, max_eq_right hy, max_eq_left (by omega : 0 ≤ -x),
      max_eq_left (by omega : 0 ≤ -y)]; ring

theorem natAbs_corr_le (x y : ℤ) :
    (pos x * pos y - pos (-x) * pos (-y)).natAbs ≤ x.natAbs * y.natAbs := by
  rcases corr_cases x y with h|h|h <;> rw [h]
  · rw [Int.natAbs_mul]
  · simp
  · rw [Int.natAbs_neg, Int.natAbs_mul]

theorem inBox_mutate {M : ℕ} {A : Mat n} (h : InBox M A) (k : Fin n) :
    InBox (grow1 M) (mutate k A) := by
  intro a b
  unfold mutate grow1
  split
  · rw [Int.natAbs_neg]; exact (h a b).trans (Nat.le_add_right _ _)
  · rw [add_sub_assoc]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h a b) ?_)
    exact (natAbs_corr_le _ _).trans (Nat.mul_le_mul (h a k) (h k b))

theorem le_grow1 (M : ℕ) : M ≤ grow1 M := Nat.le_add_right _ _

theorem grow_mono (M : ℕ) {L L' : ℕ} (h : L ≤ L') : grow1^[L] M ≤ grow1^[L'] M := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_grow1 _)

theorem inBox_mutateSeq {M : ℕ} : ∀ (ks : List (Fin n)) {A : Mat n}, InBox M A →
    InBox (grow1^[ks.length] M) (mutateSeq ks A) := by
  intro ks
  induction ks generalizing M with
  | nil => intro A h; exact h
  | cons k ks ih =>
    intro A h
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ih (inBox_mutate h k)

theorem inBox_matSize (A : Mat n) : InBox (matSize A) A := by
  intro a b
  unfold matSize
  exact (Finset.single_le_sum (f := fun j => (A a j).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun i => ∑ j, (A i j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

/-- A word of length `≤ L` from `B` stays in the box `grow1^[L] (matSize B)`. -/
theorem bounded_of_within {L : ℕ} {B B' : Mat n} (h : MutEquivWithin L B B') :
    MutEquivBounded (grow1^[L] (matSize B)) B B' := by
  obtain ⟨ks, π, hl, he⟩ := h
  refine ⟨ks, π, he, fun i hi => ?_⟩
  have hb := inBox_mutateSeq (ks.take i) (inBox_matSize B)
  intro a b
  refine (hb a b).trans (grow_mono _ ?_)
  rw [List.length_take]; omega

theorem bounded_mono {M M' : ℕ} {B B' : Mat n} (h : MutEquivBounded M B B') (hM : M ≤ M') :
    MutEquivBounded M' B B' := by
  obtain ⟨ks, π, he, hb⟩ := h
  exact ⟨ks, π, he, fun i hi a b => (hb i hi a b).trans hM⟩

theorem within_mono {L L' : ℕ} {B B' : Mat n} (h : MutEquivWithin L B B') (hL : L ≤ L') :
    MutEquivWithin L' B B' := by
  obtain ⟨ks, π, hl, he⟩ := h
  exact ⟨ks, π, hl.trans hL, he⟩

theorem primrec_grow : Primrec₂ fun L M : ℕ => grow1^[L] M := by
  have hg : Primrec grow1 := by
    unfold grow1
    exact Primrec.nat_add.comp Primrec.id (Primrec.nat_mul.comp Primrec.id Primrec.id)
  exact (Primrec.nat_iterate (f := fun p : ℕ × ℕ => p.1) (g := fun p => p.2)
    (h := fun _ M => grow1 M) Primrec.fst Primrec.snd (hg.comp Primrec.snd).to₂).to₂

/-! ### The criterion -/

section criterion
variable {α : Type*} [Primcodable α]

/-- **Distance/height criterion** (COMPUTABLE-FAMILIES.md §1), generic form. For a decidable
domain `P` of inputs with computable source and target matrices, the restricted mutation
equivalence `R x :⟺ P x ∧ src x ∼ tgt x` is decidable iff it has a computable bound on the
length of connecting words (as a function of the input, or of an upper bound `s` on the code of
the input), iff it has such a bound on the peak entry along some connecting path, iff
non-equivalence on `P` is c.e. -/
theorem distance_criterion {P : α → Prop} (hP : ComputablePred P) {src tgt : α → Mat n}
    (hs : Computable src) (ht : Computable tgt) :
    List.TFAE [
      ComputablePred fun x => P x ∧ MutEquiv (src x) (tgt x),
      ∃ F : α → ℕ, Computable F ∧
        ∀ x, P x → MutEquiv (src x) (tgt x) → MutEquivWithin (F x) (src x) (tgt x),
      ∃ f : ℕ → ℕ, Computable f ∧ ∀ s x, encode x ≤ s →
        P x → MutEquiv (src x) (tgt x) → MutEquivWithin (f s) (src x) (tgt x),
      ∃ F : α → ℕ, Computable F ∧
        ∀ x, P x → MutEquiv (src x) (tgt x) → MutEquivBounded (F x) (src x) (tgt x),
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ s x, encode x ≤ s →
        P x → MutEquiv (src x) (tgt x) → MutEquivBounded (g s) (src x) (tgt x),
      REPred fun x => P x ∧ ¬ MutEquiv (src x) (tgt x)] := by
  classical
  -- bounded-length equivalence along the inputs is computable
  have hW : ComputablePred fun y : α × ℕ => MutEquivWithin y.2 (src y.1) (tgt y.1) :=
    cp_comp computablePred_within2 (Computable.pair (Computable.pair (hs.comp Computable.fst)
      (ht.comp Computable.fst)) Computable.snd)
  have hPW : ComputablePred fun y : α × ℕ => P y.1 ∧ MutEquivWithin y.2 (src y.1) (tgt y.1) :=
    cp_and (cp_comp hP Computable.fst) hW
  -- `R` is c.e.: search a word
  have hRre : REPred fun x => P x ∧ MutEquiv (src x) (tgt x) := by
    have hd : Computable₂ fun (x : α) (L : ℕ) => decide (P x ∧ MutEquivWithin L (src x) (tgt x)) :=
      hPW.decide.to₂
    have h : Partrec fun x => Nat.rfind fun L =>
        Part.some (decide (P x ∧ MutEquivWithin L (src x) (tgt x))) :=
      Partrec.rfind hd.partrec₂
    refine (Partrec.dom_re h).of_eq fun x => ?_
    simp only [Nat.rfind_dom, Part.mem_some_iff, Part.some_dom, implies_true, and_true,
      true_eq_decide_iff]
    constructor
    · rintro ⟨L, hp, hw⟩; exact ⟨hp, hw.mutEquiv⟩
    · rintro ⟨hp, ks, π, he⟩; exact ⟨ks.length, hp, ks, π, le_rfl, he⟩
  tfae_have 1 → 2 := by
    intro hR
    have hex : ∀ x, ∃ L, ¬ (P x ∧ MutEquiv (src x) (tgt x)) ∨
        MutEquivWithin L (src x) (tgt x) := by
      intro x
      by_cases h : P x ∧ MutEquiv (src x) (tgt x)
      · obtain ⟨ks, π, he⟩ := h.2; exact ⟨ks.length, Or.inr ⟨ks, π, le_rfl, he⟩⟩
      · exact ⟨0, Or.inl h⟩
    have hQ : ComputablePred fun y : α × ℕ => ¬ (P y.1 ∧ MutEquiv (src y.1) (tgt y.1)) ∨
        MutEquivWithin y.2 (src y.1) (tgt y.1) :=
      cp_or (cp_comp hR.not Computable.fst) hW
    refine ⟨fun x => Nat.find (hex x), Computable.find hQ hex, fun x hp he => ?_⟩
    exact (Nat.find_spec (hex x)).resolve_left (not_not.mpr ⟨hp, he⟩)
  tfae_have 2 → 3 := by
    rintro ⟨F, hF, hb⟩
    refine ⟨maxCode F, computable_maxCode hF, fun s x hx hp he => ?_⟩
    exact within_mono (hb x hp he) (le_maxCode F hx)
  tfae_have 3 → 2 := by
    rintro ⟨f, hf, hb⟩
    exact ⟨fun x => f (encode x), hf.comp Computable.encode, fun x => hb _ x le_rfl⟩
  tfae_have 2 → 4 := by
    rintro ⟨F, hF, hb⟩
    refine ⟨fun x => grow1^[F x] (matSize (src x)),
      primrec_grow.to_comp.comp hF (primrec_matSize.to_comp.comp hs), fun x hp he => ?_⟩
    exact bounded_of_within (hb x hp he)
  tfae_have 4 → 5 := by
    rintro ⟨F, hF, hb⟩
    refine ⟨maxCode F, computable_maxCode hF, fun s x hx hp he => ?_⟩
    exact bounded_mono (hb x hp he) (le_maxCode F hx)
  tfae_have 5 → 4 := by
    rintro ⟨g, hg, hb⟩
    exact ⟨fun x => g (encode x), hg.comp Computable.encode, fun x => hb _ x le_rfl⟩
  tfae_have 4 → 2 := by
    rintro ⟨F, hF, hb⟩
    have hpow : Primrec fun M : ℕ => (2 * M + 1) ^ (n * n) :=
      (primrec_pow_const (n * n)).comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1))
    exact ⟨fun x => (2 * F x + 1) ^ (n * n), hpow.to_comp.comp hF,
      fun x hp he => within_of_bounded (hb x hp he)⟩
  tfae_have 2 → 1 := by
    rintro ⟨F, hF, hb⟩
    refine (cp_comp hPW (Computable.pair Computable.id hF)).of_eq fun x => ?_
    exact ⟨fun h => ⟨h.1, h.2.mutEquiv⟩, fun h => ⟨h.1, hb x h.1 h.2⟩⟩
  tfae_have 1 → 6 := by
    intro hR
    exact (cp_and hP hR.not).to_re.of_eq fun x =>
      ⟨fun ⟨hp, hn⟩ => ⟨hp, fun h => hn ⟨hp, h⟩⟩, fun ⟨hp, hn⟩ => ⟨hp, fun h => hn h.2⟩⟩
  tfae_have 6 → 1 := by
    intro h6
    refine ComputablePred.computable_iff_re_compl_re'.2 ⟨hRre, ?_⟩
    have h : Partrec fun x => cond (decide (P x))
        (Part.assert (P x ∧ ¬ MutEquiv (src x) (tgt x)) fun _ => Part.some ())
        (Part.some ()) :=
      Partrec.cond hP.decide h6 (Computable.const ()).partrec
    refine h.of_eq fun x => ?_
    by_cases hp : P x
    · ext a; simp [hp]
    · ext a; simp [hp]
  tfae_finish

end criterion

/-- **[B₀] is decidable iff a computable distance/peak bound exists iff [B₀] is co-c.e.**
(COMPUTABLE-FAMILIES.md §1, the one-sided domain `{B₀} × All`). The bounds are in terms of the
target `B` itself, or of an upper bound `s` on its code. -/
theorem class_criterion (B₀ : Mat n) :
    List.TFAE [
      ComputablePred fun B : Mat n => MutEquiv B₀ B,
      ∃ F : Mat n → ℕ, Computable F ∧ ∀ B, MutEquiv B₀ B → MutEquivWithin (F B) B₀ B,
      ∃ f : ℕ → ℕ, Computable f ∧ ∀ s B, encode B ≤ s → MutEquiv B₀ B → MutEquivWithin (f s) B₀ B,
      ∃ F : Mat n → ℕ, Computable F ∧ ∀ B, MutEquiv B₀ B → MutEquivBounded (F B) B₀ B,
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ s B, encode B ≤ s → MutEquiv B₀ B → MutEquivBounded (g s) B₀ B,
      REPred fun B : Mat n => ¬ MutEquiv B₀ B] := by
  have h := distance_criterion (α := Mat n) (P := fun _ => True)
    (ComputablePred.computable_iff.2 ⟨fun _ => true, Computable.const _, by funext; simp⟩)
    (src := fun _ => B₀) (tgt := id) (Computable.const _) Computable.id
  simpa only [true_and, forall_const, id] using h

/-- The criterion for a decidable domain `S` of pairs (e.g. `S × S` or `S × All`). -/
theorem pairs_criterion {P : Mat n × Mat n → Prop} (hP : ComputablePred P) :
    List.TFAE [
      ComputablePred fun x : Mat n × Mat n => P x ∧ MutEquiv x.1 x.2,
      ∃ F : Mat n × Mat n → ℕ, Computable F ∧
        ∀ x, P x → MutEquiv x.1 x.2 → MutEquivWithin (F x) x.1 x.2,
      ∃ f : ℕ → ℕ, Computable f ∧ ∀ s x, encode x ≤ s →
        P x → MutEquiv x.1 x.2 → MutEquivWithin (f s) x.1 x.2,
      ∃ F : Mat n × Mat n → ℕ, Computable F ∧
        ∀ x, P x → MutEquiv x.1 x.2 → MutEquivBounded (F x) x.1 x.2,
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ s x, encode x ≤ s →
        P x → MutEquiv x.1 x.2 → MutEquivBounded (g s) x.1 x.2,
      REPred fun x : Mat n × Mat n => P x ∧ ¬ MutEquiv x.1 x.2] :=
  distance_criterion hP Computable.fst Computable.snd

end CEFam

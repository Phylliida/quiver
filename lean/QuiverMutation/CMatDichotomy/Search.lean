import QuiverMutation.KDesc.BusyBeaver

/-!
# Bounded searches over integer matrices

Computability plumbing for the C-matrix dichotomy (`CMatDichotomy/Dichotomy.lean`,
`docs/formalization-survey/misc/PLAN.md`).

* `allFuns S k`: all functions `Fin k → β` with values in the list `S` (primrec in `S`, `primrec_allFuns`);
* `boxList M`: all integer `n × n` matrices with entries in `[-M, M]` (`mem_boxList`, `primrec_boxList`);
* `computable_any`, `computablePred_exists_mem`: a computable predicate searched over a computable list;
* `computablePred_exists_fintype`: a finite existential of computable predicates;
* `primrec_relabel`, `primrec_relabelCols`.
-/

namespace CMatDichotomy

open QuiverMutation Tang KDesc

variable {n : ℕ}

/-! ### All functions with values in a list -/

/-- All functions `Fin k → β` with values in the list `S`. -/
def allFuns {β : Type*} (S : List β) : (k : ℕ) → List (Fin k → β)
  | 0 => [Fin.elim0]
  | k + 1 => (allFuns S k).flatMap fun g => S.map fun b => Fin.cons b g

theorem mem_allFuns {β : Type*} (S : List β) : ∀ {k : ℕ} (g : Fin k → β), g ∈ allFuns S k ↔ ∀ i, g i ∈ S
  | 0, g => by
    simp only [allFuns, List.mem_singleton, IsEmpty.forall_iff, iff_true]
    funext i; exact i.elim0
  | k + 1, g => by
    simp only [allFuns, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨g', hg', b, hb, rfl⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hb
      · simpa using (mem_allFuns S g').1 hg' j
    · intro h
      refine ⟨Fin.tail g, (mem_allFuns S _).2 fun j => h j.succ, g 0, h 0, ?_⟩
      exact Fin.cons_self_tail g

section Primrec

variable {β : Type*} [Primcodable β]

theorem primrec_fin_cons {k : ℕ} :
    Primrec fun p : β × (Fin k → β) => (Fin.cons p.1 p.2 : Fin (k + 1) → β) := by
  refine Primrec.fin_curry.2 (Primrec₂.swap (f := fun (i : Fin (k + 1)) (p : β × (Fin k → β)) =>
    (Fin.cons p.1 p.2 : Fin (k + 1) → β) i) (Primrec.fin_curry₁.2 fun i => ?_))
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Primrec.fst.of_eq fun p => by simp
  · exact (Primrec.fin_app.comp Primrec.snd (Primrec.const j)).of_eq fun p => by simp

theorem primrec_allFuns : ∀ k : ℕ, Primrec fun S : List β => allFuns S k
  | 0 => Primrec.const _
  | k + 1 => by
    have hin : Primrec₂ fun (S : List β) (g : Fin k → β) =>
        S.map fun b => (Fin.cons b g : Fin (k + 1) → β) :=
      Primrec.list_map Primrec.fst
        ((primrec_fin_cons.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂)
    exact (Primrec.list_flatMap (primrec_allFuns k) hin).of_eq fun S => rfl

end Primrec

/-! ### The box of integer matrices -/

/-- The integers in `[-M, M]`. -/
def boxVals (M : ℕ) : List ℤ := (List.range (2 * M + 1)).map fun i : ℕ => (i : ℤ) - (M : ℤ)

theorem mem_boxVals {M : ℕ} {z : ℤ} : z ∈ boxVals M ↔ z.natAbs ≤ M := by
  simp only [boxVals, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨(z + M).toNat, by omega, by omega⟩

theorem primrec_boxVals : Primrec boxVals :=
  Primrec.list_map (Primrec.list_range.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)))
    (primrec_int_natSub.comp Primrec.snd Primrec.fst).to₂

/-- All integer `n × n` matrices with entries in `[-M, M]`. -/
def boxList (n : ℕ) (M : ℕ) : List (Mat n) := allFuns (allFuns (boxVals M) n) n

theorem mem_boxList {M : ℕ} {C : Mat n} : C ∈ boxList n M ↔ InBox M C :=
  (mem_allFuns _ (C : Fin n → Fin n → ℤ)).trans
    (forall_congr' fun _ => (mem_allFuns _ _).trans (forall_congr' fun _ => mem_boxVals))

theorem primrec_boxList : Primrec (boxList n) :=
  (primrec_allFuns n).comp ((primrec_allFuns n).comp primrec_boxVals)

/-! ### Searching a computable list -/

section Search

variable {α β : Type*} [Primcodable α] [Primcodable β]

omit [Primcodable β] in
/-- The index-recursion used for `computable_any`. -/
lemma natRec_any_iff (l : List β) (p : β → Bool) : ∀ k : ℕ,
    (Nat.rec (motive := fun _ => Bool) false
      (fun y IH => IH || Option.elim l[y]? false p) k) = true ↔
      ∃ i < k, ∃ b, l[i]? = some b ∧ p b = true
  | 0 => by simp
  | k + 1 => by
    simp only [Bool.or_eq_true, natRec_any_iff l p k]
    constructor
    · rintro (⟨i, hi, b, h1, h2⟩ | h)
      · exact ⟨i, by omega, b, h1, h2⟩
      · cases e : l[k]? with
        | none => simp [e] at h
        | some b => exact ⟨k, by omega, b, e, by simpa [e] using h⟩
    · rintro ⟨i, hi, b, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact Or.inl ⟨i, hi, b, h1, h2⟩
      · exact Or.inr (by simp [h1, h2])

omit [Primcodable β] in
lemma any_eq_natRec (l : List β) (p : β → Bool) :
    l.any p = Nat.rec (motive := fun _ => Bool) false
      (fun y IH => IH || Option.elim l[y]? false p) l.length := by
  apply Bool.eq_iff_iff.2
  rw [natRec_any_iff, List.any_eq_true]
  constructor
  · rintro ⟨b, hb, hp⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hb
    exact ⟨i, (List.getElem?_eq_some_iff.1 hi).1, b, hi, hp⟩
  · rintro ⟨i, -, b, hi, hp⟩
    exact ⟨b, List.mem_iff_getElem?.2 ⟨i, hi⟩, hp⟩

/-- `List.any` of a computable predicate over a computable list is computable. -/
theorem computable_any {L : α → List β} {t : α → β → Bool} (hL : Computable L) (ht : Computable₂ t) :
    Computable fun a => (L a).any (t a) := by
  have ho : Computable fun q : α × (ℕ × Bool) => (L q.1)[q.2.1]? :=
    Computable.list_getElem?.comp (hL.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have hel : Computable fun q : α × (ℕ × Bool) => Option.elim (L q.1)[q.2.1]? false (t q.1) :=
    (Computable.option_casesOn ho (Computable.const false)
      (ht.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂).of_eq fun q => by
        cases (L q.1)[q.2.1]? <;> rfl
  have hh : Computable₂ fun (a : α) (q : ℕ × Bool) => q.2 || Option.elim (L a)[q.1]? false (t a) :=
    (Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd) hel).to₂
  exact (Computable.nat_rec (Computable.list_length.comp hL) (Computable.const false) hh).of_eq
    fun a => (any_eq_natRec (L a) (t a)).symm

/-- **A computable predicate searched over a computable list is computable.** -/
theorem computablePred_exists_mem {L : α → List β} (hL : Computable L) {R : α → β → Prop}
    (hR : ComputablePred fun p : α × β => R p.1 p.2) :
    ComputablePred fun a => ∃ b ∈ L a, R a b := by
  obtain ⟨D, hD⟩ := hR
  refine ComputablePred.computable_iff.2
    ⟨fun a => (L a).any fun b => @decide (R a b) (D (a, b)), computable_any hL hD.to₂, ?_⟩
  funext a
  apply propext
  simp only [List.any_eq_true, decide_eq_true_eq]

/-- **A finite existential of computable predicates is computable.** -/
theorem computablePred_exists_fintype {γ : Type*} [Fintype γ] {R : α → γ → Prop}
    (h : ∀ c, ComputablePred fun a => R a c) : ComputablePred fun a => ∃ c, R a c := by
  classical
  have hl : ∀ l : List γ, ComputablePred fun a => ∃ c ∈ l, R a c := by
    intro l
    induction l with
    | nil => exact ⟨inferInstance, (Computable.const false).of_eq fun a => by simp⟩
    | cons c l ih =>
      obtain ⟨D, hD⟩ := h c
      obtain ⟨D', hD'⟩ := ih
      refine ComputablePred.computable_iff.2
        ⟨fun a => @decide (R a c) (D a) || @decide (∃ c ∈ l, R a c) (D' a),
          Primrec.or.to_comp.comp hD hD', ?_⟩
      funext a
      apply propext
      simp only [List.mem_cons, exists_eq_or_imp, Bool.or_eq_true, decide_eq_true_eq]
  obtain ⟨D, hD⟩ := hl Finset.univ.toList
  refine ⟨fun a => decidable_of_iff _ (show (∃ c ∈ Finset.univ.toList, R a c) ↔ ∃ c, R a c by simp),
    hD.of_eq fun a => ?_⟩
  exact Bool.eq_iff_iff.2 (by simp)

end Search

/-! ### Relabelling is primitive recursive -/

/-- Relabel the columns of `C` by `π` (rows fixed): column `a` of the result is column `π a` of `C`. -/
def relabelCols (π : Equiv.Perm (Fin n)) (C : Mat n) : Mat n := fun i a => C i (π a)

theorem primrec_relabel (π : Equiv.Perm (Fin n)) : Primrec (relabel π : Mat n → Mat n) :=
  primrec_mat_of_entry ((primrec_mat_entry (Primrec.fst.comp Primrec.fst)
    ((Primrec.dom_finite π).comp (Primrec.snd.comp Primrec.fst)) ((Primrec.dom_finite π).comp Primrec.snd)).of_eq
      fun _ => rfl)

theorem primrec_relabelCols (π : Equiv.Perm (Fin n)) : Primrec (relabelCols π : Mat n → Mat n) :=
  primrec_mat_of_entry ((primrec_mat_entry (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
    ((Primrec.dom_finite π).comp Primrec.snd)).of_eq fun _ => rfl)

end CMatDichotomy

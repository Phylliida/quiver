import QuiverMutation.SimpleDesc.PhaseRule
import QuiverMutation.SimpleDesc.Basic

/-!
# PHASE: generic invariants of the procedures

Every procedure of a phase changes the total `W` only by *elementary actions*: a simple firing at a label of `S`
followed by a height check (`c.chk (c.fire W i)`), and an affine operation on a component `comp G A j` whose growth
vector vanishes under `G` (`affOp`). `POk P Q A o` says that an outcome `o` satisfies the invariant `P A` (continue,
reset) or the end condition `Q` (stop). If the elementary actions preserve the invariant, so does every procedure
(`phase_ok`, `callLoop_ok`). The occupied set `A` is tracked for the invariant only.

Also: the components `comp G A j` (`comp_subset`, `comp_closed`, `mem_comp_path`) and the support of the growth vector
(`GrowOK`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

/-! ### Outcome predicates -/

/-- `o` satisfies the invariant `P A` (continue), the reset condition `R` at the final occupied set (reset), or the
end condition `Q` (stop). -/
def POk (P R : Finset (Fin n) → Vec n → Prop) (Q : Vec n → ℤ → Prop) (A : Finset (Fin n)) : PO n → Prop
  | .cont W => P A W
  | .reset W A' => R A' W
  | .stop W ε => Q W ε
  | .rej => True
  | .oof => True

lemma POk.bind {P R : Finset (Fin n) → Vec n → Prop} {Q : Vec n → ℤ → Prop} {A A' : Finset (Fin n)} {o : PO n}
    {f : Vec n → PO n} (ho : POk P R Q A o) (hf : ∀ W, P A W → POk P R Q A' (f W)) :
    POk P R Q A' (o.bind f) := by
  cases o with
  | cont W => exact hf W ho
  | stop W ε => exact ho
  | reset W A'' => exact ho
  | rej => trivial
  | oof => trivial

/-! ### Components -/

section Comp

variable (G : Mat n) (A : Finset (Fin n))

lemma reachStep_sup (R : Finset (Fin n)) : R ⊆ reachStep G A R := subset_union_left

lemma iterate_mono (R : Finset (Fin n)) : ∀ k, R ⊆ (reachStep G A)^[k] R
  | 0 => fun _ h => h
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (iterate_mono R k).trans (reachStep_sup G A _)

lemma iterate_le (R : Finset (Fin n)) {k l : ℕ} (hkl : k ≤ l) :
    (reachStep G A)^[k] R ⊆ (reachStep G A)^[l] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkl
  rw [add_comm, Function.iterate_add_apply]
  exact iterate_mono G A _ m

lemma iterate_subset {R : Finset (Fin n)} (hR : R ⊆ A) : ∀ k, (reachStep G A)^[k] R ⊆ A
  | 0 => hR
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact union_subset (iterate_subset hR k) (filter_subset _ _)

/-- After `n` steps the reach set is a fixed point. -/
lemma iterate_fixed (R : Finset (Fin n)) :
    reachStep G A ((reachStep G A)^[n] R) = (reachStep G A)^[n] R := by
  by_contra hne
  have hstrict : ∀ k ≤ n, (reachStep G A)^[k] R ⊂ (reachStep G A)^[k + 1] R := by
    intro k hk
    refine ssubset_of_subset_of_ne (by rw [Function.iterate_succ_apply']; exact reachStep_sup G A _) ?_
    intro heq
    apply hne
    have hfix : ∀ m, (reachStep G A)^[k + m] R = (reachStep G A)^[k] R := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [← add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' (reachStep G A),
          ← heq]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [← Function.iterate_succ_apply' (reachStep G A), show (k + m).succ = k + (m + 1) by omega, hfix, hfix]
  have hcard : ∀ k ≤ n + 1, k ≤ ((reachStep G A)^[k] R).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := card_lt_card (hstrict k (by omega))
      have := ih (by omega)
      omega
  have h1 := hcard (n + 1) le_rfl
  have h2 := card_le_univ ((reachStep G A)^[n + 1] R)
  rw [Fintype.card_fin] at h2
  omega

lemma comp_subset {j : Fin n} (hj : j ∈ A) : comp G A j ⊆ A :=
  iterate_subset G A (singleton_subset_iff.2 hj) n

lemma self_mem_comp (j : Fin n) : j ∈ comp G A j :=
  iterate_mono G A {j} n (mem_singleton_self j)

/-- `comp` is closed under adjacency inside `A`. -/
lemma comp_closed {j l m : Fin n} (hm : m ∈ comp G A j) (hl : l ∈ A) (hlm : G l m ≠ 0) :
    l ∈ comp G A j := by
  unfold comp
  rw [← iterate_fixed G A]
  exact mem_union_right _ (mem_filter.2 ⟨hl, m, hm, hlm⟩)

/-- Every member of `comp G A j` is joined to `j` by a path inside `comp G A j` (for symmetric `G`). -/
lemma mem_comp_path (hsym : ∀ a b, G a b = G b a) {j l : Fin n} (hl : l ∈ comp G A j) :
    Relation.ReflTransGen (fun a b : comp G A j => G a b ≠ 0) ⟨j, self_mem_comp G A j⟩ ⟨l, hl⟩ := by
  have key : ∀ k (hk : k ≤ n), ∀ l (hl : l ∈ (reachStep G A)^[k] {j}),
      Relation.ReflTransGen (fun a b : comp G A j => G a b ≠ 0) ⟨j, self_mem_comp G A j⟩
        ⟨l, iterate_le G A {j} hk hl⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ l hl
      have : l = j := by simpa using hl
      subst this
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk l hl
      rw [Function.iterate_succ_apply'] at hl
      rcases mem_union.1 hl with h | h
      · exact ih (by omega) l h
      · obtain ⟨-, m, hm, hlm⟩ := mem_filter.1 h
        refine (ih (by omega) m hm).tail ?_
        show G m l ≠ 0
        rwa [hsym]
  exact key n le_rfl l hl

end Comp

/-! ### The growth vector's support -/

/-- The occupied set lies in `S`, the growth vector is `≥ 1` on it and `0` off it. -/
structure GrowOK (c : Ctx n) (A : Finset (Fin n)) (b : Vec n) : Prop where
  inS : ∀ l ∈ A, c.inS l
  pos : ∀ l ∈ A, 1 ≤ b l
  zero : ∀ l, l ∉ A → b l = 0

lemma growLoop_ok {G : Mat n} {A : Finset (Fin n)} :
    ∀ (k : ℕ) (b b' : Vec n), (∀ l ∈ A, 1 ≤ b l) → (∀ l, l ∉ A → b l = 0) →
      growLoop G A k b = .ok b' → (∀ l ∈ A, 1 ≤ b' l) ∧ (∀ l, l ∉ A → b' l = 0)
  | 0, _, _, _, _, h => by simp [growLoop] at h
  | k + 1, b, b', h1, h0, h => by
    unfold growLoop at h
    split at h
    · simp only [GO.ok.injEq] at h; subst h; exact ⟨h1, h0⟩
    · rename_i l hl
      have hlA : l ∈ A := by
        have := List.find?_some hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      split_ifs at h
      refine growLoop_ok k _ b' (fun m hm => ?_) (fun m hm => ?_) h
      · have := h1 m hm
        simp only [Pi.add_apply, ev, Pi.single_apply]
        split_ifs <;> omega
      · have hml : m ≠ l := fun e => hm (e ▸ hlA)
        simp [ev, hml, h0 m hm]

lemma GrowOK.insert {c : Ctx n} {A : Finset (Fin n)} {b b' : Vec n} {j : Fin n} (hG : GrowOK c A b)
    (hj : c.inS j) {k : ℕ} (h : growLoop c.G (insert j A) k (Function.update b j 1) = .ok b') :
    GrowOK c (insert j A) b' := by
  obtain ⟨h1, h0⟩ := growLoop_ok k _ b' (fun l hl => by
      rcases mem_insert.1 hl with rfl | hl
      · simp
      · by_cases hlj : l = j
        · subst hlj; simp
        · rw [Function.update_of_ne hlj]; exact hG.pos l hl)
    (fun l hl => by
      have hlj : l ≠ j := fun e => hl (e ▸ mem_insert_self _ _)
      rw [Function.update_of_ne hlj]
      exact hG.zero l (fun h => hl (mem_insert_of_mem h))) h
  exact ⟨fun l hl => by rcases mem_insert.1 hl with rfl | hl; exacts [hj, hG.inS l hl], h1, h0⟩

lemma GrowOK.empty (c : Ctx n) : GrowOK c ∅ 0 := ⟨by simp, by simp, by simp⟩

lemma insertAll_ok {c : Ctx n} {F : Fuel} :
    ∀ (l : List (Fin n)) (A : Finset (Fin n)) (b b' : Vec n), GrowOK c A b → (∀ i ∈ l, c.inS i) →
      c.insertAll F l A b = .ok b' → GrowOK c (A ∪ l.toFinset) b'
  | [], A, b, b', hG, _, h => by simp only [Ctx.insertAll, GO.ok.injEq] at h; subst h; simpa using hG
  | j :: l, A, b, b', hG, hl, h => by
    unfold Ctx.insertAll at h
    split at h
    · rename_i b₁ hb₁
      have hG₁ := hG.insert (hl j (List.mem_cons_self ..)) hb₁
      have := insertAll_ok l _ b₁ b' hG₁ (fun i hi => hl i (List.mem_cons_of_mem _ hi)) h
      have e : A ∪ (j :: l).toFinset = insert j A ∪ l.toFinset := by
        rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union]
      rw [e]; exact this
    · exact absurd h (by simp)
    · exact absurd h (by simp)

/-! ### Generic procedure invariants -/

section Generic

variable (c : Ctx n) (F : Fuel) (P R : Finset (Fin n) → Vec n → Prop) (Q : Vec n → ℤ → Prop)

/-- The elementary actions preserve the invariant. -/
structure ElemOK : Prop where
  /-- A simple firing at a label of `S`, then a height check; the label becomes occupied. -/
  fire : ∀ A W i, P A W → c.inS i → POk P R Q (insert i A) (c.chk (c.fire W i))
  /-- An affine operation on a component with vanishing growth vector. -/
  aff : ∀ A b W j, P A W → GrowOK c A b → j ∈ A → (∀ l ∈ comp c.G A j, gb c.G b l = 0) →
    POk P R Q A (c.affOp (comp c.G A j) (Ctx.marks (comp c.G A j) b) F.corr W)
  /-- The call ends exhausted. -/
  stop : ∀ A W, P A W → Q W 1
  /-- An indefinite insertion in the enlargement. -/
  indef : ∀ A b W j, P (insert j A) W → GrowOK c A b → c.inS j →
    growLoop c.G (insert j A) F.grow (Function.update b j 1) = .indef → R (insert j A) W
  /-- An indefinite set after the sweep. -/
  indef₀ : ∀ W W₁, P (c.posList W).toFinset W₁ → c.insertAll F (c.posList W) ∅ 0 = .indef →
    R (c.posList W).toFinset W₁

variable {c F P R Q}

lemma sweep_ok (hE : ElemOK c F P R Q) :
    ∀ (l : List (Fin n)) (A : Finset (Fin n)) (W : Vec n), (∀ i ∈ l, c.inS i) → P A W →
      POk P R Q (A ∪ l.toFinset) (c.sweep l W)
  | [], A, W, _, hP => by simpa [Ctx.sweep, POk] using hP
  | i :: l, A, W, hl, hP => by
    unfold Ctx.sweep
    refine (hE.fire A W i hP (hl i (List.mem_cons_self ..))).bind fun W' hW' => ?_
    have := sweep_ok hE l (insert i A) W' (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hW'
    have e : A ∪ (i :: l).toFinset = insert i A ∪ l.toFinset := by
      rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union]
    rw [e]; exact this

lemma pdSort_ok (hE : ElemOK c F P R Q) {A C : Finset (Fin n)} (hCA : C ⊆ A) (hCS : ∀ l ∈ C, c.inS l) :
    ∀ (k : ℕ) (W : Vec n), P A W → POk P R Q A (c.pdSort C k W)
  | 0, W, _ => trivial
  | k + 1, W, hP => by
    unfold Ctx.pdSort
    split
    · exact hP
    · rename_i l hl
      have hlC : l ∈ C := by
        have := List.find?_some hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      have h := hE.fire A W l hP (hCS l hlC)
      rw [insert_eq_of_mem (hCA hlC)] at h
      exact h.bind fun W' hW' => pdSort_ok hE hCA hCS k W' hW'

lemma sortComp_ok (hE : ElemOK c F P R Q) {A : Finset (Fin n)} {b W : Vec n} {j : Fin n} (hG : GrowOK c A b)
    (hj : j ∈ A) (hP : P A W) : POk P R Q A (c.sortComp F (comp c.G A j) b W) := by
  unfold Ctx.sortComp
  split_ifs with haff
  · exact hE.aff A b W j hP hG hj haff
  · exact pdSort_ok hE (comp_subset _ _ hj) (fun l hl => hG.inS l (comp_subset _ _ hj hl)) _ W hP

lemma sortAll_ok (hE : ElemOK c F P R Q) {A : Finset (Fin n)} {b : Vec n} (hG : GrowOK c A b) :
    ∀ (l : List (Fin n)) (W : Vec n), (∀ j ∈ l, j ∈ A) → P A W → POk P R Q A (c.sortAll F A b l W)
  | [], W, _, hP => hP
  | j :: l, W, hl, hP => by
    unfold Ctx.sortAll
    exact (sortComp_ok hE hG (hl j (List.mem_cons_self ..)) hP).bind fun W' hW' =>
      sortAll_ok hE hG l W' (fun i hi => hl i (List.mem_cons_of_mem _ hi)) hW'

lemma chooseJ_spec {A : Finset (Fin n)} {W : Vec n} {j : Fin n} (h : c.chooseJ A W = some j) :
    c.inS j ∧ j ∉ A ∧ 0 < c.p W j := by
  unfold Ctx.chooseJ at h
  split at h
  · rename_i j' hj'
    simp only [Option.some.injEq] at h; subst h
    have := List.find?_some hj'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2⟩
  · have := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩

lemma enlarge_ok (hE : ElemOK c F P R Q) :
    ∀ (k : ℕ) (A : Finset (Fin n)) (b W : Vec n), GrowOK c A b → P A W →
      ∀ A₀, POk P R Q A₀ (c.enlarge F k A b W)
  | 0, _, _, _, _, _, _ => trivial
  | k + 1, A, b, W, hG, hP, A₀ => by
    unfold Ctx.enlarge
    split
    · exact hE.stop A W hP
    · rename_i j hj
      obtain ⟨hjS, -, -⟩ := chooseJ_spec hj
      refine (hE.fire A W j hP hjS).bind fun W₁ hW₁ => ?_
      split
      · trivial
      · rename_i hgi
        exact hE.indef A b W₁ j hW₁ hG hjS hgi
      · rename_i b' hb'
        have hG' := hG.insert hjS hb'
        exact (sortComp_ok hE hG' (mem_insert_self j A) hW₁).bind fun W₂ hW₂ =>
          enlarge_ok hE k (insert j A) b' W₂ hG' hW₂ A₀

lemma posList_inS {W : Vec n} {i : Fin n} (hi : i ∈ c.posList W) : c.inS i := by
  unfold Ctx.posList at hi
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact hi.2.1

/-- **A phase preserves the invariant.** -/
lemma phase_ok (hE : ElemOK c F P R Q) {W : Vec n} (hP : P ∅ W) : ∃ A, POk P R Q A (c.phase F W) := by
  unfold Ctx.phase
  split_ifs with h0
  · exact ⟨∅, hE.stop ∅ W hP⟩
  · have hsw := sweep_ok hE (c.posList W) ∅ W (fun i hi => posList_inS hi) hP
    rw [empty_union] at hsw
    refine ⟨(c.posList W).toFinset, hsw.bind fun W₁ hW₁ => ?_⟩
    split
    · trivial
    · rename_i hi; exact hE.indef₀ W W₁ hW₁ hi
    · rename_i b hb
      have hG : GrowOK c (c.posList W).toFinset b := by
        have := insertAll_ok _ ∅ 0 b (GrowOK.empty c) (fun i hi => posList_inS hi) hb
        simpa using this
      have hsa := sortAll_ok hE hG (c.posList W) W₁ (fun j hj => List.mem_toFinset.2 hj) hW₁
      exact hsa.bind fun W₂ hW₂ => enlarge_ok hE F.enl _ b W₂ hG hW₂ _

/-- Outcome predicate of a call. -/
def COk (Q : Vec n → ℤ → Prop) : Ctx.CO n → Prop
  | .ok W ε => Q W ε
  | .rej => True
  | .oof => True

/-- **A call preserves the invariant**, if a reset state starts a valid phase. -/
lemma callLoop_ok (hE : ElemOK c F P R Q) (hR : ∀ A W, R A W → P ∅ W) :
    ∀ (k : ℕ) (W : Vec n), P ∅ W → COk Q (c.callLoop F k W)
  | 0, _, _ => trivial
  | k + 1, W, hP => by
    obtain ⟨A, hA⟩ := phase_ok hE hP
    unfold Ctx.callLoop
    split
    · rename_i W' hW'; rw [hW'] at hA; exact hE.stop A W' hA
    · rename_i W' ε hW'; rw [hW'] at hA; exact hA
    · rename_i W' A' hW'; rw [hW'] at hA; exact callLoop_ok hE hR k W' (hR A' W' hA)
    · trivial
    · trivial

end Generic

end QuiverMutation.SimpleDesc.Phase

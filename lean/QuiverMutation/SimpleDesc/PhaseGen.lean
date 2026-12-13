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

/-- `o` satisfies the invariant `P A` (continue), the reset condition `R` at the final occupied set (reset), the
end condition `Q` (stop) or `Rj` (reject). -/
def POk (P R : Finset (Fin n) → Vec n → Prop) (Q : Vec n → ℤ → Prop) (Rj : Prop) (A : Finset (Fin n)) :
    PO n → Prop
  | .cont W => P A W
  | .reset W A' => R A' W
  | .stop W ε => Q W ε
  | .rej => Rj
  | .oof => True

lemma POk.bind {P R : Finset (Fin n) → Vec n → Prop} {Q : Vec n → ℤ → Prop} {Rj : Prop}
    {A A' : Finset (Fin n)} {o : PO n} {f : Vec n → PO n} (ho : POk P R Q Rj A o)
    (hf : ∀ W, P A W → POk P R Q Rj A' (f W)) : POk P R Q Rj A' (o.bind f) := by
  cases o with
  | cont W => exact hf W ho
  | stop W ε => exact ho
  | reset W A'' => exact ho
  | rej => exact ho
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
  le6 : ∀ l, b l ≤ 6

lemma growLoop_ok {G : Mat n} {A : Finset (Fin n)} :
    ∀ (k : ℕ) (b b' : Vec n), (∀ l ∈ A, 1 ≤ b l) → (∀ l, l ∉ A → b l = 0) → (∀ l, b l ≤ 6) →
      growLoop G A k b = .ok b' → (∀ l ∈ A, 1 ≤ b' l) ∧ (∀ l, l ∉ A → b' l = 0) ∧ (∀ l, b' l ≤ 6)
  | 0, _, _, _, _, _, h => by simp [growLoop] at h
  | k + 1, b, b', h1, h0, h6, h => by
    unfold growLoop at h
    split at h
    · simp only [GO.ok.injEq] at h; subst h; exact ⟨h1, h0, h6⟩
    · rename_i l hl
      have hlA : l ∈ A := by
        have := List.find?_some hl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      split_ifs at h with hb6
      refine growLoop_ok k _ b' (fun m hm => ?_) (fun m hm => ?_) (fun m => ?_) h
      · have := h1 m hm
        simp only [Pi.add_apply, ev, Pi.single_apply]
        split_ifs <;> omega
      · have hml : m ≠ l := fun e => hm (e ▸ hlA)
        simp [ev, hml, h0 m hm]
      · have := h6 m
        simp only [Pi.add_apply, ev, Pi.single_apply]
        split_ifs with hml
        · subst hml; omega
        · omega

lemma GrowOK.insert {c : Ctx n} {A : Finset (Fin n)} {b b' : Vec n} {j : Fin n} (hG : GrowOK c A b)
    (hj : c.inS j) {k : ℕ} (h : growLoop c.G (insert j A) k (Function.update b j 1) = .ok b') :
    GrowOK c (insert j A) b' := by
  obtain ⟨h1, h0, h6⟩ := growLoop_ok k _ b' (fun l hl => by
      rcases mem_insert.1 hl with rfl | hl
      · simp
      · by_cases hlj : l = j
        · subst hlj; simp
        · rw [Function.update_of_ne hlj]; exact hG.pos l hl)
    (fun l hl => by
      have hlj : l ≠ j := fun e => hl (e ▸ mem_insert_self _ _)
      rw [Function.update_of_ne hlj]
      exact hG.zero l (fun h => hl (mem_insert_of_mem h)))
    (fun l => by
      by_cases hlj : l = j
      · subst hlj; simp
      · rw [Function.update_of_ne hlj]; exact hG.le6 l) h
  exact ⟨fun l hl => by rcases mem_insert.1 hl with rfl | hl; exacts [hj, hG.inS l hl], h1, h0, h6⟩

lemma GrowOK.empty (c : Ctx n) : GrowOK c ∅ 0 := ⟨by simp, by simp, by simp, by simp⟩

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

variable (c : Ctx n) (F : Fuel) (P R : Vec n → Finset (Fin n) → Vec n → Prop) (Q : Vec n → ℤ → Prop) (Rj : Prop)

/-- The elementary actions preserve the invariant `P W₀` (`W₀` = the total at the phase start). -/
structure ElemOK : Prop where
  /-- A positive simple firing at a label of `S` (PD sort, enlargement), then a height check. -/
  fire : ∀ W₀ A W i, P W₀ A W → c.inS i → 0 < c.p W i → POk (P W₀) (R W₀) Q Rj (insert i A) (c.chk (c.fire W i))
  /-- A sweep firing: an initially positive label not fired yet in this phase. -/
  sweep : ∀ W₀ A W i, P W₀ A W → i ∈ c.posList W₀ → i ∉ A →
    POk (P W₀) (R W₀) Q Rj (insert i A) (c.chk (c.fire W i))
  /-- An affine operation on a component with vanishing growth vector. -/
  aff : ∀ W₀ A b W j, P W₀ A W → GrowOK c A b → j ∈ A → (∀ l ∈ comp c.G A j, gb c.G b l = 0) →
    POk (P W₀) (R W₀) Q Rj A (c.affOp (comp c.G A j) (Ctx.marks (comp c.G A j) b) F.corr W)
  /-- The call ends exhausted. -/
  stop : ∀ W₀ A W, P W₀ A W → Q W 1
  /-- An indefinite insertion in the enlargement. -/
  indef : ∀ W₀ A b W j, P W₀ (insert j A) W → GrowOK c A b → c.inS j →
    growLoop c.G (insert j A) F.grow (Function.update b j 1) = .indef → R W₀ (insert j A) W
  /-- An indefinite set after the sweep. -/
  indef₀ : ∀ W W₁, P W (c.posList W).toFinset W₁ → c.insertAll F (c.posList W) ∅ 0 = .indef →
    R W (c.posList W).toFinset W₁

variable {c F P R Q Rj}

lemma posList_nodup (W : Vec n) : (c.posList W).Nodup :=
  (List.nodup_finRange n).filter _

lemma sweep_ok (hE : ElemOK c F P R Q Rj) (W₀ : Vec n) :
    ∀ (l : List (Fin n)) (A : Finset (Fin n)) (W : Vec n), (∀ i ∈ l, i ∈ c.posList W₀) → l.Nodup →
      (∀ i ∈ l, i ∉ A) → P W₀ A W → POk (P W₀) (R W₀) Q Rj (A ∪ l.toFinset) (c.sweep l W)
  | [], A, W, _, _, _, hP => by simpa [Ctx.sweep, POk] using hP
  | i :: l, A, W, hl, hnd, hA, hP => by
    unfold Ctx.sweep
    refine (hE.sweep W₀ A W i hP (hl i (List.mem_cons_self ..)) (hA i (List.mem_cons_self ..))).bind
      fun W' hW' => ?_
    have hnd' := List.nodup_cons.1 hnd
    have := sweep_ok hE W₀ l (insert i A) W' (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hnd'.2
      (fun j hj hjA => by
        rcases Finset.mem_insert.1 hjA with rfl | h
        · exact hnd'.1 hj
        · exact hA j (List.mem_cons_of_mem _ hj) h) hW'
    have e : A ∪ (i :: l).toFinset = insert i A ∪ l.toFinset := by
      rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union]
    rw [e]; exact this

lemma pdSort_ok (hE : ElemOK c F P R Q Rj) (W₀ : Vec n) {A C : Finset (Fin n)} (hCA : C ⊆ A)
    (hCS : ∀ l ∈ C, c.inS l) :
    ∀ (k : ℕ) (W : Vec n), P W₀ A W → POk (P W₀) (R W₀) Q Rj A (c.pdSort C k W)
  | 0, W, _ => trivial
  | k + 1, W, hP => by
    unfold Ctx.pdSort
    split
    · exact hP
    · rename_i l hl
      have hl' := List.find?_some hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      have h := hE.fire W₀ A W l hP (hCS l hl'.1) hl'.2
      rw [insert_eq_of_mem (hCA hl'.1)] at h
      exact h.bind fun W' hW' => pdSort_ok hE W₀ hCA hCS k W' hW'

lemma sortComp_ok (hE : ElemOK c F P R Q Rj) (W₀ : Vec n) {A : Finset (Fin n)} {b W : Vec n} {j : Fin n}
    (hG : GrowOK c A b) (hj : j ∈ A) (hP : P W₀ A W) :
    POk (P W₀) (R W₀) Q Rj A (c.sortComp F (comp c.G A j) b W) := by
  unfold Ctx.sortComp
  split_ifs with haff
  · exact hE.aff W₀ A b W j hP hG hj haff
  · exact pdSort_ok hE W₀ (comp_subset _ _ hj) (fun l hl => hG.inS l (comp_subset _ _ hj hl)) _ W hP

lemma sortAll_ok (hE : ElemOK c F P R Q Rj) (W₀ : Vec n) {A : Finset (Fin n)} {b : Vec n} (hG : GrowOK c A b) :
    ∀ (l : List (Fin n)) (W : Vec n), (∀ j ∈ l, j ∈ A) → P W₀ A W →
      POk (P W₀) (R W₀) Q Rj A (c.sortAll F A b l W)
  | [], W, _, hP => hP
  | j :: l, W, hl, hP => by
    unfold Ctx.sortAll
    exact (sortComp_ok hE W₀ hG (hl j (List.mem_cons_self ..)) hP).bind fun W' hW' =>
      sortAll_ok hE W₀ hG l W' (fun i hi => hl i (List.mem_cons_of_mem _ hi)) hW'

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

lemma enlarge_ok (hE : ElemOK c F P R Q Rj) (W₀ : Vec n) :
    ∀ (k : ℕ) (A : Finset (Fin n)) (b W : Vec n), GrowOK c A b → P W₀ A W →
      ∀ A₀, POk (P W₀) (R W₀) Q Rj A₀ (c.enlarge F k A b W)
  | 0, _, _, _, _, _, _ => trivial
  | k + 1, A, b, W, hG, hP, A₀ => by
    unfold Ctx.enlarge
    split
    · exact hE.stop W₀ A W hP
    · rename_i j hj
      obtain ⟨hjS, -, hjp⟩ := chooseJ_spec hj
      refine (hE.fire W₀ A W j hP hjS hjp).bind fun W₁ hW₁ => ?_
      split
      · trivial
      · rename_i hgi
        exact hE.indef W₀ A b W₁ j hW₁ hG hjS hgi
      · rename_i b' hb'
        have hG' := hG.insert hjS hb'
        exact (sortComp_ok hE W₀ hG' (mem_insert_self j A) hW₁).bind fun W₂ hW₂ =>
          enlarge_ok hE W₀ k (insert j A) b' W₂ hG' hW₂ A₀

lemma posList_inS {W : Vec n} {i : Fin n} (hi : i ∈ c.posList W) : c.inS i := by
  unfold Ctx.posList at hi
  simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact hi.2.1

/-- **A phase preserves the invariant.** -/
lemma phase_ok (hE : ElemOK c F P R Q Rj) {W : Vec n} (hP : P W ∅ W) :
    ∃ A, POk (P W) (R W) Q Rj A (c.phase F W) := by
  unfold Ctx.phase
  split_ifs with h0
  · exact ⟨∅, hE.stop W ∅ W hP⟩
  · have hsw := sweep_ok hE W (c.posList W) ∅ W (fun i hi => hi) (posList_nodup W) (fun _ _ h => by simp at h) hP
    rw [empty_union] at hsw
    refine ⟨(c.posList W).toFinset, hsw.bind fun W₁ hW₁ => ?_⟩
    split
    · trivial
    · rename_i hi; exact hE.indef₀ W W₁ hW₁ hi
    · rename_i b hb
      have hG : GrowOK c (c.posList W).toFinset b := by
        have := insertAll_ok _ ∅ 0 b (GrowOK.empty c) (fun i hi => posList_inS hi) hb
        simpa using this
      have hsa := sortAll_ok hE W hG (c.posList W) W₁ (fun j hj => List.mem_toFinset.2 hj) hW₁
      exact hsa.bind fun W₂ hW₂ => enlarge_ok hE W F.enl _ b W₂ hG hW₂ _

/-- Outcome predicate of a call. -/
def COk (Q : Vec n → ℤ → Prop) (Rj : Prop) : Ctx.CO n → Prop
  | .ok W ε => Q W ε
  | .rej => Rj
  | .oof => True

/-- **A call preserves the invariant**, if a reset state starts a valid phase. -/
lemma callLoop_ok (hE : ElemOK c F P R Q Rj) (hR : ∀ W₀ A W, R W₀ A W → P W ∅ W) :
    ∀ (k : ℕ) (W : Vec n), P W ∅ W → COk Q Rj (c.callLoop F k W)
  | 0, _, _ => trivial
  | k + 1, W, hP => by
    obtain ⟨A, hA⟩ := phase_ok hE hP
    unfold Ctx.callLoop
    split
    · rename_i W' hW'; rw [hW'] at hA; exact hE.stop W A W' hA
    · rename_i W' ε hW'; rw [hW'] at hA; exact hA
    · rename_i W' A' hW'; rw [hW'] at hA; exact callLoop_ok hE hR k W' (hR W A' W' hA)
    · rename_i hW'; rw [hW'] at hA; exact hA
    · trivial

end Generic

end QuiverMutation.SimpleDesc.Phase

import QuiverMutation.UGFinitePlay
import Mathlib.Logic.Relation

/-!
# SDESC: connectivity of blocks

Graph-theoretic infrastructure for `SDESC-PROOF.md` §§3, 6–8, for a symmetric integer matrix `G` on a finite type:

* `CutConn G J`: every proper nonempty part of `J` has an edge to the rest;
* `Tree G J u par anc`: a spanning tree of `J` rooted at `u` (parent `par`, ancestor sets `anc`, with
  `anc v = insert v (anc (par v))`); `exists_tree`: cut-connected sets have spanning trees (BFS);
* `comp G X i`: the connected component of `i` in `X` (closure, cut-connectedness, monotonicity);
* `PDon`, `cutConn_of_minimal`: a minimal non-positive-definite set is cut-connected.
-/

namespace QuiverMutation.SimpleDesc

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cut-connectedness. -/
def CutConn (G : Matrix ι ι ℤ) (J : Finset ι) : Prop :=
  ∀ A ⊆ J, A.Nonempty → A ≠ J → ∃ j ∈ A, ∃ l ∈ J \ A, G j l ≠ 0

/-- A spanning tree of `J` rooted at `u`. -/
structure Tree (G : Matrix ι ι ℤ) (J : Finset ι) (u : ι) (par : ι → ι) (anc : ι → Finset ι) : Prop where
  root : anc u = ∅
  step : ∀ v ∈ J, v ≠ u → par v ∈ J ∧ G v (par v) ≠ 0 ∧ anc v = insert v (anc (par v)) ∧ v ∉ anc (par v)
  sub : ∀ v ∈ J, anc v ⊆ J.erase u

/-- **Spanning trees (BFS).** -/
lemma exists_tree {G : Matrix ι ι ℤ} (hsym : ∀ a b, G a b = G b a) {J : Finset ι} (hJ : CutConn G J)
    {u : ι} (hu : u ∈ J) : ∃ par anc, Tree G J u par anc := by
  have key : ∀ k, k + 1 ≤ J.card → ∃ A ⊆ J, u ∈ A ∧ A.card = k + 1 ∧ ∃ par anc, Tree G A u par anc := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨{u}, by simpa using hu, mem_singleton_self u, by simp, id, fun _ => ∅, ⟨rfl, ?_, ?_⟩⟩
      · intro v hv hvu; simp at hv; exact absurd hv hvu
      · intro v _; exact empty_subset _
    | succ k ih =>
      intro hk
      obtain ⟨A, hAJ, huA, hAc, par, anc, hT⟩ := ih (by omega)
      have hne : A ≠ J := by rintro rfl; omega
      obtain ⟨j, hjA, l, hlJA, hjl⟩ := hJ A hAJ ⟨u, huA⟩ hne
      rw [mem_sdiff] at hlJA
      have hlu : l ≠ u := fun e => hlJA.2 (e ▸ huA)
      have hlj : l ≠ j := fun e => hlJA.2 (e ▸ hjA)
      refine ⟨insert l A, insert_subset hlJA.1 hAJ, mem_insert_of_mem huA, by
        rw [card_insert_of_notMem hlJA.2, hAc], Function.update par l j,
        Function.update anc l (insert l (anc j)), ⟨?_, ?_, ?_⟩⟩
      · rw [Function.update_of_ne (Ne.symm hlu)]; exact hT.root
      · intro v hv hvu
        have e1 : Function.update par l j l = j := Function.update_self l j par
        have e2 : Function.update anc l (insert l (anc j)) j = anc j :=
          Function.update_of_ne (Ne.symm hlj) _ anc
        have e3 : Function.update anc l (insert l (anc j)) l = insert l (anc j) :=
          Function.update_self l _ anc
        by_cases hvl : v = l
        · rw [hvl, e1, e3, e2]
          refine ⟨mem_insert_of_mem hjA, by rw [hsym]; exact hjl, rfl, fun h => ?_⟩
          by_cases hju : j = u
          · subst hju; rw [hT.root] at h; simp at h
          · exact hlJA.2 (mem_of_mem_erase (hT.sub j hjA h))
        · have hv' : v ∈ A := by
            rcases mem_insert.1 hv with h | h
            · exact absurd h hvl
            · exact h
          obtain ⟨h1, h2, h3, h4⟩ := hT.step v hv' hvu
          have hpl : par v ≠ l := fun e => hlJA.2 (e ▸ h1)
          have f1 : Function.update par l j v = par v := Function.update_of_ne hvl j par
          have f2 : Function.update anc l (insert l (anc j)) v = anc v := Function.update_of_ne hvl _ anc
          have f3 : Function.update anc l (insert l (anc j)) (par v) = anc (par v) :=
            Function.update_of_ne hpl _ anc
          rw [f1, f2, f3]
          exact ⟨mem_insert_of_mem h1, h2, h3, h4⟩
      · intro v hv
        rcases mem_insert.1 hv with rfl | hv
        · simp only [Function.update_self]
          intro c hc
          rcases mem_insert.1 hc with rfl | hc
          · exact mem_erase.2 ⟨hlu, mem_insert_self _ _⟩
          · have := hT.sub j hjA hc
            rw [mem_erase] at this ⊢
            exact ⟨this.1, mem_insert_of_mem this.2⟩
        · have hvl : v ≠ l := fun e => hlJA.2 (e ▸ hv)
          rw [Function.update_of_ne hvl]
          intro c hc
          have := hT.sub v hv hc
          rw [mem_erase] at this ⊢
          exact ⟨this.1, mem_insert_of_mem this.2⟩
  obtain ⟨A, hAJ, -, hAc, par, anc, hT⟩ := key (J.card - 1) (by
    have : 0 < J.card := card_pos.2 ⟨u, hu⟩
    omega)
  have : A = J := eq_of_subset_of_card_le hAJ (by
    have : 0 < J.card := card_pos.2 ⟨u, hu⟩
    omega)
  subst this
  exact ⟨par, anc, hT⟩

lemma Tree.card_anc {G : Matrix ι ι ℤ} {J : Finset ι} {u : ι} {par : ι → ι} {anc : ι → Finset ι}
    (hT : Tree G J u par anc) (hu : u ∈ J) {v : ι} (hv : v ∈ J) : (anc v).card + 1 ≤ J.card := by
  have := card_le_card (hT.sub v hv)
  rw [card_erase_of_mem hu] at this
  have : 0 < J.card := card_pos.2 ⟨u, hu⟩
  omega

/-- Strong induction over the depth `card (anc v)` of a tree. -/
lemma Tree.induction {G : Matrix ι ι ℤ} {J : Finset ι} {u : ι} {par : ι → ι} {anc : ι → Finset ι}
    (hT : Tree G J u par anc) (P : ι → Prop) (hroot : P u)
    (hstep : ∀ v ∈ J, v ≠ u → P (par v) → P v) : ∀ v ∈ J, P v := by
  have : ∀ d, ∀ v ∈ J, (anc v).card = d → P v := by
    intro d
    induction d with
    | zero =>
      intro v hv h0
      by_contra hP
      have hvu : v ≠ u := fun e => hP (e ▸ hroot)
      obtain ⟨-, -, h3, -⟩ := hT.step v hv hvu
      rw [h3] at h0; simp at h0
    | succ d ih =>
      intro v hv hd
      by_cases hvu : v = u
      · rw [hvu]; exact hroot
      obtain ⟨h1, -, h3, h4⟩ := hT.step v hv hvu
      rw [h3, card_insert_of_notMem h4] at hd
      exact hstep v hv hvu (ih (par v) h1 (by omega))
  exact fun v hv => this _ v hv rfl

/-! ### Components -/

/-- Reachability inside `X`. -/
def ReachIn (G : Matrix ι ι ℤ) (X : Finset ι) : ι → ι → Prop :=
  Relation.ReflTransGen fun a b => a ∈ X ∧ b ∈ X ∧ G a b ≠ 0

/-- The connected component of `i` in `X` (empty if `i ∉ X`). -/
noncomputable def comp (G : Matrix ι ι ℤ) (X : Finset ι) (i : ι) : Finset ι :=
  @Finset.filter _ (fun j => ReachIn G X i j) (Classical.decPred _) X

section Comp
open scoped Classical

lemma comp_subset (G : Matrix ι ι ℤ) (X : Finset ι) (i : ι) : comp G X i ⊆ X := by
  unfold comp; convert filter_subset (fun j => ReachIn G X i j) X

lemma mem_comp_self {G : Matrix ι ι ℤ} {X : Finset ι} {i : ι} (hi : i ∈ X) : i ∈ comp G X i := by
  classical
  simp only [comp, mem_filter]; exact ⟨hi, Relation.ReflTransGen.refl⟩

lemma comp_closed {G : Matrix ι ι ℤ} {X : Finset ι} {i j l : ι} (hj : j ∈ comp G X i) (hl : l ∈ X)
    (hjl : G j l ≠ 0) : l ∈ comp G X i := by
  classical
  simp only [comp, mem_filter] at hj ⊢
  exact ⟨hl, hj.2.tail ⟨hj.1, hl, hjl⟩⟩

lemma comp_mono {G : Matrix ι ι ℤ} {X Y : Finset ι} (hXY : X ⊆ Y) (i : ι) : comp G X i ⊆ comp G Y i := by
  classical
  intro j hj
  simp only [comp, mem_filter] at hj ⊢
  refine ⟨hXY hj.1, ?_⟩
  exact Relation.ReflTransGen.mono (fun a b h => ⟨hXY h.1, hXY h.2.1, h.2.2⟩) hj.2

/-- Everything reachable from a set closed under edges (inside `comp`) stays in it. -/
lemma reach_stays {G : Matrix ι ι ℤ} {X : Finset ι} {B : Finset ι}
    (hB : ∀ c ∈ B, ∀ b, b ∈ X → G c b ≠ 0 → b ∈ B) {a b : ι} (ha : a ∈ B) (hab : ReachIn G X a b) :
    b ∈ B := by
  induction hab with
  | refl => exact ha
  | tail _ h ih => exact hB _ ih _ h.2.1 h.2.2

/-- Components are cut-connected. -/
lemma comp_cutConn {G : Matrix ι ι ℤ} (hsym : ∀ a b, G a b = G b a) (X : Finset ι) (i : ι) :
    CutConn G (comp G X i) := by
  classical
  intro A hA hAne hAJ
  by_contra hno
  push_neg at hno
  -- no edges between `A` and `comp \ A`
  have hsplit : ∀ B : Finset ι, (B = A ∨ B = comp G X i \ A) → ∀ c ∈ B, ∀ b, b ∈ X → G c b ≠ 0 →
      b ∈ comp G X i → b ∈ B := by
    rintro B (rfl | rfl) c hc b hbX hcb hb
    · by_contra hbA
      exact hcb (hno c hc b (mem_sdiff.2 ⟨hb, hbA⟩))
    · by_contra hbA
      rw [mem_sdiff, not_and, not_not] at hbA
      have := hno b (hbA hb) c hc
      rw [hsym] at this; exact hcb this
  have hiX : i ∈ X := by
    obtain ⟨a, ha⟩ := hAne
    have := hA ha; simp only [comp, mem_filter] at this
    by_contra hi
    have h2 := this.2
    rcases Relation.ReflTransGen.cases_head h2 with h | ⟨c, hc, -⟩
    · exact hi (h ▸ this.1)
    · exact hi hc.1
  -- the side containing `i` absorbs everything reachable
  have hmain : ∀ B : Finset ι, (B = A ∨ B = comp G X i \ A) → i ∈ B → comp G X i ⊆ B := by
    intro B hBdef hiB j hj
    have hj' := hj
    simp only [comp, mem_filter] at hj'
    let B' := B ∩ comp G X i
    have hB'closed : ∀ c ∈ B', ∀ b, b ∈ X → G c b ≠ 0 → b ∈ B' := by
      intro c hc b hb hcb
      rw [mem_inter] at hc
      have hbc : b ∈ comp G X i := comp_closed hc.2 hb hcb
      exact mem_inter.2 ⟨hsplit B hBdef c hc.1 b hb hcb hbc, hbc⟩
    exact (mem_inter.1 (reach_stays hB'closed (mem_inter.2 ⟨hiB, mem_comp_self hiX⟩) hj'.2)).1
  by_cases hiA : i ∈ A
  · exact hAJ (Subset.antisymm hA (hmain A (Or.inl rfl) hiA))
  · obtain ⟨a, ha⟩ := hAne
    have := hmain _ (Or.inr rfl) (mem_sdiff.2 ⟨mem_comp_self hiX, hiA⟩) (hA ha)
    exact (mem_sdiff.1 this).2 ha

/-- A cut-connected set containing `i` inside `X` lies in the component of `i`. -/
lemma subset_comp {G : Matrix ι ι ℤ} {X J : Finset ι} (hJ : CutConn G J) (hJX : J ⊆ X) {i : ι}
    (hi : i ∈ J) : J ⊆ comp G X i := by
  by_contra hno
  set A := J ∩ comp G X i
  have hAJ : A ≠ J := fun e => hno (e ▸ inter_subset_right)
  obtain ⟨j, hjA, l, hl, hjl⟩ := hJ A inter_subset_left ⟨i, mem_inter.2 ⟨hi, mem_comp_self (hJX hi)⟩⟩ hAJ
  rw [mem_sdiff] at hl
  exact hl.2 (mem_inter.2 ⟨hl.1, comp_closed (mem_inter.1 hjA).2 (hJX hl.1) hjl⟩)

end Comp

/-! ### Positive definiteness on a set -/

/-- `G` is positive definite on vectors supported in `J`. -/
def PDon (G : Matrix ι ι ℤ) (J : Finset ι) : Prop :=
  ∀ x : ι → ℤ, (∀ c, c ∉ J → x c = 0) → x ≠ 0 → 0 < Q G x x

/-- Restriction of a vector to a set. -/
def restr (A : Finset ι) (x : ι → ℤ) : ι → ℤ := fun c => if c ∈ A then x c else 0

lemma Q_split {G : Matrix ι ι ℤ} (hsym : ∀ a b, G a b = G b a) {J A : Finset ι} (hAJ : A ⊆ J)
    (hno : ∀ j ∈ A, ∀ l ∈ J \ A, G j l = 0) {x : ι → ℤ} (hx : ∀ c, c ∉ J → x c = 0) :
    Q G x x = Q G (restr A x) (restr A x) + Q G (restr (J \ A) x) (restr (J \ A) x) := by
  have hxs : x = restr A x + restr (J \ A) x := by
    funext c
    simp only [restr, Pi.add_apply, mem_sdiff]
    by_cases hcA : c ∈ A
    · simp [hcA]
    · by_cases hcJ : c ∈ J
      · simp [hcA, hcJ]
      · simp [hcA, hcJ, hx c hcJ]
  have hcross : Q G (restr A x) (restr (J \ A) x) = 0 := by
    unfold Q
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    simp only [restr]
    by_cases ha : a ∈ A
    · by_cases hb : b ∈ J \ A
      · rw [hno a ha b hb]; ring
      · simp [hb]
    · simp [ha]
  conv_lhs => rw [hxs]
  rw [Q_add_left, Q_add_right, Q_add_right, hcross]
  have : Q G (restr (J \ A) x) (restr A x) = 0 := by
    unfold Q at hcross ⊢
    rw [Finset.sum_comm]
    rw [← hcross]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsym b a]; ring
  rw [this]; ring

/-- **A minimal non-positive-definite set is cut-connected.** -/
lemma cutConn_of_minimal {G : Matrix ι ι ℤ} (hsym : ∀ a b, G a b = G b a) {J : Finset ι}
    (hJ : ¬ PDon G J) (hmin : ∀ A ⊆ J, A ≠ J → PDon G A) : CutConn G J := by
  intro A hAJ hAne hAJne
  by_contra hno
  push_neg at hno
  apply hJ
  intro x hx hx0
  rw [Q_split hsym hAJ hno hx]
  have hB : J \ A ≠ J := by
    obtain ⟨a, ha⟩ := hAne
    intro e; have := e ▸ (hAJ ha : a ∈ J); rw [mem_sdiff] at this; exact this.2 ha
  have h1 := hmin A hAJ hAJne
  have h2 := hmin (J \ A) sdiff_subset hB
  have q1 : 0 ≤ Q G (restr A x) (restr A x) := by
    by_cases h : restr A x = 0
    · rw [h]; simp [Q]
    · exact (h1 _ (fun c hc => by simp [restr, hc]) h).le
  have q2 : 0 ≤ Q G (restr (J \ A) x) (restr (J \ A) x) := by
    by_cases h : restr (J \ A) x = 0
    · rw [h]; simp [Q]
    · exact (h2 _ (fun c hc => by simp [restr, hc]) h).le
  by_cases hA0 : restr A x = 0
  · have hB0 : restr (J \ A) x ≠ 0 := by
      intro hB0; apply hx0
      funext c
      have e1 := congrFun hA0 c; have e2 := congrFun hB0 c
      simp only [restr, Pi.zero_apply, mem_sdiff] at e1 e2
      by_cases hcA : c ∈ A
      · simpa [hcA] using e1
      · by_cases hcJ : c ∈ J
        · simpa [hcA, hcJ] using e2
        · exact hx c hcJ
    have := h2 _ (fun c hc => by simp [restr, hc]) hB0
    omega
  · have := h1 _ (fun c hc => by simp [restr, hc]) hA0
    omega

/-- A non-positive-definite set contains a cut-connected non-positive-definite subset. -/
lemma exists_conn_nonPD {G : Matrix ι ι ℤ} (hsym : ∀ a b, G a b = G b a) {F : Finset ι}
    (hF : ¬ PDon G F) : ∃ J ⊆ F, J.Nonempty ∧ ¬ PDon G J ∧ CutConn G J := by
  classical
  obtain ⟨J, hJ, hmin⟩ := (F.powerset.filter fun J => ¬ PDon G J).exists_min_image Finset.card
    ⟨F, by simp [hF]⟩
  simp only [mem_filter, mem_powerset] at hJ hmin
  have hminPD : ∀ A ⊆ J, A ≠ J → PDon G A := by
    intro A hAJ hAne
    by_contra hA
    have := hmin A ⟨hAJ.trans hJ.1, hA⟩
    have := card_lt_card (ssubset_of_subset_of_ne hAJ hAne)
    omega
  refine ⟨J, hJ.1, ?_, hJ.2, cutConn_of_minimal hsym hJ.2 hminPD⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  subst hne
  apply hJ.2
  intro x hx hx0
  exact absurd (funext fun c => hx c (by simp)) hx0

end QuiverMutation.SimpleDesc

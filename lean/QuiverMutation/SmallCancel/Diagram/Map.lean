import QuiverMutation.SmallCancel.Diagram.Perm

/-!
# Maps on `E × Bool` with ghost edges: the Euler invariant and the final count (diagram layer, part 2)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §6. Darts are `E × Bool`, `rev (e, b) = (e, !b)` reverses a dart,
and a map is a permutation `φ` ("next dart in the face"). Vertices are the cycles of `φ * rev` (darts with the same
tail), faces the cycles of `φ`, components the classes of `⟨φ, rev⟩`.

* `Euler φ`: `|D| + 4·comp ≤ 2V + 2F` (i.e. `V − E + F ≥ 2·comp`); `euler_rev`: the all-ghost map.
* `euler_swap_split`, `euler_swap_mergeSplit`, `euler_swap_cross`: the three allowed kinds of swaps.
* `ghost φ d`: `{d, rev d}` is a whole face (an unused or deleted edge).
* **`count_false`**: the Euler invariant, no σ-fixed live dart (no live vertex of degree 1), and `≥ 7` corners on
  every live face other than the outer face are contradictory.
-/

namespace SmallCancel.Diagram

open Equiv

set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Reversal of darts. -/
def rev : Perm (E × Bool) where
  toFun d := (d.1, !d.2)
  invFun d := (d.1, !d.2)
  left_inv d := by simp
  right_inv d := by simp

theorem rev_apply (d : E × Bool) : rev d = (d.1, !d.2) := rfl

@[simp] theorem rev_rev (d : E × Bool) : rev (rev d) = d := by simp [rev_apply]

theorem rev_ne (d : E × Bool) : rev d ≠ d := by
  obtain ⟨e, b⟩ := d
  cases b <;> simp [rev_apply]

theorem rev_mul_rev : (rev : Perm (E × Bool)) * rev = 1 := by
  ext d <;> simp [rev_apply]

/-- Number of vertices. -/
noncomputable def numV (φ : Perm (E × Bool)) : ℕ := cyc (φ * rev)

/-- Number of faces. -/
noncomputable def numF (φ : Perm (E × Bool)) : ℕ := cyc φ

/-- Number of components. -/
noncomputable def numC (φ : Perm (E × Bool)) : ℕ := comp φ rev

/-- The Euler invariant `V − E + F ≥ 2·comp`. -/
def Euler (φ : Perm (E × Bool)) : Prop :=
  Fintype.card (E × Bool) + 4 * numC φ ≤ 2 * numV φ + 2 * numF φ

theorem comp_eq_vtx (φ : Perm (E × Bool)) : comp (φ * rev) rev = comp φ rev := by
  unfold comp
  rw [compSetoid_mul (fun a => rev_rev a)]

/-! ### The allowed swaps -/

section Swaps

variable {φ : Perm (E × Bool)} {x y : E × Bool}

theorem cyc_merge' {π : Perm (E × Bool)} (h : ¬ π.SameCycle x y) : cyc (swap x y * π) + 1 = cyc π := by
  obtain ⟨A, hA⟩ := exists_cyc π x
  obtain ⟨B, hB⟩ := exists_cyc π y
  refine cyc_swap_merge hA hB fun a ha hb => h ?_
  exact ((hA.sameCycle_iff).2 ha).trans ((hB.sameCycle_iff).2 hb).symm

theorem comp_merge' {π ρ : Perm (E × Bool)} (h : ¬ π.SameCycle x y) : comp (swap x y * π) ρ ≤ comp π ρ := by
  obtain ⟨A, hA⟩ := exists_cyc π x
  obtain ⟨B, hB⟩ := exists_cyc π y
  refine comp_swap_merge hA hB fun a ha hb => h ?_
  exact ((hA.sameCycle_iff).2 ha).trans ((hB.sameCycle_iff).2 hb).symm

theorem comp_cross' {π ρ : Perm (E × Bool)} (h : ¬ compSetoid π ρ x y) :
    comp (swap x y * π) ρ + 1 ≤ comp π ρ := by
  have h' : ¬ π.SameCycle x y := fun hs => h (compSetoid_of_sameCycle hs)
  obtain ⟨A, hA⟩ := exists_cyc π x
  obtain ⟨B, hB⟩ := exists_cyc π y
  refine comp_swap_cross hA hB (fun a ha hb => h' ?_) h
  exact ((hA.sameCycle_iff).2 ha).trans ((hB.sameCycle_iff).2 hb).symm

/-- Vertices of `swap x y * φ` are the cycles of `swap x y * (φ * rev)`. -/
theorem numV_swap : numV (swap x y * φ) = cyc (swap x y * (φ * rev)) := by
  unfold numV; rw [mul_assoc]

theorem numC_swap_vtx : numC (swap x y * φ) = comp (swap x y * (φ * rev)) rev := by
  unfold numC; rw [← comp_eq_vtx, mul_assoc]

/-- (A) a swap splitting a face. -/
theorem euler_swap_split (hxy : x ≠ y) (hs : φ.SameCycle x y) (he : Euler φ) : Euler (swap x y * φ) := by
  unfold Euler at he ⊢
  have hF : numF (swap x y * φ) = numF φ + 1 := cyc_swap_split hxy hs
  have hC1 : numC (swap x y * φ) ≤ numC φ + 1 := comp_swap_le
  by_cases hv : (φ * rev).SameCycle x y
  · have hV : numV (swap x y * φ) = numV φ + 1 := by rw [numV_swap]; exact cyc_swap_split hxy hv
    omega
  · have hV : numV (swap x y * φ) + 1 = numV φ := by rw [numV_swap]; exact cyc_merge' hv
    have hC : numC (swap x y * φ) ≤ numC φ := by
      rw [numC_swap_vtx]; unfold numC; rw [← comp_eq_vtx φ]; exact comp_merge' hv
    omega

/-- (B) a swap merging two faces and splitting a vertex. -/
theorem euler_swap_mergeSplit (hxy : x ≠ y) (hs : ¬ φ.SameCycle x y) (hv : (φ * rev).SameCycle x y)
    (he : Euler φ) : Euler (swap x y * φ) := by
  unfold Euler at he ⊢
  have hF : numF (swap x y * φ) + 1 = numF φ := cyc_merge' hs
  have hV : numV (swap x y * φ) = numV φ + 1 := by rw [numV_swap]; exact cyc_swap_split hxy hv
  have hC : numC (swap x y * φ) ≤ numC φ := comp_merge' hs
  omega

/-- (E) a swap merging two faces and two vertices of different components. -/
theorem euler_swap_cross (hs : ¬ φ.SameCycle x y) (hv : ¬ (φ * rev).SameCycle x y)
    (hc : ¬ compSetoid φ rev x y) (he : Euler φ) : Euler (swap x y * φ) := by
  unfold Euler at he ⊢
  have hF : numF (swap x y * φ) + 1 = numF φ := cyc_merge' hs
  have hV : numV (swap x y * φ) + 1 = numV φ := by rw [numV_swap]; exact cyc_merge' hv
  have hC : numC (swap x y * φ) + 1 ≤ numC φ := comp_cross' hc
  omega

theorem euler_swap_self (he : Euler φ) : Euler (swap x x * φ) := by
  rwa [swap_self, Perm.refl_mul]

end Swaps

/-! ### Counting classes by sums over darts -/

section Sums

open Classical

variable {X : Type*} [Fintype X]

/-- The class of `x`. -/
noncomputable def cls (s : Setoid X) (x : X) : Finset X := Finset.univ.filter fun y => s x y

theorem mem_cls {s : Setoid X} {x y : X} : y ∈ cls s x ↔ s x y := by simp [cls]

theorem cls_eq {s : Setoid X} {x y : X} (h : s x y) : cls s x = cls s y := by
  ext z; simp only [mem_cls]; exact ⟨fun h' => s.trans (s.symm h) h', fun h' => s.trans h h'⟩

theorem card_cls_pos (s : Setoid X) (x : X) : 0 < (cls s x).card :=
  Finset.card_pos.2 ⟨x, mem_cls.2 (s.refl x)⟩

theorem sum_cls_inv (s : Setoid X) (x : X) : ∑ y ∈ cls s x, (1 : ℚ) / (cls s y).card = 1 := by
  rw [Finset.sum_congr rfl fun y hy => by rw [← cls_eq (mem_cls.1 hy)], Finset.sum_const, nsmul_eq_mul]
  have := card_cls_pos s x
  field_simp

theorem card_quot_eq_sum (s : Setoid X) : (Nat.card (Quotient s) : ℚ) = ∑ x, (1 : ℚ) / (cls s x).card := by
  rw [Nat.card_eq_fintype_card, ← Finset.sum_fiberwise Finset.univ (fun x => Quotient.mk s x)]
  rw [Fintype.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h x =>
    have e : (Finset.univ.filter fun y => Quotient.mk s y = Quotient.mk s x) = cls s x := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cls, Quotient.eq]
      exact ⟨fun h => s.symm h, fun h => s.symm h⟩
    rw [e, sum_cls_inv]; simp

/-- Averaging over classes. -/
theorem sum_avg (s : Setoid X) (f : X → ℚ) :
    ∑ x, (∑ y ∈ cls s x, f y) / (cls s x).card = ∑ x, f x := by
  have h1 : ∀ x, (∑ y ∈ cls s x, f y) / (cls s x).card =
      ∑ y, if s x y then f y / (cls s y).card else 0 := by
    intro x
    rw [Finset.sum_div, cls, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with h
    · rw [← cls, cls_eq h]
    · rfl
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_filter]
  have e : (Finset.univ.filter fun x => s x y) = cls s y := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_cls]
    exact ⟨fun h => s.symm h, fun h => s.symm h⟩
  rw [e, Finset.sum_const, nsmul_eq_mul]
  have := card_cls_pos s y
  field_simp

end Sums

/-! ### Ghosts -/

/-- `{d, rev d}` is a whole face: an unused or deleted edge. -/
def ghost (φ : Perm (E × Bool)) (d : E × Bool) : Prop := φ d = rev d ∧ φ (rev d) = d

theorem ghost.rev_ghost {φ : Perm (E × Bool)} {d : E × Bool} (h : ghost φ d) : ghost φ (rev d) := by
  refine ⟨?_, ?_⟩ <;> simp only [rev_rev] <;> [exact h.2; exact h.1]

theorem ghost.vtx {φ : Perm (E × Bool)} {d : E × Bool} (h : ghost φ d) : (φ * rev : Perm (E × Bool)) d = d := h.2

/-- The face of a ghost dart. -/
theorem ghost.sameCycle_iff {φ : Perm (E × Bool)} {d e : E × Bool} (h : ghost φ d) :
    φ.SameCycle d e ↔ e = d ∨ e = rev d := by
  have hc : Cyc φ d [rev d] := by
    refine ⟨by simpa using Ne.symm (rev_ne d), ?_⟩
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨h.1, h.2⟩
  rw [hc.sameCycle_iff]; simp

theorem ghost.vtx_sameCycle_iff {φ : Perm (E × Bool)} {d e : E × Bool} (h : ghost φ d) :
    (φ * rev).SameCycle d e ↔ e = d := by
  have hc : Cyc (φ * rev : Perm (E × Bool)) d [] := ⟨by simp, by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact h.vtx⟩
  rw [hc.sameCycle_iff]; simp [eq_comm]

theorem compSetoid_closed {π ρ : Perm (E × Bool)} (S : E × Bool → Prop) (hπ : ∀ a, S a ↔ S (π a))
    (hρ : ∀ a, S a ↔ S (ρ a)) {a b : E × Bool} (h : compSetoid π ρ a b) : S a ↔ S b := by
  induction h with
  | rel a b hab => rcases hab with rfl | rfl <;> [exact hπ a; exact hρ a]
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem ghost_iff_apply {φ : Perm (E × Bool)} (a : E × Bool) : ghost φ a ↔ ghost φ (φ a) := by
  constructor
  · intro h; rw [h.1]; exact h.rev_ghost
  · intro h
    have e : a = rev (φ a) := by
      apply φ.injective; rw [h.2]
    rw [e]; exact h.rev_ghost

theorem ghost_iff_rev {φ : Perm (E × Bool)} (a : E × Bool) : ghost φ a ↔ ghost φ (rev a) :=
  ⟨fun h => h.rev_ghost, fun h => by simpa using h.rev_ghost⟩

/-- Ghostness is constant on components. -/
theorem ghost_comp {φ : Perm (E × Bool)} {a b : E × Bool} (h : compSetoid φ rev a b) :
    ghost φ a ↔ ghost φ b :=
  compSetoid_closed (ghost φ) ghost_iff_apply ghost_iff_rev h

/-- The component of a ghost dart is the ghost edge. -/
theorem ghost.comp_iff {φ : Perm (E × Bool)} {d e : E × Bool} (h : ghost φ d) :
    compSetoid φ rev d e ↔ e = d ∨ e = rev d := by
  constructor
  · intro he
    have := (compSetoid_closed (fun e => e = d ∨ e = rev d) ?_ ?_ he).1 (Or.inl rfl)
    · exact this
    · intro a
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr h.1
        · exact Or.inl h.2
      · rintro (h' | h')
        · right; apply φ.injective; rw [h', h.2]
        · left; apply φ.injective; rw [h', h.1]
    · intro a
      constructor
      · rintro (rfl | rfl) <;> simp
      · rintro (h' | h')
        · right; rw [← h', rev_rev]
        · left; rw [← rev_rev a, h', rev_rev]
  · rintro (rfl | rfl)
    · exact (compSetoid φ rev).refl _
    · exact compSetoid_rho _

/-! ### The final count -/

section Count

open Classical

/-- Degree of the tail vertex of `d`. -/
noncomputable def deg (φ : Perm (E × Bool)) (d : E × Bool) : ℕ := (cls (Perm.SameCycle.setoid (φ * rev)) d).card

/-- Length of the face of `d`. -/
noncomputable def len (φ : Perm (E × Bool)) (d : E × Bool) : ℕ := (cls (Perm.SameCycle.setoid φ) d).card

/-- Number of corners of the face of `d`: darts `e` of the face whose head has degree `≥ 3`. -/
noncomputable def corners (φ : Perm (E × Bool)) (d : E × Bool) : ℕ :=
  ((cls (Perm.SameCycle.setoid φ) d).filter fun e => 3 ≤ deg φ (rev e)).card

theorem cls_comp_card_ghost {φ : Perm (E × Bool)} {d : E × Bool} (h : ghost φ d) :
    (cls (compSetoid φ rev) d).card = 2 := by
  have : cls (compSetoid φ rev) d = {d, rev d} := by
    ext e; rw [mem_cls, h.comp_iff]; simp
  rw [this, Finset.card_pair (Ne.symm (rev_ne d))]

theorem len_ghost {φ : Perm (E × Bool)} {d : E × Bool} (h : ghost φ d) : len φ d = 2 := by
  have : cls (Perm.SameCycle.setoid φ) d = {d, rev d} := by
    ext e; rw [mem_cls]; show φ.SameCycle d e ↔ _; rw [h.sameCycle_iff]; simp
  rw [len, this, Finset.card_pair (Ne.symm (rev_ne d))]

theorem deg_ghost {φ : Perm (E × Bool)} {d : E × Bool} (h : ghost φ d) : deg φ d = 1 := by
  have : cls (Perm.SameCycle.setoid (φ * rev)) d = {d} := by
    ext e; rw [mem_cls]; show (φ * rev).SameCycle d e ↔ _; rw [h.vtx_sameCycle_iff]; simp
  rw [deg, this, Finset.card_singleton]

theorem two_le_deg {φ : Perm (E × Bool)} {d : E × Bool} (h : (φ * rev : Perm (E × Bool)) d ≠ d) : 2 ≤ deg φ d := by
  have : {d, (φ * rev : Perm (E × Bool)) d} ⊆ cls (Perm.SameCycle.setoid (φ * rev)) d := by
    intro e he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rw [mem_cls]
    rcases he with rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · exact ⟨1, by simp⟩
  have := Finset.card_le_card this
  rwa [Finset.card_pair (Ne.symm h)] at this

/-- **The final count.** -/
theorem count_false (φ : Perm (E × Bool)) (o : E × Bool) (he : Euler φ) (ho : ¬ ghost φ o)
    (hdeg : ∀ d, ¬ ghost φ d → (φ * rev : Perm (E × Bool)) d ≠ d)
    (hcorner : ∀ d, ¬ ghost φ d → ¬ φ.SameCycle o d → 7 ≤ corners φ d) : False := by
  set sV := Perm.SameCycle.setoid (φ * rev)
  set sF := Perm.SameCycle.setoid φ
  set sC := compSetoid φ rev
  have hV : (numV φ : ℚ) = ∑ d, (1 : ℚ) / deg φ d := card_quot_eq_sum sV
  have hF : (numF φ : ℚ) = ∑ d, (1 : ℚ) / len φ d := card_quot_eq_sum sF
  have hC : (numC φ : ℚ) = ∑ d, (1 : ℚ) / (cls sC d).card := card_quot_eq_sum sC
  have hn : (Fintype.card (E × Bool) : ℚ) = ∑ _d : E × Bool, (1 : ℚ) := by simp
  have he' : (Fintype.card (E × Bool) : ℚ) + 4 * numC φ ≤ 2 * numV φ + 2 * numF φ := by
    exact_mod_cast he
  rw [hV, hF, hC, hn, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib] at he'
  -- per-dart form
  set t : E × Bool → ℚ := fun d => 2 * (1 / deg φ d) + 2 * ((1 : ℚ) / len φ d) - 1 - 4 * ((1 : ℚ) / (cls sC d).card)
  have h0 : 0 ≤ ∑ d, t d := by
    have : ∑ d, t d = ∑ d, (2 * (1 / (deg φ d : ℚ)) + 2 * ((1 : ℚ) / len φ d)) -
        ∑ d, (1 + 4 * (1 / ((cls sC d).card : ℚ))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d _ => ?_; simp only [t]; ring
    rw [this]; linarith
  -- ghosts contribute 0
  have hghost : ∀ d, ghost φ d → t d = 0 := by
    intro d hd
    have h2 : (cls sC d).card = 2 := cls_comp_card_ghost hd
    simp only [t, deg_ghost hd, len_ghost hd, h2]; norm_num
  have hL : 0 ≤ ∑ d, if ghost φ d then 0 else t d := by
    rw [show (∑ d, if ghost φ d then 0 else t d) = ∑ d, t d from
      Finset.sum_congr rfl fun d _ => by split_ifs with h <;> [rw [hghost d h]; rfl]]
    exact h0
  -- (4) components: the component of `o`
  have hcomp : 4 ≤ ∑ d, if ghost φ d then (0 : ℚ) else 4 * ((1 : ℚ) / (cls sC d).card) := by
    have hsub : ∀ d ∈ cls sC o, ¬ ghost φ d := fun d hd hg => ho ((ghost_comp (mem_cls.1 hd)).2 hg)
    calc (4 : ℚ) = ∑ d ∈ cls sC o, 4 * (1 / ((cls sC d).card : ℚ)) := by
          rw [← Finset.mul_sum, sum_cls_inv]; ring
      _ = ∑ d ∈ cls sC o, if ghost φ d then (0 : ℚ) else 4 * ((1 : ℚ) / (cls sC d).card) :=
          Finset.sum_congr rfl fun d hd => by rw [if_neg (hsub d hd)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun d _ _ => by
          split_ifs <;> positivity
  -- (5) faces
  set c : E × Bool → ℚ := fun d => if 3 ≤ deg φ (rev d) then 1 else 0
  set I : E × Bool → Prop := fun d => ¬ ghost φ d ∧ ¬ φ.SameCycle o d
  have hface : (∑ d, if ghost φ d then (0 : ℚ) else 2 * ((1 : ℚ) / len φ d)) ≤
      2 + 2 / 7 * ∑ d, if ghost φ d then (0 : ℚ) else c d := by
    have hsplit : ∀ d, (if ghost φ d then (0 : ℚ) else 2 * ((1 : ℚ) / len φ d)) =
        (if φ.SameCycle o d then 2 * ((1 : ℚ) / len φ d) else 0) + (if I d then 2 * ((1 : ℚ) / len φ d) else 0) := by
      intro d
      by_cases hg : ghost φ d
      · have : ¬ φ.SameCycle o d := fun hs => ho ((ghost_comp (compSetoid_of_sameCycle hs)).2 hg)
        simp [hg, this, I]
      · by_cases hs : φ.SameCycle o d <;> simp [hg, hs, I]
    rw [Finset.sum_congr rfl fun d _ => hsplit d, Finset.sum_add_distrib]
    have hout : (∑ d, if φ.SameCycle o d then 2 * (1 / (len φ d : ℚ)) else 0) = 2 := by
      rw [← Finset.sum_filter]
      have e : (Finset.univ.filter fun d => φ.SameCycle o d) = cls sF o := by
        ext; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [e, ← Finset.mul_sum]
      simp only [len]
      rw [sum_cls_inv]; ring
    -- inner faces via averaging
    set f : E × Bool → ℚ := fun d => if I d then c d else 0
    have havg := sum_avg sF f
    have hcls : ∀ x, I x → ∑ y ∈ cls sF x, f y = corners φ x := by
      intro x hx
      have : ∀ y ∈ cls sF x, f y = c y := by
        intro y hy
        have hxy : φ.SameCycle x y := mem_cls.1 hy
        have hIy : I y := ⟨fun hg => hx.1 ((ghost_comp (compSetoid_of_sameCycle hxy)).2 hg),
          fun hs => hx.2 (hs.trans hxy.symm)⟩
        simp [f, hIy]
      rw [Finset.sum_congr rfl this, corners, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [c]; split_ifs <;> simp
    have hin : (∑ d, if I d then 2 * (1 / (len φ d : ℚ)) else 0) ≤
        2 / 7 * ∑ x, (∑ y ∈ cls sF x, f y) / (cls sF x).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have hpos : (0 : ℚ) < (cls sF x).card := by exact_mod_cast card_cls_pos sF x
      have hnn : 0 ≤ ∑ y ∈ cls sF x, f y := Finset.sum_nonneg fun y _ => by
        simp only [f, c]; split_ifs <;> norm_num
      split_ifs with hx
      · rw [hcls x hx]
        have h7 : (7 : ℚ) ≤ corners φ x := by exact_mod_cast hcorner x hx.1 hx.2
        rw [show (len φ x : ℚ) = (cls sF x).card from rfl]
        calc 2 * ((1 : ℚ) / (cls sF x).card) = 2 / 7 * (7 / (cls sF x).card) := by ring
          _ ≤ 2 / 7 * ((corners φ x : ℚ) / (cls sF x).card) := by gcongr
      · positivity
    rw [havg] at hin
    have hfle : ∑ d, f d ≤ ∑ d, if ghost φ d then (0 : ℚ) else c d := by
      refine Finset.sum_le_sum fun d _ => ?_
      have hc0 : 0 ≤ c d := by simp only [c]; split_ifs <;> norm_num
      by_cases hg : ghost φ d
      · have hI : ¬ I d := fun h => h.1 hg
        simp only [f, if_neg hI, if_pos hg, le_refl]
      · simp only [f, if_neg hg]
        split_ifs
        · exact le_rfl
        · exact hc0
    linarith
  -- (6), (7): degrees
  set g3 : E × Bool → ℚ := fun d => if 3 ≤ deg φ d then 1 else 0
  have hdegsum : (∑ d, if ghost φ d then (0 : ℚ) else (2 * ((1 : ℚ) / deg φ d) - 1)) ≤
      -(1 / 3) * ∑ d, if ghost φ d then (0 : ℚ) else g3 d := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    split_ifs with hg
    · simp
    · have h2 : (2 : ℚ) ≤ deg φ d := by exact_mod_cast two_le_deg (hdeg d hg)
      simp only [g3]
      split_ifs with h3
      · have h3' : (3 : ℚ) ≤ deg φ d := by exact_mod_cast h3
        have : (1 : ℚ) / deg φ d ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3'
        linarith
      · have : (1 : ℚ) / deg φ d ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
        linarith
  have hrev : (∑ d, if ghost φ d then (0 : ℚ) else c d) = ∑ d, if ghost φ d then (0 : ℚ) else g3 d := by
    rw [← Equiv.sum_comp rev (fun d => if ghost φ d then (0 : ℚ) else g3 d)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [c, g3, ← ghost_iff_rev]
  have hsum : (∑ d, if ghost φ d then (0 : ℚ) else t d) =
      (∑ d, if ghost φ d then (0 : ℚ) else (2 * ((1 : ℚ) / deg φ d) - 1)) +
      (∑ d, if ghost φ d then (0 : ℚ) else 2 * ((1 : ℚ) / len φ d)) -
      (∑ d, if ghost φ d then (0 : ℚ) else 4 * ((1 : ℚ) / (cls sC d).card)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> first | (simp only [t]; ring) | simp
  have hS : 0 ≤ ∑ d, if ghost φ d then (0 : ℚ) else g3 d :=
    Finset.sum_nonneg fun d _ => by simp only [g3]; split_ifs <;> norm_num
  linarith

theorem ghost_rev (d : E × Bool) : ghost rev d := ⟨rfl, rev_rev d⟩

/-- The all-ghost map satisfies the Euler invariant (with equality). -/
theorem euler_rev : Euler (rev : Perm (E × Bool)) := by
  have hV : (numV (rev : Perm (E × Bool)) : ℚ) = ∑ d, (1 : ℚ) / deg rev d := card_quot_eq_sum _
  have hF : (numF (rev : Perm (E × Bool)) : ℚ) = ∑ d, (1 : ℚ) / len rev d := card_quot_eq_sum _
  have hC : (numC (rev : Perm (E × Bool)) : ℚ) = ∑ d, (1 : ℚ) / (cls (compSetoid rev rev) d).card :=
    card_quot_eq_sum _
  simp only [deg_ghost (ghost_rev _), len_ghost (ghost_rev _), cls_comp_card_ghost (ghost_rev _)] at hV hF hC
  have : (Fintype.card (E × Bool) : ℚ) + 4 * numC (rev : Perm (E × Bool)) ≤
      2 * numV (rev : Perm (E × Bool)) + 2 * numF (rev : Perm (E × Bool)) := by
    rw [hV, hF, hC]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring_nf; rfl
  unfold Euler; exact_mod_cast this

end Count

end SmallCancel.Diagram

import QuiverMutation.SimpleDesc.PhaseCostKRule
import QuiverMutation.SimpleDesc.PhaseTGen

/-!
# Validity of the per-phase budgets: basic tools

* `Ctx.Closed A C`: `C ⊆ A` and no edge of `G` joins `C` to `A ∖ C`; components are closed (`closed_comp`), the
  complement of a closed set is closed (`closed_sdiff`), and the closed sets of `insert j A` are the closed sets of
  `A` not adjacent to `j` and the sets `C` with `C ∖ {j}` closed in `A` (`closed_of_insert_not`,
  `closed_erase_of_insert`).
* `Ctx.rpW W L` replays the firings of the list `L` from `W`; `Ctx.PosL W L`: every replayed firing is at a
  positive pairing. On a positive definite block every positive replay has at most `4|C|²` firings
  (`posL_length_le`, from `UGFinite.N_fire` and `LinN.N_le_sq`).
* `AffNull G J`: a vector `≥ 1` on `J`, zero off `J`, killed by `G` on `J`; it cannot live inside a positive
  definite block (`not_affNull_of_pd`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

/-- A vector `≥ 1` on `J`, `0` off `J`, with `G d = 0` on `J`. -/
def AffNull (G : Mat n) (J : Finset (Fin n)) : Prop :=
  ∃ d : Vec n, (∀ l ∈ J, 1 ≤ d l) ∧ (∀ l, l ∉ J → d l = 0) ∧ ∀ l ∈ J, ∑ m, G l m * d m = 0

namespace Ctx

variable (c : Ctx n)

/-! ### Closed sets -/

/-- `C` is a union of components of `A`. -/
def Closed (A C : Finset (Fin n)) : Prop := C ⊆ A ∧ ∀ l ∈ A, ∀ m ∈ C, c.G l m ≠ 0 → l ∈ C

variable {c}

lemma closed_comp {A : Finset (Fin n)} {j : Fin n} (hj : j ∈ A) : c.Closed A (comp c.G A j) :=
  ⟨comp_subset _ _ hj, fun _ hl _ hm hlm => comp_closed _ _ hm hl hlm⟩

lemma closed_self (A : Finset (Fin n)) : c.Closed A A := ⟨subset_rfl, fun l hl _ _ _ => hl⟩

lemma closed_sdiff {A C : Finset (Fin n)} (hC : c.Closed A C) : c.Closed A (A \ C) := by
  refine ⟨sdiff_subset, fun l hl m hm hlm => mem_sdiff.2 ⟨hl, fun hlC => ?_⟩⟩
  have hm' := mem_sdiff.1 hm
  exact hm'.2 (hC.2 m hm'.1 l hlC (by rw [c.gsym]; exact hlm))

lemma closed_of_insert_not {A C : Finset (Fin n)} {j : Fin n} (hC : c.Closed (insert j A) C) (hjC : j ∉ C) :
    c.Closed A C := by
  refine ⟨fun l hl => ?_, fun l hl m hm hlm => hC.2 l (mem_insert_of_mem hl) m hm hlm⟩
  rcases mem_insert.1 (hC.1 hl) with rfl | h
  · exact absurd hl hjC
  · exact h

lemma closed_insert_not_adj {A C : Finset (Fin n)} {j : Fin n} (hC : c.Closed (insert j A) C) (hjC : j ∉ C)
    {m : Fin n} (hm : m ∈ C) : c.G j m = 0 := by
  by_contra h
  exact hjC (hC.2 j (mem_insert_self _ _) m hm h)

lemma closed_erase_of_insert {A C : Finset (Fin n)} {j : Fin n} (hC : c.Closed (insert j A) C) (hjA : j ∉ A) :
    c.Closed A (C.erase j) := by
  refine ⟨fun l hl => ?_, fun l hl m hm hlm => ?_⟩
  · have := mem_erase.1 hl
    rcases mem_insert.1 (hC.1 this.2) with h | h
    · exact absurd h this.1
    · exact h
  · have hm' := mem_erase.1 hm
    exact mem_erase.2 ⟨fun h => hjA (h ▸ hl), hC.2 l (mem_insert_of_mem hl) m hm'.2 hlm⟩

lemma comp_subset_closed {A C : Finset (Fin n)} (hC : c.Closed A C) {l : Fin n} (hl : l ∈ C) :
    comp c.G A l ⊆ C := by
  have key : ∀ k, (reachStep c.G A)^[k] {l} ⊆ C := by
    intro k
    induction k with
    | zero => simpa using hl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro x hx
      rcases mem_union.1 hx with h | h
      · exact ih h
      · obtain ⟨hxA, m, hm, hxm⟩ := mem_filter.1 h
        exact hC.2 x hxA m (ih hm) hxm
  exact key n

lemma comp_eq_of_mem {A : Finset (Fin n)} {j m : Fin n} (hj : j ∈ A) (hm : m ∈ comp c.G A j) :
    comp c.G A m = comp c.G A j := by
  apply Subset.antisymm (comp_subset_closed (closed_comp hj) hm)
  -- every point of a path from `j` to `m` lies in `comp A m`
  have hmA : m ∈ A := comp_subset _ _ hj hm
  have hpath := mem_comp_path c.G A c.gsym hm
  have key : ∀ a : comp c.G A j, Relation.ReflTransGen (fun a b : comp c.G A j => c.G a b ≠ 0) a ⟨m, hm⟩ →
      (a : Fin n) ∈ comp c.G A m := by
    intro a ha
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => exact self_mem_comp _ _ _
    | head hab _ ih => exact comp_closed _ _ ih (comp_subset _ _ hj (Subtype.prop _)) hab
  intro x hx
  -- `x` is joined to `j`, and `j` to `m`
  have hjm := key ⟨j, self_mem_comp _ _ _⟩ hpath
  exact comp_subset_closed (closed_comp hmA) hjm hx

/-! ### Replays -/

variable (c)

/-- Replay the firings of `L` from `W`. -/
def rpW : Vec n → List (Fin n) → Vec n
  | W, [] => W
  | W, l :: L => rpW (c.fire W l) L

/-- Every replayed firing is at a positive pairing. -/
def PosL : Vec n → List (Fin n) → Prop
  | _, [] => True
  | W, l :: L => 0 < c.p W l ∧ PosL (c.fire W l) L

lemma rpW_append (W : Vec n) (L : List (Fin n)) (l : Fin n) :
    c.rpW W (L ++ [l]) = c.fire (c.rpW W L) l := by
  induction L generalizing W with
  | nil => rfl
  | cons a L ih => exact ih _

lemma posL_append (W : Vec n) (L : List (Fin n)) (l : Fin n) :
    c.PosL W (L ++ [l]) ↔ c.PosL W L ∧ 0 < c.p (c.rpW W L) l := by
  induction L generalizing W with
  | nil => simp [PosL, rpW]
  | cons a L ih => simp only [List.cons_append, PosL, ih, rpW, and_assoc]

lemma rpW_off (W : Vec n) {C : Finset (Fin n)} :
    ∀ L : List (Fin n), (∀ x ∈ L, x ∈ C) → ∀ m, m ∉ C → c.rpW W L m = W m
  | [], _, _, _ => rfl
  | l :: L, hL, m, hm => by
    simp only [rpW]
    rw [rpW_off _ L (fun x hx => hL x (by simp [hx])) m hm]
    have hlm : m ≠ l := fun h => hm (h ▸ hL l (by simp))
    simp [fire, ev, Pi.single_apply, hlm]

/-- **Firing bound**: a positive replay inside a positive definite block `C` has at most `4|C|²` firings. -/
lemma posL_length_le {C : Finset (Fin n)} (hG : UGFinite.GCM (GJ c C)) (hpd : UGFinite.PosDefZ (GJ c C)) :
    ∀ (L : List (Fin n)) (W : Vec n), (∀ x ∈ L, x ∈ C) → c.PosL W L → L.length ≤ 4 * C.card ^ 2 := by
  have key : ∀ (L : List (Fin n)) (W : Vec n), (∀ x ∈ L, x ∈ C) → c.PosL W L →
      UGFinite.N hG hpd (qW c C (c.rpW W L)) + L.length = UGFinite.N hG hpd (qW c C W) := by
    intro L
    induction L with
    | nil => intro W _ _; rfl
    | cons l L ih =>
      intro W hL hP
      have hl : l ∈ C := hL l (by simp)
      obtain ⟨hpos, hP'⟩ := hP
      have h1 := ih (c.fire W l) (fun x hx => hL x (by simp [hx])) hP'
      have h2 := UGFinite.N_fire hG hpd (qW c C W) (i := ⟨l, hl⟩) hpos
      rw [← qW_fire' c C W hl] at h2
      simp only [rpW, List.length_cons]
      omega
  intro L W hL hP
  have h1 := key L W hL hP
  have h2 := LinN.N_le_sq hG hpd (qW c C W)
  rw [Fintype.card_coe] at h2
  omega

/-- An affine null vector does not live inside a positive definite block. -/
lemma not_affNull_of_pd {C J : Finset (Fin n)} (hJC : J ⊆ C) (hJ : J.Nonempty)
    (hpd : UGFinite.PosDefZ (GJ c C)) (haff : AffNull c.G J) : False := by
  obtain ⟨d, hd1, hd0, hdG⟩ := haff
  set x : C → ℤ := fun a => d a
  have hx : x ≠ 0 := by
    obtain ⟨l, hl⟩ := hJ
    intro h
    have := congrFun h ⟨l, hJC hl⟩
    have := hd1 l hl
    simp only [x, Pi.zero_apply] at *
    omega
  have hQ := hpd x hx
  have hzero : UGFinite.Q (GJ c C) x x = 0 := by
    unfold UGFinite.Q
    have e : ∀ a : C, ∑ b : C, x a * GJ c C a b * x b = d a * ∑ m, c.G a m * d m := by
      intro a
      rw [Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ C) (fun m _ hm => by
        have : m ∉ J := fun h => hm (hJC h)
        simp [hd0 m this])]
      rw [← Finset.sum_coe_sort C]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [x, GJ]; ring
    rw [Finset.sum_congr rfl fun a _ => e a]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : (a : Fin n) ∈ J
    · rw [hdG a ha, mul_zero]
    · rw [hd0 a ha, zero_mul]
  omega

end Ctx

end QuiverMutation.SimpleDesc.Phase

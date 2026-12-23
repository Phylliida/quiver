import QuiverMutation.SimpleDesc.PhaseCostKInv3
import QuiverMutation.SimpleDesc.PhaseTP
import QuiverMutation.SimpleDesc.EvictPrune

/-!
# Validity of the per-phase budgets: the run of a phase

Along a phase of a call on an input with unit diagonal (framework `ElemT c F (TP c) (TR c) (QC c)`), the budgeted
procedures of `phaseK` return exactly what the procedures of `phase` return, and the ghost invariant `KI` holds
after every continuing outcome (`KRel`). Hence `phaseK_eq : c.phaseK F W = c.phase F W` at every phase start.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGFinite

variable {n : ℕ}

namespace Ctx

variable (c : Ctx n)

/-- The budgeted outcome `r` is the outcome `o`, and the ghost invariant holds after `cont`. -/
def KRel (W₀ : Vec n) (A : Finset (Fin n)) (o : PO n) (r : PO n × KS) : Prop :=
  r.1 = o ∧ ∀ W', o = .cont W' → c.KIx W₀ A W' r.2

variable {c}

lemma chk_cont_eq {X W' : Vec n} (h : c.chk X = .cont W') : W' = X := by
  unfold chk at h
  split at h <;> simp_all

lemma tp_off {W₀ W : Vec n} {A : Finset (Fin n)} (hP : TP c W₀ A W) : ∀ m, m ∉ A → W m = W₀ m := by
  intro m hm
  by_contra h
  exact hm (hP.supp m h)

/-- The firing budget is not exhausted before a firing at a new label. -/
lemma KI_budget_new {W₀ W : Vec n} {A : Finset (Fin n)} {s : KS} {hist : List (Fin n)}
    {Fd FdF : Finset (Fin n)} (hK : c.KI W₀ A W s hist Fd FdF) {j : Fin n} (hjA : j ∉ A) : s.fc < fireBud n := by
  have h1 := hK.cnt A (closed_self A)
  rw [← hK.fc_eq] at h1
  have h2 := card_lt_of_not_mem hjA
  have : A.card ^ 2 < n ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
  unfold fireBud; omega

lemma fireK_of_lt {W : Vec n} {i : Fin n} {s : KS} (h : s.fc < fireBud n) :
    c.fireK W i s = (c.chk (c.fire W i), ⟨s.fc + 1, s.fs⟩) := by
  unfold fireK; rw [if_neg (by omega)]

variable {F : Fuel} (hcO : CtxOK c) (hE : ElemT c F (TP c) (TR c) (QC c))
include hcO hE

lemma pdSortK_rel (W₀ : Vec n) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j₀ : Fin n} (hj₀ : j₀ ∈ A)
    (hnaff : ¬ ∀ l ∈ comp c.G A j₀, gb c.G b l = 0) :
    ∀ (k : ℕ) (W : Vec n) (s : KS), TP c W₀ A W → c.KIx W₀ A W s →
      c.KRel W₀ A (c.pdSort (comp c.G A j₀) k W) (c.pdSortK (comp c.G A j₀) k W s)
  | 0, _, _, _, _ => ⟨rfl, fun _ h => by simp [Ctx.pdSort] at h⟩
  | k + 1, W, s, hP, hKx => by
    have hCA := comp_subset c.G A hj₀
    have hCS : ∀ l ∈ comp c.G A j₀, c.inS l := fun l hl => hgi.ok.inS l (hCA hl)
    have hG := hcO.gcmJ hCS
    have hpd := pd_of_GI hcO hgi hj₀ hnaff
    obtain ⟨hist, Fd, FdF, hK⟩ := hKx
    unfold pdSort pdSortK
    rcases hl : (List.finRange n).find? (fun l => decide (l ∈ comp c.G A j₀) && decide (0 < c.p W l))
      with _ | l
    · exact ⟨rfl, fun W' h => by cases h; exact ⟨hist, Fd, FdF, hK⟩⟩
    · have hl' := List.find?_some hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      obtain ⟨hlt, hK'⟩ := KI_pdFire hK hj₀ hl'.1 hl'.2 (tp_off hP) hG hpd
      dsimp only
      rw [fireK_of_lt hlt]
      have h := hE.fire W₀ A W l hP (hCS l hl'.1) hl'.2
      rw [insert_eq_of_mem (hCA hl'.1)] at h
      rcases hch : c.chk (c.fire W l) with W'' | ⟨W'', ε⟩ | ⟨W'', A'⟩ | _ | _
      · have he := chk_cont_eq hch
        subst he
        rw [hch] at h
        have := pdSortK_rel W₀ hgi hj₀ hnaff k (c.fire W l) ⟨s.fc + 1, s.fs⟩ h ⟨_, _, _, hK'⟩
        exact this
      all_goals exact ⟨rfl, fun _ h => by simp [PO.bind] at h⟩

lemma affOpK_rel (W₀ : Vec n) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j : Fin n} (hj : j ∈ A)
    (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0) (W : Vec n) (s : KS) (hP : TP c W₀ A W)
    (hKx : c.KIx W₀ A W s) :
    c.KRel W₀ A (c.affOp (comp c.G A j) (marks (comp c.G A j) b) F.corr W)
      (c.affOpK (comp c.G A j) (marks (comp c.G A j) b) F.corr W s) := by
  obtain ⟨hist, Fd, FdF, hK⟩ := hKx
  have hT := hE.aff W₀ A b W j hP hgi hj haff
  have hAN := affNull_comp hgi hj haff
  set J := comp c.G A j with hJdef
  have hsorted : ∀ W', c.affOp J (marks J b) F.corr W = .cont W' →
      (∀ l ∈ J, c.p W' l ≤ 0) ∧ ∀ l, l ∉ J → W' l = W l := by
    intro W' h
    rw [h] at hT
    exact ⟨hT.2.1, hT.2.2⟩
  unfold affOpK
  split_ifs with h0 hL hb
  · refine ⟨by unfold affOp; rw [if_pos h0], fun W' h => ?_⟩
    unfold affOp at h; rw [if_pos h0] at h; cases h
    exact ⟨hist, Fd, FdF, hK⟩
  · exfalso
    have hd : Disjoint FdF J := by
      rw [Finset.disjoint_left]
      intro x hxF hxJ
      apply h0
      intro m hm
      exact hK.neg x hxF m ((comp_eq_of_mem hj hxJ) ▸ hm)
    have h1 : (FdF ∪ J).card ≤ n := (card_le_univ _).trans (by simp)
    rw [card_union_of_disjoint hd, ← hK.fs] at h1
    omega
  · refine ⟨?_, fun W' h => ?_⟩
    · unfold affOp; rw [if_neg h0, if_pos hL]
      rcases c.corrLoop J F.corr (W + c.foldT J (marks J b) W) with _ | W' <;> rfl
    · obtain ⟨hneg', hloc⟩ := hsorted W' h
      exact ⟨hist, _, _, (KI_fold hK hj hAN h0 hloc hneg').2⟩
  · refine ⟨rfl, fun W' h => ?_⟩
    obtain ⟨hneg', hloc⟩ := hsorted W' h
    exact ⟨hist, _, FdF, KI_affOp hK hj hAN hloc hneg'⟩

lemma sortCompK_rel (W₀ : Vec n) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j : Fin n} (hj : j ∈ A)
    (W : Vec n) (s : KS) (hP : TP c W₀ A W) (hKx : c.KIx W₀ A W s) :
    c.KRel W₀ A (c.sortComp F (comp c.G A j) b W) (c.sortCompK F (comp c.G A j) b W s) := by
  unfold sortComp sortCompK
  split_ifs with haff
  · exact affOpK_rel hcO hE W₀ hgi hj haff W s hP hKx
  · exact pdSortK_rel hcO hE W₀ hgi hj haff F.pd W s hP hKx

lemma sortAllK_rel (hFu : FuelOK F n) (W₀ : Vec n) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) :
    ∀ (l : List (Fin n)) (W : Vec n) (s : KS), (∀ j ∈ l, j ∈ A) → TP c W₀ A W → c.KIx W₀ A W s →
      c.KRel W₀ A (c.sortAll F A b l W) (c.sortAllK F A b l W s)
  | [], W, s, _, _, hKx => ⟨rfl, fun W' h => by cases h; exact hKx⟩
  | j :: l, W, s, hl, hP, hKx => by
    have hj := hl j (List.mem_cons_self ..)
    obtain ⟨r1, r2⟩ := sortCompK_rel hcO hE W₀ hgi hj W s hP hKx
    have hT := sortComp_tok hcO hE hFu W₀ hgi hj hP
    unfold sortAll sortAllK
    generalize c.sortCompK F (comp c.G A j) b W s = r at r1 r2 ⊢
    obtain ⟨o, s'⟩ := r
    simp only at r1 r2
    subst r1
    rcases hsc : c.sortComp F (comp c.G A j) b W with W' | ⟨W', ε⟩ | ⟨W', A'⟩ | _ | _
    · rw [hsc] at hT r2
      exact sortAllK_rel hFu W₀ hgi l W' s' (fun i hi => hl i (List.mem_cons_of_mem _ hi)) hT.1 (r2 W' rfl)
    all_goals exact ⟨rfl, fun _ h => by simp [PO.bind] at h⟩

end Ctx

end QuiverMutation.SimpleDesc.Phase

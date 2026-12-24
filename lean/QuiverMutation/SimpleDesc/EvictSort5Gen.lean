import QuiverMutation.SimpleDesc.EvictSort5Verify
import QuiverMutation.SimpleDesc.EvictSort5Corr
import QuiverMutation.SimpleDesc.PhaseDom

/-!
# LEVICT step 5: local positive plays and the reference endpoints

* `leastPos`: the least listed label with a property (one pass over the block list); it agrees with PHASE's search
  `List.find?` over `Fin n` (`leastPos_eq_find?`).
* `corrL`: the unchecked positive play on the block (PHASE's `corrLoop`) run on the block list with the pairings
  kept up to date through the neighbour lists (`updP`); `corrL_val`: same value as `corrLoop`.
* `corrLoop_pd_some`, `corrLoop_fold_some`: on a PD component, resp. at a rounded fold, `corrLoop` with enough fuel
  returns `W + R*(p_C)` for **every** sorted total `R*(p_C)`, whatever the fuel beyond the bound (`4|C|²`, resp.
  `96|C|²`).
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed

variable {n : ℕ}

/-! ### The least listed label with a property -/

/-- The least label of the list `L` satisfying `P`. -/
def leastPos (P : Fin n → Prop) [DecidablePred P] : List (Fin n) → Option (Fin n)
  | [] => none
  | l :: ls => if P l then some (match leastPos P ls with | none => l | some a => min l a) else leastPos P ls

lemma leastPos_none (P : Fin n → Prop) [DecidablePred P] :
    ∀ L : List (Fin n), leastPos P L = none ↔ ∀ l ∈ L, ¬ P l
  | [] => by simp [leastPos]
  | l :: ls => by
    unfold leastPos
    split_ifs with h
    · simp only [reduceCtorEq, false_iff, not_forall, not_not, List.mem_cons]; exact ⟨l, Or.inl rfl, h⟩
    · rw [leastPos_none P ls]; simp [h]

lemma leastPos_some (P : Fin n → Prop) [DecidablePred P] :
    ∀ (L : List (Fin n)) (a : Fin n), leastPos P L = some a → a ∈ L ∧ P a ∧ ∀ l ∈ L, P l → a ≤ l
  | [], a, h => by simp [leastPos] at h
  | l :: ls, a, h => by
    unfold leastPos at h
    split_ifs at h with hl
    · simp only [Option.some.injEq] at h
      rcases hr : leastPos P ls with _ | a'
      · rw [hr] at h; subst h
        have hn := (leastPos_none P ls).1 hr
        refine ⟨List.mem_cons_self, hl, fun x hx hPx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact le_rfl
        · exact absurd hPx (hn x hx)
      · rw [hr] at h; dsimp only at h; subst h
        obtain ⟨h1, h2, h3⟩ := leastPos_some P ls a' hr
        refine ⟨?_, ?_, fun x hx hPx => ?_⟩
        · rcases le_total l a' with h | h
          · rw [min_eq_left h]; exact List.mem_cons_self
          · rw [min_eq_right h]; exact List.mem_cons_of_mem _ h1
        · rcases le_total l a' with h | h
          · rw [min_eq_left h]; exact hl
          · rw [min_eq_right h]; exact h2
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (h3 x hx hPx)
    · obtain ⟨h1, h2, h3⟩ := leastPos_some P ls a h
      refine ⟨List.mem_cons_of_mem _ h1, h2, fun x hx hPx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hPx hl
      · exact h3 x hx hPx

lemma find?_of_sorted (q : Fin n → Bool) :
    ∀ (L : List (Fin n)), L.Pairwise (· < ·) → ∀ a ∈ L, q a = true → (∀ l ∈ L, q l = true → a ≤ l) →
      L.find? q = some a
  | [], _, a, ha, _, _ => absurd ha List.not_mem_nil
  | x :: L, hL, a, ha, hqa, hmin => by
    rw [List.find?_cons]
    rw [List.pairwise_cons] at hL
    by_cases hx : q x = true
    · rw [hx]
      rcases List.mem_cons.1 ha with rfl | ha'
      · rfl
      · exact absurd (hmin x List.mem_cons_self hx) (not_le.2 (hL.1 a ha'))
    · have hx' : q x = false := by simpa using hx
      rw [hx']
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact absurd hqa hx
      · exact find?_of_sorted q L hL.2 a ha' hqa fun l hl hql => hmin l (List.mem_cons_of_mem _ hl) hql

lemma pairwise_finRange : (List.finRange n).Pairwise (· < ·) := by
  rw [List.finRange_eq_pmap_range, List.pairwise_pmap]
  refine (List.pairwise_lt_range).imp fun {a b} h _ _ => ?_
  exact h

/-- **The block search agrees with PHASE's search over `Fin n`.** -/
lemma leastPos_eq_find? (P : Fin n → Prop) [DecidablePred P] (L : List (Fin n)) (q : Fin n → Bool)
    (hq : ∀ l, q l = true ↔ (l ∈ L ∧ P l)) : leastPos P L = (List.finRange n).find? q := by
  rcases h : leastPos P L with _ | a
  · symm; rw [List.find?_eq_none]
    intro l _ hl
    exact (leastPos_none P L).1 h l ((hq l).1 hl).1 ((hq l).1 hl).2
  · obtain ⟨h1, h2, h3⟩ := leastPos_some P L a h
    symm
    refine find?_of_sorted q _ pairwise_finRange a (List.mem_finRange a) ((hq a).2 ⟨h1, h2⟩) fun l _ hl => ?_
    exact h3 l ((hq l).1 hl).1 ((hq l).1 hl).2

/-! ### The local positive play -/

/-- Pairings after a firing at `l` with amount `pv l`, updated at `l` and its listed neighbours. -/
def updP (c : Ctx n) (nb : Fin n → List (Fin n)) (pv : Vec n) (l : Fin n) : Vec n :=
  fun j => if j = l ∨ j ∈ nb l then pv j - pv l * c.G l j else pv j

/-- **The unchecked positive play on the block**: a pass over the block list for the least positive label
(`|C| + 1` steps), a firing with the update of the pairings at the label and its listed neighbours
(`2·deg + 4` steps). -/
def corrL (c : Ctx n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n)) :
    ℕ → Vec n → Vec n → Costed (Option (Vec n))
  | 0, _, _ => pure none
  | k + 1, W, pv => do
    tick (Cl.length + 1)
    match leastPos (fun l => 0 < pv l) Cl with
    | none => pure (some W)
    | some l => do
      tick (2 * (nb l).length + 4)
      corrL c Cl nb k (W + pv l • ev l) (updP c nb pv l)

lemma p_fire_single (c : Ctx n) (W : Vec n) (a : ℤ) (l j : Fin n) :
    c.p (W + a • ev l) j = c.p W j - a * c.G l j := by
  rw [p_add]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']; simp

/-- The pairings stay correct on the block after a firing at a block label. -/
lemma updP_correct {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} (hnb : NbOK c C nb)
    {W pv : Vec n} (hpv : ∀ j ∈ C, pv j = c.p W j) {l : Fin n} (hl : l ∈ C) :
    ∀ j ∈ C, updP c nb pv l j = c.p (W + pv l • ev l) j := by
  intro j hj
  rw [p_fire_single, ← hpv j hj]
  unfold updP
  split_ifs with h
  · rfl
  · push Not at h
    have : c.G l j = 0 := by
      by_contra hne
      exact h.2 ((hnb.1 l hl j).2 ⟨hj, h.1, hne⟩)
    rw [this, mul_zero, sub_zero]

/-- **`corrL` is PHASE's `corrLoop`** (given correct pairings on the block). -/
lemma corrL_val {c : Ctx n} {C : Finset (Fin n)} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
    (hCl : ∀ l, l ∈ Cl ↔ l ∈ C) (hnb : NbOK c C nb) :
    ∀ (k : ℕ) (W pv : Vec n), (∀ j ∈ C, pv j = c.p W j) → (corrL c Cl nb k W pv).val = c.corrLoop C k W
  | 0, _, _, _ => rfl
  | k + 1, W, pv, hpv => by
    have hf : leastPos (fun l => 0 < pv l) Cl =
        (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) := by
      refine leastPos_eq_find? _ _ _ fun l => ?_
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨(hCl l).2 h1, by rw [hpv l h1]; exact h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨(hCl l).1 h1, by rw [← hpv l ((hCl l).1 h1)]; exact h2⟩
    simp only [corrL, Ctx.corrLoop, val_bind, val_tick]
    rw [hf]
    rcases hfind : (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) with _ | l
    · rfl
    · have hl := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      simp only [val_bind, val_tick]
      have e : W + pv l • ev l = c.fire W l := by rw [Ctx.fire, hpv l hl.1]
      rw [corrL_val hCl hnb k _ _ (updP_correct hnb hpv hl.1), e]

/-! ### The reference endpoints -/

section Ref

variable {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}

/-- **PD component**: with fuel `> 4|C|²`, `corrLoop` returns `W` plus the sorted total. -/
lemma corrLoop_pd_some (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A)
    (hnaff : ¬ ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) {W : Vec n} {k : ℕ}
    (hk : 4 * (Phase.comp c.G A j).card ^ 2 < k) {t : Phase.comp c.G A j → ℤ}
    (ht : EndTot (GJ c (Phase.comp c.G A j)) (qW c (Phase.comp c.G A j) W) t) :
    c.corrLoop (Phase.comp c.G A j) k W = some (W + extC (Phase.comp c.G A j) t) := by
  set C := Phase.comp c.G A j with hCdef
  have hCA : C ⊆ A := Phase.comp_subset _ _ hj
  have hgcm := hc.gcmJ fun l hl => hgi.ok.inS l (hCA hl)
  have hpd := pd_of_GI hc hgi hj hnaff
  have hN := LinN.N_le_sq hgcm hpd (qW c C W)
  have hcard : Fintype.card C = C.card := Fintype.card_coe C
  have hne := corrLoop_pd hgcm hpd k W (by rw [hcard] at hN; omega)
  obtain ⟨W', hW'⟩ := Option.ne_none_iff_exists'.1 hne
  rw [hW']
  obtain ⟨⟨v, hv, hvR⟩, hoff⟩ := corr_sort c C c.gsym k W W' hW'
  obtain ⟨w, hw, rfl⟩ := ht
  have huniq := (pd_sort_unique hgcm hpd (cutConn_GJ c (Phase.comp_cutConn' c.gsym hj)) hw hv).1
  congr 1
  funext l
  simp only [Pi.add_apply, extC]
  split_ifs with hl
  · have := congrFun huniq ⟨l, hl⟩
    rw [this, hvR]; ring
  · rw [hoff l hl, add_zero]

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} (hF : FInv U h₀ c.E c.h Mt) {x₀ : Fin n}
  (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hF hcp

/-- **Rounded fold**: with fuel `> 96|C|²`, the corrections after the translation return `W` plus the sorted
total (`PHASE-PROOF.md` Theorem 4.1, `Phase.fold_endTot`). -/
lemma corrLoop_fold_some (hgi : GI c A b) (hj : j ∈ A) (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) {W : Vec n}
    (hL : 0 < c.lev (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W) {k : ℕ}
    (hk : 96 * (Phase.comp c.G A j).card ^ 2 < k) {t : Phase.comp c.G A j → ℤ}
    (ht : EndTot (GJ c (Phase.comp c.G A j)) (qW c (Phase.comp c.G A j) W) t) :
    c.corrLoop (Phase.comp c.G A j) k (W + c.foldT (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W) =
      some (W + extC (Phase.comp c.G A j) t) := by
  have hc := ctxOK_of_frame hU hF hcp
  set C := Phase.comp c.G A j with hCdef
  set d := Ctx.marks C b with hddef
  have hAB : AffB (gcmOn c.G A) C d :=
    affine_marks c.gsym hc.diag (hc.obtA hgi.ok.inS) hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj haff
  have hAD := affData_of_affB hc (Phase.comp_subset _ _ hj) hgi.ok.inS hAB
  obtain ⟨hfin, hcard⟩ := fold_corr_bound_card hc hgi hj haff hL
  have hne := corrLoop_ne_none hAD k _ hfin (lt_of_le_of_lt hcard hk)
  obtain ⟨W', hW'⟩ := Option.ne_none_iff_exists'.1 hne
  rw [hW']
  obtain ⟨hend, hoff⟩ := fold_endTot hU hF hcp hgi.ok hj haff hL hW'
  have hlev : Affine.evG (qW c C W) (fun a : C => d a) < 0 := by
    have : Affine.evG (qW c C W) (fun a : C => d a) = -c.lev C d W := by
      simp only [Affine.evG, Ctx.lev, qW, smul_eq_mul]
      rw [neg_neg]
      rw [← Finset.sum_coe_sort C]
    rw [this]; omega
  have huniq := endTot_unique hAD hlev ht hend
  congr 1
  funext l
  simp only [Pi.add_apply, extC]
  split_ifs with hl
  · have := congrFun huniq ⟨l, hl⟩
    simp only at this
    rw [this]; ring
  · rw [hoff l hl, add_zero]

end Frame

end Ref

end QuiverMutation.SimpleDesc.EvictSort5

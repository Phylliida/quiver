import QuiverMutation.SimpleDesc.PhaseCostKDefs
import QuiverMutation.SimpleDesc.PhaseCostVal

/-!
# PHASE with per-phase cut-offs and a step counter: the values

`descendPhKC_val : (descendPhKC F U h₀ fuel).val = descendPhK F U h₀ fuel` and
`descendPhKLC_val : (descendPhKLC F U h₀ fuel N).val = descendPhKL F U h₀ fuel N`, on every input.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix QuiverMutation.Costed

variable {n : ℕ}

/-- `find?` on a filtered list. -/
lemma find?_filter_eq {α : Type} (p q : α → Bool) :
    ∀ l : List α, (l.filter p).find? q = l.find? (fun a => p a && q a)
  | [] => rfl
  | a :: l => by
    by_cases hp : p a = true
    · by_cases hq : q a = true
      · simp [List.filter_cons, hp, hq, List.find?_cons]
      · simp [List.filter_cons, hp, hq, List.find?_cons, find?_filter_eq p q l]
    · simp [List.filter_cons, hp, List.find?_cons, find?_filter_eq p q l]

lemma find?_congr' {α : Type} {p q : α → Bool} :
    ∀ l : List α, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.find?_cons, h a (by simp), find?_congr' l (fun b hb => h b (by simp [hb]))]

lemma mem_jList {J : Finset (Fin n)} {m : Fin n} : m ∈ jList J ↔ m ∈ J := by
  simp [jList]

namespace Ctx

variable (c : Ctx n)

lemma val_bindKC (r : PO n × KS) (f : Vec n → KS → Costed (PO n × KS)) :
    (bindKC r f).val = bindK r (fun W s => (f W s).val) := by
  obtain ⟨o, s⟩ := r
  cases o <;> rfl

lemma fireK_bind_eq (W : Vec n) (i : Fin n) (s : KS) (f : Vec n → KS → PO n × KS) :
    bindK (c.fireK W i s) f = bindK (c.fireK W i s) (fun _ s' => f (c.fire W i) s') := by
  unfold fireK
  split_ifs
  · rfl
  · rcases h : hcheck c.H (c.ht (c.fire W i)) with _ | ε | _ <;> simp [chk, h, bindK]

lemma val_fireKC (W : Vec n) (i : Fin n) (s : KS) (k : Vec n → KS → Costed (PO n × KS)) :
    (c.fireKC W i (c.p W i) s k).val = bindK (c.fireK W i s) (fun W' s' => (k W' s').val) := by
  unfold fireKC fireK
  simp only [val_bind, val_tick]
  split_ifs
  · rfl
  · simp only [val_bind, val_tick]
    unfold chk fire
    rcases hcheck c.H (c.ht (W + c.p W i • ev i)) with _ | ε | _ <;> rfl

lemma val_sweepKC : ∀ (l : List (Fin n)) (W : Vec n) (s : KS), (c.sweepKC l W s).val = c.sweepK l W s
  | [], _, _ => rfl
  | i :: l, W, s => by
    simp only [sweepKC, sweepK, val_bind, val_tick, val_fireKC, val_sweepKC l]

lemma val_pdSortKC (C : Finset (Fin n)) :
    ∀ (f : ℕ) (W pv : Vec n) (s : KS), pv = c.p W → (c.pdSortKC C f W pv s).val = c.pdSortK C f W s
  | 0, _, _, _, _ => rfl
  | f + 1, W, pv, s, hpv => by
    subst hpv
    simp only [pdSortKC, pdSortK, val_bind, val_tick]
    rcases h : (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) with _ | l
    · rfl
    · simp only [val_bind, val_tick, val_fireKC]
      rw [fireK_bind_eq, fireK_bind_eq c W l s (pdSortK c C f)]
      congr 1
      funext W' s'
      exact val_pdSortKC C f _ _ _ (c.updP_eq W _ l)

lemma val_corrLoopKC (J : Finset (Fin n)) :
    ∀ (f : ℕ) (W pv : Vec n), (∀ m ∈ J, pv m = c.p W m) →
      (c.corrLoopKC (jList J) f W pv).val = c.corrLoop J f W
  | 0, _, _, _ => rfl
  | f + 1, W, pv, hpv => by
    have hfind : (jList J).find? (fun l => decide (0 < pv l)) =
        (List.finRange n).find? (fun l => decide (l ∈ J) && decide (0 < c.p W l)) := by
      unfold jList
      rw [find?_filter_eq]
      refine find?_congr' _ fun a _ => ?_
      by_cases ha : a ∈ J
      · simp [ha, hpv a ha]
      · simp [ha]
    simp only [corrLoopKC, corrLoop, val_bind, val_tick]
    rw [hfind]
    rcases h : (List.finRange n).find? (fun l => decide (l ∈ J) && decide (0 < c.p W l)) with _ | l
    · rfl
    · have hl := List.find?_some h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      simp only [val_bind, val_tick]
      rw [hpv l hl.1]
      refine val_corrLoopKC J f _ _ fun m hm => ?_
      rw [if_pos (mem_jList.2 hm), hpv m hm, c.p_add_smul_ev]

lemma val_affOpKC (J : Finset (Fin n)) (d : Vec n) (fc : ℕ) (W : Vec n) (s : KS) :
    (c.affOpKC J d fc W s).val = c.affOpK J d fc W s := by
  unfold affOpKC affOpK
  simp only [val_bind, val_tick]
  split_ifs
  · rfl
  · simp only [val_bind, val_tick]
    rfl
  · simp only [val_bind, val_tick, val_foldTC]
    rw [val_corrLoopKC c J fc _ _ (fun m _ => rfl)]
    rcases c.corrLoop J fc (W + c.foldT J d W) with _ | W' <;> simp
  · simp only [val_bind, val_tick, val_pure]

lemma val_sortCompKC (F : Fuel) (C : Finset (Fin n)) (b W : Vec n) (s : KS) :
    (c.sortCompKC F C b W s).val = c.sortCompK F C b W s := by
  unfold sortCompKC sortCompK
  simp only [val_bind, val_tick]
  split_ifs
  · simp only [val_bind, val_tick, val_affOpKC]
  · simp only [val_bind, val_tick]
    exact c.val_pdSortKC C F.pd W _ s rfl

lemma val_sortAllKC (F : Fuel) (A : Finset (Fin n)) (b : Vec n) :
    ∀ (l : List (Fin n)) (W : Vec n) (s : KS), (c.sortAllKC F A b l W s).val = c.sortAllK F A b l W s
  | [], _, _ => rfl
  | j :: l, W, s => by
    simp only [sortAllKC, sortAllK, val_bind, val_compKC, val_bindKC, val_sortCompKC, val_sortAllKC F A b l]

lemma val_enlargeKC (F : Fuel) : ∀ (f : ℕ) (A : Finset (Fin n)) (b W : Vec n) (s : KS),
    (c.enlargeKC F f A b W s).val = c.enlargeK F f A b W s
  | 0, _, _, _, _ => rfl
  | f + 1, A, b, W, s => by
    simp only [enlargeKC, enlargeK, val_bind, val_chooseJC]
    rcases c.chooseJ A W with _ | j
    · rfl
    · simp only [val_bind, val_tick, val_fireKC]
      congr 1
      funext W₁ s₁
      try simp only [val_bind, val_tick]
      rw [val_growLoopC _ _ _ _ _ rfl]
      rcases growLoop c.G (insert j A) F.grow (Function.update b j 1) with b' | _ | _
      · try simp only [val_bind, val_compKC, val_bindKC, val_sortCompKC]
        congr 1
        funext W₂ s₂
        exact val_enlargeKC F f _ _ _ _
      · rfl
      · rfl

lemma val_phaseKC (F : Fuel) (W : Vec n) : (c.phaseKC F W).val = c.phaseK F W := by
  unfold phaseKC phaseKSC phaseK
  simp only [val_bind, val_tick, val_pure]
  split_ifs
  · rfl
  · simp only [val_bind, val_bindKC, val_sweepKC]
    congr 2
    funext W₁ s₁
    simp only [val_bind, val_tick, val_insertAllC]
    rcases c.insertAll F (c.posList W) ∅ 0 with b | _ | _
    · simp only [val_bind, val_bindKC, val_sortAllKC]
      congr 1
      funext W₂ s₂
      exact c.val_enlargeKC F _ _ _ _ _
    · rfl
    · rfl

end Ctx

section GenericV

variable {phC : Ctx n → Vec n → Costed (PO n)} {ph : Ctx n → Vec n → PO n}
  (hph : ∀ c W, (phC c W).val = ph c W)
include hph

lemma val_callLoopGC (c : Ctx n) : ∀ (k : ℕ) (W : Vec n), (callLoopGC phC c k W).val = callLoopG ph c k W
  | 0, _ => rfl
  | k + 1, W => by
    simp only [callLoopGC, callLoopG, val_bind, hph]
    rcases ph c W with W' | ⟨W', ε⟩ | ⟨W', A⟩ | _ | _
    · rfl
    · rfl
    · exact val_callLoopGC c k W'
    · rfl
    · rfl

lemma val_stepPhGC (F : Fuel) (E : Mat n) (h : Vec n) : (stepPhGC phC F E h).val = stepPhG ph F E h := by
  simp only [stepPhGC, stepPhG, val_bind, val_tick]
  rcases choosePair E h with _ | ⟨x, y⟩
  · rfl
  · simp only
    by_cases h1 : h x = h y
    · simp only [if_pos h1, val_pure]
    · by_cases h2 : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · simp only [if_neg h1, if_pos h2, val_bind, val_tick, val_pure, closeMove]
      · simp only [if_neg h1, if_neg h2, val_bind, val_tick, val_callLoopGC hph]
        rcases callLoopG ph ⟨E, h, y⟩ F.phases 0 with ⟨W, ε⟩ | _ | _ <;> rfl

lemma val_loopPhGC (F : Fuel) : ∀ (f : ℕ) (E : Mat n) (h : Vec n), (loopPhGC phC F f E h).val = loopPhG ph F f E h
  | 0, _, _ => rfl
  | f + 1, E, h => by
    simp only [loopPhGC, loopPhG, val_bind, val_stepPhGC hph]
    rcases stepPhG ph F E h with _ | _ | M | _
    · rfl
    · rfl
    · simp only [val_bind, val_tick]
      exact val_loopPhGC F f _ _
    · rfl

lemma val_descendPhGC (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) :
    (descendPhGC phC F U h₀ fuel).val = descendPhG ph F U h₀ fuel := by
  simp only [descendPhGC, descendPhG, val_bind, val_tick]
  split_ifs
  · rfl
  · exact val_loopPhGC hph F fuel _ _

lemma val_callLoopLGC (c : Ctx n) :
    ∀ (k N : ℕ) (W : Vec n), (callLoopLGC phC c k N W).val = callLoopLG ph c k N W
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | k + 1, N + 1, W => by
    simp only [callLoopLGC, callLoopLG, val_bind, val_tick, hph]
    rcases ph c W with W' | ⟨W', ε⟩ | ⟨W', A⟩ | _ | _
    · rfl
    · rfl
    · simp only [val_bind, val_pure, val_callLoopLGC c k N W']
    · rfl
    · rfl

lemma val_stepPhLGC (F : Fuel) (E : Mat n) (h : Vec n) (N : ℕ) :
    (stepPhLGC phC F E h N).val = stepPhLG ph F E h N := by
  simp only [stepPhLGC, stepPhLG, val_bind, val_tick]
  rcases choosePair E h with _ | ⟨x, y⟩
  · rfl
  · simp only
    by_cases h1 : h x = h y
    · simp only [if_pos h1, val_pure]
    · by_cases h2 : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · simp only [if_neg h1, if_pos h2, val_bind, val_tick, val_pure, closeMove]
        split_ifs <;> rfl
      · simp only [if_neg h1, if_neg h2, val_bind, val_tick, val_callLoopLGC hph]
        rcases callLoopLG ph ⟨E, h, y⟩ F.phases N 0 with ⟨⟨W, ε⟩ | _ | _, m⟩ <;> rfl

lemma val_loopPhLGC (F : Fuel) : ∀ (f : ℕ) (E : Mat n) (h : Vec n) (N : ℕ),
    (loopPhLGC phC F f E h N).val = loopPhLG ph F f E h N
  | 0, _, _, _ => rfl
  | f + 1, E, h, N => by
    simp only [loopPhLGC, loopPhLG, val_bind, val_stepPhLGC hph]
    rcases stepPhLG ph F E h N with ⟨_ | _ | M | _, m⟩
    · rfl
    · rfl
    · simp only [val_bind, val_tick, val_pure, val_loopPhLGC F f]
    · rfl

lemma val_descendPhLRunGC (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) :
    (descendPhLRunGC phC F U h₀ fuel N).val = descendPhLRunG ph F U h₀ fuel N := by
  simp only [descendPhLRunGC, descendPhLRunG, val_bind, val_tick]
  split_ifs
  · rfl
  · exact val_loopPhLGC hph F fuel _ _ _

end GenericV

/-- **The costed run computes `descendPhK`**, on every input. -/
theorem descendPhKC_val (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) :
    (descendPhKC F U h₀ fuel).val = descendPhK F U h₀ fuel :=
  val_descendPhGC (fun c W => c.val_phaseKC F W) F U h₀ fuel

/-- **The costed run computes `descendPhKL`**, on every input. -/
theorem descendPhKLC_val (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel N : ℕ) :
    (descendPhKLC F U h₀ fuel N).val = descendPhKL F U h₀ fuel N := by
  simp only [descendPhKLC, descendPhKL, val_bind, val_pure]
  rw [val_descendPhLRunGC (fun c W => c.val_phaseKC F W)]

end QuiverMutation.SimpleDesc.Phase

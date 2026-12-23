import QuiverMutation.SimpleDesc.PhaseCostDefs

/-!
# PHASE with a step counter: the value is `descendPh`

`descendPhC_val`: `(descendPhC F U h₀ fuel).val = descendPh F U h₀ fuel` for every input. The only non-trivial
points are the maintained vectors: after a firing `W ↦ W + a e_i` the pairings change by `−a G_{i·}`
(`p_add_smul_ev`), and after an increment `b ↦ b + e_l` the vector `G b` changes by `G_{·l}` (`gb_add_ev`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix QuiverMutation.Costed

variable {n : ℕ}

lemma val_gsolveC : ∀ (k : ℕ) (M : Fin k → Fin k → ℚ) (r : Fin k → ℚ),
    (gsolveC k M r).val = Affine.gsolve k M r
  | 0, _, _ => rfl
  | k + 1, M, r => by
    rcases h : (List.finRange (k + 1)).find? (fun i => M i 0 ≠ 0) with _ | i
    · simp only [gsolveC, Affine.gsolve, val_bind, val_tick, h, val_pure]
    · simp only [gsolveC, Affine.gsolve, val_bind, val_tick, h, val_pure, val_gsolveC]

lemma gb_add_ev (G : Mat n) (b : Vec n) (l m : Fin n) : gb G (b + ev l) m = gb G b m + G m l := by
  simp [gb, ev, mul_add, Finset.sum_add_distrib, Pi.single_apply]

lemma val_growLoopC (G : Mat n) (A : Finset (Fin n)) :
    ∀ (k : ℕ) (b g : Vec n), g = (fun m => gb G b m) → (growLoopC G A k b g).val = growLoop G A k b
  | 0, _, _, _ => rfl
  | k + 1, b, g, hg => by
    subst hg
    simp only [growLoopC, growLoop, val_bind]
    rcases h : (List.finRange n).find? (fun l => decide (l ∈ A) && decide (gb G b l < 0)) with _ | l
    · simp [h]
    · simp only [h]
      split_ifs with h6
      · rfl
      · simp only [val_bind]
        exact val_growLoopC G A k _ _ (funext fun m => (gb_add_ev G b l m).symm)

@[simp] lemma val_compC (G : Mat n) (A : Finset (Fin n)) (j : Fin n) : (compC G A j).val = comp G A j := rfl

lemma val_bindC (x : PO n) (f : Vec n → Costed (PO n)) : (bindC x f).val = x.bind (fun W => (f W).val) := by
  cases x <;> rfl

namespace Ctx

variable (c : Ctx n)

lemma p_add_smul_ev (W : Vec n) (a : ℤ) (i j : Fin n) : c.p (W + a • ev i) j = c.p W j - a * c.G i j := by
  simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, add_mul, Finset.sum_add_distrib, Pi.single_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma updP_eq (W : Vec n) (a : ℤ) (i : Fin n) : c.updP (c.p W) a i = c.p (W + a • ev i) :=
  funext fun j => (c.p_add_smul_ev W a i j).symm

lemma val_chkThenC (W : Vec n) (k : Costed (PO n)) :
    (c.chkThenC W k).val = (c.chk W).bind (fun _ => k.val) := by
  rcases h : hcheck c.H (c.ht W) with _ | ε | _ <;> simp [chkThenC, chk, h, PO.bind]

lemma chk_bind_eq (W : Vec n) (f : Vec n → PO n) : (c.chk W).bind f = (c.chk W).bind (fun _ => f W) := by
  rcases h : hcheck c.H (c.ht W) with _ | ε | _ <;> simp [chk, h, PO.bind]

@[simp] lemma val_chkC (W : Vec n) : (c.chkC W).val = c.chk W := by
  rw [chkC, val_chkThenC]
  rcases h : hcheck c.H (c.ht W) with _ | ε | _ <;> simp [chk, h, PO.bind]

lemma val_sweepC : ∀ (l : List (Fin n)) (W : Vec n), (c.sweepC l W).val = c.sweep l W
  | [], _ => rfl
  | i :: l, W => by
    simp only [sweepC, sweep, val_bind, val_chkThenC, val_sweepC l]
    exact (c.chk_bind_eq _ _).symm

lemma val_pdSortC (C : Finset (Fin n)) :
    ∀ (k : ℕ) (W pv : Vec n), pv = c.p W → (c.pdSortC C k W pv).val = c.pdSort C k W
  | 0, _, _, _ => rfl
  | k + 1, W, pv, hpv => by
    subst hpv
    simp only [pdSortC, pdSort, val_bind]
    rcases h : (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) with _ | l
    · simp [h]
    · simp only [h, val_bind, val_chkThenC]
      rw [val_pdSortC C k _ _ (c.updP_eq W _ l)]
      exact (c.chk_bind_eq _ _).symm

lemma val_corrLoopC (J : Finset (Fin n)) :
    ∀ (k : ℕ) (W pv : Vec n), pv = c.p W → (c.corrLoopC J k W pv).val = c.corrLoop J k W
  | 0, _, _, _ => rfl
  | k + 1, W, pv, hpv => by
    subst hpv
    simp only [corrLoopC, corrLoop, val_bind]
    rcases h : (List.finRange n).find? (fun l => decide (l ∈ J) && decide (0 < c.p W l)) with _ | l
    · simp [h]
    · simp only [h, val_bind]
      exact val_corrLoopC J k _ _ (c.updP_eq W _ l)

lemma val_foldTC (J : Finset (Fin n)) (d W : Vec n) : (c.foldTC J d W (c.p W)).val = c.foldT J d W := by
  simp only [foldTC, foldT, fvec, val_bind, val_tick, val_pure, val_gsolveC]
  rfl

lemma val_affOpC (J : Finset (Fin n)) (d : Vec n) (fc : ℕ) (W : Vec n) :
    (c.affOpC J d fc W).val = c.affOp J d fc W := by
  simp only [affOpC, affOp, val_bind, val_tick]
  split_ifs with h1 h2
  · rfl
  · simp only [val_bind, val_tick, val_foldTC]
    rw [val_corrLoopC c J fc _ _ rfl]
    rcases c.corrLoop J fc (W + c.foldT J d W) with _ | W' <;> simp
  · simp only [val_bind, val_tick, val_chkC]
    rfl

lemma val_sortCompC (F : Fuel) (C : Finset (Fin n)) (b W : Vec n) :
    (c.sortCompC F C b W).val = c.sortComp F C b W := by
  simp only [sortCompC, sortComp, val_bind, val_tick]
  split_ifs
  · simp [val_affOpC]
  · simp only [val_bind, val_tick]
    exact c.val_pdSortC C F.pd W _ rfl

lemma val_insertAllC (F : Fuel) :
    ∀ (l : List (Fin n)) (A : Finset (Fin n)) (b : Vec n), (c.insertAllC F l A b).val = c.insertAll F l A b
  | [], _, _ => rfl
  | j :: l, A, b => by
    simp only [insertAllC, insertAll, val_bind, val_tick]
    rw [val_growLoopC _ _ _ _ _ rfl]
    rcases growLoop c.G (insert j A) F.grow (Function.update b j 1) with b' | _ | _
    · exact val_insertAllC F l _ b'
    · rfl
    · rfl

lemma val_sortAllC (F : Fuel) (A : Finset (Fin n)) (b : Vec n) :
    ∀ (l : List (Fin n)) (W : Vec n), (c.sortAllC F A b l W).val = c.sortAll F A b l W
  | [], _ => rfl
  | j :: l, W => by
    simp only [sortAllC, sortAll, val_bind, val_compC, val_bindC, val_sortCompC, val_sortAllC F A b l]

@[simp] lemma val_chooseJC (A : Finset (Fin n)) (W : Vec n) : (c.chooseJC A W).val = c.chooseJ A W := rfl

lemma val_enlargeC (F : Fuel) :
    ∀ (k : ℕ) (A : Finset (Fin n)) (b W : Vec n), (c.enlargeC F k A b W).val = c.enlarge F k A b W
  | 0, _, _, _ => rfl
  | k + 1, A, b, W => by
    simp only [enlargeC, enlarge, val_bind, val_chooseJC]
    rcases c.chooseJ A W with _ | j
    · rfl
    · simp only [val_bind, val_tick, val_chkThenC]
      conv_rhs => rw [c.chk_bind_eq (c.fire W j)]
      congr 1
      funext W₁
      rw [val_growLoopC _ _ _ _ _ rfl]
      rcases growLoop c.G (insert j A) F.grow (Function.update b j 1) with b' | _ | _
      · simp only [val_bind, val_compC, val_bindC, val_sortCompC]
        congr 1
        funext W₂
        exact val_enlargeC F k _ _ _
      · rfl
      · rfl

lemma val_phaseC (F : Fuel) (W : Vec n) : (c.phaseC F W).val = c.phase F W := by
  simp only [phaseC, phase, val_bind, val_tick]
  split_ifs
  · rfl
  · simp only [val_bind, val_bindC, val_sweepC]
    congr 1
    funext W₁
    simp only [val_bind, val_tick, val_insertAllC]
    rcases c.insertAll F (c.posList W) ∅ 0 with b | _ | _
    · simp only [val_bind, val_bindC, val_sortAllC]
      congr 1
      funext W₂
      exact c.val_enlargeC F _ _ _ _
    · rfl
    · rfl

lemma val_callLoopC (F : Fuel) : ∀ (k : ℕ) (W : Vec n), (c.callLoopC F k W).val = c.callLoop F k W
  | 0, _ => rfl
  | k + 1, W => by
    simp only [callLoopC, callLoop, val_bind, val_phaseC]
    rcases c.phase F W with W' | ⟨W', ε⟩ | ⟨W', A⟩ | _ | _
    · rfl
    · rfl
    · exact val_callLoopC F k W'
    · rfl
    · rfl

end Ctx

lemma val_stepPhC (F : Fuel) (E : Mat n) (h : Vec n) : (stepPhC F E h).val = stepPh F E h := by
  simp only [stepPhC, stepPh, val_bind, val_tick]
  rcases choosePair E h with _ | ⟨x, y⟩
  · rfl
  · simp only
    split_ifs
    all_goals try (simp only [val_bind, val_tick, val_pure]; done)
    simp only [val_bind, val_tick, Ctx.val_callLoopC]
    rcases Ctx.callLoop ⟨E, h, y⟩ F F.phases 0 with ⟨W, ε⟩ | _ | _ <;> rfl

lemma val_loopPhC (F : Fuel) : ∀ (fuel : ℕ) (E : Mat n) (h : Vec n), (loopPhC F fuel E h).val = loopPh F fuel E h
  | 0, _, _ => rfl
  | f + 1, E, h => by
    simp only [loopPhC, loopPh, val_bind, val_stepPhC]
    rcases stepPh F E h with _ | _ | M | _
    · rfl
    · rfl
    · simp only [val_bind, val_tick]
      exact val_loopPhC F f _ _
    · rfl

/-- **The costed run computes PHASE**: on every input, `(descendPhC F U h₀ fuel).val = descendPh F U h₀ fuel`. -/
theorem descendPhC_val (F : Fuel) (U : Mat n) (h₀ : Vec n) (fuel : ℕ) :
    (descendPhC F U h₀ fuel).val = descendPh F U h₀ fuel := by
  simp only [descendPhC, descendPh, val_bind, val_tick]
  split_ifs
  · rfl
  · exact val_loopPhC F fuel _ _

end QuiverMutation.SimpleDesc.Phase

import QuiverMutation.SimpleDesc.EvictBitCostDefs

/-!
# Local eviction with bit costs: same values and operation counts as LEVB3's costed versions

`BC.toC` forgets the operand bound; every instrumented function maps to its costed original (every input), e.g.
`(descendEvWKBO OB F U h₀ fuel Ne Na Ni).toC = descendEvWKCO O F U h₀ fuel Ne Na Ni`. Hence the value is
`descendEvWK` (`descendEvWKC_valO`) and the operation count is LEVB3's (`descendEvWKC_costO`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

lemma toC_wloopB (G : Mat n) (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) :
    ∀ (f : ℕ) (wl : List (Fin n)) (b g : Vec n), (wloopB G adj P f wl b g).toC = wloop G adj P f wl b g
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | f + 1, l :: wl, b, g => by
    simp only [wloopB, wloop, BC.toC_bind, toC_btick]
    congr 1; funext u
    by_cases h1 : l ∈ P ∧ g l < 0
    · simp only [if_pos h1]
      by_cases h2 : b l = 6
      · simp only [if_pos h2]; rfl
      · simp only [if_neg h2, BC.toC_bind, toC_btick, toC_wloopB G adj P f]
    · simp only [if_neg h1]; exact toC_wloopB G adj P f wl b g

lemma toC_insGB (G : Mat n) (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) (j : Fin n) (b g : Vec n) :
    (insGB G adj P j b g).toC = insG G adj P j b g := by
  simp only [insGB, insG, BC.toC_bind, toC_btick, toC_wloopB]

lemma toC_insLB (G : Mat n) (adj : Fin n → List (Fin n)) :
    ∀ (ls : List (Fin n)) (P : Finset (Fin n)) (b g : Vec n), (insLB G adj ls P b g).toC = insL G adj ls P b g
  | [], _, _, _ => rfl
  | j :: ls, P, b, g => by
    simp only [insLB, insL, BC.toC_bind, toC_insGB]
    congr 1; funext r
    cases r with
    | ok b' g' => exact toC_insLB G adj ls _ b' g'
    | indef => rfl
    | oof => rfl

lemma toC_growTB (c : Ctx n) (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) :
    (growTB c adj P).toC = growT c adj P := toC_insLB _ _ _ _ _ _

lemma toC_tdInsB (G : Mat n) (adj : Fin n → List (Fin n)) :
    ∀ (ls : List (Fin n)) (P : Finset (Fin n)) (b g : Vec n), (tdInsB G adj ls P b g).toC = tdIns G adj ls P b g
  | [], _, _, _ => rfl
  | l :: ls, P, b, g => by
    simp only [tdInsB, tdIns, BC.toC_bind, toC_tdInsB G adj ls]
    congr 1; funext r
    cases r with
    | stop k rs => rfl
    | oof => rfl
    | all b' g' =>
      simp only [BC.toC_bind, toC_insGB]
      congr 1; funext q
      cases q <;> rfl

lemma toC_witRB (G : Mat n) (adj : Fin n → List (Fin n)) :
    ∀ (f : ℕ) (B : Finset (Fin n)) (rest : List (Fin n)), (witRB G adj f B rest).toC = witR G adj f B rest
  | 0, _, _ => rfl
  | f + 1, B, rest => by
    simp only [witRB, witR, BC.toC_bind, toC_btick, toC_insLB]
    congr 1; funext u; congr 1; funext r₀
    cases r₀ with
    | indef => rfl
    | oof => rfl
    | ok bB gB =>
      simp only [BC.toC_bind, toC_tdInsB]
      congr 1; funext r
      cases r with
      | stop k rs => exact toC_witRB G adj f _ rs
      | all _ _ => rfl
      | oof => rfl

lemma toC_bfsB (D : Dat n) : ∀ (f : ℕ) (q : List (Fin n)) (V : Finset (Fin n)) (out : List (Fin n)),
    (bfsB D f q V out).toC = bfs D f q V out
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | f + 1, u :: q, V, out => by
    simp only [bfsB, bfs, BC.toC_bind, toC_btick, toC_bfsB D f]

lemma toC_pruneCB (c : Ctx n) (x : Fin n) : ∀ (k : ℕ) (A : Finset (Fin n)) (D : Dat n),
    (pruneCB c x k A D).toC = pruneC c x k A D
  | 0, _, _ => rfl
  | k + 1, A, D => by
    simp only [pruneCB, pruneC, BC.toC_bind, toC_growTB]
    congr 1; funext r
    cases r with
    | ok b g => rfl
    | oof => rfl
    | indef =>
      simp only [BC.toC_bind, toC_witRB, toC_btick, toC_pruneCB c x k]
      congr 1; funext K; congr 1; funext u; congr 1; funext res
      rcases res with ⟨_ | _, g, D'⟩ <;> rfl

lemma toC_posCB (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) :
    ∀ (l : List (Fin n)), (posCB c A D l).toC = posC c A D l
  | [] => rfl
  | j :: js => by
    simp only [posCB, posC, BC.toC_bind, toC_btick, toC_posCB c A D js]
    rfl

lemma toC_servCB (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) (snap srv : Finset (Fin n)) :
    ∀ (l : List (Fin n)), (servCB c A D snap srv l).toC = servC c A D snap srv l
  | [] => rfl
  | j :: js => by
    simp only [servCB, servC, BC.toC_bind, toC_btick]
    congr 1; funext u
    by_cases h1 : j ∈ snap ∧ j ∉ srv ∧ c.inS j
    · simp only [if_pos h1, BC.toC_bind, toC_btick]
      congr 1; funext v
      by_cases h2 : 0 < pval c A D j
      · simp only [if_pos h2]; rfl
      · simp only [if_neg h2]; exact toC_servCB c A D snap srv js
    · simp only [if_neg h1]; exact toC_servCB c A D snap srv js

lemma toC_scanDB (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) (d : ℕ) :
    ∀ (l : List (Fin n)), (scanDB c A D d l).toC = scanD c A D d l
  | [] => rfl
  | j :: js => by
    simp only [scanDB, scanD, BC.toC_bind, toC_btick]
    congr 1; funext u
    by_cases h1 : c.inS j ∧ D.len j + (if j ∈ A then 1 else 0) = d
    · simp only [if_pos h1, BC.toC_bind, toC_btick]
      congr 1; funext v
      by_cases h2 : 0 < pval c A D j
      · simp only [if_pos h2]; rfl
      · simp only [if_neg h2]; exact toC_scanDB c A D d js
    · simp only [if_neg h1]; exact toC_scanDB c A D d js

lemma toC_fillCB (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) :
    ∀ (f d : ℕ), (fillCB c A D f d).toC = fillC c A D f d
  | 0, _ => rfl
  | f + 1, d => by
    simp only [fillCB, fillC, BC.toC_bind, toC_scanDB]
    congr 1; funext r
    cases r with
    | some j => rfl
    | none => exact toC_fillCB c A D f (d + 1)

lemma toC_snapCB (c : Ctx n) (s : St n) (D : Dat n) : (snapCB c s D).toC = snapC c s D := by
  unfold snapCB snapC
  split_ifs
  · exact toC_posCB _ _ _ _
  · rfl

lemma toC_entCB (c : Ctx n) (s : St n) (D : Dat n) : (entCB c s D).toC = entC c s D := by
  simp only [entCB, entC, BC.toC_bind, toC_snapCB, toC_servCB]
  congr 1; funext snap; congr 1; funext r
  cases r with
  | some j => rfl
  | none => simp only [BC.toC_bind, toC_fillCB]; rfl

lemma toC_repCB (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) :
    ∀ (k : ℕ) (W pv : Vec n) (hY : ℤ) (Q : List (Fin n)), (repCB c C nb k W pv hY Q).toC = repC c C nb k W pv hY Q
  | _, _, _, _, [] => by cases ‹ℕ› <;> rfl
  | 0, _, _, _, _ :: _ => rfl
  | k + 1, W, pv, hY, l :: Q => by
    simp only [repCB, repC, BC.toC_bind, toC_btick]
    congr 1; funext u
    by_cases h1 : l ∈ C ∧ 0 < pv l
    · simp only [if_pos h1, BC.toC_bind, toC_btick]
      congr 1; funext v
      rcases hcheck c.H (hY - pv l * c.h l) with _ | ε | _
      · exact toC_repCB c C nb k _ _ _ _
      · rfl
      · rfl
    · simp only [if_neg h1]; exact toC_repCB c C nb k W pv hY Q

section Call

variable {O : Orc} (OB : OrcB O)

lemma toC_sortCWB (c : Ctx n) (F : EvFuel) (A' : Finset (Fin n)) (x : Fin n) (b g W1 : Vec n) (hY1 : ℤ)
    (D3 : Dat n) : (sortCWB OB c F A' x b g W1 hY1 D3).toC = sortCW O c F A' x b g W1 hY1 D3 := by
  simp only [sortCWB, sortCW, BC.toC_bind, toC_bfsB, toC_btick]
  congr 1; funext r; congr 1; funext u
  by_cases h1 : ∀ l ∈ r.1, g l = 0
  · simp only [if_pos h1]
    by_cases h2 : ∀ l ∈ r.1, pval c A' D3 l ≤ 0
    · simp only [if_pos h2]; rfl
    · simp only [if_neg h2, BC.toC_bind, OB.sort_toC]
      congr 1; funext o
      cases o with
      | none => rfl
      | some W2 =>
        simp only [BC.toC_bind, toC_btick]
        congr 1; funext v
        rcases hcheck c.H (c.ht W2) with _ | ε | _
        · simp only [BC.toC_bind, toC_btick]
          congr 1; funext w
          split_ifs
          · simp only [BC.toC_bind, OB.large_toC]; rfl
          · rfl
        · rfl
        · rfl
  · simp only [if_neg h1, BC.toC_bind, OB.sort_toC]
    congr 1; funext o
    cases o with
    | none => rfl
    | some W2 =>
      simp only [BC.toC_bind, toC_btick]
      congr 1; funext v
      rcases hcheck c.H (c.ht W2) with _ | ε | _
      · rfl
      · dsimp only; simp only [BC.toC_bind, toC_btick, toC_repCB, BC.toC_pure]
      · dsimp only; simp only [BC.toC_bind, toC_btick, toC_repCB, BC.toC_pure]

lemma toC_admTailWB (c : Ctx n) (F : EvFuel) (s : St n) (snap srv : Finset (Fin n)) (x : Fin n)
    (A : Finset (Fin n)) (b g : Vec n) (D1 : Dat n) (hY : ℤ) (o : HC) :
    (admTailWB OB c F s snap srv x A b g D1 hY o).toC = admTailW O c F s snap srv x A b g D1 hY o := by
  cases o with
  | stop ε => rfl
  | rej => rfl
  | cont =>
    simp only [admTailWB, admTailW, BC.toC_bind, toC_sortCWB]
    congr 1; funext r
    rcases r with ⟨_ | _ | _ | _ | _, i⟩
    · simp only [BC.toC_bind, toC_btick]; rfl
    all_goals rfl

lemma toC_admCWB (c : Ctx n) (F : EvFuel) (s : St n) (snap srv : Finset (Fin n)) (x : Fin n)
    (A : Finset (Fin n)) (b g : Vec n) (D1 : Dat n) (hY : ℤ) :
    (admCWB OB c F s snap srv x A b g D1 hY).toC = admCW O c F s snap srv x A b g D1 hY := by
  simp only [admCWB, admCW, BC.toC_bind, toC_btick, toC_admTailWB]

lemma toC_selCWB (c : Ctx n) (F : EvFuel) (Ne Na Ni : ℕ) (s : St n) (D : Dat n) (hY : ℤ) :
    (selCWB OB c F Ne Na Ni s D hY).toC = selCW O c F Ne Na Ni s D hY := by
  simp only [selCWB, selCW, BC.toC_bind, toC_entCB]
  congr 1; funext e
  cases e.1 with
  | none => rfl
  | some x =>
    simp only [BC.toC_bind, toC_pruneCB]
    congr 1; funext p
    cases p.1 with
    | oof => rfl
    | ok A b evs =>
      simp only [BC.toC_bind, toC_btick]
      congr 1; funext u
      split_ifs
      · rfl
      · simp only [BC.toC_bind, toC_btick, toC_admCWB]
        congr 1; funext r; congr 1; funext v
        split_ifs <;> rfl

lemma toC_evLoopCWB (c : Ctx n) (F : EvFuel) : ∀ (k Ne Na Ni : ℕ) (s : St n) (D : Dat n) (hY : ℤ),
    (evLoopCWB OB c F k Ne Na Ni s D hY).toC = evLoopCW O c F k Ne Na Ni s D hY
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, Ne, Na, Ni, s, D, hY => by
    simp only [evLoopCWB, evLoopCW, BC.toC_bind, toC_selCWB]
    congr 1; funext r
    rcases r with ⟨_ | (_ | _ | _ | _), cnt, D', hY'⟩
    · rfl
    · simp only [BC.toC_bind, toC_evLoopCWB c F k]; rfl
    all_goals rfl

lemma toC_callCWB (c : Ctx n) (F : EvFuel) (Ne Na Ni : ℕ) :
    (callCWB OB c F Ne Na Ni).toC = callCW O c F Ne Na Ni := by
  simp only [callCWB, callCW, BC.toC_bind, toC_btick, toC_evLoopCWB]

lemma toC_stepEvL3B (F : EvFuel) (E : Mat n) (h : Vec n) (Ne Na Ni : ℕ) :
    (stepEvL3B OB F E h Ne Na Ni).toC = stepEvL3C O F E h Ne Na Ni := by
  simp only [stepEvL3B, stepEvL3C, BC.toC_bind, toC_btick]
  congr 1; funext u
  rcases choosePair E h with _ | ⟨x, y⟩
  · rfl
  · simp only
    by_cases h1 : h x = h y
    · simp only [if_pos h1]; rfl
    · simp only [if_neg h1, BC.toC_bind, toC_btick]
      congr 1; funext v
      by_cases h2 : ∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0
      · simp only [if_pos h2]
        split_ifs <;> rfl
      · simp only [if_neg h2, BC.toC_bind, toC_btick, toC_callCWB]; rfl

lemma toC_loopEvL3B (F : EvFuel) : ∀ (f : ℕ) (E : Mat n) (h : Vec n) (Ne Na Ni : ℕ),
    (loopEvL3B OB F f E h Ne Na Ni).toC = loopEvL3C O F f E h Ne Na Ni
  | 0, _, _, _, _, _ => rfl
  | f + 1, E, h, Ne, Na, Ni => by
    simp only [loopEvL3B, loopEvL3C, BC.toC_bind, toC_stepEvL3B]
    congr 1; funext r
    rcases r with ⟨_ | _ | M | _, cnt, T⟩
    · rfl
    · rfl
    · simp only [BC.toC_bind, toC_btick, toC_loopEvL3B F f]; rfl
    · rfl

lemma toC_descendEvWKRunBO (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) :
    (descendEvWKRunBO OB F U h₀ fuel Ne Na Ni).toC = descendEvWKRunCO O F U h₀ fuel Ne Na Ni := by
  simp only [descendEvWKRunBO, descendEvWKRunCO, BC.toC_bind, toC_btick]
  congr 1; funext u
  by_cases h1 : unitDiag U = true
  · simp only [if_pos h1, BC.toC_bind, toC_btick]
    congr 1; funext v
    by_cases h2 : ((List.finRange n).any fun j => decide (h₀ j = 0)) = true
    · simp only [if_pos h2]; rfl
    · simp only [if_neg h2, BC.toC_bind, toC_btick, toC_loopEvL3B]
  · simp only [if_neg h1]; rfl

/-- **Same values and operation counts**: the instrumented run maps to LEVB3's costed run. -/
theorem toC_descendEvWKBO (F : EvFuel) (U : Mat n) (h₀ : Vec n) (fuel Ne Na Ni : ℕ) :
    (descendEvWKBO OB F U h₀ fuel Ne Na Ni).toC = descendEvWKCO O F U h₀ fuel Ne Na Ni := by
  simp only [descendEvWKBO, descendEvWKCO, BC.toC_bind, toC_descendEvWKRunBO]; rfl

end Call

end QuiverMutation.SimpleDesc.Evict

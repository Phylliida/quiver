import QuiverMutation.SimpleDesc.EvictBitsOrcB

/-!
# LEVICT bit costs: the instrumented oracle is the costed oracle (`toC` lemmas)

For every function of `EvictBitsOrcB.lean`, forgetting the operand bound gives the costed original, on every input:
same value and same operation count. Headlines: `toC_sortBlockC2B`, `toC_largeCB`.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

lemma costed_ext {α : Type} {x y : Costed α} (h1 : x.val = y.val) (h2 : x.cost = y.cost) : x = y := by
  cases x; cases y; simp_all

lemma toC_mergeXB (X : ℕ) (l₁ l₂ : List ℚ) : (mergeXB X l₁ l₂).toC = mergeC l₁ l₂ := rfl

lemma toC_mergeAllXB (X : ℕ) : ∀ rs : List (List ℚ), (mergeAllXB X rs).toC = mergeAllC rs
  | [] => rfl
  | r :: rs => by
    simp only [mergeAllXB, mergeAllC, BC.toC_bind, toC_mergeAllXB X rs, toC_mergeXB]

lemma toC_runsB (l : List ℚ) : (runsB l).toC = runsC l := rfl

lemma toC_sortRunsB (l : List ℚ) : (sortRunsB l).toC = sortRunsC l := by
  simp only [sortRunsB, sortRunsC, BC.toC_bind, toC_runsB, toC_mergeAllXB]

lemma toC_msortB : ∀ (N : ℕ) (l : List ℚ), l.length ≤ N → (msortB l).toC = msortC l
  | 0, l, hl => by
    rw [msortB, msortC_eq, dif_pos (by omega), if_pos (by omega)]; rfl
  | N + 1, l, hl => by
    rw [msortB, msortC_eq]
    by_cases h : l.length < 2
    · rw [dif_pos h, if_pos h]; rfl
    · rw [dif_neg h, if_neg h]
      have h1 : (l.take (l.length / 2)).length ≤ N := by simp only [List.length_take]; omega
      have h2 : (l.drop (l.length / 2)).length ≤ N := by simp only [List.length_drop]; omega
      simp only [BC.toC_bind, toC_btick, toC_msortB N _ h1, toC_msortB N _ h2, toC_mergeXB]

lemma toC_msortB' (l : List ℚ) : (msortB l).toC = msortC l := toC_msortB _ l le_rfl

lemma toC_bucketAuxB (X : ℕ) (rs : List (List ℚ)) : ∀ bs : List ℕ, (bucketAuxB X rs bs).toC = bucketAux rs bs
  | [] => rfl
  | b :: bs => by
    simp only [bucketAuxB, bucketAux, BC.toC_bind, toC_mergeAllXB, toC_bucketAuxB X rs bs, toC_mergeXB]

lemma toC_bucketB (Xl : List ℚ) (B : ℕ) : (bucketB Xl B).toC = bucketC Xl B := by
  simp only [bucketB, bucketC, BC.toC_bind, toC_runsB, toC_btick, toC_bucketAuxB]

lemma toC_dtBucketB (Xl : List ℚ) : (dtBucketB Xl).toC = dtBucketC Xl := by
  simp only [dtBucketB, dtBucketC, BC.toC_bind, toC_runsB, toC_btick, toC_bucketAuxB]

lemma toC_stepDB (Xl : List ℚ) : (stepDB Xl).toC = stepDC Xl := by
  simp only [stepDB, stepDC, BC.toC_bind, toC_runsB, toC_btick, toC_mergeAllXB]

lemma toC_sortSelB (l : List ℚ) : (sortSelB l).toC = sortSelC l := by
  unfold sortSelB sortSelC
  simp only [BC.toC_bind, toC_btick]
  congr 1; funext u
  by_cases h : desc l ≤ 4
  · rw [if_pos h, if_pos h, toC_sortRunsB]
  · rw [if_neg h, if_neg h, toC_msortB']

lemma toC_totAB (m : ℕ) (p : Fin m → ℤ) : (totAB m p).toC = totAC m p := by
  simp only [totAB, totAC, BC.toC_bind, toC_btick, toC_sortSelB, BC.toC_pure]

lemma toC_totDB (k : ℕ) (p : Fin (k + 2) → ℤ) : (totDB k p).toC = totDC k p := by
  unfold totDB totDC dSortB
  by_cases h : desc (lamD_list k p) ≤ 4
  · simp only [if_pos h, BC.toC_bind, toC_btick, toC_stepDB, BC.toC_pure]
  · simp only [if_neg h, BC.toC_bind, toC_btick, toC_msortB', BC.toC_pure]
    exact costed_ext rfl (by simp only [Costed.cost_bind, cost_tick, Costed.val_bind, val_tick]; omega)

lemma toC_atSelB (n : ℕ) (L : ℚ) (l : Fin (n + 1) → ℚ) : (atSelB n L l).toC = atSel n L l := by
  unfold atSelB atSel
  by_cases h : smallT L l (n + 1)
  · rw [if_pos h, if_pos h, toC_bucketB]
  · rw [if_neg h, if_neg h, toC_msortB']

lemma toC_totAtB2 (n : ℕ) (p : Option (Fin n) → ℤ) : (totAtB2 n p).toC = totAtC2 n p := by
  simp only [totAtB2, totAtC2, BC.toC_bind, toC_btick, toC_atSelB, BC.toC_pure]

lemma toC_dtSortSmallB (X k : ℕ) (L : ℚ) (l : Fin (k + 2) → ℚ) :
    (dtSortSmallB X k L l).toC = dtSortSmallC k L l := by
  simp only [dtSortSmallB, dtSortSmallC, BC.toC_bind, toC_btick, toC_dtBucketB, BC.toC_pure]

lemma toC_dtSelB (X k : ℕ) (L : ℚ) (l : Fin (k + 2) → ℚ) : (dtSelB X k L l).toC = dtSel k L l := by
  unfold dtSelB dtSel
  by_cases h : smallT L l (k + 3)
  · rw [if_pos h, if_pos h, toC_dtSortSmallB]
  · rw [if_neg h, if_neg h, toC_msortB']

lemma toC_totDtB2 (k : ℕ) (p : Option (Fin (k + 2)) → ℤ) : (totDtB2 k p).toC = totDtC2 k p := by
  simp only [totDtB2, totDtC2, BC.toC_bind, toC_btick, toC_dtSelB, BC.toC_pure]

lemma toC_tryModelB {J : Type} [Fintype J] [DecidableEq J] (c : Ctx n) (C : Finset (Fin n))
    (nb : Fin n → List (Fin n)) (Gm : Matrix J J ℤ) (mnb : J → List J) (idx : J → ℕ) (unidx : ℕ → Option J)
    (L : List (Fin n)) (d₀ : Fin n) (ok : (J → Fin n) → Prop) [DecidablePred ok] (ex : ℕ)
    {totB : (J → ℤ) → BC (J → ℤ)} {totC : (J → ℤ) → Costed (J → ℤ)} (h : ∀ p, (totB p).toC = totC p)
    (pv : Vec n) :
    (tryModelB c C nb Gm mnb idx unidx L d₀ ok ex totB pv).toC = tryModelC c C nb Gm mnb idx unidx L d₀ ok totC pv := by
  unfold tryModelB tryModelC
  simp only [BC.toC_bind, toC_btick]
  congr 1; funext u
  split_ifs
  · simp only [BC.toC_bind, h, BC.toC_pure]
  · rfl

lemma toC_pdModelsB (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Cl : List (Fin n))
    (d₀ : Fin n) (pv : Vec n) : (pdModelsB c C nb Cl d₀ pv).toC = pdModelsC c C nb Cl d₀ pv := by
  unfold pdModelsB pdModelsC
  simp only [BC.toC_bind, toC_btick, toC_tryModelB _ _ _ _ _ _ _ _ _ _ _ (toC_totAB _),
    toC_tryModelB _ _ _ _ _ _ _ _ _ _ _ (toC_totDB _)]
  congr 1; funext u; congr 1; funext r
  cases r <;> simp only [BC.toC_bind, toC_btick, BC.toC_pure,
    toC_tryModelB _ _ _ _ _ _ _ _ _ _ _ (toC_totDB _)]

lemma toC_affModelsB2 (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Cl : List (Fin n))
    (d₀ : Fin n) (b pv : Vec n) : (affModelsB2 c C nb Cl d₀ b pv).toC = affModelsC2 c C nb Cl d₀ b pv := by
  unfold affModelsB2 affModelsC2
  simp only [BC.toC_bind, toC_btick, toC_tryModelB _ _ _ _ _ _ _ _ _ _ _ (toC_totAtB2 _)]
  congr 1; funext u; congr 1; funext r
  cases r <;> simp only [BC.toC_bind, toC_btick, BC.toC_pure,
    toC_tryModelB _ _ _ _ _ _ _ _ _ _ _ (toC_totDtB2 _)]

/-- `gsolveB` is `gsolveC` (copy of `Phase.toC_gsolveB`, whose file is not imported here). -/
lemma toC_gsolveBO : ∀ (k : ℕ) (M : Fin k → Fin k → ℚ) (r : Fin k → ℚ), (gsolveB k M r).toC = gsolveC k M r
  | 0, _, _ => rfl
  | k + 1, M, r => by
    simp only [gsolveB, gsolveC, BC.toC_bind, toC_btick]
    congr 1; funext u
    cases (List.finRange (k + 1)).find? (fun i => M i 0 ≠ 0) with
    | none => rfl
    | some i =>
      simp only [BC.toC_bind, toC_btick, toC_gsolveBO k, BC.toC_pure]

lemma toC_foldTLB (c : Ctx n) (Cl : List (Fin n)) (d pv : Vec n) : (foldTLB c Cl d pv).toC = foldTLC c Cl d pv := by
  simp only [foldTLB, foldTLC, BC.toC_bind, toC_btick, toC_gsolveBO, BC.toC_pure]
  rfl

lemma toC_corrLB (c : Ctx n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n)) :
    ∀ (k : ℕ) (W pv : Vec n), (corrLB c Cl nb k W pv).toC = corrL c Cl nb k W pv
  | 0, _, _ => rfl
  | k + 1, W, pv => by
    simp only [corrLB, corrL, BC.toC_bind, toC_btick]
    congr 1; funext u
    cases leastPos (fun l => 0 < pv l) Cl with
    | none => rfl
    | some l => simp only [BC.toC_bind, toC_btick, toC_corrLB c Cl nb k]

lemma toC_sortBlockCXB (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) :
    (sortBlockCXB c F C b W Cl nb pv hY).toC = sortBlockCX c F C b W Cl nb pv hY := by
  unfold sortBlockCXB sortBlockCX
  simp only [BC.toC_bind, toC_btick]
  congr 1; funext u
  rcases Cl with _ | ⟨d₀, rest⟩
  · rfl
  · simp only
    by_cases h1 : (d₀ :: rest).all (fun l => decide (gbL c nb b l = 0))
    · rw [if_pos h1, if_pos h1]
      simp only [BC.toC_bind, toC_btick]
      congr 1; funext u'
      by_cases h2 : (d₀ :: rest).all (fun l => decide (pv l ≤ 0))
      · rw [if_pos h2, if_pos h2]; rfl
      · rw [if_neg h2, if_neg h2]
        simp only [BC.toC_bind, toC_btick]
        congr 1; funext u''
        by_cases h3 : 0 < -(((d₀ :: rest).map fun l => Ctx.marks C b l * pv l).sum)
        · rw [if_pos h3, if_pos h3]
          simp only [BC.toC_bind, toC_affModelsB2]
          congr 1; funext r
          cases r with
          | some t => rfl
          | none => simp only [BC.toC_bind, toC_btick, toC_foldTLB, toC_corrLB]
        · rw [if_neg h3, if_neg h3]
          simp only [BC.toC_bind, toC_btick, BC.toC_pure]
    · rw [if_neg h1, if_neg h1]
      simp only [BC.toC_bind, toC_pdModelsB]
      congr 1; funext r
      cases r with
      | some t => rfl
      | none => simp only [toC_corrLB]

/-- **The instrumented step-5 oracle is the costed oracle** (value and operation count), on every input. -/
theorem toC_sortBlockC2B (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) :
    (sortBlockC2B c F C b W Cl nb pv hY).toC = sortBlockC2 c F C b W Cl nb pv hY := by
  simp only [sortBlockC2B, sortBlockC2, BC.toC_bind, toC_btick, toC_sortBlockCXB]

lemma toC_largeCXB (c : Ctx n) (C : Finset (Fin n)) (b : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
    (pv : Vec n) (d₀ : Fin n) : (largeCXB c C b Cl nb pv d₀).toC = largeCX c C b Cl nb pv d₀ := by
  unfold largeCXB largeCX
  simp only [BC.toC_bind, toC_btick]
  congr 1; funext u
  split_ifs <;> simp only [BC.toC_bind, toC_btick, BC.toC_pure, toC_gsolveBO]

/-- **The instrumented decision of "large" is `largeC`** (value and operation count), on every input. -/
theorem toC_largeCB (c : Ctx n) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) : (largeCB c C b W Cl nb pv).toC = largeC c C b W Cl nb pv := by
  simp only [largeCB, largeC, BC.toC_bind, toC_btick, toC_largeCXB]

end QuiverMutation.SimpleDesc.EvictSort5

import QuiverMutation.SimpleDesc.PhaseCostKRun
import QuiverMutation.SimpleDesc.PhaseCostKOuter
import QuiverMutation.SimpleDesc.PhaseLinTotal

/-!
# Validity of the per-phase budgets: sweep, enlargement, phase, and the whole run

* `phaseK_eq`: at every phase start of a call on an input with unit diagonal, `c.phaseK F W = c.phase F W`.
* `descendPhK_eq`: `descendPhK F U h₀ fuel = descendPh F U h₀ fuel` for `U` with unit diagonal and fuels with
  `FuelOK F n`, `96 n² < F.corr` (e.g. `phaseFuel n Z`).
* `descendPhKL_valid`: on valid inputs (`Valid U h₀ P`, `|h₀ j| < 2^Z`, `1 ≤ Z`), the rule with per-phase budgets and
  the global phase budget `N = 2^25 n³ Z` returns exactly the result of PHASE.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGFinite

variable {n : ℕ}

namespace Ctx

variable {c : Ctx n} {F : Fuel} (hcO : CtxOK c) (hE : ElemT c F (TP c) (TR c) (QC c))
include hcO hE

lemma sweepK_rel (W₀ : Vec n) :
    ∀ (l : List (Fin n)) (A : Finset (Fin n)) (W : Vec n) (s : KS), (∀ i ∈ l, i ∈ c.posList W₀) → l.Nodup →
      (∀ i ∈ l, i ∉ A) → TP c W₀ A W → (∃ hist Fd, c.KI W₀ A W s hist Fd ∅) →
      (c.sweepK l W s).1 = c.sweep l W ∧
        ∀ W', c.sweep l W = .cont W' → ∃ hist Fd, c.KI W₀ (A ∪ l.toFinset) W' (c.sweepK l W s).2 hist Fd ∅
  | [], A, W, s, _, _, _, _, hK => ⟨rfl, fun W' h => by cases h; simpa using hK⟩
  | i :: l, A, W, s, hl, hnd, hA, hP, hK => by
    obtain ⟨hist, Fd, hK⟩ := hK
    have hi := hl i (List.mem_cons_self ..)
    have hiA := hA i (List.mem_cons_self ..)
    have hp : 0 < c.p W i := lt_of_lt_of_le (posList_pos hi) (hP.p_mono hcO hiA (posList_inS hi))
    have hlt := KI_budget_new hK hiA
    have hK' := (KI_insertFire hK hiA hp (tp_off hP) (by simp)).2
    have h := hE.sweep W₀ A W i hP hi hiA
    have hnd' := List.nodup_cons.1 hnd
    unfold sweep sweepK
    rw [fireK_of_lt hlt]
    rcases hch : c.chk (c.fire W i) with W'' | ⟨W'', ε⟩ | ⟨W'', A'⟩ | _ | _
    · have he := chk_cont_eq hch
      subst he
      rw [hch] at h
      obtain ⟨e1, e2⟩ := sweepK_rel W₀ l (insert i A) (c.fire W i) ⟨s.fc + 1, s.fs⟩
        (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hnd'.2
        (fun j hj hjA => by
          rcases mem_insert.1 hjA with rfl | h
          · exact hnd'.1 hj
          · exact hA j (List.mem_cons_of_mem _ hj) h) h ⟨_, _, hK'⟩
      refine ⟨e1, fun W' hW' => ?_⟩
      obtain ⟨hist', Fd', hK''⟩ := e2 W' hW'
      refine ⟨hist', Fd', ?_⟩
      have : insert i A ∪ l.toFinset = A ∪ (i :: l).toFinset := by
        rw [List.toFinset_cons, insert_union, union_insert]
      rw [← this]; exact hK''
    all_goals exact ⟨rfl, fun _ h => by simp [PO.bind] at h⟩

lemma enlargeK_eq (hFu : FuelOK F n) (W₀ : Vec n) :
    ∀ (k : ℕ) (A : Finset (Fin n)) (b W : Vec n) (s : KS), GI c A b → TP c W₀ A W → (∀ m ∈ A, c.p W m ≤ 0) →
      (c.posList W₀).toFinset ⊆ A → (univ.filter fun j => c.inS j ∧ j ∉ A).card < k → c.KIx W₀ A W s →
      (c.enlargeK F k A b W s).1 = c.enlarge F k A b W
  | 0, _, _, _, _, _, _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, A, b, W, s, hgi, hP, hsrt, hpl, hk, hKx => by
    obtain ⟨hist, Fd, FdF, hK⟩ := hKx
    unfold enlarge enlargeK
    rcases hcj : c.chooseJ A W with _ | j
    · rfl
    · obtain ⟨hjS, hjA, hjp⟩ := chooseJ_spec hcj
      have hlt := KI_budget_new hK hjA
      dsimp only
      rw [fireK_of_lt hlt]
      have h := hE.fire W₀ A W j hP hjS hjp
      rcases hch : c.chk (c.fire W j) with W₁ | ⟨W₁, ε⟩ | ⟨W₁, A'⟩ | _ | _
      · have he := chk_cont_eq hch
        subst he
        rw [hch] at h
        dsimp only [bindK, PO.bind]
        rcases hg : growLoop c.G (insert j A) F.grow (Function.update b j 1) with b' | _ | _
        · dsimp only
          have hgi' := hgi.ins hcO hjS hjA hg
          have hpsd := Evict.psd_of_GI hcO hgi'
          have hna : ∀ l ∈ FdF, ∀ m ∈ comp c.G A l, c.G j m = 0 := by
            intro l hl m hm
            by_contra hadj
            have hlA : l ∈ A := hK.fd (hK.fdf hl)
            exact affine_adj_not_psd hcO ((comp_subset _ _ hlA).trans (subset_insert _ _)) hgi'.ok.inS
              (mem_insert_self j A) (fun h => hjA (comp_subset _ _ hlA h)) (hK.faff l hl) hm hadj hpsd
          have hK' := (KI_insertFire hK hjA hjp (tp_off hP) hna).2
          obtain ⟨r1, r2⟩ := sortCompK_rel hcO hE W₀ hgi' (mem_insert_self j A) (c.fire W j) _ h ⟨_, _, _, hK'⟩
          have hT := sortComp_tok hcO hE hFu W₀ hgi' (mem_insert_self j A) h
          generalize c.sortCompK F (comp c.G (insert j A) j) b' (c.fire W j) ⟨s.fc + 1, s.fs⟩ = r at r1 r2 ⊢
          obtain ⟨o, s'⟩ := r
          simp only at r1 r2
          subst r1
          rcases hsc : c.sortComp F (comp c.G (insert j A) j) b' (c.fire W j) with
            W₂ | ⟨W₂, ε⟩ | ⟨W₂, A'⟩ | _ | _
          · rw [hsc] at hT r2
            obtain ⟨hP₂, hsrt₂, hloc₂⟩ := hT
            refine enlargeK_eq hFu W₀ k (insert j A) b' W₂ s' hgi' hP₂ (fun m hm => ?_)
              (hpl.trans (subset_insert _ _)) ?_ (r2 W₂ rfl)
            · by_cases hmC : m ∈ comp c.G (insert j A) j
              · exact hsrt₂ m hmC
              · rw [p_local hloc₂ hm hmC]
                have hmA : m ∈ A := by
                  rcases mem_insert.1 hm with rfl | h
                  · exact absurd (self_mem_comp _ _ _) hmC
                  · exact h
                have hGjm : c.G j m = 0 := comp_sep (self_mem_comp c.G (insert j A) j) hm hmC ▸ c.gsym j m
                rw [Ctx.fire, p_add]
                simp only [ev, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
                  ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
                rw [hGjm, mul_zero, sub_zero]; exact hsrt m hmA
            · have hsub : (univ.filter fun i => c.inS i ∧ i ∉ insert j A) ⊂
                  (univ.filter fun i => c.inS i ∧ i ∉ A) := by
                refine ⟨fun i hi => ?_, fun h => ?_⟩
                · simp only [mem_filter, mem_univ, true_and, mem_insert, not_or] at hi ⊢
                  exact ⟨hi.1, hi.2.2⟩
                · have : j ∈ univ.filter fun i => c.inS i ∧ i ∉ insert j A := h (by simp [hjS, hjA])
                  simp at this
              have := card_lt_card hsub
              omega
          all_goals rfl
        · rfl
        · rfl
      all_goals rfl

/-- **At every phase start, the budgeted phase is the phase.** -/
theorem phaseK_eq (hFu : FuelOK F n) {W : Vec n} (hP : TP c W ∅ W) : c.phaseK F W = c.phase F W := by
  unfold phaseK phase
  split_ifs with h0
  · rfl
  · obtain ⟨e1, e2⟩ := sweepK_rel hcO hE W (c.posList W) ∅ W ⟨0, 0⟩ (fun i hi => hi) (posList_nodup W)
      (by simp) hP ⟨[], ∅, KI_init W⟩
    have hsw := sweep_tok hE W (c.posList W) ∅ W (fun i hi => hi) (posList_nodup W)
      (fun _ _ h => by simp at h) hP
    rw [empty_union] at hsw
    generalize c.sweepK (c.posList W) W ⟨0, 0⟩ = r at e1 e2 ⊢
    obtain ⟨o, s₁⟩ := r
    simp only at e1 e2
    subst e1
    rcases hsc : c.sweep (c.posList W) W with W₁ | ⟨W₁, ε⟩ | ⟨W₁, A'⟩ | _ | _
    · rw [hsc] at hsw e2
      obtain ⟨hist, Fd, hK⟩ := e2 W₁ rfl
      rw [empty_union] at hK
      dsimp only [bindK, PO.bind]
      obtain ⟨hok, hnoof, hind⟩ := insertAll_tok hcO hFu.grow (c.posList W) ∅ 0 (GI.empty c)
        (fun i hi => posList_inS hi) (posList_nodup W) (fun _ _ h => by simp at h)
      rcases hia : c.insertAll F (c.posList W) ∅ 0 with b | _ | _
      · dsimp only
        have hgi := hok b hia
        rw [empty_union] at hgi
        obtain ⟨r1, r2⟩ := sortAllK_rel hcO hE hFu W hgi (c.posList W) W₁ s₁ (fun j hj => List.mem_toFinset.2 hj)
          hsw ⟨hist, Fd, ∅, hK⟩
        have hsa := sortAll_tok hcO hE hFu W hgi (c.posList W) ∅ W₁ (fun j hj => List.mem_toFinset.2 hj)
          (empty_subset _) hsw (by simp)
        generalize c.sortAllK F (c.posList W).toFinset b (c.posList W) W₁ s₁ = r at r1 r2 ⊢
        obtain ⟨o', s₂⟩ := r
        simp only at r1 r2
        subst r1
        rcases hsa' : c.sortAll F (c.posList W).toFinset b (c.posList W) W₁ with
          W₂ | ⟨W₂, ε⟩ | ⟨W₂, A'⟩ | _ | _
        · rw [hsa'] at hsa r2
          obtain ⟨hW₂, hsrt⟩ := hsa
          refine enlargeK_eq hcO hE hFu W F.enl _ b W₂ s₂ hgi hW₂ (fun m hm => hsrt m ?_) subset_rfl ?_ (r2 W₂ rfl)
          · exact mem_union_right _ (mem_biUnion.2 ⟨m, hm, self_mem_comp _ _ _⟩)
          · have h1 : (univ.filter fun j => c.inS j ∧ j ∉ (c.posList W).toFinset).card ≤ n :=
              (card_le_univ _).trans (by simp)
            have := hFu.enl; omega
        all_goals rfl
      · rfl
      · rfl
    all_goals rfl

end Ctx

/-- **The budgeted phase agrees with the phase** at every phase start (unit diagonal, `FuelOK`, `96n² < F.corr`). -/
theorem phaseK_agrees {F : Fuel} (hFu : FuelOK F n) (hcorr : 96 * n ^ 2 < F.corr) :
    PhaseAgrees (fun (c : Ctx n) W => c.phaseK F W) F := by
  intro U h₀ Mt c x hU hF hc W hW
  exact Ctx.phaseK_eq (ctxOK_of_frame hU hF hc) (elemT_tp hU hF hc hcorr) hFu hW

/-- **On inputs with unit diagonal the per-phase budgets never fire**: `descendPhK` is `descendPh` (fuels with
`FuelOK F n` and `96 n² < F.corr`, e.g. `phaseFuel n Z`). -/
theorem descendPhK_eq {U : Mat n} (hU : ∀ i, U i i = 1) {F : Fuel} (hFu : FuelOK F n)
    (hcorr : 96 * n ^ 2 < F.corr) (h₀ : Vec n) (fuel : ℕ) : descendPhK F U h₀ fuel = descendPh F U h₀ fuel :=
  descendPhG_eq (phaseK_agrees hFu hcorr) hFu hcorr hU fuel

/-- **With the global phase budget, on inputs with unit diagonal**: `descendPhKL` is `descendPhL`. -/
theorem descendPhKL_eq_L {U : Mat n} (hU : ∀ i, U i i = 1) {F : Fuel} (hFu : FuelOK F n)
    (hcorr : 96 * n ^ 2 < F.corr) (h₀ : Vec n) (fuel N : ℕ) :
    descendPhKL F U h₀ fuel N = descendPhL F U h₀ fuel N := by
  unfold descendPhKL descendPhL
  rw [descendPhLRunG_eq (phaseK_agrees hFu hcorr) hFu hcorr hU fuel N]

/-- **Valid inputs**: the rule with per-phase budgets and the global phase budget `N = 2^25 n³ Z` returns exactly
the result of PHASE (`descendPhL_valid`, `PhaseLinTotal.lean`). -/
theorem descendPhKL_valid {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P)
    {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) {F : Fuel} (hFu : FuelOK F n)
    (hcorr : 96 * n ^ 2 < F.corr) (fuel : ℕ) :
    descendPhKL F U h₀ fuel (2 ^ 25 * n ^ 3 * Z) = descendPh F U h₀ fuel := by
  rw [descendPhKL_eq_L hU hFu hcorr]
  exact descendPhL_valid hU hV hZ hZ1 hFu hcorr fuel

end QuiverMutation.SimpleDesc.Phase

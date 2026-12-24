import QuiverMutation.SimpleDesc.PhaseBitCostFold

/-!
# PHASE with bit costs: a phase

In a call context of a reachable state, every operand bound recorded by one budgeted phase `phaseKB` started at a
phase start `TP c W ∅ W` is at most `Vb s n Z` (`phaseKB_ok`). The induction follows the structure of the phase
(sweep, insertions, sorts, enlargement), carrying the framework invariant `TP` (`ElemT`, `elemT_tp`), the growth
invariant `GI` and the counter budgets `KSok`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

lemma range_nrm {s Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) {b : Vec n} (hb : Range6 b) :
    (nrmZ b : ℤ) ≤ lam s n Z ^ 2004 :=
  CB.range (c := ⟨0, 0, ⟨0, hn⟩⟩) ⟨hn, hZ, fun _ _ => by simp [Ctx.G, symA, bitV],
    fun _ => by simp [bitV]⟩ hb

lemma val_growLoopB (G : Mat n) (A : Finset (Fin n)) (k : ℕ) (b : Vec n) :
    (growLoopB G A k b (fun m => gb G b m)).val = growLoop G A k b := by
  rw [← BC.toC_val, toC_growLoopB, val_growLoopC G A k b _ rfl]

lemma val_compKB (G : Mat n) (A : Finset (Fin n)) (j : Fin n) : (compKB G A j).val = comp G A j := by
  rw [← BC.toC_val, toC_compKB, val_compKC]

lemma val_insertAllB (c : Ctx n) (F : Fuel) (l : List (Fin n)) (A : Finset (Fin n)) (b : Vec n) :
    (c.insertAllB F l A b).val = c.insertAll F l A b := by
  rw [← BC.toC_val, Ctx.toC_insertAllB, Ctx.val_insertAllC]

/-- The growth loop: operands `≤ Vb`; marks stay in `[0, 6]`. -/
lemma growLoopB_ok {s Z : ℕ} (hn : 1 ≤ n) (hZ : 1 ≤ Z) {G : Mat n} (hG : (nrmM G : ℤ) ≤ lam s n Z ^ 2004)
    (hgb : ∀ b, Range6 b → (nrmZ (fun m => gb G b m) : ℤ) ≤ lam s n Z ^ 2004) (A : Finset (Fin n)) :
    ∀ (k : ℕ) (b g : Vec n), Range6 b → g = (fun m => gb G b m) →
      (growLoopB G A k b g).mx ≤ Vb s n Z ∧ ∀ b', (growLoopB G A k b g).val = .ok b' → Range6 b'
  | 0, _, _, _, _ => by simp [growLoopB]
  | k + 1, b, g, hb, hg => by
    have hbn := range_nrm (s := s) hn hZ hb
    have hnL := n_le_L4 (s := s) hn hZ
    have hX1 : opX (n + nrmZ g) ≤ Vb s n Z := opX_le_Vb hn hZ (by rw [hg]; push_cast; linarith [hgb b hb])
    have hX2 : opX (n + nrmZ b) ≤ Vb s n Z := opX_le_Vb hn hZ (by push_cast; linarith)
    have hX3 : opX (n + nrmZ b + nrmZ g + nrmM G) ≤ Vb s n Z :=
      opX_le_Vb hn hZ (by rw [hg]; push_cast; linarith [hgb b hb])
    rcases hfd : (List.finRange n).find? (fun l => decide (l ∈ A) && decide (g l < 0)) with _ | l
    · simp only [growLoopB, BC.mx_bind, BC.val_bind, mx_btick, hfd, BC.mx_pure, BC.val_pure]
      refine ⟨max_le hX1 (Nat.zero_le _), fun b' h => ?_⟩
      cases h; exact hb
    · simp only [growLoopB, BC.mx_bind, BC.val_bind, mx_btick, hfd]
      by_cases h6 : b l = 6
      · simp only [if_pos h6, BC.mx_bind, BC.val_bind, mx_btick, BC.mx_pure, BC.val_pure]
        exact ⟨max_le hX1 (max_le hX2 (Nat.zero_le _)), fun b' h => by cases h⟩
      · simp only [if_neg h6, BC.mx_bind, BC.val_bind, mx_btick]
        obtain ⟨ih1, ih2⟩ := growLoopB_ok hn hZ hG hgb A k (b + ev l) (fun m => g m + G m l)
          (grow_step_range hb h6) (by funext m; rw [hg, gb_add_ev])
        exact ⟨max_le hX1 (max_le hX2 (max_le hX3 ih1)), ih2⟩

lemma frontLoopB_ok {G : Mat n} {A : Finset (Fin n)} {V : ℕ} (hX : opX (n + nrmM G) ≤ V) :
    ∀ (k : ℕ) (PR : Finset (Fin n) × Finset (Fin n)), (frontLoopB G A k PR).mx ≤ V
  | 0, _ => by simp [frontLoopB]
  | k + 1, PR => by
    simp only [frontLoopB, BC.mx_bind, mx_btick]
    exact max_le hX (frontLoopB_ok hX k _)

lemma compKB_ok {G : Mat n} {A : Finset (Fin n)} {V : ℕ} (hX : opX (n + nrmM G) ≤ V) (j : Fin n) :
    (compKB G A j).mx ≤ V := by
  simp only [compKB, BC.mx_bind, BC.mx_pure]
  exact max_le (frontLoopB_ok hX n _) (Nat.zero_le _)

lemma bindKB_ok {r : PO n × KS} {f : Vec n → KS → BC (PO n × KS)} {P Q : Vec n → KS → Prop} {V : ℕ}
    (hr : ContP P r) (hf : ∀ W sk, P W sk → (f W sk).mx ≤ V ∧ ContP Q (f W sk).val) :
    (Ctx.bindKB r f).mx ≤ V ∧ ContP Q (Ctx.bindKB r f).val := by
  rcases r with ⟨_ | _ | _ | _ | _, sk⟩
  · exact hf _ _ (hr _ _ rfl)
  all_goals exact ⟨Nat.zero_le _, fun W' s' h => by simp [Ctx.bindKB] at h⟩

section Reach

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) {τ : ℕ} {c : Ctx n} (hR : ReachPh (phaseFuel n Z) U h₀ τ c.E c.h) {x : Fin n}
  (hc : choosePair c.E c.h = some (x, c.y))
include hU hs hZ hR hc

/-- A counted firing at a state of the call. -/
lemma fireKB_ok {W₀ W : Vec n} {A : Finset (Fin n)} (hP : TP c W₀ A W) (i : Fin n) (sk : KS) (hks : KSok n sk)
    (P : Vec n → KS → Prop) (k : Vec n → KS → BC (PO n × KS))
    (hT : TOk (TP c W₀) (TR c W₀) (QC c) (insert i A) (c.chk (c.fire W i)))
    (hk : ∀ s', TP c W₀ (insert i A) (c.fire W i) → KSok n s' →
      (k (c.fire W i) s').mx ≤ Vb s n Z ∧ ContP P (k (c.fire W i) s').val) :
    (c.fireKB W i (c.p W i) sk k).mx ≤ Vb s n Z ∧ ContP P (c.fireKB W i (c.p W i) sk k).val := by
  have hcb := reach_CB hU hs hZ hR hc
  have hn := hcb.n1
  have hZ1 := hcb.Z1
  obtain ⟨hW, -, hpi⟩ := tp_mag hU hs hZ hR hc hP
  have hnL := n_le_L4 (s := s) hn hZ1
  have hX1 : opX (n + sk.fc) ≤ Vb s n Z := by
    refine opX_le_Vb hn hZ1 ?_
    have h1 : (sk.fc : ℤ) ≤ 4 * (n : ℤ) ^ 2 := by have := hks.1; unfold fireBud at this; exact_mod_cast this
    have h2 : (n : ℤ) ^ 2 ≤ lam s n Z ^ 2004 := by
      have h3 := n_le_lam (s := s) (n := n) hZ1
      have h4 : (n : ℤ) ^ 2 ≤ lam s n Z ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      exact le_trans h4 (pow_le_L4 hn hZ1 (by norm_num))
    push_cast; linarith
  have hpi' := (hpi i).1
  rw [Int.natCast_natAbs] at hpi'
  have hX2 : opX (c.cmag + nrmZ W + (c.p W i).natAbs) ≤ Vb s n Z :=
    opX_le_Vb hn hZ1 (by push_cast; linarith [hcb.cmag])
  by_cases hb : fireBud n ≤ sk.fc
  · simp only [Ctx.fireKB, BC.mx_bind, BC.val_bind, mx_btick, if_pos hb, BC.mx_pure, BC.val_pure]
    exact ⟨max_le hX1 (Nat.zero_le _), fun W' s' h => by simp at h⟩
  · have hks' : KSok n ⟨sk.fc + 1, sk.fs⟩ := ⟨by simp only; omega, hks.2⟩
    rcases hh : hcheck c.H (c.ht (W + c.p W i • ev i)) with _ | ε | _
    · have hchk : c.chk (c.fire W i) = .cont (c.fire W i) := by
        unfold Ctx.chk; rw [show c.fire W i = W + c.p W i • ev i from rfl, hh]
      rw [hchk] at hT
      obtain ⟨h1, h2⟩ := hk _ hT hks'
      simp only [Ctx.fireKB, BC.mx_bind, BC.val_bind, mx_btick, if_neg hb, hh]
      exact ⟨max_le hX1 (max_le hX2 h1), h2⟩
    · simp only [Ctx.fireKB, BC.mx_bind, BC.val_bind, mx_btick, if_neg hb, hh, BC.mx_pure, BC.val_pure]
      exact ⟨max_le hX1 (max_le hX2 (Nat.zero_le _)), fun W' s' h => by simp at h⟩
    · simp only [Ctx.fireKB, BC.mx_bind, BC.val_bind, mx_btick, if_neg hb, hh, BC.mx_pure, BC.val_pure]
      exact ⟨max_le hX1 (max_le hX2 (Nat.zero_le _)), fun W' s' h => by simp at h⟩

/-- The sweep of a phase. -/
lemma sweepKB_ok (W₀ : Vec n) : ∀ (l : List (Fin n)) (A : Finset (Fin n)) (W : Vec n) (sk : KS),
    (∀ i ∈ l, i ∈ c.posList W₀) → l.Nodup → (∀ i ∈ l, i ∉ A) → TP c W₀ A W → KSok n sk →
    (c.sweepKB l W sk).mx ≤ Vb s n Z ∧
      ContP (fun W' s' => TP c W₀ (A ∪ l.toFinset) W' ∧ KSok n s') (c.sweepKB l W sk).val
  | [], A, W, sk, _, _, _, hP, hks => by
    simp only [Ctx.sweepKB, BC.mx_pure, BC.val_pure]
    refine ⟨Nat.zero_le _, fun W' s' h => ?_⟩
    simp only [Prod.mk.injEq, PO.cont.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using ⟨hP, hks⟩
  | i :: l, A, W, sk, hl, hnd, hA, hP, hks => by
    have hcb := reach_CB hU hs hZ hR hc
    obtain ⟨-, hE⟩ := reach_elem hU hs hZ hR hc
    obtain ⟨hW, -⟩ := tp_mag hU hs hZ hR hc hP
    have hT := hE.sweep W₀ A W i hP (hl i (List.mem_cons_self ..)) (hA i (List.mem_cons_self ..))
    have hX : opX (c.cmag + nrmZ W) ≤ Vb s n Z :=
      opX_le_Vb hcb.n1 hcb.Z1 (by push_cast; linarith [hcb.cmag])
    have hnd' := List.nodup_cons.1 hnd
    have e : A ∪ (i :: l).toFinset = insert i A ∪ l.toFinset := by
      rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union]
    simp only [Ctx.sweepKB, BC.mx_bind, BC.val_bind, mx_btick]
    obtain ⟨h1, h2⟩ := fireKB_ok hU hs hZ hR hc hP i sk hks
      (fun W' s' => TP c W₀ (A ∪ (i :: l).toFinset) W' ∧ KSok n s') (c.sweepKB l) hT (fun s' hP' hks' => by
        rw [e]
        exact sweepKB_ok W₀ l (insert i A) (c.fire W i) s' (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hnd'.2
          (fun j hj hjA => by
            rcases Finset.mem_insert.1 hjA with rfl | h
            · exact hnd'.1 hj
            · exact hA j (List.mem_cons_of_mem _ hj) h) hP' hks')
    exact ⟨max_le hX h1, h2⟩

/-- A positive sort of a component `C ⊆ A`. -/
lemma pdSortKB_ok (W₀ : Vec n) {A C : Finset (Fin n)} (hCA : C ⊆ A) (hCS : ∀ l ∈ C, c.inS l) :
    ∀ (f : ℕ) (W : Vec n) (sk : KS), TP c W₀ A W → KSok n sk →
      (c.pdSortKB C f W (c.p W) sk).mx ≤ Vb s n Z ∧
        ContP (fun W' s' => TP c W₀ A W' ∧ KSok n s') (c.pdSortKB C f W (c.p W) sk).val
  | 0, W, sk, _, _ => by
    simp only [Ctx.pdSortKB, BC.mx_pure, BC.val_pure]
    exact ⟨Nat.zero_le _, fun W' s' h => by simp at h⟩
  | f + 1, W, sk, hP, hks => by
    have hcb := reach_CB hU hs hZ hR hc
    obtain ⟨-, hE⟩ := reach_elem hU hs hZ hR hc
    obtain ⟨-, hpW, -⟩ := tp_mag hU hs hZ hR hc hP
    have hnL := n_le_L4 (s := s) hcb.n1 hcb.Z1
    have hX1 : opX (n + nrmZ (c.p W)) ≤ Vb s n Z := opX_le_Vb hcb.n1 hcb.Z1 (by push_cast; linarith)
    have hX2 : opX (c.cmag + nrmZ (c.p W)) ≤ Vb s n Z :=
      opX_le_Vb hcb.n1 hcb.Z1 (by push_cast; linarith [hcb.cmag])
    rcases hfd : (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) with _ | l
    · simp only [Ctx.pdSortKB, BC.mx_bind, BC.val_bind, mx_btick, hfd, BC.mx_pure, BC.val_pure]
      refine ⟨max_le hX1 (Nat.zero_le _), fun W' s' h => ?_⟩
      simp only [Prod.mk.injEq, PO.cont.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hP, hks⟩
    · have hl' := List.find?_some hfd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      have hlA := hCA hl'.1
      have hT := hE.fire W₀ A W l hP (hCS l hl'.1) hl'.2
      simp only [Ctx.pdSortKB, BC.mx_bind, BC.val_bind, mx_btick, hfd]
      obtain ⟨h1, h2⟩ := fireKB_ok hU hs hZ hR hc hP l sk hks (fun W' s' => TP c W₀ A W' ∧ KSok n s')
        (fun W' s' => c.pdSortKB C f W' (c.updP (c.p W) (c.p W l) l) s') hT
        (fun s' hP' hks' => by
          rw [insert_eq_of_mem hlA] at hP'
          rw [c.updP_eq W (c.p W l) l]
          exact pdSortKB_ok W₀ hCA hCS f (c.fire W l) s' hP' hks')
      exact ⟨max_le hX1 (max_le hX2 h1), h2⟩

/-- Sorting the component of `j ∈ A`. -/
lemma sortCompKB_ok (W₀ : Vec n) {A : Finset (Fin n)} {b W : Vec n} {j : Fin n} (hgi : GI c A b) (hj : j ∈ A)
    (hP : TP c W₀ A W) (sk : KS) (hks : KSok n sk) :
    (c.sortCompKB (phaseFuel n Z) (comp c.G A j) b W sk).mx ≤ Vb s n Z ∧
      ContP (fun W' s' => TP c W₀ A W' ∧ KSok n s') (c.sortCompKB (phaseFuel n Z) (comp c.G A j) b W sk).val := by
  have hcb := reach_CB hU hs hZ hR hc
  have hn := hcb.n1
  have hZ1 := hcb.Z1
  obtain ⟨hW, -⟩ := tp_mag hU hs hZ hR hc hP
  have hbn := hcb.range hgi.range
  have hnL := n_le_L4 (s := s) hn hZ1
  have hX1 : opX (c.cmag + nrmZ b) ≤ Vb s n Z := opX_le_Vb hn hZ1 (by push_cast; linarith [hcb.cmag])
  simp only [Ctx.sortCompKB, BC.mx_bind, BC.val_bind, mx_btick]
  by_cases haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0
  · simp only [if_pos haff, BC.mx_bind, BC.val_bind, mx_btick]
    have hX2 : opX (n + nrmZ b) ≤ Vb s n Z := opX_le_Vb hn hZ1 (by push_cast; linarith)
    obtain ⟨h1, h2⟩ := affOpKB_ok hU hs hZ hR hc hP hgi hj haff sk hks
    exact ⟨max_le hX1 (max_le hX2 h1), h2⟩
  · simp only [if_neg haff, BC.mx_bind, BC.val_bind, mx_btick]
    have hX2 : opX (c.cmag + nrmZ W) ≤ Vb s n Z := opX_le_Vb hn hZ1 (by push_cast; linarith [hcb.cmag])
    have hCA := comp_subset c.G A hj
    obtain ⟨h1, h2⟩ := pdSortKB_ok hU hs hZ hR hc W₀ hCA (fun l hl => hgi.ok.inS l (hCA hl)) _ W sk hP hks
    exact ⟨max_le hX1 (max_le hX2 h1), h2⟩

/-- Sorting the components of the listed labels. -/
lemma sortAllKB_ok (W₀ : Vec n) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) :
    ∀ (l : List (Fin n)) (W : Vec n) (sk : KS), (∀ j ∈ l, j ∈ A) → TP c W₀ A W → KSok n sk →
      (c.sortAllKB (phaseFuel n Z) A b l W sk).mx ≤ Vb s n Z ∧
        ContP (fun W' s' => TP c W₀ A W' ∧ KSok n s') (c.sortAllKB (phaseFuel n Z) A b l W sk).val
  | [], W, sk, _, hP, hks => by
    simp only [Ctx.sortAllKB, BC.mx_pure, BC.val_pure]
    refine ⟨Nat.zero_le _, fun W' s' h => ?_⟩
    simp only [Prod.mk.injEq, PO.cont.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hP, hks⟩
  | j :: l, W, sk, hl, hP, hks => by
    have hcb := reach_CB hU hs hZ hR hc
    have hX : opX (n + nrmM c.G) ≤ Vb s n Z :=
      opX_le_Vb hcb.n1 hcb.Z1 (by push_cast; linarith [hcb.nG, n_le_L4 (s := s) hcb.n1 hcb.Z1])
    simp only [Ctx.sortAllKB, BC.mx_bind, BC.val_bind, val_compKB]
    obtain ⟨h1, h2⟩ := sortCompKB_ok hU hs hZ hR hc W₀ hgi (hl j (List.mem_cons_self ..)) hP sk hks
    obtain ⟨h3, h4⟩ := bindKB_ok h2 (fun W' s' h => sortAllKB_ok W₀ hgi l W' s'
      (fun j hj => hl j (List.mem_cons_of_mem _ hj)) h.1 h.2)
    exact ⟨max_le (compKB_ok hX j) (max_le h1 h3), h4⟩

/-- The insertions of a phase. -/
lemma insertAllB_ok (F : Fuel) : ∀ (l : List (Fin n)) (A : Finset (Fin n)) (b : Vec n), Range6 b →
    (c.insertAllB F l A b).mx ≤ Vb s n Z
  | [], _, _, _ => by simp [Ctx.insertAllB]
  | j :: l, A, b, hb => by
    have hcb := reach_CB hU hs hZ hR hc
    have hn := hcb.n1
    have hZ1 := hcb.Z1
    have hX : opX (n + nrmM c.G + nrmZ b) ≤ Vb s n Z :=
      opX_le_Vb hn hZ1 (by push_cast; linarith [hcb.nG, n_le_L4 (s := s) hn hZ1, hcb.range hb])
    obtain ⟨hg1, hg2⟩ := growLoopB_ok hn hZ1 hcb.nG
      (fun b hb => hcb.vec fun l => phaseBits_grow hU hs hZ hR hc hb l) (insert j A) F.grow
      (Function.update b j 1) _ (update_range hb j) rfl
    simp only [Ctx.insertAllB, BC.mx_bind, mx_btick]
    refine max_le hX (max_le hg1 ?_)
    rcases hr : (growLoopB c.G (insert j A) F.grow (Function.update b j 1)
      (fun m => gb c.G (Function.update b j 1) m)).val with b' | _ | _
    · simp only [hr]; exact insertAllB_ok F l _ b' (hg2 b' hr)
    · simp [hr]
    · simp [hr]

/-- The enlargement of a phase. -/
lemma enlargeKB_ok (W₀ : Vec n) : ∀ (f : ℕ) (A : Finset (Fin n)) (b W : Vec n) (sk : KS),
    GI c A b → TP c W₀ A W → KSok n sk → (c.enlargeKB (phaseFuel n Z) f A b W sk).mx ≤ Vb s n Z
  | 0, _, _, _, _, _, _, _ => by simp [Ctx.enlargeKB]
  | f + 1, A, b, W, sk, hgi, hP, hks => by
    have hcb := reach_CB hU hs hZ hR hc
    have hn := hcb.n1
    have hZ1 := hcb.Z1
    obtain ⟨hcO, hE⟩ := reach_elem hU hs hZ hR hc
    obtain ⟨hW, -⟩ := tp_mag hU hs hZ hR hc hP
    have hX0 : opX (c.cmag + nrmZ W) ≤ Vb s n Z := opX_le_Vb hn hZ1 (by push_cast; linarith [hcb.cmag])
    simp only [Ctx.enlargeKB, Ctx.chooseJB, BC.mx_bind, BC.val_bind, mx_btick, BC.mx_pure, BC.val_pure]
    rcases hch : c.chooseJ A W with _ | j
    · simp only [BC.mx_pure]
      exact max_le (max_le hX0 (Nat.zero_le _)) (Nat.zero_le _)
    · obtain ⟨hjS, hjA, hjp⟩ := chooseJ_spec hch
      simp only [BC.mx_bind, mx_btick]
      have hT := hE.fire W₀ A W j hP hjS hjp
      refine max_le (max_le hX0 (Nat.zero_le _)) (max_le hX0 ?_)
      refine (fireKB_ok hU hs hZ hR hc hP j sk hks (fun _ _ => True) _ hT (fun s' hP' hks' => ?_)).1
      refine ⟨?_, fun _ _ _ => trivial⟩
      have hbn := hcb.range hgi.range
      have hX3 : opX (n + nrmM c.G + nrmZ b) ≤ Vb s n Z :=
        opX_le_Vb hn hZ1 (by push_cast; linarith [hcb.nG, n_le_L4 (s := s) hn hZ1])
      have hXG : opX (n + nrmM c.G) ≤ Vb s n Z :=
        opX_le_Vb hn hZ1 (by push_cast; linarith [hcb.nG, n_le_L4 (s := s) hn hZ1])
      obtain ⟨hg1, -⟩ := growLoopB_ok hn hZ1 hcb.nG
        (fun b hb => hcb.vec fun l => phaseBits_grow hU hs hZ hR hc hb l) (insert j A) (phaseFuel n Z).grow
        (Function.update b j 1) _ (update_range hgi.range j) rfl
      simp only [BC.mx_bind, mx_btick]
      refine max_le hX3 (max_le hg1 ?_)
      rw [val_growLoopB]
      rcases hg : growLoop c.G (insert j A) (phaseFuel n Z).grow (Function.update b j 1) with b' | _ | _
      · have hgi' := hgi.ins hcO hjS hjA hg
        simp only [BC.mx_bind, BC.val_bind, val_compKB]
        obtain ⟨hs1, hs2⟩ := sortCompKB_ok hU hs hZ hR hc W₀ hgi' (mem_insert_self j A) hP' s' hks'
        obtain ⟨hb1, -⟩ := bindKB_ok (Q := fun _ _ => True) hs2 (fun W₂ s₂ h =>
          ⟨enlargeKB_ok W₀ f (insert j A) b' W₂ s₂ hgi' h.1 h.2, fun _ _ _ => trivial⟩)
        exact max_le (compKB_ok hXG j) (max_le hs1 hb1)
      · simp
      · simp

/-- **One budgeted phase** from a phase start: every operand bound is at most `Vb`. -/
lemma phaseKSB_ok {W : Vec n} (hP : TP c W ∅ W) : (c.phaseKSB (phaseFuel n Z) W).mx ≤ Vb s n Z := by
  have hcb := reach_CB hU hs hZ hR hc
  have hn := hcb.n1
  have hZ1 := hcb.Z1
  obtain ⟨hcO, hE⟩ := reach_elem hU hs hZ hR hc
  obtain ⟨hW, -⟩ := tp_mag hU hs hZ hR hc hP
  have hnL := n_le_L4 (s := s) hn hZ1
  have hX0 : opX (c.cmag + nrmZ W) ≤ Vb s n Z := opX_le_Vb hn hZ1 (by push_cast; linarith [hcb.cmag])
  have hXn : opX n ≤ Vb s n Z := opX_le_Vb hn hZ1 (by linarith)
  simp only [Ctx.phaseKSB, BC.mx_bind, mx_btick]
  refine max_le hX0 ?_
  by_cases h0 : c.posList W = []
  · rw [if_pos h0]; simp
  · rw [if_neg h0]
    simp only [BC.mx_bind]
    obtain ⟨hs1, hs2⟩ := sweepKB_ok hU hs hZ hR hc W (c.posList W) ∅ W ⟨0, 0⟩ (fun i hi => hi)
      (posList_nodup W) (fun _ _ h => by simp at h) hP ⟨Nat.zero_le _, Nat.zero_le _⟩
    refine max_le hs1 ?_
    refine (bindKB_ok (Q := fun _ _ => True) hs2 (fun W₁ s₁ h => ⟨?_, fun _ _ _ => trivial⟩)).1
    obtain ⟨hP₁, hks₁⟩ := h
    rw [empty_union] at hP₁
    obtain ⟨hok, -, -⟩ := insertAll_tok hcO (phaseFuel_ok n Z).fuel.grow (c.posList W) ∅ 0 (GI.empty c)
      (fun i hi => posList_inS hi) (posList_nodup W) (fun _ _ h => by simp at h)
    simp only [BC.mx_bind, mx_btick]
    refine max_le hXn (max_le (insertAllB_ok hU hs hZ hR hc _ _ _ _ (fun m => by simp)) ?_)
    rw [val_insertAllB]
    rcases hia : c.insertAll (phaseFuel n Z) (c.posList W) ∅ 0 with b | _ | _
    · have hgi := hok b hia
      rw [empty_union] at hgi
      simp only [BC.mx_bind]
      obtain ⟨ha1, ha2⟩ := sortAllKB_ok hU hs hZ hR hc W hgi (c.posList W) W₁ s₁
        (fun j hj => List.mem_toFinset.2 hj) hP₁ hks₁
      refine max_le ha1 ?_
      exact (bindKB_ok (Q := fun _ _ => True) ha2 (fun W₂ s₂ h =>
        ⟨enlargeKB_ok hU hs hZ hR hc W _ _ b W₂ s₂ hgi h.1 h.2, fun _ _ _ => trivial⟩)).1
    · simp
    · simp

/-- **One budgeted phase** (`phaseKB`). -/
lemma phaseKB_ok {W : Vec n} (hP : TP c W ∅ W) : (c.phaseKB (phaseFuel n Z) W).mx ≤ Vb s n Z := by
  simp only [Ctx.phaseKB, BC.mx_bind, BC.mx_pure]
  exact max_le (phaseKSB_ok hU hs hZ hR hc hP) (Nat.zero_le _)

end Reach

end QuiverMutation.SimpleDesc.Phase

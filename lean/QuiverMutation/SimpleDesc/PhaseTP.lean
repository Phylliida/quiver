import QuiverMutation.SimpleDesc.PhaseCorr

/-!
# PHASE: the counting invariant of a call (`PHASE-PROOF.md` §5, Lemmas 5.1–5.4)

`TP c W₀ A W` (phase start `W₀`, occupied set `A`, current total `W`): the height check passed
(`31H < 32 h(Y)`), subtractions are nonnegative and supported on the occupied set (Lemma 5.1), every occupied
label has fired, and the pairing estimates (P2) `p_l > −2T_l` and (P3) `p⁰_l ≤ T_l` of Lemma 5.2.
`TR` (reset) adds that the final occupied set is nonempty, contains the sweep and is not PSD (Corollary 2.5).
`QC` (end of a call) says the call ended by a drop of the target height or *exhausted* (all pairings with `S`
are `≤ 0`, Lemma 8.2's hypothesis), with a nonnegative subtraction supported on `S`.

`elemT_tp`: the elementary actions preserve these predicates and never run out of fuel; the fallback of an affine
operation always ends the call (Lemma 5.4). `callLoop_qc`: a finished call satisfies `QC`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGFinite

variable {n : ℕ}

/-- The counting invariant of a phase. -/
structure TP (c : Ctx n) (W₀ : Vec n) (A : Finset (Fin n)) (W : Vec n) : Prop where
  big : 31 * c.H < 32 * c.ht W
  mono : ∀ l, W₀ l ≤ W l
  fired : ∀ l ∈ A, W₀ l + 1 ≤ W l
  supp : ∀ l, W l ≠ W₀ l → l ∈ A
  nonneg : ∀ l, 0 ≤ W₀ l
  inS : ∀ l ∈ A, c.inS l
  s0 : ∀ l, W₀ l ≠ 0 → c.inS l
  p2 : ∀ l ∈ A, 1 ≤ c.p W l + 2 * (W l - W₀ l)
  p3 : ∀ l ∈ A, c.p W₀ l ≤ W l - W₀ l
  start : W₀ ≠ 0 ∨ ∃ j, c.inS j ∧ 0 < c.p W₀ j

/-- The reset predicate. -/
def TR (c : Ctx n) (W₀ : Vec n) (A : Finset (Fin n)) (W : Vec n) : Prop :=
  TP c W₀ A W ∧ A.Nonempty ∧ (c.posList W₀).toFinset ⊆ A ∧ ¬ UGStrategy.PSDon c.G A

/-- The end of a call: a drop (flip or height check) or exhaustion. -/
def QC (c : Ctx n) (W : Vec n) (ε : ℤ) : Prop :=
  (∀ l, 0 ≤ W l) ∧ (∀ l, W l ≠ 0 → c.inS l) ∧
    ((ε = -1 ∧ c.ht W < 0 ∧ 2 * -c.ht W ≤ c.H) ∨ (ε = 1 ∧ 0 < c.ht W ∧ 32 * c.ht W ≤ 31 * c.H) ∨
      (ε = 1 ∧ 31 * c.H < 32 * c.ht W ∧ c.ht W < c.H ∧ ∀ j, c.inS j → c.p W j ≤ 0))

section Basic

variable {c : Ctx n} {W₀ W : Vec n} {A : Finset (Fin n)}

lemma TP.W0 (h : TP c W₀ A W) (l : Fin n) : 0 ≤ W l := le_trans (h.nonneg l) (h.mono l)

lemma TP.WS (h : TP c W₀ A W) (l : Fin n) (hl : W l ≠ 0) : c.inS l := by
  by_cases h0 : W₀ l = 0
  · exact h.inS l (h.supp l (by rw [h0]; exact hl))
  · exact h.s0 l h0

lemma TR.reset (h : TR c W₀ A W) : TP c W ∅ W := by
  obtain ⟨hP, ⟨l, hl⟩, -, -⟩ := h
  refine ⟨hP.big, fun _ => le_rfl, by simp, fun l hl => absurd rfl hl, hP.W0, by simp, hP.WS, by simp, by simp,
    Or.inl fun h0 => ?_⟩
  have := hP.fired l hl
  have := hP.nonneg l
  have := congrFun h0 l
  simp at this; omega

lemma hcheck_stop {H v ε : ℤ} (h : hcheck H v = .stop ε) :
    (ε = -1 ∧ v < 0 ∧ 2 * -v ≤ H) ∨ (ε = 1 ∧ 0 < v ∧ 32 * v ≤ 31 * H) := by
  unfold hcheck at h
  split_ifs at h with h1 h2 h3 h4 <;> simp only [HC.stop.injEq, reduceCtorEq] at h
  · exact Or.inl ⟨h.symm, h2, by omega⟩
  · exact Or.inr ⟨h.symm, by omega, h4⟩

/-- A height check: `cont` gives the invariant (if it holds after a passed check), `stop` gives `QC`. -/
lemma chk_tp {A' : Finset (Fin n)} {X : Vec n} (hX0 : ∀ l, 0 ≤ X l) (hXS : ∀ l, X l ≠ 0 → c.inS l)
    (hP : 31 * c.H < 32 * c.ht X → TP c W₀ A' X) : TOk (TP c W₀) (TR c W₀) (QC c) A' (c.chk X) := by
  unfold Ctx.chk
  split
  · rename_i h; exact hP (hcheck_cont h).2
  · rename_i ε h
    refine ⟨hX0, hXS, ?_⟩
    rcases hcheck_stop h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · trivial

lemma p_fire (c : Ctx n) (W : Vec n) (i l : Fin n) : c.p (c.fire W i) l = c.p W l - c.p W i * c.G i l := by
  rw [Ctx.fire, p_add]
  simp [ev, Pi.single_apply]

/-- (P1): pairings of unoccupied labels of `S` do not decrease. -/
lemma TP.p_mono (hc : CtxOK c) (hP : TP c W₀ A W) {i : Fin n} (hiA : i ∉ A) (hi : c.inS i) :
    c.p W₀ i ≤ c.p W i := by
  have key := p_add c W₀ (W - W₀) i
  rw [show W₀ + (W - W₀) = W by abel] at key
  rw [key]
  have : ∑ l, (W - W₀) l * c.G l i ≤ 0 := sum_nonpos fun l _ => by
    by_cases hl : W l = W₀ l
    · simp [hl]
    · have hlA := hP.supp l hl
      have hli : l ≠ i := fun e => hiA (e ▸ hlA)
      have := hP.mono l
      exact mul_nonpos_of_nonneg_of_nonpos (by simp; omega) (hc.obt l i (hP.inS l hlA) hi hli)
  linarith

/-- A simple firing with a positive amount keeps the invariant. -/
lemma TP.fire (hc : CtxOK c) (hP : TP c W₀ A W) {i : Fin n} (hi : c.inS i) (hp : 0 < c.p W i)
    (hbig : 31 * c.H < 32 * c.ht (c.fire W i)) : TP c W₀ (insert i A) (c.fire W i) := by
  have hX : ∀ l, c.fire W i l = W l + if l = i then c.p W i else 0 := fun l => by
    simp [Ctx.fire, ev, Pi.single_apply]
  refine ⟨hbig, fun l => ?_, fun l hl => ?_, fun l hl => ?_, hP.nonneg, fun l hl => ?_, hP.s0, fun l hl => ?_,
    fun l hl => ?_, hP.start⟩
  · rw [hX]; have := hP.mono l; split_ifs <;> omega
  · rw [hX]
    rcases mem_insert.1 hl with rfl | hl
    · simp only [if_true]; have := hP.mono l; omega
    · have := hP.fired l hl; split_ifs <;> omega
  · rw [hX] at hl
    by_cases hli : l = i
    · rw [hli]; exact mem_insert_self _ _
    · rw [if_neg hli, add_zero] at hl; exact mem_insert_of_mem (hP.supp l hl)
  · rcases mem_insert.1 hl with rfl | hl; exacts [hi, hP.inS l hl]
  · rw [p_fire, hX]
    rcases mem_insert.1 hl with rfl | hl
    · simp only [if_true, hc.diag]; have := hP.mono l; nlinarith
    · by_cases hli : l = i
      · subst hli; simp only [if_true, hc.diag]; have := hP.mono l; nlinarith
      · rw [if_neg hli, add_zero]
        have := hP.p2 l hl
        have := hc.obt i l hi (hP.inS l hl) (Ne.symm hli)
        nlinarith
  · rw [hX]
    rcases mem_insert.1 hl with rfl | hl
    · simp only [if_true]
      by_cases hlA : l ∈ A
      · have := hP.p3 l hlA; omega
      · have h1 := hP.p_mono hc hlA hi
        have h2 : W l = W₀ l := by by_contra h; exact hlA (hP.supp l h)
        omega
    · have := hP.p3 l hl; have := hP.mono l; split_ifs <;> omega

/-- A nonnegative change supported on `A` keeps the invariant. -/
lemma TP.add (hc : CtxOK c) (hP : TP c W₀ A W) {W' : Vec n} (hΔ : ∀ l, W l ≤ W' l)
    (hΔA : ∀ l, W' l ≠ W l → l ∈ A) (hbig : 31 * c.H < 32 * c.ht W') : TP c W₀ A W' := by
  refine ⟨hbig, fun l => le_trans (hP.mono l) (hΔ l), fun l hl => le_trans (hP.fired l hl) (hΔ l),
    fun l hl => ?_, hP.nonneg, hP.inS, hP.s0, fun l hl => ?_, fun l hl => le_trans (hP.p3 l hl) (by
      have := hΔ l; omega), hP.start⟩
  · by_cases h : W l = W₀ l
    · exact hΔA l (by rw [← h] at hl; exact hl)
    · exact hP.supp l h
  · have key := p_add c W (W' - W) l
    rw [show W + (W' - W) = W' by abel] at key
    rw [key]
    have hs : ∑ m, (W' - W) m * c.G m l ≤ 2 * (W' l - W l) := by
      rw [← add_sum_erase _ _ (mem_univ l)]
      have : ∑ m ∈ univ.erase l, (W' - W) m * c.G m l ≤ 0 := sum_nonpos fun m hm => by
        by_cases hmW : W' m = W m
        · simp [hmW]
        · exact mul_nonpos_of_nonneg_of_nonpos (by have := hΔ m; simp; omega)
            (hc.obt m l (hP.inS m (hΔA m hmW)) (hP.inS l hl) (ne_of_mem_erase hm))
      simp only [Pi.sub_apply, hc.diag] at this ⊢
      linarith
    have := hP.p2 l hl
    linarith

/-- A label of `S` is not the target. -/
lemma inS_ne_y (hc : CtxOK c) {l : Fin n} (hl : c.inS l) : l ≠ c.y := fun e => by
  have := hc.Hpos; unfold Ctx.inS Ctx.H at *; rw [e] at hl; omega

lemma ht_le (hc : CtxOK c) {X : Vec n} (hX : ∀ l, 0 ≤ X l) : c.ht X ≤ c.H := by
  unfold Ctx.ht Ctx.H
  have : 0 ≤ c.h ⬝ᵥ X := sum_nonneg fun l _ => mul_nonneg (hc.hpos l).le (hX l)
  linarith

end Basic

/-! ### Never `cont` at the end of a phase -/

lemma PO.bind_cont {o : PO n} {f : Vec n → PO n} {W' : Vec n} (h : o.bind f = .cont W') :
    ∃ W, o = .cont W ∧ f W = .cont W' := by
  cases o <;> simp_all [PO.bind]

lemma enlarge_ne_cont (c : Ctx n) (F : Fuel) :
    ∀ (k : ℕ) (A : Finset (Fin n)) (b W W' : Vec n), c.enlarge F k A b W ≠ .cont W'
  | 0, _, _, _, _ => by simp [Ctx.enlarge]
  | k + 1, A, b, W, W' => by
    intro h
    unfold Ctx.enlarge at h
    split at h
    · simp at h
    · obtain ⟨W₁, -, h1⟩ := PO.bind_cont h
      split at h1
      · simp at h1
      · simp at h1
      · obtain ⟨W₂, -, h2⟩ := PO.bind_cont h1
        exact enlarge_ne_cont c F k _ _ _ _ h2

lemma phase_ne_cont (c : Ctx n) (F : Fuel) (W W' : Vec n) : c.phase F W ≠ .cont W' := by
  intro h
  unfold Ctx.phase at h
  split_ifs at h
  obtain ⟨W₁, -, h1⟩ := PO.bind_cont h
  split at h1
  · simp at h1
  · simp at h1
  · obtain ⟨W₂, -, h2⟩ := PO.bind_cont h1
    exact enlarge_ne_cont c F _ _ _ _ _ h2

/-! ### The instance -/

lemma corrLoop_sorted (c : Ctx n) (C : Finset (Fin n)) :
    ∀ (k : ℕ) (W W' : Vec n), c.corrLoop C k W = some W' → ∀ l ∈ C, c.p W' l ≤ 0
  | 0, _, _, h => by simp [Ctx.corrLoop] at h
  | k + 1, W, W', h => by
    unfold Ctx.corrLoop at h
    split at h
    · rename_i hf
      simp only [Option.some.injEq] at h; subst h
      intro l hl
      have := List.find?_eq_none.1 hf l (List.mem_finRange l)
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at this
      exact this hl
    · exact corrLoop_sorted c C k _ W' h

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y))
include hU hF hc

lemma ctxOK_of_frame : CtxOK c := by
  have hE := hF.unitDiag hU
  have hlt : ∀ l, c.inS l → c.h l < c.h c.y := fun l hl => by
    have := hF.pos l; unfold Ctx.inS Ctx.H at hl; omega
  exact ⟨fun l => symA_diag hE l, fun l m hl hm hlm => lower_obtuse hc hlm (hlt l hl) (hlt m hm),
    hF.pos c.y, hF.pos⟩

/-- **The affine operation keeps the invariant** (fold: Theorem 4.1 via `fold_endTot`; fallback: it ends the
call, Lemma 5.4). -/
lemma aff_tp {F : Fuel} (hcorr : (2 * n + 12) * (8 * n ^ 2) < F.corr) {W₀ W : Vec n} {A : Finset (Fin n)}
    {b : Vec n} {j : Fin n} (hP : TP c W₀ A W) (hgi : GI c A b) (hj : j ∈ A)
    (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0) :
    TOk (SortedP c (TP c W₀) (comp c.G A j) W) (TR c W₀) (QC c) A
      (c.affOp (comp c.G A j) (Ctx.marks (comp c.G A j) b) F.corr W) := by
  have hcO := ctxOK_of_frame hU hF hc
  set C := comp c.G A j with hCdef
  set d := Ctx.marks C b with hddef
  have hCA : C ⊆ A := comp_subset _ _ hj
  unfold Ctx.affOp
  split_ifs with h0 hL
  · exact ⟨hP, h0, fun _ _ => rfl⟩
  · -- the fold
    have hAB : AffB (gcmOn c.G A) C d :=
      affine_marks c.gsym hcO.diag (hcO.obtA hgi.ok.inS) hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj haff
    have hAD := affData_of_affB hcO hCA hgi.ok.inS hAB
    obtain ⟨hfin, hcard⟩ := fold_corr_bound hcO hgi hj haff hL
    have hne := corrLoop_ne_none hAD F.corr _ hfin (lt_of_le_of_lt hcard hcorr)
    rcases hcl : c.corrLoop C F.corr (W + c.foldT C d W) with _ | W'
    · exact absurd hcl hne
    · simp only
      obtain ⟨hend, hloc⟩ := fold_endTot hU hF hc hgi.ok hj haff hL hcl
      have hΔ : ∀ l, W l ≤ W' l := fun l => by
        by_cases hl : l ∈ C
        · have : 0 ≤ W' l - W l := hend.nonneg ⟨l, hl⟩
          omega
        · rw [hloc l hl]
      have hΔA : ∀ l, W' l ≠ W l → l ∈ A := fun l hl => by
        by_contra hlA; exact hl (hloc l (fun h => hlA (hCA h)))
      have hsrt := corrLoop_sorted c C _ _ _ hcl
      have h1 := chk_tp (A' := A) (W₀ := W₀) (X := W') (fun l => le_trans (hP.W0 l) (hΔ l))
        (fun l hl => by
          by_cases h : W' l = W l
          · exact hP.WS l (by rwa [← h])
          · exact hP.inS l (hΔA l h))
        (fun hbig => hP.add hcO hΔ hΔA hbig)
      refine h1.chk_eq.mono fun A' W'' ⟨hW'', he⟩ => ?_
      subst he
      exact ⟨hW'', hsrt, hloc⟩
  · -- the fallback ends the call
    simp only
    obtain ⟨i, hiC, hip⟩ : ∃ i ∈ C, 0 < c.p W i ∧
        ((List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l))).getD c.y = i := by
      push Not at h0
      obtain ⟨l, hl, hlp⟩ := h0
      rcases hf : (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) with _ | i
      · have := List.find?_eq_none.1 hf l (List.mem_finRange l); simp [hl, hlp] at this
      · have := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨i, this.1, this.2, rfl⟩
    rw [hip.2]
    set g := ∑ l ∈ C, d l * c.h l with hg
    set k := (c.ht W - 2 * c.h i) / (2 * g) with hk
    set β := ev i + k • d with hβ
    set a := ∑ l, β l * c.p W l with ha
    have hdC : ∀ l ∈ C, 1 ≤ d l := fun l hl => by simp [hddef, Ctx.marks, hl]; exact hgi.ok.pos l (hCA hl)
    have hd0 : ∀ l, l ∉ C → d l = 0 := fun l hl => by simp [hddef, Ctx.marks, hl]
    have hd6 : ∀ l, d l ≤ 6 := fun l => by
      by_cases hl : l ∈ C
      · simp [hddef, Ctx.marks, hl]; exact hgi.ok.le6 l
      · rw [hd0 l hl]; norm_num
    have hdn : ∀ l, 0 ≤ d l := fun l => by
      by_cases hl : l ∈ C
      · have := hdC l hl; omega
      · rw [hd0 l hl]
    have hhpos := hcO.hpos
    -- `Σ_C h ≤ H − h(Y)`
    have hsumC : ∑ l ∈ C, c.h l ≤ c.H - c.ht W := by
      have e : c.H - c.ht W = ∑ l, W l * c.h l := by
        simp only [Ctx.H, Ctx.ht, dotProduct]; ring_nf; exact sum_congr rfl fun l _ => by ring
      rw [e]
      calc ∑ l ∈ C, c.h l ≤ ∑ l ∈ C, W l * c.h l := sum_le_sum fun l hl => by
            have h1 := hP.fired l (hCA hl); have h2 := hP.nonneg l; have h3 := hhpos l; nlinarith
        _ ≤ ∑ l, W l * c.h l := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun l _ _ => mul_nonneg (hP.W0 l) (hhpos l).le
    have hg6 : g ≤ 6 * ∑ l ∈ C, c.h l := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hd6 l) (hhpos l).le
    have hhi : c.h i ≤ g := by
      have := single_le_sum (f := fun l => d l * c.h l) (fun l _ => mul_nonneg (hdn l) (hhpos l).le) hiC
      have h1 := hdC i hiC; have h2 := hhpos i
      simp only at this; nlinarith
    have hbig := hP.big
    have hHle := ht_le hcO (hP.W0)
    have hg1 : 1 ≤ g := le_trans (by have := hhpos i; omega) hhi
    have h4g : 4 * g < c.ht W := by omega
    -- `k ≥ 1` and the floor bounds
    have hk1 : 1 ≤ k := by
      rw [hk]; exact (Int.le_ediv_iff_mul_le (by omega)).2 (by omega)
    have hkle : k * (2 * g) ≤ c.ht W - 2 * c.h i := Int.ediv_mul_le _ (by omega)
    have hklt : c.ht W - 2 * c.h i < (k + 1) * (2 * g) := by
      have := Int.lt_ediv_add_one_mul_self (c.ht W - 2 * c.h i) (show 0 < 2 * g by omega)
      linarith
    -- the amount and the height of the pivot
    have hdp : ∑ l, d l * c.p W l = -c.lev C d W := by
      unfold Ctx.lev; rw [neg_neg]
      exact (sum_subset (subset_univ _) (fun l _ hl => by rw [hd0 l hl, zero_mul])).symm
    have hdh : ∑ l, d l * c.h l = g :=
      (sum_subset (subset_univ _) (fun l _ hl => by rw [hd0 l hl, zero_mul])).symm
    have ha' : a = c.p W i + k * (-c.lev C d W) := by
      rw [ha, ← hdp]
      simp only [hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply, add_mul, sum_add_distrib,
        ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, Finset.mul_sum, mul_assoc]
    have ha1 : 1 ≤ a := by
      rw [ha']; push Not at hL; nlinarith
    have hhb : c.h ⬝ᵥ β = c.h i + k * g := by
      rw [hβ, dotProduct_add, dotProduct_smul, dot_ev, smul_eq_mul]
      rw [← hdh]; simp only [dotProduct]; congr 1; congr 1
      exact sum_congr rfl fun l _ => by ring
    have hht : c.ht (W + a • β) = c.ht W - a * (c.h i + k * g) := by
      unfold Ctx.ht; rw [dotProduct_add, dotProduct_smul, hhb, smul_eq_mul]; ring
    have hβ0 : ∀ l, 0 ≤ β l := fun l => by
      simp only [hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply]
      have := hdn l; split_ifs <;> nlinarith
    have hnc : hcheck c.H (c.ht (W + a • β)) ≠ .cont := by
      intro hcont
      have := (hcheck_cont hcont).2
      rw [hht] at this
      have hpiv : c.ht W < 2 * (c.h i + k * g) + 2 * g := by nlinarith
      have hpiv2 : c.h i + k * g ≤ a * (c.h i + k * g) := by
        have : 0 ≤ c.h i + k * g := by nlinarith
        nlinarith
      nlinarith
    unfold Ctx.chk
    split
    · rename_i h; exact absurd h hnc
    · rename_i ε h
      refine ⟨fun l => ?_, fun l hl => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := hP.W0 l; have := hβ0 l; nlinarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hl
        by_cases hW : W l = 0
        · rw [hW, zero_add] at hl
          have hβl : β l ≠ 0 := fun h => hl (by rw [h, mul_zero])
          have : l ∈ C := by
            by_contra hlC
            apply hβl
            simp only [hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply, hd0 l hlC, mul_zero,
              add_zero]
            rw [if_neg (fun (e : l = i) => hlC (e ▸ hiC))]
          exact hP.inS l (hCA this)
        · exact hP.WS l hW
      · rcases hcheck_stop h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · trivial

/-- **The counting instance.** -/
theorem elemT_tp {F : Fuel} (hcorr : (2 * n + 12) * (8 * n ^ 2) < F.corr) :
    ElemT c F (TP c) (TR c) (QC c) := by
  have hcO := ctxOK_of_frame hU hF hc
  refine ⟨fun W₀ A W i hP hi hp => ?_, fun W₀ A W i hP hi hiA => ?_,
    fun W₀ A b W j hP hgi hj haff => aff_tp hU hF hc hcorr hP hgi hj haff,
    fun W₀ A W hP hex => ?_, fun W₀ A W hP hne hpl hpsd => ⟨hP, hne, hpl, hpsd⟩⟩
  · refine chk_tp (fun l => ?_) (fun l hl => ?_) (fun hbig => hP.fire hcO hi hp hbig)
    · simp only [Ctx.fire, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply]
      have := hP.W0 l; split_ifs <;> omega
    · simp only [Ctx.fire, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply] at hl
      by_cases hli : l = i
      · rw [hli]; exact hi
      · rw [if_neg hli] at hl; exact hP.WS l (by simpa using hl)
  · have hiS := posList_inS hi
    have hp : 0 < c.p W i := lt_of_lt_of_le (posList_pos hi) (hP.p_mono hcO hiA hiS)
    refine chk_tp (fun l => ?_) (fun l hl => ?_) (fun hbig => hP.fire hcO hiS hp hbig)
    · simp only [Ctx.fire, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply]
      have := hP.W0 l; split_ifs <;> omega
    · simp only [Ctx.fire, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply] at hl
      by_cases hli : l = i
      · rw [hli]; exact hiS
      · rw [if_neg hli] at hl; exact hP.WS l (by simpa using hl)
  · refine ⟨hP.W0, hP.WS, Or.inr (Or.inr ⟨rfl, hP.big, ?_, hex⟩)⟩
    -- the subtraction is nonzero
    have hW : ∃ l, 1 ≤ W l := by
      rcases A.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
      · have hWW : W = W₀ := funext fun l => by
          by_contra h; exact absurd (hP.supp l h) (by simp)
        rcases hP.start with h | ⟨j, hj, hjp⟩
        · obtain ⟨l, hl⟩ : ∃ l, W₀ l ≠ 0 := by
            by_contra h'; push Not at h'; exact h (funext h')
          refine ⟨l, ?_⟩
          have := hP.nonneg l; rw [hWW]; omega
        · have := hex j hj; rw [hWW] at this; omega
      · exact ⟨l, by have := hP.fired l hl; have := hP.nonneg l; omega⟩
    obtain ⟨l, hl⟩ := hW
    unfold Ctx.ht Ctx.H
    have : W l * c.h l ≤ c.h ⬝ᵥ W := by
      simp only [dotProduct]
      have := single_le_sum (f := fun m => c.h m * W m) (fun m _ => mul_nonneg (hcO.hpos m).le (hP.W0 m))
        (mem_univ l)
      simp only at this; linarith
    have := hcO.hpos l
    nlinarith

end Frame

end QuiverMutation.SimpleDesc.Phase

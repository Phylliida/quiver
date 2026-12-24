import QuiverMutation.SimpleDesc.EvictIncFold

/-!
# LEVICT §7, Lemma 7.6(c): every completed admission is a positive play

`LEVICT-PROOF.md` Lemma 7.6(c) expands every operation into positive simple firings. `PlayC c W ks W'`: firing the
labels `ks` (each in `S`, each with positive pairing) leads from `W` to `W'`.
* `corrLoop_play`, `pdSort_play`, `pdEv_play`: the PD sorts are literal positive plays;
* `fold_play`: the rounded fold ends where a positive play on `C` ends (`fold_endTot`, `qW_fire`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGFinite Affine

variable {n : ℕ}

set_option linter.unusedSectionVars false

/-- **A positive play** in a call: fire the labels of `ks` in order, each in `S` with positive pairing. -/
def PlayC (c : Ctx n) : Vec n → List (Fin n) → Vec n → Prop
  | W, [], W' => W' = W
  | W, k :: ks, W' => c.inS k ∧ 0 < c.p W k ∧ PlayC c (c.fire W k) ks W'

lemma PlayC.append {c : Ctx n} : ∀ {W W' W'' : Vec n} {ks ks' : List (Fin n)}, PlayC c W ks W' →
    PlayC c W' ks' W'' → PlayC c W (ks ++ ks') W''
  | W, W', W'', [], ks', h1, h2 => by simp only [PlayC] at h1; subst h1; exact h2
  | W, W', W'', k :: ks, ks', h1, h2 => ⟨h1.1, h1.2.1, PlayC.append h1.2.2 h2⟩

lemma find_pos_spec {c : Ctx n} {C : Finset (Fin n)} {W : Vec n} {l : Fin n}
    (h : (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) = some l) :
    l ∈ C ∧ 0 < c.p W l := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this

lemma corrLoop_play {c : Ctx n} {C : Finset (Fin n)} (hCS : ∀ l ∈ C, c.inS l) :
    ∀ (k : ℕ) (W W' : Vec n), c.corrLoop C k W = some W' → ∃ ks, PlayC c W ks W' ∧ ∀ x ∈ ks, x ∈ C
  | 0, W, W', h => by simp [Ctx.corrLoop] at h
  | k + 1, W, W', h => by
    unfold Ctx.corrLoop at h
    rcases hf : (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) with _ | l <;>
      rw [hf] at h
    · simp only [Option.some.injEq] at h; exact ⟨[], h.symm, by simp⟩
    · obtain ⟨hlC, hlp⟩ := find_pos_spec hf
      obtain ⟨ks, hks, hksC⟩ := corrLoop_play hCS k _ _ h
      exact ⟨l :: ks, ⟨hCS l hlC, hlp, hks⟩, fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hlC
        · exact hksC x hx⟩

lemma chk_cont' {c : Ctx n} {X W : Vec n} (h : c.chk X = .cont W) : W = X := (chk_cont h).1

lemma pdSort_play {c : Ctx n} {C : Finset (Fin n)} (hCS : ∀ l ∈ C, c.inS l) :
    ∀ (k : ℕ) (W W' : Vec n), c.pdSort C k W = .cont W' → ∃ ks, PlayC c W ks W' ∧ ∀ x ∈ ks, x ∈ C
  | 0, W, W', h => by simp [Ctx.pdSort] at h
  | k + 1, W, W', h => by
    unfold Ctx.pdSort at h
    rcases hf : (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) with _ | l <;>
      rw [hf] at h
    · simp only [PO.cont.injEq] at h; exact ⟨[], h.symm, by simp⟩
    · obtain ⟨hlC, hlp⟩ := find_pos_spec hf
      simp only at h
      rcases hck : c.chk (c.fire W l) with W1 | ⟨W1, ε⟩ | ⟨W1, A1⟩ | _ | _ <;> rw [hck] at h <;>
        simp only [PO.bind] at h
      have e := chk_cont' hck
      subst e
      obtain ⟨ks, hks, hksC⟩ := pdSort_play hCS k _ _ h
      exact ⟨l :: ks, ⟨hCS l hlC, hlp, hks⟩, fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hlC
        · exact hksC x hx⟩
      all_goals simp at h

lemma pdEv_play {c : Ctx n} {C : Finset (Fin n)} (hCS : ∀ l ∈ C, c.inS l) {k : ℕ} {W W' : Vec n}
    (h : pdEv c C k W = .cont W') : ∃ ks, PlayC c W ks W' ∧ ∀ x ∈ ks, x ∈ C := by
  unfold pdEv at h
  rcases hcl : c.corrLoop C k W with _ | W1 <;> rw [hcl] at h
  · simp at h
  · simp only at h
    split at h
    · simp only [PO.cont.injEq] at h; subst h; exact corrLoop_play hCS k W W1 hcl
    · exact pdSort_play hCS k W W' h

/-- A checked positive play in any order (`RP`) that continues is a positive play (generalizes `pdSort_play`). -/
lemma rp_play {c : Ctx n} {C : Finset (Fin n)} (hCS : ∀ l ∈ C, c.inS l) {W W' : Vec n} {o : PO n}
    (h : RP c C W o) (ho : o = .cont W') : ∃ ks, PlayC c W ks W' ∧ ∀ x ∈ ks, x ∈ C := by
  induction h with
  | done _ => exact ⟨[], (PO.cont.inj ho).symm, by simp⟩
  | @step W l o hl hp _ _ ih =>
    obtain ⟨ks, hks, hksC⟩ := ih ho
    exact ⟨l :: ks, ⟨hCS l hl, hp, hks⟩, fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hl
      · exact hksC x hx⟩
  | @halt W l hl hp hnc => exact absurd ho (hnc W')
  | oof => simp at ho

lemma pdEvR_play (r : Rep) {c : Ctx n} {C : Finset (Fin n)} (hCS : ∀ l ∈ C, c.inS l) {k : ℕ} {W W' : Vec n}
    (h : pdEvR r c C k W = .cont W') : ∃ ks, PlayC c W ks W' ∧ ∀ x ∈ ks, x ∈ C := by
  unfold pdEvR at h
  rcases hcl : c.corrLoop C k W with _ | W1 <;> rw [hcl] at h
  · simp at h
  · simp only at h
    split at h
    · simp only [PO.cont.injEq] at h; subst h; exact corrLoop_play hCS k W W1 hcl
    · exact rp_play hCS (r.ok.play c C k W) h

/-- A positive play on the subtype `C` is a positive play of the call. -/
lemma subPlay {c : Ctx n} {C : Finset (Fin n)} (hCS : ∀ l ∈ C, c.inS l) :
    ∀ (w : List C) (W : Vec n), PosPlay (GJ c C) (qW c C W) w →
      PlayC c W (w.map Subtype.val) (W + extC C (regG (GJ c C) (qW c C W) w))
  | [], W, _ => by
    show W + extC C 0 = W
    funext x; simp [extC]
  | a :: w, W, h => by
    refine ⟨hCS a a.2, h.1, ?_⟩
    have hq : qW c C (c.fire W a) = fireG (GJ c C) (qW c C W) a := by
      rw [qW_fire c C W a.2 c.gsym]
    have ih := subPlay hCS w (c.fire W a) (by rw [hq]; exact h.2)
    rw [hq] at ih
    convert ih using 1
    rw [regG, add_comm (Pi.single _ _), extC_add_single]
    simp only [Ctx.fire, qW]; abel

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hc : choosePair c.E c.h = some (x₀, c.y))
include hU hF hc

/-- **The affine operation** of a continuing admission is a positive play on the component (the fold by
`fold_endTot`; the fallback never continues, PHASE-PROOF Lemma 5.4 as in `aff_e`). -/
theorem affOp_play {fc : ℕ} {A : Finset (Fin n)} {b W W' : Vec n} {j : Fin n} (hP : BI c A W) (hgi : GI c A b)
    (hj : j ∈ A) (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0)
    (h : c.affOp (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) fc W = .cont W') :
    ∃ ks, PlayC c W ks W' ∧ ∀ x ∈ ks, x ∈ Phase.comp c.G A j := by
  have hcO := ctxOK_of_frame hU hF hc
  set C := Phase.comp c.G A j with hCdef
  set d := Ctx.marks C b with hddef
  have hCA : C ⊆ A := Phase.comp_subset _ _ hj
  have hCS : ∀ l ∈ C, c.inS l := fun l hl => hP.inS l (hCA hl)
  unfold Ctx.affOp at h
  split_ifs at h with h0 hL
  · simp only [PO.cont.injEq] at h; exact ⟨[], h.symm, by simp⟩
  · -- the fold
    rcases hcr : c.corrLoop C fc (W + c.foldT C d W) with _ | W1 <;> rw [hcr] at h
    · simp at h
    · simp only at h
      have e := chk_cont' h; subst e
      obtain ⟨⟨w, ⟨hpp, -⟩, hreg⟩, hoff⟩ := fold_endTot hU hF hc hgi.ok hj haff hL hcr
      have hpl := subPlay hCS w W hpp
      rw [hreg] at hpl
      refine ⟨w.map Subtype.val, ?_, fun x hx => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact a.2⟩
      convert hpl using 1
      funext l
      by_cases hl : l ∈ C
      · simp [extC, hl]
      · simp [extC, hl, hoff l hl]
  · -- the fallback ends the call
    exfalso
    simp only at h
    obtain ⟨i, hiC, hip⟩ : ∃ i ∈ C, 0 < c.p W i ∧
        ((List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l))).getD c.y = i := by
      push Not at h0
      obtain ⟨l, hl, hlp⟩ := h0
      rcases hf : (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) with _ | i
      · have := List.find?_eq_none.1 hf l (List.mem_finRange l); simp [hl, hlp] at this
      · have := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨i, this.1, this.2, rfl⟩
    rw [hip.2] at h
    set g := ∑ l ∈ C, d l * c.h l with hg
    set k := (c.ht W - 2 * c.h i) / (2 * g) with hk
    set β := ev i + k • d with hβ
    set a := ∑ l, β l * c.p W l with ha
    have hdC : ∀ l ∈ C, 1 ≤ d l := fun l hl => by simp [hddef, Ctx.marks, hl]; exact hgi.ok.pos l (hCA hl)
    have hd0 : ∀ l, l ∉ C → d l = 0 := fun l hl => by simp [hddef, Ctx.marks, hl]
    have hdn : ∀ l, 0 ≤ d l := fun l => by
      by_cases hl : l ∈ C
      · have := hdC l hl; omega
      · rw [hd0 l hl]
    have hd6 : ∀ l, d l ≤ 6 := fun l => by
      by_cases hl : l ∈ C
      · simp [hddef, Ctx.marks, hl]; exact hgi.ok.le6 l
      · rw [hd0 l hl]; norm_num
    have hhpos := hcO.hpos
    have hsumC : ∑ l ∈ C, c.h l ≤ c.H - c.ht W := by
      have e : c.H - c.ht W = ∑ l, W l * c.h l := by
        simp only [Ctx.H, Ctx.ht, dotProduct]; ring_nf; exact sum_congr rfl fun l _ => by ring
      rw [e]
      calc ∑ l ∈ C, c.h l ≤ ∑ l ∈ C, W l * c.h l := sum_le_sum fun l hl => by
            have h1 := hP.fired l (hCA hl); have h3 := hhpos l; nlinarith
        _ ≤ ∑ l, W l * c.h l := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun l _ _ => mul_nonneg (hP.nonneg l) (hhpos l).le
    have hg6 : g ≤ 6 * ∑ l ∈ C, c.h l := by
      rw [Finset.mul_sum]
      exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hd6 l) (hhpos l).le
    have hhi : c.h i ≤ g := by
      have := single_le_sum (f := fun l => d l * c.h l) (fun l _ => mul_nonneg (hdn l) (hhpos l).le) hiC
      have h1 := hdC i hiC; have h2 := hhpos i
      simp only at this; nlinarith
    have hbig := hP.big
    have hHle := ht_le hcO hP.nonneg
    have hg1 : 1 ≤ g := le_trans (by have := hhpos i; omega) hhi
    have h4g : 4 * g < c.ht W := by omega
    have hk1 : 1 ≤ k := by
      rw [hk]; exact (Int.le_ediv_iff_mul_le (by omega)).2 (by omega)
    have hkle : k * (2 * g) ≤ c.ht W - 2 * c.h i := Int.ediv_mul_le _ (by omega)
    have hklt : c.ht W - 2 * c.h i < (k + 1) * (2 * g) := by
      have := Int.lt_ediv_add_one_mul_self (c.ht W - 2 * c.h i) (show 0 < 2 * g by omega)
      linarith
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
    have hcont : hcheck c.H (c.ht (W + a • β)) = .cont := by
      unfold Ctx.chk at h
      split at h
      · assumption
      · simp at h
      · simp at h
    have := (hcheck_cont hcont).2
    rw [hht] at this
    have hpiv : c.ht W < 2 * (c.h i + k * g) + 2 * g := by nlinarith
    have hpiv2 : c.h i + k * g ≤ a * (c.h i + k * g) := by
      have : 0 ≤ c.h i + k * g := by nlinarith
      nlinarith
    nlinarith

/-- **A completed admission is a positive play** from the old to the new subtraction. -/
theorem adm_play {F : EvFuel} {s s' : St n} (hI : CI U Mt c s) (h : sel c F s = .next s') :
    ∃ ks, PlayC c s.W ks s'.W := by
  have hcO := ctxOK_of_frame hU hF hc
  rw [sel_eq] at h
  split_ifs at h with hex
  obtain ⟨hxS, hpx⟩ : c.inS (entOf c s) ∧ 0 < c.p s.W (entOf c s) :=
    entrant_spec c s.A (snapOf c s) (srvOf s) s.W hex
  unfold admitStep at h
  rcases hp : prune c F (entOf c s) F.prune s.A with ⟨A, b, evs⟩ | _ <;> rw [hp] at h
  · simp only at h
    obtain ⟨hAs, hgi⟩ := prune_ok hcO F hxS F.prune s.A hI.bi.inS A b evs hp
    set x := entOf c s
    rcases hb : (c.chk (c.fire s.W x)).bind (sortJ c F (Phase.comp c.G (insert x A) x) b) with
      W' | ⟨W', ε⟩ | ⟨W', A''⟩ | _ | _ <;> rw [hb] at h
    · simp only [SR.next.injEq] at h
      subst h
      obtain ⟨W1, hck, hsrt⟩ := PO.bind_cont hb
      obtain ⟨e, hbig₁⟩ := chk_cont hck
      subst e
      have hxA' : x ∈ insert x A := mem_insert_self _ _
      have hA'S : ∀ l ∈ insert x A, c.inS l := fun l hl => by
        rcases mem_insert.1 hl with h | h
        · rw [h]; exact hxS
        · exact hI.bi.inS l (hAs h)
      have hX0 : ∀ l, 0 ≤ c.fire s.W x l := fun l => le_trans (hI.bi.nonneg l) (fire_ge s.W hpx l)
      have hXS : ∀ l, c.fire s.W x l ≠ 0 → c.inS l := fun l hl => by
        by_cases hlx : l = x
        · rw [hlx]; exact hxS
        · rw [fire_off s.W x l hlx] at hl; exact hI.bi.supp l hl
      have hB₁ : BI c (insert x A) (c.fire s.W x) := by
        refine ⟨hbig₁, hX0, hXS, hA'S, fun l hl => ?_⟩
        by_cases hlx : l = x
        · rw [hlx, fire_self]; have := hI.bi.nonneg x; omega
        · exact le_trans (hI.bi.fired l (hAs ((mem_insert.1 hl).resolve_left hlx))) (fire_ge s.W hpx l)
      have hCS : ∀ l ∈ Phase.comp c.G (insert x A) x, c.inS l :=
        fun l hl => hA'S l (Phase.comp_subset _ _ hxA' hl)
      have hsort : ∃ ks, PlayC c (c.fire s.W x) ks W' := by
        unfold sortJ at hsrt
        split_ifs at hsrt with haff
        · obtain ⟨ks, hks, -⟩ := affOp_play hU hF hc hB₁ hgi hxA' haff hsrt
          exact ⟨ks, hks⟩
        · obtain ⟨ks, hks, -⟩ := pdEvR_play F.rep hCS hsrt
          exact ⟨ks, hks⟩
      obtain ⟨ks, hks⟩ := hsort
      exact ⟨x :: ks, hxS, hpx, hks⟩
    all_goals simp at h
  · simp at h

end Frame

end QuiverMutation.SimpleDesc.Evict

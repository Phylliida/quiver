import QuiverMutation.SimpleDesc.EvictPrune
import QuiverMutation.SimpleDesc.PhaseTP
import QuiverMutation.SimpleDesc.PhaseSound

/-!
# LEVICT: the operations of an admission on every input (`LEVICT-PROOF.md` §1 (CA1)–(CA5), §3)

`EOk P Q g r o`: the outcome `o` of an operation continues with `P`, ends the call with `Q`, never resets, rejects
only if `r`, and runs out of fuel only if the fuel condition `g` fails.

* `chk_e`: a height check (a stop satisfies PHASE's end-of-call predicate `QC`).
* `aff_e`: PHASE's affine operation on the component of a resident set (copy of `Phase.aff_tp` with the call
  invariant `BI` of LEVICT, whose residents need only have fired since the start of the call, (CA3)): it adds a
  nonnegative vector supported on the component and leaves it nonpositive, or ends the call (the fallback always
  does, PHASE-PROOF Lemma 5.4).
* `pdSort_e`, `corrLoop_pd`, `pdEv_e`: the PD sort by bulk evaluation with one replay (Lemma 2.3, operational part).
* `sortJ_e`: the sort of the new component.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGFinite Affine

variable {n : ℕ}

/-- Outcome predicate of an operation of an admission. -/
def EOk (P : Vec n → Prop) (Q : Vec n → ℤ → Prop) (g r : Prop) : PO n → Prop
  | .cont W => P W
  | .stop W ε => Q W ε
  | .reset _ _ => False
  | .rej => r
  | .oof => ¬ g

lemma EOk.bind {P P' : Vec n → Prop} {Q : Vec n → ℤ → Prop} {g r : Prop} {o : PO n} {f : Vec n → PO n}
    (ho : EOk P Q g r o) (hf : ∀ W, P W → EOk P' Q g r (f W)) : EOk P' Q g r (o.bind f) := by
  cases o with
  | cont W => exact hf W ho
  | stop W ε => exact ho
  | reset W A => exact ho.elim
  | rej => exact ho
  | oof => exact ho

lemma EOk.mono {P P' : Vec n → Prop} {Q Q' : Vec n → ℤ → Prop} {g g' r r' : Prop} {o : PO n}
    (ho : EOk P Q g r o) (hP : ∀ W, P W → P' W) (hQ : ∀ W ε, Q W ε → Q' W ε) (hg : g' → g) (hr : r → r') :
    EOk P' Q' g' r' o := by
  cases o with
  | cont W => exact hP W ho
  | stop W ε => exact hQ W ε ho
  | reset W A => exact ho.elim
  | rej => exact hr ho
  | oof => exact fun h => ho (hg h)

/-- Combine the termination/end predicate with PHASE's soundness predicate and a no-rejection fact. -/
lemma EOk.comb {P : Vec n → Prop} {Q : Vec n → ℤ → Prop} {g : Prop} {o : PO n}
    {P₁ R₁ : Finset (Fin n) → Vec n → Prop} {Q₁ : Vec n → ℤ → Prop} {A : Finset (Fin n)} {V : Prop}
    (hT : EOk P Q g True o) (hS : POk P₁ R₁ Q₁ True A o) (hV : V → o ≠ .rej) :
    EOk (fun W => P W ∧ P₁ A W) (fun W ε => Q W ε ∧ Q₁ W ε) g (¬ V) o := by
  cases o with
  | cont W => exact ⟨hT, hS⟩
  | stop W ε => exact ⟨hT, hS⟩
  | reset W A => exact hT.elim
  | rej => exact fun hv => hV hv rfl
  | oof => exact hT

/-- The basic call invariant at a moment of a call: the last height check passed, the subtraction is
nonnegative and supported on `S`, and the given set lies in `S` and has fired. -/
structure BI (c : Ctx n) (A : Finset (Fin n)) (W : Vec n) : Prop where
  big : 31 * c.H < 32 * c.ht W
  nonneg : ∀ l, 0 ≤ W l
  supp : ∀ l, W l ≠ 0 → c.inS l
  inS : ∀ l ∈ A, c.inS l
  fired : ∀ l ∈ A, 1 ≤ W l

/-- The result of a completed sort of `C` from `W`. -/
def SrtP (c : Ctx n) (C : Finset (Fin n)) (W W' : Vec n) : Prop :=
  31 * c.H < 32 * c.ht W' ∧ (∀ l, W l ≤ W' l) ∧ (∀ l, l ∉ C → W' l = W l) ∧ ∀ l ∈ C, c.p W' l ≤ 0

section Basic

variable {c : Ctx n}

/-- **A height check.** -/
lemma chk_e {X : Vec n} (hX0 : ∀ l, 0 ≤ X l) (hXS : ∀ l, X l ≠ 0 → c.inS l) (g : Prop) :
    EOk (fun W => W = X ∧ 31 * c.H < 32 * c.ht X) (QC c) g True (c.chk X) := by
  unfold Ctx.chk
  split
  · rename_i h; exact ⟨rfl, (hcheck_cont h).2⟩
  · rename_i ε h
    refine ⟨hX0, hXS, ?_⟩
    rcases hcheck_stop h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · trivial

lemma fire_ge (W : Vec n) {i : Fin n} (hp : 0 < c.p W i) (l : Fin n) : W l ≤ c.fire W i l := by
  simp only [Ctx.fire, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev, Pi.single_apply]
  split_ifs <;> omega

lemma fire_off (W : Vec n) (i l : Fin n) (hl : l ≠ i) : c.fire W i l = W l := by
  simp [Ctx.fire, ev, Pi.single_apply, hl]

/-- Positive plays without checks: nonnegative, local, ending nonpositive. -/
lemma corrLoop_mono (C : Finset (Fin n)) :
    ∀ (k : ℕ) (W W' : Vec n), c.corrLoop C k W = some W' →
      (∀ l, W l ≤ W' l) ∧ (∀ l, l ∉ C → W' l = W l)
  | 0, _, _, h => by simp [Ctx.corrLoop] at h
  | k + 1, W, W', h => by
    unfold Ctx.corrLoop at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨fun _ => le_rfl, fun _ _ => rfl⟩
    · rename_i l hl
      have hl' := List.find?_some hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      obtain ⟨h1, h2⟩ := corrLoop_mono C k _ W' h
      refine ⟨fun m => le_trans (fire_ge W hl'.2 m) (h1 m), fun m hm => ?_⟩
      rw [h2 m hm, fire_off W l m (fun e => hm (e ▸ hl'.1))]

/-- A PD positive play without checks ends within the root count. -/
lemma corrLoop_pd {C : Finset (Fin n)} (hgcm : GCM (GJ c C)) (hpd : PosDefZ (GJ c C)) :
    ∀ (k : ℕ) (W : Vec n), UGFinite.N hgcm hpd (qW c C W) < k → c.corrLoop C k W ≠ none
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, W, hk => by
    unfold Ctx.corrLoop
    split
    · simp
    · rename_i l hl
      have hl' := List.find?_some hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      refine corrLoop_pd hgcm hpd k _ ?_
      have := UGFinite.N_fire hgcm hpd (qW c C W) (i := ⟨l, hl'.1⟩) hl'.2
      rw [← qW_fire' c C W hl'.1] at this
      omega

/-- **The replayed PD sort** (positive firings, a check after each). -/
lemma pdSort_e {C : Finset (Fin n)} (hCS : ∀ l ∈ C, c.inS l) (hgcm : GCM (GJ c C)) (hpd : PosDefZ (GJ c C)) :
    ∀ (k : ℕ) (W : Vec n), 31 * c.H < 32 * c.ht W → (∀ l, 0 ≤ W l) → (∀ l, W l ≠ 0 → c.inS l) →
      EOk (SrtP c C W) (QC c) (UGFinite.N hgcm hpd (qW c C W) < k) True (c.pdSort C k W)
  | 0, _, _, _, _ => fun hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, W, hbig, h0, hS => by
    unfold Ctx.pdSort
    split
    · rename_i hf
      refine ⟨hbig, fun _ => le_rfl, fun _ _ => rfl, fun l hl => ?_⟩
      have := List.find?_eq_none.1 hf l (List.mem_finRange l)
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at this
      exact this hl
    · rename_i l hl
      have hl' := List.find?_some hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      have hX0 : ∀ m, 0 ≤ c.fire W l m := fun m => le_trans (h0 m) (fire_ge W hl'.2 m)
      have hXS : ∀ m, c.fire W l m ≠ 0 → c.inS m := fun m hm => by
        by_cases hml : m = l
        · rw [hml]; exact hCS l hl'.1
        · rw [fire_off W l m hml] at hm; exact hS m hm
      refine (chk_e hX0 hXS _).bind fun W₁ ⟨e, hbig₁⟩ => ?_
      subst e
      have ih := pdSort_e hCS hgcm hpd k _ hbig₁ hX0 hXS
      have hN := UGFinite.N_fire hgcm hpd (qW c C W) (i := ⟨l, hl'.1⟩) hl'.2
      rw [← qW_fire' c C W hl'.1] at hN
      refine ih.mono (fun W' ⟨b1, b2, b3, b4⟩ => ⟨b1, fun m => le_trans (fire_ge W hl'.2 m) (b2 m),
        fun m hm => by rw [b3 m hm, fire_off W l m (fun e => hm (e ▸ hl'.1))], b4⟩) (fun _ _ h => h)
        (fun h => by omega) id

/-- **PD sort with bulk evaluation and one replay.** -/
lemma pdEv_e {C : Finset (Fin n)} (hCS : ∀ l ∈ C, c.inS l) (hgcm : GCM (GJ c C)) (hpd : PosDefZ (GJ c C))
    {k : ℕ} {W : Vec n} (hbig : 31 * c.H < 32 * c.ht W) (h0 : ∀ l, 0 ≤ W l) (hS : ∀ l, W l ≠ 0 → c.inS l) :
    EOk (SrtP c C W) (QC c) (UGFinite.N hgcm hpd (qW c C W) < k) True (pdEv c C k W) := by
  unfold pdEv
  rcases hcl : c.corrLoop C k W with _ | W'
  · exact fun hk => corrLoop_pd hgcm hpd k W hk hcl
  · simp only
    split
    · rename_i h
      obtain ⟨h1, h2⟩ := corrLoop_mono C k W W' hcl
      exact ⟨(hcheck_cont h).2, h1, h2, corrLoop_sorted c C k W W' hcl⟩
    · exact pdSort_e hCS hgcm hpd k W hbig h0 hS

/-- Positive plays on a PD component are bounded by the root count `N(p_C)`. -/
lemma pplay_len_le {C : Finset (Fin n)} (hgcm : GCM (GJ c C)) (hpd : PosDefZ (GJ c C)) :
    ∀ (ks : List (Fin n)) (W W' : Vec n), PPlay c C W ks W' → ks.length ≤ UGFinite.N hgcm hpd (qW c C W)
  | [], _, _, _ => by simp
  | l :: ks, W, W', ⟨hl, hp, h⟩ => by
    have ih := pplay_len_le hgcm hpd ks _ W' h
    have hN := UGFinite.N_fire hgcm hpd (qW c C W) (i := ⟨l, hl⟩) hp
    rw [← qW_fire' c C W hl] at hN
    simp only [List.length_cons]; omega

lemma playLt_of_N {C : Finset (Fin n)} (hgcm : GCM (GJ c C)) (hpd : PosDefZ (GJ c C)) {k : ℕ} {W : Vec n}
    (hk : UGFinite.N hgcm hpd (qW c C W) < k) : PlayLt c C W k :=
  fun ks W' h => lt_of_le_of_lt (pplay_len_le hgcm hpd ks W W' h) hk

/-- **A checked positive play in any order** (`RP`): it continues with a completed sort or ends the call. -/
lemma rp_e {C : Finset (Fin n)} (hCS : ∀ l ∈ C, c.inS l) (hd : ∀ l ∈ C, c.G l l = 2) (g : Prop) {W : Vec n}
    {o : PO n} (h : RP c C W o) : 31 * c.H < 32 * c.ht W → (∀ l, 0 ≤ W l) → (∀ l, W l ≠ 0 → c.inS l) →
      o ≠ .oof → EOk (SrtP c C W) (QC c) g True o := by
  induction h with
  | done hs => intro hbig _ _ _; exact ⟨hbig, fun _ => le_rfl, fun _ _ => rfl, hs hd⟩
  | @step W l o hl hp hck _ ih =>
    intro hbig h0 hS ho
    have hX0 : ∀ m, 0 ≤ c.fire W l m := fun m => le_trans (h0 m) (fire_ge W hp m)
    have hXS : ∀ m, c.fire W l m ≠ 0 → c.inS m := fun m hm => by
      by_cases hml : m = l
      · rw [hml]; exact hCS l hl
      · rw [fire_off W l m hml] at hm; exact hS m hm
    have hbig₁ : 31 * c.H < 32 * c.ht (c.fire W l) := by
      have := chk_e (c := c) hX0 hXS g; rw [hck] at this; exact this.2
    exact (ih hbig₁ hX0 hXS ho).mono (fun W' ⟨b1, b2, b3, b4⟩ => ⟨b1, fun m => le_trans (fire_ge W hp m) (b2 m),
      fun m hm => by rw [b3 m hm, fire_off W l m (fun e => hm (e ▸ hl))], b4⟩) (fun _ _ h => h) id id
  | @halt W l hl hp hnc =>
    intro _ h0 hS _
    have hX0 : ∀ m, 0 ≤ c.fire W l m := fun m => le_trans (h0 m) (fire_ge W hp m)
    have hXS : ∀ m, c.fire W l m ≠ 0 → c.inS m := fun m hm => by
      by_cases hml : m = l
      · rw [hml]; exact hCS l hl
      · rw [fire_off W l m hml] at hm; exact hS m hm
    have h := chk_e (c := c) hX0 hXS g
    rcases hck : c.chk (c.fire W l) with W' | ⟨W', ε⟩ | ⟨W', A'⟩ | _ | _ <;> rw [hck] at h
    · exact absurd hck (hnc W')
    · exact h
    · exact h.elim
    · trivial
    · exact absurd hck (chk_ne_oof c _)
  | oof => intro _ _ _ ho; exact absurd rfl ho

/-- **The replayed PD sort, any replay** (generalizes `pdSort_e`). -/
lemma rep_e (r : Rep) {C : Finset (Fin n)} (hCS : ∀ l ∈ C, c.inS l) (hgcm : GCM (GJ c C))
    (hpd : PosDefZ (GJ c C)) (k : ℕ) (W : Vec n) (hbig : 31 * c.H < 32 * c.ht W) (h0 : ∀ l, 0 ≤ W l)
    (hS : ∀ l, W l ≠ 0 → c.inS l) :
    EOk (SrtP c C W) (QC c) (UGFinite.N hgcm hpd (qW c C W) < k) True (r.f n c C k W) := by
  by_cases ho : r.f n c C k W = .oof
  · rw [ho]; exact fun hk => r.ok.fuel c C k W (playLt_of_N hgcm hpd hk) ho
  · exact rp_e hCS (fun l hl => hgcm.diag ⟨l, hl⟩) _ (r.ok.play c C k W) hbig h0 hS ho

/-- **PD sort with bulk evaluation and one replay, any replay** (generalizes `pdEv_e`). -/
lemma pdEvR_e (r : Rep) {C : Finset (Fin n)} (hCS : ∀ l ∈ C, c.inS l) (hgcm : GCM (GJ c C))
    (hpd : PosDefZ (GJ c C)) {k : ℕ} {W : Vec n} (hbig : 31 * c.H < 32 * c.ht W) (h0 : ∀ l, 0 ≤ W l)
    (hS : ∀ l, W l ≠ 0 → c.inS l) :
    EOk (SrtP c C W) (QC c) (UGFinite.N hgcm hpd (qW c C W) < k) True (pdEvR r c C k W) := by
  unfold pdEvR
  rcases hcl : c.corrLoop C k W with _ | W'
  · exact fun hk => corrLoop_pd hgcm hpd k W hk hcl
  · simp only
    split
    · rename_i h
      obtain ⟨h1, h2⟩ := corrLoop_mono C k W W' hcl
      exact ⟨(hcheck_cont h).2, h1, h2, corrLoop_sorted c C k W W' hcl⟩
    · exact rep_e r hCS hgcm hpd k W hbig h0 hS

lemma hcheck_cont_mono {H v v' : ℤ} (h : hcheck H v' = .cont) (hv : v' ≤ v) : hcheck H v = .cont := by
  obtain ⟨h1, h2⟩ := hcheck_cont h
  unfold hcheck
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- The bulk play passes every intermediate check when its endpoint passes. -/
lemma pdSort_of_corrLoop (hh : ∀ l, 0 < c.h l) (C : Finset (Fin n)) :
    ∀ (k : ℕ) (W W' : Vec n), c.corrLoop C k W = some W' → hcheck c.H (c.ht W') = .cont →
      c.pdSort C k W = .cont W'
  | 0, _, _, h, _ => by simp [Ctx.corrLoop] at h
  | k + 1, W, W', h, hc => by
    unfold Ctx.corrLoop at h
    unfold Ctx.pdSort
    split at h
    · rename_i hf
      simp only [Option.some.injEq] at h; subst h
      rfl
    · rename_i l hl
      have hmono := (corrLoop_mono C k _ W' h).1
      have hle : c.ht W' ≤ c.ht (c.fire W l) := by
        unfold Ctx.ht
        have : c.h ⬝ᵥ c.fire W l ≤ c.h ⬝ᵥ W' :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hmono m) (hh m).le
        linarith
      have hchk : c.chk (c.fire W l) = .cont (c.fire W l) := by
        unfold Ctx.chk; rw [hcheck_cont_mono hc hle]
      rw [hchk]
      exact pdSort_of_corrLoop hh C k _ W' h hc

/-- **Lemma 2.3 (bulk evaluation with one replay does not change the run).** With positive heights, whenever the
bulk play does not run out of fuel, the PD step `pdEv` equals the positive play with a height check after every
firing (`Ctx.pdSort`, the rule's PD step): if the bulk endpoint passes the check, every intermediate height
passes too (heights decrease along a positive play); otherwise the rule's own play is the replay. -/
theorem pdEv_eq_pdSort (hh : ∀ l, 0 < c.h l) {C : Finset (Fin n)} {k : ℕ} {W : Vec n}
    (hne : c.corrLoop C k W ≠ none) : pdEv c C k W = c.pdSort C k W := by
  unfold pdEv
  rcases hcl : c.corrLoop C k W with _ | W'
  · exact absurd hcl hne
  · simp only
    split
    · rename_i h; exact (pdSort_of_corrLoop hh C k W W' hcl h).symm
    · rfl

end Basic

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hc : choosePair c.E c.h = some (x₀, c.y))
include hU hF hc

/-- **The affine operation on every input** (copy of `Phase.aff_tp` for the invariant `BI`). -/
lemma aff_e {fc : ℕ} {A : Finset (Fin n)} {b W : Vec n} {j : Fin n} (hP : BI c A W) (hgi : GI c A b)
    (hj : j ∈ A) (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) :
    EOk (SrtP c (Phase.comp c.G A j) W) (QC c) (96 * n ^ 2 < fc) True
      (c.affOp (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) fc W) := by
  have hcO := ctxOK_of_frame hU hF hc
  set C := Phase.comp c.G A j with hCdef
  set d := Ctx.marks C b with hddef
  have hCA : C ⊆ A := Phase.comp_subset _ _ hj
  unfold Ctx.affOp
  split_ifs with h0 hL
  · exact ⟨hP.big, fun _ => le_rfl, fun _ _ => rfl, h0⟩
  · -- the fold
    have hAB : AffB (gcmOn c.G A) C d :=
      affine_marks c.gsym hcO.diag (hcO.obtA hgi.ok.inS) hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj haff
    have hAD := affData_of_affB hcO hCA hgi.ok.inS hAB
    obtain ⟨hfin, hcard⟩ := fold_corr_bound hcO hgi hj haff hL
    rcases hcl : c.corrLoop C fc (W + c.foldT C d W) with _ | W'
    · exact fun hcorr => corrLoop_ne_none hAD fc _ hfin (lt_of_le_of_lt hcard hcorr) hcl
    · simp only
      obtain ⟨hend, hloc⟩ := fold_endTot hU hF hc hgi.ok hj haff hL hcl
      have hΔ : ∀ l, W l ≤ W' l := fun l => by
        by_cases hl : l ∈ C
        · have : 0 ≤ W' l - W l := hend.nonneg ⟨l, hl⟩
          omega
        · rw [hloc l hl]
      have hsrt := corrLoop_sorted c C _ _ _ hcl
      refine (chk_e (X := W') (fun l => le_trans (hP.nonneg l) (hΔ l)) (fun l hl => ?_) _).mono
        (fun W'' ⟨e, hbig⟩ => ?_) (fun _ _ h => h) (fun _ => trivial) id
      · by_cases h : W' l = W l
        · exact hP.supp l (by rwa [← h])
        · exact hP.inS l (hCA (by by_contra hlC; exact h (hloc l hlC)))
      · subst e; exact ⟨hbig, hΔ, hloc, hsrt⟩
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
        have := hP.nonneg l; have := hβ0 l; nlinarith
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
        · exact hP.supp l hW
      · rcases hcheck_stop h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    · trivial

/-- **The sort of the new component** on every input. -/
lemma sortJ_e (F : EvFuel) {A : Finset (Fin n)} {b W : Vec n} {j : Fin n} (hP : BI c A W) (hgi : GI c A b)
    (hj : j ∈ A) :
    EOk (SrtP c (Phase.comp c.G A j) W) (QC c) (4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr) True
      (sortJ c F (Phase.comp c.G A j) b W) := by
  have hcO := ctxOK_of_frame hU hF hc
  unfold sortJ
  split_ifs with haff
  · exact (aff_e hU hF hc hP hgi hj haff).mono (fun _ h => h) (fun _ _ h => h) (fun h => h.2) id
  · have hCA := Phase.comp_subset c.G A hj
    have hCS : ∀ l ∈ Phase.comp c.G A j, c.inS l := fun l hl => hgi.ok.inS l (hCA hl)
    have hgcm := hcO.gcmJ hCS
    have hpd := pd_of_GI hcO hgi hj haff
    refine (pdEvR_e F.rep hCS hgcm hpd hP.big hP.nonneg hP.supp).mono (fun _ h => h) (fun _ _ h => h) (fun h => ?_) id
    have h1 := LinN.N_le_sq hgcm hpd (qW c (Phase.comp c.G A j) W)
    have h2 : Fintype.card (Phase.comp c.G A j) ≤ n := by
      rw [Fintype.card_coe]; exact (card_le_univ _).trans (by simp)
    have : Fintype.card (Phase.comp c.G A j) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h2 2
    have := h.1
    omega

end Frame

end QuiverMutation.SimpleDesc.Evict

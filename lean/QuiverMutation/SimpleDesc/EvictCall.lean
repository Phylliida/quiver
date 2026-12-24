import QuiverMutation.SimpleDesc.EvictOps

/-!
# LEVICT: a call (`LEVICT-PROOF.md` §3 Lemma 3.1 (I1), (I2), (I4), Lemma 3.6, §4)

`CI`: the call invariant at a selection time — the last check passed, the subtraction is nonnegative,
supported on `S` and legal (a word of `W(S)` applied to `e_y`), the residents lie in `S`, have fired, form a PSD
set (I1), pair nonpositively with the target (I2), have residence totals `R_i ≥ 1` with `p_i ≥ 1 − 2R_i` (I3), and
the unserved labels of the block snapshot are positive outsiders in `S` (Lemma 3.3; `service_guard`,
`entrant_service`: the positivity guard of the service choice is vacuous).

* `adm_e`: an admission (firing of the entrant, then the sort of its new component) keeps the invariant and
  strictly lowers the signed height, or ends the call with PHASE's end predicates (`SQ`, `QC`); it rejects only on
  invalid inputs (via PHASE's `fire_valid`/`aff_valid` with a *virtual phase start* `virt`), and runs out of fuel
  only for small PD/correction fuels.
* `sel_spec`, `evLoop_spec`, `evCall_spec`: the same for a selection step, the loop and a call (Lemma 3.6: a call
  with more admissions in its fuel than its height `H` never runs out of fuel).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGFinite

variable {n : ℕ}

/-- The virtual phase start: one unit below `W` on `A`. -/
def virt (A : Finset (Fin n)) (W : Vec n) : Vec n := fun l => if l ∈ A then W l - 1 else W l

/-- **The call invariant** at a selection time. -/
structure CI (U Mt : Mat n) (c : Ctx n) (s : St n) : Prop where
  bi : BI c s.A s.W
  legal : Legal U Mt c.y s.W
  psd : UGStrategy.PSDon c.G s.A
  sorted : ∀ l ∈ s.A, c.p s.W l ≤ 0
  start : s.W ≠ 0 ∨ ∃ j, c.inS j ∧ 0 < c.p s.W j
  /-- (I3): residents have residence totals `≥ 1` and `p_i ≥ 1 − 2W_i` -/
  res : ∀ l ∈ s.A, 1 ≤ s.R l ∧ 1 ≤ c.p s.W l + 2 * s.R l
  /-- Lemma 3.3: unserved snapshot labels are positive outsiders in `S` -/
  snapI : ∀ j ∈ s.snap, j ∉ s.srv → j ∉ s.A ∧ c.inS j ∧ 0 < c.p s.W j

/-- Fuel conditions of an admission. -/
def AdmGood (F : EvFuel) (n : ℕ) : Prop :=
  6 * n < F.grow ∧ 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr ∧ n < F.prune

/-- Outcome predicate of a selection step from `s`. -/
def SOk (U Mt : Mat n) (c : Ctx n) (h₀ : Vec n) (F : EvFuel) (s : St n) : SR n → Prop
  | .next s' => CI U Mt c s' ∧ c.ht s'.W < c.ht s.W
  | .stop W ε => SQ U Mt c W ε ∧ QC c W ε
  | .rej => ¬ ∃ P, Valid U h₀ P
  | .oof => ¬ AdmGood F n

lemma fire_self (c : Ctx n) (W : Vec n) (i : Fin n) : c.fire W i i = W i + c.p W i := by
  simp [Ctx.fire, ev]

lemma ht_anti {c : Ctx n} (hc : CtxOK c) {W W' : Vec n} (h : ∀ l, W l ≤ W' l) : c.ht W' ≤ c.ht W := by
  unfold Ctx.ht
  have : c.h ⬝ᵥ W ≤ c.h ⬝ᵥ W' :=
    sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h l) (hc.hpos l).le
  linarith

/-- A nonnegative change supported on `S` lowers a pairing on `S` by at most twice its own change. -/
lemma p_lower {c : Ctx n} (hc : CtxOK c) {W W' : Vec n} (hΔ : ∀ m, W m ≤ W' m)
    (hS : ∀ m, W' m ≠ W m → c.inS m) {l : Fin n} (hl : c.inS l) : c.p W l - 2 * (W' l - W l) ≤ c.p W' l := by
  have key := p_add c W (W' - W) l
  rw [show W + (W' - W) = W' by abel] at key
  rw [key]
  have hs : ∑ m, (W' - W) m * c.G m l ≤ 2 * (W' l - W l) := by
    rw [← add_sum_erase _ _ (mem_univ l)]
    have : ∑ m ∈ univ.erase l, (W' - W) m * c.G m l ≤ 0 := sum_nonpos fun m hm => by
      by_cases hmW : W' m = W m
      · simp [hmW]
      · exact mul_nonpos_of_nonneg_of_nonpos (by have := hΔ m; simp; omega)
          (hc.obt m l (hS m hmW) hl (ne_of_mem_erase hm))
    simp only [Pi.sub_apply, hc.diag] at this ⊢
    linarith
  linarith

/-- A nonnegative change supported on `A ⊆ S` does not lower a pairing outside `A`. -/
lemma p_mono_out {c : Ctx n} (hc : CtxOK c) {W W' : Vec n} {A : Finset (Fin n)} (hΔ : ∀ m, W m ≤ W' m)
    (hloc : ∀ m, m ∉ A → W' m = W m) (hAS : ∀ m ∈ A, c.inS m) {l : Fin n} (hl : c.inS l) (hlA : l ∉ A) :
    c.p W l ≤ c.p W' l := by
  have key := p_add c W (W' - W) l
  rw [show W + (W' - W) = W' by abel] at key
  rw [key]
  have : ∑ m, (W' - W) m * c.G m l ≤ 0 := sum_nonpos fun m _ => by
    by_cases hm : m ∈ A
    · have hml : m ≠ l := fun e => hlA (e ▸ hm)
      exact mul_nonpos_of_nonneg_of_nonpos (by have := hΔ m; simp; omega) (hc.obt m l (hAS m hm) hl hml)
    · simp [hloc m hm]
  linarith

/-- **Lemma 3.3 (service choice).** If the unserved snapshot labels pair positively and lie in `S` (as `CI`
guarantees, `service_guard`), the entrant is an unserved snapshot label whenever one exists: the guard of
`entrant` is vacuous. -/
lemma entrant_service (c : Ctx n) (A snap srv : Finset (Fin n)) (W : Vec n)
    (hg : ∀ j ∈ snap, j ∉ srv → c.inS j ∧ 0 < c.p W j) (hex : ∃ j ∈ snap, j ∉ srv) :
    entrant c A snap srv W ∈ snap ∧ entrant c A snap srv W ∉ srv := by
  obtain ⟨j, hj, hjs⟩ := hex
  unfold entrant
  split
  · rename_i i hi
    have := List.find?_some hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1, this.1.1.2⟩
  · rename_i hn
    have := List.find?_eq_none.1 hn j (List.mem_finRange j)
    simp [hj, hjs, (hg j hj hjs).1, (hg j hj hjs).2] at this

/-- **The entrant** pairs positively and lies in `S` (when the call is not exhausted). -/
lemma entrant_spec (c : Ctx n) (A snap srv : Finset (Fin n)) (W : Vec n) (h : ¬ ∀ j, c.inS j → c.p W j ≤ 0) :
    c.inS (entrant c A snap srv W) ∧ 0 < c.p W (entrant c A snap srv W) := by
  unfold entrant
  split
  · rename_i j hj
    have := List.find?_some hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.2, this.2⟩
  · push Not at h
    obtain ⟨j, hjS, hjp⟩ := h
    have hne : toL (posSet c W) ≠ [] := by
      intro he
      have : j ∈ toL (posSet c W) := mem_toL.2 (by simp [posSet, hjS, hjp])
      rw [he] at this; simp at this
    rcases ha : (toL (posSet c W)).argmin (c.nbr A) with _ | m
    · exact absurd (List.argmin_eq_none.1 ha) hne
    · have hm := mem_toL.1 (List.argmin_mem (f := c.nbr A) (m := m) ha)
      simp only [posSet, mem_filter, mem_univ, true_and] at hm
      simpa using hm

/-- PHASE's elementary soundness along a checked positive play in any order (generalizes `Phase.pdSort_ok`). -/
lemma rp_ok {c : Ctx n} {F : Fuel} {P R : Vec n → Finset (Fin n) → Vec n → Prop} {Q : Vec n → ℤ → Prop}
    {Rj : Prop} (hE : ElemOK c F P R Q Rj) (W₀ : Vec n) {A C : Finset (Fin n)} (hCA : C ⊆ A)
    (hCS : ∀ l ∈ C, c.inS l) {W : Vec n} {o : PO n} (h : RP c C W o) :
    P W₀ A W → POk (P W₀) (R W₀) Q Rj A o := by
  induction h with
  | done _ => exact fun hP => hP
  | @step W l o hl hp hck _ ih =>
    intro hP
    have h := hE.fire W₀ A W l hP (hCS l hl) hp
    rw [insert_eq_of_mem (hCA hl), hck] at h
    exact ih h
  | @halt W l hl hp _ =>
    intro hP
    have h := hE.fire W₀ A W l hP (hCS l hl) hp
    rwa [insert_eq_of_mem (hCA hl)] at h
  | oof => exact fun _ => trivial

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hc : choosePair c.E c.h = some (x₀, c.y))
include hU hF hc

/-- The virtual phase start makes PHASE's validity invariant hold. -/
lemma vp_virt {A : Finset (Fin n)} {W : Vec n} (hB : BI c A W) (hL : Legal U Mt c.y W) :
    VP U Mt c (virt A W) A W := by
  have hcO := ctxOK_of_frame hU hF hc
  have hyS : ¬ c.inS c.y := fun h => inS_ne_y hcO h rfl
  have hyA : c.y ∉ A := fun h => hyS (hB.inS _ h)
  have hWy : W c.y = 0 := by by_contra h; exact hyS (hB.supp _ h)
  refine ⟨hL, hB.big, fun l => ?_, fun l hl => ?_, fun l hl => ?_, fun l => ?_, hB.inS, ?_, hcO.Hpos⟩
  · simp only [virt]; split_ifs <;> omega
  · simp only [virt, if_pos hl]; omega
  · simp only [virt] at hl; split_ifs at hl with h
    · exact h
    · exact absurd rfl hl
  · simp only [virt]; split_ifs with h
    · have := hB.fired l h; omega
    · exact hB.nonneg l
  · simp only [virt, if_neg hyA]; exact hWy

/-- The sort of the new component is sound (PHASE's elementary soundness). -/
lemma sortJ_sound (F : EvFuel) {A : Finset (Fin n)} {b W : Vec n} {j : Fin n} (hSP : SP U Mt c A W)
    (hG : GrowOK c A b) (hj : j ∈ A) :
    POk (SP U Mt c) (fun _ => SP U Mt c ∅) (SQ U Mt c) True A
      (sortJ c F (Phase.comp c.G A j) b W) := by
  have hE := elemOK_sound hU hF hc F.ph
  unfold sortJ
  split_ifs with haff
  · exact hE.aff W A b W j hSP hG hj haff
  · have hCA := Phase.comp_subset c.G A hj
    have hCS : ∀ l ∈ Phase.comp c.G A j, c.inS l := fun l hl => hG.inS l (hCA hl)
    unfold pdEvR
    rcases hcl : c.corrLoop (Phase.comp c.G A j) F.pd W with _ | W'
    · trivial
    · simp only
      split
      · rename_i h
        exact ⟨corrLoop_legal hU hF hc hCS F.pd W W' hSP.1 hcl, (hcheck_cont h).1⟩
      · exact rp_ok hE W hCA hCS (F.rep.ok.play c _ F.pd W) hSP

/-- The sort of the new component never rejects on a valid input. -/
lemma sortJ_valid {P : Mat n} (hV : Valid U h₀ P) (F : EvFuel) {A : Finset (Fin n)} {b W W₀ : Vec n}
    {j : Fin n} (hVP : VP U Mt c W₀ A W) (hG : GrowOK c A b) (hj : j ∈ A) :
    sortJ c F (Phase.comp c.G A j) b W ≠ .rej := by
  unfold sortJ
  split_ifs with haff
  · intro hr
    have := aff_valid hU hV hF hc hG hj haff hVP F.corr
    rw [hr] at this; exact this
  · have hCA := Phase.comp_subset c.G A hj
    have hCS : ∀ l ∈ Phase.comp c.G A j, c.inS l := fun l hl => hG.inS l (hCA hl)
    unfold pdEvR
    rcases hcl : c.corrLoop (Phase.comp c.G A j) F.pd W with _ | W'
    · simp
    · simp only
      split
      · simp
      · intro hr
        have := rp_ok (elemOK_valid hU hV hF hc F.ph) W₀ hCA hCS (F.rep.ok.play c _ F.pd W) hVP
        rw [hr] at this; exact this

/-- **An admission** (steps 4–5): firing of the entrant `x`, then the sort of its new component. -/
lemma adm_e (F : EvFuel) {A : Finset (Fin n)} {W b : Vec n} {x : Fin n} (hB : BI c A W)
    (hL : Legal U Mt c.y W) (hsrt : ∀ l ∈ A, c.p W l ≤ 0) (hx : c.inS x) (hpx : 0 < c.p W x)
    (hgi : GI c (insert x A) b) :
    EOk (fun W' => BI c (insert x A) W' ∧ Legal U Mt c.y W' ∧ (∀ l ∈ insert x A, c.p W' l ≤ 0) ∧
        (∀ l, W l ≤ W' l) ∧ (∀ l, l ∉ insert x A → W' l = W l) ∧ c.p W x ≤ W' x - W x ∧
        c.ht W' < c.ht W)
      (fun W' ε => QC c W' ε ∧ SQ U Mt c W' ε) (4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr)
      (¬ ∃ P, Valid U h₀ P)
      ((c.chk (c.fire W x)).bind (sortJ c F (Phase.comp c.G (insert x A) x) b)) := by
  have hcO := ctxOK_of_frame hU hF hc
  have hxA' : x ∈ insert x A := mem_insert_self _ _
  have hJA : Phase.comp c.G (insert x A) x ⊆ insert x A := Phase.comp_subset _ _ hxA'
  have hxJ : x ∈ Phase.comp c.G (insert x A) x := Phase.self_mem_comp _ _ x
  have hA'S : ∀ l ∈ insert x A, c.inS l := fun l hl => by
    rcases mem_insert.1 hl with h | h
    · rw [h]; exact hx
    · exact hB.inS l h
  have hX0 : ∀ l, 0 ≤ c.fire W x l := fun l => le_trans (hB.nonneg l) (fire_ge W hpx l)
  have hXS : ∀ l, c.fire W x l ≠ 0 → c.inS l := fun l hl => by
    by_cases hlx : l = x
    · rw [hlx]; exact hx
    · rw [fire_off W x l hlx] at hl; exact hB.supp l hl
  have h1 := (chk_e hX0 hXS (4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr)).comb
    (chk_sound (legal_fire hU hF hL hx) (insert x A)) (V := ∃ P, Valid U h₀ P) (fun ⟨P, hV⟩ hr => by
      have := fire_valid hU hV hF hc (vp_virt hU hF hc hB hL) hx hpx
      rw [hr] at this; exact this)
  refine h1.bind fun W₁ ⟨⟨e, hbig₁⟩, hSP₁⟩ => ?_
  subst e
  have hB₁ : BI c (insert x A) (c.fire W x) := by
    refine ⟨hbig₁, hX0, hXS, hA'S, fun l hl => ?_⟩
    by_cases hlx : l = x
    · rw [hlx, fire_self]; have := hB.nonneg x; omega
    · exact le_trans (hB.fired l ((mem_insert.1 hl).resolve_left hlx)) (fire_ge W hpx l)
  have h2 := (sortJ_e hU hF hc F hB₁ hgi hxA').comb (sortJ_sound hU hF hc F hSP₁ hgi.ok hxA')
    (V := ∃ P, Valid U h₀ P) (fun ⟨P, hV⟩ => sortJ_valid hU hF hc hV F (vp_virt hU hF hc hB₁ hSP₁.1) hgi.ok hxA')
  refine h2.mono (fun W' ⟨⟨b1, b2, b3, b4⟩, hSP'⟩ => ?_) (fun _ _ h => h) id id
  have hloc : ∀ m, m ∉ Phase.comp c.G (insert x A) x → W' m = W m := fun m hm => by
    rw [b3 m hm, fire_off W x m (fun e => hm (e ▸ hxJ))]
  refine ⟨⟨b1, fun l => le_trans (hX0 l) (b2 l), fun l hl => ?_, hA'S,
    fun l hl => le_trans (hB₁.fired l hl) (b2 l)⟩, hSP'.1, fun l hl => ?_,
    fun l => le_trans (fire_ge W hpx l) (b2 l), fun l hl => hloc l (fun hJ => hl (hJA hJ)), ?_, ?_⟩
  · by_cases h : W' l = c.fire W x l
    · exact hXS l (h ▸ hl)
    · exact hA'S l (hJA (by by_contra hlJ; exact h (b3 l hlJ)))
  · by_cases hlJ : l ∈ Phase.comp c.G (insert x A) x
    · exact b4 l hlJ
    · rw [p_local hloc hl hlJ]
      exact hsrt l ((mem_insert.1 hl).resolve_left (fun e => hlJ (e ▸ hxJ)))
  · have := b2 x; rw [fire_self] at this; omega
  · have h3 := ht_anti hcO b2
    have h4 := ht_fire c W x
    have := hcO.hpos x
    have : 0 < c.p W x * c.h x := mul_pos hpx this
    linarith

/-- **One admission** keeps the call invariant. -/
lemma admit_spec (F : EvFuel) {s : St n} (hI : CI U Mt c s) (snap srv : Finset (Fin n)) {x : Fin n}
    (hsnap : ∀ j ∈ snap, j ∉ srv → j ∉ s.A ∧ c.inS j ∧ 0 < c.p s.W j)
    (hx : c.inS x) (hpx : 0 < c.p s.W x) : SOk U Mt c h₀ F s (admitStep c F s snap srv x) := by
  have hcO := ctxOK_of_frame hU hF hc
  unfold admitStep
  rcases hp : prune c F x F.prune s.A with ⟨A, b, evs⟩ | _
  · simp only
    obtain ⟨hAs, hgi⟩ := prune_ok hcO F hx F.prune s.A hI.bi.inS A b evs hp
    have hB : BI c A s.W := ⟨hI.bi.big, hI.bi.nonneg, hI.bi.supp, fun l hl => hI.bi.inS l (hAs hl),
      fun l hl => hI.bi.fired l (hAs hl)⟩
    have h := adm_e hU hF hc F hB hI.legal (fun l hl => hI.sorted l (hAs hl)) hx hpx hgi
    revert h
    rcases (c.chk (c.fire s.W x)).bind (sortJ c F (Phase.comp c.G (insert x A) x) b) with
      W' | ⟨W', ε⟩ | ⟨W', A''⟩ | _ | _ <;> intro h
    · obtain ⟨hB', hL', hsrt', hmono, hloc', hpxW, hlt⟩ := h
      have hA'S : ∀ l ∈ insert x A, c.inS l := hB'.inS
      have hsuppΔ : ∀ m, W' m ≠ s.W m → c.inS m := fun m hm =>
        hA'S m (by by_contra h; exact hm (hloc' m h))
      refine ⟨⟨hB', hL', psd_of_GI hcO hgi, hsrt', Or.inl fun h0 => ?_, fun l hl => ?_, fun j hj hjs => ?_⟩, hlt⟩
      · have := hB'.fired x (mem_insert_self _ _)
        have h0' : W' = 0 := h0
        rw [h0'] at this; simp at this
      · have hl' : l ∈ insert x A := hl
        show 1 ≤ newR (insert x A) x s.R s.W W' l ∧ 1 ≤ c.p W' l + 2 * newR (insert x A) x s.R s.W W' l
        have hpl := p_lower hcO hmono hsuppΔ (hA'S l hl')
        simp only [newR, if_pos hl']
        by_cases hlx : l = x
        · rw [if_pos hlx]; rw [hlx] at hpl ⊢; constructor <;> omega
        · rw [if_neg hlx]
          obtain ⟨r1, r2⟩ := hI.res l (hAs ((mem_insert.1 hl').resolve_left hlx))
          have := hmono l
          constructor <;> omega
      · have hj' : j ∈ snap := hj
        have hjs' : j ∉ insert x srv := hjs
        have hjx : j ≠ x := fun e => hjs' (e ▸ mem_insert_self _ _)
        obtain ⟨h1, h2, h3⟩ := hsnap j hj' (fun h => hjs' (mem_insert_of_mem h))
        have hjA' : j ∉ insert x A := fun h => (mem_insert.1 h).elim hjx (fun h' => h1 (hAs h'))
        exact ⟨hjA', h2, lt_of_lt_of_le h3 (p_mono_out hcO hmono hloc' hA'S h2 hjA')⟩
    · exact ⟨h.2, h.1⟩
    · exact h.elim
    · exact h
    · exact fun hg => h ⟨hg.2.1, hg.2.2.1⟩
  · intro hg
    refine (prune_spec hcO hg.1 hx F.prune s.A hI.bi.inS hI.psd).2 ?_ hp
    exact lt_of_le_of_lt ((card_le_univ _).trans (by simp)) hg.2.2.2

omit hU hF hc in
/-- **Lemma 3.3 (snapshot service)** at a selection time: the unserved labels of the (possibly new) snapshot are
positive outsiders in `S`. -/
lemma service_guard {s : St n} (hI : CI U Mt c s) :
    ∀ j ∈ (if s.k % n = 0 then posSet c s.W else s.snap), j ∉ (if s.k % n = 0 then ∅ else s.srv) →
      j ∉ s.A ∧ c.inS j ∧ 0 < c.p s.W j := by
  intro j hj hjs
  by_cases hk : s.k % n = 0
  · rw [if_pos hk] at hj
    simp only [posSet, mem_filter, mem_univ, true_and] at hj
    exact ⟨fun hjA => by have := hI.sorted j hjA; omega, hj.1, hj.2⟩
  · rw [if_neg hk] at hj hjs
    exact hI.snapI j hj hjs

/-- **One selection step** keeps the call invariant (or ends the call with `SQ`, `QC`). -/
lemma sel_spec (F : EvFuel) {s : St n} (hI : CI U Mt c s) : SOk U Mt c h₀ F s (sel c F s) := by
  have hcO := ctxOK_of_frame hU hF hc
  unfold sel
  by_cases hex : ∀ j, c.inS j → c.p s.W j ≤ 0
  · rw [if_pos hex]
    have hbig := hI.bi.big
    have hH := hcO.Hpos
    refine ⟨⟨hI.legal, Or.inl rfl, by simp only [one_mul]; omega⟩, hI.bi.nonneg, hI.bi.supp,
      Or.inr (Or.inr ⟨rfl, hbig, ?_, hex⟩)⟩
    have hW : s.W ≠ 0 := by
      rcases hI.start with h | ⟨j, hj, hjp⟩
      · exact h
      · exact absurd (hex j hj) (by omega)
    obtain ⟨l, hl⟩ : ∃ l, s.W l ≠ 0 := by
      by_contra h; push Not at h; exact hW (funext h)
    have h1 : 1 ≤ s.W l := by have := hI.bi.nonneg l; omega
    unfold Ctx.ht Ctx.H
    have : s.W l * c.h l ≤ c.h ⬝ᵥ s.W := by
      simp only [dotProduct]
      have := single_le_sum (f := fun m => c.h m * s.W m)
        (fun m _ => mul_nonneg (hcO.hpos m).le (hI.bi.nonneg m)) (mem_univ l)
      simp only at this; linarith
    have := hcO.hpos l
    nlinarith
  · rw [if_neg hex]
    refine admit_spec hU hF hc F hI _ _ (service_guard hI) (entrant_spec _ _ _ _ _ hex).1
      (entrant_spec _ _ _ _ _ hex).2

/-- **The selection loop.** -/
lemma evLoop_spec (F : EvFuel) : ∀ (k : ℕ) (s : St n), CI U Mt c s →
    (∀ W ε, evLoop c F k s = .ok W ε → SQ U Mt c W ε ∧ QC c W ε) ∧
    (evLoop c F k s = .rej → ¬ ∃ P, Valid U h₀ P) ∧
    (AdmGood F n → c.ht s.W < k → evLoop c F k s ≠ .oof)
  | 0, s, hI => by
    refine ⟨by simp [evLoop], by simp [evLoop], fun _ hk => ?_⟩
    have := hI.bi.big; have := (ctxOK_of_frame hU hF hc).Hpos
    omega
  | k + 1, s, hI => by
    have hs := sel_spec hU hF hc F hI
    simp only [evLoop]
    rcases hsel : sel c F s with s' | ⟨W, ε⟩ | _ | _ <;> rw [hsel] at hs
    · obtain ⟨i1, i2, i3⟩ := evLoop_spec F k s' hs.1
      exact ⟨i1, i2, fun hg hk => i3 hg (by have := hs.2; omega)⟩
    · refine ⟨fun W' ε' h => ?_, by simp, by simp⟩
      simp only [Ctx.CO.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hs
    · exact ⟨by simp, fun _ => hs, by simp⟩
    · exact ⟨by simp, by simp, fun hg _ _ => hs hg⟩

/-- The initial call state satisfies the invariant. -/
lemma ci_init (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j) : CI U Mt c St.init := by
  have hcO := ctxOK_of_frame hU hF hc
  have hH := hcO.Hpos
  refine ⟨⟨?_, fun _ => le_rfl, fun l hl => absurd rfl hl, by simp [St.init], by simp [St.init]⟩,
    legal_zero _ _ _, fun v hv => ?_, by simp [St.init], Or.inr hcall, by simp [St.init], by simp [St.init]⟩
  · show 31 * c.H < 32 * c.ht 0
    have : c.ht 0 = c.H := by simp [Ctx.ht, Ctx.H]
    rw [this]; omega
  · have hv0 : v = 0 := funext fun l => hv l (by simp [St.init])
    subst hv0; simp [Q]

/-- **A call of LEVICT**: an `ok` result satisfies PHASE's end predicates `SQ` (soundness) and `QC` (end of a
call), a rejection happens only on invalid inputs, and with `F.adm > H` and the admission fuels no `oof`. -/
lemma evCall_spec (F : EvFuel) (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j) :
    (∀ W ε, evCall c F = .ok W ε → SQ U Mt c W ε ∧ QC c W ε) ∧
    (evCall c F = .rej → ¬ ∃ P, Valid U h₀ P) ∧
    (AdmGood F n → c.H < F.adm → evCall c F ≠ .oof) := by
  obtain ⟨i1, i2, i3⟩ := evLoop_spec hU hF hc F F.adm St.init (ci_init hU hF hc hcall)
  refine ⟨i1, i2, fun hg hk => i3 hg ?_⟩
  simpa [St.init, Ctx.ht, Ctx.H] using hk

end Frame

end QuiverMutation.SimpleDesc.Evict

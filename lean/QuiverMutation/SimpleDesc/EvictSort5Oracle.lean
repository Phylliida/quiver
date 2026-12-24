import QuiverMutation.SimpleDesc.EvictSort5Local

/-!
# LEVICT step 5: the costed oracle `sortBlockC` (`LEVICT-PROOF.md` §6, §8.1 "step 5", Lemma 2.3)

`sortBlockC c F C b W Cl nb pv hY` evaluates step 5 of LEVICT **before its height check** (`bulkJ`) from the data
maintained by the caller (block list `Cl`, neighbour lists `nb`, pairings `pv`, signed height `hY`):
* affine/PD test through the neighbour lists, the sign test and the level (`O(m)`);
* PD component: identification with `A_m` or `D_m` by a walk and the check, the coordinate total (run merge or
  merge sort); otherwise (bounded types `E₆, E₇, E₈`, or no identification) the local positive play `corrL`;
* affine component at positive level: identification with `Ã_{m−1}` or `D̃_{m−1}`, the coordinate total (merge
  sort); otherwise (`Ẽ₆, Ẽ₇, Ẽ₈`, `Ã₁`, or no identification) PHASE's rounded fold evaluated locally (`foldTLC`,
  corrections `corrL`); affine at level `≤ 0`: the reflection fallback (`reflWL`); nonpositive: nothing.
The output is `some (W + t)` with `t` supported on the block (a lazy update).

**`sortBlockC_val`**: under the conditions of a LEVICT run (those of `Evict.sortJ_e`) and correct block data, the
value is `bulkJ c F C b W`; with `sortJ_eq_bulk` this is the step-5 function `sortJ` of `descendEv`.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

/-! ### Trying the models -/

/-- PD block: try `A_m`, then `D_m` (each: the walk, `6m + 6`, then `tryModelC`). -/
def pdModelsC (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Cl : List (Fin n)) (d₀ : Fin n)
    (pv : Vec n) : Costed (Option (Vec n)) := do
  tick (6 * Cl.length + 6)
  let r ← tryModelC c C nb (gramZ (aZ Cl.length)) (mnbA Cl.length) (fun i => i.val) (unFin Cl.length)
    (walkA Cl nb d₀) d₀ (fun _ => True) (totAC Cl.length) pv
  match r with
  | some t => pure (some t)
  | none => do
    tick (6 * Cl.length + 6)
    tryModelC c C nb (gramZ (dZ (Cl.length - 2))) (mnbD (Cl.length - 2)) (fun i => i.val)
      (unFin (Cl.length - 2 + 2)) (walkD Cl nb d₀) d₀ (fun _ => 1 ≤ Cl.length - 2) (totDC (Cl.length - 2)) pv

/-- Affine block at positive level: try `Ã_{m−1}`, then `D̃_{m−1}` (marks checked against the model). -/
def affModelsC (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Cl : List (Fin n)) (d₀ : Fin n)
    (b pv : Vec n) : Costed (Option (Vec n)) := do
  tick (6 * Cl.length + 6)
  let r ← tryModelC c C nb (gramZ (atZ (Cl.length - 1))) (mnbAt (Cl.length - 1)) idxO (unO (Cl.length - 1))
    (walkAt Cl nb d₀) d₀ (fun π => 1 ≤ Cl.length - 1 ∧ ∀ i, b (π i) = dAt (Cl.length - 1) i)
    (totAtC (Cl.length - 1)) pv
  match r with
  | some t => pure (some t)
  | none => do
    tick (6 * Cl.length + 6)
    tryModelC c C nb (gramZ (dtZ (Cl.length - 3))) (mnbDt (Cl.length - 3)) idxO (unO (Cl.length - 3 + 2))
      (walkDt Cl nb d₀) d₀ (fun π => 1 ≤ Cl.length - 3 ∧ ∀ i, b (π i) = dDt (Cl.length - 3) i)
      (totDtC (Cl.length - 3)) pv

section Lemmas

variable {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} {Cl : List (Fin n)} {d₀ : Fin n}
  {W pv : Vec n}

lemma pdModelsC_some (hnb : NbOK c C nb) (hpv : ∀ j ∈ C, pv j = c.p W j) {t : Vec n}
    (h : (pdModelsC c C nb Cl d₀ pv).val = some t) :
    ∃ t' : C → ℤ, t = extC C t' ∧ EndTot (GJ c C) (qW c C W) t' := by
  unfold pdModelsC at h
  simp only [val_bind, val_tick] at h
  rcases hr : (tryModelC c C nb (gramZ (aZ Cl.length)) (mnbA Cl.length) (fun i => i.val) (unFin Cl.length)
    (walkA Cl nb d₀) d₀ (fun _ => True) (totAC Cl.length) pv).val with _ | t₁
  · rw [hr] at h
    simp only [val_bind, val_tick] at h
    refine tryModelC_some (tot := fun p => (totDC (Cl.length - 2) p).val) hnb (mnbD_ok _) hpv (fun _ => rfl)
      (fun π pos _ hok => ?_) h
    beta_reduce; rw [totDC_val]; exact specD _ hok _
  · rw [hr] at h
    simp only [val_pure, Option.some.injEq] at h
    subst h
    refine tryModelC_some (tot := fun p => (totAC Cl.length p).val) hnb (mnbA_ok _) hpv (fun _ => rfl)
      (fun π pos _ _ => ?_) hr
    beta_reduce; rw [totAC_val]; exact specA _ _

lemma affModelsC_some (hnb : NbOK c C nb) (hpv : ∀ j ∈ C, pv j = c.p W j) {b : Vec n}
    (hL : 0 < c.lev C (Ctx.marks C b) W) {t : Vec n} (h : (affModelsC c C nb Cl d₀ b pv).val = some t) :
    ∃ t' : C → ℤ, t = extC C t' ∧ EndTot (GJ c C) (qW c C W) t' := by
  unfold affModelsC at h
  simp only [val_bind, val_tick] at h
  rcases hr : (tryModelC c C nb (gramZ (atZ (Cl.length - 1))) (mnbAt (Cl.length - 1)) idxO
    (unO (Cl.length - 1)) (walkAt Cl nb d₀) d₀
    (fun π => 1 ≤ Cl.length - 1 ∧ ∀ i, b (π i) = dAt (Cl.length - 1) i) (totAtC (Cl.length - 1)) pv).val
    with _ | t₁
  · rw [hr] at h
    simp only [val_bind, val_tick] at h
    refine tryModelC_some (tot := fun p => (totDtC (Cl.length - 3) p).val) hnb (mnbDt_ok _) hpv (fun _ => rfl)
      (fun π pos hv hok => ?_) h
    beta_reduce; rw [totDtC_val]; exact specDt hnb hok.1 hL π pos hv hok.2
  · rw [hr] at h
    simp only [val_pure, Option.some.injEq] at h
    subst h
    refine tryModelC_some (tot := fun p => (totAtC (Cl.length - 1) p).val) hnb (mnbAt_ok _) hpv
      (fun _ => rfl) (fun π pos hv hok => ?_) hr
    have hlev := lev_of_vchk hnb (mnbAt_ok _) hv hok.2 W
    beta_reduce; rw [totAtC_val]
    · exact specAt hnb hok.1 hL π pos hv hok.2
    · simp only [levAt, Affine.evG, dAt, one_smul] at hlev ⊢
      intro h0
      have h1 : (∑ x, c.p W (π x) : ℤ) = 0 := by
        have : ((∑ x, c.p W (π x) : ℤ) : ℚ) = 0 := by push_cast; linarith
        exact_mod_cast this
      rw [h1] at hlev; omega

end Lemmas

/-! ### The oracle -/

/-- **The step-5 oracle** (value before the height check; see the module docstring). Steps: the affine test
through the neighbour lists (`3m + 2Σdeg + 3`), the sign test (`m + 1`), the level (`2m + 1`); the models; the
fallbacks (local fold: `foldTLC`, the update `W + t` and the pairings `addP` (`4m + 2Σdeg + 4`), `corrL`). -/
def sortBlockC (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) : Costed (Option (Vec n)) := do
  tick (3 * Cl.length + 2 * (Cl.map fun l => (nb l).length).sum + 3)
  match Cl with
  | [] => pure none
  | d₀ :: rest =>
    if (d₀ :: rest).all (fun l => decide (gbL c nb b l = 0)) then do
      tick (Cl.length + 1)
      if (d₀ :: rest).all (fun l => decide (pv l ≤ 0)) then pure (some W)
      else do
        tick (2 * Cl.length + 1)
        if 0 < -(((d₀ :: rest).map fun l => Ctx.marks C b l * pv l).sum) then do
          let r ← affModelsC c C nb (d₀ :: rest) d₀ b pv
          match r with
          | some t => pure (some (W + t))
          | none => do
            let t ← foldTLC c (d₀ :: rest) (Ctx.marks C b) pv
            tick (4 * Cl.length + 2 * (Cl.map fun l => (nb l).length).sum + 4)
            corrL c (d₀ :: rest) nb (min F.corr (96 * (rest.length + 1) ^ 2 + 1)) (W + t) (addP c nb pv t)
        else do
          tick (7 * Cl.length + 10)
          pure (some (reflWL c (d₀ :: rest) (Ctx.marks C b) W pv hY))
    else do
      let r ← pdModelsC c C nb (d₀ :: rest) d₀ pv
      match r with
      | some t => pure (some (W + t))
      | none => corrL c (d₀ :: rest) nb (min F.pd (4 * (rest.length + 1) ^ 2 + 1)) W pv

/-! ### The value theorem -/

lemma foldT_supp (c : Ctx n) {C : Finset (Fin n)} {d : Vec n} (hd : ∀ x, x ∉ C → d x = 0) (W : Vec n) :
    ∀ x, x ∉ C → c.foldT C d W x = 0 := by
  intro x hx
  unfold Ctx.foldT Ctx.fvec
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd x hx, mul_zero, add_zero]
  rw [find_none _ (fun h => hx (mem_delList.1 h).1)]
  simp

lemma marks_supp (C : Finset (Fin n)) (b : Vec n) : ∀ x, x ∉ C → Ctx.marks C b x = 0 := fun x hx => by
  simp [Ctx.marks, hx]

section Val

variable {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}
  {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n}
  (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **The step-5 oracle computes `bulkJ`** (hence `sortJ`, by `sortJ_eq_bulk`) under the conditions of a LEVICT
run (`Evict.sortJ_e`: frame invariant, growth invariant, `j ∈ A`, fuels) and correct block data. -/
theorem sortBlockC_val (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv) {hY : ℤ} (hhY : hY = c.ht W)
    {F : EvFuel} (hF : 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr) :
    (sortBlockC c F (Phase.comp c.G A j) b W Cl nb pv hY).val = bulkJ c F (Phase.comp c.G A j) b W := by
  have hc := ctxOK_of_frame hU hFr hcp
  set C := Phase.comp c.G A j with hCdef
  have hnb : NbOK c C nb := ⟨hB.nbr, hB.nbNodup⟩
  have hCl := hB.mem
  have hpv := hB.pv
  have hjC : j ∈ C := Phase.self_mem_comp c.G A j
  have hCn : C.card ≤ n := (card_le_univ _).trans (by simp)
  have hCn2 : C.card ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hCn 2
  have hlen : Cl.length = C.card := by
    rw [← List.toFinset_card_of_nodup hB.nodup]; congr 1; ext l; rw [List.mem_toFinset, hCl]
  rcases hCl0 : Cl with _ | ⟨d₀, rest⟩
  · exact absurd ((hCl j).2 hjC) (by rw [hCl0]; simp)
  rw [hCl0] at hCl hlen
  have hnd : (d₀ :: rest).Nodup := hCl0 ▸ hB.nodup
  have hm : rest.length + 1 = C.card := by simpa using hlen
  -- the three local tests
  have t1 : ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = decide (∀ l ∈ C, gb c.G b l = 0) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
    simp only [decide_eq_true_eq]
    constructor
    · intro h l hl; rw [← gbL_eq hnb hgi.ok.zero hl]; exact h l ((hCl l).2 hl)
    · intro h l hl; rw [gbL_eq hnb hgi.ok.zero ((hCl l).1 hl)]; exact h l ((hCl l).1 hl)
  have t2 : ((d₀ :: rest).all fun l => decide (pv l ≤ 0)) = decide (∀ l ∈ C, c.p W l ≤ 0) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
    simp only [decide_eq_true_eq]
    constructor
    · intro h l hl; rw [← hpv l hl]; exact h l ((hCl l).2 hl)
    · intro h l hl; rw [hpv l ((hCl l).1 hl)]; exact h l ((hCl l).1 hl)
  have t3 := levL_eq hnd hCl hpv (Ctx.marks C b)
  have hk1 : 4 * C.card ^ 2 < F.pd := by omega
  have hk2 : 4 * C.card ^ 2 < min F.pd (4 * (rest.length + 1) ^ 2 + 1) := lt_min hk1 (by rw [hm]; omega)
  have hk3 : 96 * C.card ^ 2 < F.corr := by omega
  have hk4 : 96 * C.card ^ 2 < min F.corr (96 * (rest.length + 1) ^ 2 + 1) := lt_min hk3 (by rw [hm]; omega)
  unfold sortBlockC bulkJ
  simp only [val_bind, val_tick]
  rw [t1]
  by_cases haff : ∀ l ∈ C, gb c.G b l = 0
  · rw [if_pos (decide_eq_true haff), if_pos haff]
    simp only [val_bind, val_tick]
    rw [t2]
    by_cases h0 : ∀ l ∈ C, c.p W l ≤ 0
    · rw [if_pos (decide_eq_true h0), if_pos h0]; rfl
    · rw [if_neg (fun h => h0 (of_decide_eq_true h)), if_neg h0]
      simp only [val_bind, val_tick]
      rw [t3]
      by_cases hL : 0 < c.lev C (Ctx.marks C b) W
      · rw [if_pos hL, if_pos hL]
        simp only [val_bind]
        -- the fold: a sorted total exists (from the run with PHASE's fuel)
        have hAB : AffB (gcmOn c.G A) C (Ctx.marks C b) :=
          affine_marks c.gsym hc.diag (hc.obtA hgi.ok.inS) hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj haff
        have hAD := affData_of_affB hc (Phase.comp_subset _ _ hj) hgi.ok.inS hAB
        obtain ⟨hfin, hcard⟩ := fold_corr_bound_card hc hgi hj haff hL
        have hne := corrLoop_ne_none hAD F.corr _ hfin (lt_of_le_of_lt hcard hk3)
        obtain ⟨W₁, hW₁⟩ := Option.ne_none_iff_exists'.1 hne
        obtain ⟨hend, -⟩ := fold_endTot hU hFr hcp hgi.ok hj haff hL hW₁
        rcases hr : (affModelsC c C nb (d₀ :: rest) d₀ b pv).val with _ | t
        · simp only [val_bind, val_tick]
          rw [foldTLC_val hnd hCl hpv]
          rw [corrL_val hCl hnb _ _ _ (addP_correct hnb hpv (foldT_supp c (marks_supp C b) W))]
          rw [corrLoop_fold_some hU hFr hcp hgi hj haff hL (k := F.corr) hk3 hend]
          exact corrLoop_fold_some hU hFr hcp hgi hj haff hL hk4 hend
        · simp only [val_pure]
          obtain ⟨t', rfl, ht'⟩ := affModelsC_some hnb hpv hL hr
          rw [corrLoop_fold_some hU hFr hcp hgi hj haff hL (k := F.corr) hk3 ht']
      · rw [if_neg hL, if_neg hL]
        simp only [val_bind, val_tick, val_pure]
        rw [reflWL_eq hnd hCl hpv hhY (marks_supp C b) h0]
  · rw [if_neg (fun h => haff (of_decide_eq_true h)), if_neg haff]
    simp only [val_bind]
    have hCA : C ⊆ A := Phase.comp_subset _ _ hj
    have hgcm := hc.gcmJ fun l hl => hgi.ok.inS l (hCA hl)
    have hpd := pd_of_GI hc hgi hj haff
    obtain ⟨w, hw⟩ := pd_sort_exists hgcm hpd _ (qW c C W) rfl
    have hend : EndTot (GJ c C) (qW c C W) (Affine.regG (GJ c C) (qW c C W) w) := ⟨w, hw, rfl⟩
    rcases hr : (pdModelsC c C nb (d₀ :: rest) d₀ pv).val with _ | t
    · simp only
      rw [corrL_val hCl hnb _ _ _ hpv, corrLoop_pd_some hc hgi hj haff (k := F.pd) hk1 hend]
      exact corrLoop_pd_some hc hgi hj haff hk2 hend
    · simp only [val_pure]
      obtain ⟨t', rfl, ht'⟩ := pdModelsC_some hnb hpv hr
      rw [corrLoop_pd_some hc hgi hj haff (k := F.pd) hk1 ht']

end Val

end QuiverMutation.SimpleDesc.EvictSort5

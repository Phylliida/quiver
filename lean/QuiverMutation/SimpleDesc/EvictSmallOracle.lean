import QuiverMutation.SimpleDesc.EvictSmallNorm
import QuiverMutation.SimpleDesc.EvictSort5IdFinal

/-!
# LEVICT step 5: the refined oracle `sortBlockC2` (`LEVICT-PROOF.md` §8.1 "step 5", Lemma 8.1)

`sortBlockC2` is LEVICT4c's oracle `sortBlockC` with two changes:
* the block list is first reordered so that PHASE's mark-1 node `o = node1 C d` comes first (`reorderL`, `O(m)`);
  then the walks of the affine models start at `o`, i.e. the model's affine node is `o`, and the coordinates `λ`
  of the identified model satisfy `‖λ‖² = cnorm` (`EvictSmallNorm.lean`);
* the affine model totals use `totAtC2`, `totDtC2` (bucket merge of Lemma 8.1 when the small-fold test passes).

**`sortBlockC2_val`**: same hypotheses and value as `sortBlockC_val` (the value of `step 5` before the height
check, `bulkJ`).
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### Reordering the block list -/

/-- Move the least label of mark `1` to the front (`2m` steps). -/
def reorderL (C : Finset (Fin n)) (b : Vec n) (Cl : List (Fin n)) : List (Fin n) :=
  match leastPos (fun l => Ctx.marks C b l = 1) Cl with
  | none => Cl
  | some o => o :: Cl.erase o

lemma reorderL_perm (C : Finset (Fin n)) (b : Vec n) (Cl : List (Fin n)) : (reorderL C b Cl).Perm Cl := by
  unfold reorderL
  rcases h : leastPos (fun l => Ctx.marks C b l = 1) Cl with _ | o
  · rfl
  · exact (List.perm_cons_erase (leastPos_some _ Cl o h).1).symm

lemma reorderL_length (C : Finset (Fin n)) (b : Vec n) (Cl : List (Fin n)) :
    (reorderL C b Cl).length = Cl.length := (reorderL_perm C b Cl).length_eq

lemma reorderL_blk {c : Ctx n} {C : Finset (Fin n)} {W : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
    {pv : Vec n} (hB : BlkOK c C W Cl nb pv) (b : Vec n) : BlkOK c C W (reorderL C b Cl) nb pv :=
  ⟨(reorderL_perm C b Cl).nodup_iff.2 hB.nodup, fun l => ((reorderL_perm C b Cl).mem_iff).trans (hB.mem l),
    hB.nbr, hB.nbNodup, hB.pv⟩

lemma reorderL_eq {C : Finset (Fin n)} {b : Vec n} {Cl : List (Fin n)} {o : Fin n}
    (h : leastPos (fun l => Ctx.marks C b l = 1) Cl = some o) : reorderL C b Cl = o :: Cl.erase o := by
  unfold reorderL; rw [h]

/-! ### The affine models with the refined totals -/

/-- `affModelsC` with the refined totals `totAtC2`, `totDtC2`. -/
def affModelsC2 (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Cl : List (Fin n)) (d₀ : Fin n)
    (b pv : Vec n) : Costed (Option (Vec n)) := do
  tick (6 * Cl.length + 6)
  let r ← tryModelC c C nb (gramZ (atZ (Cl.length - 1))) (mnbAt (Cl.length - 1)) idxO (unO (Cl.length - 1))
    (walkAt Cl nb d₀) d₀ (fun π => 1 ≤ Cl.length - 1 ∧ ∀ i, b (π i) = dAt (Cl.length - 1) i)
    (totAtC2 (Cl.length - 1)) pv
  match r with
  | some t => pure (some t)
  | none => do
    tick (6 * Cl.length + 6)
    tryModelC c C nb (gramZ (dtZ (Cl.length - 3))) (mnbDt (Cl.length - 3)) idxO (unO (Cl.length - 3 + 2))
      (walkDt Cl nb d₀) d₀ (fun π => 1 ≤ Cl.length - 3 ∧ ∀ i, b (π i) = dDt (Cl.length - 3) i)
      (totDtC2 (Cl.length - 3)) pv

lemma tryModelC_val_congr {J : Type} [Fintype J] [DecidableEq J] (c : Ctx n) (C : Finset (Fin n))
    (nb : Fin n → List (Fin n)) (Gm : Matrix J J ℤ) (mnb : J → List J) (idx : J → ℕ) (unidx : ℕ → Option J)
    (L : List (Fin n)) (d₀ : Fin n) (ok : (J → Fin n) → Prop) [DecidablePred ok]
    {totC totC' : (J → ℤ) → Costed (J → ℤ)} (h : ∀ p, (totC p).val = (totC' p).val) (pv : Vec n) :
    (tryModelC c C nb Gm mnb idx unidx L d₀ ok totC pv).val =
      (tryModelC c C nb Gm mnb idx unidx L d₀ ok totC' pv).val := by
  unfold tryModelC
  simp only [val_bind, val_tick]
  split_ifs
  · simp only [val_bind, val_pure, h]
  · rfl

lemma affModelsC2_val (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Cl : List (Fin n))
    (d₀ : Fin n) (b pv : Vec n) : (affModelsC2 c C nb Cl d₀ b pv).val = (affModelsC c C nb Cl d₀ b pv).val := by
  have h1 := tryModelC_val_congr c C nb (gramZ (atZ (Cl.length - 1))) (mnbAt (Cl.length - 1)) idxO
    (unO (Cl.length - 1)) (walkAt Cl nb d₀) d₀ (fun π => 1 ≤ Cl.length - 1 ∧ ∀ i, b (π i) = dAt (Cl.length - 1) i)
    (totAtC2_val (Cl.length - 1)) pv
  have h2 := tryModelC_val_congr c C nb (gramZ (dtZ (Cl.length - 3))) (mnbDt (Cl.length - 3)) idxO
    (unO (Cl.length - 3 + 2)) (walkDt Cl nb d₀) d₀
    (fun π => 1 ≤ Cl.length - 3 ∧ ∀ i, b (π i) = dDt (Cl.length - 3) i) (totDtC2_val (Cl.length - 3)) pv
  unfold affModelsC2 affModelsC
  simp only [val_bind, val_tick]
  rw [h1]
  rcases (tryModelC c C nb (gramZ (atZ (Cl.length - 1))) (mnbAt (Cl.length - 1)) idxO (unO (Cl.length - 1))
    (walkAt Cl nb d₀) d₀ (fun π => 1 ≤ Cl.length - 1 ∧ ∀ i, b (π i) = dAt (Cl.length - 1) i)
    (totAtC (Cl.length - 1)) pv).val with _ | t
  · simp only [val_bind, val_tick]; exact h2
  · rfl

/-! ### The oracle -/

/-- `sortBlockC` with `affModelsC2` in place of `affModelsC`. -/
def sortBlockCX (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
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
          let r ← affModelsC2 c C nb (d₀ :: rest) d₀ b pv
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

lemma sortBlockCX_val (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) :
    (sortBlockCX c F C b W Cl nb pv hY).val = (sortBlockC c F C b W Cl nb pv hY).val := by
  rcases Cl with _ | ⟨d₀, rest⟩
  · rfl
  · unfold sortBlockCX sortBlockC
    simp only [val_bind, val_tick]
    split_ifs <;> simp only [val_bind, val_tick, affModelsC2_val] <;> rfl

/-- **The refined step-5 oracle**: reorder the block list (mark-1 node first), then `sortBlockCX`. -/
def sortBlockC2 (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) : Costed (Option (Vec n)) := do
  tick (2 * Cl.length + 2)
  sortBlockCX c F C b W (reorderL C b Cl) nb pv hY

lemma sortBlockC2_val_eq (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) :
    (sortBlockC2 c F C b W Cl nb pv hY).val = (sortBlockC c F C b W (reorderL C b Cl) nb pv hY).val := by
  simp only [sortBlockC2, val_bind, val_tick, sortBlockCX_val]

section Val

variable {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}
  {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n}
  (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **The refined step-5 oracle computes `bulkJ`** (same hypotheses as `sortBlockC_val`). -/
theorem sortBlockC2_val (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv) {hY : ℤ} (hhY : hY = c.ht W)
    {F : EvFuel} (hF : 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr) :
    (sortBlockC2 c F (Phase.comp c.G A j) b W Cl nb pv hY).val = bulkJ c F (Phase.comp c.G A j) b W := by
  rw [sortBlockC2_val_eq]
  exact sortBlockC_val hU hFr hcp hgi hj (reorderL_blk hB b) hhY hF

end Val

end QuiverMutation.SimpleDesc.EvictSort5

import QuiverMutation.SimpleDesc.EvictCostTree

/-!
# LEVICT costs: the PD replay with a tournament tree

`replayC` computes PHASE's checked PD sort `Ctx.pdSort C k W` (least positive label first, height check after every
firing), reading the maintained pairings `pv` on the block, the neighbour lists `nb` inside the block, the signed
height `hY = h(Y)` and a tournament tree over the block (`EvictCostTree.lean`) whose flags are `0 < pv`.
* `replayC_val`: the value is `c.pdSort C k W` (invariant `RI`).
* `replayC_cost`: with neighbour lists of length `≤ 4` and tree depth `D`, at most `k(5D + 23) + 1` steps.
* `pdSort_cont`: a checked PD sort that ends with `cont` either fired nothing or ended at a point that passes the height
  check — so in `pdEv` (bulk endpoint failed the check) a replay that continues made no firing (`replayC_cost_cont`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- The pairings after a firing at `l` with amount `a`: changed on `l` and its listed neighbours. -/
def pvFire (G : Mat n) (nb : Fin n → List (Fin n)) (l : Fin n) (a : ℤ) (pv : Vec n) : Vec n :=
  fun u => if u = l ∨ u ∈ nb l then pv u - a * G u l else pv u

/-- **The checked PD sort with a tournament tree** (`ps u` = position of `u` in the block list): a query (`1`); a
firing with its height check and pairing updates (`2|nb l| + 8`); the tree updates (`updAll`). -/
def replayC (c : Ctx n) (nb : Fin n → List (Fin n)) (ps : Fin n → ℕ) :
    ℕ → Vec n → Vec n → ℤ → TT n → Costed (PO n)
  | 0, _, _, _, _ => pure .oof
  | k + 1, W, pv, hY, t => do
    tick 1
    match t.mn with
    | none => pure (.cont W)
    | some l => do
      tick (2 * (nb l).length + 8)
      match hcheck c.H (hY - pv l * c.h l) with
      | .cont => do
        let t' ← updAll ((l :: nb l).map fun u => (ps u, decide (0 < pvFire c.G nb l (pv l) pv u))) t
        replayC c nb ps k (W + pv l • ev l) (pvFire c.G nb l (pv l) pv) (hY - pv l * c.h l) t'
      | .stop ε => pure (.stop (W + pv l • ev l) ε)
      | .rej => pure .rej

/-- Neighbour lists inside the block. -/
def NbOK (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) : Prop :=
  ∀ j ∈ C, (nb j).Nodup ∧ ∀ l, l ∈ nb j ↔ (l ∈ C ∧ l ≠ j ∧ c.G j l ≠ 0)

/-- Replay invariant. -/
structure RI (c : Ctx n) (C : Finset (Fin n)) (ps : Fin n → ℕ) (W pv : Vec n) (hY : ℤ) (t : TT n) : Prop where
  wf : t.WF
  ls : t.ls = (toL C).map fun u => (u, decide (0 < pv u))
  ps : ∀ u ∈ C, ps u = (toL C).idxOf u
  pv : ∀ u ∈ C, pv u = c.p W u
  hY : hY = c.ht W

lemma find?_map_pair {f : Fin n → Bool} (L : List (Fin n)) :
    ((L.map fun u => (u, f u)).find? (·.2)).map (·.1) = L.find? f := by
  rw [List.find?_map, Option.map_map]
  have e1 : ((fun x : Fin n × Bool => x.2) ∘ fun u => (u, f u)) = f := rfl
  have e2 : ((fun x : Fin n × Bool => x.1) ∘ fun u => (u, f u)) = id := rfl
  rw [e1, e2]; simp

lemma find?_congr' {α : Type} {p q : α → Bool} : ∀ l : List α, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons, List.find?_cons, h a (List.mem_cons_self ..),
      find?_congr' l (fun b hb => h b (List.mem_cons_of_mem _ hb))]

lemma find?_filter_eq' {α : Type} (p q : α → Bool) :
    ∀ l : List α, (l.filter p).find? q = l.find? (fun a => p a && q a)
  | [] => rfl
  | a :: l => by
    by_cases hp : p a = true
    · by_cases hq : q a = true
      · simp [List.filter_cons, hp, hq, List.find?_cons]
      · simp [List.filter_cons, hp, hq, List.find?_cons, find?_filter_eq' p q l]
    · simp [List.filter_cons, hp, List.find?_cons, find?_filter_eq' p q l]

lemma foldl_setFl {L : List (Fin n)} (hL : L.Nodup) (g : Fin n → Bool) :
    ∀ (us : List (Fin n)) (f : Fin n → Bool), (∀ u ∈ us, u ∈ L) →
      (us.map fun u => (L.idxOf u, g u)).foldl (fun xs u => setFl xs u.1 u.2) (L.map fun u => (u, f u)) =
        L.map fun u => (u, if u ∈ us then g u else f u)
  | [], f, _ => by simp
  | u :: us, f, hus => by
    simp only [List.map_cons, List.foldl_cons]
    rw [setFl_map L hL (hus u (List.mem_cons_self ..)),
      foldl_setFl hL g us _ (fun w hw => hus w (List.mem_cons_of_mem _ hw))]
    refine List.map_congr_left fun w _ => ?_
    by_cases hw : w ∈ us
    · simp [hw]
    · by_cases hwu : w = u
      · subst hwu; simp [hw]
      · simp [hw, hwu, Function.update_of_ne hwu]

lemma ht_fire (c : Ctx n) (W : Vec n) (a : ℤ) (l : Fin n) : c.ht (W + a • ev l) = c.ht W - a * c.h l := by
  simp only [Ctx.ht, dotProduct_add, dotProduct_smul, ev, dotProduct_single, smul_eq_mul, mul_one]; ring

lemma p_fire (c : Ctx n) (W : Vec n) (a : ℤ) (l u : Fin n) : c.p (W + a • ev l) u = c.p W u - a * c.G l u := by
  simp only [Ctx.p, Pi.add_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib, ev, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- **The replay computes the checked PD sort.** -/
theorem replayC_val {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} (hnb : NbOK c C nb)
    {ps : Fin n → ℕ} : ∀ (k : ℕ) (W pv : Vec n) (hY : ℤ) (t : TT n), RI c C ps W pv hY t →
      (replayC c nb ps k W pv hY t).val = c.pdSort C k W
  | 0, _, _, _, _, _ => rfl
  | k + 1, W, pv, hY, t, hI => by
    have hfind : t.mn = (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) := by
      rw [TT.mn_eq t hI.wf, hI.ls, find?_map_pair, toL, find?_filter_eq']
      refine find?_congr' _ fun l _ => ?_
      by_cases hl : l ∈ C
      · simp [hl, hI.pv l hl]
      · simp [hl]
    simp only [replayC, val_bind, val_tick, Ctx.pdSort]
    rw [← hfind]
    rcases hm : t.mn with _ | l
    · rfl
    · have hlC : l ∈ C := by
        have := hfind ▸ hm
        have h' := List.find?_some this
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h'; exact h'.1
      have hpl := hI.pv l hlC
      have hfire : c.fire W l = W + pv l • ev l := by rw [Ctx.fire, hpl]
      simp only [val_bind, val_tick]
      rw [hfire, Ctx.chk, ht_fire, ← hI.hY]
      rcases hh : hcheck c.H (hY - pv l * c.h l) with _ | ε | _
      · simp only [val_bind, PO.bind]
        have hnd := (hnb l hlC).1
        have hll : l ∉ nb l := fun h => ((hnb l hlC).2 l).1 h |>.2.1 rfl
        have hsub : ∀ u ∈ l :: nb l, u ∈ toL C := fun u hu => by
          rcases List.mem_cons.1 hu with rfl | hu
          · exact mem_toL.2 hlC
          · exact mem_toL.2 (((hnb l hlC).2 u).1 hu).1
        obtain ⟨u1, -, -, u4⟩ := updAll_spec ((l :: nb l).map fun u =>
          (ps u, decide (0 < pvFire c.G nb l (pv l) pv u))) t hI.wf
        refine replayC_val hnb k _ _ _ _ ⟨u1, ?_, hI.ps, fun u hu => ?_, by rw [ht_fire, hI.hY]⟩
        · rw [u4, hI.ls]
          have e : ((l :: nb l).map fun u => (ps u, decide (0 < pvFire c.G nb l (pv l) pv u))) =
              ((l :: nb l).map fun u => ((toL C).idxOf u, decide (0 < pvFire c.G nb l (pv l) pv u))) :=
            List.map_congr_left fun u hu => by rw [hI.ps u (mem_toL.1 (hsub u hu))]
          rw [e, foldl_setFl (toL_nodup C) _ _ _ hsub]
          refine List.map_congr_left fun u hu => ?_
          by_cases h : u ∈ l :: nb l
          · simp [h]
          · simp only [h, if_false, Prod.mk.injEq, true_and]
            have : ¬ (u = l ∨ u ∈ nb l) := by simpa using h
            simp [pvFire, this]
        · rw [p_fire, ← hI.pv u hu]
          unfold pvFire
          split_ifs with h
          · rw [c.gsym]
          · have hul : u ≠ l := fun e => h (Or.inl e)
            have : c.G l u = 0 := by
              by_contra hG; exact h (Or.inr (((hnb l hlC).2 u).2 ⟨hu, hul, hG⟩))
            rw [this, mul_zero, sub_zero]
      · rfl
      · rfl

/-- **Cost of the replay**: `k (5D + 23) + 1` with neighbour lists of length `≤ 4` and a tree of depth `≤ D`. -/
theorem replayC_cost (c : Ctx n) (nb : Fin n → List (Fin n)) (hnb4 : ∀ j, (nb j).length ≤ 4) (ps : Fin n → ℕ)
    (D : ℕ) : ∀ (k : ℕ) (W pv : Vec n) (hY : ℤ) (t : TT n), t.WF → t.depth ≤ D →
      (replayC c nb ps k W pv hY t).cost ≤ k * (5 * D + 23) + 1
  | 0, _, _, _, _, _, _ => by simp [replayC]
  | k + 1, W, pv, hY, t, hwf, hD => by
    simp only [replayC, cost_bind, cost_tick, val_bind, val_tick]
    rcases t.mn with _ | l
    · simp only [cost_pure]; nlinarith
    · simp only [cost_bind, cost_tick, val_bind, val_tick]
      have h4 := hnb4 l
      rcases hcheck c.H (hY - pv l * c.h l) with _ | ε | _
      · simp only [cost_bind, val_bind]
        obtain ⟨u1, u2, u3, -⟩ := updAll_spec ((l :: nb l).map fun u =>
          (ps u, decide (0 < pvFire c.G nb l (pv l) pv u))) t hwf
        have ih := replayC_cost c nb hnb4 ps D k (W + pv l • ev l) (pvFire c.G nb l (pv l) pv)
          (hY - pv l * c.h l) _ u1 (by rw [u2]; exact hD)
        simp only [List.length_map, List.length_cons] at u3
        have : (nb l).length + 1 ≤ 5 := by omega
        have : ((nb l).length + 1) * (t.depth + 1) ≤ 5 * (D + 1) := Nat.mul_le_mul this (by omega)
        nlinarith
      · simp only [cost_pure]; nlinarith
      · simp only [cost_pure]; nlinarith

/-- A checked PD sort ending with `cont`: no firing, or it ended where the height check passes, at the endpoint of the
unchecked play. -/
lemma pdSort_cont (c : Ctx n) (C : Finset (Fin n)) (k : ℕ) : ∀ (W W'' : Vec n), c.pdSort C (k + 1) W = .cont W'' →
    ((List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) = none) ∨
      (hcheck c.H (c.ht W'') = .cont ∧ c.corrLoop C (k + 1) W = some W'') := by
  induction k with
  | zero =>
    intro W W'' h
    unfold Ctx.pdSort at h
    rcases hf : (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) with _ | l
    · exact Or.inl rfl
    · rw [hf] at h
      simp only at h
      unfold Ctx.chk at h
      rcases hh : hcheck c.H (c.ht (c.fire W l)) with _ | ε | _ <;> rw [hh] at h <;>
        simp [PO.bind, Ctx.pdSort] at h
  | succ k ih =>
    intro W W'' h
    unfold Ctx.pdSort at h
    rcases hf : (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) with _ | l
    · exact Or.inl rfl
    · right
      rw [hf] at h
      simp only at h
      unfold Ctx.chk at h
      rcases hh : hcheck c.H (c.ht (c.fire W l)) with _ | ε | _ <;> rw [hh] at h <;> simp only [PO.bind] at h
      · rcases ih _ _ h with h0 | ⟨h1, h2⟩
        · have e : c.pdSort C (k + 1) (c.fire W l) = .cont (c.fire W l) := by
            unfold Ctx.pdSort; rw [h0]
          rw [e] at h; cases h
          refine ⟨hh, ?_⟩
          unfold Ctx.corrLoop; rw [hf]; simp only
          unfold Ctx.corrLoop; rw [h0]
        · refine ⟨h1, ?_⟩
          unfold Ctx.corrLoop; rw [hf]; exact h2
      · cases h
      · cases h

end QuiverMutation.SimpleDesc.Evict

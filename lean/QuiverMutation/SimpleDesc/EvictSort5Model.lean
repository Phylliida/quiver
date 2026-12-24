import QuiverMutation.SimpleDesc.EvictSort5Gen
import QuiverMutation.SimpleDesc.EvictCoordAff

/-!
# LEVICT step 5: trying a model on the block (`LEVICT-PROOF.md` §6 "Types", "Models")

* `pathW`, `walkA`, `walkD`, `walkAt`, `walkDt`: the `O(m)` walks producing a candidate ordering of the block
  along the model (path; fork with the missing last leaf; cycle; two-ended fork).
* `tryModelC`: build the candidate `π` (and its inverse table `pos`), run the identification check `VChk`
  (and the marks check `ok` in the affine cases), and if it passes compute the model total and lift it to the block.
  `tryModelC_some`: a returned total is the lift of a sorted total of the block (`endTot_of_vchk`).
* The four models `A_m`, `D_{k+2}`, `Ã_{n}`, `D̃_{k+2}`: neighbour lists (`MnbOK`), index maps, and the
  sortedness of their procedures (`coordA_spec`, …), with the level condition transported from the block.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

/-! ### Walks -/

/-- Walk from `cur` (coming from `prev`): always to the first listed neighbour different from the previous node. -/
def pathW (nb : Fin n → List (Fin n)) : ℕ → Fin n → Fin n → List (Fin n)
  | 0, _, _ => []
  | k + 1, prev, cur => cur :: match (nb cur).find? (fun x => x != prev) with
    | none => []
    | some nx => pathW nb k cur nx

/-- Append the missing leaf at the branch node `L[m−3]` of a fork listed up to `L[m−2]`. -/
def finishFork (nb : Fin n → List (Fin n)) (m : ℕ) (d₀ : Fin n) (L : List (Fin n)) : List (Fin n) :=
  let br := L.getD (m - 3) d₀
  let pr := L.getD (m - 4) d₀
  let lf := L.getD (m - 2) d₀
  L ++ [((nb br).find? (fun x => x != pr && x != lf)).getD d₀]

/-- Path `A_m`: walk from a leaf. -/
def walkA (Cl : List (Fin n)) (nb : Fin n → List (Fin n)) (d₀ : Fin n) : List (Fin n) :=
  let s := (Cl.find? (fun l => decide ((nb l).length ≤ 1))).getD d₀
  pathW nb Cl.length s s

/-- Fork `D_m`: walk from the far leaf (a leaf whose neighbour has degree `2`), then add the missing leaf. -/
def walkD (Cl : List (Fin n)) (nb : Fin n → List (Fin n)) (d₀ : Fin n) : List (Fin n) :=
  let s := (Cl.find? (fun l => decide ((nb l).length = 1) && decide (((nb l).headD d₀ |> nb).length = 2))).getD d₀
  finishFork nb Cl.length d₀ (pathW nb (Cl.length - 1) s s)

/-- Cycle `Ã_{m−1}`: walk around from the first listed node. -/
def walkAt (Cl : List (Fin n)) (nb : Fin n → List (Fin n)) (d₀ : Fin n) : List (Fin n) :=
  let s := Cl.headD d₀
  pathW nb Cl.length s s

/-- Two-ended fork `D̃_{m−1}`: a leaf `s`, the other leaf `ℓ` at its neighbour `b₁`, `b₁`, the walk along the
spine from `b₁`, and the missing leaf at the far branch node. -/
def walkDt (Cl : List (Fin n)) (nb : Fin n → List (Fin n)) (d₀ : Fin n) : List (Fin n) :=
  let s := (Cl.find? (fun l => decide ((nb l).length = 1))).getD d₀
  let b₁ := (nb s).headD d₀
  let ℓ := ((nb b₁).find? (fun x => x != s && decide ((nb x).length = 1))).getD d₀
  let nx := ((nb b₁).find? (fun x => x != s && x != ℓ)).getD d₀
  finishFork nb Cl.length d₀ ([s, ℓ, b₁] ++ pathW nb (Cl.length - 4) b₁ nx)

/-! ### Trying a model -/

section Try

variable {J : Type} [Fintype J] [DecidableEq J]

/-- **Try a model**: candidate `π i = L[idx i]`, inverse table `pos l = unidx (index of l in L)` (`O(m)` with a
position array), the check `VChk` (`O(m)`: every model node has at most four neighbours and the check reads only
the neighbour lists) and the extra check `ok`; then the model total `totC` and its lift to the block. -/
def tryModelC (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Gm : Matrix J J ℤ)
    (mnb : J → List J) (idx : J → ℕ) (unidx : ℕ → Option J) (L : List (Fin n)) (d₀ : Fin n)
    (ok : (J → Fin n) → Prop) [DecidablePred ok] (totC : (J → ℤ) → Costed (J → ℤ)) (pv : Vec n) :
    Costed (Option (Vec n)) := do
  tick (12 * L.length + 12)
  let π : J → Fin n := fun i => L.getD (idx i) d₀
  let pos : Fin n → Option J := fun l => (L.idxOf? l).bind unidx
  if VChk c C nb Gm mnb π pos ∧ ok π then do
    let t ← totC (fun i => pv (π i))
    pure (some (extC C (fun a => ((pos a).map t).getD 0)))
  else pure none

/-- **A returned total is the lift of a sorted total of the block.** -/
lemma tryModelC_some {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} {Gm : Matrix J J ℤ}
    {mnb : J → List J} {idx : J → ℕ} {unidx : ℕ → Option J} {L : List (Fin n)} {d₀ : Fin n}
    {ok : (J → Fin n) → Prop} [DecidablePred ok] {totC : (J → ℤ) → Costed (J → ℤ)} {tot : (J → ℤ) → (J → ℤ)}
    {W pv : Vec n} (hnb : NbOK c C nb) (hm : MnbOK Gm mnb) (hpv : ∀ j ∈ C, pv j = c.p W j)
    (hval : ∀ p, (totC p).val = tot p)
    (hspec : ∀ (π : J → Fin n) (pos : Fin n → Option J), VChk c C nb Gm mnb π pos → ok π →
      EndTot Gm (fun i => c.p W (π i)) (tot fun i => c.p W (π i)))
    {t : Vec n} (h : (tryModelC c C nb Gm mnb idx unidx L d₀ ok totC pv).val = some t) :
    ∃ t' : C → ℤ, t = extC C t' ∧ EndTot (GJ c C) (qW c C W) t' := by
  unfold tryModelC at h
  simp only [val_bind] at h
  split_ifs at h with hc
  · simp only [val_bind, val_pure, Option.some.injEq] at h
    set π : J → Fin n := fun i => L.getD (idx i) d₀
    set pos : Fin n → Option J := fun l => (L.idxOf? l).bind unidx
    have hp : (fun i => pv (π i)) = fun i => c.p W (π i) := funext fun i => hpv _ (hc.1.2 i).2.1
    rw [hp, hval] at h
    exact ⟨_, h.symm, endTot_of_vchk hnb hm hc.1 (hspec π pos hc.1 hc.2)⟩

/-- The model neighbour lists by filtering a listing of the model nodes. -/
def mnbOf (Gm : Matrix J J ℤ) (els : List J) (i : J) : List J :=
  els.filter fun j => decide (j ≠ i ∧ Gm i j ≠ 0)

omit [Fintype J] in
lemma mnbOK_of {Gm : Matrix J J ℤ} {els : List J} (hels : ∀ j, j ∈ els) (hnd : els.Nodup) :
    MnbOK Gm (mnbOf Gm els) :=
  ⟨fun i j => by simp [mnbOf, hels], fun _ => hnd.filter _⟩

/-- Sums over the block through a passing candidate. -/
lemma sum_of_vchk {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} {Gm : Matrix J J ℤ}
    {mnb : J → List J} {π : J → Fin n} {pos : Fin n → Option J} (hnb : NbOK c C nb) (hm : MnbOK Gm mnb)
    (h : VChk c C nb Gm mnb π pos) (f : Fin n → ℤ) : ∑ l ∈ C, f l = ∑ i, f (π i) := by
  obtain ⟨hinj, hC, hsurj, -⟩ := vchk_sound hnb hm h
  rw [← Finset.sum_coe_sort C]
  exact (Equiv.sum_comp (vEquiv hinj hC hsurj) (fun a : C => f a)).symm

/-- **Level transfer**: with marks matching the model null vector `dX`, the block level is `−evG p dX`. -/
lemma lev_of_vchk {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} {Gm : Matrix J J ℤ}
    {mnb : J → List J} {π : J → Fin n} {pos : Fin n → Option J} (hnb : NbOK c C nb) (hm : MnbOK Gm mnb)
    (h : VChk c C nb Gm mnb π pos) {b : Vec n} {dX : J → ℤ} (hd : ∀ i, b (π i) = dX i) (W : Vec n) :
    c.lev C (Ctx.marks C b) W = -Affine.evG (fun i => c.p W (π i)) dX := by
  unfold Ctx.lev Affine.evG
  rw [sum_of_vchk hnb hm h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Ctx.marks, if_pos (h.2 i).2.1, hd i, smul_eq_mul]

end Try

/-! ### The four models -/

/-- `Fin m` from an index. -/
def unFin (m : ℕ) (t : ℕ) : Option (Fin m) := if h : t < m then some ⟨t, h⟩ else none

/-- Index of a node of `Option (Fin k)` (`none ↦ 0`). -/
def idxO {k : ℕ} : Option (Fin k) → ℕ
  | none => 0
  | some i => i.val + 1

/-- Inverse of `idxO`. -/
def unO (k : ℕ) : ℕ → Option (Option (Fin k))
  | 0 => some none
  | t + 1 => (unFin k t).map some

/-- Listing of `Option (Fin k)`. -/
def elsO (k : ℕ) : List (Option (Fin k)) := none :: (List.finRange k).map some

lemma elsO_mem (k : ℕ) (j : Option (Fin k)) : j ∈ elsO k := by
  rcases j with _ | j
  · simp [elsO]
  · simp [elsO]

lemma elsO_nodup (k : ℕ) : (elsO k).Nodup := by
  simp only [elsO, List.nodup_cons, List.mem_map, List.mem_finRange, reduceCtorEq, and_false, exists_false,
    not_false_eq_true, true_and]
  exact (List.nodup_finRange k).map (Option.some_injective _)

/-- Model `A_m`. -/
def mnbA (m : ℕ) : Fin m → List (Fin m) := mnbOf (gramZ (aZ m)) (List.finRange m)
/-- Model `D_{k+2}`. -/
def mnbD (k : ℕ) : Fin (k + 2) → List (Fin (k + 2)) := mnbOf (gramZ (dZ k)) (List.finRange (k + 2))
/-- Model `Ã_n`. -/
def mnbAt (k : ℕ) : Option (Fin k) → List (Option (Fin k)) := mnbOf (gramZ (atZ k)) (elsO k)
/-- Model `D̃_{k+2}`. -/
def mnbDt (k : ℕ) : Option (Fin (k + 2)) → List (Option (Fin (k + 2))) := mnbOf (gramZ (dtZ k)) (elsO (k + 2))

lemma mnbA_ok (m : ℕ) : MnbOK (gramZ (aZ m)) (mnbA m) :=
  mnbOK_of (List.mem_finRange) (List.nodup_finRange m)
lemma mnbD_ok (k : ℕ) : MnbOK (gramZ (dZ k)) (mnbD k) :=
  mnbOK_of (List.mem_finRange) (List.nodup_finRange _)
lemma mnbAt_ok (k : ℕ) : MnbOK (gramZ (atZ k)) (mnbAt k) := mnbOK_of (elsO_mem k) (elsO_nodup k)
lemma mnbDt_ok (k : ℕ) : MnbOK (gramZ (dtZ k)) (mnbDt k) := mnbOK_of (elsO_mem _) (elsO_nodup _)

/-- Sortedness of the `A_m` procedure. -/
lemma specA (m : ℕ) (p : Fin m → ℤ) : EndTot (gramZ (aZ m)) p (coordA m p).1 := (coordA_spec m p).1

lemma specD (k : ℕ) (hk : 1 ≤ k) (p : Fin (k + 2) → ℤ) : EndTot (gramZ (dZ k)) p (coordD k p).1 :=
  (coordD_spec k hk p).1

/-- Sortedness of the `Ã_k` procedure on a passing candidate with marks `1` at positive block level. -/
lemma specAt {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} (hnb : NbOK c C nb) {k : ℕ}
    (hk : 1 ≤ k) {b W : Vec n} (hL : 0 < c.lev C (Ctx.marks C b) W) (π : Option (Fin k) → Fin n)
    (pos : Fin n → Option (Option (Fin k))) (h : VChk c C nb (gramZ (atZ k)) (mnbAt k) π pos)
    (hd : ∀ i, b (π i) = dAt k i) :
    EndTot (gramZ (atZ k)) (fun i => c.p W (π i)) (coordAt k fun i => c.p W (π i)).1 := by
  refine (coordAt_spec k hk _ ?_).1
  have := lev_of_vchk hnb (mnbAt_ok k) h hd W
  omega

lemma specDt {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} (hnb : NbOK c C nb) {k : ℕ}
    (hk : 1 ≤ k) {b W : Vec n} (hL : 0 < c.lev C (Ctx.marks C b) W) (π : Option (Fin (k + 2)) → Fin n)
    (pos : Fin n → Option (Option (Fin (k + 2)))) (h : VChk c C nb (gramZ (dtZ k)) (mnbDt k) π pos)
    (hd : ∀ i, b (π i) = dDt k i) :
    EndTot (gramZ (dtZ k)) (fun i => c.p W (π i)) (coordDt k fun i => c.p W (π i)).1 := by
  refine (coordDt_spec k hk _ ?_).1
  have := lev_of_vchk hnb (mnbDt_ok k) h hd W
  omega

end QuiverMutation.SimpleDesc.EvictSort5

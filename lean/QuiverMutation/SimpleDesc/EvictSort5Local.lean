import QuiverMutation.SimpleDesc.EvictSort5Coord
import QuiverMutation.SimpleDesc.PhaseCostVal

/-!
# LEVICT step 5: local evaluation of PHASE's affine pieces on the block

PHASE's step-5 ingredients read pairings `c.p W` (each `n` steps) and scan `Fin n`; here they are evaluated from
the maintained data (`BlkOK`: block list, neighbour lists, pairings `pv`, signed height `hY`), with proofs that
the values agree:
* `gbL` (`(G b)_l` through the neighbour list), `gbL_eq`;
* list sums over the block (`sumL_eq`), the level;
* `delL` (the deleted block `F = C ∖ {o}` from the sorted block list), `delL_eq`;
* `foldTLC` (the translation of the rounded fold, with `gsolveC`), `foldTLC_val`;
* `addP` (pairings after adding a vector supported on the block), `addP_correct`;
* `reflWL` (the reflection fallback), `reflWL_eq`.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed

variable {n : ℕ}

/-! ### Sums over the block list -/

lemma sumL_eq {C : Finset (Fin n)} {Cl : List (Fin n)} (hnd : Cl.Nodup) (hCl : ∀ l, l ∈ Cl ↔ l ∈ C)
    {M : Type*} [AddCommMonoid M] (f : Fin n → M) : (Cl.map f).sum = ∑ l ∈ C, f l := by
  have : Cl.toFinset = C := by ext l; rw [List.mem_toFinset, hCl]
  rw [← this, List.sum_toFinset _ hnd]

/-- `(G b)_l` through the neighbour list. -/
def gbL (c : Ctx n) (nb : Fin n → List (Fin n)) (b : Vec n) (l : Fin n) : ℤ :=
  c.G l l * b l + ((nb l).map fun x => c.G l x * b x).sum

lemma gbL_eq {c : Ctx n} {A : Finset (Fin n)} {j : Fin n} {nb : Fin n → List (Fin n)}
    (hnb : NbOK c (Phase.comp c.G A j) nb) {b : Vec n} (hbA : ∀ x, x ∉ A → b x = 0) {l : Fin n}
    (hl : l ∈ Phase.comp c.G A j) : gbL c nb b l = gb c.G b l := by
  have hnd := hnb.2 l hl
  have hln : l ∉ nb l := fun h => ((hnb.1 l hl l).1 h).2.1 rfl
  unfold gbL gb
  rw [← List.sum_toFinset _ hnd]
  rw [← Finset.sum_insert (f := fun x => c.G l x * b x) (fun h => hln (List.mem_toFinset.1 h))]
  refine (Finset.sum_subset (subset_univ _) fun x _ hx => ?_)
  rw [mem_insert, List.mem_toFinset, not_or] at hx
  by_cases hxA : x ∈ A
  · have hG : c.G l x = 0 := by
      by_contra hne
      have hxC : x ∈ Phase.comp c.G A j := Phase.comp_closed c.G A hl hxA (by rwa [c.gsym])
      exact hx.2 ((hnb.1 l hl x).2 ⟨hxC, hx.1, hne⟩)
    rw [hG, zero_mul]
  · rw [hbA x hxA, mul_zero]

/-! ### The deleted block of the fold -/

/-- `F = C ∖ {o}` (`o` the least label of mark `1`) from the sorted block list (`m²` steps, insertion sort). -/
def delL (c : Ctx n) (Cl : List (Fin n)) (d : Vec n) : List (Fin n) :=
  (Cl.insertionSort (· ≤ ·)).filter fun l => decide (l ≠ (leastPos (fun l => d l = 1) Cl).getD c.y)

lemma node1_eq {c : Ctx n} {C : Finset (Fin n)} {Cl : List (Fin n)} (hCl : ∀ l, l ∈ Cl ↔ l ∈ C) (d : Vec n) :
    (leastPos (fun l => d l = 1) Cl).getD c.y = c.node1 C d := by
  unfold Ctx.node1
  rw [leastPos_eq_find? _ Cl]
  intro l; simp [hCl]

lemma delL_eq {c : Ctx n} {C : Finset (Fin n)} {Cl : List (Fin n)} (hnd : Cl.Nodup) (hCl : ∀ l, l ∈ Cl ↔ l ∈ C)
    (d : Vec n) : delL c Cl d = c.delList C d := by
  unfold delL
  rw [node1_eq hCl]
  have hs1 : ((Cl.insertionSort (· ≤ ·)).filter fun l => decide (l ≠ c.node1 C d)).Pairwise (· < ·) := by
    have hnd' : (Cl.insertionSort (· ≤ ·)).Nodup := (List.perm_insertionSort _ Cl).nodup_iff.2 hnd
    have hp : (Cl.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ Cl
    refine List.Pairwise.filter _ ?_
    exact (hp.and hnd').imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have hs2 : (c.delList C d).Pairwise (· < ·) := pairwise_finRange.filter _
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (hs1.imp le_of_lt) (hs2.imp le_of_lt) ?_
  refine (List.perm_ext_iff_of_nodup (hs1.imp ne_of_lt) (hs2.imp ne_of_lt)).2 fun l => ?_
  rw [mem_delList, List.mem_filter, List.mem_insertionSort, hCl]
  simp

/-! ### The translation of the fold -/

/-- **Translation of the rounded fold from the block data**: `F` (`m² + 3m + 3`), the solve (`gsolveC`), the
rounded coefficients (`k` lookups of `k` steps), `pᵀf`, `fᵀGf` (`m²`), `cc` and `L f + cc d` (`10m + 10`). -/
def foldTLC (c : Ctx n) (Cl : List (Fin n)) (d pv : Vec n) : Costed (Vec n) := do
  tick (Cl.length ^ 2 + 3 * Cl.length + 3)
  let F := delL c Cl d
  let k := F.length
  let w ← gsolveC k (fun a b => (c.G (F.get a) (F.get b) : ℚ)) (fun a => (pv (F.get a) : ℚ))
  tick (k * k + 2 * Cl.length ^ 2 + 10 * Cl.length + 10)
  let L := -((Cl.map fun l => d l * pv l).sum)
  let f : Vec n := fun l => match (List.finRange k).find? (fun a => F.get a = l) with
    | some a => roundQ (w a / (L : ℚ))
    | none => 0
  let cc := ((Cl.map fun l => pv l * f l).sum) -
    L * (((Cl.map fun l => (Cl.map fun m => f l * c.G l m * f m).sum).sum) / 2)
  pure (L • f + cc • d)

lemma levL_eq {c : Ctx n} {C : Finset (Fin n)} {Cl : List (Fin n)} (hnd : Cl.Nodup) (hCl : ∀ l, l ∈ Cl ↔ l ∈ C)
    {W pv : Vec n} (hpv : ∀ j ∈ C, pv j = c.p W j) (d : Vec n) :
    -((Cl.map fun l => d l * pv l).sum) = c.lev C d W := by
  rw [sumL_eq hnd hCl, Ctx.lev]
  congr 1
  exact Finset.sum_congr rfl fun l hl => by rw [hpv l hl]

theorem foldTLC_val {c : Ctx n} {C : Finset (Fin n)} {Cl : List (Fin n)} (hnd : Cl.Nodup)
    (hCl : ∀ l, l ∈ Cl ↔ l ∈ C) {W pv : Vec n} (hpv : ∀ j ∈ C, pv j = c.p W j) (d : Vec n) :
    (foldTLC c Cl d pv).val = c.foldT C d W := by
  simp only [foldTLC, val_bind, val_tick, val_pure, val_gsolveC]
  rw [levL_eq hnd hCl hpv, delL_eq hnd hCl]
  have hF : ∀ a : Fin (c.delList C d).length, pv ((c.delList C d).get a) = c.p W ((c.delList C d).get a) :=
    fun a => hpv _ (mem_delList.1 (List.get_mem _ a)).1
  simp only [hF]
  unfold Ctx.foldT Ctx.fvec
  simp only
  have e1 : ∀ (f : Vec n), (Cl.map fun l => pv l * f l).sum = ∑ l ∈ C, c.p W l * f l := fun f => by
    rw [sumL_eq hnd hCl]; exact Finset.sum_congr rfl fun l hl => by rw [hpv l hl]
  have e2 : ∀ (f : Vec n), (Cl.map fun l => (Cl.map fun m => f l * c.G l m * f m).sum).sum =
      ∑ l ∈ C, ∑ m ∈ C, f l * c.G l m * f m := fun f => by
    rw [sumL_eq hnd hCl]; exact Finset.sum_congr rfl fun l _ => by rw [sumL_eq hnd hCl]
  simp only [e1, e2]
  rfl

/-! ### Pairings after adding a vector on the block -/

/-- Pairings on the block after adding `t` supported on the block: `p_j − Σ_{x ∈ {j} ∪ nb j} t_x G_{xj}`. -/
def addP (c : Ctx n) (nb : Fin n → List (Fin n)) (pv t : Vec n) : Vec n :=
  fun j => pv j - t j * c.G j j - ((nb j).map fun x => t x * c.G x j).sum

lemma addP_correct {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} (hnb : NbOK c C nb)
    {W pv t : Vec n} (hpv : ∀ j ∈ C, pv j = c.p W j) (ht : ∀ x, x ∉ C → t x = 0) :
    ∀ j ∈ C, addP c nb pv t j = c.p (W + t) j := by
  intro j hj
  have hnd := hnb.2 j hj
  have hjn : j ∉ nb j := fun h => ((hnb.1 j hj j).1 h).2.1 rfl
  rw [p_add, addP, hpv j hj, sub_sub]
  congr 1
  rw [← List.sum_toFinset _ hnd]
  rw [← Finset.sum_insert (f := fun x => t x * c.G x j) (fun h => hjn (List.mem_toFinset.1 h))]
  refine Finset.sum_subset (subset_univ (insert j (nb j).toFinset)) ?_
  intro x _ hx
  rw [mem_insert, List.mem_toFinset, not_or] at hx
  by_cases hxC : x ∈ C
  · have hG : c.G x j = 0 := by
      by_contra hne
      exact hx.2 ((hnb.1 j hj x).2 ⟨hxC, hx.1, by rwa [c.gsym]⟩)
    rw [hG, mul_zero]
  · rw [ht x hxC, zero_mul]

/-! ### The reflection fallback -/

/-- **The reflection fallback from the block data**: the least positive label (`m + 1`), `g` (`2m`), `k` (`4`),
`a = p_i + k·dᵀp` (`2m + 2`), and `W + aβ` (`2m`). -/
def reflWL (c : Ctx n) (Cl : List (Fin n)) (d W pv : Vec n) (hY : ℤ) : Vec n :=
  let i := (leastPos (fun l => 0 < pv l) Cl).getD c.y
  let g := (Cl.map fun l => d l * c.h l).sum
  let k := (hY - 2 * c.h i) / (2 * g)
  let β := ev i + k • d
  let a := pv i + k * (Cl.map fun l => d l * pv l).sum
  W + a • β

lemma reflWL_eq {c : Ctx n} {C : Finset (Fin n)} {Cl : List (Fin n)} (hnd : Cl.Nodup)
    (hCl : ∀ l, l ∈ Cl ↔ l ∈ C) {W pv : Vec n} (hpv : ∀ j ∈ C, pv j = c.p W j) {hY : ℤ} (hhY : hY = c.ht W)
    {d : Vec n} (hd : ∀ x, x ∉ C → d x = 0) (hpos : ¬ ∀ l ∈ C, c.p W l ≤ 0) :
    reflWL c Cl d W pv hY = c.reflW C d W := by
  have hi : leastPos (fun l => 0 < pv l) Cl =
      (List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l)) := by
    refine leastPos_eq_find? _ _ _ fun l => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hCl l).2 h1, by rw [hpv l h1]; exact h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hCl l).1 h1, by rw [← hpv l ((hCl l).1 h1)]; exact h2⟩
  have hiC : (leastPos (fun l => 0 < pv l) Cl).getD c.y ∈ C := by
    push Not at hpos
    obtain ⟨l, hl, hlp⟩ := hpos
    rcases h : leastPos (fun l => 0 < pv l) Cl with _ | a
    · exact absurd (by rw [hpv l hl]; exact hlp) ((leastPos_none _ Cl).1 h l ((hCl l).2 hl))
    · exact (hCl a).1 (leastPos_some _ Cl a h).1
  unfold reflWL Ctx.reflW
  simp only
  rw [← hi, sumL_eq hnd hCl, hhY]
  set i := (leastPos (fun l => 0 < pv l) Cl).getD c.y
  congr 2
  rw [sumL_eq hnd hCl]
  set k := (c.ht W - 2 * c.h i) / (2 * ∑ l ∈ C, d l * c.h l) with hk
  have e1 : ∑ l, (ev i + k • d) l * c.p W l = c.p W i + ∑ l, k * d l * c.p W l := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (s := univ) i (fun x _ hx => by simp [ev, Pi.single_apply, hx]) (by simp)]
    simp [ev]
  rw [e1, ← hpv i hiC]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_subset (subset_univ C) (fun x _ hx => by rw [hd x hx]; ring)]
  exact Finset.sum_congr rfl fun l hl => by rw [hpv l hl]; ring

end QuiverMutation.SimpleDesc.EvictSort5

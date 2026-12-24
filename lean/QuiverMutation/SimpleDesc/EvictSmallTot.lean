import QuiverMutation.SimpleDesc.EvictSmallBucket
import QuiverMutation.SimpleDesc.EvictSort5Bound

/-!
# LEVICT step 5: affine model totals with the bucket merge for small folds (`LEVICT-PROOF.md` §8.1, Lemma 8.1)

`totAtC2`, `totDtC2` are `totAtC`, `totDtC` (`EvictSort5Coord.lean`) with the merge sort replaced by the bucket merge
of Lemma 8.1 when an `O(m)` test `smallT` passes (`L > 0`, at most four descents of `X = λ/L` — five runs —, and
`Σ|X_i| ≤ 16m`, `m` the number of model nodes):
* `Ã`: `bucketC` (fractional parts sorted, `EvictCoordBucket.lean`), then the rotation as before;
* `D̃`: `dtSortSmallC`: the `D̃` bucket merge `dtBucketC` gives `−|X − round X|` sorted; scaled by `L`; if the
  sum of the nearest integers is odd, the first entry `h` (a largest residual `μ`) becomes `−L − h` (its residual
  becomes `1 − μ ≥ ½ ≥` all others, so it stays first).

* `totAtC2_val`, `totDtC2_val`: the values are those of `totAtC`, `totDtC`;
* `totAtC2_le`, `totDtC2_le`: `≤ TB2 m` always (`O(m log m)`); `totAtC2_small`, `totDtC2_small`: `≤ 300 (m + 2)` when
  the test passes.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset QuiverMutation.Costed EvictCoord

set_option linter.unusedSectionVars false

/-- **The small-fold test** (`O(r)` steps): positive level, at most four descents of `X = l/L`, `Σ|X_i| ≤ 16M`. -/
def smallT {r : ℕ} (L : ℚ) (l : Fin r → ℚ) (M : ℕ) : Prop :=
  0 < L ∧ desc (List.ofFn fun t => l t / L) ≤ 4 ∧ ∑ t, |l t / L| ≤ 16 * M

instance {r : ℕ} (L : ℚ) (l : Fin r → ℚ) (M : ℕ) : Decidable (smallT L l M) := by
  unfold smallT; infer_instance

/-! ### `Ã_n` -/

/-- The sort of the `Ã` fractional parts: bucket merge if the small-fold test passes, else merge sort. -/
def atSel (n : ℕ) (L : ℚ) (l : Fin (n + 1) → ℚ) : Costed (List ℚ) :=
  if smallT L l (n + 1) then bucketC (List.ofFn fun t => l t / L) (∑ t, lv (l t / L))
  else msortC (List.ofFn fun t => frac (l t / L))

/-- **Total of `Ã_n`** with the bucket merge for small folds (else merge sort). -/
def totAtC2 (n : ℕ) (p : Option (Fin n) → ℤ) : Costed (Option (Fin n) → ℤ) := do
  tick (5 * n + 8)
  let L := levAt n p
  let l := lamAt n p
  tick (3 * n + 3)
  let fr ← atSel n L l
  tick (8 * n + 12)
  let s := (-∑ t, ⌊l t / L⌋).toNat
  let μ : Fin (n + 1) → ℚ := fun t => L * listF (rot fr (n + 1) s) (n + 1) t
  pure fun j => ⌊totAff (ωAt₀ n) (dAt n) p L (l - μ) j⌋

lemma atSel_val (n : ℕ) (L : ℚ) (l : Fin (n + 1) → ℚ) :
    (atSel n L l).val = (msortC (List.ofFn fun t => frac (l t / L))).val := by
  unfold atSel
  split_ifs
  · rw [msortC_ofFn, bucketC_val _ _ (fun t =>
      Finset.single_le_sum (f := fun u => lv (l u / L)) (fun _ _ => Nat.zero_le _) (mem_univ t))]
  · rfl

theorem totAtC2_val (n : ℕ) (p : Option (Fin n) → ℤ) : (totAtC2 n p).val = (totAtC n p).val := by
  simp only [totAtC2, totAtC, val_bind, val_tick, val_pure, atSel_val]

/-! ### `D̃_{k+2}` -/

/-- **The sorted `D̃` residuals for a small fold**: the `D̃` bucket merge, scaling by `L`, the parity correction of
the first entry (`2k + 5` steps). -/
def dtSortSmallC (k : ℕ) (L : ℚ) (l : Fin (k + 2) → ℚ) : Costed (List ℚ) := do
  let S0 ← dtBucketC (List.ofFn fun t => l t / L)
  tick (2 * k + 5)
  let S := S0.map fun y => L * (y - 1 / 2)
  pure (if Even (∑ t, round (l t / L)) then S else (-L - S.headD 0) :: S.tail)

lemma ofFn_perm_erase {r : ℕ} (g : Fin r → ℚ) (i : Fin r) :
    (List.ofFn g).Perm (g i :: ((List.finRange r).erase i).map g) := by
  rw [List.ofFn_eq_map]
  have := (List.perm_cons_erase (List.mem_finRange i)).map g
  simpa using this

lemma ofFn_update_perm {r : ℕ} (g : Fin r → ℚ) (i : Fin r) (v : ℚ) :
    (List.ofFn (Function.update g i v)).Perm (v :: ((List.finRange r).erase i).map g) := by
  refine (ofFn_perm_erase _ i).trans ?_
  rw [Function.update_self]
  refine List.Perm.cons _ (List.Perm.of_eq (List.map_congr_left fun j hj => ?_))
  have hji : j ≠ i := ((List.nodup_finRange r).mem_erase_iff.1 hj).1
  rw [Function.update_of_ne hji]

/-- A sorted list whose elements are values of `g`, containing the least value `g i`, starts with `g i`. -/
lemma head_of_sorted {r : ℕ} {g : Fin r → ℚ} {i : Fin r} (hmin : ∀ t, g i ≤ g t) {S : List ℚ}
    (hS : S.Pairwise (· ≤ ·)) (hp : S.Perm (List.ofFn g)) : S = g i :: S.tail := by
  rcases S with _ | ⟨a, S'⟩
  · exact absurd (hp.symm.subset (List.mem_ofFn.2 ⟨i, rfl⟩)) (by simp)
  · have ha : a ∈ List.ofFn g := hp.subset (by simp)
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ha
    have hi : g i ∈ (g t :: S') := hp.symm.subset (List.mem_ofFn.2 ⟨i, rfl⟩)
    have : g t = g i := by
      rcases List.mem_cons.1 hi with h | h
      · exact h.symm
      · exact le_antisymm (List.rel_of_pairwise_cons hS h) (hmin t)
    rw [this]; rfl

/-- **Value of the small `D̃` sort**: `−|ρ|` sorted increasingly, `ρ = l − L·dtShift` (the list `s` of `totDtC`). -/
theorem dtSortSmallC_val (k : ℕ) {L : ℚ} (hL : 0 < L) (l : Fin (k + 2) → ℚ) :
    (dtSortSmallC k L l).val = List.ofFn ((fun t => -|l t - L * dtShift k L l t|) ∘
      Tuple.sort (fun t => -|l t - L * dtShift k L l t|)) := by
  set X : Fin (k + 2) → ℚ := fun t => l t / L with hX
  set k0 : Fin (k + 2) → ℤ := fun t => round (X t) with hk0
  set ρ0 : Fin (k + 2) → ℚ := fun t => X t - k0 t with hρ0
  set g : Fin (k + 2) → ℚ := fun t => -|l t - L * k0 t| with hg
  have habs : ∀ (t : Fin (k + 2)) (z : ℚ), |l t - L * z| = L * |X t - z| := fun t z => by
    rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]; congr 1; simp only [hX]; field_simp
  have hgρ : ∀ t, g t = -(L * |ρ0 t|) := fun t => by simp only [hg, hρ0]; rw [habs]
  -- the bucket output
  obtain ⟨hp0, hs0⟩ := dtBucketC_val (List.ofFn X)
  set S0 := (dtBucketC (List.ofFn X)).val with hS0
  set S := S0.map fun y => L * (y - 1 / 2) with hSdef
  have hSs : S.Pairwise (· ≤ ·) := by
    rw [hSdef, List.pairwise_map]; exact hs0.imp fun h => by nlinarith
  have hSp : S.Perm (List.ofFn g) := by
    refine (hp0.map _).trans (List.Perm.of_eq ?_)
    rw [List.map_map, List.map_ofFn]
    congr 1; funext t
    simp only [Function.comp_apply, hgρ, hρ0, hk0, rres]
    ring
  have hval : (dtSortSmallC k L l).val =
      if Even (∑ t, round (l t / L)) then S else (-L - S.headD 0) :: S.tail := by
    simp only [dtSortSmallC, val_bind, val_pure, hSdef, hS0, hX]
  rw [hval]
  set i := Tuple.sort (fun t => |ρ0 t|) (Fin.last (k + 1)) with hi
  have hdef : dtShift k L l = if Even (∑ t, k0 t) then k0
      else Function.update k0 i (k0 i + if ρ0 i < 0 then -1 else 1) := rfl
  have hhalf : ∀ t, |ρ0 t| ≤ 1 / 2 := fun t => by simp only [hρ0, hk0]; exact abs_sub_round (X t)
  by_cases he : Even (∑ t, round (l t / L))
  · have he' : Even (∑ t, k0 t) := he
    rw [if_pos he]
    have hfun : (fun t => -|l t - L * dtShift k L l t|) = g := by
      funext t; rw [hdef, if_pos he']
    rw [hfun]
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) hSs ?_ ?_
    · rw [List.pairwise_ofFn]; intro a b hab; exact Tuple.monotone_sort _ hab.le
    · exact hSp.trans ((Tuple.sort g).ofFn_comp_perm g).symm
  · have he' : ¬ Even (∑ t, k0 t) := he
    rw [if_neg he]
    have hmax : ∀ t, |ρ0 t| ≤ |ρ0 i| := fun t => by
      have := Tuple.monotone_sort (fun t => |ρ0 t|) (Fin.le_last ((Tuple.sort fun t => |ρ0 t|).symm t))
      simpa [Function.comp_apply] using this
    have hmin : ∀ t, g i ≤ g t := fun t => by rw [hgρ, hgρ]; nlinarith [hmax t]
    have hiv : |X i - ((k0 i + if ρ0 i < 0 then -1 else 1 : ℤ) : ℚ)| = 1 - |ρ0 i| := by
      have h1 := hhalf i
      simp only [hρ0] at h1 ⊢
      split_ifs with hneg
      · push_cast
        rw [abs_of_neg hneg] at h1 ⊢
        rw [abs_of_nonneg (by linarith)]; ring
      · push_cast
        rw [abs_of_nonneg (not_lt.1 hneg)] at h1 ⊢
        rw [abs_of_nonpos (by linarith)]; ring
    have hfun : (fun t => -|l t - L * dtShift k L l t|) = Function.update g i (-L - g i) := by
      funext t
      rw [hdef, if_neg he']
      by_cases hti : t = i
      · subst hti
        rw [Function.update_self, Function.update_self, habs, hiv, hgρ]; ring
      · rw [Function.update_of_ne hti, Function.update_of_ne hti]
    rw [hfun]
    have hhead := head_of_sorted hmin hSs hSp
    have hhd : S.headD 0 = g i := by rw [hhead]; rfl
    rw [hhd]
    refine List.Perm.eq_of_pairwise' (r := fun x y : ℚ => x ≤ y) ?_ ?_ ?_
    · have hst : S.tail.Pairwise (· ≤ ·) := hSs.sublist (List.tail_sublist S)
      have hge : ∀ x ∈ S.tail, g i ≤ x := by
        intro x hx
        have h2 : (g i :: S.tail).Pairwise (· ≤ ·) := hhead ▸ hSs
        exact List.rel_of_pairwise_cons h2 hx
      refine List.pairwise_cons.2 ⟨fun x hx => ?_, hst⟩
      have := hge x hx
      have h3 : -L - g i ≤ g i := by rw [hgρ]; nlinarith [hhalf i]
      linarith
    · rw [List.pairwise_ofFn]; intro a b hab; exact Tuple.monotone_sort _ hab.le
    · refine List.Perm.trans ?_ ((Tuple.sort _).ofFn_comp_perm _).symm
      refine List.Perm.trans ?_ (ofFn_update_perm g i _).symm
      refine List.Perm.cons _ ?_
      have h1 : (g i :: S.tail).Perm (g i :: ((List.finRange (k + 2)).erase i).map g) :=
        (hhead ▸ hSp).trans (ofFn_perm_erase g i)
      exact h1.cons_inv

/-- The sort of `−|ρ|` for `D̃`: the small sort if the test passes, else merge sort. -/
def dtSel (k : ℕ) (L : ℚ) (l : Fin (k + 2) → ℚ) : Costed (List ℚ) :=
  if smallT L l (k + 3) then dtSortSmallC k L l
  else msortC (List.ofFn fun t => -|l t - L * dtShift k L l t|)

/-- **Total of `D̃_{k+2}`** with the bucket merge for small folds (else merge sort of `−|ρ|`). -/
def totDtC2 (k : ℕ) (p : Option (Fin (k + 2)) → ℤ) : Costed (Option (Fin (k + 2)) → ℤ) := do
  tick (8 * k + 20)
  let L := levDt k p
  let l := lamOf (ωD k) (fun j => p (some j))
  let ρ : Fin (k + 2) → ℚ := fun t => l t - L * dtShift k L l t
  tick (3 * k + 6)
  let s ← dtSel k L l
  tick (8 * k + 20)
  let sF := listF s (k + 2)
  let μ := if Even (univ.filter fun t => 0 < ρ t).card then sF
    else Function.update sF (Fin.last (k + 1)) (-(sF (Fin.last (k + 1))))
  pure fun j => ⌊totAff (ωDt k) (dDt k) p L (l - μ) j⌋

lemma dtSel_val (k : ℕ) (L : ℚ) (l : Fin (k + 2) → ℚ) :
    (dtSel k L l).val = (msortC (List.ofFn fun t => -|l t - L * dtShift k L l t|)).val := by
  unfold dtSel
  split_ifs with h
  · rw [msortC_ofFn, dtSortSmallC_val k h.1]
  · rfl

theorem totDtC2_val (k : ℕ) (p : Option (Fin (k + 2)) → ℤ) : (totDtC2 k p).val = (totDtC k p).val := by
  simp only [totDtC2, totDtC, val_bind, val_tick, val_pure, dtSel_val]

/-! ### Step counts -/

/-- Common bound of the refined affine totals on a block of size `m`. -/
def TB2 (m : ℕ) : ℕ := 400 * (m + 2) + 2 * nlg (m + 2)

lemma atSel_cost_small (n : ℕ) (L : ℚ) (l : Fin (n + 1) → ℚ) (h : smallT L l (n + 1)) :
    (atSel n L l).cost ≤ 115 * (n + 1) + 5 := by
  unfold atSel
  rw [if_pos h]
  have hR : (runsOf (List.ofFn fun t => l t / L)).length ≤ 5 := by
    have := (runsOf_spec (List.ofFn fun t => l t / L)).2.2.1
    have := h.2.1; omega
  exact bucketC_cost_small (fun t => l t / L) hR (by exact_mod_cast h.2.2)

lemma atSel_cost (n : ℕ) (L : ℚ) (l : Fin (n + 1) → ℚ) :
    (atSel n L l).cost ≤ 115 * (n + 1) + 5 + 2 * (n + 1) * (Nat.log 2 (n + 1) + 1) := by
  by_cases h : smallT L l (n + 1)
  · have := atSel_cost_small n L l h; omega
  · unfold atSel
    rw [if_neg h]
    have hm := msortC_cost (List.ofFn fun t => frac (l t / L))
    rw [List.length_ofFn] at hm
    omega

lemma dtSel_cost_small (k : ℕ) (L : ℚ) (l : Fin (k + 2) → ℚ) (h : smallT L l (k + 3)) :
    (dtSel k L l).cost ≤ 232 * k + 712 := by
  unfold dtSel
  rw [if_pos h]
  have hb := dtBucketC_cost_small (fun t => l t / L) (k + 3) (by omega) h.2.1 (by exact_mod_cast h.2.2)
  simp only [dtSortSmallC, cost_bind, cost_tick, cost_pure, val_tick]
  omega

lemma dtSel_cost (k : ℕ) (L : ℚ) (l : Fin (k + 2) → ℚ) :
    (dtSel k L l).cost ≤ 232 * k + 712 + 2 * (k + 2) * (Nat.log 2 (k + 2) + 1) := by
  by_cases h : smallT L l (k + 3)
  · have := dtSel_cost_small k L l h; omega
  · unfold dtSel
    rw [if_neg h]
    have hm := msortC_cost (List.ofFn fun t => -|l t - L * dtShift k L l t|)
    rw [List.length_ofFn] at hm
    omega

lemma totAtC2_cost_eq (n : ℕ) (p : Option (Fin n) → ℤ) :
    (totAtC2 n p).cost = 16 * n + 23 + (atSel n (levAt n p) (lamAt n p)).cost := by
  simp only [totAtC2, cost_bind, cost_tick, cost_pure, val_tick]; ring

lemma totDtC2_cost_eq (k : ℕ) (p : Option (Fin (k + 2)) → ℤ) :
    (totDtC2 k p).cost = 19 * k + 46 + (dtSel k (levDt k p) (lamOf (ωD k) (fun j => p (some j)))).cost := by
  simp only [totDtC2, cost_bind, cost_tick, cost_pure, val_tick]; ring

lemma totAtC2_le (m : ℕ) (p : Option (Fin (m - 1)) → ℤ) : (totAtC2 (m - 1) p).cost ≤ TB2 m := by
  rw [totAtC2_cost_eq]
  have h1 := atSel_cost (m - 1) (levAt (m - 1) p) (lamAt (m - 1) p)
  have h := nlg_mono (show m - 1 + 1 ≤ m + 2 by omega)
  unfold nlg at h; unfold TB2 nlg
  have h2 : 2 * (m - 1 + 1) * (Nat.log 2 (m - 1 + 1) + 1) ≤ 2 * ((m + 2) * (Nat.log 2 (m + 2) + 1)) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h
  omega

lemma totDtC2_le (m : ℕ) (p : Option (Fin (m - 3 + 2)) → ℤ) : (totDtC2 (m - 3) p).cost ≤ TB2 m := by
  rw [totDtC2_cost_eq]
  have h1 := dtSel_cost (m - 3) (levDt (m - 3) p) (lamOf (ωD (m - 3)) (fun j => p (some j)))
  have h := nlg_mono (show m - 3 + 2 ≤ m + 2 by omega)
  unfold nlg at h; unfold TB2 nlg
  have h2 : 2 * (m - 3 + 2) * (Nat.log 2 (m - 3 + 2) + 1) ≤ 2 * ((m + 2) * (Nat.log 2 (m + 2) + 1)) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h
  omega

lemma totAtC2_small (m : ℕ) (p : Option (Fin (m - 1)) → ℤ)
    (h : smallT (levAt (m - 1) p) (lamAt (m - 1) p) (m - 1 + 1)) : (totAtC2 (m - 1) p).cost ≤ 400 * (m + 2) := by
  rw [totAtC2_cost_eq]
  have := atSel_cost_small (m - 1) _ _ h; omega

lemma totDtC2_small (m : ℕ) (p : Option (Fin (m - 3 + 2)) → ℤ)
    (h : smallT (levDt (m - 3) p) (lamOf (ωD (m - 3)) (fun j => p (some j))) (m - 3 + 3)) :
    (totDtC2 (m - 3) p).cost ≤ 400 * (m + 2) := by
  rw [totDtC2_cost_eq]
  have := dtSel_cost_small (m - 3) _ _ h; omega

end QuiverMutation.SimpleDesc.EvictSort5

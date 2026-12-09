import QuiverMutation.FPSTDec.Batch
import QuiverMutation.FPSTDec.GridSym

/-!
# The square-grid quiver `B₀` and its stage lemmas

Notes: `docs/formalization-survey/fpdec/THEOREM-S-PLAN.md` §E; astraprover's proof
(`docs/prover-prompts-2026-12-08/P1-PROOF.md` §2–3).

The box `[1, p] × [1, q]` is identified with `Fin (p * q)` (`crd`, `ofBox`). `gridBs p q c` is the square grid
quiver in which the vertices `(i, j)` with `i + j ≡ c (mod 2)` are horizontal sources and vertical sinks
(`B₀ = gridBs p q 0`, `B_t = gridBs p q t = (-1)^t B₀`). `cls p q c` lists the vertices of parity `c`.

* `mutateSeq_batch`: simultaneous mutation formula for a list of pairwise non-adjacent vertices.
* **`trop_stage`**: the tropical map of the stage `t → t + 1` is the batch map `bat p q t true` of `GridDyn`.
* **`mut_stage`**: mutating the parity class `c` of `gridBs c` gives `gridBs (c + 1)`.
* **`relabel_Ri`**: the reflection `R_i` relabels `gridBs c` to `gridBs (c + p + 1)`.
-/

namespace QuiverMutation.FPSTDec

open Finset QuiverMutation

/-! ### Simultaneous mutation of non-adjacent vertices -/

section batch

variable {n : ℕ}

lemma mutateSeq_cons' (k : Fin n) (ks : List (Fin n)) (B : Mat n) :
    mutateSeq (k :: ks) B = mutateSeq ks (mutate k B) := rfl

theorem mutateSeq_batch {B : Mat n} (hB : IsSkew B) :
    ∀ (ks : List (Fin n)), ks.Nodup → (∀ k ∈ ks, ∀ k' ∈ ks, B k k' = 0) →
      ∀ i j, mutateSeq ks B i j = if i ∈ ks ∨ j ∈ ks then -B i j
        else B i j + (ks.map fun k => pos (B i k) * pos (B k j) - pos (-B i k) * pos (-B k j)).sum
  | [], _, _, i, j => by simp [mutateSeq]
  | k :: ks, hnd, h0, i, j => by
    have hk : k ∉ ks := (List.nodup_cons.mp hnd).1
    have hnd' : ks.Nodup := (List.nodup_cons.mp hnd).2
    have hB1 : IsSkew (mutate k B) := mutate_isSkew hB
    have hrow : ∀ k' ∈ ks, ∀ v, mutate k B k' v = B k' v := fun k' hk' v =>
      mutate_row_eq hB (fun h => hk (by rw [← h]; exact hk'))
        (h0 k' (List.mem_cons_of_mem _ hk') k (List.mem_cons_self)) v
    have hcol : ∀ k' ∈ ks, ∀ v, mutate k B v k' = B v k' := fun k' hk' v => by
      rw [hB1 k' v, hrow k' hk' v, hB v k', neg_neg]
    have h0' : ∀ a ∈ ks, ∀ b ∈ ks, mutate k B a b = 0 := fun a ha b hb => by
      rw [hrow a ha b]; exact h0 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rw [mutateSeq_cons', mutateSeq_batch hB1 ks hnd' h0' i j]
    have hmap : (ks.map fun k' => pos (mutate k B i k') * pos (mutate k B k' j) -
        pos (-mutate k B i k') * pos (-mutate k B k' j)) =
        ks.map fun k' => pos (B i k') * pos (B k' j) - pos (-B i k') * pos (-B k' j) :=
      List.map_congr_left fun k' hk' => by rw [hcol k' hk' i, hrow k' hk' j]
    rw [hmap]
    simp only [List.mem_cons, List.map_cons, List.sum_cons]
    by_cases hi : i ∈ ks
    · simp only [hi, or_true, true_or, if_true, hrow i hi j]
    by_cases hj : j ∈ ks
    · simp only [hj, or_true, if_true, hcol j hj i]
    simp only [hi, hj, or_false, if_false]
    have hz1 : ∀ v, (ks.map fun k' => pos (B k k') * pos (B k' v) - pos (-B k k') * pos (-B k' v)).sum = 0 :=
      fun v => List.sum_eq_zero fun y hy => by
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hy
        rw [h0 k List.mem_cons_self k' (List.mem_cons_of_mem _ hk')]; simp [pos]
    have hz2 : ∀ v, (ks.map fun k' => pos (B v k') * pos (B k' k) - pos (-B v k') * pos (-B k' k)).sum = 0 :=
      fun v => List.sum_eq_zero fun y hy => by
        obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hy
        rw [h0 k' (List.mem_cons_of_mem _ hk') k List.mem_cons_self]; simp [pos]
    by_cases hik : i = k
    · subst hik; simp [mutate_apply_k_left, hz1]
    by_cases hjk : j = k
    · subst hjk; simp [mutate_apply_k_right, hz2]
    simp only [hik, hjk, or_self, if_false, mutate]
    ring

/-- Filtered vertex lists. -/
def flt (S : Fin n → Prop) [DecidablePred S] : List (Fin n) := (List.finRange n).filter S

variable (S : Fin n → Prop) [DecidablePred S]

lemma flt_nodup : (flt S).Nodup := (List.nodup_finRange n).filter _

@[simp] lemma mem_flt (k : Fin n) : k ∈ flt S ↔ S k := by simp [flt]

lemma sum_flt (f : Fin n → ℤ) : ((flt S).map f).sum = ∑ k, if S k then f k else 0 := by
  rw [← List.sum_toFinset f (flt_nodup S), ← Finset.sum_filter]
  congr 1; ext k; simp

end batch

/-! ### Coordinates -/

section coords

variable (p q : ℕ)

/-- Box coordinates of a vertex of `Fin (p * q)`. -/
def crd (k : Fin (p * q)) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1.val + 1, (finProdFinEquiv.symm k).2.val + 1)

lemma crd_box (k : Fin (p * q)) : InBox p q (crd p q k) := by
  unfold InBox crd; simp only
  have h1 := (finProdFinEquiv.symm k).1.isLt
  have h2 := (finProdFinEquiv.symm k).2.isLt
  omega

/-- The vertex with given box coordinates. -/
def ofBox (v : ℕ × ℕ) (h : InBox p q v) : Fin (p * q) :=
  finProdFinEquiv (⟨v.1 - 1, by unfold InBox at h; omega⟩, ⟨v.2 - 1, by unfold InBox at h; omega⟩)

@[simp] lemma crd_ofBox (v : ℕ × ℕ) (h : InBox p q v) : crd p q (ofBox p q v h) = v := by
  have ⟨h1, _, h3, _⟩ := h
  simp only [crd, ofBox, Equiv.symm_apply_apply]
  ext <;> simp <;> omega

lemma crd_inj {k k' : Fin (p * q)} (h : crd p q k = crd p q k') : k = k' := by
  apply finProdFinEquiv.symm.injective
  simp only [crd, Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

@[simp] lemma ofBox_crd (k : Fin (p * q)) (h : InBox p q (crd p q k)) : ofBox p q (crd p q k) h = k :=
  crd_inj p q (crd_ofBox p q _ h)

lemma sum_crd_ite (v : ℕ × ℕ) (g : Fin (p * q) → ℤ) :
    (∑ k, if crd p q k = v then g k else 0) = if h : InBox p q v then g (ofBox p q v h) else 0 := by
  by_cases h : InBox p q v
  · rw [dif_pos h]
    have : ∀ k, (crd p q k = v ↔ k = ofBox p q v h) := fun k =>
      ⟨fun hk => crd_inj p q (by rw [hk, crd_ofBox]), fun hk => by rw [hk, crd_ofBox]⟩
    simp_rw [this]
    simp
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; intro hk; exact h (hk ▸ crd_box p q k)

/-- Box-supported grid function of a vector. -/
def toG (x : Fin (p * q) → ℤ) : GV := fun v => if h : InBox p q v then x (ofBox p q v h) else 0

/-- Vector of a grid function. -/
def ofG (G : GV) : Fin (p * q) → ℤ := fun k => G (crd p q k)

@[simp] lemma toG_crd (x : Fin (p * q) → ℤ) (k : Fin (p * q)) : toG p q x (crd p q k) = x k := by
  simp [toG, crd_box]

@[simp] lemma ofG_toG (x : Fin (p * q) → ℤ) : ofG p q (toG p q x) = x := funext fun k => toG_crd p q x k

lemma toG_supp (x : Fin (p * q) → ℤ) : ∀ v, ¬ InBox p q v → toG p q x v = 0 := fun _ hv => dif_neg hv

lemma toG_ofG (G : GV) (hG : ∀ v, ¬ InBox p q v → G v = 0) : toG p q (ofG p q G) = G := by
  funext v
  by_cases h : InBox p q v
  · simp [toG, h, ofG]
  · rw [toG_supp p q _ v h, hG v h]

lemma fh_true_toG (x : Fin (p * q) → ℤ) (w : ℕ × ℕ) :
    fh true (toG p q x w) = if h : InBox p q w then pos (x (ofBox p q w h)) else 0 := by
  simp only [fh, if_true, toG]; split_ifs <;> simp [pos]

lemma fh_false_toG (x : Fin (p * q) → ℤ) (w : ℕ × ℕ) :
    fh false (toG p q x w) = if h : InBox p q w then -pos (-x (ofBox p q w h)) else 0 := by
  simp only [fh, Bool.false_eq_true, if_false, toG]; split_ifs <;> simp [pos]

end coords

/-! ### The grid quivers -/

/-- Horizontal neighbours. -/
def HN (u v : ℕ × ℕ) : Prop := u.2 = v.2 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)

/-- Vertical neighbours. -/
def VN (u v : ℕ × ℕ) : Prop := u.1 = v.1 ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1)

instance (u v : ℕ × ℕ) : Decidable (HN u v) := by unfold HN; infer_instance
instance (u v : ℕ × ℕ) : Decidable (VN u v) := by unfold VN; infer_instance

/-- Entries of the grid quiver in which parity-`c` vertices are horizontal sources and vertical sinks. -/
def gB (c : ℕ) (u v : ℕ × ℕ) : ℤ :=
  if HN u v then (if (u.1 + u.2) % 2 = c % 2 then 1 else -1)
  else if VN u v then (if (u.1 + u.2) % 2 = c % 2 then -1 else 1) else 0

lemma gB_skew (c : ℕ) (u v : ℕ × ℕ) : gB c v u = -gB c u v := by
  unfold gB HN VN; split_ifs <;> omega

lemma gB_succ (c : ℕ) (u v : ℕ × ℕ) : gB (c + 1) u v = -gB c u v := by
  unfold gB HN VN; split_ifs <;> omega

lemma gB_same (c : ℕ) {u v : ℕ × ℕ} (h : (u.1 + u.2) % 2 = (v.1 + v.2) % 2) : gB c u v = 0 := by
  unfold gB HN VN; split_ifs <;> omega

lemma gB_mod (c : ℕ) (u v : ℕ × ℕ) : gB (c % 2) u v = gB c u v := by
  unfold gB; simp only [Nat.mod_mod]

/-- Vertex `u` of parity `≠ c`. -/
lemma gB_odd (c : ℕ) {u : ℕ × ℕ} (hu : (u.1 + u.2) % 2 ≠ c % 2) (v : ℕ × ℕ) :
    gB c u v = if HN u v then -1 else if VN u v then 1 else 0 := by
  unfold gB; simp only [hu, if_false]

/-- Vertex `u` of parity `c`. -/
lemma gB_even (c : ℕ) {u : ℕ × ℕ} (hu : (u.1 + u.2) % 2 = c % 2) (v : ℕ × ℕ) :
    gB c u v = if HN u v then 1 else if VN u v then -1 else 0 := by
  unfold gB; simp only [hu, if_true]

section grid

variable (p q : ℕ)

/-- The grid quiver `B_c` on `Fin (p * q)`. -/
def gridBs (c : ℕ) : Mat (p * q) := fun k l => gB c (crd p q k) (crd p q l)

lemma gridBs_skew (c : ℕ) : IsSkew (gridBs p q c) := fun i j => gB_skew c _ _

lemma gridBs_succ (c : ℕ) : gridBs p q (c + 1) = -gridBs p q c := by
  ext i j; simp [gridBs, gB_succ]

lemma gridBs_mod (c : ℕ) : gridBs p q (c % 2) = gridBs p q c := by
  ext i j; simp [gridBs, gB_mod]

/-- The parity predicate. -/
def Par (c : ℕ) (k : Fin (p * q)) : Prop := ((crd p q k).1 + (crd p q k).2) % 2 = c % 2

instance (c : ℕ) : DecidablePred (Par p q c) := fun k => by unfold Par; infer_instance

/-- The vertices of parity `c`. -/
def cls (c : ℕ) : List (Fin (p * q)) := flt (Par p q c)

lemma cls_nonadj (c c' : ℕ) : ∀ k ∈ cls p q c, ∀ k' ∈ cls p q c, gridBs p q c' k k' = 0 := by
  intro k hk k' hk'
  simp only [cls, mem_flt, Par] at hk hk'
  exact gB_same c' (by omega)

/-- Pointwise form of the stage update. -/
lemma stage_summand (c : ℕ) (w u : ℕ × ℕ) (hu1 : 1 ≤ u.1) (hu2 : 1 ≤ u.2)
    (hpar : (u.1 + u.2) % 2 ≠ c % 2) (z : ℤ) :
    (if (w.1 + w.2) % 2 = c % 2 then pos z * pos (gB c w u) - pos (-z) * pos (-gB c w u) else 0) =
    (if w = (u.1 - 1, u.2) then pos z else 0) + (if w = (u.1 + 1, u.2) then pos z else 0) +
    (if w = (u.1, u.2 - 1) then -pos (-z) else 0) + (if w = (u.1, u.2 + 1) then -pos (-z) else 0) := by
  obtain ⟨w1, w2⟩ := w; obtain ⟨u1, u2⟩ := u
  simp only at hu1 hu2 hpar ⊢
  by_cases hw : (w1 + w2) % 2 = c % 2
  · rw [if_pos hw, gB_even c hw]
    simp only [HN, VN, Prod.mk.injEq]
    split_ifs <;> first | omega | simp [pos]
  · rw [if_neg hw]
    simp only [Prod.mk.injEq]
    split_ifs <;> first | omega | simp

/-- **Stage lemma (tropical).** -/
theorem trop_stage (c : ℕ) (x : Fin (p * q) → ℤ) :
    tropSeq (gridBs p q c) (cls p q c) x = ofG p q (bat p q c true (toG p q x)) := by
  rw [tropSeq_batch (gridBs_skew p q c) (cls p q c) (flt_nodup _) (cls_nonadj p q c c) x]
  funext v
  have hb := crd_box p q v
  simp only [batchMap, ofG, bat, if_pos hb]
  by_cases hv : Par p q c v
  · have hv' : v ∈ cls p q c := (mem_flt _ v).mpr hv
    simp only [Par] at hv
    rw [if_pos hv', if_pos hv, toG_crd]
  · have hv' : v ∉ cls p q c := fun h => hv ((mem_flt _ v).mp h)
    simp only [Par] at hv
    rw [if_neg hv', if_neg hv, toG_crd, cls, sum_flt]
    have hb' := hb
    obtain ⟨h1, _, h3, _⟩ := hb'
    have hs : ∀ k, (if Par p q c k then pos (x k) * pos (gridBs p q c k v) -
        pos (-x k) * pos (-gridBs p q c k v) else 0) =
        (if crd p q k = ((crd p q v).1 - 1, (crd p q v).2) then pos (x k) else 0) +
        (if crd p q k = ((crd p q v).1 + 1, (crd p q v).2) then pos (x k) else 0) +
        (if crd p q k = ((crd p q v).1, (crd p q v).2 - 1) then -pos (-x k) else 0) +
        (if crd p q k = ((crd p q v).1, (crd p q v).2 + 1) then -pos (-x k) else 0) := fun k =>
      stage_summand c (crd p q k) (crd p q v) h1 h3 hv (x k)
    simp only [hs, Finset.sum_add_distrib, sum_crd_ite, Bool.not_true, fh_true_toG, fh_false_toG]
    ring

set_option maxHeartbeats 4000000 in
/-- Pointwise form of the mutation of a class. -/
lemma mut_summand (c : ℕ) (u v w : ℕ × ℕ) (hu : (u.1 + u.2) % 2 ≠ c % 2) (hv : (v.1 + v.2) % 2 ≠ c % 2) :
    (if (w.1 + w.2) % 2 = c % 2 then
      pos (gB c u w) * pos (gB c w v) - pos (-gB c u w) * pos (-gB c w v) else 0) =
    (if w = (u.1, v.2) then
      (if (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1) ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1) then (1 : ℤ) else 0) else 0) -
    (if w = (v.1, u.2) then
      (if (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1) ∧ (v.2 = u.2 + 1 ∨ u.2 = v.2 + 1) then (1 : ℤ) else 0) else 0) := by
  obtain ⟨w1, w2⟩ := w; obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  simp only at hu hv ⊢
  by_cases hw : (w1 + w2) % 2 = c % 2
  · rw [if_pos hw, gB_odd c hu, gB_even c hw]
    simp only [HN, VN, Prod.mk.injEq]
    split_ifs <;> first | omega | simp [pos]
  · rw [if_neg hw]
    simp only [Prod.mk.injEq]
    split_ifs <;> omega

/-- **Stage lemma (mutation).** -/
theorem mut_stage (c : ℕ) : mutateSeq (cls p q c) (gridBs p q c) = gridBs p q (c + 1) := by
  ext i j
  rw [mutateSeq_batch (gridBs_skew p q c) (cls p q c) (flt_nodup _) (cls_nonadj p q c c) i j]
  by_cases h : i ∈ cls p q c ∨ j ∈ cls p q c
  · rw [if_pos h, gridBs_succ]; rfl
  · rw [if_neg h]
    simp only [cls, mem_flt, Par, not_or] at h
    rw [cls, sum_flt]
    have hbi := crd_box p q i
    have hbj := crd_box p q j
    simp only [Par, gridBs]
    rw [Finset.sum_congr rfl fun k _ => mut_summand c (crd p q i) (crd p q j) (crd p q k) h.1 h.2]
    simp only [Finset.sum_sub_distrib, sum_crd_ite]
    obtain ⟨i1, i2, i3, i4⟩ := hbi
    obtain ⟨j1, j2, j3, j4⟩ := hbj
    rw [dif_pos ⟨i1, i2, j3, j4⟩, dif_pos ⟨j1, j2, i3, i4⟩]
    rw [gB_same c (by omega), gB_same (c + 1) (by omega)]
    ring

/-! ### The reflection `R_i` -/

lemma gB_Ri (c : ℕ) {u v : ℕ × ℕ} (hu : u.1 ≤ p) (hv : v.1 ≤ p) :
    gB c (Ri p u) (Ri p v) = gB (c + p + 1) u v := by
  obtain ⟨u1, u2⟩ := u; obtain ⟨v1, v2⟩ := v
  simp only at hu hv
  unfold gB HN VN Ri; simp only
  split_ifs <;> omega

lemma Ri_Ri {v : ℕ × ℕ} (h : v.1 ≤ p + 1) : Ri p (Ri p v) = v := by
  obtain ⟨v1, v2⟩ := v; simp only at h; unfold Ri; ext <;> simp; omega

/-- `R_i` as a permutation of `Fin (p * q)`. -/
def RiP : Equiv.Perm (Fin (p * q)) :=
  Function.Involutive.toPerm (fun k => ofBox p q (Ri p (crd p q k)) (inBox_Ri.mpr (crd_box p q k))) (by
    intro k
    apply crd_inj p q
    simp only [crd_ofBox]
    exact Ri_Ri p (by have := crd_box p q k; unfold InBox at this; omega))

@[simp] lemma crd_RiP (k : Fin (p * q)) : crd p q (RiP p q k) = Ri p (crd p q k) := by
  simp [RiP]

lemma RiP_symm : (RiP p q).symm = RiP p q := by
  simp [RiP]

/-- **Relabelling by `R_i`.** -/
theorem relabel_Ri (c : ℕ) : relabel (RiP p q) (gridBs p q c) = gridBs p q (c + p + 1) := by
  ext k l
  simp only [relabel, Matrix.submatrix_apply, gridBs, crd_RiP]
  have hk := crd_box p q k; have hl := crd_box p q l
  unfold InBox at hk hl
  exact gB_Ri p c hk.2.1 hl.2.1

end grid

end QuiverMutation.FPSTDec

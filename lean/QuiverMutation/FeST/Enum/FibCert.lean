import QuiverMutation.FeST.Enum.Code
import QuiverMutation.FeST.FibSys

/-!
# Fibre-system certificates for block decomposability (SURF4)

A list of triangles, each given by three fibres (lists of vertices `< n`), is checked by `fibOK` to be a
fibre system (`FeST/FibSys.lean`) whose matrix is `dec n c`; then `dec n c` is block-decomposable
(`decomposable_of_fibOK`).  Fibres of size two encode self-folded triangles (blocks III, IV, V).
-/

namespace QuiverMutation.FeST.Enum

open QuiverMutation QuiverMutation.FeST QuiverMutation.FeST.Cert

/-- A triangle given by its three fibres. -/
abbrev Tri := List ℕ × List ℕ × List ℕ

/-- Fibre `i` of a triangle. -/
def Tri.fib (t : Tri) (i : Fin 3) : List ℕ := if i.1 = 0 then t.1 else if i.1 = 1 then t.2.1 else t.2.2

/-- Indicator of list membership. -/
def inL (v : ℕ) (L : List ℕ) : ℤ := if v ∈ L then 1 else 0

/-- The contribution of a triangle to entry `(v, w)`. -/
def triEnt (t : Tri) (v w : ℕ) : ℤ :=
  ∑ i : Fin 3, (inL v (t.fib i) * inL w (t.fib (i + 1)) - inL w (t.fib i) * inL v (t.fib (i + 1)))

/-- `v` occurs in the triangle. -/
def occ (v : ℕ) (t : Tri) : Bool := decide (v ∈ t.1) || decide (v ∈ t.2.1) || decide (v ∈ t.2.2)

/-- Fibres: duplicate-free, vertices `< n`, length `≤ 2`, pairwise disjoint. -/
def triWF (n : ℕ) (t : Tri) : Bool :=
  (List.finRange 3).all (fun i => decide (t.fib i).Nodup && (t.fib i).all (· < n) && decide ((t.fib i).length ≤ 2)) &&
  (List.finRange 3).all (fun i => (List.finRange 3).all (fun i' =>
    decide (i = i') || (t.fib i).all (fun v => !(decide (v ∈ t.fib i')))))

/-- Number of triangles containing `v`. -/
def cnt (ts : List Tri) (v : ℕ) : ℕ := (ts.filter (occ v)).length

/-- The fibre-system check. -/
def fibOK (n c : ℕ) (ts : List Tri) : Bool :=
  ts.all (triWF n) &&
  allBelow n (fun v => decide (cnt ts v ≤ 2) &&
    (decide (cnt ts v ≤ 1) || ts.all (fun t => (List.finRange 3).all (fun i =>
      !(decide (v ∈ t.fib i)) || decide (t.fib i = [v]))))) &&
  allBelow n (fun v => allBelow n (fun w => decide ((ts.map (fun t => triEnt t v w)).sum = ent n c v w)))

lemma cnt_eq_sum (ts : List Tri) (v : ℕ) :
    cnt ts v = ∑ i : Fin ts.length, (if occ v ts[i.1] = true then 1 else 0) := by
  rw [Fin.sum_univ_fun_getElem ts (fun t => if occ v t = true then 1 else 0)]
  unfold cnt
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs with h <;> simp [ih]; omega

lemma cnt_ge_three {ts : List Tri} {v : ℕ} {a b c : ℕ} (ha : a < ts.length) (hb : b < ts.length)
    (hc : c < ts.length) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hva : occ v ts[a] = true) (hvb : occ v ts[b] = true) (hvc : occ v ts[c] = true) : 3 ≤ cnt ts v := by
  rw [cnt_eq_sum]
  let s : Finset (Fin ts.length) := {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩}
  have hs : s.card = 3 := by
    simp only [s]
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
      Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega), Finset.card_singleton]
  have h1 : ∑ i ∈ s, (if occ v ts[i.1] = true then 1 else 0) = 3 := by
    rw [← hs, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp [hva, hvb, hvc]
  rw [← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

lemma cnt_ge_two {ts : List Tri} {v : ℕ} {a b : ℕ} (ha : a < ts.length) (hb : b < ts.length) (hab : a ≠ b)
    (hva : occ v ts[a] = true) (hvb : occ v ts[b] = true) : 2 ≤ cnt ts v := by
  rw [cnt_eq_sum]
  let s : Finset (Fin ts.length) := {⟨a, ha⟩, ⟨b, hb⟩}
  have hs : s.card = 2 := by
    simp only [s]
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega), Finset.card_singleton]
  have h1 : ∑ i ∈ s, (if occ v ts[i.1] = true then 1 else 0) = 2 := by
    rw [← hs, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [hva, hvb]
  rw [← h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- The fibre system of a certified triangle list. -/
noncomputable def fibOfCert (n c : ℕ) (ts : List Tri) (h : fibOK n c ts = true) : FibSys (Fin n) where
  J := Fin ts.length
  F j i := Finset.univ.filter (fun v : Fin n => v.1 ∈ ts[j.1].fib i)
  card_le j i := by
    simp only [fibOK, Bool.and_eq_true, List.all_eq_true] at h
    have hw := h.1.1 ts[j.1] (List.getElem_mem _)
    simp only [triWF, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at hw
    have hl := (hw.1 i).2
    calc (Finset.univ.filter (fun v : Fin n => v.1 ∈ ts[j.1].fib i)).card
        ≤ (ts[j.1].fib i).toFinset.card := by
          rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
          exact Finset.card_le_card (fun x hx => by simp at hx ⊢; obtain ⟨a, ha, rfl⟩ := hx; exact ha)
      _ ≤ (ts[j.1].fib i).length := List.toFinset_card_le _
      _ ≤ 2 := hl
  disj j i i' hii' := by
    simp only [fibOK, Bool.and_eq_true, List.all_eq_true] at h
    have hw := h.1.1 ts[j.1] (List.getElem_mem _)
    simp only [triWF, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    rcases hw.2 i i' with h' | h'
    · exact hii' h'
    · have := h' v.1 hv; simp [hv'] at this
  single j j' i i' v hjj' hv hv' := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    simp only [fibOK, Bool.and_eq_true, List.all_eq_true] at h
    have hc := (allBelow_iff _ _).1 h.1.2 v.1 v.2
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      true_implies, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    have occ_of : ∀ (k : Fin ts.length) (l : Fin 3), v.1 ∈ ts[k.1].fib l → occ v.1 ts[k.1] = true := by
      intro k l hl
      simp only [occ, Bool.or_eq_true, decide_eq_true_eq]
      fin_cases l <;> simp_all [Tri.fib]
    have h2 := cnt_ge_two j.2 j'.2 (fun e => hjj' (Fin.ext e)) (occ_of j i hv) (occ_of j' i' hv')
    rcases hc.2 with h1 | h1
    · omega
    · have := h1 ts[j.1] (List.getElem_mem _) i
      rcases this with h3 | h3
      · exact absurd hv h3
      · rw [h3]
        rw [Finset.card_eq_one]
        refine ⟨v, Finset.ext (fun x => ?_)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_singleton, Finset.mem_singleton,
          Fin.ext_iff]
  three j1 j2 j3 i1 i2 i3 v h12 h13 h23 hv1 hv2 hv3 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2 hv3
    simp only [fibOK, Bool.and_eq_true, List.all_eq_true] at h
    have hc := (allBelow_iff _ _).1 h.1.2 v.1 v.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have occ_of : ∀ (k : Fin ts.length) (l : Fin 3), v.1 ∈ ts[k.1].fib l → occ v.1 ts[k.1] = true := by
      intro k l hl
      simp only [occ, Bool.or_eq_true, decide_eq_true_eq]
      fin_cases l <;> simp_all [Tri.fib]
    have := cnt_ge_three j1.2 j2.2 j3.2 (fun e => h12 (Fin.ext e)) (fun e => h13 (Fin.ext e))
      (fun e => h23 (Fin.ext e)) (occ_of _ _ hv1) (occ_of _ _ hv2) (occ_of _ _ hv3)
    omega

theorem fibOfCert_mat (n c : ℕ) (ts : List Tri) (h : fibOK n c ts = true) :
    (fibOfCert n c ts h).mat = dec n c := by
  funext v w
  have h' := h
  simp only [fibOK, Bool.and_eq_true] at h'
  have hsum := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 h'.2 v.1 v.2) w.1 w.2
  simp only [decide_eq_true_eq] at hsum
  refine (Finset.sum_congr rfl (fun j _ => ?_)).trans
    ((Fin.sum_univ_fun_getElem ts (fun t => triEnt t v.1 w.1)).trans hsum)
  unfold triEnt
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [fibOfCert, ind01, inL, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Certified decomposability.** -/
theorem decomposable_of_fibOK {n c : ℕ} {ts : List Tri} (h : fibOK n c ts = true) : Decomposable (dec n c) := by
  rw [← fibOfCert_mat n c ts h]
  exact FibSys.decomposable _

end QuiverMutation.FeST.Enum

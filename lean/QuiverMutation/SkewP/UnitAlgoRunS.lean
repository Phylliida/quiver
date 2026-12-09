import QuiverMutation.SkewP.UnitCompSysS
import QuiverMutation.UnitAlgoDefs

/-!
# (SKEWP port, skew-symmetrizable) Runs of the source game

Mechanical port of `UnitAlgoRun.lean` to skew-symmetrizable `B` (symmetrizer `ds`), see `SkewP/UnitAdmS.lean`.
Guard `|b_ij| ≤ 4`, fuel `n^8 + 1`.
-/

namespace QuiverMutation.SkewP

open Matrix Costed QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.UnitAlgo

variable {n : ℕ} {ds : Fin n → ℤ}


namespace UnitAlgoS

/-! ### Ancestor-set lemmas that used skewness (from `UnitAlgoAnc.lean`) -/

lemma exists_src_in_anc {M : Mat n} {H : Finset (Fin n)} {i : Fin n} (hM : IsSymz ds M) {r : Fin n → ℕ}
    (hr : RankIn M H r) (hne : (ancSet M H i).Nonempty) :
    ∃ a ∈ ancSet M H i, ∀ j ∈ H, 0 ≤ M a j := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (ancSet M H i) r hne
  refine ⟨a, ha, fun j hj => ?_⟩
  by_contra hneg
  have hja : 0 < M j a := sz_pos_of_neg hM (not_le.1 hneg)
  have h1 := hmin j (mem_ancSet_pred ha hj hja)
  have h2 := hr j a hj (ancSet_subset ha) hja
  omega

/-- Mutation at a source `k` of `H` does not change the entries of `H` away from `k`. -/
lemma mutate_src_H {M : Mat n} (hM : IsSymz ds M) {H : Finset (Fin n)} {k : Fin n} (hk : ∀ j ∈ H, 0 ≤ M k j)
    {x y : Fin n} (hx : x ∈ H) (hy : y ∈ H) (hxk : x ≠ k) (hyk : y ≠ k) : mutate k M x y = M x y := by
  have h1 : M x k ≤ 0 := sz_nonpos_of_nonneg hM (hk x hx)
  have h2 := hk y hy
  simp only [mutate, if_neg (show ¬ (x = k ∨ y = k) by tauto)]
  rw [pos_of_nonpos' h1, pos_of_nonpos' (by omega : -M k y ≤ 0)]
  ring

lemma ancSet_mutate_subset {M : Mat n} (hM : IsSymz ds M) {H : Finset (Fin n)} {k i : Fin n} (hkH : k ∈ H)
    (hk : ∀ j ∈ H, 0 ≤ M k j) (hki : k ≠ i) (hi : i ∈ H) :
    ancSet (mutate k M) H i ⊆ (ancSet M H i).erase k := by
  refine ancSet_subset_of (fun a ha h => ?_) (fun a b hb ha h => ?_)
  · have hak : a ≠ k := by
      rintro rfl
      rw [mutate_apply_k_left] at h; have := hk i hi; omega
    rw [mutate_src_H hM hk ha hi hak (Ne.symm hki)] at h
    exact Finset.mem_erase.2 ⟨hak, mem_ancSet_base ha h⟩
  · obtain ⟨hbk, hb'⟩ := Finset.mem_erase.1 hb
    have hbH := ancSet_subset hb'
    have hak : a ≠ k := by
      rintro rfl
      rw [mutate_apply_k_left] at h; have := hk b hbH; omega
    rw [mutate_src_H hM hk ha hbH hak hbk] at h
    exact Finset.mem_erase.2 ⟨hak, mem_ancSet_pred hb' ha h⟩

/-- A legal move of the source game `(H, d)` at `M`: `k ∈ H` is a source of `H` and `M d k ≥ 0`. -/
def StepOK (H : Finset (Fin n)) (d : Fin n) (M : Mat n) (k : Fin n) : Prop :=
  k ∈ H ∧ (∀ j ∈ H, 0 ≤ M k j) ∧ 0 ≤ M d k

/-- Every move of `ks` (from `M`) is legal. -/
def ValidRun (H : Finset (Fin n)) (d : Fin n) (M : Mat n) (ks : List (Fin n)) : Prop :=
  ∀ t < ks.length, StepOK H d (mutateSeq (ks.take t) M) (ks.getD t d)

/-- The number of moves of `ks` (from `M`) with `b_dk > 0`. -/
def posCount (d : Fin n) (M : Mat n) (ks : List (Fin n)) : ℕ :=
  ((Finset.range ks.length).filter fun t => 0 < mutateSeq (ks.take t) M d (ks.getD t d)).card

section Runs

variable {H : Finset (Fin n)} {d : Fin n} {M : Mat n}

lemma validRun_nil : ValidRun H d M [] := fun t ht => absurd ht (by simp)

@[simp] lemma posCount_nil : posCount d M [] = 0 := by simp [posCount]

lemma getD_snoc (ks : List (Fin n)) (k d : Fin n) : (ks ++ [k]).getD ks.length d = k := by
  simp [List.getD_eq_getElem?_getD]

lemma validRun_snoc {ks : List (Fin n)} {k : Fin n} (h : ValidRun H d M ks)
    (hk : StepOK H d (mutateSeq ks M) k) : ValidRun H d M (ks ++ [k]) := by
  intro t ht
  simp only [List.length_append, List.length_singleton] at ht
  rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
  · rw [List.take_append_of_le_length ht.le, List.getD_append _ _ _ _ ht]; exact h t ht
  · rw [List.take_append_of_le_length le_rfl, List.take_length, getD_snoc]; exact hk

lemma posCount_snoc (ks : List (Fin n)) (k : Fin n) :
    posCount d M (ks ++ [k]) = posCount d M ks + if 0 < mutateSeq ks M d k then 1 else 0 := by
  unfold posCount
  simp only [List.length_append, List.length_singleton]
  rw [Finset.range_add_one, Finset.filter_insert]
  have hfil : ((Finset.range ks.length).filter fun t =>
        0 < mutateSeq ((ks ++ [k]).take t) M d ((ks ++ [k]).getD t d)) =
      (Finset.range ks.length).filter fun t => 0 < mutateSeq (ks.take t) M d (ks.getD t d) :=
    Finset.filter_congr fun t ht => by
      have ht' := Finset.mem_range.1 ht
      rw [List.take_append_of_le_length ht'.le, List.getD_append _ _ _ _ ht']
  rw [List.take_append_of_le_length le_rfl, List.take_length, getD_snoc, hfil]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- **A run has at most `n^8` positive steps** when the symmetrized Cartan matrix of `H` is positive definite. -/
theorem posCount_le (hd : d ∉ H) (hM : IsSymz ds M)
    (hpd : UGFinite.PosDefZ (SkewUG.DA (cartanOff (restrictM M (insert d H)) d) (dOff ds d)))
    {ks : List (Fin n)} (hv : ValidRun H d M ks) : posCount d M ks ≤ n ^ 8 := by
  classical
  set P := insert d H with hP
  have hkP : ∀ t < ks.length, ks.getD t d ∈ P := fun t ht => Finset.mem_insert_of_mem (hv t ht).1
  have hcount := source_game_countS (Bs := fun t => restrictM (mutateSeq (ks.take t) M) P)
    (k := fun t => ks.getD t d) (v := d) (T := ks.length) (restrictM_symz hM P)
    (fun t ht => by
      simp only
      rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, mutateSeq_append,
        List.getD_eq_getElem _ _ ht]
      have hk := hkP t ht
      rw [List.getD_eq_getElem _ _ ht] at hk
      exact restrictM_mutate hk)
    (fun t ht he => hd (he ▸ (hv t ht).1))
    (fun t ht j hj => by
      simp only [restrictM]
      split_ifs with h
      · exact (hv t ht).2.1 j ((Finset.mem_insert.1 h.2).resolve_left hj)
      · exact le_rfl)
    (fun t ht => by
      simp only [restrictM]
      rw [if_pos ⟨Finset.mem_insert_self _ _, hkP t ht⟩]
      exact (hv t ht).2.2)
    hpd
  refine le_trans (le_of_eq ?_) hcount
  unfold posCount
  congr 1
  refine Finset.filter_congr fun t ht => ?_
  simp only [restrictM]
  rw [if_pos ⟨Finset.mem_insert_self _ _, hkP t (Finset.mem_range.1 ht)⟩]

end Runs

/-! ### Rankings -/

lemma le_sup_rank (r : Fin n → ℕ) (a : Fin n) : r a ≤ Finset.univ.sup r :=
  Finset.le_sup (f := r) (Finset.mem_univ a)

/-- A source mutation inside `H` keeps `H` acyclic (the mutated vertex goes on top). `rank_mutate_source`
(`UnitGlue.lean`, predicate form) is proved from this. -/
lemma rankOn_mutate_src {M : Mat n} (hM : IsSymz ds M) {H : Finset (Fin n)} {r : Fin n → ℕ} (hr : RankIn M H r)
    {k : Fin n} (hk : ∀ j ∈ H, 0 ≤ M k j) :
    RankIn (mutate k M) H (Function.update r k (Finset.univ.sup r + 1)) := by
  intro a b ha hb h
  by_cases hak : a = k
  · subst hak; rw [mutate_apply_k_left] at h; have := hk b hb; omega
  by_cases hbk : b = k
  · subst hbk
    rw [Function.update_of_ne hak, Function.update_self]
    have := le_sup_rank r a; omega
  rw [Function.update_of_ne hak, Function.update_of_ne hbk]
  rw [mutate_src_H hM hk ha hb hak hbk] at h
  exact hr a b ha hb h

/-- A sink of `H ∪ {d}` extends a ranking of `H` (on top). `rank_insert_sink` (`UnitGlue.lean`, predicate form)
is proved from this. -/
lemma rankOn_insert_sink {M : Mat n} (hM : IsSymz ds M) {H : Finset (Fin n)} {r : Fin n → ℕ} (hr : RankIn M H r)
    {d : Fin n} (hd : d ∉ H) (hz : ∀ j ∈ H, M d j ≤ 0) :
    RankIn M (insert d H) (Function.update r d (Finset.univ.sup r + 1)) := by
  intro a b ha hb h
  have hdd : M d d = 0 := hM.diag d
  by_cases had : a = d
  · subst had
    rcases Finset.mem_insert.1 hb with hb | hb
    · subst hb; omega
    · have := hz b hb; omega
  have haH : a ∈ H := (Finset.mem_insert.1 ha).resolve_left had
  by_cases hbd : b = d
  · subst hbd
    rw [Function.update_of_ne had, Function.update_self]
    have := le_sup_rank r a; omega
  have hbH : b ∈ H := (Finset.mem_insert.1 hb).resolve_left hbd
  rw [Function.update_of_ne had, Function.update_of_ne hbd]
  exact hr a b haH hbH h

/-! ### Positive definiteness at the start of a game -/

/-- Two matrices that agree away from row and column `d` have the same form on vectors vanishing at `d`. -/
lemma bil_eq_of_agree {A A' : Mat n} {d : Fin n} (h : ∀ i j, i ≠ d → j ≠ d → A i j = A' i j) {y : Vec n}
    (hy : y d = 0) : bil A y y = bil A' y y := by
  rw [bil_eq_sum, bil_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i = d
  · subst hi; rw [hy]; ring
  by_cases hj : j = d
  · subst hj; rw [hy]; ring
  rw [h i j hi hj]

/-- **The Cartan matrix of an acyclic `H` is positive definite** when an admissible companion is positive definite
on vectors supported in `H`; in the form needed by `posCount_le`. `posDefZ_game` and `posDefZ_final`
(`UnitGlue.lean`) are proved from this. -/
lemma posDefZ_start {S M : Mat n} (hM : IsSymz ds M) (hadm : AdmissibleS ds S M) (hsym : ∀ i j, S i j = S j i)
    {H : Finset (Fin n)} {d : Fin n} {r : Fin n → ℕ} (hr : RankIn M H r)
    (hpd : ∀ x : Vec n, x ≠ 0 → (∀ i, i ∉ H → x i = 0) → 0 < bil S x x) :
    UGFinite.PosDefZ (SkewUG.DA (cartanOff (restrictM M (insert d H)) d) (dOff ds d)) := by
  refine posDefZ_cartanOff_ofS fun y hy hyd => ?_
  have h1 := cartan_restrict_pdS hM hadm hsym r hr hpd y hy
  rw [bil_eq_of_agree (A' := symz ds (restrictM M H)) (fun i j hi hj => ?_) hyd]
  · exact h1
  · simp only [symz, cartan, restrictM, Finset.mem_insert, hi, hj, false_or]

/-- `RadAt S v` gives positive definiteness on vectors supported away from `v`. -/
lemma pd_of_radAt {S : Mat n} (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) {v : Fin n} (hrad : RadAt S v)
    {H : Finset (Fin n)} (hv : v ∉ H) : ∀ x : Vec n, x ≠ 0 → (∀ i, i ∉ H → x i = 0) → 0 < bil S x x :=
  fun _ hx hsupp => hrad.pos hpsd hx (hsupp v hv)

end UnitAlgoS

end QuiverMutation.SkewP

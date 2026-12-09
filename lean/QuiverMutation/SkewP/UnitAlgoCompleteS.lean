import QuiverMutation.SkewP.UnitAlgoSoundS
import QuiverMutation.UnitAlgoComplete

/-!
# (SKEWP port, skew-symmetrizable) Completeness of the one-vertex extension algorithm

Mechanical port of `UnitAlgoComplete.lean` to skew-symmetrizable `B` (symmetrizer `ds`), see `SkewP/UnitAdmS.lean`.
Guard `|b_ij| ≤ 4`, fuel `n^8 + 1`.
-/

namespace QuiverMutation.SkewP

open Matrix Costed QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {ds : Fin n → ℤ}


namespace UnitAlgoS

open QuiverMutation.UnitAlgo

/-! ### Generic facts -/

lemma RankIn.mono {M : Mat n} {H H' : Finset (Fin n)} {r : Fin n → ℕ} (hr : RankIn M H r) (h : H' ⊆ H) :
    RankIn M H' r := fun a b ha hb hab => hr a b (h ha) (h hb) hab

/-- No pickable vertex, in the path form of the glue lemmas. -/
lemma hnp_of_anc {M : Mat n} {H : Finset (Fin n)} {d : Fin n}
    (h : ∀ i ∈ H, 0 < M d i → ∃ a ∈ ancSet M H i, M d a ≠ 0) :
    ∀ i, i ∈ H → 0 < M d i → ∃ k f, IsPathIn M (· ∈ H) f k ∧ 0 < k ∧ f k = i ∧ M d (f 0) ≠ 0 := by
  intro i hi hz
  obtain ⟨a, ha, hne⟩ := h i hi hz
  obtain ⟨k, f, hf, hk, hf0, hfk⟩ := ancSet_path ha hi
  exact ⟨k, f, hf, hk, hfk, by rw [hf0]; exact hne⟩

lemma hnp_of_anc_erase {M : Mat n} {v : Fin n}
    (h : ∀ i ∈ Finset.univ.erase v, 0 < M v i → ∃ a ∈ ancSet M (Finset.univ.erase v) i, M v a ≠ 0) :
    ∀ i, i ≠ v → 0 < M v i → ∃ k f, IsPathIn M (· ≠ v) f k ∧ 0 < k ∧ f k = i ∧ M v (f 0) ≠ 0 := by
  intro i hi hz
  obtain ⟨k, f, hf, hk, hfk, hne⟩ := hnp_of_anc h i (by simpa using hi) hz
  exact ⟨k, f, ⟨fun m hm => (Finset.mem_erase.1 (hf.1 m hm)).1, hf.2⟩, hk, hfk, hne⟩

lemma rankOn_erase {M : Mat n} {v : Fin n} {r : Fin n → ℕ} (hr : RankIn M (Finset.univ.erase v) r) :
    RankOn M (· ≠ v) r := fun a b ha hb hab => hr a b (by simpa using ha) (by simpa using hb) hab

lemma rankIn_erase {M : Mat n} {v : Fin n} {r : Fin n → ℕ} (hr : RankOn M (· ≠ v) r) :
    RankIn M (Finset.univ.erase v) r :=
  fun a b ha hb hab => hr a b (Finset.mem_erase.1 ha).1 (Finset.mem_erase.1 hb).1 hab

/-- **A done final or pivot game passes the check.** -/
lemma checkC_of_rank {M : Mat n} {r : Fin n → ℕ} (hr : RankIn M Finset.univ r) :
    (checkC M).val = true := by
  rw [checkC_val, decide_eq_true_eq]
  intro i j hij
  have hj : i ∈ ancSet M Finset.univ j := mem_ancSet_base (Finset.mem_univ i) hij
  have hni : i ∉ ancSet M Finset.univ i := not_mem_ancSet_self hr (Finset.mem_univ i)
  have hss : ancSet M Finset.univ i ⊂ ancSet M Finset.univ j :=
    Finset.ssubset_iff_subset_ne.2 ⟨ancSet_trans hj, fun he => hni (he ▸ hj)⟩
  have hc := Finset.card_lt_card hss
  unfold rk
  have := i.isLt
  calc n * (ancSet M Finset.univ i).card + i.val < n * (ancSet M Finset.univ i).card + n := by omega
    _ = n * ((ancSet M Finset.univ i).card + 1) := by ring
    _ ≤ n * (ancSet M Finset.univ j).card := Nat.mul_le_mul_left _ hc
    _ ≤ n * (ancSet M Finset.univ j).card + j.val := Nat.le_add_right _ _

lemma rank_done {M : Mat n} (hM : IsSymz ds M) {d : Fin n} {r : Fin n → ℕ}
    (hr : RankIn M (Finset.univ.erase d) r) (hz : ∀ j ∈ Finset.univ.erase d, M d j ≤ 0) :
    (checkC M).val = true := by
  have h := rankOn_insert_sink hM hr (Finset.notMem_erase d _) hz
  rw [Finset.insert_erase (Finset.mem_univ d)] at h
  exact checkC_of_rank h

section Complete

lemma mutateSeq_two (B : Mat n) (ms ks : List (Fin n)) :
    mutateSeq ks (mutateSeq ms B) = mutateSeq (ms ++ ks) B :=
  (mutateSeq_append ms ks B).symm

variable {B : Mat n} (hB : IsSymz ds B) (C : CompSysS ds B)
include hB C

omit hB C in
/-- On a symmetric PSD admissible companion of a skew-symmetrizable `B`: `|b_ij| ≤ 4`. -/
lemma abs_le_four_of_adm {S M : Mat n} (hM : IsSymz ds M) (hadm : AdmissibleS ds S M)
    (hsym : ∀ i j, S i j = S j i) (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) (i j : Fin n) : |M i j| ≤ 4 := by
  by_cases hij : i = j
  · subst hij; rw [hM.diag]; norm_num
  have hsq := sq_le_of_psd hsym hadm.1 hM.pos hpsd i j
  have e1 : S i j * S i j = (ds i * M i j) * (ds i * M i j) := by
    rw [← abs_mul_abs_self, hadm.2.1 i j hij, abs_mul_abs_self]
  have e2 : ds i * M i j * (ds i * M i j) = -(ds i * ds j) * (M i j * M j i) := by
    linear_combination (ds i * M i j) * hM.2 i j
  rw [e1, e2] at hsq
  have hdd : 0 < ds i * ds j := mul_pos (hM.pos i) (hM.pos j)
  have hdi := hM.pos i; have hdj := hM.pos j
  have hm : -(M i j * M j i) ≤ 4 := by nlinarith
  by_cases h0 : M i j = 0
  · rw [h0]; norm_num
  have h1 : M j i ≠ 0 := fun e => h0 ((sz_zero_iff hM i j).2 e)
  have hsgn : M i j * M j i < 0 := by
    rcases lt_or_gt_of_ne h0 with h | h
    · have := sz_pos_of_neg hM h; nlinarith
    · have := sz_neg_of_pos hM h; nlinarith
  have hab : |M i j| * |M j i| ≤ 4 := by rw [← abs_mul, abs_of_neg hsgn]; exact hm
  have : 1 ≤ |M j i| := Int.one_le_abs h1
  nlinarith [abs_nonneg (M i j)]

/-- **The guard never fires.** -/
lemma guard_all (ms : List (Fin n)) : guardOK (mutateSeq ms B) = true := by
  unfold guardOK
  rw [decide_eq_true_eq]
  intro i j
  exact abs_le_four_of_adm ((hB).mutateSeq ms) (C.adm ms) (C.sym ms) (C.psd ms) i j

/-- The hypotheses of an intermediate or final game. -/
lemma gameHyp_rad {ms : List (Fin n)} {H : Finset (Fin n)} {d w : Fin n} (hd : d ∉ H) (hw : w ∉ H)
    (hrad : RadAt (C.S ms) w) {r : Fin n → ℕ} (hr : RankIn (mutateSeq ms B) H r) :
    GameHyp ds H d (mutateSeq ms B)
      (fun ks => RadAt (C.S (ms ++ ks)) w ∧ ∃ r, RankIn (mutateSeq ks (mutateSeq ms B)) H r) where
  hd := hd
  skew := ((hB).mutateSeq ms)
  pd := posDefZ_start (((hB)).mutateSeq ms) (C.adm ms) (C.sym ms) hr (pd_of_radAt (C.psd ms) hrad hw)
  guard := fun ks _ => by rw [mutateSeq_two]; exact guard_all hB C _
  rank := fun ks h => h.2
  step := fun ks k h hk => by
    obtain ⟨hR, r', hr'⟩ := h
    obtain ⟨hkH, hsrc, -⟩ := hk
    refine ⟨?_, ?_⟩
    · rw [← List.append_assoc]
      exact C.rad _ k w (fun he => hw (he ▸ hkH)) hR
    · rw [mutateSeq_snoc]
      exact ⟨_, rankOn_mutate_src (((hB).mutateSeq ms).mutateSeq _) hr' hsrc⟩

omit hB in
lemma good_rad_nil {ms : List (Fin n)} {H : Finset (Fin n)} {w : Fin n} (hrad : RadAt (C.S ms) w)
    {r : Fin n → ℕ} (hr : RankIn (mutateSeq ms B) H r) :
    (fun ks => RadAt (C.S (ms ++ ks)) w ∧ ∃ r, RankIn (mutateSeq ks (mutateSeq ms B)) H r) [] :=
  ⟨by simpa using hrad, r, hr⟩

omit hB in
/-- The hypotheses of the pivot game. -/
lemma gameHyp_pivot (hB : IsSymz ds B) {ms : List (Fin n)} {p : Fin n} (hrad : RadAt (C.S ms) p)
    {r : Fin n → ℕ} (hr : RankIn (mutateSeq ms B) (Finset.univ.erase p) r) :
    GameHyp ds (Finset.univ.erase p) p (mutateSeq ms B)
      (fun ks => RadAt (C.S (ms ++ ks)) p ∧ DFormS ds (C.S (ms ++ ks)) (mutateSeq (ms ++ ks) B) p ∧
        ∃ r, RankIn (mutateSeq ks (mutateSeq ms B)) (Finset.univ.erase p) r) where
  hd := Finset.notMem_erase p _
  skew := ((hB).mutateSeq ms)
  pd := posDefZ_start (((hB)).mutateSeq ms) (C.adm ms) (C.sym ms) hr
    (pd_of_radAt (C.psd ms) hrad (Finset.notMem_erase p _))
  guard := fun ks _ => by rw [mutateSeq_two]; exact guard_all hB C _
  rank := fun ks h => h.2.2
  step := fun ks k h hk => by
    obtain ⟨hR, hD, r', hr'⟩ := h
    obtain ⟨hkH, hsrc, hpk⟩ := hk
    have hkp : k ≠ p := (Finset.mem_erase.1 hkH).1
    have hsk : IsSymz ds (mutateSeq (ms ++ ks) B) := ((hB).mutateSeq _)
    rw [mutateSeq_two] at hsrc hpk
    refine ⟨?_, ?_, ?_⟩
    · rw [← List.append_assoc]; exact C.rad _ k p hkp hR
    · rw [← List.append_assoc]
      refine C.dform _ p k hkp (fun j hj => ?_) hpk hD
      exact sz_nonpos_of_nonneg hsk (hsrc j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩))
    · rw [mutateSeq_snoc]
      refine ⟨_, rankOn_mutate_src (((hB).mutateSeq ms).mutateSeq _) hr' fun j hj => ?_⟩
      rw [mutateSeq_two]; exact hsrc j hj

/-- **The intermediate insertions succeed.** -/
lemma insLoop_spec (v : Fin n) :
    ∀ us I ms, (∀ x, x ≠ v → x ∈ I ∨ x ∈ us) → v ∉ I → (∀ x ∈ us, x ∉ I) → us.Nodup →
      RadAt (C.S ms) v → (∃ r, RankIn (mutateSeq ms B) I r) →
      ∃ ms', (insLoop v us I (mutateSeq ms B) ms).val = some (mutateSeq ms' B, ms') ∧ RadAt (C.S ms') v ∧
        ∃ r, RankIn (mutateSeq ms' B) (Finset.univ.erase v) r := by
  intro us
  induction us with
  | nil =>
    intro I ms hcov _ _ _ hrad ⟨r, hr⟩
    refine ⟨ms, insLoop_val_nil _ _ _ _, hrad, r, hr.mono fun x hx => ?_⟩
    have := hcov x (Finset.mem_erase.1 hx).1
    simpa using this
  | cons u us ih =>
    intro I ms hcov hvI hdisj hnd hrad ⟨r, hr⟩
    have hnd' := (List.nodup_cons.1 hnd)
    by_cases huv : u = v
    · rw [insLoop_val_skip _ _ _ _ _ _ huv]
      refine ih I ms (fun x hx => ?_) hvI (fun x hx => hdisj x (List.mem_cons_of_mem _ hx)) hnd'.2 hrad ⟨r, hr⟩
      rcases hcov x hx with h | h
      · exact Or.inl h
      · rcases List.mem_cons.1 h with h | h
        · exact absurd (h.trans huv) hx
        · exact Or.inr h
    have huI : u ∉ I := hdisj u List.mem_cons_self
    have G := gameHyp_rad hB C (d := u) huI hvI hrad hr
    have hres := gameC_spec_start (ms0 := ms) G (good_rad_nil C hrad hr)
    cases hg : (gameC I u (fuel n) (mutateSeq ms B) ms).val with
    | done M' ms' =>
      rw [hg] at hres
      obtain ⟨ks, rfl, rfl, ⟨hR, r', hr'⟩, hz⟩ := hres
      rw [insLoop_val_done _ _ _ _ _ _ huv hg, mutateSeq_two]
      have hsk : IsSymz ds (mutateSeq ks (mutateSeq ms B)) := (((hB).mutateSeq _).mutateSeq _)
      have hr2 := rankOn_insert_sink hsk hr' huI hz
      rw [mutateSeq_two] at hr2
      refine ih (insert u I) (ms ++ ks) (fun x hx => ?_) (fun h => ?_) (fun x hx h => ?_) hnd'.2 hR ⟨_, hr2⟩
      · rcases hcov x hx with h | h
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · rcases List.mem_cons.1 h with h | h
          · exact Or.inl (h ▸ Finset.mem_insert_self _ _)
          · exact Or.inr h
      · rcases Finset.mem_insert.1 h with h | h
        · exact huv h.symm
        · exact hvI h
      · rcases Finset.mem_insert.1 h with h | h
        · exact hnd'.1 (h ▸ hx)
        · exact hdisj x (List.mem_cons_of_mem _ hx) h
    | blocked M' ms' =>
      rw [hg] at hres
      obtain ⟨ks, rfl, rfl, ⟨hR, r', hr'⟩, hex, hall⟩ := hres
      rw [mutateSeq_two] at hr' hex hall
      exact absurd (intermediate_noblock (((hB)).mutateSeq _) (C.adm _) (C.sym _) (C.psd _) hR hvI
        (fun h => huv h.symm) huI hr' (hnp_of_anc hall) (by obtain ⟨i, hi, hz⟩ := hex; exact ⟨i, hi, hz⟩)) id
    | failed => rw [hg] at hres; exact hres.elim

/-- **The pivot stage succeeds after a blocked final game.** -/
lemma pivotC_complete {ms : List (Fin n)} {v : Fin n} (hrad : RadAt (C.S ms) v) {r : Fin n → ℕ}
    (hr : RankIn (mutateSeq ms B) (Finset.univ.erase v) r) (hex : ∃ i ∈ Finset.univ.erase v, 0 < mutateSeq ms B v i)
    (hall : ∀ i ∈ Finset.univ.erase v, 0 < mutateSeq ms B v i →
      ∃ a ∈ ancSet (mutateSeq ms B) (Finset.univ.erase v) i, mutateSeq ms B v a ≠ 0) :
    (pivotC (mutateSeq ms B) ms v).val = true := by
  set M := mutateSeq ms B with hM
  have hsk : IsSymz ds M := ((hB).mutateSeq _)
  obtain ⟨p, hpv, hzp, huniq, hradp, hD, r', hr'⟩ := final_block hsk (C.adm _) (C.sym _) (C.psd _) hrad
    (rankOn_erase hr) (hnp_of_anc_erase hall) (by obtain ⟨i, hi, hz⟩ := hex; exact ⟨i, by simpa using hi, hz⟩)
  -- the algorithm's pivot is `p`
  have hfind : (List.finRange n).find? (fun p => decide (p ≠ v ∧ 0 < M v p)) = some p := by
    cases hf : (List.finRange n).find? (fun p => decide (p ≠ v ∧ 0 < M v p)) with
    | none =>
      have := List.find?_eq_none.1 hf p (List.mem_finRange p)
      simp only [decide_eq_true_eq, not_and, not_lt] at this
      exact absurd (this hpv) (not_le.2 hzp)
    | some p' =>
      have h := List.find?_some hf
      simp only [decide_eq_true_eq] at h
      rw [huniq p' h.1 h.2]
  have G := gameHyp_pivot C hB hradp (rankIn_erase hr')
  have hres := gameC_spec_start (ms0 := ms) G ⟨by simpa using hradp, by simpa using hD, r', rankIn_erase hr'⟩
  cases hg : (gameC (Finset.univ.erase p) p (fuel n) M ms).val with
  | done M' ms' =>
    rw [hg] at hres
    obtain ⟨ks, rfl, rfl, ⟨-, -, r2, hr2⟩, hz⟩ := hres
    simp only [pivotC, val_bind, hfind, hg]
    exact rank_done (((hsk)).mutateSeq _) hr2 hz
  | blocked M' ms' =>
    rw [hg] at hres
    obtain ⟨ks, rfl, rfl, ⟨-, hD2, r2, hr2⟩, hex2, hall2⟩ := hres
    rw [mutateSeq_two] at hr2 hex2 hall2
    exact absurd (pivot_noblock (((hB)).mutateSeq _) (C.adm _) hD2 (rankOn_erase hr2) (hnp_of_anc_erase hall2)
      (by obtain ⟨i, hi, hz⟩ := hex2; exact ⟨i, by simpa using hi, hz⟩)) id
  | failed => rw [hg] at hres; exact hres.elim

/-- **The extension succeeds at a vertex with `RadAt`.** -/
lemma extC_complete {v : Fin n} (hv : RadAt (C.S []) v) : (extC B v).val = true := by
  obtain ⟨ms, hins, hrad, r, hr⟩ := insLoop_spec hB C v (List.finRange n) ∅ []
    (fun x _ => Or.inr (List.mem_finRange x)) (Finset.notMem_empty v) (fun x _ => Finset.notMem_empty x)
    (List.nodup_finRange n) hv ⟨fun _ => 0, fun a _ ha => absurd ha (Finset.notMem_empty a)⟩
  have hins' : (insLoop v (List.finRange n) ∅ B []).val = some (mutateSeq ms B, ms) := hins
  have G := gameHyp_rad hB C (d := v) (Finset.notMem_erase v _) (Finset.notMem_erase v _) hrad hr
  have hres := gameC_spec_start (ms0 := ms) G (good_rad_nil C hrad hr)
  cases hg : (gameC (Finset.univ.erase v) v (fuel n) (mutateSeq ms B) ms).val with
  | done M' ms' =>
    rw [hg] at hres
    obtain ⟨ks, rfl, rfl, ⟨-, r2, hr2⟩, hz⟩ := hres
    simp only [extC, val_bind, hins', hg]
    exact rank_done ((((hB).mutateSeq _).mutateSeq _)) hr2 hz
  | blocked M' ms' =>
    rw [hg] at hres
    obtain ⟨ks, rfl, rfl, ⟨hR, r2, hr2⟩, hex, hall⟩ := hres
    simp only [extC, val_bind, hins', hg]
    rw [mutateSeq_two] at hr2 hex hall ⊢
    exact pivotC_complete hB C hR hr2 hex hall
  | failed => rw [hg] at hres; exact hres.elim

end Complete

end UnitAlgoS

open UnitAlgoS

/-- **Completeness**: on an input with a companion system the algorithm answers `true`. -/
theorem decideUnitCS_complete (B : Mat n) (hB : IsSymz ds B) (C : CompSysS ds B) : (decideUnitCS B).val = true := by
  obtain ⟨v, hv⟩ := C.base
  have hg : guardOK B = true := guard_all hB C []
  rw [decideUnitCS_val, if_pos hg]
  exact List.any_eq_true.2 ⟨v, List.mem_finRange v, extC_complete hB C hv⟩

end QuiverMutation.SkewP

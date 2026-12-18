import QuiverMutation.Plane.FreeGame.Settle

/-! The one-game extension with structural tests. Adapted from the project's
`UnitAlgo` proofs; all uses of its fuelled game are in proofs only. -/
namespace QuiverMutation.Plane.FreeGame
open UnitAlgo Costed
variable {n : ℕ}
variable {B : Mat n} (hB : IsSkew B) (C : CompSys B)
include hB C

/-- **The intermediate insertions succeed.** -/
lemma settle_spec (v : Fin n) :
    ∀ us I ms, (∀ x, x ≠ v → x ∈ I ∨ x ∈ us) → v ∉ I → (∀ x ∈ us, x ∉ I) → us.Nodup →
      RadAt (C.S ms) v → (∃ r, RankIn (mutateSeq ms B) I r) →
      ∃ ms', (settle v us I (mutateSeq ms B) ms).val = some (mutateSeq ms' B, ms') ∧ RadAt (C.S ms') v ∧
        ∃ r, RankIn (mutateSeq ms' B) (Finset.univ.erase v) r := by
  intro us
  induction us with
  | nil =>
    intro I ms hcov _ _ _ hrad ⟨r, hr⟩
    refine ⟨ms, settle_val_nil _ _ _ _, hrad, r, hr.mono fun x hx => ?_⟩
    have := hcov x (Finset.mem_erase.1 hx).1
    simpa using this
  | cons u us ih =>
    intro I ms hcov hvI hdisj hnd hrad ⟨r, hr⟩
    have hnd' := (List.nodup_cons.1 hnd)
    by_cases huv : u = v
    · rw [settle_val_skip _ _ _ _ _ _ huv]
      refine ih I ms (fun x hx => ?_) hvI (fun x hx => hdisj x (List.mem_cons_of_mem _ hx)) hnd'.2 hrad ⟨r, hr⟩
      rcases hcov x hx with h | h
      · exact Or.inl h
      · rcases List.mem_cons.1 h with h | h
        · exact absurd (h.trans huv) hx
        · exact Or.inr h
    have huI : u ∉ I := hdisj u List.mem_cons_self
    have G := gameHyp_rad hB C (d := u) huI hvI hrad hr
    have hres := gameC_spec_start (ms0 := ms) G (good_rad_nil C hrad hr)
    rw [← checked_val (ready_of_rank hB C huI hvI _ hr hrad) (guard_all hB C ms)] at hres
    cases hg : (checked I u (mutateSeq ms B) ms).val with
    | done M' ms' =>
      rw [hg] at hres
      obtain ⟨ks, rfl, rfl, ⟨hR, r', hr'⟩, hz⟩ := hres
      rw [settle_val_done _ _ _ _ _ _ huv hg, mutateSeq_two]
      have hsk : IsSkew (mutateSeq ks (mutateSeq ms B)) := mutateSeq_isSkew _ (mutateSeq_isSkew _ hB)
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
      exact absurd (intermediate_noblock (mutateSeq_isSkew _ hB) (C.adm _) (C.sym _) (C.psd _) hR hvI
        (fun h => huv h.symm) huI hr' (hnp_of_anc hall) (by obtain ⟨i, hi, hz⟩ := hex; exact ⟨i, hi, hz⟩)) id
    | failed => rw [hg] at hres; exact hres.elim

/-- **The pivot stage succeeds after a blocked final game.** -/
lemma retry_complete {ms : List (Fin n)} {v : Fin n} (hrad : RadAt (C.S ms) v) {r : Fin n → ℕ}
    (hr : RankIn (mutateSeq ms B) (Finset.univ.erase v) r) (hex : ∃ i ∈ Finset.univ.erase v, 0 < mutateSeq ms B v i)
    (hall : ∀ i ∈ Finset.univ.erase v, 0 < mutateSeq ms B v i →
      ∃ a ∈ ancSet (mutateSeq ms B) (Finset.univ.erase v) i, mutateSeq ms B v a ≠ 0) :
    (retry (mutateSeq ms B) ms v).val = true := by
  set M := mutateSeq ms B with hM
  have hsk : IsSkew M := mutateSeq_isSkew _ hB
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
  have ready := ready_of_rank hB C (d:=p) (Finset.notMem_erase p _) (Finset.notMem_erase p _) _ (rankIn_erase hr') hradp
  rw [← checked_val ready (guard_all hB C ms)] at hres
  cases hg : (checked (Finset.univ.erase p) p M ms).val with
  | done M' ms' =>
    rw [hg] at hres
    obtain ⟨ks, rfl, rfl, ⟨-, -, r2, hr2⟩, hz⟩ := hres
    simp only [retry, val_bind, hfind, hg]
    exact rank_done (mutateSeq_isSkew _ hsk) hr2 hz
  | blocked M' ms' =>
    rw [hg] at hres
    obtain ⟨ks, rfl, rfl, ⟨-, hD2, r2, hr2⟩, hex2, hall2⟩ := hres
    rw [mutateSeq_two] at hr2 hex2 hall2
    exact absurd (pivot_noblock (mutateSeq_isSkew _ hB) (C.adm _) hD2 (rankOn_erase hr2) (hnp_of_anc_erase hall2)
      (by obtain ⟨i, hi, hz⟩ := hex2; exact ⟨i, by simpa using hi, hz⟩)) id
  | failed => rw [hg] at hres; exact hres.elim

/-- **The extension succeeds at a vertex with `RadAt`.** -/
lemma extendC_complete {v : Fin n} (hv : RadAt (C.S []) v) : (extendC B v).val = true := by
  obtain ⟨ms, hins, hrad, r, hr⟩ := settle_spec hB C v (List.finRange n) ∅ []
    (fun x _ => Or.inr (List.mem_finRange x)) (Finset.notMem_empty v) (fun x _ => Finset.notMem_empty x)
    (List.nodup_finRange n) hv ⟨fun _ => 0, fun a _ ha => absurd ha (Finset.notMem_empty a)⟩
  have hins' : (settle v (List.finRange n) ∅ B []).val = some (mutateSeq ms B, ms) := hins
  have G := gameHyp_rad hB C (d := v) (Finset.notMem_erase v _) (Finset.notMem_erase v _) hrad hr
  have hres := gameC_spec_start (ms0 := ms) G (good_rad_nil C hrad hr)
  have ready := ready_of_rank hB C (d:=v) (Finset.notMem_erase v _) (Finset.notMem_erase v _) _ hr hrad
  rw [← checked_val ready (guard_all hB C ms)] at hres
  cases hg : (checked (Finset.univ.erase v) v (mutateSeq ms B) ms).val with
  | done M' ms' =>
    rw [hg] at hres
    obtain ⟨ks, rfl, rfl, ⟨-, r2, hr2⟩, hz⟩ := hres
    simp only [extendC, val_bind, hins', hg]
    exact rank_done (mutateSeq_isSkew _ (mutateSeq_isSkew _ hB)) hr2 hz
  | blocked M' ms' =>
    rw [hg] at hres
    obtain ⟨ks, rfl, rfl, ⟨hR, r2, hr2⟩, hex, hall⟩ := hres
    simp only [extendC, val_bind, hins', hg]
    rw [mutateSeq_two] at hr2 hex hall ⊢
    exact retry_complete hB C hR hr2 hex hall
  | failed => rw [hg] at hres; exact hres.elim


end QuiverMutation.Plane.FreeGame

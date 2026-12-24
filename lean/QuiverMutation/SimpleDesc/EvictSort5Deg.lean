import QuiverMutation.SimpleDesc.EvictSort5Oracle

/-!
# LEVICT step 5: bounded degree in a positive semidefinite block (PHASE-PROOF Lemma 2.6)

`deg_le_four`: in a symmetric generalized Cartan matrix with positive semidefinite form, every node has at most four
neighbours (`x = 2e_l + Σ_{s∈S} e_s` over five neighbours has `Q(x) ≤ 8 − 20 + 10 < 0`). `blk_deg_le_four`: the
neighbour lists of a component of a LEVICT run have length `≤ 4` (the component is PD or affine, `pd_of_GI`,
`affData_of_affB`).
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict UGFinite Affine

variable {n : ℕ}

/-- **PHASE-PROOF Lemma 2.6**: a node of a PSD symmetric GCM has at most four neighbours. -/
theorem deg_le_four {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} (hA : GCM A)
    (hpsd : ∀ x : ι → ℤ, 0 ≤ Q A x x) (l : ι) : (univ.filter fun i => i ≠ l ∧ A l i ≠ 0).card ≤ 4 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (univ.filter fun i => i ≠ l ∧ A l i ≠ 0).card
    by omega)
  have hS : ∀ s ∈ S, s ≠ l ∧ A l s ≤ -1 := fun s hs => by
    have := (mem_filter.1 (hSsub hs)).2
    exact ⟨this.1, by have := hA.off l s (Ne.symm this.1); omega⟩
  set y : ι → ℤ := fun i => if i ∈ S then 1 else 0 with hy
  have hQey : Q A (UGFinite.e l) y ≤ -5 := by
    rw [UGFinite.Q_e_left]
    have : ∑ k, A l k * y k = ∑ k ∈ S, A l k := by
      rw [← Finset.sum_subset (subset_univ S) (fun k _ hk => by simp [hy, hk])]
      exact Finset.sum_congr rfl fun k hk => by simp [hy, hk]
    rw [this]
    calc ∑ k ∈ S, A l k ≤ ∑ _k ∈ S, (-1 : ℤ) := Finset.sum_le_sum fun k hk => (hS k hk).2
      _ = -5 := by simp [hScard]
  have hQyy : Q A y y ≤ 10 := by
    unfold Q
    have e1 : ∀ i, ∑ j, y i * A i j * y j = if i ∈ S then ∑ j ∈ S, A i j else 0 := fun i => by
      by_cases hi : i ∈ S
      · rw [if_pos hi, ← Finset.sum_subset (subset_univ S) (fun k _ hk => by simp [hy, hk])]
        exact Finset.sum_congr rfl fun k hk => by simp [hy, hk, hi]
      · rw [if_neg hi]; exact Finset.sum_eq_zero fun j _ => by simp [hy, hi]
    simp only [e1]
    rw [← Finset.sum_subset (subset_univ S) (fun k _ hk => by simp [hk])]
    calc ∑ i ∈ S, (if i ∈ S then ∑ j ∈ S, A i j else 0) = ∑ i ∈ S, ∑ j ∈ S, A i j :=
          Finset.sum_congr rfl fun i hi => if_pos hi
      _ ≤ ∑ i ∈ S, (2 : ℤ) := Finset.sum_le_sum fun i hi => by
          rw [← Finset.add_sum_erase _ _ hi, hA.diag]
          have : ∑ j ∈ S.erase i, A i j ≤ 0 :=
            Finset.sum_nonpos fun j hj => hA.off i j (Ne.symm (ne_of_mem_erase hj))
          omega
      _ = 10 := by simp [hScard]
  have hx := hpsd ((2 : ℤ) • UGFinite.e l + y)
  rw [Q_add_left, Q_add_right, Q_add_right] at hx
  have h1 : Q A ((2 : ℤ) • UGFinite.e l) ((2 : ℤ) • UGFinite.e l) = 8 := by
    rw [Q_smul_left, Q_smul_right, UGFinite.Q_e_e hA]; norm_num
  have h2 : Q A ((2 : ℤ) • UGFinite.e l) y = 2 * Q A (UGFinite.e l) y := by rw [Q_smul_left]
  have h3 : Q A y ((2 : ℤ) • UGFinite.e l) = 2 * Q A (UGFinite.e l) y := by rw [Q_smul_right, Q_symm hA]
  rw [h1, h2, h3] at hx
  omega

/-- **Bounded degree in a LEVICT block**: neighbour lists of a component have length `≤ 4`. -/
theorem blk_deg_le_four {c : Ctx n} (hc : CtxOK c) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j : Fin n}
    (hj : j ∈ A) {nb : Fin n → List (Fin n)} (hnb : NbOK c (Phase.comp c.G A j) nb) :
    ∀ l ∈ Phase.comp c.G A j, (nb l).length ≤ 4 := by
  set C := Phase.comp c.G A j with hCdef
  have hCA : C ⊆ A := Phase.comp_subset _ _ hj
  have hgcm := hc.gcmJ fun l hl => hgi.ok.inS l (hCA hl)
  have hpsd : ∀ x : C → ℤ, 0 ≤ Q (GJ c C) x x := by
    by_cases haff : ∀ l ∈ C, gb c.G b l = 0
    · have hAB : AffB (gcmOn c.G A) C (Ctx.marks C b) :=
        affine_marks c.gsym hc.diag (hc.obtA hgi.ok.inS) hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj haff
      exact (affData_of_affB hc hCA hgi.ok.inS hAB).psd
    · intro x
      by_cases hx : x = 0
      · subst hx; simp [Q]
      · exact (pd_of_GI hc hgi hj haff x hx).le
  intro l hl
  have hdeg := deg_le_four hgcm hpsd ⟨l, hl⟩
  have hnd := hnb.2 l hl
  have hsub : ((nb l).attach.map fun x => (⟨x.1, ((hnb.1 l hl x.1).1 x.2).1⟩ : C)).toFinset ⊆
      univ.filter fun i : C => i ≠ ⟨l, hl⟩ ∧ GJ c C ⟨l, hl⟩ i ≠ 0 := by
    intro i hi
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
    have := (hnb.1 l hl x.1).1 x.2
    simp only [mem_filter, mem_univ, true_and, ne_eq, Subtype.mk.injEq]
    exact ⟨this.2.1, this.2.2⟩
  have hnd' : ((nb l).attach.map fun x => (⟨x.1, ((hnb.1 l hl x.1).1 x.2).1⟩ : C)).Nodup :=
    (List.nodup_attach.2 hnd).map fun a b h => Subtype.ext (congrArg Subtype.val h : _)
  have := card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd', List.length_map, List.length_attach] at this
  omega

end QuiverMutation.SimpleDesc.EvictSort5

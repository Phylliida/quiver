import QuiverMutation.TangNP.Forms

/-!
# Tracked states: every successful word stays in the cubes (Tang §9)

Tang (hexagon:2611.00163), §9, end of "Growth away from the control and output cubes": "Track a
successful word from its initial control cube. At a control-cube state, stay in that cube for a control
mutation or enter its attached output cube at `|S| = K` for an output mutation ... Each move outside
the tracked cubes begins an excursion that must return to its entrance parent before the endpoint.
Erase it using the block argument."

* `Reach h K ρ₀ ε ρ`: row data reachable from `ρ₀` by traversals, with the sign `ε` of the current cube
  (`ε = 1`: first cube; `ε = -1`: second cube, read as the negated first one).
* `Tr`: the tracked states — control-cube states `ε • MA S ρ δ` and output-cube states
  `ε • MAO S T ρ δ` (`|S| = K`), for reachable `(ε, ρ)` and any data-data block `δ`.
* `tr_step`: a mutation at a tracked state either stays tracked or starts an excursion (growth form
  with the letter in an ordered class, and `Big` after the first move).
* **`tracked_closed`**: if a word leads from a tracked state to a matrix that is not `Big`, that matrix is
  tracked.
-/

namespace TangNP

open QuiverMutation Matrix Tang

variable {m : ℕ} {D : Type*} [DecidableEq D]

/-- Row data reachable by traversals; `ε` is the sign of the current control cube. -/
inductive Reach (h : ℤ) (K : ℕ) (ρ₀ : D → RD m) : ℤ → (D → RD m) → Prop
  | base : Reach h K ρ₀ 1 ρ₀
  | step {ε : ℤ} {ρ : D → RD m} (S : Finset (Fin m)) : S.card = K → Reach h K ρ₀ ε ρ →
      Reach h K ρ₀ (-ε) (fun r => Psi h S (ρ r))

lemma Reach.sign {h : ℤ} {K : ℕ} {ρ₀ : D → RD m} {ε : ℤ} {ρ : D → RD m}
    (hR : Reach h K ρ₀ ε ρ) : ε = 1 ∨ ε = -1 := by
  induction hR with
  | base => left; rfl
  | step _ _ _ ih => rcases ih with rfl | rfl <;> simp

/-- The tracked states. -/
def Tr (h : ℤ) (K : ℕ) (ρ₀ : D → RD m) (M : Matrix (Old m D) (Old m D) ℤ) : Prop :=
  ∃ (ε : ℤ) (ρ : D → RD m) (δ : Matrix D D ℤ) (S : Finset (Fin m)), Reach h K ρ₀ ε ρ ∧
    (M = ε • MA h K S ρ δ ∨ ∃ T, S.card = K ∧ M = ε • MAO h S T ρ δ)

/-- The hypotheses of the excursion lemma at `M` for the letter `k`. -/
def ExcHyp (h : ℤ) (M : Matrix (Old m D) (Old m D) ℤ) (k : V m) : Prop :=
  ∃ (ε : ℤ) (g : GS (V m)), (ε = 1 ∨ ε = -1) ∧ g.Holds (ε • princ M) ∧ g.μ < g.ℓ k ∧ g.ℓ k ≠ g.υ ∧
    (Big h (princ M) ∨ ∀ k', g.ℓ k' = g.ℓ k → Big h (princ (gmutate (Sum.inl k') M)))

lemma princ_MA (h : ℤ) (K : ℕ) (S : Finset (Fin m)) (ρ : D → RD m) (δ : Matrix D D ℤ) :
    princ (MA h K S ρ δ) = PA h K S := by ext x y; rfl

lemma princ_MAO (h : ℤ) (S : Finset (Fin m)) (T : Finset (Option (Fin 4))) (ρ : D → RD m)
    (δ : Matrix D D ℤ) : princ (MAO h S T ρ δ) = PAout h S T := by ext x y; rfl

lemma gmutate_smul_sign {ι : Type*} [DecidableEq ι] {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (k : ι)
    (B : Matrix ι ι ℤ) : gmutate k (ε • B) = ε • gmutate k B := by
  rcases hε with rfl | rfl
  · simp
  · simp [gmutate_neg]

lemma smul_smul_sign {ι : Type*} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (B : Matrix ι ι ℤ) :
    ε • ε • B = B := by
  rcases hε with rfl | rfl <;> simp

lemma exists_not_mem {S : Finset (Fin m)} (hS : S.card < m) : ∃ i, i ∉ S := by
  by_contra hc
  push Not at hc
  have : S = Finset.univ := Finset.eq_univ_of_forall hc
  rw [this, Finset.card_univ, Fintype.card_fin] at hS
  exact lt_irrefl _ hS

lemma exists_mem {S : Finset (Fin m)} (hS : 0 < S.card) : ∃ i, i ∈ S := Finset.card_pos.1 hS

/-- **One step from a tracked state.** -/
theorem tr_step {h : ℤ} (hh : 3 ≤ h) {K : ℕ} (hK : 1 ≤ K) (hKm : K < m) {ρ₀ : D → RD m}
    {M : Matrix (Old m D) (Old m D) ℤ} (hM : Tr h K ρ₀ M) (k : V m) :
    Tr h K ρ₀ (gmutate (Sum.inl k) M) ∨ ExcHyp h M k := by
  have hh0 : (0 : ℤ) ≤ h := by linarith
  have hh2 : (2 : ℤ) ≤ h := by linarith
  obtain ⟨ε, ρ, δ, S, hR, hM⟩ := hM
  have hε := hR.sign
  -- the control-cube case, reused below
  have hMA : ∀ (ε' : ℤ) (ρ' : D → RD m) (δ' : Matrix D D ℤ) (S' : Finset (Fin m)),
      Reach h K ρ₀ ε' ρ' → ∀ i, Tr h K ρ₀ (gmutate (Sum.inl (Sum.inl i)) (ε' • MA h K S' ρ' δ')) := by
    intro ε' ρ' δ' S' hR' i
    refine ⟨ε', ρ', δ' + D1 h S' ρ' i, tog S' i, hR', Or.inl ?_⟩
    rw [gmutate_smul_sign hR'.sign, gmutate_MA hh0]
  rcases hM with rfl | ⟨T, hS, rfl⟩
  · rcases k with i | o
    · exact Or.inl (hMA ε ρ δ S hR i)
    · by_cases hSK : S.card = K
      · left
        refine ⟨ε, ρ, δ + D2 h S ∅ ρ o, S, hR, Or.inr ⟨tog ∅ o, hSK, ?_⟩⟩
        rw [gmutate_smul_sign hε, ← MAO_empty h hSK, gmutate_MAO h S ∅ ρ δ o hh0]
      · right
        have hP : ε • princ (ε • MA h K S ρ δ) = PA h K S := by
          rw [princ_smul, princ_MA, smul_smul_sign hε]
        have hBig : ∀ k', Big h (gmutate k' (PA h K S)) →
            Big h (princ (gmutate (Sum.inl k') (ε • MA h K S ρ δ))) := by
          intro k' hk'
          rw [princ_gmutate, princ_smul, princ_MA, gmutate_smul_sign hε, big_smul h hε]
          exact hk'
        rcases lt_or_gt_of_ne hSK with hlt | hgt
        · obtain ⟨i, hi⟩ := exists_not_mem (lt_trans hlt hKm)
          refine ⟨ε, ⟨lvLt S, 0, 2, 3⟩, hε, ?_, ?_, ?_, Or.inr ?_⟩
          · show GF _ _ _ _ _; rw [hP]; exact GF_PA_lt hh2 hlt
          · rcases o with _ | j <;> simp [lvLt]
          · rcases o with _ | j <;> simp [lvLt]
          · rintro (i' | _ | j') hk'
            · rcases o with _ | j <;> simp [lvLt] at hk' <;> split_ifs at hk' <;> norm_num at hk'
            · exact hBig _ (big_PA_lt_q hh2 hlt hi)
            · exact hBig _ (big_PA_lt_clone hh2 hlt hi j')
        · obtain ⟨i, hi⟩ := exists_mem (lt_of_le_of_lt (Nat.zero_le K) hgt)
          refine ⟨ε, ⟨lvGt S, 0, 2, 3⟩, hε, ?_, ?_, ?_, Or.inr ?_⟩
          · show GF _ _ _ _ _; rw [hP]; exact GF_PA_gt hh2 hgt
          · rcases o with _ | j <;> simp [lvGt]
          · rcases o with _ | j <;> simp [lvGt]
          · rintro (i' | _ | j') hk'
            · rcases o with _ | j <;> simp [lvGt] at hk' <;> split_ifs at hk' <;> norm_num at hk'
            · exact hBig _ (big_PA_gt_q hh2 hgt hi)
            · exact hBig _ (big_PA_gt_clone hh2 hgt hi j')
  · rcases k with i | o
    · by_cases hT0 : T = ∅
      · subst hT0
        rw [MAO_empty h hS]
        exact Or.inl (hMA ε ρ δ S hR i)
      by_cases hTu : T = Finset.univ
      · subst hTu
        rw [MAO_univ hh0 hS, smul_neg, ← neg_smul]
        exact Or.inl (hMA (-ε) _ (-δ) S (Reach.step S hS hR) i)
      · right
        have hw : wt h T ≠ 0 := by
          rw [wt_eq]
          intro h0
          rcases mul_eq_zero.1 h0 with h1 | h1
          · have : h = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
            linarith
          · rcases nT_eq_zero T h1 with h2 | h2 <;> contradiction
        have hP : ε • princ (ε • MAO h S T ρ δ) = PAout h S T := by
          rw [princ_smul, princ_MAO, smul_smul_sign hε]
        obtain ⟨a, ha⟩ := exists_mem (by omega : 0 < S.card)
        obtain ⟨b, hb⟩ := exists_not_mem (by omega : S.card < m)
        have hbig : Big h (princ (ε • MAO h S T ρ δ)) := by
          rw [princ_smul, princ_MAO, big_smul h hε]
          exact big_PAout hw ha hb
        rcases lt_or_gt_of_ne hw with hneg | hpos
        · refine ⟨ε, ⟨lvNeg S T, 0, 2, 3⟩, hε, ?_, ?_, ?_, Or.inl hbig⟩
          · show GF _ _ _ _ _; rw [hP]; exact GF_PAout_neg hh S hneg
          · simp only [lvNeg]; split_ifs <;> norm_num
          · simp only [lvNeg]; split_ifs <;> norm_num
        · refine ⟨ε, ⟨lvPos S T, 0, 2, 3⟩, hε, ?_, ?_, ?_, Or.inl hbig⟩
          · show GF _ _ _ _ _; rw [hP]; exact GF_PAout_pos hh S hpos
          · simp only [lvPos]; split_ifs <;> norm_num
          · simp only [lvPos]; split_ifs <;> norm_num
    · left
      refine ⟨ε, ρ, δ + D2 h S T ρ o, S, hR, Or.inr ⟨tog T o, hS, ?_⟩⟩
      rw [gmutate_smul_sign hε, gmutate_MAO h S T ρ δ o hh0]

/-- **Tracked states are closed under successful words** (excursions erased by the block argument). -/
theorem tracked_closed {h : ℤ} (hh : 3 ≤ h) {K : ℕ} (hK : 1 ≤ K) (hKm : K < m) {ρ₀ : D → RD m}
    {E : Matrix (Old m D) (Old m D) ℤ} (hE : ¬ Big h (princ E)) :
    ∀ (n : ℕ) (w : List (V m)) (t : Matrix (Old m D) (Old m D) ℤ), w.length ≤ n →
      Tr h K ρ₀ t → GIsSkew t → run t w = E → Tr h K ρ₀ E := by
  intro n
  induction n with
  | zero =>
    intro w t hw ht _ hrun
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw)] at hrun
    rw [← hrun]; exact ht
  | succ n ih =>
    intro w t hw ht hs hrun
    rcases w with _ | ⟨k, w'⟩
    · rw [← hrun]; exact ht
    rcases tr_step hh hK hKm ht k with ht' | ⟨ε, g, hε, hG, hk1, hk2, hB⟩
    · exact ih w' _ (by simp at hw; omega) ht' (hs.gmutate _) (by rw [← hrun, run_cons])
    · obtain ⟨n', hn1, hn2, hret⟩ := excursion hε (Big h) (big_mono h) hs hG hk1 hk2 hB w'
        (by rw [hrun]; exact hE)
      refine ih ((k :: w').drop n') t ?_ ht hs ?_
      · simp only [List.length_drop, List.length_cons] at hw ⊢; omega
      · rw [← hrun]
        conv_rhs => rw [← List.take_append_drop n' (k :: w'), run_append, hret]

end TangNP

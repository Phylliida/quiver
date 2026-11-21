import QuiverMutation.BipartiteSpec

/-!
# Arborescences

If, after making a vertex the unique source, every other vertex has a unique in-neighbour, the
number of ancestors grades the quiver (`graded_of_arbor`). Reversing the arrows below the top two
levels (a move) lifts the lower levels by two, so a graded quiver becomes bipartite after finitely
many moves (`bipartite_of_graded`), and the bipartite case applies (`specOut_of_arbor`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- In an arborescence the number of ancestors is a grading. -/
theorem graded_of_arbor {A : Mat n} (hA : IsSkew A) (hac : IsAcyclic A) {z : Fin n}
    (hsrc : UniqSrc A z) (huniq : ∀ v, v ≠ z → ∀ j1 j2, 0 < A j1 v → 0 < A j2 v → j1 = j2) :
    ∃ h : Fin n → ℕ, ∀ a b, 0 < A a b → h b = h a + 1 := by
  classical
  obtain ⟨rk, hrk⟩ := exists_rank hA hac
  refine ⟨fun v => (Finset.univ.filter (fun u => u ≠ v ∧ Reach A u v)).card, fun a b hab => ?_⟩
  have hbz : b ≠ z := fun h => hsrc.1 a (h ▸ hab)
  have hab' : a ≠ b := fun h => by subst h; exact lt_irrefl _ (hrk _ _ hab)
  have heq : Finset.univ.filter (fun u => u ≠ b ∧ Reach A u b) =
      insert a (Finset.univ.filter (fun u => u ≠ a ∧ Reach A u a)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hub, hR⟩
      rcases Relation.ReflTransGen.cases_tail hR with e | ⟨j, hj1, hj2⟩
      · exact absurd e.symm hub
      · have hja := huniq b hbz j a hj2 hab
        rw [hja] at hj1
        by_cases hua : u = a
        · exact Or.inl hua
        · exact Or.inr ⟨hua, hj1⟩
    · rintro (rfl | ⟨hua, hR⟩)
      · exact ⟨hab', Relation.ReflTransGen.single hab⟩
      · refine ⟨fun h => ?_, hR.tail hab⟩
        rw [h] at hR
        exact reach_antisymm hrk hR hab
  show (Finset.univ.filter (fun u => u ≠ b ∧ Reach A u b)).card = _
  rw [heq, Finset.card_insert_of_notMem (by simp)]

/-- **Graded quivers become bipartite.** -/
theorem bipartite_of_graded {A : Mat n} (hA : IsSkew A) {h : Fin n → ℕ}
    (hgr : ∀ a b, 0 < A a b → h b = h a + 1) :
    ∃ A', MoveReach A A' ∧ ∃ P : Fin n → Bool, ∀ a b, 0 < A' a b → P a = true ∧ P b = false := by
  classical
  set M := Finset.univ.sup h
  have hle : ∀ v, h v ≤ M := fun v => Finset.le_sup (Finset.mem_univ v)
  suffices H : ∀ m (A : Mat n) (h : Fin n → ℕ), IsSkew A → (∀ a b, 0 < A a b → h b = h a + 1) →
      (∀ v, h v ≤ M) → ∑ v, (M - h v) = m →
      ∃ A', MoveReach A A' ∧ ∃ P : Fin n → Bool, ∀ a b, 0 < A' a b → P a = true ∧ P b = false from
    H _ A h hA hgr hle rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A h hA hgr hle hm
    by_cases hdone : ∀ v, M ≤ h v + 1
    · refine ⟨A, Relation.ReflTransGen.refl, fun a => decide (h a < M), fun a b hab => ?_⟩
      have := hgr a b hab
      have h1 := hle b; have h2 := hdone a; have h3 := hdone b
      constructor
      · simp only [decide_eq_true_eq]; omega
      · simp only [decide_eq_false_iff_not, not_lt]; omega
    push Not at hdone
    obtain ⟨v0, hv0⟩ := hdone
    set S : Fin n → Bool := fun v => decide (h v + 2 ≤ M) with hS
    have hSc : PredClosed A S := by
      intro i j hij hj
      simp only [hS, decide_eq_true_eq] at hj ⊢
      have := hgr i j hij; omega
    set h' : Fin n → ℕ := fun v => if S v then h v + 2 else h v with hh'
    have hgr' : ∀ a b, 0 < cutFlip S A a b → h' b = h' a + 1 := by
      intro a b hab
      by_cases hsame : S a = S b
      · simp only [cutFlip, if_pos hsame] at hab
        have := hgr a b hab
        simp only [hh', hsame]; split_ifs <;> omega
      · simp only [cutFlip, if_neg hsame] at hab
        have hba : 0 < A b a := by rw [hA a b]; exact hab
        have := hgr b a hba
        cases hSa : S a <;> cases hSb : S b <;> simp only [hSa, hSb, not_true_eq_false] at hsame
        · simp only [hh', hSa, hSb, if_true, Bool.false_eq_true, if_false]
          omega
        · simp only [hS, decide_eq_true_eq, decide_eq_false_iff_not] at hSa hSb
          omega
    have hle' : ∀ v, h' v ≤ M := fun v => by
      simp only [hh']; split_ifs with hv
      · simp only [hS, decide_eq_true_eq] at hv; omega
      · exact hle v
    have hlt : ∑ v, (M - h' v) < m := by
      rw [← hm]
      apply Finset.sum_lt_sum
      · intro v _; simp only [hh']; split_ifs <;> omega
      · refine ⟨v0, Finset.mem_univ _, ?_⟩
        have : S v0 = true := by simp only [hS, decide_eq_true_eq]; omega
        simp only [hh', this, if_true]; omega
    obtain ⟨A', h1, P, hP⟩ := ih _ hlt (cutFlip S A) h' (cutFlip_skew hA S) hgr' hle' rfl
    exact ⟨A', Relation.ReflTransGen.head ⟨S, hSc, rfl⟩ h1, P, hP⟩

/-- **The case of an arborescence.** -/
theorem specOut_of_arbor {A : Mat n} (hA : IsSkew A) (hac : IsAcyclic A) (hconn : IsConnected A)
    {σ : Equiv.Perm (Fin n)} (hσ : UpperLabelled (relabel σ A)) (hwild : IsWild (relabel σ A))
    {A1 : Mat n} {z : Fin n} (h1 : MoveReach A A1) (hsrc : UniqSrc A1 z)
    (huniq : ∀ v, v ≠ z → ∀ j1 j2, 0 < A1 j1 v → 0 < A1 j2 v → j1 = j2) :
    ∃ r, SpecOut (relabel σ A) r := by
  have hA1 := moveReach_skew hA h1
  obtain ⟨h, hgr⟩ := graded_of_arbor hA1 (moveReach_acyclic hA h1 hac) hsrc huniq
  obtain ⟨A2, h2, P, hP⟩ := bipartite_of_graded hA1 hgr
  have h12 : MoveReach A A2 := h1.trans h2
  have hA2 := moveReach_skew hA h12
  let key : Fin n → ℕ := fun v => (if P v then 0 else n) + v
  have hinj : Function.Injective key := by
    intro v w hvw
    simp only [key] at hvw
    have := v.isLt; have := w.isLt
    apply Fin.ext
    split_ifs at hvw <;> omega
  have hup2 : UpperLabelled (relabel (Tuple.sort key) A2) :=
    upper_of_key' key hinj fun v w hvw => by
      by_contra hc; push Not at hc
      have hwv : 0 < A2 w v := by rw [hA2 v w]; linarith
      obtain ⟨hPw, hPv⟩ := hP w v hwv
      simp only [key, hPw, hPv, if_true, Bool.false_eq_true, if_false] at hvw
      have := w.isLt; omega
  have hskew2 : IsSkew (relabel (Tuple.sort key) A2) := fun i j => hA2 _ _
  have hconn2 := isConnected_relabel (moveReach_connected hconn h12) (Tuple.sort key)
  have hC := coxPoly_moveReach hA h12 hσ hup2
  have hwild2 := isWild_of_coxPoly_eq hC hwild
  obtain ⟨r, hr⟩ := specOut_bipartite hskew2 hup2 (P := P ∘ Tuple.sort key)
    (fun a b hab => hP _ _ hab) hconn2 hwild2
  exact ⟨r, specOut_transfer hA h12 hσ hup2 hr⟩

end QuiverMutation

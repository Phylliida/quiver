import QuiverMutation.FlipMoves
import QuiverMutation.RingelCone

/-!
# Making a vertex the unique source (Ringel, Lemma 1)

For a connected acyclic quiver and a vertex `x`, let `J` be the set of vertices reachable from
`x`. Its complement is predecessor-closed; reversing the arrows across it enlarges the set of
vertices reachable from `x` and does not touch the arrows inside `J`. Repeating this makes `x` the
unique source (`makeSource`). The arrows inside `J` are unchanged and no new arrows end in `J`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- `x` is the unique source. -/
def UniqSrc (A : Mat n) (x : Fin n) : Prop := (∀ j, ¬ 0 < A j x) ∧ ∀ v, v ≠ x → ∃ j, 0 < A j v

lemma exists_rank {A : Mat n} (hA : IsSkew A) (hac : IsAcyclic A) :
    ∃ rk : Fin n → ℕ, ∀ a b, 0 < A a b → rk a < rk b := by
  obtain ⟨σ, hσ⟩ := hac
  refine ⟨fun v => σ.symm v, fun a b hab => ?_⟩
  by_contra hc; push Not at hc
  rcases (Fin.le_def.2 hc).lt_or_eq with h | h
  · have := hσ _ _ h
    simp only [relabel_apply, Equiv.apply_symm_apply] at this
    have := hA a b; linarith
  · have hba : b = a := σ.symm.injective (Fin.ext (by simpa using congrArg Fin.val h))
    subst hba; have := hA b b; omega

lemma rank_reach {A : Mat n} {rk : Fin n → ℕ} (hrk : ∀ a b, 0 < A a b → rk a < rk b) {a b : Fin n}
    (h : Reach A a b) : rk a ≤ rk b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (hrk _ _ hbc).le

lemma reach_antisymm {A : Mat n} {rk : Fin n → ℕ} (hrk : ∀ a b, 0 < A a b → rk a < rk b)
    {a b : Fin n} (h1 : Reach A a b) (hab : 0 < A b a) : False := by
  have := rank_reach hrk h1; have := hrk _ _ hab; omega

lemma uniqSrc_of_reach_all {A : Mat n} {rk : Fin n → ℕ} (hrk : ∀ a b, 0 < A a b → rk a < rk b)
    {x : Fin n} (h : ∀ v, Reach A x v) : UniqSrc A x := by
  refine ⟨fun j hj => reach_antisymm hrk (h j) hj, fun v hv => ?_⟩
  rcases Relation.ReflTransGen.cases_tail (h v) with e | ⟨j, -, hj⟩
  · exact absurd e hv
  · exact ⟨j, hj⟩

lemma reach_all_of_uniqSrc {A : Mat n} {rk : Fin n → ℕ} (hrk : ∀ a b, 0 < A a b → rk a < rk b)
    {x : Fin n} (h : UniqSrc A x) (v : Fin n) : Reach A x v := by
  induction hv : rk v using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    rcases eq_or_ne v x with rfl | hne
    · exact Relation.ReflTransGen.refl
    · obtain ⟨j, hj⟩ := h.2 v hne
      exact Relation.ReflTransGen.tail (ih (rk j) (hv ▸ hrk _ _ hj) j rfl) hj

/-- A connected graph has an edge leaving any proper nonempty set. -/
lemma exists_cross_edge {A : Mat n} (hconn : IsConnected A) (P : Fin n → Prop) {x w : Fin n}
    (hx : P x) (hw : ¬ P w) : ∃ u v, P u ∧ ¬ P v ∧ A u v ≠ 0 := by
  have key : ∀ c, Relation.ReflTransGen (Adj A) x c → ¬ P c → ∃ u v, P u ∧ ¬ P v ∧ A u v ≠ 0 := by
    intro c hc
    induction hc with
    | refl => intro h; exact absurd hx h
    | @tail b c _ hbc ih =>
      intro hc'
      by_cases hb : P b
      · exact ⟨b, c, hb, hc', hbc⟩
      · exact ih hb
  exact key w (hconn x w) hw

/-- **Ringel, Lemma 1.** -/
theorem makeSource {A : Mat n} (hA : IsSkew A) (hac : IsAcyclic A) (hconn : IsConnected A)
    (x : Fin n) : ∃ A', MoveReach A A' ∧
      (∀ i j, Reach A x i → Reach A x j → A' i j = A i j) ∧
      (∀ i j, Reach A x j → 0 < A' i j → 0 < A i j) ∧ UniqSrc A' x := by
  classical
  suffices H : ∀ m (A : Mat n), IsSkew A → IsAcyclic A → IsConnected A →
      (Finset.univ.filter (fun v => ¬ Reach A x v)).card = m → ∃ A', MoveReach A A' ∧
      (∀ i j, Reach A x i → Reach A x j → A' i j = A i j) ∧
      (∀ i j, Reach A x j → 0 < A' i j → 0 < A i j) ∧ ∀ v, Reach A' x v by
    obtain ⟨A', h1, h2, h3, h4⟩ := H _ A hA hac hconn rfl
    obtain ⟨rk, hrk⟩ := exists_rank (moveReach_skew hA h1) (moveReach_acyclic hA h1 hac)
    exact ⟨A', h1, h2, h3, uniqSrc_of_reach_all hrk h4⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A hA hac hconn hm
    by_cases hall : ∀ v, Reach A x v
    · exact ⟨A, Relation.ReflTransGen.refl, fun _ _ _ _ => rfl, fun _ _ _ h => h, hall⟩
    push Not at hall
    obtain ⟨w, hw⟩ := hall
    set S : Fin n → Bool := fun v => !(decide (Reach A x v)) with hSdef
    have hS : PredClosed A S := by
      intro i j hij hj
      simp only [hSdef, Bool.not_eq_true', decide_eq_false_iff_not] at hj ⊢
      exact fun hi => hj (hi.tail hij)
    set A1 := cutFlip S A
    have hSf : ∀ v, Reach A x v → S v = false := fun v hv => by simp [hSdef, hv]
    have hSt : ∀ v, ¬ Reach A x v → S v = true := fun v hv => by simp [hSdef, hv]
    have hin : ∀ i j, Reach A x i → Reach A x j → A1 i j = A i j := fun i j hi hj => by
      simp only [A1, cutFlip, hSf i hi, hSf j hj, if_true]
    have hreach1 : ∀ v, Reach A x v → Reach A1 x v := by
      intro v hv
      induction hv with
      | refl => exact Relation.ReflTransGen.refl
      | tail hab hbc ih' =>
        refine ih'.tail ?_
        rw [hin _ _ hab (hab.tail hbc)]; exact hbc
    obtain ⟨u, v, hu, hv, huv⟩ := exists_cross_edge hconn (fun v => Reach A x v)
      Relation.ReflTransGen.refl hw
    have huv' : 0 < A1 u v := by
      have hne : ¬ S u = S v := by rw [hSf u hu, hSt v hv]; decide
      simp only [A1, cutFlip, if_neg hne]
      rcases lt_or_gt_of_ne huv with h | h
      · linarith
      · exact absurd (hu.tail h) hv
    have hv1 : Reach A1 x v := (hreach1 u hu).tail huv'
    have hlt : (Finset.univ.filter (fun v => ¬ Reach A1 x v)).card < m := by
      rw [← hm]
      refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact fun h => ha (hreach1 a h)
      · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this hv1
    obtain ⟨A', h1, h2, h3, h4⟩ := ih _ hlt A1 (cutFlip_skew hA S) (isAcyclic_cutFlip hA hS hac)
      (isConnected_cutFlip hconn S) rfl
    refine ⟨A', Relation.ReflTransGen.head ⟨S, hS, rfl⟩ h1, fun i j hi hj => ?_,
      fun i j hj hij => ?_, h4⟩
    · rw [h2 i j (hreach1 i hi) (hreach1 j hj), hin i j hi hj]
    · have h5 := h3 i j (hreach1 j hj) hij
      by_cases hi : Reach A x i
      · rwa [hin i j hi hj] at h5
      · have hne : ¬ S i = S j := by rw [hSt i hi, hSf j hj]; decide
        simp only [A1, cutFlip, if_neg hne] at h5
        have : 0 < A j i := by rw [hA i j]; linarith
        exact absurd (hj.tail this) hi

end QuiverMutation

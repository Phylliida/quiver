import QuiverMutation.MakeSource

/-!
# Existence of grips (Ringel, Proposition 1)

Make a vertex `z` of degree `≥ 3` the unique source (`makeSource`). Either every other vertex has a
unique in-neighbour (an arborescence; handled by the bipartite argument), or there is a *partial
grip* (`PGrip`): a path from the unique source of degree `≥ 3` whose inner vertices have a unique
in-neighbour and whose end has a second in-neighbour (`orient_cases`).

Among all partial grips in the class of admissible changes of orientation choose one of minimal
length `t`. If some inner vertex `g r` had another way to `g t`, making `g r` the unique source would
give a shorter partial grip (`reroot`). So the minimal one is a grip (`exists_grip`). This replaces
Ringel's choice of a cycle: only the degree of the starting vertex matters.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- A partial grip of length `t`. -/
structure PGrip (A : Mat n) (t : ℕ) where
  g : ℕ → Fin n
  ht : 1 ≤ t
  src : UniqSrc A (g 0)
  deg : 3 ≤ ∑ x, |A (g 0) x|
  arrow : ∀ r, r < t → 0 < A (g r) (g (r + 1))
  inner_in : ∀ r, 0 < r → r < t → ∀ j, 0 < A j (g r) → j = g (r - 1)
  last : ∃ y, 0 < A y (g t) ∧ y ≠ g (t - 1)

section Path

variable {A : Mat n} {rk : Fin n → ℕ} (hrk : ∀ a b, 0 < A a b → rk a < rk b)
  {g : ℕ → Fin n} {t : ℕ} (harr : ∀ r, r < t → 0 < A (g r) (g (r + 1)))
include hrk harr

lemma path_rank_lt {a b : ℕ} (hab : a < b) (hb : b ≤ t) : rk (g a) < rk (g b) := by
  induction b, hab using Nat.le_induction with
  | base => exact hrk _ _ (harr a (by omega))
  | succ b hab ih => exact (ih (by omega)).trans (hrk _ _ (harr b (by omega)))

lemma path_inj {a b : ℕ} (ha : a ≤ t) (hb : b ≤ t) (h : g a = g b) : a = b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · have := path_rank_lt hrk harr h1 hb; rw [h] at this; omega
  · exact h1
  · have := path_rank_lt hrk harr h1 ha; rw [h] at this; omega

omit hrk in
lemma path_reach {a b : ℕ} (hab : a ≤ b) (hb : b ≤ t) : Reach A (g a) (g b) := by
  induction b, hab using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ b _ ih => exact (ih (by omega)).tail (harr b (by omega))

end Path

/-- Paths from the unique source through vertices with a unique in-neighbour. -/
lemma exists_path {A : Mat n} {rk : Fin n → ℕ} (hrk : ∀ a b, 0 < A a b → rk a < rk b)
    {z : Fin n} (hz : UniqSrc A z) (N : ℕ)
    (huniq : ∀ w, rk w < N → w ≠ z → ∀ j1 j2, 0 < A j1 w → 0 < A j2 w → j1 = j2) :
    ∀ u, rk u < N → ∃ s, ∃ g : ℕ → Fin n, g 0 = z ∧ g s = u ∧
      (∀ r, r < s → 0 < A (g r) (g (r + 1))) ∧
      ∀ r, 0 < r → r ≤ s → ∀ j, 0 < A j (g r) → j = g (r - 1) := by
  intro u
  induction hm : rk u using Nat.strong_induction_on generalizing u with
  | _ m ih =>
    intro hu
    rcases eq_or_ne u z with rfl | hne
    · exact ⟨0, fun _ => u, rfl, rfl, fun r hr => absurd hr (Nat.not_lt_zero _),
        fun r h0 hr => absurd hr (by omega)⟩
    · obtain ⟨p, hp⟩ := hz.2 u hne
      have hpu := hrk _ _ hp
      obtain ⟨s, g, h0, hs, harr, hin⟩ := ih (rk p) (by omega) p rfl (by omega)
      refine ⟨s + 1, fun r => if r ≤ s then g r else u, by simp [h0], by simp,
        fun r hr => ?_, fun r h0' hr j hj => ?_⟩
      · by_cases hrs : r < s
        · simp only [if_pos hrs.le, if_pos (show r + 1 ≤ s by omega)]; exact harr r hrs
        · have : r = s := by omega
          subst this
          simp only [le_refl, if_true, if_neg (show ¬ r + 1 ≤ r by omega)]
          rw [hs]; exact hp
      · by_cases hrs : r ≤ s
        · simp only [if_pos hrs] at hj ⊢
          rw [if_pos (show r - 1 ≤ s by omega)]; exact hin r h0' hrs j hj
        · have : r = s + 1 := by omega
          subst this
          simp only [if_neg hrs] at hj
          simp only [Nat.add_sub_cancel, le_refl, if_true, hs]
          exact huniq u (by omega) hne j p hj hp

/-- **The two cases.** After making a vertex `z` of degree `≥ 3` the unique source, either every
other vertex has a unique in-neighbour, or there is a partial grip. -/
theorem orient_cases {A : Mat n} (hA : IsSkew A) (hac : IsAcyclic A) (hconn : IsConnected A)
    {z : Fin n} (hz : 3 ≤ ∑ x, |A z x|) :
    ∃ A1, MoveReach A A1 ∧ UniqSrc A1 z ∧
      ((∀ v, v ≠ z → ∀ j1 j2, 0 < A1 j1 v → 0 < A1 j2 v → j1 = j2) ∨
        ∃ t, Nonempty (PGrip A1 t)) := by
  classical
  obtain ⟨A1, h1, -, -, hsrc⟩ := makeSource hA hac hconn z
  refine ⟨A1, h1, hsrc, ?_⟩
  by_cases hI : ∀ v, v ≠ z → ∀ j1 j2, 0 < A1 j1 v → 0 < A1 j2 v → j1 = j2
  · exact Or.inl hI
  right
  obtain ⟨rk, hrk⟩ := exists_rank (moveReach_skew hA h1) (moveReach_acyclic hA h1 hac)
  set Q : Fin n → Prop := fun v => v ≠ z ∧ ∃ j1 j2, 0 < A1 j1 v ∧ 0 < A1 j2 v ∧ j1 ≠ j2
  have hne : (Finset.univ.filter Q).Nonempty := by
    push Not at hI
    obtain ⟨v, hv, j1, j2, h1, h2, h3⟩ := hI
    exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, j1, j2, h1, h2, h3⟩⟩
  obtain ⟨v, hvQ, hvmin⟩ := Finset.exists_min_image _ rk hne
  obtain ⟨-, hvz, j1, j2, hj1, hj2, hj12⟩ := Finset.mem_filter.1 hvQ
  have huniq : ∀ w, rk w < rk v → w ≠ z → ∀ a b, 0 < A1 a w → 0 < A1 b w → a = b := by
    intro w hw hwz a b ha hb
    by_contra hab
    have := hvmin w (Finset.mem_filter.2 ⟨Finset.mem_univ _, hwz, a, b, ha, hb, hab⟩)
    omega
  obtain ⟨s, g, hg0, hgs, harr, hin⟩ :=
    exists_path hrk hsrc (rk v) huniq j1 (hrk _ _ hj1)
  refine ⟨s + 1, ⟨{
    g := fun r => if r ≤ s then g r else v
    ht := by omega
    src := by simpa [hg0] using hsrc
    deg := by
      simp only [Nat.zero_le, if_true, hg0]
      rw [show ∑ x, |A1 z x| = ∑ x, |A z x| from
        Finset.sum_congr rfl fun x _ => moveReach_abs h1 z x]
      exact hz
    arrow := fun r hr => by
      by_cases hrs : r < s
      · simp only [if_pos hrs.le, if_pos (show r + 1 ≤ s by omega)]; exact harr r hrs
      · have : r = s := by omega
        subst this
        simp only [le_refl, if_true, if_neg (show ¬ r + 1 ≤ r by omega)]
        rw [hgs]; exact hj1
    inner_in := fun r h0 hr j hj => by
      have hrs : r ≤ s := by omega
      simp only [if_pos hrs] at hj ⊢
      rw [if_pos (show r - 1 ≤ s by omega)]; exact hin r h0 hrs j hj
    last := ⟨j2, by simpa using hj2, by simpa [hgs] using Ne.symm hj12⟩ }⟩⟩

/-- **Re-rooting at an inner vertex** with another way to the end gives a shorter partial grip. -/
theorem reroot {A : Mat n} (hA : IsSkew A) (hac : IsAcyclic A) (hconn : IsConnected A) {t : ℕ}
    (pg : PGrip A t) {r : ℕ} (hr0 : 0 < r) (hrt : r < t) {y : Fin n}
    (hy : 0 < A (pg.g r) y) (hyne : y ≠ pg.g (r + 1)) (hreach : Reach A y (pg.g t)) :
    ∃ A'', MoveReach A A'' ∧ Nonempty (PGrip A'' (t - r)) := by
  obtain ⟨rk, hrk⟩ := exists_rank hA hac
  have hinj := fun {a b : ℕ} => path_inj hrk pg.arrow (a := a) (b := b)
  have hlt := fun {a b : ℕ} => path_rank_lt hrk pg.arrow (a := a) (b := b)
  obtain ⟨A2, h1, hsame, hin, hsrc⟩ := makeSource hA hac hconn (pg.g r)
  have hJ : ∀ s, r ≤ s → s ≤ t → Reach A (pg.g r) (pg.g s) := fun s h1 h2 =>
    path_reach pg.arrow h1 h2
  -- no path from `y` back into the grip below `t`
  have hback : ∀ k s, s = r + 1 + k → s < t → ¬ Reach A y (pg.g s) := by
    intro k
    induction k with
    | zero =>
      intro s hs hst hR
      rcases Relation.ReflTransGen.cases_tail hR with e | ⟨j, hj1, hj2⟩
      · subst hs; exact hyne (by simpa using e.symm)
      · have := pg.inner_in s (by omega) hst j hj2
        rw [this, show s - 1 = r by omega] at hj1
        exact reach_antisymm hrk hj1 hy
    | succ k ih =>
      intro s hs hst hR
      rcases Relation.ReflTransGen.cases_tail hR with e | ⟨j, hj1, hj2⟩
      · have := pg.inner_in s (by omega) hst (pg.g r) (by rw [e]; exact hy)
        have := hinj (le_of_lt hrt) (by omega) this
        omega
      · have := pg.inner_in s (by omega) hst j hj2
        rw [this] at hj1
        exact ih (s - 1) (by omega) (by omega) hj1
  -- the second in-neighbour of the end
  obtain ⟨w, hwJ, hw, hwne⟩ : ∃ w, Reach A (pg.g r) w ∧ 0 < A w (pg.g t) ∧ w ≠ pg.g (t - 1) := by
    rcases Relation.ReflTransGen.cases_tail hreach with e | ⟨w, hw1, hw2⟩
    · refine ⟨pg.g r, Relation.ReflTransGen.refl, by rw [e]; exact hy, fun h => ?_⟩
      have := hinj (le_of_lt hrt) (by omega) h
      have : r + 1 = t := by omega
      exact hyne (by rw [← e]; congr 1; omega)
    · refine ⟨w, Relation.ReflTransGen.head hy hw1, hw2, fun h => ?_⟩
      rw [h] at hw1
      by_cases ht1 : t - 1 = r
      · rw [ht1] at hw1; exact reach_antisymm hrk hw1 hy
      · exact hback (t - 1 - (r + 1)) (t - 1) (by omega) (by omega) hw1
  -- the degree of `g r`
  have hdeg : 3 ≤ ∑ x, |A2 (pg.g r) x| := by
    rw [show ∑ x, |A2 (pg.g r) x| = ∑ x, |A (pg.g r) x| from
      Finset.sum_congr rfl fun x _ => moveReach_abs h1 _ x]
    have h12 : pg.g (r - 1) ≠ pg.g (r + 1) := fun h => by
      have := hinj (by omega) (by omega) h; omega
    have hyr := hrk _ _ hy
    have h1y : pg.g (r - 1) ≠ y := fun h => by
      have := hlt (show r - 1 < r by omega) (le_of_lt hrt); rw [h] at this; omega
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({pg.g (r - 1), pg.g (r + 1), y} : Finset (Fin n)))
      (fun i _ _ => abs_nonneg (A (pg.g r) i))
    rw [Finset.sum_insert (by simp [h12, h1y]), Finset.sum_insert (by simp [Ne.symm hyne]),
      Finset.sum_singleton] at hsub
    have ha1 : 1 ≤ |A (pg.g r) (pg.g (r - 1))| := by
      have := pg.arrow (r - 1) (by omega)
      rw [show r - 1 + 1 = r by omega] at this
      rw [hA (pg.g (r - 1)) (pg.g r), abs_neg]; exact le_abs.2 (Or.inl this)
    have ha2 : 1 ≤ |A (pg.g r) (pg.g (r + 1))| := le_abs.2 (Or.inl (pg.arrow r hrt))
    have ha3 : 1 ≤ |A (pg.g r) y| := le_abs.2 (Or.inl hy)
    linarith
  refine ⟨A2, h1, ⟨{
    g := fun s => pg.g (r + s)
    ht := by omega
    src := by simpa using hsrc
    deg := by simpa using hdeg
    arrow := fun s hs => by
      rw [hsame _ _ (hJ _ (by omega) (by omega)) (hJ _ (by omega) (by omega))]
      exact pg.arrow (r + s) (by omega)
    inner_in := fun s h0 hs j hj => by
      have := pg.inner_in (r + s) (by omega) (by omega) j (hin j _ (hJ _ (by omega) (by omega)) hj)
      rw [this]; congr 1; omega
    last := ⟨w, by
        rw [show r + (t - r) = t by omega, hsame _ _ hwJ (hJ t (le_of_lt hrt) le_rfl)]; exact hw,
      by rw [show r + (t - r - 1) = t - 1 by omega]; exact hwne⟩ }⟩⟩

/-- Vertices between an inner grip vertex and the end lie on the grip. -/
lemma between {A : Mat n} {rk : Fin n → ℕ} (hrk : ∀ a b, 0 < A a b → rk a < rk b) {t : ℕ}
    (pg : PGrip A t)
    (hout : ∀ r, 0 < r → r < t → ∀ y, 0 < A (pg.g r) y → y ≠ pg.g (r + 1) → ¬ Reach A y (pg.g t))
    {r : ℕ} (hr0 : 0 < r) (hrt : r < t) {u : Fin n} (h1 : Reach A (pg.g r) u)
    (h2 : Reach A u (pg.g t)) : ∃ s, r ≤ s ∧ s ≤ t ∧ pg.g s = u := by
  induction h1 with
  | refl => exact ⟨r, le_rfl, hrt.le, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨s, hrs, hst, rfl⟩ := ih (Relation.ReflTransGen.head hbc h2)
    rcases hst.lt_or_eq with hst | hst
    · by_cases hc : c = pg.g (s + 1)
      · exact ⟨s + 1, by omega, by omega, hc.symm⟩
      · exact absurd h2 (hout s (by omega) hst c hbc hc)
    · subst hst; exact (reach_antisymm hrk h2 hbc).elim

/-- A minimal partial grip is a grip. -/
noncomputable def gripOfPGrip {A : Mat n} (hA : IsSkew A) (hac : IsAcyclic A) {t : ℕ}
    (pg : PGrip A t)
    (hout : ∀ r, 0 < r → r < t → ∀ y, 0 < A (pg.g r) y → y ≠ pg.g (r + 1) →
      ¬ Reach A y (pg.g t)) : Grip A :=
  have hrk := (exists_rank hA hac).choose_spec
  have hinj := fun {a b : ℕ} => path_inj hrk pg.arrow (a := a) (b := b)
  { t := t
    ht := pg.ht
    g := pg.g
    inj := fun r s hr hs h => hinj hr hs h
    arrow := pg.arrow
    src := pg.src.2
    no_in := pg.src.1
    deg := by
      have : ∀ x, |A (pg.g 0) x| = A (pg.g 0) x := fun x => by
        apply abs_of_nonneg
        have h1 := pg.src.1 x; have h2 := hA x (pg.g 0); push Not at h1; linarith
      simpa only [this] using pg.deg
    inner_in := pg.inner_in
    inner_out := hout
    extra := by
      obtain ⟨y, hy, hyne⟩ := pg.last
      have hrk' := hrk
      by_cases hyG : ∃ s, s ≤ t ∧ pg.g s = y
      · obtain ⟨s, hst, rfl⟩ := hyG
        right; left
        rcases Nat.eq_zero_or_pos s with rfl | hs0
        · refine ⟨?_, hy⟩
          by_contra h
          exact hyne (by rw [show t - 1 = 0 by have := pg.ht; omega])
        · exfalso
          rcases hst.lt_or_eq with hst | rfl
          · have hst1 : s + 1 < t := by
              by_contra h
              exact hyne (by rw [show s = t - 1 by omega])
            refine hout s hs0 hst _ hy (fun h => ?_) Relation.ReflTransGen.refl
            have := hinj le_rfl (by omega) h; omega
          · exact (lt_irrefl _ (hrk' _ _ hy)).elim
      · push Not at hyG
        right; right
        have hR := reach_all_of_uniqSrc hrk pg.src y
        have hy0 : y ≠ pg.g 0 := fun h => hyG 0 (Nat.zero_le _) h.symm
        rcases Relation.ReflTransGen.cases_head hR with e | ⟨x1, hx1, hR1⟩
        · exact absurd e.symm hy0
        refine ⟨x1, y, hx1, fun h => ?_, hR1, hy, hyne⟩
        rw [h] at hR1
        rcases Nat.lt_or_ge 1 t with ht1 | ht1
        · obtain ⟨s, -, hs, e⟩ := between hrk pg hout (by omega) ht1 hR1
            (Relation.ReflTransGen.single hy)
          exact hyG s hs e
        · have : t = 1 := by have := pg.ht; omega
          rw [← this] at hR1
          exact reach_antisymm hrk hR1 hy }

/-- **Ringel, Proposition 1** (in the partial-grip form). -/
theorem exists_grip {A : Mat n} (hA : IsSkew A) (hac : IsAcyclic A) (hconn : IsConnected A)
    (hP : ∃ t A1, MoveReach A A1 ∧ Nonempty (PGrip A1 t)) :
    ∃ A', MoveReach A A' ∧ Nonempty (Grip A') := by
  classical
  let t0 := Nat.find hP
  obtain ⟨A', hA', ⟨pg⟩⟩ := Nat.find_spec hP
  have hskew' := moveReach_skew hA hA'
  have hac' := moveReach_acyclic hA hA' hac
  have hconn' := moveReach_connected hconn hA'
  have hout : ∀ r, 0 < r → r < t0 → ∀ y, 0 < A' (pg.g r) y → y ≠ pg.g (r + 1) →
      ¬ Reach A' y (pg.g t0) := by
    intro r hr0 hrt y hy hyne hR
    obtain ⟨A'', h2, hpg⟩ := reroot hskew' hac' hconn' pg hr0 hrt hy hyne hR
    have := Nat.find_min' hP ⟨A'', hA'.trans h2, hpg⟩
    omega
  exact ⟨A', hA', ⟨gripOfPGrip hskew' hac' pg hout⟩⟩

end QuiverMutation

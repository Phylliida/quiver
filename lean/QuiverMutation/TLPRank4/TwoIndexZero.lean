import QuiverMutation.TLPRank4.TwoIndexOneG

/-!
# Two-index words in arbitrary rank, IX: central weight zero, periodicity (TLP5, M1)

[P10-PROOF, "For r = 0, the normalized matrix returns after four steps by commutation and
involutivity"]. On a line with central weight `0` the two centres are never adjacent; each mutation
reverses the arrows of one centre and leaves those of the other one. After four steps the matrix
returns (**`IsLine.period_four`**) and the formal degrees are shifted by `-1` on both centres
(**`IsLine.gauge_four`**): the cost from an exterior neighbour to a centre drops by exactly one, and
an arrow between exterior vertices either has a common centre neighbour or never changes.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
  (hR : ∀ t, Bt t (c t) (c (t + 1)) = 0)
include L hR

omit hR in
lemma c_add_four (t : ℤ) : c (t + 4) = c t := by
  have := L.c_add_two_mul t 2; rwa [show t + 2 * ((2 : ℕ) : ℤ) = t + 4 by push_cast; ring] at this

lemma other_entry (s : ℤ) (u : Fin n) : Bt (s + 1) u (c (s + 1)) = Bt s u (c (s + 1)) := by
  have hne := L.ne s
  have h0 : Bt s (c s) (c (s + 1)) = 0 := hR s
  by_cases hu : u = c s
  · subst hu; rw [h0, L.step s, mutate_apply_k_left, h0, neg_zero]
  · rw [L.step s]
    simp only [mutate, hu, hne, or_self, if_false, h0, neg_zero]
    simp [pos]

omit hR in
lemma own_entry (s : ℤ) (u : Fin n) : Bt (s + 1) u (c s) = -Bt s u (c s) := by
  rw [L.step s, mutate_apply_k_right]

/-- The cost to the other centre does not change. -/
lemma cost_other {s : ℤ} {u : Fin n} (hu : u ≠ c s) (hu' : u ≠ c (s + 1))
    (h : Bt s u (c (s + 1)) ≠ 0) :
    cost (Bt (s + 1)) (Gt (s + 1)) u (c (s + 1)) = cost (Bt s) (Gt s) u (c (s + 1)) := by
  have hne := L.ne s
  have e := L.other_entry hR s u
  rw [(L.gstep s).cost_eq (L.skew (s + 1)) (by rw [e]; exact h)]
  have sk := L.skew s u (c (s + 1))
  have sk' := L.skew (s + 1) u (c (s + 1))
  unfold cost fstep
  rw [e]
  by_cases hp : 0 < Bt s u (c (s + 1))
  · rw [if_pos hp, if_neg hu, if_neg hne, if_pos hp, if_pos hp]
  · rw [if_neg hp, if_neg hp]
    simp only [if_neg hne, if_neg hu]
    rw [if_pos (by rw [sk]; omega)]

/-- The cost to the mutated centre drops by one exactly when the arrow left the centre. -/
lemma cost_own {s : ℤ} {u : Fin n} (hu : u ≠ c s) (h : Bt s u (c s) ≠ 0) :
    cost (Bt (s + 1)) (Gt (s + 1)) u (c s) =
      cost (Bt s) (Gt s) u (c s) - (if Bt s u (c s) < 0 then 1 else 0) := by
  rw [(L.gstep s).cost_eq (L.skew (s + 1)) (by rw [L.own_entry]; exact neg_ne_zero.2 h), L.step s]
  exact cost_mut_self (L.skew s) hu h

/-- **The matrices have period four.** -/
theorem period_four (t : ℤ) : Bt (t + 4) = Bt t := by
  -- the rows of the centres
  have xsf : ∀ {u : Fin n}, (∀ s, u ≠ c s) → ∀ s, xs Bt c u (s + 2) = -xs Bt c u s := by
    intro u hu s
    have := L.recSeq hR hu le_rfl (s + 1)
    rw [show s + 1 + 1 = s + 2 by ring, add_sub_cancel_right, zero_mul, zero_sub] at this
    exact this
  have p4 : ∀ {u : Fin n}, (∀ s, u ≠ c s) → ∀ s, xs Bt c u (s + 4) = xs Bt c u s := by
    intro u hu s; rw [show s + 4 = s + 2 + 2 by ring, xsf hu, xsf hu, neg_neg]
  have c0 := L.c_add_four t
  have c1 : c (t + 4 + 1) = c (t + 1) := by rw [show t + 4 + 1 = t + 1 + 4 by ring, L.c_add_four]
  have sk := L.skew t
  have sk' := L.skew (t + 4)
  have e_second : ∀ s u, Bt s u (c (s + 1)) = -xs Bt c u (s - 1) := fun s u => by
    have := L.second u s; have := L.skew s (c (s + 1)) u; linarith
  ext i j
  by_cases hi : i = c t ∨ i = c (t + 1)
  · by_cases hj : j = c t ∨ j = c (t + 1)
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · have := sk (c t) (c t); have := sk' (c t) (c t); linarith
      · have h1 := hR (t + 4); rw [c0, c1] at h1; rw [h1, hR t]
      · have h1 := hR (t + 4); rw [c0, c1] at h1
        have := sk (c t) (c (t + 1)); have := sk' (c t) (c (t + 1)); rw [hR t] at *; linarith
      · have := sk (c (t + 1)) (c (t + 1)); have := sk' (c (t + 1)) (c (t + 1)); linarith
    · push Not at hj
      have hjall := L.ext_all hj.1 hj.2
      rcases hi with rfl | rfl
      · have a1 : Bt (t + 4) j (c (t + 4)) = xs Bt c j (t + 4) := rfl
        rw [c0, p4 hjall] at a1
        have := sk j (c t); have := sk' j (c t); unfold xs at a1; linarith
      · have a1 := e_second (t + 4) j
        rw [c1, show t + 4 - 1 = t - 1 + 4 by ring, p4 hjall] at a1
        have a2 := e_second t j
        have := sk j (c (t + 1)); have := sk' j (c (t + 1)); linarith
  · push Not at hi
    have hiall := L.ext_all hi.1 hi.2
    by_cases hj : j = c t ∨ j = c (t + 1)
    · rcases hj with rfl | rfl
      · have a1 : Bt (t + 4) i (c (t + 4)) = xs Bt c i (t + 4) := rfl
        rw [c0, p4 hiall] at a1; rw [a1]; rfl
      · have a1 := e_second (t + 4) i
        rw [c1, show t + 4 - 1 = t - 1 + 4 by ring, p4 hiall] at a1
        rw [a1, e_second t i]
    · push Not at hj
      have hjall := L.ext_all hj.1 hj.2
      have D : ∀ s, Bt (s + 1) i j = Bt s i j + pos (xs Bt c i s) * pos (-xs Bt c j s) -
          pos (-xs Bt c i s) * pos (xs Bt c j s) := fun s => L.ext_ext_step hiall hjall s
      have h1 := D t; have h2 := D (t + 1); have h3 := D (t + 2); have h4 := D (t + 3)
      rw [show t + 1 + 1 = t + 2 by ring] at h2
      rw [show t + 2 + 1 = t + 3 by ring, xsf hiall, xsf hjall] at h3
      have x3 : ∀ {u : Fin n}, (∀ s, u ≠ c s) → xs Bt c u (t + 3) = -xs Bt c u (t + 1) :=
        fun hu => by rw [show t + 3 = t + 1 + 2 by ring]; exact xsf hu (t + 1)
      rw [show t + 3 + 1 = t + 4 by ring, x3 hiall, x3 hjall] at h4
      simp only [neg_neg] at h3 h4
      linarith

omit hR in
/-- One step of an arrow between exterior vertices without a common neighbour at the centre. -/
lemma ext_untouched {u v : Fin n} (hu : ∀ s, u ≠ c s) (hv : ∀ s, v ≠ c s) {s : ℤ}
    (h : Bt s u (c s) = 0 ∨ Bt s v (c s) = 0) :
    Bt (s + 1) u v = Bt s u v ∧ (0 < Bt s u v → Gt (s + 1) u v = Gt s u v) := by
  have hB : Bt (s + 1) u v = Bt s u v := by
    have e := L.ext_ext_step hu hv s
    rw [e]; unfold xs
    rcases h with h | h <;> rw [h] <;> simp [pos]
  refine ⟨hB, fun hp => ?_⟩
  rw [L.gstep s u v (by rw [hB]; exact hp)]
  unfold fstep; rw [if_neg (hu s), if_neg (hv s), if_pos hp]

/-- **After four steps the formal degrees are shifted by `-1` on the two centres** (`r = 0`). -/
theorem gauge_four (t : ℤ) :
    EqOnArr (Bt t) (Gt (t + 4)) (cob (Gt t) (fun v => if IsCen c t v then -1 else 0)) := by
  have hp := L.period_four hR t
  obtain ⟨π, hπ⟩ := isRef_unique (L.skew t) (L.ref t)
    (by have := L.ref (t + 4); rwa [hp] at this)
  have c2 : c (t + 2) = c t := L.alt t
  have c3 : c (t + 3) = c (t + 1) := by rw [show t + 3 = t + 1 + 2 by ring, L.alt]
  have c4 := L.c_add_four t
  have c5 : c (t + 4 + 1) = c (t + 1) := by rw [show t + 4 + 1 = t + 1 + 4 by ring, L.c_add_four]
  have hne := L.ne t
  -- costs after four steps
  have kap4 : ∀ u, (∀ s, u ≠ c s) → Bt t u (c t) ≠ 0 →
      cost (Bt (t + 4)) (Gt (t + 4)) u (c t) = cost (Bt t) (Gt t) u (c t) - 1 := by
    intro u hu h
    have s1 := L.cost_own hR (hu t) h
    have b1 : Bt (t + 1) u (c t) = -Bt t u (c t) := L.own_entry t u
    have s2 := L.cost_other hR (s := t + 1) (u := u) (hu _) (hu _)
      (by rw [show t + 1 + 1 = t + 2 by ring, c2, b1]; exact neg_ne_zero.2 h)
    have b2 := L.other_entry hR (t + 1) u
    rw [show t + 1 + 1 = t + 2 by ring, c2, b1] at b2
    rw [show t + 1 + 1 = t + 2 by ring, c2] at s2
    have s3 := L.cost_own hR (s := t + 2) (u := u) (hu _) (by rw [c2, b2]; exact neg_ne_zero.2 h)
    rw [c2, show t + 2 + 1 = t + 3 by ring, b2] at s3
    have b3 : Bt (t + 3) u (c t) = Bt t u (c t) := by
      have := L.own_entry (t + 2) u; rw [c2, b2, show t + 2 + 1 = t + 3 by ring] at this
      rw [this, neg_neg]
    have s4 := L.cost_other hR (s := t + 3) (u := u) (hu _) (hu _)
      (by rw [show t + 3 + 1 = t + 4 by ring, c4, b3]; exact h)
    rw [show t + 3 + 1 = t + 4 by ring, c4] at s4
    rw [s4, s3, s2, s1]
    rcases lt_or_gt_of_ne h with hl | hl
    · rw [if_pos hl, if_neg (by linarith)]; ring
    · rw [if_neg (by linarith), if_pos (by linarith)]; ring
  have kap4' : ∀ u, (∀ s, u ≠ c s) → Bt t u (c (t + 1)) ≠ 0 →
      cost (Bt (t + 4)) (Gt (t + 4)) u (c (t + 1)) = cost (Bt t) (Gt t) u (c (t + 1)) - 1 := by
    intro u hu h
    have s1 := L.cost_other hR (hu t) (hu (t + 1)) h
    have b1 := L.other_entry hR t u
    have s2 := L.cost_own hR (s := t + 1) (u := u) (hu _) (by rw [b1]; exact h)
    rw [b1] at s2
    have b2 : Bt (t + 2) u (c (t + 1)) = -Bt t u (c (t + 1)) := by
      have := L.own_entry (t + 1) u; rw [b1, show t + 1 + 1 = t + 2 by ring] at this; exact this
    have s3 := L.cost_other hR (s := t + 2) (u := u) (hu _) (hu _)
      (by rw [show t + 2 + 1 = t + 3 by ring, c3, b2]; exact neg_ne_zero.2 h)
    rw [show t + 2 + 1 = t + 3 by ring, c3] at s3
    have b3 : Bt (t + 3) u (c (t + 1)) = -Bt t u (c (t + 1)) := by
      have := L.other_entry hR (t + 2) u; rw [show t + 2 + 1 = t + 3 by ring, c3, b2] at this
      exact this
    have s4 := L.cost_own hR (s := t + 3) (u := u) (hu _) (by rw [c3, b3]; exact neg_ne_zero.2 h)
    rw [c3, show t + 3 + 1 = t + 4 by ring, b3] at s4
    rw [show t + 1 + 1 = t + 2 by ring] at s2
    rw [s4, s3, s2, s1]
    rcases lt_or_gt_of_ne h with hl | hl
    · rw [if_pos hl, if_neg (by linarith)]; ring
    · rw [if_neg (by linarith), if_pos (by linarith)]; ring
  -- the potential of an exterior neighbour of a centre
  have adj : ∀ u, (∀ s, u ≠ c s) → ∀ k, (k = c t ∨ k = c (t + 1)) → Bt t u k ≠ 0 →
      π k - π u = -1 := by
    intro u hu k hk h
    have e1 : cost (Bt (t + 4)) (Gt (t + 4)) u k = cost (Bt t) (Gt t) u k + π k - π u := by
      rw [hp, hπ.cost_eq (L.skew t) h, cost_cob]
    rcases hk with rfl | rfl
    · rw [kap4 u hu h] at e1; linarith
    · rw [kap4' u hu h] at e1; linarith
  refine hπ.trans (fun i j hij => ?_)
  simp only [cob]
  have sk := L.skew t
  by_cases ci : IsCen c t i <;> by_cases cj : IsCen c t j <;> simp only [ci, cj, if_true, if_false]
  · exfalso
    have hij' : i ≠ j := ne_of_pos sk hij
    rcases L.cen_pair ci cj hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hR t] at hij; exact lt_irrefl _ hij
    · have := sk (c t) (c (t + 1)); rw [hR t] at this; linarith
  · have hj' : ∀ s, j ≠ c s := L.ext_all (fun e => cj (Or.inl e)) (fun e => cj (Or.inr e))
    have := adj j hj' i ci (by have := sk i j; intro e; rw [e] at this; linarith)
    linarith
  · have hi' : ∀ s, i ≠ c s := L.ext_all (fun e => ci (Or.inl e)) (fun e => ci (Or.inr e))
    have := adj i hi' j cj (ne_of_gt hij)
    linarith
  · have hi' : ∀ s, i ≠ c s := L.ext_all (fun e => ci (Or.inl e)) (fun e => ci (Or.inr e))
    have hj' : ∀ s, j ≠ c s := L.ext_all (fun e => cj (Or.inl e)) (fun e => cj (Or.inr e))
    by_cases common : ∃ k, (k = c t ∨ k = c (t + 1)) ∧ Bt t i k ≠ 0 ∧ Bt t j k ≠ 0
    · obtain ⟨k, hk, h1, h2⟩ := common
      have := adj i hi' k hk h1; have := adj j hj' k hk h2; linarith
    · push Not at common
      -- the arrow and its degree are unchanged over the four steps
      have rows : ∀ m : ℕ, m ≤ 3 →
          (Bt (t + m) i (c (t + m)) = 0 ∨ Bt (t + m) j (c (t + m)) = 0) := by
        have r0 := common (c t) (Or.inl rfl)
        have r1 := common (c (t + 1)) (Or.inr rfl)
        have own1 : ∀ x, Bt (t + 1) x (c (t + 1)) = Bt t x (c (t + 1)) := L.other_entry hR t
        have own2 : ∀ x, Bt (t + 2) x (c t) = -Bt t x (c t) := fun x => by
          have a := L.own_entry t x
          have b := L.other_entry hR (t + 1) x
          rw [show t + 1 + 1 = t + 2 by ring, c2, a] at b; exact b
        have own3 : ∀ x, Bt (t + 3) x (c (t + 1)) = -Bt t x (c (t + 1)) := fun x => by
          have a := L.own_entry (t + 1) x
          rw [own1, show t + 1 + 1 = t + 2 by ring] at a
          have b := L.other_entry hR (t + 2) x
          rw [show t + 2 + 1 = t + 3 by ring, c3, a] at b; exact b
        intro m hm
        interval_cases m
        · simp only [Nat.cast_zero, add_zero]
          by_contra hc; push Not at hc; exact hc.2 (r0 hc.1)
        · simp only [Nat.cast_one, own1]
          by_contra hc; push Not at hc; exact hc.2 (r1 hc.1)
        · simp only [Nat.cast_ofNat, c2, own2, neg_eq_zero]
          by_contra hc; push Not at hc; exact hc.2 (r0 hc.1)
        · simp only [Nat.cast_ofNat, c3, own3, neg_eq_zero]
          by_contra hc; push Not at hc; exact hc.2 (r1 hc.1)
      have step : ∀ m : ℕ, m ≤ 4 → Bt (t + m) i j = Bt t i j ∧ Gt (t + m) i j = Gt t i j := by
        intro m
        induction m with
        | zero => intro; simp
        | succ m ih =>
          intro hm
          obtain ⟨e1, e2⟩ := ih (by omega)
          obtain ⟨f1, f2⟩ := L.ext_untouched hi' hj' (rows m (by omega))
          push_cast
          rw [← add_assoc, f1, e1, f2 (by rw [e1]; exact hij), e2]; exact ⟨rfl, rfl⟩
      have := hπ i j hij
      have e := (step 4 le_rfl).2
      push_cast at e
      rw [e] at this; simp only [cob] at this; linarith

end IsLine

end QuiverMutation.TLP

import QuiverMutation.PAIndepStair.PlayHardy

/-!
# Limit markers: from plays to battles

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md` §2; agent MIRA2S. The Stair26 process raises the size
by exactly one per step, so Kapila's virtual descent (hexagonmath.org 2611.00281v1, Theorem 6.14) is replaced,
following the limit-marker idea of Mira-Cult/math (`machines/M26/PROOF.md` §3), by the markers
`ω²·δ + ω·r` (`r = R, …, 0`) between consecutive terms `δ` of a play. Markers are limits, so the trailing
zeros of battle states never matter, and the `R + 1` marker steps per play step pay for the norm.

* `omul2 δ = ω²·δ`, `cost_sz_omul2` (`≤ 5‖δ‖`), `marker_lt` (markers decrease along a play);
* `battle_step` (one step of the comparison principle), `run_play`: a play from `(δ, t)` yields at least
  `T - t` positive battle states, starting from any canonical state above `ω²·δ` of size `≥ 3t² + 3t + 100`.
-/

namespace PAIndepStair

open PAIndep PAIndep.CNF PAIndep.E0

/-! ### `ω²·δ` -/

/-- `2 + e`. -/
def twoPlus : CNF → CNF
  | zero => term zero 1 zero
  | term zero k _ => term zero (k + 2) zero
  | term (term f p b) k a => term (term f p b) k a

/-- `ω²·δ`. -/
def omul2 : CNF → CNF
  | zero => zero
  | term e n a => term (twoPlus e) n (omul2 a)

theorem nf_twoPlus : ∀ {e : CNF}, NF e → NF (twoPlus e)
  | zero, _ => .cons .nil .nil trivial
  | term zero k _, _ => .cons .nil .nil trivial
  | term (term f p b) k a, h => h

theorem twoPlus_lt : ∀ {e' e : CNF}, NF e' → NF e → lt e' e → lt (twoPlus e') (twoPlus e)
  | zero, zero, _, _, h => absurd h id
  | zero, term zero k a, _, _, _ => Or.inr ⟨rfl, Or.inl (by omega)⟩
  | zero, term (term f p b) k a, _, _, _ => Or.inl trivial
  | term _ _ _, zero, _, _, h => absurd h id
  | term zero k' a', term zero k a, h', hn, h => by
      have ha' : a' = zero := ExpLt.eq_zero_of_zero h'.expLt
      have ha0 : a = zero := ExpLt.eq_zero_of_zero hn.expLt
      subst ha' ha0
      rcases h with h | ⟨-, hk | ⟨rfl, ha⟩⟩
      · exact (CNF.lt_irrefl _ h).elim
      · exact Or.inr ⟨rfl, Or.inl (by omega)⟩
      · exact (CNF.not_lt_zero _ ha).elim
  | term zero k' a', term (term f p b) k a, _, _, _ => Or.inl trivial
  | term (term f' p' b') k' a', term zero k a, _, _, h => by
      rcases h with h | ⟨h, -⟩
      · exact (CNF.not_lt_zero _ h).elim
      · cases h
  | term (term f' p' b') k' a', term (term f p b) k a, _, _, h => h

theorem one_lt_twoPlus : ∀ e : CNF, lt (CNF.ofNat 1) (twoPlus e)
  | zero => by decide
  | term zero k _ => by
      show lt (term zero 0 zero) (term zero (k + 2) zero)
      exact Or.inr ⟨rfl, Or.inl (by omega)⟩
  | term (term f p b) k a => by
      show lt (term zero 0 zero) (term (term f p b) k a)
      exact Or.inl trivial

theorem nf_omul2 : ∀ {δ : CNF}, NF δ → NF (omul2 δ)
  | zero, _ => .nil
  | term e n a, h => by
      refine .cons (nf_twoPlus h.exp) (nf_omul2 h.tail) ?_
      cases a with
      | zero => trivial
      | term f k c => exact twoPlus_lt h.tail.exp h.exp h.expLt

theorem allGe_omul2_omul : ∀ (δ : CNF) (r : ℕ), AllGe (omul2 δ) (omul r)
  | zero, _ => trivial
  | term e n a, r => by
      refine ⟨?_, allGe_omul2_omul a r⟩
      cases r with
      | zero => trivial
      | succ r => exact .inl (one_lt_twoPlus e)

theorem cost_twoPlus_block : ∀ {e : CNF}, NF e →
    cost (0 :: lift (sz (twoPlus e))) ≤ 5 * cost (0 :: lift (sz e))
  | zero, _ => by simp [twoPlus, sz_term, rp, lift]
  | term zero k a, h => by
      have ha : a = zero := ExpLt.eq_zero_of_zero h.expLt
      subst ha
      simp only [twoPlus, sz_term_rp, sz_zero, lift_nil, List.append_nil, cost_cons, cost_lift, rp,
        List.flatten_replicate_singleton, List.length_replicate, cost_replicate_zero]
      omega
  | term (term f p b) k a, _ => by simp only [twoPlus]; omega

theorem cost_sz_omul2 : ∀ {δ : CNF}, NF δ → cost (sz (omul2 δ)) ≤ 5 * nz δ
  | zero, _ => by simp [omul2, nz]
  | term e n a, h => by
      have h1 := cost_twoPlus_block h.exp
      have h2 := cost_sz_omul2 h.tail
      simp only [omul2, nz, sz_term_rp, cost_append] at h2 ⊢
      rw [← nu_zero_eq_cost (rp _ _), nu_rp, ← nu_zero_eq_cost (rp _ _), nu_rp, nu_zero_eq_cost,
        nu_zero_eq_cost]
      nlinarith

theorem sz_twoPlus_two (e : CNF) : ∃ x t, sz (twoPlus e) = 0 :: x :: t := by
  match e with
  | zero => exact ⟨0, [], by simp [twoPlus, sz_term, rp]⟩
  | term zero k _ => exact ⟨0, List.replicate (k + 1) 0, by simp [twoPlus, sz_term, rp, List.replicate_succ]⟩
  | term (term f p b) k a =>
    exact ⟨_, _, by rw [twoPlus, sz_term', sz_term']; rfl⟩

/-- `rp [0,1] R` lies below every block of an exponent `≥ 2`. -/
theorem rp01_lt (R : ℕ) (e : CNF) (Y : Word) : rp [0, 1] R < (0 :: lift (sz (twoPlus e))) ++ Y := by
  obtain ⟨x, t, hx⟩ := sz_twoPlus_two e
  rw [hx]
  simp only [lift_cons, List.cons_append]
  rcases R with _ | _ | R
  · exact List.nil_lt_cons _ _
  · show [0, 1] < 0 :: (1 :: (x + 1) :: lift t ++ Y)
    exact List.Lex.cons (List.Lex.cons List.Lex.nil)
  · show 0 :: 1 :: rp [0, 1] (R + 1) < 0 :: (1 :: (x + 1) :: lift t ++ Y)
    rw [rp_succ]
    exact List.Lex.cons (List.Lex.cons (List.Lex.rel (by omega)))

theorem zl_sz_omul2_append (a : CNF) (X : Word) (hX : ZL X) : ZL (sz (omul2 a) ++ X) := by
  cases a with
  | zero => simpa [omul2] using hX
  | term e n a => exact .inr ⟨_, by rw [omul2, sz_term']; rfl⟩

theorem zl_rp01 (R : ℕ) : ZL (rp [0, 1] R) := by
  cases R with
  | zero => exact .inl rfl
  | succ R => exact .inr ⟨_, by rw [rp_succ]; rfl⟩

/-- **Markers decrease along a play**: `ω²δ' + ω·R < ω²δ` for `δ' < δ`. -/
theorem marker_lt_aux : ∀ (M : ℕ) (δ' δ : CNF), sizeOf δ' + sizeOf δ ≤ M → NF δ' → NF δ → lt δ' δ →
    ∀ R, sz (omul2 δ') ++ rp [0, 1] R < sz (omul2 δ) := by
  intro M
  induction M with
  | zero =>
    intro δ' δ hM _ _ hlt
    cases δ with
    | zero => exact absurd hlt (CNF.not_lt_zero _)
    | term e n a => simp at hM
  | succ M ih =>
    intro δ' δ hM h' h hlt R
    match δ', δ, h', h, hlt with
    | _, zero, _, _, hlt => exact absurd hlt (not_lt_zero _)
    | zero, term e n a, _, _, _ =>
      simp only [omul2, sz_zero, List.nil_append]
      rw [sz_term']
      exact rp01_lt R e _
    | term e' n' a', term e n a, h', h, hlt =>
      simp only [CNF.term.sizeOf_spec] at hM
      simp only [omul2]
      rcases hlt with he | ⟨rfl, hn | ⟨rfl, ha⟩⟩
      · rw [sz_term', sz_term', List.cons_append, List.cons_lt_cons_iff]
        refine .inr ⟨rfl, ?_⟩
        simp only [List.append_assoc]
        exact lift_append_lt (sz_lt (nf_twoPlus h'.exp) (twoPlus_lt h'.exp h.exp he))
          (zl_rep_append _ _ (zl_sz_omul2_append a' _ (zl_rp01 R))) _
      · obtain ⟨d, rfl⟩ : ∃ d, n = n' + (d + 1) := ⟨n - n' - 1, by omega⟩
        rw [sz_term_rp, sz_term_rp, show n' + (d + 1) + 1 = (n' + 1) + (d + 1) by omega, List.append_assoc]
        rw [show rp (0 :: lift (sz (twoPlus e'))) (n' + 1 + (d + 1)) =
            rp (0 :: lift (sz (twoPlus e'))) (n' + 1) ++ rp (0 :: lift (sz (twoPlus e'))) (d + 1) by
          simp [rp, List.replicate_add]]
        rw [List.append_assoc]
        refine List.append_left_lt ?_
        rw [rp_succ, List.append_assoc]
        cases a' with
        | zero => simpa [omul2] using rp01_lt R e' _
        | term f k c =>
          rw [omul2, sz_term', List.cons_append, List.cons_append, List.cons_lt_cons_iff]
          refine .inr ⟨rfl, ?_⟩
          simp only [List.append_assoc]
          exact lift_append_lt (sz_lt (nf_twoPlus h'.tail.exp) (twoPlus_lt h'.tail.exp h'.exp h'.expLt))
            (zl_rep_append _ _ (zl_sz_omul2_append c _ (zl_rp01 R))) _
      · rw [sz_term_rp, sz_term_rp, List.append_assoc]
        exact List.append_left_lt (ih a' a (by omega) h'.tail h.tail ha R)

theorem marker_lt {δ' δ : CNF} (h' : NF δ') (h : NF δ) (hlt : lt δ' δ) (R : ℕ) :
    sz (omul2 δ') ++ rp [0, 1] R < sz (omul2 δ) :=
  marker_lt_aux _ δ' δ le_rfl h' h hlt R

theorem endsPos_append {X Y : Word} (h : EndsPos Y) : EndsPos (X ++ Y) := by
  obtain ⟨P, x, rfl, hx⟩ := h
  exact ⟨X ++ P, x, by simp, hx⟩

theorem endsPos_zero_lift {W : Word} (h : W ≠ []) : EndsPos (0 :: lift W) := by
  rcases List.eq_nil_or_concat W with h0 | ⟨Q, q, hQ⟩
  · exact absurd h0 h
  · simp only [List.concat_eq_append] at hQ
    exact ⟨0 :: lift Q, q + 1, by rw [hQ, lift_append]; rfl, by omega⟩

theorem endsPos_omul2 : ∀ {δ : CNF}, δ ≠ zero → EndsPos (sz (omul2 δ))
  | zero, h => absurd rfl h
  | term e n zero, _ => by
      obtain ⟨x, t, hx⟩ := sz_twoPlus_two e
      simp only [omul2, sz_term_rp, sz_zero, List.append_nil]
      rw [rp_succ']
      exact endsPos_append (endsPos_zero_lift (by rw [hx]; simp))
  | term e n (term f k c), _ => by
      have := endsPos_omul2 (δ := term f k c) (by simp)
      simp only [omul2] at this ⊢
      rw [sz_term_rp]
      exact endsPos_append this

/-- The marker word `ω²δ + ω·r`. -/
def marker (δ : CNF) (r : ℕ) : Word := sz (omul2 δ) ++ rp [0, 1] r

theorem marker_canon {δ : CNF} (h : NF δ) (r : ℕ) : ∃ μ, NF μ ∧ sz μ = marker δ r :=
  ⟨oadd (omul2 δ) (omul r), (nf_omul2 h).oadd (nf_omul r) (allGe_omul2_omul δ r),
    by rw [sz_oadd, sz_omul]; rfl⟩

theorem marker_endsPos {δ : CNF} (h0 : δ ≠ zero) (r : ℕ) : EndsPos (marker δ r) := by
  cases r with
  | zero => simpa [marker] using endsPos_omul2 h0
  | succ r => exact ⟨sz (omul2 δ) ++ rp [0, 1] r ++ [0], 1, by simp [marker, rp_succ'], by omega⟩

theorem marker_cost {δ : CNF} (h : NF δ) (r : ℕ) : cost (marker δ r) ≤ 5 * nz δ + 3 * r := by
  have := cost_sz_omul2 h
  simp only [marker, cost_append]
  rw [← nu_zero_eq_cost (rp _ _), nu_rp]
  simp; omega

theorem marker_lt_succ (δ : CNF) (r : ℕ) : marker δ r < marker δ (r + 1) := by
  unfold marker
  refine List.append_left_lt ?_
  rw [rp_succ']
  have := (List.prefix_append (rp [0, 1] r) [0, 1])
  rcases List.exists_cons_of_ne_nil (show ([0, 1] : Word) ≠ [] by simp) with ⟨x, t, hx⟩
  have h2 := List.append_left_lt (l₁ := rp [0, 1] r) (List.nil_lt_cons (0 : ℕ) [1])
  simpa using h2

end PAIndepStair

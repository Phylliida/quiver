import QuiverMutation.Paper.Time.LPoly
import QuiverMutation.Paper.Time.Chain

/-!
# The primitive Sturm sequence is a Sturm sequence

`pprs_isSturmSeq`: for an integer polynomial `F ≠ 0` and enough fuel, the computed primitive pseudo-remainder
sequence `pprs f F F'` (`F' = derivL F`), read over `ℝ`, is a Sturm sequence of `F` (`Sturm.IsSturmSeq`).
`sign_hval`: the sign of `hval N P s` is the sign of `s` at `N / 2^P`.
-/

namespace QuiverMutation.Paper.LPoly

open Polynomial QuiverMutation.LP QuiverMutation.Paper.Sturm

/-- The real polynomial of an integer list. -/
noncomputable abbrev rP (l : List ℤ) : ℝ[X] := Exact.realPoly l

lemma rP_eq (l : List ℤ) : rP l = (toPoly l).map (Int.castRingHom ℝ) := rfl

lemma rP_ne_zero {l : List ℤ} (h : toPoly l ≠ 0) : rP l ≠ 0 := by
  rw [rP_eq]; exact (Polynomial.map_ne_zero_iff (Int.castRingHom ℝ).injective_int).2 h

lemma toPoly_ne_of_trim {l : List ℤ} (h : trim l ≠ []) : toPoly l ≠ 0 := fun e => h ((trim_eq_nil_iff l).2 e)

lemma trim_of_all_zero : ∀ (l : List ℤ), (∀ x ∈ l, x = 0) → trim l = []
  | [], _ => rfl
  | z :: l, hp => by
    rw [trim_cons, if_pos ⟨trim_of_all_zero l fun x hx => hp x (List.mem_cons_of_mem _ hx),
      hp z List.mem_cons_self⟩]

lemma pprs_head : ∀ (f : ℕ) (a b : List ℤ), ∃ l, pprs f a b = a :: l
  | 0, a, b => ⟨[], rfl⟩
  | f + 1, a, b => by
    simp only [pprs]; split_ifs
    · exact ⟨[], rfl⟩
    · exact ⟨_, rfl⟩

/-- The pseudo-division identity for `nextRem`, over `ℤ[X]`: with `k` steps, `σ = sgn(lc(b)^k)`,
`σ lc(b)^k a + cont(r) · nextRem a b = σ Q b`. -/
lemma nextRem_spec (a b : List ℤ) : ∃ (α β : ℤ) (Q : ℤ[X]),
    α = sgnPow (lcL b) (premF b (trim a).length a).1 * lcL b ^ (premF b (trim a).length a).1 ∧
    β = cont (premF b (trim a).length a).2 ∧
    C α * toPoly a + C β * toPoly (nextRem a b) = Q * toPoly b := by
  set k := (premF b (trim a).length a).1
  set r := (premF b (trim a).length a).2
  set σ := sgnPow (lcL b) k
  obtain ⟨Q, hQ⟩ := premF_spec b (trim a).length a
  refine ⟨σ * lcL b ^ k, cont r, C σ * Q, rfl, rfl, ?_⟩
  have hc : toPoly (nextRem a b) = C (-σ) * toPoly (prim r) := by
    rw [nextRem, toPoly_trim, toPoly_scale]
  have hr := toPoly_prim r
  have hσ := sgnPow_sq (lcL b) k
  rw [hc]
  have e1 : C (σ * lcL b ^ k) * toPoly a = C σ * (C (lcL b) ^ k * toPoly a) := by
    rw [C_mul, C_pow]; ring
  rw [e1, hQ, hr]
  have e2 : C σ * C σ = (1 : ℤ[X]) := by rw [← C_mul, hσ, C_1]
  simp only [map_neg]
  ring

lemma nextRem_zero {a b : List ℤ} (hb : toPoly b ≠ 0) (h : toPoly (nextRem a b) = 0) :
    rP b ∣ rP a := by
  obtain ⟨α, β, Q, hα, -, hQ⟩ := nextRem_spec a b
  rw [h, mul_zero, add_zero] at hQ
  have hα0 : α ≠ 0 := by
    rw [hα]
    exact (sgnPow_mul_pos (by rw [lcL_eq]; exact leadingCoeff_ne_zero.2 hb) _).ne'
  have := congrArg (Polynomial.map (Int.castRingHom ℝ)) hQ
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C] at this
  have hd : rP b ∣ C ((Int.castRingHom ℝ) α) * rP a := ⟨_, by rw [rP_eq, rP_eq, this, mul_comm]⟩
  have hu : IsUnit (C ((Int.castRingHom ℝ) α)) := isUnit_C.2 (isUnit_iff_ne_zero.2 (by simpa using hα0))
  exact hu.dvd_mul_left.1 hd

lemma nextRem_rel {a b : List ℤ} (hb : toPoly b ≠ 0) (h : toPoly (nextRem a b) ≠ 0) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∃ Q, C α * rP a + C β * rP (nextRem a b) = Q * rP b := by
  obtain ⟨α, β, Q, hα, hβ, hQ⟩ := nextRem_spec a b
  have hαp : 0 < α := by
    rw [hα]; exact sgnPow_mul_pos (by rw [lcL_eq]; exact leadingCoeff_ne_zero.2 hb) _
  have hβp : 0 < β := by
    rw [hβ]
    have hr : toPoly (premF b (trim a).length a).2 ≠ 0 := by
      intro e
      apply h
      rw [nextRem, toPoly_trim, toPoly_scale]
      have := toPoly_prim (premF b (trim a).length a).2
      rw [e] at this
      rcases Nat.eq_zero_or_pos (cont (premF b (trim a).length a).2) with h0 | h0
      · have hall := (cont_eq_zero_iff _).1 h0
        have : toPoly (prim (premF b (trim a).length a).2) = 0 := by
          rw [← (trim_eq_nil_iff _)]
          have hp : ∀ x ∈ prim (premF b (trim a).length a).2, x = 0 := by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
            rw [hall y hy]; simp
          exact trim_of_all_zero _ hp
        rw [this, mul_zero]
      · have h1 : (C ((cont (premF b (trim a).length a).2 : ℤ)) : ℤ[X]) ≠ 0 :=
          C_ne_zero.2 (by exact_mod_cast h0.ne')
        rw [(mul_eq_zero.1 this.symm).resolve_left h1, mul_zero]
    exact_mod_cast cont_pos hr
  refine ⟨α, β, by exact_mod_cast hαp, by exact_mod_cast hβp, Q.map (Int.castRingHom ℝ), ?_⟩
  have := congrArg (Polynomial.map (Int.castRingHom ℝ)) hQ
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C] at this
  rw [rP_eq, rP_eq, rP_eq]
  simpa using this

/-- **The computed sequence is a remainder sequence.** -/
theorem pprs_rem : ∀ (f : ℕ) (a b : List ℤ), toPoly a ≠ 0 → (toPoly b ≠ 0 → degL b < degL a) →
    (trim a).length ≤ f → RemSeq ((pprs f a b).map rP)
  | 0, a, b, ha, _, _ => by simpa [pprs, RemSeq] using rP_ne_zero ha
  | f + 1, a, b, ha, hab, hf => by
    simp only [pprs]
    split_ifs with hb
    · simpa [RemSeq] using rP_ne_zero ha
    · have hb0 : toPoly b ≠ 0 := toPoly_ne_of_trim hb
      have hdeg := hab hb0
      have hA := natDegree_toPoly a ha
      have hB := natDegree_toPoly b hb0
      rw [← degL_eq] at hA hB
      -- the recursive fuel
      have hf' : (trim b).length ≤ f := by omega
      set c := nextRem a b
      cases f with
      | zero => omega
      | succ f =>
        have hc_lt : toPoly c ≠ 0 → degL c < degL b := by
          intro hc0
          have h1 := premF_lt hb0 (trim a).length a le_rfl
          have h2 := natDegree_toPoly c hc0
          rw [← degL_eq] at h2
          have h3 : (trim c).length ≤ ((premF b (trim a).length a).2).length := by
            simp only [c, nextRem, trim_trim]
            refine (length_trim_le _).trans ?_
            simp [scale, prim]
          omega
        have hrest := pprs_rem (f + 1) b c hb0 hc_lt hf'
        simp only [pprs] at hrest ⊢
        split_ifs with hc
        · -- `[a, b]`
          simp only [List.map_cons, List.map_nil, RemSeq]
          refine ⟨rP_ne_zero ha, rP_ne_zero hb0, nextRem_zero hb0 ?_⟩
          exact (trim_eq_nil_iff _).1 hc
        · rw [if_neg hc] at hrest
          obtain ⟨l, hl⟩ := pprs_head f c (nextRem b c)
          rw [hl] at hrest ⊢
          simp only [List.map_cons] at hrest ⊢
          exact ⟨rP_ne_zero ha, nextRem_rel hb0 (toPoly_ne_of_trim hc), hrest⟩

/-- **The primitive Sturm sequence of `F` is a Sturm sequence.** -/
theorem pprs_isSturmSeq {F : List ℤ} (hF : toPoly F ≠ 0) {f : ℕ} (hf : (trim F).length ≤ f) :
    IsSturmSeq (rP F) ((pprs f F (Dyadic.derivL F)).map rP) := by
  have hd : toPoly (Dyadic.derivL F) ≠ 0 → degL (Dyadic.derivL F) < degL F := by
    intro h
    rw [degL_eq, degL_eq, Dyadic.toPoly_derivL]
    rw [Dyadic.toPoly_derivL] at h
    exact natDegree_derivative_lt (fun h0 => h (derivative_of_natDegree_zero h0))
  refine ⟨pprs_rem f F _ hF hd hf, ?_, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := pprs_head f F (Dyadic.derivL F)
    exact ⟨l.map rP, by rw [hl]; rfl⟩
  · intro s l hl
    refine ⟨1, one_pos, ?_⟩
    cases f with
    | zero => simp [pprs] at hl
    | succ f =>
      simp only [pprs] at hl
      split_ifs at hl with h
      · simp at hl
      · obtain ⟨l', hl'⟩ := pprs_head f (Dyadic.derivL F) (nextRem F (Dyadic.derivL F))
        rw [hl'] at hl
        simp only [List.map_cons, List.cons.injEq] at hl
        rw [← hl.2.1, C_1, one_mul]
        exact Dyadic.realPoly_derivL F
  · intro hl
    cases f with
    | zero =>
      have := List.length_pos_iff.2 (fun e => hF ((trim_eq_nil_iff F).1 e))
      omega
    | succ f =>
      simp only [pprs] at hl
      split_ifs at hl with h
      · rw [← Dyadic.realPoly_derivL, Exact.realPoly, (trim_eq_nil_iff _).1 h, Polynomial.map_zero]
      · obtain ⟨l', hl'⟩ := pprs_head f (Dyadic.derivL F) (nextRem F (Dyadic.derivL F))
        rw [hl'] at hl
        simp at hl

/-- The sign of `hval N P s` is the sign of `s` at `N / 2^P`. -/
lemma sign_hval (N : ℤ) (P : ℕ) (s : List ℤ) :
    SignType.sign (hval N P s) = SignType.sign ((rP s).eval ((N : ℝ) / 2 ^ P)) := by
  have h := hval_eq N P s
  rw [rP_eq, eval_map]
  set E := (toPoly s).eval₂ (Int.castRingHom ℝ) ((N : ℝ) / 2 ^ P)
  have hpos : (0 : ℝ) < 2 ^ (P * (s.length - 1)) := by positivity
  rcases lt_trichotomy (hval N P s) 0 with hv | hv | hv
  · have h1 : ((hval N P s : ℤ) : ℝ) < 0 := by exact_mod_cast hv
    rw [h] at h1
    rw [sign_neg hv, sign_neg (neg_of_mul_neg_right h1 hpos.le)]
  · have h1 : ((hval N P s : ℤ) : ℝ) = 0 := by exact_mod_cast hv
    rw [h] at h1
    rw [hv, sign_zero, (mul_eq_zero.1 h1).resolve_left hpos.ne', sign_zero]
  · have h1 : (0 : ℝ) < ((hval N P s : ℤ) : ℝ) := by exact_mod_cast hv
    rw [h] at h1
    rw [sign_pos hv, sign_pos ((mul_pos_iff_of_pos_left hpos).1 h1)]

end QuiverMutation.Paper.LPoly

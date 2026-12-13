import QuiverMutation.BooneDeg.Step

/-!
# BOONEDEG, part B4: runs of the tame system

* `F' x = (F x).getD x`, potential `Φ` (`Φ_lt`: strictly decreasing along `F`), `endP x = F'^[Φ x] x`:
  `endP_terminal`, `endP_step` (`F x = some y → endP x = endP y`), `connected_endP`.
* `Inv a b c`: the shape of every configuration on the run from `σ a b c` (five phases),
  `Inv_step`, `Inv_endP`.
* `term_cases`: the terminal point of the run from `σ a b c` is either `goal e` (then `a, b, c` are
  `un`-values and the machine halts) or carries the inert coordinates `a, b, c`.
* `endP_valid`: if `U` reaches `(0,0)` from `Y n e` in exactly `t` steps, the run from
  `σ (un e) (un n) (un t)` ends at `goal e`.
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach

/-! ### Termination -/

/-- One step, or stay. -/
noncomputable def F' (x : Vec 9) : Vec 9 := (F x).getD x

/-- Phase weight. -/
def wph (p : ℤ) : ℕ := if p = 0 then 4 else if p = 1 then 3 else if p = 2 then 2 else if p = 3 then 1 else 0

/-- The potential. -/
def Φ (x : Vec 9) : ℕ :=
  wph (x 0) + (x 3).natAbs + (x 5).natAbs + (x 6).natAbs + (x 7).natAbs + (x 8).natAbs

theorem pop_lt {x : ℤ} (h : x % 3 = 1) : (x / 3).natAbs < x.natAbs := by omega

theorem Φ_lt {x y : Vec 9} (h : F x = some y) : Φ y < Φ x := by
  unfold F at h
  split_ifs at h with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  · cases h; simp [Φ, wph, h0]
  · cases h; have := pop_lt h4; simp [Φ, wph, h2]; omega
  · cases h; simp [Φ, wph, h2, h5]
  · cases h; simp [Φ, wph, h6, h7, h8]
  · cases h; have := pop_lt h9.2; simp [Φ, wph, h6, h7]; omega
  · obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 h
    have := pop_lt h12; simp [Φ, wph, h10, h11.1, h11.2]; omega
  · cases h; simp [Φ, wph, h10, h11.1, h11.2, h13.2.2]
  · cases h; have := pop_lt h16; simp [Φ, wph, h14, h15.2.2.1, h15.2.2.2.1, h15.2.2.2.2]; omega
  · cases h; have := pop_lt h17.2; simp [Φ, wph, h14, h15.2.2.1, h15.2.2.2.1, h15.2.2.2.2, h17.1]; omega

theorem F'_of_none {x : Vec 9} (h : F x = none) : F' x = x := by simp [F', h]

theorem F'_of_some {x y : Vec 9} (h : F x = some y) : F' x = y := by simp [F', h]

theorem iter_stable {x : Vec 9} (h : F x = none) (k : ℕ) : F'^[k] x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, F'_of_none h, ih]

theorem iter_terminal (k : ℕ) : ∀ x : Vec 9, Φ x ≤ k → F (F'^[k] x) = none := by
  induction k with
  | zero =>
    intro x hx
    cases h : F x with
    | none => exact h
    | some y => have := Φ_lt h; omega
  | succ k ih =>
    intro x hx
    cases h : F x with
    | none => rw [iter_stable h]; exact h
    | some y =>
      rw [Function.iterate_succ_apply, F'_of_some h]
      exact ih y (by have := Φ_lt h; omega)

/-- The terminal point of the run from `x`. -/
noncomputable def endP (x : Vec 9) : Vec 9 := F'^[Φ x] x

theorem endP_terminal (x : Vec 9) : F (endP x) = none := iter_terminal _ x le_rfl

theorem iter_eq_endP {x : Vec 9} {k : ℕ} (hk : Φ x ≤ k) : F'^[k] x = endP x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply]
  exact iter_stable (endP_terminal x) j

theorem endP_step {x y : Vec 9} (h : F x = some y) : endP x = endP y := by
  have hl := Φ_lt h
  obtain ⟨k, hk⟩ : ∃ k, Φ x = k + 1 := ⟨Φ x - 1, by omega⟩
  rw [endP, hk, Function.iterate_succ_apply, F'_of_some h, iter_eq_endP (by omega)]

theorem endP_of_none {x : Vec 9} (h : F x = none) : endP x = x := iter_stable h _

theorem connected_iter (x : Vec 9) (k : ℕ) : Connected rules x (F'^[k] x) := by
  induction k with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases h : F (F'^[k] x) with
    | none => rw [F'_of_none h]; exact ih
    | some y => rw [F'_of_some h]; exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ (step_of_F h))

theorem connected_endP (x : Vec 9) : Connected rules x (endP x) := connected_iter x _

/-! ### Counter and tape arithmetic -/

/-- `gi j y = 3^j y + un j`: `j` pushes of a digit `1`. -/
def gi (j : ℕ) (y : ℤ) : ℤ := (fun z : ℤ => 3 * z + 1)^[j] y

theorem gi_succ (j : ℕ) (y : ℤ) : gi (j + 1) y = gi j (3 * y + 1) := Function.iterate_succ_apply _ _ _

theorem gi_zero_eq (j : ℕ) : gi j 0 = un j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [gi, Function.iterate_succ_apply', ← gi, ih]; rfl

theorem un_succ_emod (i : ℕ) : un (i + 1) % 3 = 1 := by simp only [un]; omega
theorem un_succ_div (i : ℕ) : un (i + 1) / 3 = un i := by simp only [un]; omega

theorem un_emod_cases (i : ℕ) : (un i = 0 ∧ i = 0) ∨ (∃ i', i = i' + 1 ∧ un i % 3 = 1 ∧ un i / 3 = un i') := by
  cases i with
  | zero => left; exact ⟨rfl, rfl⟩
  | succ i => right; exact ⟨i, rfl, un_succ_emod i, un_succ_div i⟩

theorem gi_eq_un {j m : ℕ} {y : ℤ} (h : gi j y = un m) : j ≤ m ∧ y = un (m - j) := by
  induction j generalizing y with
  | zero => simpa [gi] using h
  | succ j ih =>
    rw [gi_succ] at h
    obtain ⟨hj, hy⟩ := ih h
    rcases un_emod_cases (m - j) with ⟨h0, -⟩ | ⟨i', hi', -, -⟩
    · rw [h0] at hy; omega
    · rw [hi'] at hy
      simp only [un] at hy
      refine ⟨by omega, ?_⟩
      rw [show m - (j + 1) = i' by omega]
      omega

/-- The value of the tape `d₀ :: L`. -/
noncomputable def tv (L : List ℕ) : ℤ := (tapeVal T (T.d₀ :: L) : ℕ)

theorem tv_eq (L : List ℕ) : tv L = Mz * (tapeVal T L : ℤ) + c0 := by
  rw [tv, tapeVal_one, Mz, c0]; push_cast; ring

theorem tv_emod (L : List ℕ) : tv L % Mz = c0 := by rw [tv_eq, emod_c0]

theorem tv_div (L : List ℕ) : tv L / Mz = tapeVal T L := by rw [tv_eq, ediv_c0]

theorem tv_nil : tv [] = c0 := by rw [tv_eq]; simp [tapeVal]

theorem tv_ins (L : List ℕ) : Mz ^ 2 * (tv L / Mz) + (Mz * b1 + c0) = tv (T.dBit1 :: L) := by
  rw [tv_div, tv, tapeVal_ins, Mz, b1, c0]; push_cast; ring

theorem tv_ins2 (L : List ℕ) :
    Mz ^ 3 * (tv L / Mz) + (Mz ^ 2 * b0 + Mz * b1 + c0) = tv (T.dBit1 :: T.dBit0 :: L) := by
  rw [tv_div, tv, tapeVal_ins, tapeVal_cons, Mz, b0, b1, c0]; push_cast; ring

theorem Y_eq (n e : ℕ) :
    Y n e = (s0, tv (List.replicate (n + 1) T.dBit1 ++ T.dBit0 :: List.replicate e T.dBit1)) := by
  rw [Y, input_mEnc]; rfl

theorem runU_none_add {t : ℕ} {p : ℤ × ℤ} (h : runU t p = none) (k : ℕ) : runU (t + k) p = none := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← add_assoc, runU_succ', ih]; rfl

/-! ### The invariant of the runs from `σ` -/

/-- The shape of the configurations on the run from `σ a b c`. -/
def Inv (a b c : ℤ) (x : Vec 9) : Prop :=
  x = σ a b c ∨
  (∃ j : ℕ, x 0 = 1 ∧ x 1 = s0 ∧ a = gi j (x 3) ∧ x 2 = tv (List.replicate j T.dBit1) ∧ x 4 = a ∧
    x 5 = b ∧ x 6 = b ∧ x 7 = c ∧ x 8 = c) ∨
  (∃ e j : ℕ, x 0 = 2 ∧ x 1 = s0 ∧ x 3 = 0 ∧ a = un e ∧ b = gi j (x 5) ∧
    x 2 = tv (List.replicate (j + 1) T.dBit1 ++ T.dBit0 :: List.replicate e T.dBit1) ∧ x 4 = a ∧ x 6 = b ∧
    x 7 = c ∧ x 8 = c) ∨
  (∃ n e j : ℕ, x 0 = 3 ∧ x 3 = 0 ∧ x 5 = 0 ∧ a = un e ∧ b = un n ∧ c = gi j (x 7) ∧
    runU j (Y n e) = some (x 1, x 2) ∧ x 4 = a ∧ x 6 = b ∧ x 8 = c) ∨
  (∃ n e t i k : ℕ, x = mk9 4 0 0 0 a 0 (un i) 0 (un k) ∧ a = un e ∧ b = un n ∧ c = un t ∧
    runU t (Y n e) = some (0, 0))

theorem F_σ (a b c : ℤ) : F (σ a b c) = some (mk9 1 s0 c0 a a b b c c) := by simp [F, σ]

theorem Inv_step {a b c : ℤ} {x y : Vec 9} (hx : Inv a b c x) (h : F x = some y) : Inv a b c y := by
  rcases hx with rfl | ⟨j, h0, h1, ha, h2, h4, h5, h6, h7, h8⟩ | ⟨e, j, h0, h1, h3, ha, hb, h2, h4, h6, h7, h8⟩ |
    ⟨n, e, j, h0, h3, h5, ha, hb, hc, hr, h4, h6, h8⟩ | ⟨n, e, t, i, k, rfl, ha, hb, hc, hr⟩
  · rw [F_σ] at h; cases h
    right; left
    exact ⟨0, rfl, rfl, rfl, by rw [List.replicate_zero, tv_nil]; rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [F, if_neg (by rw [h0]; norm_num), if_pos h0, if_pos (by rw [h2]; exact tv_emod _)] at h
    split_ifs at h with hA hB
    · cases h
      right; left
      refine ⟨j + 1, rfl, h1, ?_, ?_, h4, h5, h6, h7, h8⟩
      · show a = gi (j + 1) (x 3 / 3)
        rw [gi_succ, ← eq_of_emod3 hA]; exact ha
      · show Mz ^ 2 * (x 2 / Mz) + (Mz * b1 + c0) = _
        rw [h2, tv_ins, List.replicate_succ]
    · cases h
      right; right; left
      refine ⟨j, 0, rfl, h1, rfl, ?_, ?_, ?_, h4, h6, h7, h8⟩
      · rw [ha, hB, gi_zero_eq]
      · show b = x 5; exact h5.symm
      · show Mz ^ 3 * (x 2 / Mz) + (Mz ^ 2 * b0 + Mz * b1 + c0) = _
        rw [h2, tv_ins2]; rfl
  · rw [F, if_neg (by rw [h0]; norm_num), if_neg (by rw [h0]; norm_num), if_pos h0, if_pos h3] at h
    split_ifs at h with hA hB
    · cases h
      right; right; right; left
      refine ⟨j, e, 0, rfl, rfl, rfl, ha, ?_, h7.symm, ?_, h4, h6, h8⟩
      · rw [hb, hA, gi_zero_eq]
      · rw [Y_eq, ← h1, ← h2]; rfl
    · cases h
      right; right; left
      refine ⟨e, j + 1, rfl, h1, rfl, ha, ?_, ?_, h4, h6, h7, h8⟩
      · show b = gi (j + 1) (x 5 / 3)
        rw [gi_succ, ← eq_of_emod3 hB.2]; exact hb
      · show Mz ^ 2 * (x 2 / Mz) + (Mz * b1 + c0) = _
        rw [h2, tv_ins, List.replicate_succ]; rfl
  · rw [F, if_neg (by rw [h0]; norm_num), if_neg (by rw [h0]; norm_num), if_neg (by rw [h0]; norm_num),
      if_pos h0, if_pos ⟨h3, h5⟩] at h
    split_ifs at h with hA hB
    · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
      right; right; right; left
      refine ⟨n, e, j + 1, rfl, rfl, rfl, ha, hb, ?_, ?_, h4, h6, h8⟩
      · show c = gi (j + 1) (x 7 / 3)
        rw [gi_succ, ← eq_of_emod3 hA]; exact hc
      · rw [runU_succ', hr]; exact hp
    · cases h
      obtain ⟨e1, e2, e7⟩ := hB
      right; right; right; right
      refine ⟨n, e, j, n, j, ?_, ha, hb, ?_, ?_⟩
      · rw [h4, h6, h8, hb, hc, e7, gi_zero_eq]
      · rw [hc, e7, gi_zero_eq]
      · rw [hr, e1, e2]
  · rcases un_emod_cases i with ⟨hi0, rfl⟩ | ⟨i', rfl, hi1, hi2⟩
    · rcases un_emod_cases k with ⟨hk0, rfl⟩ | ⟨k', rfl, hk1, hk2⟩
      · simp [F, hi0] at h
      · simp only [F, mk9_0, mk9_1, mk9_2, mk9_3, mk9_5, mk9_6, mk9_7, mk9_8, mk9_4, hi0, hk1, hk2] at h
        simp at h
        cases h
        right; right; right; right
        exact ⟨n, e, t, 0, k', by rfl, ha, hb, hc, hr⟩
    · simp only [F, mk9_0, mk9_1, mk9_2, mk9_3, mk9_5, mk9_6, mk9_7, mk9_8, mk9_4, hi1, hi2] at h
      simp at h
      cases h
      right; right; right; right
      exact ⟨n, e, t, i', k, rfl, ha, hb, hc, hr⟩

theorem Inv_iter {a b c : ℤ} {x : Vec 9} (hx : Inv a b c x) (k : ℕ) : Inv a b c (F'^[k] x) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases h : F (F'^[k] x) with
    | none => rw [F'_of_none h]; exact ih
    | some y => rw [F'_of_some h]; exact Inv_step ih h

theorem Inv_endP (a b c : ℤ) : Inv a b c (endP (σ a b c)) := Inv_iter (Or.inl rfl) _

/-! ### Terminal points of the runs from `σ` -/

theorem term_cases {a b c : ℤ} {z : Vec 9} (hI : Inv a b c z) (hF : F z = none) :
    (∃ n e t : ℕ, a = un e ∧ b = un n ∧ c = un t ∧ runU t (Y n e) = some (0, 0) ∧ z = goal e) ∨
      (z 0 ≠ 4 ∧ z 4 = a ∧ z 6 = b ∧ z 8 = c) := by
  rcases hI with rfl | ⟨j, h0, h1, ha, h2, h4, h5, h6, h7, h8⟩ | ⟨e, j, h0, h1, h3, ha, hb, h2, h4, h6, h7, h8⟩ |
    ⟨n, e, j, h0, h3, h5, ha, hb, hc, hr, h4, h6, h8⟩ | ⟨n, e, t, i, k, rfl, ha, hb, hc, hr⟩
  · rw [F_σ] at hF; cases hF
  · exact Or.inr ⟨by rw [h0]; norm_num, h4, h6, h8⟩
  · exact Or.inr ⟨by rw [h0]; norm_num, h4, h6, h8⟩
  · exact Or.inr ⟨by rw [h0]; norm_num, h4, h6, h8⟩
  · rcases un_emod_cases i with ⟨hi0, rfl⟩ | ⟨i', rfl, hi1, hi2⟩
    · rcases un_emod_cases k with ⟨hk0, rfl⟩ | ⟨k', rfl, hk1, hk2⟩
      · left
        refine ⟨n, e, t, ha, hb, hc, hr, ?_⟩
        rw [goal, ha]; rfl
      · simp only [F, mk9_0, mk9_1, mk9_2, mk9_3, mk9_5, mk9_6, mk9_7, mk9_8, mk9_4, hi0, hk1, hk2] at hF
        simp at hF
    · simp only [F, mk9_0, mk9_1, mk9_2, mk9_3, mk9_5, mk9_6, mk9_7, mk9_8, mk9_4, hi1, hi2] at hF
      simp at hF

/-- **Valid runs succeed**: if `U` reaches `(0,0)` from `Y n e` in exactly `t` steps, the run from
`σ (un e) (un n) (un t)` ends at `goal e`. -/
theorem endP_valid {n e t : ℕ} (h : runU t (Y n e) = some (0, 0)) :
    endP (σ (un e) (un n) (un t)) = goal e := by
  have hI := Inv_endP (un e) (un n) (un t)
  have hF := endP_terminal (σ (un e) (un n) (un t))
  set z := endP (σ (un e) (un n) (un t))
  rcases hI with hz | ⟨j, h0, h1, ha, h2, h4, h5, h6, h7, h8⟩ | ⟨e', j, h0, h1, h3, ha, hb, h2, h4, h6, h7, h8⟩ |
    ⟨n', e', j, h0, h3, h5, ha, hb, hc, hr, h4, h6, h8⟩ | hd
  · rw [hz, F_σ] at hF; cases hF
  · obtain ⟨-, hz3⟩ := gi_eq_un ha.symm
    rw [F, if_neg (by rw [h0]; norm_num), if_pos h0, if_pos (by rw [h2]; exact tv_emod _)] at hF
    split_ifs at hF with hA hB
    rcases un_emod_cases (e - j) with ⟨h00, -⟩ | ⟨i', -, h1', -⟩
    · rw [hz3, h00] at hB; exact absurd rfl hB
    · rw [hz3] at hA; exact absurd h1' hA
  · obtain ⟨-, hz5⟩ := gi_eq_un hb.symm
    rw [F, if_neg (by rw [h0]; norm_num), if_neg (by rw [h0]; norm_num), if_pos h0, if_pos h3] at hF
    split_ifs at hF with hA hB
    rcases un_emod_cases (n - j) with ⟨h00, -⟩ | ⟨i', -, h1', -⟩
    · rw [hz5, h00] at hA; exact absurd rfl hA
    · exact (hB ⟨by rw [h2]; exact tv_emod _, by rw [hz5]; exact h1'⟩).elim
  · have he : e' = e := un_inj ha.symm
    have hn : n' = n := un_inj hb.symm
    subst he hn
    obtain ⟨hjt, hz7⟩ := gi_eq_un hc.symm
    rw [F, if_neg (by rw [h0]; norm_num), if_neg (by rw [h0]; norm_num), if_neg (by rw [h0]; norm_num),
      if_pos h0, if_pos ⟨h3, h5⟩] at hF
    split_ifs at hF with hA hB
    · have hs : U.step (z 1, z 2) = none := Option.map_eq_none_iff.1 hF
      have hj1 : runU (j + 1) (Y n' e') = none := by rw [runU_succ', hr]; exact hs
      have htj : j + 1 ≤ t := by
        rcases un_emod_cases (t - j) with ⟨h00, -⟩ | ⟨i', hi', -, -⟩
        · rw [hz7, h00] at hA; norm_num at hA
        · omega
      have := runU_none_add hj1 (t - (j + 1))
      rw [show j + 1 + (t - (j + 1)) = t by omega, h] at this
      cases this
    · rcases un_emod_cases (t - j) with ⟨h00, -⟩ | ⟨i', -, h1', -⟩
      · have htj : t = j := by
          have : t - j = 0 := by
            rcases (t - j).eq_zero_or_pos with h' | h'
            · exact h'
            · exfalso
              obtain ⟨m, hm⟩ : ∃ m, t - j = m + 1 := ⟨t - j - 1, by omega⟩
              rw [hm, un] at h00; have := un_nonneg m; omega
          omega
        subst htj
        rw [h] at hr
        simp only [Option.some.injEq, Prod.mk.injEq] at hr
        exact (hB ⟨hr.1.symm, hr.2.symm, by rw [hz7, h00]⟩).elim
      · rw [hz7] at hA; exact absurd h1' hA
  · rcases term_cases (Or.inr (Or.inr (Or.inr (Or.inr hd)))) hF with
      ⟨n', e', t', ha, -, -, -, hz⟩ | ⟨h4, -⟩
    · rw [hz, un_inj ha]
    · obtain ⟨n', e', t', i, k, hz, -⟩ := hd
      rw [hz] at h4; exact absurd rfl h4

end BooneDeg

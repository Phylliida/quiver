import QuiverMutation.Paper.Descent.Thm58
import QuiverMutation.Paper.Cert.Intro

/-!
# Paper §5.1: Example 5.3, and the three-step table of §1.2 (for every `m ≥ 1`)

`U = U_m`, `w = (1, -(4m+5), 4m+1)`. Lean labels `0, 1, 2` are the paper's labels `1, 2, 3`. The run is
`S0 → S1 → S2 → S3 → done W_m`: three crossings (two reflections and one division with `k = m`).
The first chosen second label is `y = 2` (paper: label 2) when `bl(4m+5) = bl(4m+1)` and `y = 3` (paper:
label 3) when `4m+5` has one more binary digit, as for `m = 1, 3, 7`. In the first case there are three
sweeps of one crossing each; in the second the first sweep crosses labels 2 and 3 (paper labels).
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.DyadicDescent (bitLen bitLen_mono bitLen_lt_of_two_mul_le bitLen_pos)

/-! ### Arithmetic of `U_m` -/

section Arith

variable (m : ℤ)

lemma pair_Um (x y : Vec 3) : pair (Um m) x y =
    2 * x 0 * y 0 + 2 * x 1 * y 1 + 2 * x 2 * y 2 - (2 * m + 2) * (x 0 * y 1 + x 1 * y 0) +
      2 * m * (x 0 * y 2 + x 2 * y 0) - 2 * (x 1 * y 2 + x 2 * y 1) := by
  simp only [pair, Um, dotProduct, mulVec, Fin.sum_univ_three, Matrix.add_apply, transpose_apply]
  simp
  ring

lemma dot_wm (x : Vec 3) : wm m ⬝ᵥ x = x 0 - (4 * m + 5) * x 1 + (4 * m + 1) * x 2 := by
  simp [wm, dotProduct, Fin.sum_univ_three]; ring

end Arith

/-- `bl(2u - 1) > bl(u)` for odd `u ≥ 3`. -/
lemma bitLen_lt_two_mul_sub_one {u : ℤ} (hu : 3 ≤ u) (hodd : u % 2 = 1) : bitLen u < bitLen (2 * u - 1) := by
  unfold bitLen
  rw [Nat.lt_size]
  have h1 : u.natAbs < 2 ^ Nat.size u.natAbs := Nat.lt_size_self _
  have h2 : 0 < Nat.size u.natAbs := Nat.size_pos.2 (by omega)
  have h3 : 2 ^ (Nat.size u.natAbs - 1) ≤ u.natAbs := Nat.lt_size.1 (by omega)
  have h4 : 2 ^ Nat.size u.natAbs = 2 * 2 ^ (Nat.size u.natAbs - 1) := by
    rw [← pow_succ']; congr 1; omega
  -- `u` is odd and `≥ 3`, so it is not a power of two: `2^(s-1) < u`
  have h5 : 2 ^ (Nat.size u.natAbs - 1) ≠ u.natAbs := by
    intro e
    have hs : 2 ≤ Nat.size u.natAbs := by
      by_contra h; push Not at h
      have : Nat.size u.natAbs - 1 = 0 := by omega
      rw [this] at e; omega
    have : 2 ∣ 2 ^ (Nat.size u.natAbs - 1) := dvd_pow_self 2 (by omega)
    rw [e] at this
    omega
  have h6 : 2 ^ (Nat.size u.natAbs - 1) + 1 ≤ u.natAbs := by omega
  have : (2 * u - 1).natAbs = 2 * u.natAbs - 1 := by omega
  rw [this]
  omega

/-! ### Generic helpers for evaluating the run -/

section Helpers

variable {n : ℕ} {U : Mat n} {w : Vec n}

lemma chosen_of {S : DState n} {x y : Fin n} (hxy : IsPartner U w S x y)
    (hy : ∀ a b, IsPartner U w S a b → b = y ∨ LowerPrio w S y b)
    (hx : ∀ a, IsPartner U w S a y → a = x) : Chosen U w S x y :=
  ⟨hxy, fun y' ⟨a, ha⟩ => hy a y' ha, fun x' h => Or.inl (hx x' h)⟩

lemma crossing_eq {S S' : DState n} {p q u v : Fin n} (hu : crossU w S p q = u)
    (hv : crossV w S p q = v) (hg : gapOK (S.ht w u) (S.ht w v) (S.con U u v))
    (hS' : crossCand U w S p q = S') (hpu : 0 < S'.ht w u) (hpv : 0 < S'.ht w v) :
    crossing U w S p q = some S' := by
  unfold crossing
  rw [hu, hv, if_pos hg, hS', if_pos ⟨hpu, hpv⟩]

lemma crossCand_eq {S : DState n} {p q u v : Fin n} (hu : crossU w S p q = u)
    (hv : crossV w S p q = v) {sl : Equiv.Perm (Fin n)} (hsl : (S.swapSlots p q).slot = sl)
    {vv : Fin n → Vec n} (hvv : crossVecs U w S u v = vv) : crossCand U w S p q = ⟨sl, vv⟩ := by
  simp only [crossCand, hu, hv, hsl, hvv]

lemma moveRes_eq_next {S S' : DState n} {t g z : Fin n} (hne : S.pos t ≠ g)
    (hz : S.slot (nbSlot (S.pos t) g) = z) (hc : 0 < S.con U t z)
    (hcr : crossing U w S t z = some S') : moveRes U w t g S = .next S' := by
  unfold moveRes
  rw [if_neg hne]
  simp only [hz]
  rw [if_neg (by omega), if_neg (by omega), hcr]

end Helpers

/-! ### The states of the run -/

/-- `e_1, -e_2, e_3`. -/
def S0 (m : ℤ) : DState 3 := initState (wm m)

def S1 (m : ℤ) : DState 3 := ⟨Equiv.swap 0 1, ![![1, 0, 0], ![-(2 * m + 2), -1, 0], ![0, 0, 1]]⟩

def S2 (m : ℤ) : DState 3 :=
  ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), ![![1, 0, 0], ![-(2 * m + 2), -1, 0], ![-(2 * m), 0, 1]]⟩

def S3 (m : ℤ) : DState 3 :=
  ⟨(Equiv.swap 1 0).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 1)),
    ![![1, 0, 0], ![-2, -(m + 1), -(m + 2)], ![0, m, m + 1]]⟩

section Run

variable {m : ℤ} (hm : 1 ≤ m)
include hm

lemma S0_v : (S0 m).v = ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]] := by
  have h1 : Int.sign (wm m 1) = -1 := by
    simp only [wm]; exact Int.sign_eq_neg_one_of_neg (by simp; omega)
  have h0 : Int.sign (wm m 0) = 1 := by simp [wm]
  have h2 : Int.sign (wm m 2) = 1 := by
    simp only [wm]; exact Int.sign_eq_one_of_pos (by simp; omega)
  funext ℓ; fin_cases ℓ <;> (ext i; fin_cases i) <;> simp [S0, initState, h0, h1, h2, simple]

lemma S0_ht : ∀ ℓ, (S0 m).ht (wm m) ℓ = ![1, 4 * m + 5, 4 * m + 1] ℓ := by
  intro ℓ; fin_cases ℓ <;> simp [DState.ht, dotProduct, Fin.sum_univ_three, wm, S0_v hm]

lemma S0_con (a b : Fin 3) : 0 < (S0 m).con (Um m) a b := by
  fin_cases a <;> fin_cases b <;> simp [DState.con, pair_Um, S0_v hm] <;> nlinarith

omit hm in
lemma S1_ht : ∀ ℓ, (S1 m).ht (wm m) ℓ = ![1, 2 * m + 3, 4 * m + 1] ℓ := by
  intro ℓ; fin_cases ℓ <;> simp [DState.ht, dotProduct, Fin.sum_univ_three, wm, S1] <;> ring

omit hm in
lemma S1_con : (S1 m).con (Um m) 0 1 = -(2 * m + 2) ∧ (S1 m).con (Um m) 0 2 = 2 * m ∧
    (S1 m).con (Um m) 1 2 = 2 - 4 * m ^ 2 - 4 * m := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [DState.con, pair_Um, S1] <;> ring

omit hm in
lemma S2_ht : ∀ ℓ, (S2 m).ht (wm m) ℓ = ![1, 2 * m + 3, 2 * m + 1] ℓ := by
  intro ℓ; fin_cases ℓ <;> simp [DState.ht, dotProduct, Fin.sum_univ_three, wm, S2] <;> ring

omit hm in
lemma S2_con : (S2 m).con (Um m) 0 1 = -(2 * m + 2) ∧ (S2 m).con (Um m) 0 2 = -(2 * m) ∧
    (S2 m).con (Um m) 1 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [DState.con, pair_Um, S2] <;> ring

omit hm in
lemma S3_ht : ∀ ℓ, (S3 m).ht (wm m) ℓ = 1 := by
  intro ℓ; fin_cases ℓ <;> simp [DState.ht, dotProduct, Fin.sum_univ_three, wm, S3] <;> ring

omit hm in
lemma S3_con : (S3 m).con (Um m) 0 1 = -2 ∧ (S3 m).con (Um m) 0 2 = 0 ∧
    (S3 m).con (Um m) 1 2 = -2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [DState.con, pair_Um, S3] <;> ring

lemma S0_con01 : (S0 m).con (Um m) 0 1 = 2 * m + 2 := by
  simp [DState.con, pair_Um, S0_v hm]

lemma S0_con02 : (S0 m).con (Um m) 0 2 = 2 * m := by
  simp [DState.con, pair_Um, S0_v hm]

lemma S0_con12 : (S0 m).con (Um m) 1 2 = 2 := by
  simp [DState.con, pair_Um, S0_v hm]

omit hm in
lemma S0_pos (ℓ : Fin 3) : (S0 m).pos ℓ = ℓ := by simp [S0, initState, DState.pos]

/-! #### Bit lengths -/

omit hm in
lemma bitLen_one : bitLen (1 : ℤ) = 1 := by decide

omit hm in
lemma bitLen_le_succ {u v : ℤ} (hu : 0 < u) (hv : 0 ≤ v) (h : v ≤ 2 * u) :
    bitLen v ≤ bitLen u + 1 := by
  unfold bitLen
  apply Nat.size_le.2
  have h1 : u.natAbs < 2 ^ Nat.size u.natAbs := Nat.lt_size_self _
  rw [pow_succ]
  omega

lemma bl_a : bitLen (2 * m + 3) + 1 = bitLen (4 * m + 5) := by
  have h1 := bitLen_lt_two_mul_sub_one (u := 2 * m + 3) (by omega) (by omega)
  have h2 := bitLen_le_succ (u := 2 * m + 3) (v := 4 * m + 5) (by omega) (by omega) (by omega)
  rw [show 2 * (2 * m + 3) - 1 = 4 * m + 5 by ring] at h1
  omega

lemma bl_b : bitLen (2 * m + 1) + 1 = bitLen (4 * m + 1) := by
  have h1 := bitLen_lt_two_mul_sub_one (u := 2 * m + 1) (by omega) (by omega)
  have h2 := bitLen_le_succ (u := 2 * m + 1) (v := 4 * m + 1) (by omega) (by omega) (by omega)
  rw [show 2 * (2 * m + 1) - 1 = 4 * m + 1 by ring] at h1
  omega

lemma bl_c : bitLen (4 * m + 1) ≤ bitLen (4 * m + 5) ∧ bitLen (4 * m + 5) ≤ bitLen (4 * m + 1) + 1 :=
  ⟨bitLen_mono (by omega) (by omega), bitLen_le_succ (by omega) (by omega) (by omega)⟩

lemma bl_d : bitLen (2 * m + 1) ≤ bitLen (2 * m + 3) ∧ bitLen (2 * m + 3) ≤ bitLen (2 * m + 1) + 1 :=
  ⟨bitLen_mono (by omega) (by omega), bitLen_le_succ (by omega) (by omega) (by omega)⟩

lemma bl_e : 1 < bitLen (2 * m + 1) := by
  have := bitLen_lt_of_two_mul_le (u := 1) (v := 2 * m + 1) (by norm_num) (by omega)
  rw [bitLen_one] at this; exact this

/-! #### The three moves -/

lemma move1 (y : Fin 3) (hy : y ≠ 0) : moveRes (Um m) (wm m) 0 y (S0 m) = .next (S1 m) := by
  have hht := S0_ht hm
  have hu : crossU (wm m) (S0 m) 0 1 = 0 := by
    unfold crossU; rw [hht, hht]; simp; omega
  have hv : crossV (wm m) (S0 m) 0 1 = 1 := by
    unfold crossV; rw [hht, hht]; simp; omega
  have hnd : ¬ IsDiv ((S0 m).ht (wm m) 0) ((S0 m).ht (wm m) 1) ((S0 m).con (Um m) 0 1) := by
    rw [hht, hht, S0_con01 hm]; simp [IsDiv]; omega
  have heta : eta ((S0 m).ht (wm m) 0) ((S0 m).ht (wm m) 1) ((S0 m).con (Um m) 0 1) = 1 := by
    rw [hht, hht, S0_con01 hm]; simp [eta]; omega
  have hcand : crossCand (Um m) (wm m) (S0 m) 0 1 = S1 m := by
    rw [crossCand_eq hu hv (sl := Equiv.swap 0 1) (by
        show (Equiv.swap ((S0 m).pos 0) ((S0 m).pos 1)).trans (S0 m).slot = _
        rw [S0_pos, S0_pos]; ext a; simp [S0, initState])
      (vv := (S1 m).v) ?_]
    · rfl
    rw [crossVecs_refl hnd, heta, one_smul, S0_con01 hm, S0_v hm]
    funext ℓ; fin_cases ℓ <;> (ext i; fin_cases i) <;> simp [S1] <;> ring
  refine moveRes_eq_next (z := 1) ?_ ?_ (S0_con hm 0 1) ?_
  · rw [S0_pos]; exact hy.symm
  · rw [S0_pos]; simp only [S0, initState, Equiv.Perm.coe_one, id]
    fin_cases y <;> simp at hy ⊢ <;> decide
  · refine crossing_eq hu hv ?_ hcand ?_ ?_
    · rw [hht, hht, S0_con01 hm]; refine ⟨?_, ?_⟩ <;> simp <;> nlinarith
    · rw [S1_ht]; simp
    · rw [S1_ht]; simp; omega

omit hm in
lemma S1_pos : (S1 m).pos 0 = 1 ∧ (S1 m).pos 1 = 0 ∧ (S1 m).pos 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

omit hm in
lemma S2_pos : (S2 m).pos 0 = 2 ∧ (S2 m).pos 1 = 0 ∧ (S2 m).pos 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

lemma move2 : moveRes (Um m) (wm m) 0 2 (S1 m) = .next (S2 m) := by
  have hht := S1_ht (m := m)
  obtain ⟨c01, c02, c12⟩ := S1_con (m := m)
  obtain ⟨p0, p1, p2⟩ := S1_pos (m := m)
  have hu : crossU (wm m) (S1 m) 0 2 = 0 := by
    unfold crossU; rw [hht, hht]; simp; omega
  have hv : crossV (wm m) (S1 m) 0 2 = 2 := by
    unfold crossV; rw [hht, hht]; simp; omega
  have hnd : ¬ IsDiv ((S1 m).ht (wm m) 0) ((S1 m).ht (wm m) 2) ((S1 m).con (Um m) 0 2) := by
    rw [hht, hht, c02]; simp [IsDiv]; omega
  have heta : eta ((S1 m).ht (wm m) 0) ((S1 m).ht (wm m) 2) ((S1 m).con (Um m) 0 2) = 1 := by
    rw [hht, hht, c02]; simp [eta]; omega
  have hcand : crossCand (Um m) (wm m) (S1 m) 0 2 = S2 m := by
    rw [crossCand_eq hu hv (sl := (Equiv.swap 1 2).trans (Equiv.swap 0 1)) (by
        show (Equiv.swap ((S1 m).pos 0) ((S1 m).pos 2)).trans (S1 m).slot = _
        rw [p0, p2]; rfl)
      (vv := (S2 m).v) ?_]
    · rfl
    rw [crossVecs_refl hnd, heta, one_smul, c02]
    funext ℓ; fin_cases ℓ <;> (ext i; fin_cases i) <;> simp [S1, S2] <;> ring
  refine moveRes_eq_next (z := 2) ?_ ?_ (by rw [c02]; omega) ?_
  · rw [p0]; decide
  · rw [p0]; rfl
  · refine crossing_eq hu hv ?_ hcand ?_ ?_
    · rw [hht, hht, c02]; refine ⟨?_, ?_⟩ <;> simp <;> nlinarith
    · rw [S2_ht]; simp
    · rw [S2_ht]; simp; omega

lemma move3 : moveRes (Um m) (wm m) 2 0 (S2 m) = .next (S3 m) := by
  have hht := S2_ht (m := m)
  obtain ⟨c01, c02, c12⟩ := S2_con (m := m)
  have c21 : (S2 m).con (Um m) 2 1 = 2 := by rw [con_comm]; exact c12
  obtain ⟨p0, p1, p2⟩ := S2_pos (m := m)
  have hu : crossU (wm m) (S2 m) 2 1 = 2 := by
    unfold crossU; rw [hht, hht]; simp
  have hv : crossV (wm m) (S2 m) 2 1 = 1 := by
    unfold crossV; rw [hht, hht]; simp
  have hd : IsDiv ((S2 m).ht (wm m) 2) ((S2 m).ht (wm m) 1) ((S2 m).con (Um m) 2 1) := by
    rw [hht, hht, c21]; simp [IsDiv]; omega
  have hk : (S2 m).ht (wm m) 2 / ((S2 m).ht (wm m) 1 - (S2 m).ht (wm m) 2) = m := by
    rw [hht, hht]; simp; omega
  have hcand : crossCand (Um m) (wm m) (S2 m) 2 1 = S3 m := by
    rw [crossCand_eq hu hv (sl := (Equiv.swap 1 0).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 1))) (by
        show (Equiv.swap ((S2 m).pos 2) ((S2 m).pos 1)).trans (S2 m).slot = _
        rw [p2, p1]; rfl)
      (vv := (S3 m).v) ?_]
    · rfl
    rw [crossVecs_div (by decide) hd, hk]
    funext ℓ; fin_cases ℓ <;> (ext i; fin_cases i) <;> simp [S2, S3, Function.update_apply] <;> ring
  refine moveRes_eq_next (z := 1) ?_ ?_ (by rw [c21]; omega) ?_
  · rw [p2]; decide
  · rw [p2]; rfl
  · refine crossing_eq hu hv ?_ hcand ?_ ?_
    · rw [hht, hht, c21]; refine ⟨?_, ?_⟩ <;> simp <;> nlinarith
    · rw [S3_ht]; simp
    · rw [S3_ht]; simp

/-! #### Contact tables -/

lemma S0_conT : ∀ a b, (S0 m).con (Um m) a b = !![2, 2 * m + 2, 2 * m; 2 * m + 2, 2, 2; 2 * m, 2, 2] a b := by
  intro a b; fin_cases a <;> fin_cases b <;> simp [DState.con, pair_Um, S0_v hm] <;> ring

omit hm in
lemma S1_conT : ∀ a b, (S1 m).con (Um m) a b =
    !![2, -(2 * m + 2), 2 * m; -(2 * m + 2), 2, 2 - 4 * m ^ 2 - 4 * m; 2 * m, 2 - 4 * m ^ 2 - 4 * m, 2] a b := by
  intro a b; fin_cases a <;> fin_cases b <;> simp [DState.con, pair_Um, S1] <;> ring

omit hm in
lemma S2_conT : ∀ a b, (S2 m).con (Um m) a b =
    !![2, -(2 * m + 2), -(2 * m); -(2 * m + 2), 2, 2; -(2 * m), 2, 2] a b := by
  intro a b; fin_cases a <;> fin_cases b <;> simp [DState.con, pair_Um, S2] <;> ring

omit hm in
lemma S3_conT : ∀ a b, (S3 m).con (Um m) a b = !![2, -2, 0; -2, 2, -2; 0, -2, 2] a b := by
  intro a b; fin_cases a <;> fin_cases b <;> simp [DState.con, pair_Um, S3] <;> ring

/-! #### The chosen pairs -/

/-- Step 2 at the start: `y = 1` (paper: label 2) if `bl(4m+5) = bl(4m+1)`, and `y = 2` (paper: label 3) if
`4m+5` has one more binary digit than `4m+1`; `x = 0` (paper: label 1) in both cases. -/
lemma chosen_S0 :
    (bitLen (4 * m + 5) = bitLen (4 * m + 1) ∧ Chosen (Um m) (wm m) (S0 m) 0 1) ∨
    (bitLen (4 * m + 5) = bitLen (4 * m + 1) + 1 ∧ Chosen (Um m) (wm m) (S0 m) 0 2) := by
  have hht := S0_ht hm
  have hcT := S0_conT hm
  obtain ⟨c1, c2⟩ := bl_c hm
  have b0 : 1 < bitLen (4 * m + 1) := by
    have := bitLen_lt_of_two_mul_le (u := 1) (v := 4 * m + 1) (by norm_num) (by omega)
    rwa [bitLen_one] at this
  have hlp : ∀ a b, LowerPrio (wm m) (S0 m) a b ↔ (bitLen (![1, 4 * m + 5, 4 * m + 1] a) <
      bitLen (![1, 4 * m + 5, 4 * m + 1] b) ∨ (bitLen (![1, 4 * m + 5, 4 * m + 1] a) =
      bitLen (![1, 4 * m + 5, 4 * m + 1] b) ∧ a < b)) := by
    intro a b; simp only [LowerPrio, hht]
  have hp : ∀ a b, IsPartner (Um m) (wm m) (S0 m) a b ↔ LowerPrio (wm m) (S0 m) a b := by
    intro a b; simp only [IsPartner, and_iff_left_iff_imp]; intro _; exact S0_con hm a b
  rcases (show bitLen (4 * m + 5) = bitLen (4 * m + 1) ∨
      bitLen (4 * m + 5) = bitLen (4 * m + 1) + 1 by omega) with hA | hB
  · left
    refine ⟨hA, chosen_of ?_ ?_ ?_⟩
    · rw [hp, hlp]; simp [bitLen_one]; omega
    · intro a b h; rw [hp, hlp] at h; rw [hlp]
      fin_cases a <;> fin_cases b <;> simp [bitLen_one] at h ⊢ <;> omega
    · intro a h; rw [hp, hlp] at h
      fin_cases a <;> simp [bitLen_one] at h ⊢ <;> omega
  · right
    refine ⟨hB, chosen_of ?_ ?_ ?_⟩
    · rw [hp, hlp]; simp [bitLen_one]; omega
    · intro a b h; rw [hp, hlp] at h; rw [hlp]
      fin_cases a <;> fin_cases b <;> simp [bitLen_one] at h ⊢ <;> omega
    · intro a h; rw [hp, hlp] at h
      fin_cases a <;> simp [bitLen_one] at h ⊢ <;> omega

lemma chosen_S1 : Chosen (Um m) (wm m) (S1 m) 0 2 := by
  have hht := S1_ht (m := m)
  have hcT := S1_conT (m := m)
  have b0 : 1 < bitLen (4 * m + 1) := by
    have := bitLen_lt_of_two_mul_le (u := 1) (v := 4 * m + 1) (by norm_num) (by omega)
    rwa [bitLen_one] at this
  have hneg : 2 - 4 * m ^ 2 - 4 * m < 0 := by nlinarith
  have hpart : ∀ a b, IsPartner (Um m) (wm m) (S1 m) a b → a = 0 ∧ b = 2 := by
    intro a b ⟨hl, hc⟩
    rw [hcT] at hc
    simp only [LowerPrio, hht] at hl
    fin_cases a <;> fin_cases b <;> simp [bitLen_one] at hl hc ⊢ <;> omega
  refine chosen_of ⟨?_, ?_⟩ (fun a b h => Or.inl (hpart a b h).2) (fun a h => (hpart a _ h).1)
  · simp only [LowerPrio, hht]; simp [bitLen_one]; omega
  · rw [hcT]; simp; omega

/-- Step 2 at `S2`: the only positive contact is `c(1, 2) = 2` (paper: `c(2,3)`); the pair is `(1, 2)` or
`(2, 1)` according to the bit lengths of `2m+3` and `2m+1`; either way the traveller is `2` (height
`2m+1`) and the goal label is `1`. -/
lemma chosen_S2 :
    (bitLen (2 * m + 3) = bitLen (2 * m + 1) ∧ Chosen (Um m) (wm m) (S2 m) 1 2) ∨
    (bitLen (2 * m + 3) = bitLen (2 * m + 1) + 1 ∧ Chosen (Um m) (wm m) (S2 m) 2 1) := by
  have hht := S2_ht (m := m)
  have hcT := S2_conT (m := m)
  obtain ⟨d1, d2⟩ := bl_d hm
  have b0 := bl_e hm
  have hpart : ∀ a b, IsPartner (Um m) (wm m) (S2 m) a b → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
    intro a b ⟨hl, hc⟩
    rw [hcT] at hc
    simp only [LowerPrio, hht] at hl
    fin_cases a <;> fin_cases b <;> simp [bitLen_one] at hl hc ⊢ <;> omega
  rcases (show bitLen (2 * m + 3) = bitLen (2 * m + 1) ∨
      bitLen (2 * m + 3) = bitLen (2 * m + 1) + 1 by omega) with hA | hB
  · left
    refine ⟨hA, chosen_of ⟨?_, ?_⟩ (fun a b h => ?_) (fun a h => ?_)⟩
    · simp only [LowerPrio, hht]; simp; omega
    · rw [hcT]; simp
    · rcases hpart a b h with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exfalso; have := h.1; simp only [LowerPrio, hht] at this; simp at this; omega
    · rcases hpart a _ h with ⟨rfl, -⟩ | ⟨-, h2⟩
      · rfl
      · exact absurd h2 (by decide)
  · right
    refine ⟨hB, chosen_of ⟨?_, ?_⟩ (fun a b h => ?_) (fun a h => ?_)⟩
    · simp only [LowerPrio, hht]; simp; omega
    · rw [hcT]; simp
    · rcases hpart a b h with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
      · exfalso; have := h.1; simp only [LowerPrio, hht] at this; simp at this; omega
      · exact Or.inl rfl
    · rcases hpart a _ h with ⟨-, h2⟩ | ⟨rfl, -⟩
      · exact absurd h2 (by decide)
      · rfl

omit hm in
lemma noPartner_S3 : ∀ y, ¬ HasPartner (Um m) (wm m) (S3 m) y := by
  intro y ⟨a, hl, hc⟩
  rw [S3_conT] at hc
  simp only [LowerPrio, S3_ht] at hl
  fin_cases a <;> fin_cases y <;> simp at hl hc

/-! #### The run -/

/-- The first sweep: if `y = 1` it ends after one crossing at `S1` (step 2 follows); if `y = 2` the traveller
`0` is at `S1` in the middle of its sweep towards slot `2` (the sweep is not interrupted). -/
lemma reach_S1 :
    (bitLen (4 * m + 5) = bitLen (4 * m + 1) ∧ Reach (Um m) (wm m) (.choose (S1 m))) ∨
    (bitLen (4 * m + 5) = bitLen (4 * m + 1) + 1 ∧ Reach (Um m) (wm m) (.sweep (S1 m) 0 2)) := by
  have hht := S0_ht hm
  have h0 : Reach (Um m) (wm m) (.choose (S0 m)) := Relation.ReflTransGen.refl
  have htr : ∀ y : Fin 3, y ≠ 0 → trav (wm m) (S0 m) 0 y = 0 := by
    intro y hy; unfold trav; rw [hht, hht]; fin_cases y <;> simp at hy ⊢ <;> omega
  have hgl : ∀ y : Fin 3, y ≠ 0 → goalL (wm m) (S0 m) 0 y = y := by
    intro y hy; unfold goalL; rw [hht, hht]; fin_cases y <;> simp at hy ⊢ <;> omega
  have key : ∀ y : Fin 3, y ≠ 0 → Chosen (Um m) (wm m) (S0 m) 0 y →
      Reach (Um m) (wm m) (.sweep (S1 m) 0 y) := by
    intro y hy hch
    have hne : (S0 m).ht (wm m) 0 ≠ (S0 m).ht (wm m) y := by
      rw [hht, hht]; fin_cases y <;> simp at hy ⊢ <;> omega
    have h1 := h0.tail ⟨_, Step.start _ _ _ hch hne⟩
    rw [htr y hy, hgl y hy, S0_pos] at h1
    exact h1.tail ⟨_, Step.moveNext _ _ _ _ (move1 hm y hy)⟩
  rcases chosen_S0 hm with ⟨hb, h⟩ | ⟨hb, h⟩
  · refine Or.inl ⟨hb, (key 1 (by decide) h).tail ⟨_, Step.complete _ _ _ ?_⟩⟩
    exact moveRes_arrive_iff.2 (S1_pos (m := m)).1
  · exact Or.inr ⟨hb, key 2 (by decide) h⟩

/-- In both cases the sweep of `0` towards slot `2` passes `S1`. -/
lemma reach_S1_sweep : Reach (Um m) (wm m) (.sweep (S1 m) 0 2) := by
  have hht := S1_ht (m := m)
  rcases reach_S1 hm with ⟨-, h⟩ | ⟨-, h⟩
  · have htr : trav (wm m) (S1 m) 0 2 = 0 := by unfold trav; rw [hht, hht]; simp; omega
    have hgl : goalL (wm m) (S1 m) 0 2 = 2 := by unfold goalL; rw [hht, hht]; simp; omega
    have hne : (S1 m).ht (wm m) 0 ≠ (S1 m).ht (wm m) 2 := by rw [hht, hht]; simp; omega
    have h1 := h.tail ⟨_, Step.start _ _ _ (chosen_S1 hm) hne⟩
    rwa [htr, hgl, (S1_pos (m := m)).2.2] at h1
  · exact h

lemma reach_S2 : Reach (Um m) (wm m) (.choose (S2 m)) :=
  ((reach_S1_sweep hm).tail ⟨_, Step.moveNext _ _ _ _ (move2 hm)⟩).tail
    ⟨_, Step.complete _ _ _ (moveRes_arrive_iff.2 (S2_pos (m := m)).1)⟩

lemma reach_S3 : Reach (Um m) (wm m) (.choose (S3 m)) := by
  have hht := S2_ht (m := m)
  have key : ∀ x y : Fin 3, Chosen (Um m) (wm m) (S2 m) x y → trav (wm m) (S2 m) x y = 2 →
      goalL (wm m) (S2 m) x y = 1 → (S2 m).ht (wm m) x ≠ (S2 m).ht (wm m) y →
      Reach (Um m) (wm m) (.choose (S3 m)) := by
    intro x y hch htr hgl hne
    have h1 := (reach_S2 hm).tail ⟨_, Step.start _ _ _ hch hne⟩
    rw [htr, hgl, (S2_pos (m := m)).2.1] at h1
    exact (h1.tail ⟨_, Step.moveNext _ _ _ _ (move3 hm)⟩).tail
      ⟨_, Step.complete _ _ _ (moveRes_arrive_iff.2 (show (S3 m).pos 2 = 0 from rfl))⟩
  rcases chosen_S2 hm with ⟨-, h⟩ | ⟨-, h⟩
  · refine key 1 2 h ?_ ?_ ?_
    · unfold trav; rw [hht, hht]; simp
    · unfold goalL; rw [hht, hht]; simp
    · rw [hht, hht]; simp
  · refine key 2 1 h ?_ ?_ ?_
    · unfold trav; rw [hht, hht]; simp
    · unfold goalL; rw [hht, hht]; simp
    · rw [hht, hht]; simp

omit hm in
lemma S3_slot : ∀ a, (S3 m).slot a = ![2, 1, 0] a := by
  intro a; fin_cases a <;> rfl

omit hm in
lemma outW_S3 : outW (S3 m) = Wm m := by
  ext i a
  simp only [outW, colMat, Matrix.of_apply, S3_slot]
  fin_cases i <;> fin_cases a <;> simp [S3, Wm] <;> ring

lemma outputs_Wm : Outputs (Um m) (wm m) (Wm m) := by
  rw [← outW_S3]
  exact (reach_S3 hm).tail ⟨_, Step.stop _ noPartner_S3⟩

end Run

/-- **Example 5.3** (`ex:descent`), for every `m ≥ 1`. Take `U = U_m` and `w = (1, -(4m+5), 4m+1)`
(Lean labels `0, 1, 2` = paper labels `1, 2, 3`). The initial vectors are `e₁, -e₂, e₃` with heights
`1, 4m+5, 4m+1` and contacts `c(1,2) = 2m+2`, `c(1,3) = 2m`, `c(2,3) = 2`. Step 2 chooses `y = 2` when
`bl(4m+5) = bl(4m+1)` and `y = 3` when `4m+5` has one more binary digit (as for `m = 1, 3, 7`); label `1` is
the traveller either way. The run has three crossings. The first is a reflection of `v₂` in `v₁`, of height
`2m+3`, and the slots read `2, 1, 3`. If `y = 2` the sweep ends there, step 2 chooses `(1, 3)`
(`c(1,2) = -(2m+2)`, `c(2,3) < 0`); if `y = 3` the sweep goes on (it is not interrupted by the bit loss).
Either way the traveller `1` next crosses label `3`: a reflection of height `2m+1`, after which the slots read
`2, 3, 1` and step 2 follows. Now the only positive contact is `c(2,3) = 2`, with heights `2m+3` and `2m+1`;
the sweep is one division with `k = m`, and all three heights become `1`. No positive contact is left, and the
output is `W = W_m`. -/
theorem ex_5_3 (m : ℤ) (hm : 1 ≤ m) :
    (S0 m).v = ![![1, 0, 0], ![0, -1, 0], ![0, 0, 1]] ∧
    (∀ ℓ, (S0 m).ht (wm m) ℓ = ![1, 4 * m + 5, 4 * m + 1] ℓ) ∧
    (S0 m).con (Um m) 0 1 = 2 * m + 2 ∧ (S0 m).con (Um m) 0 2 = 2 * m ∧ (S0 m).con (Um m) 1 2 = 2 ∧
    ((bitLen (4 * m + 5) = bitLen (4 * m + 1) ∧ Chosen (Um m) (wm m) (S0 m) 0 1) ∨
      (bitLen (4 * m + 5) = bitLen (4 * m + 1) + 1 ∧ Chosen (Um m) (wm m) (S0 m) 0 2)) ∧
    (∀ m' ∈ ({1, 3, 7} : Finset ℤ), bitLen (4 * m' + 5) = bitLen (4 * m' + 1) + 1) ∧
    -- the first crossing (either goal slot)
    (∀ y : Fin 3, y ≠ 0 → moveRes (Um m) (wm m) 0 y (S0 m) = .next (S1 m)) ∧
    (S1 m).v 1 = (S0 m).v 1 - (2 * m + 2) • (S0 m).v 0 ∧ (S1 m).ht (wm m) 1 = 2 * m + 3 ∧
    bitLen (2 * m + 3) + 1 = bitLen (4 * m + 5) ∧ (∀ a, (S1 m).slot a = ![1, 0, 2] a) ∧
    -- `y = 2`: the first sweep ends, step 2 chooses `(1, 3)`; `y = 3`: the first sweep goes on
    (S1 m).con (Um m) 0 1 = -(2 * m + 2) ∧ (S1 m).con (Um m) 1 2 < 0 ∧
    ((bitLen (4 * m + 5) = bitLen (4 * m + 1) ∧ Reach (Um m) (wm m) (.choose (S1 m)) ∧
        Chosen (Um m) (wm m) (S1 m) 0 2) ∨
      (bitLen (4 * m + 5) = bitLen (4 * m + 1) + 1 ∧ Reach (Um m) (wm m) (.sweep (S1 m) 0 2))) ∧
    -- the second crossing; its sweep is completed
    moveRes (Um m) (wm m) 0 2 (S1 m) = .next (S2 m) ∧
    Reach (Um m) (wm m) (.choose (S2 m)) ∧ (S2 m).v 2 = (S1 m).v 2 - (2 * m) • (S1 m).v 0 ∧
    (S2 m).ht (wm m) 2 = 2 * m + 1 ∧ (∀ a, (S2 m).slot a = ![1, 2, 0] a) ∧
    -- the last sweep: one division with `k = m`
    (S2 m).con (Um m) 1 2 = 2 ∧ (S2 m).con (Um m) 0 1 < 0 ∧ (S2 m).con (Um m) 0 2 < 0 ∧
    (S2 m).ht (wm m) 1 = 2 * m + 3 ∧ IsDiv (2 * m + 1) (2 * m + 3) 2 ∧
    (2 * m + 1) / ((2 * m + 3) - (2 * m + 1)) = m ∧
    moveRes (Um m) (wm m) 2 0 (S2 m) = .next (S3 m) ∧
    Reach (Um m) (wm m) (.choose (S3 m)) ∧ (∀ ℓ, (S3 m).ht (wm m) ℓ = 1) ∧
    -- the end
    (∀ a b, a ≠ b → (S3 m).con (Um m) a b ≤ 0) ∧ outW (S3 m) = Wm m ∧
    Outputs (Um m) (wm m) (Wm m) := by
  refine ⟨S0_v hm, S0_ht hm, S0_con01 hm, S0_con02 hm, S0_con12 hm, chosen_S0 hm, ?_, move1 hm,
    ?_, by rw [S1_ht]; simp, bl_a hm, ?_, S1_con.1, by rw [S1_con.2.2]; nlinarith, ?_, move2 hm,
    reach_S2 hm, ?_, by rw [S2_ht]; simp, ?_, S2_con.2.2, by rw [S2_con.1]; omega,
    by rw [S2_con.2.1]; omega, by rw [S2_ht]; simp, ⟨rfl, by omega⟩,
    by rw [show 2 * m + 3 - (2 * m + 1) = 2 by ring]; omega, move3 hm, reach_S3 hm, S3_ht,
    ?_, outW_S3, outputs_Wm hm⟩
  · intro m' hm'; simp at hm'; rcases hm' with rfl | rfl | rfl <;> decide
  · rw [S0_v hm]; ext i; fin_cases i <;> simp [S1]
  · intro a; fin_cases a <;> rfl
  · rcases reach_S1 hm with ⟨hb, h⟩ | ⟨hb, h⟩
    · exact Or.inl ⟨hb, h, chosen_S1 hm⟩
    · exact Or.inr ⟨hb, h⟩
  · ext i; fin_cases i <;> simp [S1, S2]
  · intro a; fin_cases a <;> rfl
  · intro a b hab; rw [S3_conT]; fin_cases a <;> fin_cases b <;> simp at hab ⊢

/-- **The three-step table of §1.2**, for every `m ≥ 1`: the heights of the three basis vectors in slot
order are `1, 4m+5, 4m+1` at the start, `2m+3, 1, 4m+1` after step 1, `2m+3, 2m+1, 1` after step 2 and
`1, 1, 1` after step 3; every state is the state of a configuration reached by the run (`S0`, `S2`, `S3` at
step 2; `S1` at step 2 or in the middle of the first sweep), and the resulting basis is exactly the list of
columns of `W_m`. -/
theorem sec_1_2_table (m : ℤ) (hm : 1 ≤ m) :
    (fun a => (S0 m).ht (wm m) ((S0 m).slot a)) = ![1, 4 * m + 5, 4 * m + 1] ∧
    (fun a => (S1 m).ht (wm m) ((S1 m).slot a)) = ![2 * m + 3, 1, 4 * m + 1] ∧
    (fun a => (S2 m).ht (wm m) ((S2 m).slot a)) = ![2 * m + 3, 2 * m + 1, 1] ∧
    (fun a => (S3 m).ht (wm m) ((S3 m).slot a)) = ![1, 1, 1] ∧
    Reach (Um m) (wm m) (.choose (S0 m)) ∧
    (∃ c, Reach (Um m) (wm m) c ∧ c.state = some (S1 m)) ∧
    Reach (Um m) (wm m) (.choose (S2 m)) ∧ Reach (Um m) (wm m) (.choose (S3 m)) ∧
    outW (S3 m) = Wm m ∧ Outputs (Um m) (wm m) (Wm m) := by
  refine ⟨?_, ?_, ?_, ?_, Relation.ReflTransGen.refl, ⟨_, reach_S1_sweep hm, rfl⟩, reach_S2 hm,
    reach_S3 hm, outW_S3, outputs_Wm hm⟩
  · funext a; rw [S0_ht hm]; fin_cases a <;> rfl
  · funext a; rw [S1_ht]; fin_cases a <;> rfl
  · funext a; rw [S2_ht]; fin_cases a <;> rfl
  · funext a; rw [S3_ht]; fin_cases a <;> rfl

end QuiverMutation.Paper

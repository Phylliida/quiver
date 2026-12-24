import QuiverMutation.SimpleDesc.EvictBitsOrcAt

/-!
# LEVICT bit sizes: the `D̃_{k+2}` total of the step-5 oracle (`totDtC2`; `LEVICT-PROOF.md` §6, Lemma 8.1)

`totDtC2 k p` computes from the model pairings `p` (`|p_j| ≤ P`): the level `L = −Σ_j d_j p_j`, the coordinates
`λ = lamOf (ωD k) p` (denominators dividing `2`), the keys `X = λ/L`, the nearest integers and the parity-corrected
shift `dtShift`, the residuals `ρ = λ − L·shift`, the sorted list of `−|ρ|` (bucket merge or merge sort; the same
list, `dtSel_val`), `μ` (the list with the parity sign of its last entry), `v = λ − μ`, the totals
`totAff (ωDt k) (dDt k) p L v` and their floors. **`totDt_bits`**: with `B = 8(k+3)²(P+1)` all are `RB _ (B^12)`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Finset EvictCoord

lemma bud_dt1 {B m : ℤ} (hB : 8 ≤ B) (hm0 : 0 ≤ m) (hm : m ≤ B) : 2 * 2 * (2 * 2) * m ≤ B ^ 11 := by
  have h1 : 2 * 2 * (2 * 2) * m ≤ 16 * B := by linarith
  have h64 : 64 ≤ B * B := by nlinarith
  have h2 : 16 * B ≤ B ^ 3 := by
    have : B ^ 3 = (B * B) * B := by ring
    rw [this]; nlinarith
  have h3 : B ^ 3 ≤ B ^ 11 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

lemma bud_dt2 {B r c P m Mv : ℤ} (hB : 8 ≤ B) (hr0 : 0 ≤ r) (hr : r ≤ B) (hc0 : 0 ≤ c) (hc : c ≤ B)
    (hP0 : 0 ≤ P) (hP : P ≤ B) (hm0 : 0 ≤ m) (hm : m ≤ B) (hM0 : 0 ≤ Mv) (hM : Mv ≤ B ^ 4) :
    r * (2 * Mv) * (2 * 2 * m) + (c * (P * (r * (2 * Mv))) * (2 * 2) + r * (Mv * Mv) * 2) * 2 ≤ B ^ 11 := by
  have e1 : r * (2 * Mv) * (2 * 2 * m) ≤ B * (2 * B ^ 4) * (2 * 2 * B) := by gcongr
  have e2 : c * (P * (r * (2 * Mv))) * (2 * 2) ≤ B * (B * (B * (2 * B ^ 4))) * (2 * 2) := by gcongr
  have e3 : r * (Mv * Mv) * 2 ≤ B * (B ^ 4 * B ^ 4) * 2 := by gcongr
  have r1 : B * (2 * B ^ 4) * (2 * 2 * B) = 8 * B ^ 6 := by ring
  have r2 : B * (B * (B * (2 * B ^ 4))) * (2 * 2) = 8 * B ^ 7 := by ring
  have r3 : B * (B ^ 4 * B ^ 4) * 2 = 2 * B ^ 9 := by ring
  rw [r1] at e1; rw [r2] at e2; rw [r3] at e3
  have hb6 : B ^ 6 ≤ B ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb7 : B ^ 7 ≤ B ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h64 : (64 : ℤ) ≤ B ^ 2 := by nlinarith
  have hB9 : (64 : ℤ) * B ^ 9 ≤ B ^ 11 := by
    calc (64 : ℤ) * B ^ 9 ≤ B ^ 2 * B ^ 9 := by gcongr
      _ = B ^ 11 := by ring
  have hp9 : 0 ≤ B ^ 9 := by positivity
  linarith

lemma bud_dt3 {B : ℤ} (hB : 8 ≤ B) : B ^ 11 + 1 ≤ B ^ 12 := by
  have h1 : B ^ 11 * 8 ≤ B ^ 11 * B := by gcongr
  have h2 : (1 : ℤ) ≤ B ^ 11 := one_le_pow₀ (by linarith)
  rw [pow_succ]; linarith

/-- The parity-corrected shift moves a nearest integer by at most one. -/
lemma dtShift_le (k : ℕ) (L : ℚ) (l : Fin (k + 2) → ℚ) (t : Fin (k + 2)) :
    |dtShift k L l t| ≤ |round (l t / L)| + 1 := by
  have key : ∀ (f : Fin (k + 2) → ℤ) (i : Fin (k + 2)) (e : ℤ), |e| ≤ 1 →
      |Function.update f i (f i + e) t| ≤ |f t| + 1 := by
    intro f i e he
    rw [Function.update_apply]
    split_ifs with h
    · subst h; exact le_trans (abs_add_le _ _) (by linarith)
    · linarith [abs_nonneg (f t)]
  unfold dtShift
  simp only
  split_ifs
  · linarith
  · exact key _ _ _ (by norm_num)
  · exact key _ _ _ (by norm_num)

/-- **Bits of the `D̃_{k+2}` total** (`totDtC2`), with `B = 8(k+3)²(P+1)`. -/
theorem totDt_bits (k : ℕ) {p : Option (Fin (k + 2)) → ℤ} {P : ℤ} (hp : ∀ j, |p j| ≤ P) :
    let B : ℤ := 8 * ((k : ℤ) + 3) ^ 2 * (P + 1)
    let L := levDt k p
    let l := lamOf (ωD k) (fun j => p (some j))
    let ρ : Fin (k + 2) → ℚ := fun t => l t - L * dtShift k L l t
    let sl := (EvictSort5.dtSel k L l).val
    let sF := EvictSort5.listF sl (k + 2)
    let μ := if Even (univ.filter fun t => 0 < ρ t).card then sF
      else Function.update sF (Fin.last (k + 1)) (-(sF (Fin.last (k + 1))))
    RB L B ∧ (∀ t, RB (l t) B ∧ RB (l t / L) B ∧ |round (l t / L)| ≤ B ∧ |dtShift k L l t| ≤ B ^ 2 ∧
      RB (ρ t) (B ^ 3)) ∧ (∀ y ∈ sl, RB y (B ^ 3)) ∧ (∀ t, RB (μ t) (B ^ 3) ∧ RB ((l - μ) t) (B ^ 4)) ∧
    ∀ j, RB (totAff (ωDt k) (dDt k) p L (l - μ) j) (B ^ 11) ∧
      |⌊totAff (ωDt k) (dDt k) p L (l - μ) j⌋| ≤ B ^ 12 := by
  intro B L l ρ sl sF μ
  have hBdef : B = 8 * ((k : ℤ) + 3) ^ 2 * (P + 1) := rfl
  have hLdef : L = levDt k p := rfl
  have hldef : l = lamOf (ωD k) (fun j => p (some j)) := rfl
  have hρdef : ∀ t, ρ t = l t - L * dtShift k L l t := fun t => rfl
  have hsldef : sl = (EvictSort5.dtSel k L l).val := rfl
  have hsFdef : sF = EvictSort5.listF sl (k + 2) := rfl
  have hμdef : μ = if Even (univ.filter fun t => 0 < ρ t).card then sF
      else Function.update sF (Fin.last (k + 1)) (-(sF (Fin.last (k + 1)))) := rfl
  clear_value B L l ρ sl sF μ
  have hP : 0 ≤ P := le_trans (abs_nonneg _) (hp none)
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hB8 : 8 ≤ B := by
    have : (1 : ℤ) ≤ ((k : ℤ) + 3) ^ 2 * (P + 1) := one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    rw [hBdef]; nlinarith
  have hsq : (1 : ℤ) ≤ ((k : ℤ) + 3) ^ 2 := by nlinarith
  have hk3B : (k : ℤ) + 3 ≤ B := by rw [hBdef]; nlinarith
  have hPB : P ≤ B := by rw [hBdef]; nlinarith [mul_le_mul_of_nonneg_right hsq (by linarith : (0 : ℤ) ≤ P + 1)]
  -- the level
  obtain ⟨Lz, hLzdef⟩ : ∃ z : ℤ, z = -∑ j, dDt k j * p j := ⟨_, rfl⟩
  have hL : L = (Lz : ℚ) := by simp [hLdef, levDt, hLzdef]
  have hd2 : ∀ j, |dDt k j| ≤ 2 := fun j => by
    rcases j with _ | j <;> simp only [dDt] <;> (try split_ifs) <;> norm_num
  have hLz : |Lz| ≤ 2 * ((k : ℤ) + 3) * P := by
    rw [hLzdef, abs_neg]
    calc |∑ j, dDt k j * p j| ≤ ∑ j, |dDt k j * p j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Option (Fin (k + 2)), 2 * P := sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul (hd2 j) (hp j) (abs_nonneg _) (by norm_num)
      _ = 2 * ((k : ℤ) + 3) * P := by simp; ring
  have hLzB : |Lz| ≤ B := by rw [hBdef]; nlinarith
  have hmaxB : max |Lz| 1 ≤ B := max_le hLzB (by linarith)
  have hmax1 : 1 ≤ max |Lz| 1 := le_max_right _ _
  -- coordinates
  obtain ⟨Ml, hMl⟩ : ∃ z : ℤ, z = ((k + 2 : ℕ) : ℤ) * (P * 2) := ⟨_, rfl⟩
  have hl : ∀ t, DenB (l t) 2 Ml := fun t => by
    rw [hldef, hMl]
    have := lamOf_denB (ωD_den k) two_pos (p := fun j => p (some j)) (fun j => hp _) t
    simpa using this
  have hMl0 : 0 ≤ Ml := by rw [hMl]; positivity
  have hMlB : Ml ≤ B := by rw [hMl, hBdef]; push_cast; nlinarith
  have hMl1 : Ml + 1 ≤ B := by rw [hMl, hBdef]; push_cast; nlinarith
  have hX : ∀ t, DenB (l t / L) (2 * max |Lz| 1) Ml := fun t => by rw [hL]; exact (hl t).div_int' Lz
  have hDXB : 2 * max |Lz| 1 ≤ B := by
    have : 2 * max |Lz| 1 ≤ 2 * (2 * ((k : ℤ) + 3) * (P + 1)) := by
      gcongr; exact max_le (by nlinarith) (by nlinarith)
    rw [hBdef] at *; nlinarith
  have hround : ∀ t, |round (l t / L)| ≤ Ml + 1 := fun t => (hX t).round_le
  have hsh : ∀ t, |dtShift k L l t| ≤ Ml + 2 := fun t => by linarith [dtShift_le k L l t, hround t]
  have hshB : ∀ t, |dtShift k L l t| ≤ B ^ 2 := fun t => by
    have h1 : Ml + 2 ≤ B * B := by nlinarith
    linarith [hsh t, show B * B = B ^ 2 by ring]
  -- residuals
  obtain ⟨Mρ, hMρ⟩ : ∃ z : ℤ, z = Ml + |Lz| * (Ml + 2) * 2 := ⟨_, rfl⟩
  have hρ : ∀ t, DenB (ρ t) 2 Mρ := fun t => by
    have e : L * (dtShift k L l t : ℚ) = (Lz : ℚ) * dtShift k L l t := by rw [hL]
    rw [hρdef, hMρ, e]
    have h1 := ((DenB.int Lz le_rfl).mul (DenB.int (dtShift k L l t) (hsh t))).scale two_pos
    rw [one_mul, one_mul] at h1
    have h2 : DenB ((Lz : ℚ) * (dtShift k L l t : ℚ)) 2 (|Lz| * (Ml + 2) * 2) := h1
    exact (hl t).sub h2
  have hMρ0 : 0 ≤ Mρ := (hρ 0).nonneg
  have hMρB : Mρ ≤ B ^ 3 := by
    rw [hMρ]
    have h1 : |Lz| * (Ml + 2) * 2 ≤ B * (B * B) := by
      have : Ml + 2 ≤ B * B := by nlinarith
      nlinarith [abs_nonneg Lz]
    have h2 : B + B * (B * B) ≤ B ^ 3 + B ^ 3 := by nlinarith
    nlinarith
  -- the sorted list, μ and v
  have hslE : sl = List.ofFn ((fun t => -|l t - L * dtShift k L l t|) ∘
      Tuple.sort fun t => -|l t - L * dtShift k L l t|) := by
    rw [hsldef, EvictSort5.dtSel_val, EvictSort5.msortC_ofFn]
  have hsl : ∀ y ∈ sl, DenB y 2 Mρ := by
    rw [hslE]; exact ofFn_comp_denB (fun t => by rw [← hρdef]; exact (hρ t).abs.neg) _
  have hsF : ∀ t, DenB (sF t) 2 Mρ := fun t => by rw [hsFdef]; exact listF_denB hsl two_pos hMρ0 _ t
  have hμ : ∀ t, DenB (μ t) 2 Mρ := fun t => by
    rw [hμdef]
    split_ifs
    · exact hsF t
    · rw [Function.update_apply]; split_ifs
      · exact (hsF _).neg
      · exact hsF t
  have hv : ∀ t, DenB ((l - μ) t) 2 (Ml + Mρ) := fun t => (hl t).sub (hμ t)
  have hvB : Ml + Mρ ≤ B ^ 4 := by
    have : B ≤ B ^ 3 := by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℤ) ≤ B) (by norm_num : 1 ≤ 3)]
    have h4 : 2 * B ^ 3 ≤ B ^ 4 := by
      calc 2 * B ^ 3 ≤ B * B ^ 3 := by gcongr; linarith
        _ = B ^ 4 := by ring
    linarith
  have hv0 : 0 ≤ Ml + Mρ := by linarith
  -- totals
  have htot : ∀ j, DenB (totAff (ωDt k) (dDt k) p L (l - μ) j) (2 * 2 * (2 * 2) * max |Lz| 1)
      (((k + 2 : ℕ) : ℤ) * (2 * (Ml + Mρ)) * (2 * 2 * max |Lz| 1) +
        ((Fintype.card (Option (Fin (k + 2))) : ℤ) * (P * (((k + 2 : ℕ) : ℤ) * (2 * (Ml + Mρ)))) * (2 * 2) +
          ((k + 2 : ℕ) : ℤ) * ((Ml + Mρ) * (Ml + Mρ)) * 2) * 2) := fun j => by
    rw [hL]
    exact totAff_denB Lz (ωDt_den k) two_pos hp hd2 hv two_pos j
  have hcard : (Fintype.card (Option (Fin (k + 2))) : ℤ) = (k : ℤ) + 3 := by simp; ring
  simp only [hcard, Nat.cast_add, Nat.cast_ofNat] at htot
  have htot' : ∀ j, DenB (totAff (ωDt k) (dDt k) p L (l - μ) j) (2 * 2 * (2 * 2) * max |Lz| 1) (B ^ 11) :=
    fun j => (htot j).mono (bud_dt2 hB8 (by linarith) (by linarith) (by linarith) hk3B hP hPB (by linarith)
      hmaxB hv0 hvB)
  have hD11 := bud_dt1 hB8 (by linarith) hmaxB
  have hpw : ∀ i : ℕ, 1 ≤ i → B ≤ B ^ i := fun i hi => by
    simpa using pow_le_pow_right₀ (by linarith : (1 : ℤ) ≤ B) hi
  refine ⟨?_, fun t => ⟨?_, ?_, ?_, hshB t, ?_⟩, fun y hy => ?_, fun t => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
  · rw [hL]; exact (DenB.int Lz le_rfl).rb (by linarith) hLzB
  · exact (hl t).rb (by linarith) hMlB
  · exact (hX t).rb hDXB hMlB
  · linarith [hround t]
  · exact (hρ t).rb (by linarith [hpw 3 (by norm_num)]) hMρB
  · exact (hsl y hy).rb (by linarith [hpw 3 (by norm_num)]) hMρB
  · exact (hμ t).rb (by linarith [hpw 3 (by norm_num)]) hMρB
  · exact (hv t).rb (by linarith [hpw 4 (by norm_num)]) hvB
  · exact (htot' j).rb hD11 le_rfl
  · linarith [(htot' j).floor_le, bud_dt3 hB8]

end QuiverMutation.SimpleDesc.Evict

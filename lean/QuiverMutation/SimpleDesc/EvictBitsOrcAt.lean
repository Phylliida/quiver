import QuiverMutation.SimpleDesc.EvictBitsOrc

/-!
# LEVICT bit sizes: the `Ã_n` total of the step-5 oracle (`totAtC2`; `LEVICT-PROOF.md` §6, Lemma 8.1, §8.2)

`totAtC2 n p` (`EvictSmallTot.lean`) computes from the model pairings `p` (`|p_j| ≤ P`): the level `L = −Σ p_j`, the
centred coordinates `λ = lamAt n p` (denominators dividing `n + 1`), the keys `X_t = λ_t/L` (denominators dividing
`(n+1)L`), their integer parts `⌊X_t⌋` (also the bucket indices `lv = |⌊X_t⌋|`) and fractional parts, the sorted
fractional parts `fr` (bucket merge or merge sort; the same list, `atSel_val`), the shift `s = (−Σ⌊X_t⌋)⁺`, the
rotation `rot fr (n+1) s`, `μ_t = L·(rot …)_t`, `v = λ − μ`, the totals `totAff (ωAt₀ n) (dAt n) p L v` and their
floors (the returned total). **`totAt_bits`**: with `B = 4(n+1)²(P+1)` every one of these values `y` satisfies
`RB y (B^16)` (denominator, absolute numerator and absolute value `≤ B^16`); the integers are `≤ B^16`. The sorts
and merges inside `bucketC`/`msortC` only compare and rearrange these entries.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Finset EvictCoord

/-- `y` has denominator, absolute numerator and absolute value `≤ V`. -/
def RB (y : ℚ) (V : ℤ) : Prop := (y.den : ℤ) ≤ V ∧ |y.num| ≤ V ∧ |y| ≤ V

lemma DenB.rb {x : ℚ} {D M V : ℤ} (h : DenB x D M) (hD : D ≤ V) (hM : M ≤ V) : RB x V := by
  obtain ⟨a, b, c⟩ := h.bits
  exact ⟨le_trans a hD, le_trans b hM, le_trans c (by exact_mod_cast hM)⟩

lemma RB.mono {y : ℚ} {V V' : ℤ} (h : RB y V) (hV : V ≤ V') : RB y V' :=
  ⟨le_trans h.1 hV, le_trans h.2.1 hV, le_trans h.2.2 (by exact_mod_cast hV)⟩

lemma bud_at1 {B DX m : ℤ} (hB : 4 ≤ B) (hD0 : 0 < DX) (hD : DX ≤ B) (hm0 : 0 ≤ m) (hm : m ≤ B) :
    1 * DX * (DX * 2) * m ≤ B ^ 15 := by
  have h1 : 1 * DX * (DX * 2) * m ≤ B * (B * 2) * B := by rw [one_mul]; gcongr
  have e : B * (B * 2) * B = 2 * B ^ 3 := by ring
  have h3 : (2 : ℤ) * B ^ 3 ≤ B * B ^ 3 := by gcongr; linarith
  have h4 : B * B ^ 3 = B ^ 4 := by ring
  have h5 : B ^ 4 ≤ B ^ 15 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

lemma bud_at2 {B r P DX m Mv : ℤ} (hB : 4 ≤ B) (hr0 : 0 ≤ r) (hr : r ≤ B) (hP0 : 0 ≤ P) (hP : P ≤ B)
    (hD0 : 0 ≤ DX) (hD : DX ≤ B) (hm0 : 0 ≤ m) (hm : m ≤ B) (hM0 : 0 ≤ Mv) (hM : Mv ≤ B ^ 6) :
    r * (1 * Mv) * (DX * 2 * m) + (r * (P * (r * (1 * Mv))) * (DX * 2) + r * (Mv * Mv) * 1) * 2 ≤ B ^ 15 := by
  rw [one_mul, mul_one]
  have e1 : r * Mv * (DX * 2 * m) ≤ B * B ^ 6 * (B * 2 * B) := by gcongr
  have e2 : r * (P * (r * Mv)) * (DX * 2) ≤ B * (B * (B * B ^ 6)) * (B * 2) := by gcongr
  have e3 : r * (Mv * Mv) ≤ B * (B ^ 6 * B ^ 6) := by gcongr
  have r1 : B * B ^ 6 * (B * 2 * B) = 2 * B ^ 9 := by ring
  have r2 : B * (B * (B * B ^ 6)) * (B * 2) = 2 * B ^ 10 := by ring
  have r3 : B * (B ^ 6 * B ^ 6) = B ^ 13 := by ring
  rw [r1] at e1; rw [r2] at e2; rw [r3] at e3
  have hb9 : B ^ 9 ≤ B ^ 13 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb10 : B ^ 10 ≤ B ^ 13 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h16 : (16 : ℤ) ≤ B ^ 2 := by nlinarith
  have hB13 : (16 : ℤ) * B ^ 13 ≤ B ^ 15 := by
    calc (16 : ℤ) * B ^ 13 ≤ B ^ 2 * B ^ 13 := by gcongr
      _ = B ^ 15 := by ring
  have hp13 : 0 ≤ B ^ 13 := by positivity
  linarith

lemma bud_at3 {B : ℤ} (hB : 4 ≤ B) : B ^ 15 + 1 ≤ B ^ 16 := by
  have h1 : B ^ 15 * 4 ≤ B ^ 15 * B := by gcongr
  have h2 : (1 : ℤ) ≤ B ^ 15 := one_le_pow₀ (by linarith)
  rw [pow_succ]; linarith

lemma bud_le_pow {B x : ℤ} (hB : 4 ≤ B) (hx : x ≤ B) (k : ℕ) (hk : 1 ≤ k) : x ≤ B ^ k :=
  le_trans hx (by simpa using pow_le_pow_right₀ (by linarith : (1 : ℤ) ≤ B) hk)

/-- **Bits of the `Ã_n` total** (`totAtC2`), with `B = 4(n+1)²(P+1)`. -/
theorem totAt_bits (n : ℕ) {p : Option (Fin n) → ℤ} {P : ℤ} (hp : ∀ j, |p j| ≤ P) :
    let B : ℤ := 4 * ((n : ℤ) + 1) ^ 2 * (P + 1)
    let L := levAt n p
    let l := lamAt n p
    let fr := (EvictSort5.atSel n L l).val
    let s := (-∑ t, ⌊l t / L⌋).toNat
    let μ : Fin (n + 1) → ℚ := fun t => L * EvictSort5.listF (rot fr (n + 1) s) (n + 1) t
    RB L B ∧ (∀ t, RB (l t) B ∧ RB (l t / L) B ∧ |⌊l t / L⌋| ≤ B ∧ RB (frac (l t / L)) (B ^ 3)) ∧
    (s : ℤ) ≤ B ^ 2 ∧ (∀ y ∈ fr, RB y (B ^ 3)) ∧ (∀ y ∈ rot fr (n + 1) s, RB y (B ^ 4)) ∧
    (∀ t, RB (μ t) (B ^ 5) ∧ RB ((l - μ) t) (B ^ 6)) ∧
    ∀ j, RB (totAff (ωAt₀ n) (dAt n) p L (l - μ) j) (B ^ 15) ∧
      |⌊totAff (ωAt₀ n) (dAt n) p L (l - μ) j⌋| ≤ B ^ 16 := by
  intro B L l fr s μ
  have hBdef : B = 4 * ((n : ℤ) + 1) ^ 2 * (P + 1) := rfl
  have hLdef : L = levAt n p := rfl
  have hldef : l = lamAt n p := rfl
  have hfrdef : fr = (EvictSort5.atSel n L l).val := rfl
  have hsdef : s = (-∑ t, ⌊l t / L⌋).toNat := rfl
  have hμdef : ∀ t, μ t = L * EvictSort5.listF (rot fr (n + 1) s) (n + 1) t := fun t => rfl
  clear_value B L l fr s μ
  have hP : 0 ≤ P := le_trans (abs_nonneg _) (hp none)
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hB4 : 4 ≤ B := by
    have : (1 : ℤ) ≤ ((n : ℤ) + 1) ^ 2 * (P + 1) := one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    rw [hBdef]; nlinarith
  have hB0 : 0 ≤ B := by linarith
  have hn1B : (n : ℤ) + 1 ≤ B := by
    rw [hBdef]; nlinarith
  have hPB : P ≤ B := by
    have h1 : (1 : ℤ) ≤ ((n : ℤ) + 1) ^ 2 := by nlinarith
    rw [hBdef]; nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℤ) ≤ P + 1)]
  -- the level
  obtain ⟨Lz, hLzdef⟩ : ∃ z : ℤ, z = -∑ j, p j := ⟨_, rfl⟩
  have hL : L = (Lz : ℚ) := by simp [hLdef, levAt, hLzdef]
  have hLz : |Lz| ≤ ((n : ℤ) + 1) * P := by
    rw [hLzdef, abs_neg]
    calc |∑ j, p j| ≤ ∑ j, |p j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Option (Fin n), P := sum_le_sum fun j _ => hp j
      _ = ((n : ℤ) + 1) * P := by simp
  have hmax : max |Lz| 1 ≤ ((n : ℤ) + 1) * (P + 1) := max_le (by nlinarith [hLz, hn0]) (by nlinarith [hP, hn0])
  have hmax1 : 1 ≤ max |Lz| 1 := le_max_right _ _
  have hLzB : |Lz| ≤ B := by
    have : ((n : ℤ) + 1) * P ≤ B := by rw [hBdef]; nlinarith
    linarith
  have hmaxB : max |Lz| 1 ≤ B := by
    have : ((n : ℤ) + 1) * (P + 1) ≤ B := by rw [hBdef]; nlinarith
    linarith
  -- coordinates and keys
  obtain ⟨Ml, hMl⟩ : ∃ z : ℤ, z = 2 * ((n : ℤ) + 1) * (n * P) := ⟨_, rfl⟩
  obtain ⟨DX, hDX⟩ : ∃ z : ℤ, z = ((n : ℤ) + 1) * max |Lz| 1 := ⟨_, rfl⟩
  have hMl1 : Ml + 1 ≤ B := by rw [hBdef, hMl]; nlinarith
  have hMlB : Ml ≤ B := by linarith
  have hMl0 : 0 ≤ Ml := by rw [hMl]; positivity
  have hDXB : DX ≤ B := by
    calc DX ≤ ((n : ℤ) + 1) * (((n : ℤ) + 1) * (P + 1)) := by rw [hDX]; gcongr
      _ ≤ B := by rw [hBdef]; nlinarith
  have hDX0 : 0 < DX := by rw [hDX]; positivity
  have hl : ∀ t, DenB (l t) ((n : ℤ) + 1) Ml := fun t => by rw [hldef, hMl]; exact lamAt_denB n hp t
  have hX : ∀ t, DenB (l t / L) DX Ml := fun t => by rw [hL, hDX]; exact (hl t).div_int' Lz
  obtain ⟨MF, hMF⟩ : ∃ z : ℤ, z = Ml + (Ml + 1) * DX := ⟨_, rfl⟩
  have hfr0 : ∀ t, DenB (frac (l t / L)) DX MF := fun t => by rw [hMF]; exact (hX t).frac
  have hB2 : B ≤ B ^ 2 := by nlinarith
  have hMFB : MF ≤ B ^ 3 := by
    have h1 : (Ml + 1) * DX ≤ (B + 1) * B := by gcongr <;> linarith
    calc MF ≤ B + (B + 1) * B := by rw [hMF]; linarith
      _ ≤ B ^ 3 := by nlinarith
  -- sorted fractional parts and the rotation
  have hfrE : fr = List.ofFn ((fun t => frac (l t / L)) ∘ Tuple.sort fun t => frac (l t / L)) := by
    rw [hfrdef, EvictSort5.atSel_val, EvictSort5.msortC_ofFn]
  have hfr : ∀ y ∈ fr, DenB y DX MF := by rw [hfrE]; exact ofFn_comp_denB hfr0 _
  have hrot := rot_denB hfr (n + 1) s
  have hMF0 : 0 ≤ MF := (hfr0 0).nonneg
  have hRB : MF + DX ≤ B ^ 4 := by nlinarith
  -- the shift
  have hs : (s : ℤ) ≤ B ^ 2 := by
    have h1 : |∑ t, ⌊l t / L⌋| ≤ ((n : ℤ) + 1) * (Ml + 1) := by
      calc |∑ t, ⌊l t / L⌋| ≤ ∑ t, |⌊l t / L⌋| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : Fin (n + 1), (Ml + 1) := sum_le_sum fun t _ => (hX t).floor_le
        _ = ((n : ℤ) + 1) * (Ml + 1) := by simp
    have h2 : (s : ℤ) ≤ |∑ t, ⌊l t / L⌋| := by
      rw [hsdef]
      rcases le_or_gt 0 (-∑ t, ⌊l t / L⌋) with h | h
      · rw [Int.toNat_of_nonneg h, ← abs_neg]; exact le_abs_self _
      · rw [Int.toNat_of_nonpos h.le]; simp
    have h3 : ((n : ℤ) + 1) * (Ml + 1) ≤ B * B := by gcongr
    nlinarith
  -- μ and v
  have hμ : ∀ t, DenB (μ t) DX (|Lz| * (MF + DX)) := fun t => by
    have h1 := (DenB.int Lz le_rfl).mul (listF_denB hrot hDX0 (by linarith) (n + 1) t)
    rw [one_mul] at h1
    rw [hμdef, hL]; exact h1
  have hv : ∀ t, DenB ((l - μ) t) DX (Ml * max |Lz| 1 + |Lz| * (MF + DX)) := fun t => by
    have h1 := (hl t).scale (lt_of_lt_of_le one_pos hmax1)
    rw [← hDX] at h1
    exact h1.sub (hμ t)
  have hμB : |Lz| * (MF + DX) ≤ B ^ 5 := by
    calc |Lz| * (MF + DX) ≤ B * B ^ 4 := by gcongr
      _ = B ^ 5 := by ring
  have hvB : Ml * max |Lz| 1 + |Lz| * (MF + DX) ≤ B ^ 6 := by
    have : Ml * max |Lz| 1 ≤ B * B := by gcongr
    have e1 : B * B ≤ B ^ 5 := by
      calc B * B = B ^ 2 := by ring
        _ ≤ B ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have e2 : 2 * B ^ 5 ≤ B ^ 6 := by
      calc 2 * B ^ 5 ≤ B * B ^ 5 := by gcongr; linarith
        _ = B ^ 6 := by ring
    linarith
  have hv0 : 0 ≤ Ml * max |Lz| 1 + |Lz| * (MF + DX) := (hv 0).nonneg
  -- the totals
  have htot : ∀ j, DenB (totAff (ωAt₀ n) (dAt n) p L (l - μ) j) (1 * DX * (DX * 2) * max |Lz| 1)
      ((n + 1 : ℕ) * (1 * (Ml * max |Lz| 1 + |Lz| * (MF + DX))) * (DX * 2 * max |Lz| 1) +
        (Fintype.card (Option (Fin n)) * (P * ((n + 1 : ℕ) * (1 * (Ml * max |Lz| 1 + |Lz| * (MF + DX))))) *
          (DX * 2) + (n + 1 : ℕ) * ((Ml * max |Lz| 1 + |Lz| * (MF + DX)) * (Ml * max |Lz| 1 + |Lz| * (MF + DX))) *
            1) * 2) := fun j => by
    rw [hL]
    exact totAff_denB Lz (ωAt₀_den n) one_pos hp (fun _ => by simp [dAt]) hv hDX0 j
  have hcard : (Fintype.card (Option (Fin n)) : ℤ) = (n : ℤ) + 1 := by simp
  have hDXm : 0 ≤ max |Lz| 1 := by linarith
  have htotD : 1 * DX * (DX * 2) * max |Lz| 1 ≤ B ^ 15 := bud_at1 hB4 hDX0 hDXB hDXm hmaxB
  simp only [hcard, Nat.cast_add, Nat.cast_one] at htot
  have htot' : ∀ j, DenB (totAff (ωAt₀ n) (dAt n) p L (l - μ) j) (1 * DX * (DX * 2) * max |Lz| 1) (B ^ 15) :=
    fun j => (htot j).mono (bud_at2 hB4 (by linarith) hn1B hP hPB hDX0.le hDXB hDXm hmaxB hv0 hvB)
  refine ⟨?_, fun t => ⟨?_, ?_, ?_, ?_⟩, hs, fun y hy => ?_, fun y hy => ?_, fun t => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩
  · rw [hL]; exact (DenB.int Lz le_rfl).rb (by linarith) hLzB
  · exact (hl t).rb hn1B hMlB
  · exact (hX t).rb hDXB hMlB
  · linarith [(hX t).floor_le]
  · exact (hfr0 t).rb (bud_le_pow hB4 hDXB 3 (by norm_num)) hMFB
  · exact (hfr y hy).rb (bud_le_pow hB4 hDXB 3 (by norm_num)) hMFB
  · exact (hrot y hy).rb (bud_le_pow hB4 hDXB 4 (by norm_num)) hRB
  · exact (hμ t).rb (bud_le_pow hB4 hDXB 5 (by norm_num)) hμB
  · exact (hv t).rb (bud_le_pow hB4 hDXB 6 (by norm_num)) hvB
  · exact (htot' j).rb htotD le_rfl
  · linarith [(htot' j).floor_le, bud_at3 hB4]

end QuiverMutation.SimpleDesc.Evict

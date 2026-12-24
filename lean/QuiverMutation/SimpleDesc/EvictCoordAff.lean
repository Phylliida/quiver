import QuiverMutation.SimpleDesc.EvictCoordProc

/-!
# LEVICT coordinate sorts, part 5: the affine procedures (`LEVICT-PROOF.md` §6, Theorem 6.3, Lemma 6.4(b))

* `coordAt n p` (`Ã_n`, `n ≥ 1`, level `−L = Σ_j p_j < 0`): centred coordinates `λ`, `X = λ/L`, floors, fractional
  parts `f`, `s = −Σ⌊X_i⌋` largest fractional parts rounded up (`k`), residuals `ρ = X − k` sorted, `λ' = Lρ↑`;
  total by Lemma 6.4(b) (`t = w + t₀ d`, `t₀ = (pᵀw − ½‖λ − λ'‖²)/L`).
* `coordAt_spec` (**Theorem LEVICT item 4, `Ã_{m−1}`**).
-/

namespace QuiverMutation.SimpleDesc.EvictCoord

open Finset Affine Phase UGFinite

set_option linter.unusedSectionVars false

/-! ### Counting the top positions -/

lemma card_top {N : ℕ} (τ : Equiv.Perm (Fin N)) (s : ℕ) (h1 : s ≤ N) :
    (univ.filter fun t : Fin N => N - s ≤ (τ.symm t : ℕ)).card = s := by
  have e1 : (univ.filter fun t : Fin N => N - s ≤ (τ.symm t : ℕ)).card =
      (univ.filter fun p : Fin N => N - s ≤ (p : ℕ)).card := by
    rw [card_filter, card_filter]
    exact Fintype.sum_equiv τ.symm _ _ (fun t => rfl)
  rw [e1]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; omega
  have e3 : (univ.filter fun p : Fin N => N - s ≤ (p : ℕ)).card = (Finset.Ico (N - s) N).card := by
    refine card_nbij' (fun p => (p : ℕ)) (fun x => if h : x < N then ⟨x, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp
      simp only [coe_Ico, Set.mem_Ico]; exact ⟨hp, p.isLt⟩
    · intro x hx; simp only [coe_Ico, Set.mem_Ico] at hx
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, dif_pos hx.2]; exact hx.1
    · intro p _; simp [p.isLt]
    · intro x hx; simp only [coe_Ico, Set.mem_Ico] at hx; simp [dif_pos hx.2]
  rw [e3, Nat.card_Ico]; omega

/-! ### `Ã_n` -/

/-- Coweights of the finite part of `Ã_n` used for the totals. -/
def ωAt₀ (n : ℕ) : Option (Fin n) → Fin (n + 1) → ℚ
  | none => 0
  | some j => ωA n j

/-- Centred coordinates of a functional on `Ã_n`. -/
def lamAt (n : ℕ) (p : Option (Fin n) → ℤ) : Fin (n + 1) → ℚ :=
  let l0 := lamOf (ωA n) (fun j => p (some j))
  fun t => l0 t - (∑ u, l0 u) / (n + 1)

/-- The level `L = −Σ_j d_j p_j` of a functional on `Ã_n` (`d = 1`). -/
def levAt (n : ℕ) (p : Option (Fin n) → ℤ) : ℚ := -∑ j, (p j : ℚ)

/-- The sorted residual coordinates `λ'` of `Ã_n` (`LEVICT-PROOF.md` §6). -/
def atSort (n : ℕ) (L : ℚ) (l : Fin (n + 1) → ℚ) : Fin (n + 1) → ℚ :=
  let X : Fin (n + 1) → ℚ := fun t => l t / L
  let fl : Fin (n + 1) → ℤ := fun t => ⌊X t⌋
  let f : Fin (n + 1) → ℚ := fun t => X t - fl t
  let s : ℤ := -∑ t, fl t
  let τ := Tuple.sort f
  let kk : Fin (n + 1) → ℤ := fun t => fl t + if n + 1 - s.toNat ≤ (τ.symm t : ℕ) then 1 else 0
  let ρ : Fin (n + 1) → ℚ := fun t => X t - kk t
  L • (ρ ∘ Tuple.sort ρ)

/-- The total of Lemma 6.4(b) from coordinates: `t = w + t₀ d`, `w_j = ω_j·(λ − λ')`. -/
def totAff {J : Type*} [Fintype J] {r : ℕ} (ω : J → Fin r → ℚ) (d p : J → ℤ) (L : ℚ) (v : Fin r → ℚ) :
    J → ℚ :=
  let t0 := (∑ j, (p j : ℚ) * dot (ω j) v - dot v v / 2) / L
  fun j => dot (ω j) v + t0 * d j

/-- **Procedure `Ã_n`.** Returns (total, final functional). -/
def coordAt (n : ℕ) (p : Option (Fin n) → ℤ) : (Option (Fin n) → ℤ) × (Option (Fin n) → ℤ) :=
  let L := levAt n p
  let l := lamAt n p
  let μ := atSort n L l
  (fun j => ⌊totAff (ωAt₀ n) (dAt n) p L (l - μ) j⌋, fun j => ⌊(mAt n L).coord μ j⌋)

lemma coord_lamAt (n : ℕ) (p : Option (Fin n) → ℤ) : (mAt n (levAt n p)).coord (lamAt n p) = castF p := by
  set l0 := lamOf (ωA n) (fun j => p (some j)) with hl0
  set c := (∑ u, l0 u) / (n + 1)
  have hl : lamAt n p = l0 - c • (fun _ : Fin (n + 1) => (1 : ℚ)) := by funext t; simp [lamAt, hl0, c]
  have h1 : ∀ a b : Fin (n + 1), dot (fun _ => (1 : ℚ)) (Pi.single a 1 - Pi.single b 1) = 0 := fun a b => by
    rw [dot_ss]; ring
  funext j
  rcases j with _ | i
  · simp only [Model.coord, mAt, ofZ, atZ, cAff, hl]
    rw [castZ_ss, dot_ss]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hn : l0 (Fin.last n) = 0 := by
      simp only [hl0, lamOf, Finset.sum_apply, Pi.smul_apply, ωA, Fin.val_last, smul_eq_mul]
      exact sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero]
    have h0 : l0 0 = ∑ j : Fin n, (p (some j) : ℚ) := by
      simp only [hl0, lamOf, Finset.sum_apply, Pi.smul_apply, ωA, Fin.val_zero, smul_eq_mul]
      exact sum_congr rfl fun j _ => by rw [if_pos (Nat.zero_le _), mul_one]
    rw [hn, h0, levAt, Fintype.sum_option]; simp only [castF]; ring
  · simp only [Model.coord, mAt, ofZ, atZ, cAff, add_zero, hl, dot_sub_left, dot_smul_left]
    rw [show (fun k => (aZ n i k : ℚ)) = Pi.single i.castSucc 1 - Pi.single i.succ 1 from castZ_ss _ _, h1,
      mul_zero, sub_zero, ← show (fun k => (aZ n i k : ℚ)) = Pi.single i.castSucc 1 - Pi.single i.succ 1 from
      castZ_ss _ _]
    have := congrFun (coord_lamOf (coweight_A n) (fun j => p (some j))) i
    simpa [Model.coord, ofZ, castF] using this


lemma atSort_spec (n : ℕ) (hn : 1 ≤ n) {L : ℚ} (hL : 0 < L) {l : Fin (n + 1) → ℚ} (hsum : ∑ t, l t = 0) :
    (mAt n L).Reach l (atSort n L l) ∧ ∀ j, (mAt n L).coord (atSort n L l) j ≤ 0 := by
  set X : Fin (n + 1) → ℚ := fun t => l t / L with hX
  set fl : Fin (n + 1) → ℤ := fun t => ⌊X t⌋ with hfl
  set f : Fin (n + 1) → ℚ := fun t => X t - fl t with hf
  set s : ℤ := -∑ t, fl t with hs
  set τ := Tuple.sort f
  set kk : Fin (n + 1) → ℤ := fun t => fl t + if n + 1 - s.toNat ≤ (τ.symm t : ℕ) then 1 else 0 with hkk
  set ρ : Fin (n + 1) → ℚ := fun t => X t - kk t with hρ
  have hdef : atSort n L l = L • (ρ ∘ Tuple.sort ρ) := rfl
  have hf0 : ∀ t, 0 ≤ f t := fun t => by simp only [hf, hfl]; linarith [Int.floor_le (X t)]
  have hf1 : ∀ t, f t < 1 := fun t => by simp only [hf, hfl]; linarith [Int.lt_floor_add_one (X t)]
  have hsX : ∑ t, X t = 0 := by simp only [hX, ← sum_div, hsum, zero_div]
  have hsf : (s : ℚ) = ∑ t, f t := by
    simp only [hs, hf, sum_sub_distrib, hsX, Int.cast_neg, Int.cast_sum]; ring
  have hs0 : 0 ≤ s := by
    have : (0 : ℚ) ≤ s := by rw [hsf]; exact sum_nonneg fun t _ => hf0 t
    exact_mod_cast this
  have hs1 : s ≤ n + 1 := by
    have : (s : ℚ) < n + 1 := by
      rw [hsf]
      calc ∑ t, f t < ∑ _t : Fin (n + 1), (1 : ℚ) := sum_lt_sum_of_nonempty univ_nonempty fun t _ => hf1 t
        _ = n + 1 := by simp
    have : s < n + 1 := by exact_mod_cast this
    omega
  have hk : ∑ t, kk t = 0 := by
    simp only [hkk, sum_add_distrib]
    rw [sum_boole, card_top τ s.toNat (by omega)]
    simp only [hs]; push_cast; rw [Int.toNat_of_nonneg hs0]; ring
  refine ⟨?_, ?_⟩
  · have m := move_At n hn L (fun t => -kk t) (by simp only [sum_neg_distrib, hk, neg_zero])
    have r1 : (mAt n L).Reach l (L • ρ) := by
      have := m l
      convert this using 1
      funext t; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hρ, hX, Int.cast_neg]
      field_simp; ring
    rw [hdef]
    exact r1.trans (reach_At_perm n L (Tuple.sort ρ) _)
  · set σ := Tuple.sort ρ
    have hmono : Monotone (ρ ∘ σ) := Tuple.monotone_sort ρ
    have hρf : ∀ t, ρ t = f t - if n + 1 - s.toNat ≤ (τ.symm t : ℕ) then 1 else 0 := fun t => by
      simp only [hρ, hkk, hf]; push_cast; ring
    have hgap : ∀ a b, ρ a - ρ b ≤ 1 := by
      intro a b
      rw [hρf, hρf]
      have ha0 := hf0 a; have ha1 := hf1 a; have hb0 := hf0 b; have hb1 := hf1 b
      by_cases ca : n + 1 - s.toNat ≤ (τ.symm a : ℕ)
      · rw [if_pos ca]; split_ifs <;> linarith
      · rw [if_neg ca]
        by_cases cb : n + 1 - s.toNat ≤ (τ.symm b : ℕ)
        · rw [if_pos cb]
          have hlt : τ.symm a ≤ τ.symm b := Fin.le_def.2 (by omega)
          have hm : (f ∘ τ) (τ.symm a) ≤ (f ∘ τ) (τ.symm b) := Tuple.monotone_sort f hlt
          have e1 : (f ∘ τ) (τ.symm a) = f a := by simp only [Function.comp_apply, Equiv.apply_symm_apply]
          have e2 : (f ∘ τ) (τ.symm b) = f b := by simp only [Function.comp_apply, Equiv.apply_symm_apply]
          rw [e1, e2] at hm
          linarith
        · rw [if_neg cb]; linarith
    rintro (_ | i)
    · simp only [Model.coord, mAt, ofZ, atZ, cAff, hdef]
      rw [castZ_ss, dot_ss]
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      have := hgap (σ (Fin.last n)) (σ 0)
      nlinarith
    · simp only [Model.coord, mAt, ofZ, atZ, cAff, aZ, add_zero, hdef]
      rw [castZ_ss, dot_ss]
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      have := hmono (show i.castSucc ≤ i.succ from Fin.castSucc_le_succ i)
      simp only [Function.comp_apply] at this
      nlinarith

/-- **Theorem LEVICT item 4, `Ã_{m−1}`** (`m = n + 1 ≥ 2`, level `−L < 0`; `LEVICT-PROOF.md` Theorem 6.3 and
Lemma 6.4(b)): the procedure returns the sorted total `R*(p)` and the final functional of every sort. -/
theorem coordAt_spec (n : ℕ) (hn : 1 ≤ n) (p : Option (Fin n) → ℤ) (hlev : evG p (dAt n) < 0) :
    EndTot (gramZ (atZ n)) p (coordAt n p).1 ∧
      ∀ w, Sorted (gramZ (atZ n)) p w → regG (gramZ (atZ n)) p w = (coordAt n p).1 ∧
        playG (gramZ (atZ n)) p w = (coordAt n p).2 := by
  set L := levAt n p with hLdef
  set l := lamAt n p with hldef
  have hev : evG p (dAt n) = ∑ j, p j := by simp [evG, dAt]
  have hLQ : L = -((evG p (dAt n) : ℤ) : ℚ) := by rw [hev, hLdef, levAt]; push_cast; ring
  have hL : 0 < L := by rw [hLQ]; have : ((evG p (dAt n) : ℤ) : ℚ) < 0 := by exact_mod_cast hlev
                        linarith
  have hp : castF p = (mAt n L).coord l := (coord_lamAt n p).symm
  have hsum : ∑ t, l t = 0 := by
    simp only [hldef, lamAt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp; ring
  obtain ⟨hR, hμ⟩ := atSort_spec n hn hL hsum
  obtain ⟨t, q, hq, hv, hnorm, hend, hu⟩ :=
    Model.endpoint_aff (affData_At n hn) (isGram_ofZ _ _) hp hlev hR hμ
  have hω : ∀ i j, i ≠ none → j ≠ none → dot (ωAt₀ n j) ((mAt n L).α i) = if i = j then 1 else 0 := by
    rintro (_ | i) (_ | j) hi hj
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hj
    · have := coweight_A n i j
      simp only [ωAt₀, mAt, ofZ, atZ, Option.some.injEq]; exact this
  have hωa : ∀ j, j ≠ none → dot (ωAt₀ n j) ((mAt n L).α none) = -dAt n j := by
    rintro (_ | j) hj
    · exact absurd rfl hj
    · simp only [ωAt₀, mAt, ofZ, atZ, dAt]
      rw [castZ_ss, dot_ss]; simp only [ωA, Fin.val_last, Fin.val_zero]
      rw [if_neg (by omega), if_pos (Nat.zero_le _)]; norm_num
  have hlevQ : ∑ j, (dAt n j : ℚ) * p j = -L := by
    rw [hLQ, hev]; simp [dAt]
  obtain ⟨htj, ht0⟩ := Model.tot_aff (M := mAt n L) (d := dAt n) (j₀ := none) rfl rfl hω hωa hv hnorm
    hL.ne' hlevQ
  refine spec_of_endpoint _ _ (fun j => ?_) hq hend hu
  rw [htj j, ht0]; rfl


/-! ### `D̃_{k+2}` -/

/-- The level `L = −Σ_j d_j p_j` of a functional on `D̃_{k+2}`. -/
def levDt (k : ℕ) (p : Option (Fin (k + 2)) → ℤ) : ℚ := -∑ j, (dDt k j : ℚ) * p j

/-- The integer translation of the `D̃` procedure: nearest integers, parity corrected at a largest residual. -/
def dtShift (k : ℕ) (L : ℚ) (l : Fin (k + 2) → ℚ) : Fin (k + 2) → ℤ :=
  let X : Fin (k + 2) → ℚ := fun t => l t / L
  let k0 : Fin (k + 2) → ℤ := fun t => round (X t)
  let ρ0 : Fin (k + 2) → ℚ := fun t => X t - k0 t
  let istar := Tuple.sort (fun t => |ρ0 t|) (Fin.last (k + 1))
  if Even (∑ t, k0 t) then k0
  else Function.update k0 istar (k0 istar + if ρ0 istar < 0 then -1 else 1)

/-- The sorted residual coordinates `λ'` of `D̃_{k+2}`: the `D` signed sort of `λ − L k`. -/
def dtSort (k : ℕ) (L : ℚ) (l : Fin (k + 2) → ℚ) : Fin (k + 2) → ℚ :=
  dsort (fun t => l t - L * dtShift k L l t)

/-- **Procedure `D̃_{k+2}`.** Returns (total, final functional). -/
def coordDt (k : ℕ) (p : Option (Fin (k + 2)) → ℤ) : (Option (Fin (k + 2)) → ℤ) × (Option (Fin (k + 2)) → ℤ) :=
  let L := levDt k p
  let l := lamOf (ωD k) (fun j => p (some j))
  let μ := dtSort k L l
  (fun j => ⌊totAff (ωDt k) (dDt k) p L (l - μ) j⌋, fun j => ⌊(mDt k L).coord μ j⌋)

lemma ωD_theta (k : ℕ) (hk : 1 ≤ k) (j : Fin (k + 2)) : ωD k j 0 + ωD k j 1 = dDt k (some j) := by
  have h01 : ((1 : Fin (k + 2)) : ℕ) = 1 := by simp
  simp only [ωD, dDt, Fin.val_zero, h01]
  have := j.isLt
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma dtShift_spec (k : ℕ) (hk : 1 ≤ k) {L : ℚ} (hL : 0 < L) (l : Fin (k + 2) → ℚ) :
    Even (∑ t, dtShift k L l t) ∧ ∀ a b, a ≠ b →
      |l a / L - dtShift k L l a| + |l b / L - dtShift k L l b| ≤ 1 := by
  set X : Fin (k + 2) → ℚ := fun t => l t / L with hX
  set k0 : Fin (k + 2) → ℤ := fun t => round (X t) with hk0
  set ρ0 : Fin (k + 2) → ℚ := fun t => X t - k0 t with hρ0
  set σ' := Tuple.sort (fun t => |ρ0 t|)
  set i := σ' (Fin.last (k + 1))
  have hhalf : ∀ t, |ρ0 t| ≤ 1 / 2 := fun t => by simp only [hρ0, hk0]; exact abs_sub_round (X t)
  have hmax : ∀ t, |ρ0 t| ≤ |ρ0 i| := fun t => by
    have := Tuple.monotone_sort (fun t => |ρ0 t|) (Fin.le_last (σ'.symm t))
    simpa [Function.comp_apply, σ'] using this
  have hdef : dtShift k L l = if Even (∑ t, k0 t) then k0
      else Function.update k0 i (k0 i + if ρ0 i < 0 then -1 else 1) := rfl
  rw [hdef]
  by_cases he : Even (∑ t, k0 t)
  · rw [if_pos he]
    refine ⟨he, fun a b _ => ?_⟩
    have := hhalf a; have := hhalf b
    simp only [hρ0, hX] at *; linarith
  · rw [if_neg he]
    refine ⟨?_, fun a b hab => ?_⟩
    · rw [sum_update_of_mem (mem_univ i), ← add_sum_erase _ _ (mem_univ i)] at *
      rw [Int.not_even_iff_odd] at he
      have : ∑ x ∈ univ \ {i}, k0 x = ∑ x ∈ univ.erase i, k0 x := by rw [sdiff_singleton_eq_erase]
      rw [this]
      split_ifs
      · rcases he with ⟨c, hc⟩; exact ⟨c, by omega⟩
      · rcases he with ⟨c, hc⟩; exact ⟨c + 1, by omega⟩
    · have hi : |l i / L - ((k0 i + if ρ0 i < 0 then -1 else 1 : ℤ) : ℚ)| = 1 - |ρ0 i| := by
        have h1 := hhalf i
        simp only [hρ0, hX] at h1 ⊢
        split_ifs with hneg
        · push_cast
          rw [abs_of_neg hneg] at h1 ⊢
          rw [abs_of_nonneg (by linarith)]; ring
        · push_cast
          rw [abs_of_nonneg (not_lt.1 hneg)] at h1 ⊢
          rw [abs_of_nonpos (by linarith)]; ring
      have hother : ∀ t, t ≠ i → |l t / L - (Function.update k0 i (k0 i + if ρ0 i < 0 then -1 else 1) t : ℚ)| =
          |ρ0 t| := fun t ht => by rw [Function.update_of_ne ht]
      by_cases hai : a = i
      · subst hai
        rw [Function.update_self, hi, hother b (Ne.symm hab)]
        have := hmax b; linarith
      · by_cases hbi : b = i
        · subst hbi
          rw [Function.update_self, hi, hother a hai]
          have := hmax a; linarith
        · rw [hother a hai, hother b hbi]
          have := hhalf a; have := hhalf b; linarith


lemma dsort_ne_last {k : ℕ} (l : Fin (k + 2) → ℚ) {x : Fin (k + 2)} (hx : x ≠ Fin.last (k + 1)) :
    dsort l x = -|l (Tuple.sort (fun t => -|l t|) x)| := by
  unfold dsort; split_ifs
  · rfl
  · rw [Function.update_of_ne hx]; rfl

lemma dtSort_spec (k : ℕ) (hk : 1 ≤ k) {L : ℚ} (hL : 0 < L) (l : Fin (k + 2) → ℚ) :
    (mDt k L).Reach l (dtSort k L l) ∧ ∀ j, (mDt k L).coord (dtSort k L l) j ≤ 0 := by
  obtain ⟨heven, hpair⟩ := dtShift_spec k hk hL l
  set kk := dtShift k L l
  set l' : Fin (k + 2) → ℚ := fun t => l t - L * kk t with hl'
  have hdef : dtSort k L l = dsort l' := rfl
  refine ⟨?_, ?_⟩
  · have m := move_Dt k hk L (fun t => -kk t) (by simpa [sum_neg_distrib] using heven.neg)
    have r1 : (mDt k L).Reach l l' := by
      have := m l
      convert this using 1
      funext t; simp only [hl', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_neg]; ring
    rw [hdef]; exact r1.trans (reach_dsort (dStruct_mDt k L) l')
  · rintro (_ | i)
    · simp only [Model.coord, mDt, ofZ, dtZ, cAff]
      rw [castNeg_sa, dot_neg_right, dot_sa, hdef]
      have h0 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by rw [Ne, Fin.ext_iff]; simp
      have h1 : (1 : Fin (k + 2)) ≠ Fin.last (k + 1) := by rw [Ne, Fin.ext_iff]; simp; omega
      have h01 : (0 : Fin (k + 2)) ≠ 1 := by rw [Ne, Fin.ext_iff]; simp
      rw [dsort_ne_last l' h0, dsort_ne_last l' h1]
      set σ := Tuple.sort (fun t => -|l' t|)
      have hne : σ 0 ≠ σ 1 := fun e => h01 (σ.injective e)
      have hb := hpair _ _ hne
      have habs : ∀ t, |l' t| = L * |l t / L - kk t| := fun t => by
        rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]; congr 1; simp only [hl']; field_simp
      rw [habs, habs]
      nlinarith
    · simp only [Model.coord, mDt, ofZ, dtZ, cAff, add_zero, hdef]
      exact dsort_nonpos l' i

/-- **Theorem LEVICT item 4, `D̃_{m−1}`** (`m − 1 = k + 2 ≥ 3`, level `−L < 0`; `LEVICT-PROOF.md` Theorem 6.3 and
Lemma 6.4(b)): the procedure returns the sorted total `R*(p)` and the final functional of every sort. -/
theorem coordDt_spec (k : ℕ) (hk : 1 ≤ k) (p : Option (Fin (k + 2)) → ℤ) (hlev : evG p (dDt k) < 0) :
    EndTot (gramZ (dtZ k)) p (coordDt k p).1 ∧
      ∀ w, Sorted (gramZ (dtZ k)) p w → regG (gramZ (dtZ k)) p w = (coordDt k p).1 ∧
        playG (gramZ (dtZ k)) p w = (coordDt k p).2 := by
  set L := levDt k p with hLdef
  set l := lamOf (ωD k) (fun j => p (some j)) with hldef
  have hev : evG p (dDt k) = ∑ j, dDt k j * p j := by simp [evG]
  have hLQ : L = -((evG p (dDt k) : ℤ) : ℚ) := by rw [hev, hLdef, levDt]; push_cast; ring
  have hL : 0 < L := by
    rw [hLQ]; have : ((evG p (dDt k) : ℤ) : ℚ) < 0 := by exact_mod_cast hlev
    linarith
  have hlevQ : ∑ j, (dDt k j : ℚ) * p j = -L := by rw [hLQ, hev]; push_cast; ring
  have hp : castF p = (mDt k L).coord l := by
    funext j
    rcases j with _ | i
    · simp only [Model.coord, mDt, ofZ, dtZ, cAff]
      rw [castNeg_sa, dot_neg_right, dot_sa]
      have : l 0 + l 1 = ∑ j : Fin (k + 2), (dDt k (some j) : ℚ) * p (some j) := by
        simp only [hldef, lamOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [← mul_add, ωD_theta k hk j]; ring
      rw [this]
      rw [Fintype.sum_option] at hlevQ
      simp only [dDt, Int.cast_one, one_mul] at hlevQ
      simp only [castF]; simp only [dDt] at hlevQ ⊢; linarith
    · have := congrFun (coord_lamOf (coweight_D k) (fun j => p (some j))) i
      simpa [Model.coord, ofZ, castF, mDt, dtZ, cAff] using this.symm
  obtain ⟨hR, hμ⟩ := dtSort_spec k hk hL l
  obtain ⟨t, q, hq, hv, hnorm, hend, hu⟩ :=
    Model.endpoint_aff (affData_Dt k hk) (isGram_ofZ _ _) hp hlev hR hμ
  have hω : ∀ i j, i ≠ none → j ≠ none → dot (ωDt k j) ((mDt k L).α i) = if i = j then 1 else 0 := by
    rintro (_ | i) (_ | j) hi hj
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hj
    · have := coweight_D k i j
      simp only [ωDt, mDt, ofZ, dtZ, Option.some.injEq]; exact this
  have hωa : ∀ j, j ≠ none → dot (ωDt k j) ((mDt k L).α none) = -dDt k j := by
    rintro (_ | j) hj
    · exact absurd rfl hj
    · simp only [ωDt, mDt, ofZ, dtZ]
      rw [castNeg_sa, dot_neg_right, dot_sa, ωD_theta k hk j]
  obtain ⟨htj, ht0⟩ := Model.tot_aff (M := mDt k L) (d := dDt k) (j₀ := none) rfl rfl hω hωa hv hnorm
    hL.ne' hlevQ
  refine spec_of_endpoint _ _ (fun j => ?_) hq hend hu
  rw [htj j, ht0]; rfl

end QuiverMutation.SimpleDesc.EvictCoord

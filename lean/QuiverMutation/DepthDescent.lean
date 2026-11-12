import QuiverMutation.Rays
import QuiverMutation.Descent

/-!
# Theorem `depth`: a potential for the greedy descent (writeup §6.6)

In the frame of an upper labelled acyclic `B`, let `φ` be generic with positive system the chamber
`WPos B w₀`, and measure depth relative to it: `dp_P(β) = dp(w₀⁻¹ β)`. A *greedy* descent step is an
admissible move of maximal decrease. Each greedy step lowers `D(Γ) = Σ_i dp_P(γ_i)` by at least
one (Lemma `fold` for `ε = 1`, Lemma `rays` for `ε = -1, α ≥ 2`; the case `ε = -1, α = 1` is never
greedy), and `D ≥ n`. Hence a greedy descent from `Γ₀` takes at most `D(Γ₀) - n` steps, and
`dp ≤ ht`.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Depth

/-- The decrease of the height of `γ_i` in the move `(i, j)`. -/
noncomputable def decr (S : Mat n) (φ : Fin n → ℝ) (Γ : Fin n → Vec n) (i j : Fin n) : ℝ :=
  ev φ (Γ i) - |ev φ (Γ i) - bil S (Γ i) (Γ j) * ev φ (Γ j)|

/-- Admissible moves (those of `DStep`). -/
def Adm (S : Mat n) (φ : Fin n → ℝ) (Γ : Fin n → Vec n) (i j : Fin n) : Prop :=
  i ≠ j ∧ 0 < bil S (Γ i) (Γ j) ∧ 0 < decr S φ Γ i j

/-- A greedy descent step: an admissible move with maximal decrease. -/
inductive GStep (S : Mat n) (φ : Fin n → ℝ) : (Fin n → Vec n) → (Fin n → Vec n) → Prop
  | step (Γ : Fin n → Vec n) (i j : Fin n) (h : Adm S φ Γ i j)
      (hmax : ∀ i' j', Adm S φ Γ i' j' → decr S φ Γ i' j' ≤ decr S φ Γ i j) :
      GStep S φ Γ (Function.update Γ i (normPos φ (Γ i - bil S (Γ i) (Γ j) • Γ j)))

lemma GStep.dstep {S : Mat n} {φ : Fin n → ℝ} {Γ Γ' : Fin n → Vec n} (h : GStep S φ Γ Γ') :
    DStep S φ Γ Γ' := by
  obtain ⟨i, j, ⟨hij, hα, hdec⟩, -⟩ := h
  exact DStep.step Γ i j hij hα (by unfold decr at hdec; linarith)

/-- Depth relative to the chamber `WPos B w₀`, with `N₀ = w₀⁻¹`. -/
noncomputable def dpP (B N0 : Mat n) (β : Vec n) : ℕ := dp (cartan B) (N0 *ᵥ β)

/-- The potential `D(Γ) = Σ dp_P(γ_i)`. -/
noncomputable def Dsum (B N0 : Mat n) (Γ : Fin n → Vec n) : ℕ := ∑ i, dpP B N0 (Γ i)

lemma one_le_dp {S : Mat n} (hS : IsCartanLike S) {β : Vec n} (hβ : IsRealRoot S β)
    (hnn : Nonneg β) : 1 ≤ dp S β := by
  obtain ⟨l, hlen, hl⟩ := exists_dp (exists_word_out hS hβ)
  by_contra h; push Not at h
  have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst this; exact hl (by simpa [prod] using hnn)

section Main

variable {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} (hgen : Generic B φ) {w0 N0 : Mat n}
  (hw0 : IsW (cartan B) w0) (hN0 : IsW (cartan B) N0) (hNw : N0 * w0 = 1) (hwN : w0 * N0 = 1)
  (hP : PosSys B φ = WPos B w0)
include hB hw0 hN0 hNw hwN hP

lemma posRoot_of_mem {β : Vec n} (hβ : β ∈ PosSys B φ) : PosRoot B (N0 *ᵥ β) := by
  rw [hP] at hβ
  obtain ⟨u, hu, rfl⟩ := hβ
  rwa [mulVec_mulVec, hNw, one_mulVec]

include hgen in
/-- **Each greedy step lowers the potential.** -/
theorem depth_step {Γ Γ' : Fin n → Vec n} (hinv : DInv B φ Γ) (h : GStep (cartan B) φ Γ Γ') :
    Dsum B N0 Γ' < Dsum B N0 Γ := by
  have hS := isCartanLike_cartan hB
  have hinv' := (h.dstep).inv hB hgen hinv
  obtain ⟨i, j, ⟨hij, hα, hdec⟩, hmax⟩ := h
  set S := cartan B
  set α := bil S (Γ i) (Γ j)
  set v := Γ i - α • Γ j
  set Γ' := Function.update Γ i (normPos φ v)
  -- the new vector at `i` has smaller depth
  have hkey : dpP B N0 (normPos φ v) < dpP B N0 (Γ i) := by
    have hpi := posRoot_of_mem hB hw0 hN0 hNw hwN hP (hinv.pos i)
    have hpj := posRoot_of_mem hB hw0 hN0 hNw hwN hP (hinv.pos j)
    have hpn : PosRoot B (N0 *ᵥ normPos φ v) := by
      have := posRoot_of_mem hB hw0 hN0 hNw hwN hP (hinv'.pos i)
      simpa [Γ'] using this
    have hvr : IsRealRoot S v := by
      have : v = reflMat S (Γ j) *ᵥ Γ i := by
        simp only [v, reflMat_mulVec, bil_comm hS (Γ j) (Γ i)]; rfl
      rw [this]; exact ((hinv.pos j).1.reflMat_isW hS).isRealRoot (hinv.pos i).1
    have hv0 : ev φ v ≠ 0 := hgen v hvr
    have hjj : bil S (Γ j) (Γ j) = 2 := (hinv.pos j).1.bil_self hS
    have hiso : ∀ x y : Vec n, bil S (N0 *ᵥ x) (N0 *ᵥ y) = bil S x y := hN0.bil_mulVec hS
    have hconj : ∀ x y : Vec n, reflMat S (N0 *ᵥ y) *ᵥ (N0 *ᵥ x) = N0 *ᵥ (reflMat S y *ᵥ x) := by
      intro x y
      rw [reflMat_mulVec_conj hS hN0 hwN hNw, ← mulVec_mulVec, ← mulVec_mulVec,
        show w0 *ᵥ (N0 *ᵥ x) = x by rw [mulVec_mulVec, hwN, one_mulVec]]
    rcases lt_or_gt_of_ne hv0 with hneg | hpos
    · -- `ε = -1`
      have hnorm : normPos φ v = α • Γ j - Γ i := by
        simp only [normPos, if_pos hneg, v]; abel
      rw [hnorm] at hpn ⊢
      have hαZ : 1 ≤ α := hα
      rcases eq_or_lt_of_le hαZ with h1 | h2
      · -- `α = 1`: not greedy
        exfalso
        have hhi : 0 < ev φ (Γ i) := (hinv.pos i).2
        have hhj : 0 < ev φ (Γ j) := (hinv.pos j).2
        have hvφ : ev φ v = ev φ (Γ i) - ev φ (Γ j) := by
          simp only [v, ← h1, one_smul]
          simp [ev, Finset.sum_sub_distrib, mul_sub]
        have hji : bil S (Γ j) (Γ i) = 1 := by rw [bil_comm hS]; exact h1.symm
        have hα1 : bil S (Γ i) (Γ j) = 1 := h1.symm
        have hdij : decr S φ Γ i j = 2 * ev φ (Γ i) - ev φ (Γ j) := by
          simp only [decr]; rw [hα1]; push_cast
          rw [abs_of_neg (by linarith)]; ring
        have hdji : decr S φ Γ j i = ev φ (Γ i) := by
          simp only [decr]; rw [hji]; push_cast
          rw [abs_of_pos (by linarith)]; ring
        have hadm : Adm S φ Γ j i := ⟨hij.symm, by rw [hji]; norm_num, by rw [hdji]; exact hhi⟩
        have := hmax j i hadm
        rw [hdij, hdji] at this
        linarith
      · -- `α ≥ 2`: Lemma `rays`
        have hα2 : 2 ≤ α := h2
        have hφw : ∀ k, 0 < precomp φ w0 k := by
          intro k
          have hmem : w0 *ᵥ simple k ∈ PosSys B φ := by
            rw [hP]; exact ⟨simple k, ⟨IsRealRoot.simple k, fun i => by
              simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩, rfl⟩
          exact hmem.2
        have hbil : bil S (N0 *ᵥ Γ i) (N0 *ᵥ Γ j) = α := hiso _ _
        have hxe : bil S (N0 *ᵥ Γ i) (N0 *ᵥ Γ j) • (N0 *ᵥ Γ j) - N0 *ᵥ Γ i =
            N0 *ᵥ (α • Γ j - Γ i) := by
          rw [hbil, mulVec_sub, mulVec_smul]
        have hφlt : ev (precomp φ w0) (bil S (N0 *ᵥ Γ i) (N0 *ᵥ Γ j) • (N0 *ᵥ Γ j) - N0 *ᵥ Γ i) <
            ev (precomp φ w0) (N0 *ᵥ Γ i) := by
          rw [hxe, ev_precomp, ev_precomp, mulVec_mulVec, mulVec_mulVec, hwN, one_mulVec,
            one_mulVec]
          have hd : |ev φ (Γ i) - α * ev φ (Γ j)| < ev φ (Γ i) := by unfold decr at hdec; linarith
          have hvφ : ev φ v = ev φ (Γ i) - α * ev φ (Γ j) := by
            simp only [v]; simp [ev, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          have : ev φ (α • Γ j - Γ i) = -(ev φ v) := by
            rw [ev_sub_smul, hvφ]; ring
          rw [this, hvφ]
          rw [abs_lt] at hd; linarith [hd.1]
        have := rays hB hφw hpi hpj (by rw [hbil]; exact hα2) (by rw [hxe]; exact hpn) hφlt
        rw [hxe] at this
        exact this
    · -- `ε = 1`: Lemma `fold`
      have hnorm : normPos φ v = v := by simp only [normPos, if_neg (not_lt.2 hpos.le)]
      rw [hnorm] at hpn ⊢
      have hbil : bil S (N0 *ᵥ v) (N0 *ᵥ Γ j) < 0 := by
        rw [hiso]
        simp only [v, bil_sub_smul_left, hjj]
        have : (0 : ℤ) < α := hα
        show bil S (Γ i) (Γ j) - α * 2 < 0
        omega
      have hfold := fold hS (fun a b hab => by
          simp only [S, cartan, if_neg hab]; exact neg_nonpos.2 (abs_nonneg _))
        hpn.1 hpn.2 hpj.1 hpj.2 hbil
      have hrefl : reflMat S (N0 *ᵥ Γ j) *ᵥ (N0 *ᵥ v) = N0 *ᵥ Γ i := by
        rw [hconj, reflMat_mulVec, bil_comm hS (Γ j) v]
        simp only [v, bil_sub_smul_left, hjj]
        congr 1; ext k; simp; ring
      rw [hrefl] at hfold
      exact hfold
  -- sum up
  apply Finset.sum_lt_sum
  · intro k _
    by_cases hk : k = i
    · subst hk; simp only [Γ', Function.update_self]; exact hkey.le
    · simp only [Γ', Function.update_of_ne hk]; exact le_refl _
  · exact ⟨i, Finset.mem_univ _, by simp only [Γ', Function.update_self]; exact hkey⟩

lemma n_le_Dsum {Γ : Fin n → Vec n} (hinv : DInv B φ Γ) : n ≤ Dsum B N0 Γ := by
  have hS := isCartanLike_cartan hB
  calc n = ∑ _i : Fin n, 1 := by simp
    _ ≤ Dsum B N0 Γ := Finset.sum_le_sum fun i _ => by
        have := posRoot_of_mem hB hw0 hN0 hNw hwN hP (hinv.pos i)
        exact one_le_dp hS this.1 this.2

include hgen in
/-- **Theorem `depth`**: a greedy descent from `Γ₀` takes at most `D(Γ₀) - n` steps. -/
theorem depth_bound {Γ0 : Fin n → Vec n} (hinv : DInv B φ Γ0) (N : ℕ)
    (chain : ℕ → (Fin n → Vec n)) (h0 : chain 0 = Γ0)
    (hchain : ∀ k < N, GStep (cartan B) φ (chain k) (chain (k + 1))) :
    N + n ≤ Dsum B N0 Γ0 := by
  have key : ∀ k, k ≤ N → DInv B φ (chain k) ∧ Dsum B N0 (chain k) + k ≤ Dsum B N0 Γ0 := by
    intro k
    induction k with
    | zero => intro _; rw [h0]; exact ⟨hinv, le_refl _⟩
    | succ k ih =>
      intro hk
      obtain ⟨hik, hdk⟩ := ih (by omega)
      have hs := hchain k (by omega)
      refine ⟨(hs.dstep).inv hB hgen hik, ?_⟩
      have := depth_step hB hgen hw0 hN0 hNw hwN hP hik hs
      omega
  obtain ⟨hiN, hdN⟩ := key N le_rfl
  have := n_le_Dsum hB hw0 hN0 hNw hwN hP hiN
  omega

end Main

/-- `dp ≤ ht` for positive roots. -/
theorem dp_le_ht {S : Mat n} (hS : IsCartanLike S) (hneg : ∀ i j, i ≠ j → S i j ≤ 0) :
    ∀ (N : ℕ) (β : Vec n), IsRealRoot S β → Nonneg β → (∑ i, β i) = N → (dp S β : ℤ) ≤ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro β hβ hnn hN
  by_cases hsimple : ∃ i, β = simple i
  · obtain ⟨i, rfl⟩ := hsimple
    have h1 : dp S (simple i : Vec n) ≤ 1 := by
      have : ¬ Nonneg (prod S [i] *ᵥ simple i) := by
        intro h
        have := h i
        have e : (r S i *ᵥ simple i) i = -1 := by
          rw [r_mulVec]; simp [mulVec, dotProduct, simple, Pi.single_apply, hS.diag]
        simp only [prod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          Matrix.mul_one] at this
        rw [e] at this; omega
      exact dp_le this
    have hsum : ∑ j, (simple i : Vec n) j = 1 := by simp [simple]
    omega
  push Not at hsimple
  -- some `i` with `β_i > 0` and `(Sβ)_i > 0`
  have h2 := hβ.bil_self hS
  obtain ⟨i, hi⟩ : ∃ i, 0 < β i * (S *ᵥ β) i := by
    by_contra h; push Not at h
    have : bil S β β ≤ 0 := by
      simp only [bil, dotProduct]; exact Finset.sum_nonpos fun i _ => h i
    rw [h2] at this; norm_num at this
  have hbi : 0 < β i := by
    rcases lt_or_eq_of_le (hnn i) with h | h
    · exact h
    · rw [← h, zero_mul] at hi; exact absurd hi (lt_irrefl _)
  have hsi : 0 < (S *ᵥ β) i := pos_of_mul_pos_right hi hbi.le
  set β' := r S i *ᵥ β
  have hβ' : IsRealRoot S β' := hβ.reflect i
  have hnn' : Nonneg β' := r_nonneg_of_ne hS hneg hβ hnn (hsimple i)
  have hsum' : ∑ j, β' j = N - (S *ᵥ β) i := by
    simp only [β', r_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    simp [simple, hN]
  have hN' : 0 ≤ ∑ j, β' j := Finset.sum_nonneg fun j _ => hnn' j
  obtain ⟨N', hN'eq⟩ : ∃ N' : ℕ, (∑ j, β' j) = N' := ⟨(∑ j, β' j).toNat, by omega⟩
  have hlt : N' < N := by omega
  have ih' := ih N' hlt β' hβ' hnn' hN'eq
  -- `dp β ≤ dp β' + 1`
  obtain ⟨l, hlen, hl⟩ := exists_dp (exists_word_out hS hβ')
  have : ¬ Nonneg (prod S (l ++ [i]) *ᵥ β) := by
    rw [prod_concat, ← mulVec_mulVec]; exact hl
  have h3 := dp_le this
  simp only [List.length_append, List.length_singleton] at h3
  omega

end Depth

end QuiverMutation

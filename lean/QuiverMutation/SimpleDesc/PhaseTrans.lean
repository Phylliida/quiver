import QuiverMutation.SimpleDesc.Frame

/-!
# PHASE: translations are words in reflections (`PHASE-PROOF.md` §4.1)

For a symmetric `S`, an isotropic `d̂` (`(d̂, d̂) = 0`) and `f̂ ⊥ d̂`, the **Eichler–Siegel translation**
`T(v) = v + (d̂, v) f̂ − ((f̂, v) + q (d̂, v)) d̂` (`trM S d̂ f̂ q`, `q` half the norm of `f̂`) satisfies
`T_{f̂} T_{û} = T_{f̂+û}` (`trM_mul`), `T_{α} = s_α s_{α+d̂}` for a norm-2 `α ⊥ d̂` (`trM_unit`) and
`T_{−α} = s_{α+d̂} s_α` (`trM_neg_unit`). Hence every translation by an integral combination of such `α` is a
word in the reflections (`trM_mem`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix

variable {n : ℕ} {S : Mat n}

/-- The translation matrix `v ↦ v + (d̂, v) f̂ − ((f̂, v) + q (d̂, v)) d̂`. -/
def trM (S : Mat n) (dh fh : Vec n) (q : ℤ) : Mat n :=
  1 + vecMulVec fh (dh ᵥ* S) - vecMulVec dh (fh ᵥ* S + q • (dh ᵥ* S))

lemma trM_mulVec (dh fh : Vec n) (q : ℤ) (v : Vec n) :
    trM S dh fh q *ᵥ v = v + bil S dh v • fh - (bil S fh v + q * bil S dh v) • dh := by
  ext i
  simp only [trM, sub_mulVec, add_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    bil]
  rw [vecMulVec_mulVec, vecMulVec_mulVec, add_dotProduct, smul_dotProduct]
  simp only [← dotProduct_mulVec]
  simp [op_smul_eq_smul, mul_comm]

variable (hS : IsCartanLike S)
include hS

lemma trM_mul {dh fh uh : Vec n} (q r : ℤ) (hdd : bil S dh dh = 0) (hdf : bil S dh fh = 0)
    (hdu : bil S dh uh = 0) : trM S dh fh q * trM S dh uh r = trM S dh (fh + uh) (q + r + bil S fh uh) := by
  rw [ext_iff_mulVec]; intro v
  have hfd : bil S fh dh = 0 := by rw [bil_comm hS]; exact hdf
  rw [← mulVec_mulVec, trM_mulVec, trM_mulVec, trM_mulVec]
  have e1 : bil S dh (v + bil S dh v • uh - (bil S uh v + r * bil S dh v) • dh) = bil S dh v := by
    rw [bilS_sub_r, bilS_add_r, bilS_smul_r, bilS_smul_r, hdu, hdd]; ring
  have e2 : bil S fh (v + bil S dh v • uh - (bil S uh v + r * bil S dh v) • dh) =
      bil S fh v + bil S dh v * bil S fh uh := by
    rw [bilS_sub_r, bilS_add_r, bilS_smul_r, bilS_smul_r, hfd]; ring
  rw [e1, e2, bilS_add_l]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma trM_zero (dh : Vec n) : trM S dh 0 0 = 1 := by
  rw [ext_iff_mulVec]; intro v
  rw [trM_mulVec]; simp [bil]

lemma trM_unit {dh α : Vec n} (haa : bil S α α = 2) (had : bil S α dh = 0) (hdd : bil S dh dh = 0) :
    trM S dh α 1 = reflMat S α * reflMat S (α + dh) := by
  rw [ext_iff_mulVec]; intro v
  have hda : bil S dh α = 0 := by rw [bil_comm hS]; exact had
  rw [← mulVec_mulVec, trM_mulVec, reflMat_mulVec, reflMat_mulVec]
  have e : bil S α (v - bil S (α + dh) v • (α + dh)) = bil S α v - bil S (α + dh) v * 2 := by
    rw [bilS_sub_r, bilS_smul_r, bilS_add_r, haa, had]; ring
  rw [e, bilS_add_l]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma trM_neg_unit {dh α : Vec n} (haa : bil S α α = 2) (had : bil S α dh = 0) (hdd : bil S dh dh = 0) :
    trM S dh (-α) 1 = reflMat S (α + dh) * reflMat S α := by
  have hda : bil S dh α = 0 := by rw [bil_comm hS]; exact had
  have hdna : bil S dh (-α) = 0 := by rw [bilS_neg_r, hda, neg_zero]
  have h1 : trM S dh (-α) 1 * trM S dh α 1 = 1 := by
    rw [trM_mul hS 1 1 hdd hdna hda, neg_add_cancel, bilS_neg_l, haa]
    norm_num
    exact trM_zero hS dh
  have hα2 : bil S (α + dh) (α + dh) = 2 := by
    rw [bilS_add_l, bilS_add_r, bilS_add_r, haa, had, hda, hdd]; norm_num
  calc trM S dh (-α) 1 = trM S dh (-α) 1 * (trM S dh α 1 * (reflMat S (α + dh) * reflMat S α)) := by
        rw [trM_unit hS haa had hdd, Matrix.mul_assoc, ← Matrix.mul_assoc (reflMat S (α + dh)),
          reflMat_mul_self hα2, Matrix.one_mul, reflMat_mul_self haa, Matrix.mul_one]
    _ = reflMat S (α + dh) * reflMat S α := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- **Translations are words.** Let `hq` be a half-norm (`hq(u+v) = hq u + hq v + (u, v)`, `hq(γ_i) = 1`,
`hq (−u) = hq u`) and suppose that for every `i ∈ J` the reflections in `γ_i` and `γ_i + d̂` lie in a set `Gp`
closed under products and containing `1`, with `(γ_i, γ_i) = 2`, `(γ_i, d̂) = 0`, `(d̂, d̂) = 0`. Then for every
integral `f` supported on `J`, the translation by `f̂ = Σ f_i γ_i` lies in `Gp`. -/
lemma trM_mem {Gp : Mat n → Prop} (h1 : Gp 1) (hmul : ∀ M N, Gp M → Gp N → Gp (M * N))
    {γ : Fin n → Vec n} {dh : Vec n} {J : Finset (Fin n)} {hq : Vec n → ℤ}
    (hq_add : ∀ u v, hq (u + v) = hq u + hq v + bil S u v) (hq_neg : ∀ u, hq (-u) = hq u)
    (hq_one : ∀ i ∈ J, hq (γ i) = 1) (hgg : ∀ i ∈ J, bil S (γ i) (γ i) = 2) (hgd : ∀ i ∈ J, bil S (γ i) dh = 0)
    (hdd : bil S dh dh = 0) (hr1 : ∀ i ∈ J, Gp (reflMat S (γ i))) (hr2 : ∀ i ∈ J, Gp (reflMat S (γ i + dh))) :
    ∀ (N : ℕ) (f : Fin n → ℤ), (∀ i, i ∉ J → f i = 0) → ∑ i, (f i).natAbs = N →
      Gp (trM S dh (∑ i, f i • γ i) (hq (∑ i, f i • γ i))) := by
  have hdsum : ∀ f : Fin n → ℤ, (∀ i, i ∉ J → f i = 0) → bil S dh (∑ i, f i • γ i) = 0 := by
    intro f hf
    simp only [bil, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ J
    · have := hgd i hi
      rw [bil_comm hS] at this
      rw [bil] at this; rw [this, mul_zero]
    · rw [hf i hi, zero_mul]
  intro N
  induction N with
  | zero =>
    intro f _ hN
    have hf0 : ∀ i, f i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff.1 hN) i (Finset.mem_univ _)
      omega
    simp only [hf0, zero_smul, Finset.sum_const_zero]
    have h00 := hq_add 0 0
    have hb : bil S 0 0 = 0 := by simp [bil]
    rw [add_zero, hb] at h00
    have : hq 0 = 0 := by omega
    rw [this, trM_zero hS]; exact h1
  | succ N ih =>
    intro f hf hN
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
      by_contra hc; push_neg at hc; simp [hc] at hN
    have hiJ : i ∈ J := by by_contra hiJ; exact hi (hf i hiJ)
    set s : ℤ := if 0 < f i then 1 else -1 with hs
    set f' : Fin n → ℤ := f - s • Pi.single i 1 with hf'
    have hf'J : ∀ j, j ∉ J → f' j = 0 := fun j hj => by
      have hji : j ≠ i := fun e => hj (e ▸ hiJ)
      simp [hf', hf j hj, Pi.single_apply, hji]
    have hN' : ∑ j, (f' j).natAbs = N := by
      have hsplit : ∀ g : Fin n → ℤ, ∑ j, (g j).natAbs = (g i).natAbs + ∑ j ∈ Finset.univ.erase i, (g j).natAbs :=
        fun g => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      have hrest : ∑ j ∈ Finset.univ.erase i, (f' j).natAbs = ∑ j ∈ Finset.univ.erase i, (f j).natAbs :=
        Finset.sum_congr rfl fun j hj => by
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp [hf', Pi.single_apply, hji]
      have hfi : (f' i).natAbs + 1 = (f i).natAbs := by
        simp only [hf', Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hs]
        split_ifs with hpos <;> omega
      rw [hsplit, hrest]; rw [hsplit] at hN; omega
    have hIH := ih f' hf'J hN'
    have hsum : ∑ j, f j • γ j = ∑ j, f' j • γ j + s • γ i := by
      have hfj : ∀ j, f j = f' j + (if j = i then s else 0) := fun j => by
        simp only [hf', Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]; split_ifs <;> ring
      simp only [hfj, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    have hunit : Gp (trM S dh (s • γ i) (hq (s • γ i))) := by
      rcases (show s = 1 ∨ s = -1 by rw [hs]; split_ifs <;> simp) with h | h
      · rw [h, one_smul, hq_one i hiJ, trM_unit hS (hgg i hiJ) (hgd i hiJ) hdd]
        exact hmul _ _ (hr1 i hiJ) (hr2 i hiJ)
      · rw [h, neg_one_smul, hq_neg, hq_one i hiJ, trM_neg_unit hS (hgg i hiJ) (hgd i hiJ) hdd]
        exact hmul _ _ (hr2 i hiJ) (hr1 i hiJ)
    have hds : bil S dh (s • γ i) = 0 := by
      rw [bilS_smul_r]
      have := hgd i hiJ; rw [bil_comm hS] at this; rw [this, mul_zero]
    have := hmul _ _ hIH hunit
    rw [trM_mul hS _ _ hdd (hdsum f' hf'J) hds, ← hq_add, ← hsum] at this
    exact this

end QuiverMutation.SimpleDesc.Phase

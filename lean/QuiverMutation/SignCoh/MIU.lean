import QuiverMutation.SignCoh.MIFin2
import QuiverMutation.Tang.GMat

/-!
# Mutation invariance, C5 (uniqueness): `ρ⁺(A_s) = Y` (sc/MI.md §C5, sc/MI-LEAN.md §5)

`relMut hB k B2 hB2` is the change of coordinates `s → μ_k s` as a `RelData` (`E = F_k = 1 + rowE k B` of
`Tang/GMat.lean`, cone `C = {a : a_k ≤ p⁺(a)}`). Classes: `t + j e_k` with `t_k = 0`. The polynomial lemma
`rev_conv_iff` (reversal commutes with multiplication by `(1+u)^c`) is the class identity of the proof.
-/

namespace QuiverMutation.SignCoh

open Finset

variable {n : ℕ} {B : Mat n}

/-! ### The reversal lemma -/

/-- `conv c f j = Σ_{i ≤ j} f i · C(c, j - i)`: coefficients of `f(u)·(1+u)^c`. -/
def conv (c : ℕ) (f : ℕ → ℚ) (j : ℕ) : ℚ := ∑ i ∈ range (j + 1), f i * (c.choose (j - i) : ℚ)

open Polynomial in
lemma coeff_mul_X_add_one_pow (p : ℚ[X]) (c j : ℕ) :
    (p * (X + 1) ^ c).coeff j = conv c (fun i => p.coeff i) j := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * ((X + 1) ^ c).coeff b)]
  simp only [coeff_X_add_one_pow, conv]

open Polynomial in
lemma reflect_X_add_one_pow (c : ℕ) : reflect c ((X + 1 : ℚ[X]) ^ c) = (X + 1) ^ c := by
  ext i
  rw [coeff_reflect, coeff_X_add_one_pow, coeff_X_add_one_pow]
  by_cases hi : i ≤ c
  · rw [revAt_le hi, Nat.choose_symm hi]
  · rw [revAt, Function.Embedding.coeFn_mk, if_neg hi]

open Polynomial in
lemma natDegree_X_add_one_pow_le (c : ℕ) : ((X + 1 : ℚ[X]) ^ c).natDegree ≤ c := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN; rw [coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt hN]; simp

open Polynomial in
/-- Reversal (`j ↦ N - j`) of sequences supported in `[0, N]` commutes with multiplication by `(1+u)^c`
(then reversing in `[0, N + c]`), and that multiplication is injective. -/
theorem rev_conv_iff (c N : ℕ) (f g : ℕ → ℚ) (hf : ∀ j, N < j → f j = 0) (hg : ∀ j, N < j → g j = 0) :
    (∀ j ≤ N + c, conv c g j = conv c f (N + c - j)) ↔ (∀ j ≤ N, g j = f (N - j)) := by
  set pf : ℚ[X] := ∑ i ∈ range (N + 1), C (f i) * X ^ i with hpf
  set pg : ℚ[X] := ∑ i ∈ range (N + 1), C (g i) * X ^ i with hpg
  have cp : ∀ (h : ℕ → ℚ), (∀ j, N < j → h j = 0) → ∀ m,
      (∑ i ∈ range (N + 1), C (h i) * X ^ i).coeff m = h m := by
    intro h hh m
    rw [finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m (fun b _ hb => if_neg (Ne.symm hb))]
    · simp
    · intro hm; rw [mem_range, not_lt] at hm; rw [hh m (by omega)]; simp
  have cpf : ∀ m, pf.coeff m = f m := cp f hf
  have cpg : ∀ m, pg.coeff m = g m := cp g hg
  have hdf : pf.natDegree ≤ N := natDegree_le_iff_coeff_eq_zero.2 fun m hm => by rw [cpf, hf m hm]
  have hdg : pg.natDegree ≤ N := natDegree_le_iff_coeff_eq_zero.2 fun m hm => by rw [cpg, hg m hm]
  have hcf : ∀ j, (pf * (X + 1) ^ c).coeff j = conv c f j := fun j => by
    rw [coeff_mul_X_add_one_pow]; simp only [cpf]
  have hcg : ∀ j, (pg * (X + 1) ^ c).coeff j = conv c g j := fun j => by
    rw [coeff_mul_X_add_one_pow]; simp only [cpg]
  have key : reflect (N + c) (pf * (X + 1) ^ c) = reflect N pf * (X + 1) ^ c := by
    rw [reflect_mul _ _ hdf (natDegree_X_add_one_pow_le c), reflect_X_add_one_pow]
  have hdeg : ∀ p : ℚ[X], p.natDegree ≤ N → ∀ j, N + c < j → (p * (X + 1) ^ c).coeff j = 0 := by
    intro p hp j hj
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans
      (add_le_add hp (natDegree_X_add_one_pow_le c))) hj)
  constructor
  · intro h
    have e1 : pg * (X + 1) ^ c = reflect (N + c) (pf * (X + 1) ^ c) := by
      ext j
      rw [coeff_reflect]
      by_cases hj : j ≤ N + c
      · rw [revAt_le hj, hcg, hcf, h j hj]
      · rw [revAt, Function.Embedding.coeFn_mk, if_neg hj, hdeg pg hdg j (by omega),
          hdeg pf hdf j (by omega)]
    rw [key] at e1
    have e2 : pg = reflect N pf := mul_right_cancel₀ (pow_ne_zero c (X_add_C_ne_zero (1 : ℚ))) e1
    intro j hj
    have := congrArg (fun p : ℚ[X] => p.coeff j) e2
    simp only at this
    rwa [coeff_reflect, revAt_le hj, cpg, cpf] at this
  · intro h
    have e2 : pg = reflect N pf := by
      ext m
      rw [coeff_reflect, cpg]
      by_cases hm : m ≤ N
      · rw [revAt_le hm, cpf, h m hm]
      · rw [revAt, Function.Embedding.coeFn_mk, if_neg hm, cpf, hf m (by omega), hg m (by omega)]
    intro j hj
    have := congrArg (fun p : ℚ[X] => p.coeff j) key
    simp only at this
    rw [← e2, coeff_reflect, revAt_le hj, hcf, hcg] at this
    exact this.symm

lemma rev_symm (N : ℕ) (f g : ℕ → ℚ) : (∀ j ≤ N, g j = f (N - j)) ↔ (∀ j ≤ N, f j = g (N - j)) := by
  constructor <;> intro h j hj
  · rw [h (N - j) (Nat.sub_le N j), Nat.sub_sub_self hj]
  · rw [h (N - j) (Nat.sub_le N j), Nat.sub_sub_self hj]

open MvPowerSeries Matrix

/-! ### The relabeling `s → μ_k s` -/

lemma Fmat_mulVec (k : Fin n) (v : Fin n → ℤ) (i : Fin n) :
    (Tang.Fmat k B *ᵥ v) i =
      if i = k then -v k + ∑ j, (if j = k then 0 else pos (B k j)) * v j else v i := by
  rw [Tang.Fmat, add_mulVec, one_mulVec, Pi.add_apply]
  rw [mulVec, dotProduct]
  simp only [Tang.rowE]
  split_ifs with hi
  · subst hi
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [if_true]
    have e1 : ∑ x ∈ univ.erase i, (if x = i then (-2 : ℤ) else pos (B i x)) * v x =
        ∑ x ∈ univ.erase i, (if x = i then (0 : ℤ) else pos (B i x)) * v x :=
      Finset.sum_congr rfl (fun j hj => by
        rw [if_neg (Finset.ne_of_mem_erase hj), if_neg (Finset.ne_of_mem_erase hj)])
    rw [e1]
    ring
  · simp

lemma pp_eq_sum (k : Fin n) (a : Fin n →₀ ℕ) :
    pp B k a = ∑ j, (if j = k then 0 else pos (B k j)) * toL a j := rfl

lemma pp_single_k (B : Mat n) (k : Fin n) (j : ℕ) : pp B k (Finsupp.single k j) = 0 := by
  simp only [pp]
  refine sum_eq_zero fun i _ => ?_
  by_cases h : i = k
  · simp [h]
  · simp [Ne.symm h]

lemma pm_single_k (B : Mat n) (k : Fin n) (j : ℕ) : pm B k (Finsupp.single k j) = 0 := by
  simp only [pm]
  refine sum_eq_zero fun i _ => ?_
  by_cases h : i = k
  · simp [h]
  · simp [Ne.symm h]

/-- The cone of the relabeling. -/
def cMut (B : Mat n) (k : Fin n) : Set (Fin n →₀ ℕ) := {a | (a k : ℤ) ≤ pp B k a}

/-- The change of coordinates `s → μ_k s` (`B2 = μ_k B`). -/
noncomputable def relMut (hB : IsSkew B) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B) : RelData n where
  E := Tang.Fmat k B
  B := B
  B' := B2
  C := cMut B k
  hE2 := Tang.Fmat_mul_self k B
  hB' := by rw [hB2]; exact Tang.gmutate_eq_FT_mul_mul hB k
  hC0 := by simp [cMut, pp]
  hCadd := fun a b ha hb => by
    simp only [cMut, Set.mem_setOf_eq, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, pp_add] at *
    linarith
  hCnn := fun a ha i => by
    rw [Fmat_mulVec]
    split_ifs with hi
    · rw [← pp_eq_sum]; simp only [toL]; have : (a k : ℤ) ≤ pp B k a := ha; linarith
    · simp [toL]
  hCmap := fun a ha => by
    have ha' : (a k : ℤ) ≤ pp B k a := ha
    set a' := (Finsupp.equivFunOnFinite.symm (fun i => ((Tang.Fmat k B *ᵥ toL a) i).toNat) :
      Fin n →₀ ℕ) with ha'def
    have e : ∀ i, i ≠ k → a' i = a i := fun i hi => by
      simp [ha'def, Fmat_mulVec, hi, toL]
    have hpp : pp B k a' = pp B k a := by
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · simp
      · rw [e i h]
    have ek : (a' k : ℤ) = pp B k a - a k := by
      have h1 : (Tang.Fmat k B *ᵥ toL a) k = pp B k a - a k := by
        rw [Fmat_mulVec, if_pos rfl, ← pp_eq_sum]; simp only [toL]; ring
      have h2 : a' k = ((Tang.Fmat k B *ᵥ toL a) k).toNat := by simp [ha'def]
      rw [h2, h1, Int.toNat_of_nonneg (by omega)]
    show (a' k : ℤ) ≤ pp B k a'
    rw [hpp, ek]; omega

variable (hB : IsSkew B) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B)

lemma relMut_C : (relMut hB k B2 hB2).C = cMut B k := rfl

lemma relMut_tau_ne {a : Fin n →₀ ℕ} (ha : a ∈ cMut B k) {i : Fin n} (hi : i ≠ k) :
    (relMut hB k B2 hB2).tau a i = a i := by
  have := congrFun ((relMut hB k B2 hB2).toL_tau ha) i
  simp only [toL] at this
  have h2 : ((relMut hB k B2 hB2).E *ᵥ toL a) i = a i := by
    show (Tang.Fmat k B *ᵥ toL a) i = _
    rw [Fmat_mulVec, if_neg hi]; rfl
  omega

lemma relMut_tau_k {a : Fin n →₀ ℕ} (ha : a ∈ cMut B k) :
    ((relMut hB k B2 hB2).tau a k : ℤ) = pp B k a - a k := by
  have := congrFun ((relMut hB k B2 hB2).toL_tau ha) k
  simp only [toL] at this
  rw [this]
  show (Tang.Fmat k B *ᵥ toL a) k = _
  rw [Fmat_mulVec, if_pos rfl, ← pp_eq_sum]; simp only [toL]; ring

lemma pp_add_single (t : Fin n →₀ ℕ) (j : ℕ) : pp B k (t + Finsupp.single k j) = pp B k t := by
  rw [pp_add, pp_single_k, add_zero]

lemma pm_add_single (t : Fin n →₀ ℕ) (j : ℕ) : pm B k (t + Finsupp.single k j) = pm B k t := by
  rw [pm_add, pm_single_k, add_zero]

lemma mem_cMut_iff {t : Fin n →₀ ℕ} (ht : t k = 0) (j : ℕ) :
    t + Finsupp.single k j ∈ cMut B k ↔ (j : ℤ) ≤ pp B k t := by
  show ((t + Finsupp.single k j) k : ℤ) ≤ _ ↔ _
  rw [pp_add_single]; simp [ht]

/-- `τ(t + j e_k) = t + (p⁺(t) - j) e_k`. -/
lemma relMut_tau_class {t : Fin n →₀ ℕ} (ht : t k = 0) {j : ℕ} (hj : (j : ℤ) ≤ pp B k t) :
    (relMut hB k B2 hB2).tau (t + Finsupp.single k j) =
      t + Finsupp.single k ((pp B k t).toNat - j) := by
  have hm := (mem_cMut_iff k ht j).2 hj
  ext i
  by_cases hi : i = k
  · subst hi
    have := relMut_tau_k hB i B2 hB2 hm
    rw [pp_add_single] at this
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ht, zero_add] at this ⊢
    omega
  · rw [relMut_tau_ne hB k B2 hB2 hm hi]
    simp [Ne.symm hi]

/-! ### The class identity -/

lemma class_core (Np Nm : ℕ) (P Xs Q Yt : ℕ → ℚ)
    (hP : ∀ j, Nm < j → P j = 0) (hYt : ∀ j, Nm < j → Yt j = 0)
    (hXs : ∀ j, Np < j → Xs j = 0) (hQ : ∀ j, Np < j → Q j = 0)
    (h : (∃ c, Np = Nm + c ∧ Xs = conv c P ∧ Q = conv c Yt) ∨
      (∃ c, Nm = Np + c ∧ P = conv c Xs ∧ Yt = conv c Q)) :
    (∀ j ≤ Np, Q j = Xs (Np - j)) ↔ (∀ j ≤ Nm, P j = Yt (Nm - j)) := by
  rcases h with ⟨c, hN, hX, hQc⟩ | ⟨c, hN, hPc, hY⟩
  · subst hN; rw [hX, hQc, rev_conv_iff c Nm P Yt hP hYt, rev_symm]
  · subst hN; rw [hPc, hY, rev_symm (Np + c) (conv c Q) (conv c Xs), rev_conv_iff c Np Xs Q hXs hQ]

lemma om_mutate_eb (k : Fin n) (a : Fin n →₀ ℕ) : om (mutate k B) (eb k) a = -om B (eb k) a := by
  rw [om_eb, om_eb, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mutate_apply_k_left]; ring

lemma pp_mutate (k : Fin n) (a : Fin n →₀ ℕ) : pp (mutate k B) k a = pm B k a := by
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [mutate_apply_k_left]

lemma pm_mutate (k : Fin n) (a : Fin n →₀ ℕ) : pm (mutate k B) k a = pp B k a := by
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · rw [mutate_apply_k_left, neg_neg]

lemma om_add_single (hB : IsSkew B) (k : Fin n) (t : Fin n →₀ ℕ) (j : ℕ) :
    om B (eb k) (t + Finsupp.single k j) = om B (eb k) t := by
  rw [om_eb_eq hB, om_eb_eq hB, pp_add_single, pm_add_single]

lemma add_single_sub_single {t : Fin n →₀ ℕ} (ht : t k = 0) {i j : ℕ} (hij : i ≤ j) :
    t + Finsupp.single k j - Finsupp.single k i = t + Finsupp.single k (j - i) := by
  ext l
  by_cases hl : l = k
  · subst hl; simp [Finsupp.tsub_apply, ht]
  · simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hl]

/-- Coefficients of a series along the class `t + ℕ e_k`. -/
noncomputable def cl (k : Fin n) (F : PS n) (t : Fin n →₀ ℕ) (j : ℕ) : ℚ := coeff (t + Finsupp.single k j) F

lemma conv_of_sum {t : Fin n →₀ ℕ} (ht : t k = 0) (F : PS n) (c j : ℕ) :
    ∑ i ∈ range ((t + Finsupp.single k j) k + 1),
      coeff (t + Finsupp.single k j - Finsupp.single k i) F * (c.choose i : ℚ) = conv c (cl k F t) j := by
  have hk : (t + Finsupp.single k j) k = j := by simp [ht]
  rw [hk, conv, ← Finset.sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [Nat.add_sub_cancel, add_single_sub_single k ht (Nat.sub_le j i), cl, Nat.sub_sub_self hi']

lemma cl_PsiK (hB : IsSkew B) (k : Fin n) (F : PS n) {t : Fin n →₀ ℕ} (ht : t k = 0) {c : ℕ}
    (hc : om B (eb k) t = c) : cl k ((PsiK hB k).val 0 F) t = conv c (cl k F t) := by
  funext j
  rw [cl, coeff_PsiK_zero hB k F _ (by rw [om_add_single hB, hc]), conv_of_sum k ht]

lemma cl_PsiK_inv (hB : IsSkew B) (k : Fin n) (F : PS n) {t : Fin n →₀ ℕ} (ht : t k = 0) {c : ℕ}
    (hc : -om B (eb k) t = c) : cl k (((PsiK hB k)⁻¹).val 0 F) t = conv c (cl k F t) := by
  funext j
  rw [cl, coeff_PsiK_inv_zero hB k F _ (by rw [om_add_single hB, hc]), conv_of_sum k ht]

lemma cl_supp {F : PS n} {p : ℤ} (hF : ∀ a, coeff a F ≠ 0 → (a k : ℤ) ≤ p) {t : Fin n →₀ ℕ} (ht : t k = 0)
    (j : ℕ) (hj : p.toNat < j) : cl k F t j = 0 := by
  by_contra h
  have := hF _ h
  simp [ht] at this
  omega

lemma coeff_relMut_class (hB : IsSkew B) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B) (F : PS n)
    {t : Fin n →₀ ℕ} (ht : t k = 0) (j : ℕ) :
    coeff (t + Finsupp.single k j) ((relMut hB k B2 hB2).rel F) =
      if (j : ℤ) ≤ pp B k t then cl k F t ((pp B k t).toNat - j) else 0 := by
  rw [RelData.coeff_rel, relMut_C]
  by_cases hj : (j : ℤ) ≤ pp B k t
  · rw [if_pos ((mem_cMut_iff k ht j).2 hj), if_pos hj, relMut_tau_class hB k B2 hB2 ht hj]; rfl
  · rw [if_neg (fun h => hj ((mem_cMut_iff k ht j).1 h)), if_neg hj]

lemma cl_zero_of {F : PS n} {q : (Fin n →₀ ℕ) → ℤ} (hF : ∀ a, a ≠ 0 → coeff a F ≠ 0 → (a k : ℤ) ≤ q a)
    {t : Fin n →₀ ℕ} (ht : t k = 0) (hq : ∀ j, q (t + Finsupp.single k j) = q t) (j : ℕ) (hj : (q t).toNat < j) :
    cl k F t j = 0 := by
  by_contra h
  have hne : t + Finsupp.single k j ≠ 0 := fun h0 => by
    have := congrArg (fun a : Fin n →₀ ℕ => a k) h0; simp [ht] at this; omega
  have := hF _ hne h
  rw [hq] at this; simp [ht] at this; omega

lemma rel_class_iff (hB : IsSkew B) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B) (F G : PS n)
    {t : Fin n →₀ ℕ} (ht : t k = 0) (hG : ∀ j, (pp B k t).toNat < j → cl k G t j = 0) :
    (∀ j, coeff (t + Finsupp.single k j) ((relMut hB k B2 hB2).rel F) = coeff (t + Finsupp.single k j) G) ↔
      (∀ j ≤ (pp B k t).toNat, cl k G t j = cl k F t ((pp B k t).toNat - j)) := by
  have hpp := pp_nonneg B k t
  constructor
  · intro h j hj
    have := h j
    rw [coeff_relMut_class hB k B2 hB2 F ht j, if_pos (by omega)] at this
    exact this.symm
  · intro h j
    rw [coeff_relMut_class hB k B2 hB2 F ht j]
    split_ifs with hj
    · exact (h j (by omega)).symm
    · exact (hG j (by omega)).symm

/-- The four series of the uniqueness proof. -/
noncomputable def sX (hB : IsSkew B) (k : Fin n) : PS n := logG B (As hB k).val
noncomputable def sXt (hB : IsSkew B) (k : Fin n) : PS n := logG B (Ab hB k).val

/-- `ρ⁺` and `ρ⁻`. -/
noncomputable def Rp (hB : IsSkew B) (k : Fin n) : RelData n := relMut hB k (mutate k B) rfl
noncomputable def Rm (hB : IsSkew B) (k : Fin n) : RelData n :=
  relMut (mutate_isSkew (k := k) hB) k B (mutate_mutate k B).symm

lemma supp_sX (hB : IsSkew B) (k : Fin n) : ∀ a, a ≠ 0 → coeff a (sX hB k) ≠ 0 → (a k : ℤ) ≤ pp B k a :=
  fun a ha h => (logG_As_supp hB k a ha h).2

lemma supp_sXt (hB : IsSkew B) (k : Fin n) : ∀ a, a ≠ 0 → coeff a (sXt hB k) ≠ 0 → (a k : ℤ) ≤ pm B k a :=
  fun a ha h => (logG_Ab_supp hB k a ha h).2

/-- **The class identity**: on the class `t + ℕ e_k`, `ρ⁺(log A_s) = log Y` iff `ρ⁻(log Y') = log A`. -/
theorem class_equiv (hB : IsSkew B) (k : Fin n) {t : Fin n →₀ ℕ} (ht : t k = 0) :
    (∀ j, coeff (t + Finsupp.single k j) ((Rp hB k).rel (sX hB k)) =
        coeff (t + Finsupp.single k j) (sXt (mutate_isSkew (k := k) hB) k)) ↔
      (∀ j, coeff (t + Finsupp.single k j) ((Rm hB k).rel (sX (mutate_isSkew (k := k) hB) k)) =
        coeff (t + Finsupp.single k j) (sXt hB k)) := by
  have hB' := mutate_isSkew (k := k) hB
  have hpp := pp_nonneg B k t
  have hpm := pm_nonneg B k t
  have hα := om_eb_eq hB k t
  -- supports along the class
  have sP : ∀ j, (pm B k t).toNat < j → cl k (sXt hB k) t j = 0 :=
    cl_zero_of k (supp_sXt hB k) ht (pm_add_single k t)
  have sXs : ∀ j, (pp B k t).toNat < j → cl k (sX hB k) t j = 0 :=
    cl_zero_of k (supp_sX hB k) ht (pp_add_single k t)
  have sQ : ∀ j, (pp B k t).toNat < j → cl k (sXt hB' k) t j = 0 :=
    cl_zero_of k (q := pp B k) (fun a ha h => by rw [← pm_mutate]; exact supp_sXt hB' k a ha h) ht
      (pp_add_single k t)
  have sYt : ∀ j, (pm B k t).toNat < j → cl k (sX hB' k) t j = 0 :=
    cl_zero_of k (q := pm B k) (fun a ha h => by rw [← pp_mutate]; exact supp_sX hB' k a ha h) ht
      (pm_add_single k t)
  rw [Rp, rel_class_iff hB k _ rfl _ _ ht sQ, Rm, rel_class_iff hB' k _ _ _ _ ht (by rw [pp_mutate]; exact sP),
    pp_mutate]
  refine class_core _ _ _ _ _ _ sP sYt sXs sQ ?_
  rcases le_or_gt 0 (om B (eb k) t) with h0 | h0
  · refine Or.inl ⟨(om B (eb k) t).toNat, by omega, ?_, ?_⟩
    · rw [sX, logG_As]; exact cl_PsiK hB k _ ht (by omega)
    · rw [sXt, logG_Ab]; exact cl_PsiK_inv hB' k _ ht (by rw [om_mutate_eb]; omega)
  · refine Or.inr ⟨(-om B (eb k) t).toNat, by omega, ?_, ?_⟩
    · rw [sXt, logG_Ab]; exact cl_PsiK_inv hB k _ ht (by omega)
    · rw [sX, logG_As]; exact cl_PsiK hB' k _ ht (by rw [om_mutate_eb]; omega)

/-! ### Top-level coefficients through `ThetaD` -/

/-- The part of a series below level `L`. -/
noncomputable def lowL (k : Fin n) (L : ℕ) (F : PS n) : PS n := restr {b | lev k b < L} F

open Classical in
lemma coeff_lowL (k : Fin n) (L : ℕ) (F : PS n) (b : Fin n →₀ ℕ) :
    coeff b (lowL k L F) = if lev k b < L then coeff b F else 0 := by
  rw [lowL, coeff_restr]; by_cases hl : lev k b < L <;> simp [hl]

lemma lowL_coeff0 (k : Fin n) (L : ℕ) {F : PS n} (h0 : coeff 0 F = 0) : coeff 0 (lowL k L F) = 0 := by
  rw [coeff_lowL]; split_ifs <;> simp [h0]

lemma lowL_supp (k : Fin n) (L : ℕ) {T : Set (Fin n →₀ ℕ)} {F : PS n} (hF : SuppIn T F) :
    SuppIn T (lowL k L F) := fun b hb hc => by
  rw [coeff_lowL] at hc; split_ifs at hc
  · exact hF b hb hc
  · exact absurd rfl hc

/-- For `x ∈ G B T` (`lev ≥ 1` on `T`), a coefficient of `log x` at level `L` is the difference of the
diagonal ψ-data of `x` and of `exp` of the part of `log x` below level `L`. -/
theorem logG_top (hB : IsSkew B) (k : Fin n) {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T)
    (hT0 : (0 : Fin n →₀ ℕ) ∉ T) (hT1 : ∀ a ∈ T, 1 ≤ lev k a) {x : (OpFam n)ˣ} (hx : x ∈ G B T hT) {L : ℕ}
    (hL : 1 ≤ L) {a : Fin n →₀ ℕ} (ha : lev k a = L) :
    coeff a (logG B x.val) = coeff a (ThetaD B T hT x) -
      coeff a (ThetaD B T hT (expU hB hT (lowL_coeff0 k L (log_exists hB hT hx).1)
        (lowL_supp k L (log_exists hB hT hx).2.1))) := by
  obtain ⟨hX0, hXs, hXe⟩ := log_exists hB hT hx
  set X := logG B x.val with hXdef
  set h := lowL k L X with hhdef
  have h0 : coeff 0 h = 0 := lowL_coeff0 k L hX0
  have hhS : SuppIn T h := lowL_supp k L hXs
  set δ := X - h with hδdef
  have cδ : ∀ b, coeff b δ = if lev k b < L then 0 else coeff b X := fun b => by
    rw [hδdef, map_sub, hhdef, coeff_lowL]; split_ifs <;> simp
  have δ0 : coeff 0 δ = 0 := by rw [cδ]; split_ifs <;> simp [hX0]
  have hδ : SuppIn T δ := fun b hb hc => by
    rw [cδ] at hc; split_ifs at hc
    · exact absurd rfl hc
    · exact hXs b hb hc
  have hhδ : h + δ = X := by rw [hδdef]; abel
  have hx0 : coeff 0 (h + δ) = 0 := by rw [hhδ]; exact hX0
  have hxs : SuppIn T (h + δ) := by rw [hhδ]; exact hXs
  have hδd : DegGe (lev k) L δ := fun b hb => by
    rw [cδ] at hb; split_ifs at hb with hl
    · exact absurd rfl hb
    · omega
  obtain ⟨hc, hkap⟩ := kap_expU_inv_mul hT hB hT1 h0 hhS δ0 hδ hx0 hxs hL hδd
  have hxe : expU hB hT hx0 hxs = x := Units.ext (by
    rw [expU_val]; simp only [hhδ]; exact hXe)
  have hg := expU_mem hB hT h0 hhS
  have hp := thetaD_perturb hT hT0 hB hT1 hL hg hc a ha.le
  rw [mul_inv_cancel_left, hkap, hxe, coeff_hpart, if_pos ha] at hp
  rw [hp, cδ, if_neg (by omega)]
  ring

/-! ### Level, `α`, cones under `τ` -/

lemma pp_congr {a a' : Fin n →₀ ℕ} (h : ∀ i, i ≠ k → a i = a' i) : pp B k a = pp B k a' := by
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · simp
  · rw [h i hi]

lemma pm_congr {a a' : Fin n →₀ ℕ} (h : ∀ i, i ≠ k → a i = a' i) : pm B k a = pm B k a' := by
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · simp
  · rw [h i hi]

lemma lev_congr {a a' : Fin n →₀ ℕ} (h : ∀ i, i ≠ k → a i = a' i) : lev k a = lev k a' := by
  rw [lev_apply, lev_apply]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · simp
  · rw [h i hi]

lemma mem_sk_iff {a : Fin n →₀ ℕ} : a ∈ Sk k ↔ 1 ≤ lev k a := by
  refine ⟨one_le_lev, fun h => ⟨fun h0 => ?_, fun hp => ?_⟩⟩
  · rw [h0, map_zero] at h; omega
  · have := (lev_eq_zero_iff k).2 hp; omega

section relMutProps

variable (hB : IsSkew B) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B)

lemma relMut_lev {b : Fin n →₀ ℕ} (hb : b ∈ cMut B k) : lev k ((relMut hB k B2 hB2).tau b) = lev k b :=
  lev_congr k fun i hi => relMut_tau_ne hB k B2 hB2 hb hi

lemma relMut_om {b : Fin n →₀ ℕ} (hb : b ∈ cMut B k) :
    om B (eb k) ((relMut hB k B2 hB2).tau b) = om B (eb k) b := by
  rw [om_eb_eq hB, om_eb_eq hB, pp_congr k (fun i hi => relMut_tau_ne hB k B2 hB2 hb hi),
    pm_congr k (fun i hi => relMut_tau_ne hB k B2 hB2 hb hi)]

lemma pre_coneP_sub_sk : (relMut hB k B2 hB2).pre (coneP B k) ⊆ Sk k := fun a ha => by
  rw [mem_sk_iff, ← relMut_lev hB k B2 hB2 ha.1]; exact one_le_lev ha.2.2.1

lemma coneM_sub_pre : coneM B2 k ⊆ (relMut hB k B2 hB2).pre (coneP B k) := fun a ha => by
  subst hB2
  have haC : a ∈ cMut B k := by have := ha.2; rw [pm_mutate] at this; exact this
  refine ⟨haC, ha.1.1, ?_, ?_⟩
  · rw [mem_sk_iff, relMut_lev hB k _ rfl haC]; exact one_le_lev ha.1
  · rw [relMut_tau_k hB k _ rfl haC, pp_congr k (fun i hi => relMut_tau_ne hB k _ rfl haC hi)]
    simp

lemma rel_lowL {F G : PS n} {L : ℕ}
    (hlow : ∀ b, lev k b < L → coeff b ((relMut hB k B2 hB2).rel F) = coeff b G) :
    (relMut hB k B2 hB2).rel (lowL k L F) = lowL k L G := by
  ext b
  rw [RelData.coeff_rel, coeff_lowL]
  by_cases hbC : b ∈ cMut B k
  · rw [relMut_C, if_pos hbC, coeff_lowL, relMut_lev hB k B2 hB2 hbC]
    split_ifs with hl
    · rw [← hlow b hl, RelData.coeff_rel, relMut_C, if_pos hbC]
    · rfl
  · rw [relMut_C, if_neg hbC, coeff_lowL]
    split_ifs with hl
    · rw [← hlow b hl, RelData.coeff_rel, relMut_C, if_neg hbC]
    · rfl

lemma relMut_tau_ray {b : Fin n →₀ ℕ} (hb : b ∈ cMut B k) (hα : om B (eb k) b ≤ 0) {i : Fin n}
    (hi : b = Finsupp.single i (b i) ∧ b i ≠ 0) : (relMut hB k B2 hB2).tau b = b := by
  by_cases hik : i = k
  · subst hik
    have h1 : (b i : ℤ) ≤ pp B i b := hb
    rw [hi.1, pp_single_k] at h1
    simp at h1; exact absurd h1 hi.2
  · have hbk : b k = 0 := by rw [hi.1]; simp [Finsupp.single_apply, hik]
    have hpp : pp B k b = 0 := by
      have hα' : om B (eb k) b = B k i * b i := by
        rw [om_eb, Finset.sum_eq_single i]
        · intro j _ hj; rw [hi.1]; simp [Finsupp.single_apply, Ne.symm hj]
        · simp
      have hBki : B k i ≤ 0 := by
        rw [hα'] at hα
        have : (0 : ℤ) < b i := by have := hi.2; omega
        nlinarith
      rw [hi.1, pp]
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hik, pos, hBki]
      · simp [Finsupp.single_apply, Ne.symm hj]
    ext j
    by_cases hj : j = k
    · subst hj
      have := relMut_tau_k hB j B2 hB2 hb
      rw [hpp, hbk] at this; simp at this; rw [this, hbk]
    · exact relMut_tau_ne hB k B2 hB2 hb hj

lemma coeff_csdTheta_eq_zero_of {b : Fin n →₀ ℕ} (h : ∀ i, ¬ (b = Finsupp.single i (b i) ∧ b i ≠ 0)) :
    coeff b (csdTheta n) = 0 := by
  rw [csdTheta, map_sum]
  exact sum_eq_zero fun i _ => by rw [coeff_dilogH, if_neg (h i)]

lemma csd_class {b : Fin n →₀ ℕ} (hb : b ∈ cMut B k) (hα : om B (eb k) b ≤ 0) :
    coeff b (csdTheta n) = coeff ((relMut hB k B2 hB2).tau b) (csdTheta n) := by
  set R := relMut hB k B2 hB2
  by_cases he : R.tau b = b
  · rw [he]
  have h1 : ∀ i, ¬ (b = Finsupp.single i (b i) ∧ b i ≠ 0) := fun i hi =>
    he (relMut_tau_ray hB k B2 hB2 hb hα hi)
  have h2 : ∀ i, ¬ (R.tau b = Finsupp.single i (R.tau b i) ∧ R.tau b i ≠ 0) := fun i hi => by
    have hτC : R.tau b ∈ cMut B k := R.tau_mem hb
    have := relMut_tau_ray hB k B2 hB2 hτC (by rw [relMut_om hB k B2 hB2 hb]; exact hα) hi
    rw [R.tau_tau hb] at this
    exact he this.symm
  rw [coeff_csdTheta_eq_zero_of h1, coeff_csdTheta_eq_zero_of h2]

end relMutProps

/-! ### The level step through `ρ⁺` on classes with `α ≤ 0` -/

theorem mstep (hB : IsSkew B) (k : Fin n) {L : ℕ} (hL : 1 ≤ L)
    (hlow : ∀ b, lev k b < L →
      coeff b ((Rp hB k).rel (sX hB k)) = coeff b (sXt (mutate_isSkew (k := k) hB) k))
    {b : Fin n →₀ ℕ} (hb : lev k b = L) (hα : om B (eb k) b ≤ 0) :
    coeff b ((Rp hB k).rel (sX hB k)) = coeff b (sXt (mutate_isSkew (k := k) hB) k) := by
  have hB' := mutate_isSkew (k := k) hB
  have hb0 : b ≠ 0 := ne_zero_of_lev k hb hL
  by_cases hbC : b ∉ cMut B k
  · rw [Rp, RelData.coeff_rel_of_not_mem _ _ hbC]
    symm; by_contra hne
    have := supp_sXt hB' k b hb0 hne
    rw [pm_mutate] at this; exact hbC this
  push_neg at hbC
  set R := Rp hB k with hRdef
  have hRC : R.C = cMut B k := rfl
  have hbC' : b ∈ R.C := hbC
  rw [RelData.coeff_rel_of_mem _ _ hbC']
  have hTC : coneP B k ⊆ R.C := fun a ha => ha.2
  have hx : As hB k ∈ G B (coneP B k) (AddClosed.coneP B k) := As_mem_coneP hB k
  have hT1 : ∀ a ∈ coneP B k, 1 ≤ lev k a := fun a ha => one_le_lev ha.1
  have hτL : lev k (R.tau b) = L := by rw [hRdef, Rp, relMut_lev hB k _ rfl hbC, hb]
  have e1 := logG_top hB k (AddClosed.coneP B k) zero_not_mem_coneP hT1 hx hL hτL
  have hy : Ab hB' k ∈ G (mutate k B) (R.pre (coneP B k)) (R.addClosed_pre (AddClosed.coneP B k)) :=
    G_mono _ _ (coneM_sub_pre hB k _ rfl) (Ab_mem_coneM hB' k)
  have hpreSk : R.pre (coneP B k) ⊆ Sk k := pre_coneP_sub_sk hB k _ rfl
  have hT1' : ∀ a ∈ R.pre (coneP B k), 1 ≤ lev k a := fun a ha => one_le_lev (hpreSk ha)
  have e2 := logG_top hB' k (R.addClosed_pre (AddClosed.coneP B k)) (R.zero_not_mem_pre _) hT1' hy hL hb
  set z := expU hB (AddClosed.coneP B k) (lowL_coeff0 k L (log_exists hB (AddClosed.coneP B k) hx).1)
    (lowL_supp k L (log_exists hB (AddClosed.coneP B k) hx).2.1) with hzdef
  have hz : z ∈ G B (coneP B k) (AddClosed.coneP B k) := expU_mem hB _ _ _
  have hρz : R.rho hB hB' (AddClosed.coneP B k) hz =
      expU hB' (R.addClosed_pre (AddClosed.coneP B k))
        (lowL_coeff0 k L (log_exists hB' (R.addClosed_pre (AddClosed.coneP B k)) hy).1)
        (lowL_supp k L (log_exists hB' (R.addClosed_pre (AddClosed.coneP B k)) hy).2.1) := by
    apply Units.ext
    show expG (mutate k B) ((relMut hB k (mutate k B) rfl).rel
        (logG B (expG B (lowL k L (logG B (As hB k).val))))) =
      expG (mutate k B) (lowL k L (logG (mutate k B) (Ab hB' k).val))
    rw [logG_expG hB (AddClosed.coneP B k) (lowL_coeff0 k L (log_exists hB (AddClosed.coneP B k) hx).1)
        (lowL_supp k L (log_exists hB (AddClosed.coneP B k) hx).2.1)]
    exact congrArg (expG (mutate k B)) (rel_lowL hB k _ rfl (F := logG B (As hB k).val)
      (G := logG (mutate k B) (Ab hB' k).val) hlow)
  have e3 : coeff b (ThetaD (mutate k B) (R.pre (coneP B k)) (R.addClosed_pre (AddClosed.coneP B k))
      (R.rho hB hB' (AddClosed.coneP B k) hz)) = coeff (R.tau b) (ThetaD B (coneP B k) (AddClosed.coneP B k) z) :=
    R.ThetaD_rho hB hB' (AddClosed.coneP B k) hTC zero_not_mem_coneP hz hbC'
  rw [hρz] at e3
  have hbSk : b ∈ Sk k := (mem_sk_iff k).2 (by omega)
  have hτSk : R.tau b ∈ Sk k := (mem_sk_iff k).2 (by omega)
  have e4 : coeff b (ThetaD (mutate k B) (R.pre (coneP B k)) (R.addClosed_pre (AddClosed.coneP B k))
      (Ab hB' k)) = coeff b (csdTheta n) := by
    rw [ThetaD_mono (AddClosed.sk k) (zero_not_mem_sk k) hB' (R.addClosed_pre (AddClosed.coneP B k))
      (R.zero_not_mem_pre _) hpreSk hy,
      ThetaD_Ab hB' k hbSk (by rw [om_mutate_eb]; omega), csd_thetaD]
  have e5 : coeff (R.tau b) (ThetaD B (coneP B k) (AddClosed.coneP B k) (As hB k)) =
      coeff (R.tau b) (csdTheta n) := by
    rw [ThetaD_mono (AddClosed.sk k) (zero_not_mem_sk k) hB (AddClosed.coneP B k) zero_not_mem_coneP
      coneP_sub_sk hx, ThetaD_As hB k hτSk (by rw [hRdef, Rp, relMut_om hB k _ rfl hbC]; exact hα),
      csd_thetaD]
  rw [sX, e1, sXt, e2, e3, e4, e5, csd_class hB k _ rfl hbC hα]
  rfl

theorem mstep' (hB : IsSkew B) (k : Fin n) (B2 : Mat n) (hB2 : B2 = mutate k B) (hB2s : IsSkew B2) {L : ℕ}
    (hL : 1 ≤ L)
    (hlow : ∀ b, lev k b < L → coeff b ((relMut hB k B2 hB2).rel (sX hB k)) = coeff b (sXt hB2s k))
    {b : Fin n →₀ ℕ} (hb : lev k b = L) (hα : om B (eb k) b ≤ 0) :
    coeff b ((relMut hB k B2 hB2).rel (sX hB k)) = coeff b (sXt hB2s k) := by
  subst hB2; exact mstep hB k hL hlow hb hα

lemma coeff_logG_lev0 (hB : IsSkew B) (k : Fin n) {x : (OpFam n)ˣ} (hx : x ∈ G B (Sk k) (AddClosed.sk k))
    {a : Fin n →₀ ℕ} (ha : lev k a = 0) : coeff a (logG B x.val) = 0 := by
  obtain ⟨h0, hs, -⟩ := log_exists hB (AddClosed.sk k) hx
  by_cases ha0 : a = 0
  · rw [ha0]; exact h0
  by_contra hne
  have := one_le_lev (hs a ha0 hne); omega

lemma class_decomp (k : Fin n) (b : Fin n →₀ ℕ) :
    b - Finsupp.single k (b k) + Finsupp.single k (b k) = b := by
  ext i; by_cases hi : i = k
  · subst hi; simp [Finsupp.tsub_apply]
  · simp [Finsupp.tsub_apply, Finsupp.single_apply, Ne.symm hi]

lemma class_base_k (k : Fin n) (b : Fin n →₀ ℕ) : (b - Finsupp.single k (b k)) k = 0 := by
  simp [Finsupp.tsub_apply]

lemma lev_add_single (k : Fin n) (t : Fin n →₀ ℕ) (j : ℕ) : lev k (t + Finsupp.single k j) = lev k t := by
  rw [map_add]
  have : lev k (Finsupp.single k j) = 0 := by rw [lev_apply]; simp [Finsupp.single_apply]
  omega

/-- **C5**, levelwise. -/
theorem mi_unique_lt (hB : IsSkew B) (k : Fin n) : ∀ L, ∀ b, lev k b < L →
    coeff b ((Rp hB k).rel (sX hB k)) = coeff b (sXt (mutate_isSkew (k := k) hB) k) := by
  have hB' := mutate_isSkew (k := k) hB
  intro L
  induction L with
  | zero => intro b hb; omega
  | succ L ih =>
    intro b hb
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hlt | hL
    · exact ih b hlt
    rcases Nat.eq_zero_or_pos L with h0 | hL1
    · subst h0
      rw [sXt, coeff_logG_lev0 hB' k (Ab_mem hB' k) hL]
      by_cases hbC : b ∈ cMut B k
      · rw [Rp, RelData.coeff_rel_of_mem _ _ hbC]
        exact coeff_logG_lev0 hB k (As_mem hB k) (by rw [relMut_lev hB k _ rfl hbC, hL])
      · exact RelData.coeff_rel_of_not_mem _ _ hbC
    have hlowm : ∀ a, lev k a < L →
        coeff a ((Rm hB k).rel (sX hB' k)) = coeff a (sXt hB k) := by
      intro a ha
      have hcls := (class_equiv hB k (class_base_k k a)).1 (fun j => ih _ (by
        rw [lev_add_single, lev_sub_single]; omega))
      have := hcls (a k)
      rwa [class_decomp] at this
    rcases le_or_gt (om B (eb k) b) 0 with hα | hα
    · exact mstep hB k hL1 ih hL hα
    · have hcls := (class_equiv hB k (class_base_k k b)).2 (fun j =>
        mstep' hB' k B (mutate_mutate k B).symm hB hL1 hlowm
          (by rw [lev_add_single, lev_sub_single, hL])
          (by rw [om_mutate_eb, om_add_single hB, om_sub_single hB]; omega))
      have := hcls (b k)
      rwa [class_decomp] at this

/-- **C5 (U)**: `ρ⁺(log A_s) = log Y`. -/
theorem mi_unique (hB : IsSkew B) (k : Fin n) :
    (Rp hB k).rel (sX hB k) = sXt (mutate_isSkew (k := k) hB) k :=
  MvPowerSeries.ext fun b => mi_unique_lt hB k _ b (Nat.lt_succ_self _)

/-- **C5 (U)** for the units: `ρ⁺(A_s) = Y`, i.e. `ρ⁺(g_s Ψ⁻¹) = Ψ'⁻¹ g_{s'}`. -/
theorem rho_As (hB : IsSkew B) (k : Fin n) :
    (Rp hB k).rho hB (mutate_isSkew (k := k) hB) (AddClosed.coneP B k) (As_mem_coneP hB k) =
      Ab (mutate_isSkew (k := k) hB) k := by
  apply Units.ext
  rw [RelData.rho_val]
  show expG (mutate k B) ((Rp hB k).rel (sX hB k)) = _
  rw [mi_unique]
  exact (log_exists (mutate_isSkew hB) (AddClosed.sk k) (Ab_mem (mutate_isSkew hB) k)).2.2

end QuiverMutation.SignCoh

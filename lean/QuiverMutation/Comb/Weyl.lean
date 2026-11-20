import QuiverMutation.Kac
import QuiverMutation.Spectral
import QuiverMutation.Sizes

/-!
# The inversion sets of `Φ⁻¹` and `Φ` (axiom-removal milestone M-A1)

Blueprint `docs/axiom-removal/BLUEPRINT.md`, §3.1 step (γ). Let `B` be skew-symmetric and upper
labelled, `U = companion B`, so that `cartan B = U + Uᵀ` (`cartan_eq_companion_add`). Then
* `Φ = coxeter B = s_0 s_1 ⋯ s_{n-1}` (matrix product; `s_{n-1}` acts first on a vector) and
  `U Φ = -Uᵀ` (`companion_mul_coxeter`);
* `Φ⁻¹ = coxPow (companion_isUnitri B) (-1) = s_{n-1} ⋯ s_0` (`coxPow_neg_one_eq`);
* `[P_i] = projClass B i = U^{-T} e_i` and `[I_i] = injClass B i = U⁻¹ e_i`, both `≥ 0`.

Main results:
* `reflMat_simple_nonneg`: `s_i` maps the positive real roots other than `e_i` to positive roots
  (a restatement of `reflSimple_nonneg_of_ne`, which rests on Kac's sign lemma, `Kac.lean`);
* `eq_of_word_not_nonneg` / `eq_inv_of_word_neg`: if `s_{i_1} ⋯ s_{i_r}` makes a positive real root
  `β` non-positive, then `β = s_{i_r} ⋯ s_{i_{j+1}} e_{i_j}` for some `j`;
* `prefix_refl_simple`: `s_0 ⋯ s_{m-1} e_m = [I_m]`;
* `coxeter_mulVec_projClass`: `Φ [P_i] = -[I_i]`, and `coxPow_neg_one_mulVec_injClass`:
  `Φ⁻¹ [I_i] = -[P_i]`;
* **(γ)** `coxeter_inv_nonpos_iff`: for a positive real root `β`, `Φ⁻¹ β ≤ 0` iff `β = [I_i]`;
* the mirror statements `suffix_refl_simple` (`s_{n-1} ⋯ s_{m+1} e_m = [P_m]`) and
  `coxeter_nonpos_iff` (`Φ β ≤ 0` iff `β = [P_i]`).

The two "prefix/suffix" identities hold for any upper unitriangular `V` and the reflections of
`V + Vᵀ` (`prefix_aux`, `suffix_aux`): the partial products `s_k ⋯ s_{m-1} e_m` are the truncations
of `V⁻¹ e_m` to the coordinates `≥ k`, and the partial products `s_{k-1} ⋯ s_{m+1} e_m` are the
truncations of `V^{-T} e_m` to the coordinates `< k`.

Dichotomies in the form used by Theorem F1 (∗): `coxeter_inv_nonneg_or_eq_injClass` and
`coxeter_nonneg_or_eq_projClass`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- `[I_i] = U₀⁻¹ e_i` with `U₀ = companion B`: the dimension vector of the injective at `i`. -/
def injClass (B : Mat n) (i : Fin n) : Vec n := companionInv B *ᵥ simple i

/-! ### The classes `[P_i]` and `[I_i]` -/

section Classes

lemma mulVec_simple_apply (M : Mat n) (i j : Fin n) : (M *ᵥ simple i) j = M j i := by
  simp [simple]

variable (B : Mat n)

lemma injClass_apply (i j : Fin n) : injClass B i j = companionInv B j i :=
  mulVec_simple_apply _ _ _

lemma projClass_apply (i j : Fin n) : projClass B i j = companionInv B i j := by
  rw [projClass, mulVec_simple_apply, transpose_apply]

/-- `U₀ [I_i] = e_i`. -/
lemma companion_mulVec_injClass (i : Fin n) : companion B *ᵥ injClass B i = simple i := by
  rw [injClass, mulVec_mulVec, mul_eq_one_comm.1 (companionInv_mul B), one_mulVec]

lemma injClass_self (i : Fin n) : injClass B i i = 1 := by
  rw [injClass_apply, companionInv_diag]

lemma injClass_of_lt {i j : Fin n} (h : i < j) : injClass B i j = 0 := by
  rw [injClass_apply, companionInv_lower B h]

lemma projClass_self (i : Fin n) : projClass B i i = 1 := by
  rw [projClass_apply, companionInv_diag]

lemma projClass_of_lt {i j : Fin n} (h : j < i) : projClass B i j = 0 := by
  rw [projClass_apply, companionInv_lower B h]

variable {B}

lemma injClass_nonneg (hup : UpperLabelled B) (i : Fin n) : Nonneg (injClass B i) :=
  fun j => by rw [injClass_apply]; exact companionInv_nonneg hup j i

lemma projClass_nonneg (hup : UpperLabelled B) (i : Fin n) : Nonneg (projClass B i) :=
  fun j => by rw [projClass_apply]; exact companionInv_nonneg hup i j

/-- At a source `k` (no arrow ends at `k`), column `k` of `U₀` is `e_k`, so `[I_k] = e_k`. -/
lemma injClass_eq_simple_of_source (hup : UpperLabelled B) {k : Fin n} (hk : ∀ i, B i k ≤ 0) :
    injClass B k = simple k := by
  have hcol : companion B *ᵥ simple k = simple k := by
    ext i
    rw [mulVec_simple_apply]
    simp only [companion, simple, Pi.single_apply]
    rcases lt_trichotomy i k with h | rfl | h
    · rw [if_neg (ne_of_lt h), if_pos h, if_neg (ne_of_lt h), le_antisymm (hk i) (hup i k h),
        neg_zero]
    · simp
    · rw [if_neg (ne_of_gt h), if_neg (not_lt_of_gt h), if_neg (ne_of_gt h)]
  calc injClass B k = companionInv B *ᵥ (companion B *ᵥ simple k) := by rw [injClass, hcol]
    _ = simple k := by rw [mulVec_mulVec, companionInv_mul, one_mulVec]

/-- At a sink `k` (no arrow starts at `k`), row `k` of `U₀` is `e_kᵀ`, so `[P_k] = e_k`. -/
lemma projClass_eq_simple_of_sink (hup : UpperLabelled B) {k : Fin n} (hk : ∀ j, B k j ≤ 0) :
    projClass B k = simple k := by
  have hrow : (companion B)ᵀ *ᵥ simple k = simple k := by
    ext j
    rw [mulVec_simple_apply, transpose_apply]
    simp only [companion, simple, Pi.single_apply]
    rcases lt_trichotomy k j with h | rfl | h
    · rw [if_neg (ne_of_lt h), if_pos h, if_neg (ne_of_gt h), le_antisymm (hk j) (hup k j h),
        neg_zero]
    · simp
    · rw [if_neg (ne_of_gt h), if_neg (not_lt_of_gt h), if_neg (ne_of_lt h)]
  calc projClass B k = (companionInv B)ᵀ *ᵥ ((companion B)ᵀ *ᵥ simple k) := by
        rw [projClass, hrow]
    _ = simple k := by
        rw [mulVec_mulVec, ← transpose_mul, mul_eq_one_comm.1 (companionInv_mul B),
          transpose_one, one_mulVec]

end Classes

/-! ### Words in the simple reflections -/

section Words

/-- Words in the simple reflections send real roots to real roots. -/
lemma isRealRoot_wordProd {S : Mat n} (w : List (Fin n)) {β : Vec n} (hβ : IsRealRoot S β) :
    IsRealRoot S ((w.map fun i => reflMat S (simple i)).prod *ᵥ β) := by
  induction w with
  | nil => simpa using hβ
  | cons a w ih => rw [List.map_cons, List.prod_cons, ← mulVec_mulVec]; exact ih.reflect a

variable {B : Mat n} (hskew : IsSkew B)
include hskew

/-- `s_i` maps the positive real roots other than `e_i` to positive real roots. -/
theorem reflMat_simple_nonneg {i : Fin n} {β : Vec n} (hβ : IsRealRoot (cartan B) β)
    (h0 : Nonneg β) (hne : β ≠ simple i) : Nonneg (reflMat (cartan B) (simple i) *ᵥ β) :=
  reflSimple_nonneg_of_ne hskew hβ h0 hne

/-- **Inversion vectors of a word.** If `s_{i_1} ⋯ s_{i_r}` (the word `w = [i_1, …, i_r]`) maps
the positive real root `β` to a vector that is not `≥ 0`, then `w = l₁ ++ i :: l₂` and `β` is the
product of the reflections of `l₂.reverse` applied to `e_i`: if `i = i_j`, then
`β = s_{i_r} ⋯ s_{i_{j+1}} e_{i_j}`. -/
theorem eq_of_word_not_nonneg (w : List (Fin n)) {β : Vec n} (hβ : IsRealRoot (cartan B) β)
    (h0 : Nonneg β) (hneg : ¬ Nonneg ((w.map fun i => reflMat (cartan B) (simple i)).prod *ᵥ β)) :
    ∃ (l₁ : List (Fin n)) (i : Fin n) (l₂ : List (Fin n)), w = l₁ ++ i :: l₂ ∧
      β = (l₂.reverse.map fun i => reflMat (cartan B) (simple i)).prod *ᵥ simple i := by
  induction w using List.reverseRecOn generalizing β with
  | nil => exact absurd (by simpa using h0) hneg
  | append_singleton w a ih =>
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ← mulVec_mulVec] at hneg
    by_cases ha : β = simple a
    · exact ⟨w, a, [], rfl, by simp [ha]⟩
    · obtain ⟨l₁, i, l₂, hw, hβ'⟩ :=
        ih (hβ.reflect a) (reflMat_simple_nonneg hskew hβ h0 ha) hneg
      refine ⟨l₁, i, l₂ ++ [a], by rw [hw]; simp, ?_⟩
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
        List.prod_cons, ← mulVec_mulVec, ← hβ',
        reflSimple_reflSimple (isCartanLike_cartan hskew)]

/-- A real root that is `≤ 0` is not `≥ 0`. -/
lemma not_nonneg_of_nonpos {v : Vec n} (hv : IsRealRoot (cartan B) v) (h : Nonpos v) :
    ¬ Nonneg v :=
  fun h' => (realRoot_nonneg_xor hskew hv).2 ⟨h', h⟩

/-- The blueprint form of `eq_of_word_not_nonneg`: if `s_{w_0} ⋯ s_{w_{r-1}} β ≤ 0` for a
positive real root `β`, then `β = s_{w_{r-1}} ⋯ s_{w_{j+1}} e_{w_j}` for some `j`. -/
theorem eq_inv_of_word_neg (w : List (Fin n)) {β : Vec n} (hβ : IsRealRoot (cartan B) β)
    (h0 : Nonneg β) (hneg : Nonpos ((w.map fun i => reflMat (cartan B) (simple i)).prod *ᵥ β)) :
    ∃ j : Fin w.length, β =
      ((w.drop (j + 1)).reverse.map fun i => reflMat (cartan B) (simple i)).prod *ᵥ
        simple (w.get j) := by
  obtain ⟨l₁, i, l₂, rfl, hβ'⟩ := eq_of_word_not_nonneg hskew w hβ h0
    (not_nonneg_of_nonpos hskew (isRealRoot_wordProd w hβ) hneg)
  refine ⟨⟨l₁.length, by simp⟩, ?_⟩
  have hd : (l₁ ++ i :: l₂).drop (l₁.length + 1) = l₂ := by
    rw [show l₁ ++ i :: l₂ = (l₁ ++ [i]) ++ l₂ by simp]
    exact List.drop_left' (by simp)
  simpa [hd] using hβ'

end Words

/-! ### The prefix and suffix identities for an upper unitriangular matrix -/

section Unitri

variable {V : Mat n} (hV : IsUnitri V)
include hV

/-- `s_k ⋯ s_{m-1} e_m` (reflections of `V + Vᵀ`) is the truncation of `v = V⁻¹ e_m` to the
coordinates `≥ k`. -/
lemma prefix_aux (m : Fin n) {v : Vec n} (hv : V *ᵥ v = simple m)
    (hgt : ∀ l : Fin n, m < l → v l = 0) (hm : v m = 1) :
    ∀ d k, m.val - k = d → k ≤ m.val →
      ((((List.finRange n).take m).drop k).map fun a => reflMat (V + Vᵀ) (simple a)).prod *ᵥ
        simple m = fun l => if k ≤ l.val then v l else 0
  | 0, k, hd, hk => by
    have hkm : k = m.val := by omega
    subst hkm
    rw [List.drop_eq_nil_of_le (by simp), List.map_nil, List.prod_nil, one_mulVec]
    ext l
    simp only [simple, Pi.single_apply]
    rcases lt_trichotomy l m with h | rfl | h
    · rw [if_neg (ne_of_lt h), if_neg (by rw [Fin.lt_def] at h; omega)]
    · simp [hm]
    · rw [if_neg (ne_of_gt h), if_pos (by rw [Fin.lt_def] at h; omega), hgt l h]
  | d + 1, k, hd, hk => by
    have hkm : k < m.val := by omega
    obtain ⟨kk, hkk⟩ : ∃ kk : Fin n, kk.val = k := ⟨⟨k, by omega⟩, rfl⟩
    have hlen : k < ((List.finRange n).take m).length := by simp; omega
    have hget : ((List.finRange n).take m)[k]'hlen = kk := by
      rw [List.getElem_take]; exact Fin.ext (by simp [hkk])
    rw [List.drop_eq_getElem_cons hlen, hget, List.map_cons, List.prod_cons, ← mulVec_mulVec,
      prefix_aux m hv hgt hm d (k + 1) (by omega) (by omega), reflMat_mulVec, bil_simple_left]
    set t : Vec n := fun l => if k + 1 ≤ l.val then v l else 0
    -- `((V + Vᵀ) t)_k = -v_k`
    have hterm : ∀ l, (V + Vᵀ) kk l * t l = V kk l * v l - if l = kk then v kk else 0 := by
      intro l
      simp only [t, add_apply, transpose_apply]
      rcases lt_trichotomy l kk with h | h | h
      · have h' := Fin.lt_def.1 h
        rw [hV.lower kk l h, if_neg (show ¬ (k + 1 ≤ l.val) by omega), if_neg (ne_of_lt h)]
        ring
      · rw [h, if_neg (show ¬ (k + 1 ≤ kk.val) by omega), if_pos rfl, hV.diag]; ring
      · have h' := Fin.lt_def.1 h
        rw [hV.lower l kk h, if_pos (show k + 1 ≤ l.val by omega), if_neg (ne_of_gt h)]
        ring
    have hrow : ∑ l, V kk l * v l = 0 := by
      have := congrFun hv kk
      simp only [mulVec, dotProduct] at this
      rw [this]
      have hne : kk ≠ m := fun h => by rw [Fin.ext_iff] at h; omega
      simp [simple, hne]
    have hSt : ((V + Vᵀ) *ᵥ t) kk = -v kk := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_sub_distrib, hrow,
        Finset.sum_ite_eq']
      simp
    rw [hSt]
    ext l
    simp only [t, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, simple, Pi.single_apply]
    rcases lt_trichotomy l kk with h | h | h
    · have h' := Fin.lt_def.1 h
      rw [if_neg (show ¬ (k + 1 ≤ l.val) by omega), if_neg (show ¬ (k ≤ l.val) by omega),
        if_neg (ne_of_lt h)]
      ring
    · rw [h, if_neg (show ¬ (k + 1 ≤ kk.val) by omega), if_pos (show k ≤ kk.val by omega),
        if_pos rfl]
      ring
    · have h' := Fin.lt_def.1 h
      rw [if_pos (show k + 1 ≤ l.val by omega), if_pos (show k ≤ l.val by omega),
        if_neg (ne_of_gt h)]
      ring

/-- `s_{k-1} ⋯ s_{m+1} e_m` (reflections of `V + Vᵀ`) is the truncation of `v = V^{-T} e_m` to the
coordinates `< k`. -/
lemma suffix_aux (m : Fin n) {v : Vec n} (hv : Vᵀ *ᵥ v = simple m)
    (hlt : ∀ l : Fin n, l < m → v l = 0) (hm : v m = 1) :
    ∀ d k, k = m.val + 1 + d → k ≤ n →
      ((((List.finRange n).take k).drop (m + 1)).reverse.map fun a =>
          reflMat (V + Vᵀ) (simple a)).prod *ᵥ simple m = fun l => if l.val < k then v l else 0
  | 0, k, hd, hk => by
    subst hd
    rw [List.drop_eq_nil_of_le (by simp), List.reverse_nil, List.map_nil, List.prod_nil,
      one_mulVec]
    ext l
    simp only [simple, Pi.single_apply]
    rcases lt_trichotomy l m with h | rfl | h
    · rw [if_neg (ne_of_lt h), if_pos (by rw [Fin.lt_def] at h; omega), hlt l h]
    · simp [hm]
    · rw [if_neg (ne_of_gt h), if_neg (by rw [Fin.lt_def] at h; omega)]
  | d + 1, k, hd, hk => by
    subst hd
    obtain ⟨kk, hkk⟩ : ∃ kk : Fin n, kk.val = m.val + 1 + d := ⟨⟨_, by omega⟩, rfl⟩
    have hget : (List.finRange n)[m.val + 1 + d]'(by simp; omega) = kk :=
      Fin.ext (by simp [hkk])
    have htake : (List.finRange n).take (m.val + 1 + d + 1) =
        (List.finRange n).take (m.val + 1 + d) ++ [kk] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), hget]
      rfl
    have hdrop : ((List.finRange n).take (m.val + 1 + d) ++ [kk]).drop (m + 1) =
        ((List.finRange n).take (m.val + 1 + d)).drop (m + 1) ++ [kk] :=
      List.drop_append_of_le_length (by simp only [List.length_take, List.length_finRange]; omega)
    rw [show m.val + 1 + (d + 1) = m.val + 1 + d + 1 by omega, htake, hdrop, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons,
      ← mulVec_mulVec, suffix_aux m hv hlt hm d _ rfl (by omega), reflMat_mulVec,
      bil_simple_left]
    set t : Vec n := fun l => if l.val < m.val + 1 + d then v l else 0
    have hterm : ∀ l, (V + Vᵀ) kk l * t l = V l kk * v l - if l = kk then v kk else 0 := by
      intro l
      simp only [t, add_apply, transpose_apply]
      rcases lt_trichotomy l kk with h | h | h
      · have h' := Fin.lt_def.1 h
        rw [hV.lower kk l h, if_pos (show l.val < m.val + 1 + d by omega), if_neg (ne_of_lt h)]
        ring
      · rw [h, if_neg (show ¬ (kk.val < m.val + 1 + d) by omega), if_pos rfl, hV.diag]; ring
      · have h' := Fin.lt_def.1 h
        rw [hV.lower l kk h, if_neg (show ¬ (l.val < m.val + 1 + d) by omega),
          if_neg (ne_of_gt h)]
        ring
    have hcol : ∑ l, V l kk * v l = 0 := by
      have := congrFun hv kk
      simp only [mulVec, dotProduct, transpose_apply] at this
      rw [this]
      have hne : kk ≠ m := fun h => by rw [Fin.ext_iff] at h; omega
      simp [simple, hne]
    have hSt : ((V + Vᵀ) *ᵥ t) kk = -v kk := by
      simp only [mulVec, dotProduct]
      rw [Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_sub_distrib, hcol,
        Finset.sum_ite_eq']
      simp
    rw [hSt]
    ext l
    simp only [t, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, simple, Pi.single_apply]
    rcases lt_trichotomy l kk with h | h | h
    · have h' := Fin.lt_def.1 h
      rw [if_pos (show l.val < m.val + 1 + d by omega),
        if_pos (show l.val < m.val + 1 + d + 1 by omega), if_neg (ne_of_lt h)]
      ring
    · rw [h, if_neg (show ¬ (kk.val < m.val + 1 + d) by omega),
        if_pos (show kk.val < m.val + 1 + d + 1 by omega), if_pos rfl]
      ring
    · have h' := Fin.lt_def.1 h
      rw [if_neg (show ¬ (l.val < m.val + 1 + d) by omega),
        if_neg (show ¬ (l.val < m.val + 1 + d + 1) by omega), if_neg (ne_of_gt h)]
      ring

end Unitri

/-! ### The Coxeter element on `[P_i]` and `[I_i]`, and the inversion sets -/

section Coxeter

variable {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
include hskew hup

/-- **Prefix identity**: `s_0 ⋯ s_{m-1} e_m = [I_m]`. -/
theorem prefix_refl_simple (m : Fin n) :
    (((List.finRange n).take m).map fun a => reflMat (cartan B) (simple a)).prod *ᵥ simple m =
      injClass B m := by
  rw [cartan_eq_companion_add hskew hup]
  have := prefix_aux (companion_isUnitri B) m (companion_mulVec_injClass B m)
    (fun l hl => injClass_of_lt B hl) (injClass_self B m) m.val 0 (by omega) (by omega)
  simpa using this

/-- **Suffix identity**: `s_{n-1} ⋯ s_{m+1} e_m = [P_m]`. -/
theorem suffix_refl_simple (m : Fin n) :
    (((List.finRange n).drop (m + 1)).reverse.map fun a =>
        reflMat (cartan B) (simple a)).prod *ᵥ simple m = projClass B m := by
  rw [cartan_eq_companion_add hskew hup]
  have := suffix_aux (companion_isUnitri B) m (companion_transpose_mulVec_projClass B m)
    (fun l hl => projClass_of_lt B hl) (projClass_self B m) (n - m.val - 1) n (by omega) le_rfl
  rw [List.take_of_length_le (by simp)] at this
  rw [this]
  ext l
  simp

/-- `[I_i]` is a real root. -/
theorem injClass_isRealRoot (i : Fin n) : IsRealRoot (cartan B) (injClass B i) := by
  rw [← prefix_refl_simple hskew hup i]
  exact isRealRoot_wordProd _ (.simple i)

/-- `Φ⁻¹ = s_{n-1} ⋯ s_0`. -/
lemma coxPow_neg_one_eq :
    coxPow (companion_isUnitri B) (-1) =
      ((List.finRange n).reverse.map fun a => reflMat (cartan B) (simple a)).prod := by
  rw [cartan_eq_companion_add hskew hup, List.map_reverse]
  simp only [coxPow, _root_.zpow_neg_one]
  rfl

/-- `Φ = c_{U₀}^1`. -/
lemma coxeter_eq_coxPow_one : coxeter B = coxPow (companion_isUnitri B) 1 := by
  rw [coxeter, cartan_eq_companion_add hskew hup]
  simp [coxPow, coxUnit]

lemma coxPow_neg_one_mul_coxeter : coxPow (companion_isUnitri B) (-1) * coxeter B = 1 := by
  rw [coxeter_eq_coxPow_one hskew hup]; exact (coxPow_inv _ 1).1

lemma coxeter_mul_coxPow_neg_one : coxeter B * coxPow (companion_isUnitri B) (-1) = 1 := by
  rw [coxeter_eq_coxPow_one hskew hup]; exact (coxPow_inv _ 1).2

/-- `Φ [P_i] = -[I_i]`: `Φ = -U₀⁻¹U₀ᵀ` and `U₀ᵀ [P_i] = e_i`. -/
theorem coxeter_mulVec_projClass (i : Fin n) : coxeter B *ᵥ projClass B i = -injClass B i := by
  have hΦ : coxeter B = -(companionInv B * (companion B)ᵀ) := by
    calc coxeter B = companionInv B * companion B * coxeter B := by
          rw [companionInv_mul, Matrix.one_mul]
      _ = -(companionInv B * (companion B)ᵀ) := by
          rw [Matrix.mul_assoc, companion_mul_coxeter hskew hup, Matrix.mul_neg]
  rw [hΦ, neg_mulVec, ← mulVec_mulVec, companion_transpose_mulVec_projClass, injClass]

/-- `Φ⁻¹ [I_i] = -[P_i]`. -/
theorem coxPow_neg_one_mulVec_injClass (i : Fin n) :
    coxPow (companion_isUnitri B) (-1) *ᵥ injClass B i = -projClass B i := by
  rw [← neg_neg (injClass B i), ← coxeter_mulVec_projClass hskew hup, mulVec_neg, mulVec_mulVec,
    coxPow_neg_one_mul_coxeter hskew hup, one_mulVec]

/-- **(γ), the inversion set of `Φ⁻¹`.** A positive real root `β` has `Φ⁻¹ β ≤ 0` iff `β` is an
injective class `[I_i] = U₀⁻¹ e_i`. -/
theorem coxeter_inv_nonpos_iff {β : Vec n} (hβ : IsRealRoot (cartan B) β) (h0 : Nonneg β) :
    Nonpos (coxPow (companion_isUnitri B) (-1) *ᵥ β) ↔ ∃ i, β = injClass B i := by
  constructor
  · intro h
    rw [coxPow_neg_one_eq hskew hup] at h
    obtain ⟨l₁, i, l₂, hw, rfl⟩ := eq_of_word_not_nonneg hskew _ hβ h0
      (not_nonneg_of_nonpos hskew (isRealRoot_wordProd _ hβ) h)
    refine ⟨i, ?_⟩
    have hw' : List.finRange n = l₂.reverse ++ i :: l₁.reverse := by
      rw [← List.reverse_reverse (List.finRange n), hw]; simp
    have hlt : l₂.length < (List.finRange n).length := by rw [hw']; simp
    have hi : i.val = l₂.length := by
      have h2 := List.getElem_of_eq hw' hlt
      rw [List.getElem_finRange] at h2
      simp [List.getElem_append_right] at h2
      rw [← h2]
    have htake : (List.finRange n).take i.val = l₂.reverse := by
      rw [hi, hw']; exact List.take_left' (by simp)
    rw [← htake]
    exact prefix_refl_simple hskew hup i
  · rintro ⟨i, rfl⟩
    rw [coxPow_neg_one_mulVec_injClass hskew hup]
    intro j
    simpa using projClass_nonneg hup i j

/-- **Mirror of (γ), the inversion set of `Φ`.** A positive real root `β` has `Φ β ≤ 0` iff `β` is
a projective class `[P_i] = U₀^{-T} e_i`. -/
theorem coxeter_nonpos_iff {β : Vec n} (hβ : IsRealRoot (cartan B) β) (h0 : Nonneg β) :
    Nonpos (coxeter B *ᵥ β) ↔ ∃ i, β = projClass B i := by
  constructor
  · intro h
    obtain ⟨l₁, i, l₂, hw, rfl⟩ := eq_of_word_not_nonneg hskew (List.finRange n) hβ h0
      (not_nonneg_of_nonpos hskew (isRealRoot_wordProd _ hβ) h)
    refine ⟨i, ?_⟩
    have hlt : l₁.length < (List.finRange n).length := by rw [hw]; simp
    have hi : i.val = l₁.length := by
      have h2 := List.getElem_of_eq hw hlt
      rw [List.getElem_finRange] at h2
      simp [List.getElem_append_right] at h2
      rw [← h2]
    have hdrop : (List.finRange n).drop (i.val + 1) = l₂ := by
      rw [hi, hw, show l₁ ++ i :: l₂ = (l₁ ++ [i]) ++ l₂ by simp]
      exact List.drop_left' (by simp)
    rw [← hdrop]
    exact suffix_refl_simple hskew hup i
  · rintro ⟨i, rfl⟩
    rw [coxeter_mulVec_projClass hskew hup]
    intro j
    simpa using injClass_nonneg hup i j

/-- (γ) as a dichotomy: for a positive real root `β`, either `Φ⁻¹ β ≥ 0` or `β = [I_i]`. -/
theorem coxeter_inv_nonneg_or_eq_injClass {β : Vec n} (hβ : IsRealRoot (cartan B) β)
    (h0 : Nonneg β) :
    Nonneg (coxPow (companion_isUnitri B) (-1) *ᵥ β) ∨ ∃ i, β = injClass B i := by
  have hr : IsRealRoot (cartan B) (coxPow (companion_isUnitri B) (-1) *ᵥ β) := by
    rw [coxPow_neg_one_eq hskew hup]; exact isRealRoot_wordProd _ hβ
  rcases realRoot_nonneg_or_nonpos B hskew hr with h | h
  · exact Or.inl h
  · exact Or.inr ((coxeter_inv_nonpos_iff hskew hup hβ h0).1 h)

/-- Mirror dichotomy: for a positive real root `β`, either `Φ β ≥ 0` or `β = [P_i]`. -/
theorem coxeter_nonneg_or_eq_projClass {β : Vec n} (hβ : IsRealRoot (cartan B) β)
    (h0 : Nonneg β) : Nonneg (coxeter B *ᵥ β) ∨ ∃ i, β = projClass B i := by
  rcases realRoot_nonneg_or_nonpos B hskew (isRealRoot_wordProd (List.finRange n) hβ) with h | h
  · exact Or.inl h
  · exact Or.inr ((coxeter_nonpos_iff hskew hup hβ h0).1 h)

end Coxeter

end QuiverMutation

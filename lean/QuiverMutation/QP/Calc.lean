import QuiverMutation.QP.Canonical

/-!
# Cyclic calculus (DWZ I, Lemmas 3.8, 3.9, Prop. 3.7)

* `cder_single_cyc`: the path formula `∂_a (a₁ ⋯ a_d) = Σ_{a_p = a} a_{p+1} ⋯ a_d a₁ ⋯ a_{p-1}` (DWZ (3.1)).
* `boxD a u g` = `Δ_a(u) □ g` (DWZ (3.4), (3.5)), defined directly (no completed tensor product).
* `cder_mul` (**DWZ Lemma 3.8**, cyclic Leibniz rule), `cder_hom` (**DWZ Lemma 3.9**, cyclic chain rule),
  `jac_map` (**DWZ Prop. 3.7**).
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k]

namespace Path

variable {Q : Quiv V}

lemma cons_eq_comp (a : Q.Arr) (q : Path Q) (h : Q.tl a = q.hd) : q.cons a h = (ofArr a).comp q h := rfl

lemma take_one_cons (a : Q.Arr) (q : Path Q) (h : Q.tl a = q.hd) : (q.cons a h).take 1 = ofArr a :=
  take_one_eq_ofArr_iff.mpr ⟨q.w, rfl⟩

lemma drop_one_cons (a : Q.Arr) (q : Path Q) (h : Q.tl a = q.hd) : (q.cons a h).drop 1 = q := by
  rw [cons_eq_comp]; exact drop_comp (ofArr a) q h

lemma eq_cons_of_take_drop {p q : Path Q} {a : Q.Arr} (h1 : p.take 1 = ofArr a) (h2 : p.drop 1 = q) :
    ∃ h : Q.tl a = q.hd, p = q.cons a h := by
  obtain ⟨h', hc⟩ := comp_ofArr_drop h1
  subst h2
  exact ⟨h', hc.symm⟩

/-- For cyclic paths of the same length `L`, `rot^r C = c ↔ rot^{(L-r) % L} c = C` for `r < L`. -/
lemma iterate_eq_iff {C c : Path Q} (hC : C.IsCyc) (hc : c.IsCyc) (hl : C.len = c.len) {r : ℕ} (hr : r < C.len) :
    rot^[r] C = c ↔ rot^[(C.len - r) % C.len] c = C := by
  have hL := hC.2
  constructor
  · rintro rfl
    rw [← Function.iterate_add_apply]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hr.le, iterate_len hC]
  · intro h
    rw [← h, ← Function.iterate_add_apply]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel' hr.le, hl, iterate_len hc]

lemma count_iterate_symm {C c : Path Q} (hC : C.IsCyc) (hc : c.IsCyc) (hl : C.len = c.len) :
    (∑ r ∈ range C.len, if rot^[r] C = c then (1 : k) else 0) =
      ∑ r ∈ range C.len, if rot^[r] c = C then (1 : k) else 0 := by
  have hL := hC.2
  refine Finset.sum_nbij' (fun r => (C.len - r) % C.len) (fun r => (C.len - r) % C.len) ?_ ?_ ?_ ?_ ?_
  · intro r _; simp only [mem_range]; exact Nat.mod_lt _ hL
  · intro r _; simp only [mem_range]; exact Nat.mod_lt _ hL
  · intro r hr
    simp only [mem_range] at hr
    show (C.len - (C.len - r) % C.len) % C.len = r
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [Nat.mod_eq_of_lt (by omega : C.len - r < C.len), Nat.sub_sub_self hr.le, Nat.mod_eq_of_lt hr]
  · intro r hr
    simp only [mem_range] at hr
    show (C.len - (C.len - r) % C.len) % C.len = r
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rw [Nat.mod_eq_of_lt (by omega : C.len - r < C.len), Nat.sub_sub_self hr.le, Nat.mod_eq_of_lt hr]
  · intro r hr
    simp only [mem_range] at hr
    simp only [iterate_eq_iff hC hc hl hr]

lemma take_comp_le (p q : Path Q) (h : p.tl = q.hd) {i : ℕ} (hi : i ≤ p.len) : (p.comp q h).take i = p.take i := by
  have h1 := take_take (p.comp q h) hi
  rw [take_comp] at h1
  exact h1.symm

lemma drop_comp_le (p q : Path Q) (h : p.tl = q.hd) {i : ℕ} (hi : i ≤ p.len) :
    (p.comp q h).drop i = (p.drop i).comp q (by simp [h]) := by
  refine Path.ext ?_ rfl ?_
  · show (p.comp q h).mid i = p.mid i
    have := congrArg Path.tl (take_comp_le p q h hi)
    simpa using this
  · simp only [drop_w, comp_w]; exact List.drop_append_of_le_length hi

lemma drop_comp_add (p q : Path Q) (h : p.tl = q.hd) (j : ℕ) : (p.comp q h).drop (p.len + j) = q.drop j := by
  rw [← drop_drop (p.comp q h) (Nat.le_add_right p.len j), Nat.add_sub_cancel_left, drop_comp]

lemma take_comp_add (p q : Path Q) (h : p.tl = q.hd) (j : ℕ) :
    (p.comp q h).take (p.len + j) = p.comp (q.take j) (by simp [h]) := by
  refine Path.ext rfl ?_ ?_
  · show (p.comp q h).mid (p.len + j) = q.mid j
    have := congrArg Path.hd (drop_comp_add p q h j)
    simpa using this
  · simp [take_w, comp_w, List.take_append, len]

/-- Paths are determined by their word and their tail. -/
lemma eq_of_w_tl {p q : Path Q} (hw : p.w = q.w) (ht : p.tl = q.tl) : p = q := by
  obtain ⟨i, j, w, hv⟩ := p
  obtain ⟨i', j', w', hv'⟩ := q
  simp only at hw ht
  subst hw; subst ht
  have : i = i' := by
    cases w with
    | nil => exact hv.trans hv'.symm
    | cons a w => exact hv.1.symm.trans hv'.1
  subst this; rfl

lemma take_one_comp (p q : Path Q) (h : p.tl = q.hd) (hp : 1 ≤ p.len) : (p.comp q h).take 1 = p.take 1 :=
  take_comp_le p q h hp


end Path

namespace CPA

variable {Q Q' : Quiv V}

/-- **The path formula for cyclic derivatives** (DWZ (3.1)): for a cyclic path `c`,
`∂_a c = Σ_{i < len c, (rot^i c)₁ = a} (rot^i c) with its first arrow removed`. -/
theorem cder_single_cyc (a : Q.Arr) {c : Path Q} (hc : c.IsCyc) :
    cder a (single c : CPA Q k) = ∑ i ∈ range c.len,
      if (rot^[i] c).take 1 = Path.ofArr a then single ((rot^[i] c).drop 1) else 0 := by
  ext q
  rw [coeff_cder, coeff_sum]
  simp only [coeff_single, apply_ite (fun f : CPA Q k => f.coeff q), coeff_zero]
  have hterm : ∀ i, ((if (rot^[i] c).take 1 = Path.ofArr a then (if q = (rot^[i] c).drop 1 then (1 : k) else 0)
      else 0) = if (∃ h : Q.tl a = q.hd, rot^[i] c = q.cons a h) then 1 else 0) := by
    intro i
    by_cases h1 : (rot^[i] c).take 1 = Path.ofArr a
    · rw [if_pos h1]
      by_cases h2 : q = (rot^[i] c).drop 1
      · rw [if_pos h2, if_pos (Path.eq_cons_of_take_drop h1 h2.symm)]
      · rw [if_neg h2, if_neg]
        rintro ⟨h, hh⟩
        apply h2; rw [hh, Path.drop_one_cons]
    · rw [if_neg h1, if_neg]
      rintro ⟨h, hh⟩
      apply h1; rw [hh, Path.take_one_cons]
  simp only [hterm]
  split_ifs with h
  · set C := q.cons a h.1
    have hC : C.IsCyc := isCyc_cons h.2
    have e2 : ∀ i, (∃ h' : Q.tl a = q.hd, rot^[i] c = q.cons a h') ↔ rot^[i] c = C :=
      fun i => ⟨fun ⟨_, hh⟩ => hh, fun hh => ⟨h.1, hh⟩⟩
    simp only [e2]
    by_cases hl : C.len = c.len
    · have hlq : q.len + 1 = c.len := by rw [← hl]; simp [C]
      rw [hlq, ← hl]
      exact Path.count_iterate_symm hC hc hl
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro i _; rw [if_neg]; intro hh; apply hl; rw [← hh, len_iterate]
      · intro i _; rw [if_neg]; intro hh; apply hl; rw [← hh, len_iterate]
  · symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    rintro ⟨h', hh⟩
    apply h
    refine ⟨h', ?_⟩
    have := (hc.iterate i).1
    rw [hh] at this
    simpa [Path.cons] using this.symm

/-- Cyclic derivatives vanish on non-cyclic paths. -/
lemma cder_single_not_cyc (a : Q.Arr) {c : Path Q} (hc : ¬ c.IsCyc) : cder a (single c : CPA Q k) = 0 := by
  ext q
  rw [coeff_cder, coeff_zero]
  split_ifs with h
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [coeff_single, if_neg]
    intro hh; apply hc; rw [← hh]; exact (isCyc_cons h.2).iterate r
  · rfl


/-! ### Extension of path families -/

/-- The continuous linear extension of a path-indexed family `T` with `T p ∈ 𝔪^{len p - c}`. -/
noncomputable def extLin (T : Path Q → CPA Q' k) (c : ℕ) : CPA Q k →ₗ[k] CPA Q' k where
  toFun f := ⟨fun q => ∑ p ∈ Path.pathsLT (q.len + c + 1), f.coeff p * (T p).coeff q⟩
  map_add' f g := by ext q; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a f := by ext q; simp [Finset.mul_sum, mul_assoc]

lemma extLin_coeff (T : Path Q → CPA Q' k) (c : ℕ) (f : CPA Q k) (q : Path Q') :
    (extLin T c f).coeff q = ∑ p ∈ Path.pathsLT (q.len + c + 1), f.coeff p * (T p).coeff q := rfl

lemma extLin_single {T : Path Q → CPA Q' k} {c : ℕ} (hT : ∀ p, T p ∈ (M (p.len - c) : Submodule k (CPA Q' k)))
    (p : Path Q) : extLin T c (single p) = T p := by
  ext q
  rw [extLin_coeff]
  simp only [coeff_single, ite_mul, one_mul, zero_mul]
  by_cases hp : p.len < q.len + c + 1
  · rw [Finset.sum_eq_single p]
    · simp
    · intro b _ hb; rw [if_neg hb]
    · intro h; exfalso; exact h (by simpa using hp)
  · rw [Finset.sum_eq_zero, hT p q (by omega)]
    intro b hb; rw [if_neg]; rintro rfl; simp at hb; omega

lemma extLin_mem {T : Path Q → CPA Q' k} {c n : ℕ} {f : CPA Q k}
    (hf : f ∈ (M (n + c) : Submodule k (CPA Q k))) : extLin T c f ∈ (M n : Submodule k (CPA Q' k)) := by
  intro q hq
  rw [extLin_coeff]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Path.mem_pathsLT] at hp
  rw [hf p (by omega), zero_mul]

lemma cont_extLin (T : Path Q → CPA Q' k) (c : ℕ) : Cont (extLin T c) :=
  fun N => ⟨N + c, fun _ hf => extLin_mem hf⟩

lemma extLin_mem_of {T : Path Q → CPA Q' k} {c n : ℕ} (hT : ∀ p, T p ∈ (M n : Submodule k (CPA Q' k)))
    (f : CPA Q k) : extLin T c f ∈ (M n : Submodule k (CPA Q' k)) := by
  intro q hq
  rw [extLin_coeff]
  exact Finset.sum_eq_zero fun p _ => by rw [hT p q hq, mul_zero]

lemma smul_eq_mul_algebraMap' (c : k) (f : CPA Q k) : c • f = algebraMap k (CPA Q k) c * f :=
  (Algebra.smul_def c f)

/-! ### `Δ_a(u) □ g` -/

/-- `Σ_{k : p_k = a} p_{>k} g p_{<k}` for a path `p` (DWZ (3.4), (3.5)). -/
noncomputable def boxT (a : Q.Arr) (g : CPA Q k) (p : Path Q) : CPA Q k :=
  ∑ i ∈ range p.len, if (p.drop i).take 1 = Path.ofArr a then single (p.drop (i + 1)) * g * single (p.take i) else 0

lemma boxT_mem (a : Q.Arr) (g : CPA Q k) (p : Path Q) : boxT a g p ∈ (M (p.len - 1) : Submodule k (CPA Q k)) := by
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [mem_range] at hi
  split_ifs
  · have h1 := single_mem_M (k := k) (p.drop (i + 1))
    have h2 := single_mem_M (k := k) (p.take i)
    rw [Path.len_drop] at h1
    rw [Path.len_take, min_eq_left hi.le] at h2
    exact M_anti (by omega) (mul_mem_M (mul_mem_M_right g h1) h2)
  · exact Submodule.zero_mem _

lemma boxT_mem_of (a : Q.Arr) {n : ℕ} {g : CPA Q k} (hg : g ∈ (M n : Submodule k (CPA Q k))) (p : Path Q) :
    boxT a g p ∈ (M n : Submodule k (CPA Q k)) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  split_ifs
  · exact mul_mem_M_right _ (mul_mem_M_left _ hg)
  · exact Submodule.zero_mem _

lemma boxT_add (a : Q.Arr) (g g' : CPA Q k) (p : Path Q) : boxT a (g + g') p = boxT a g p + boxT a g' p := by
  simp only [boxT, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_add, add_mul]

lemma boxT_smul (a : Q.Arr) (c : k) (g : CPA Q k) (p : Path Q) : boxT a (c • g) p = c • boxT a g p := by
  simp only [boxT, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_smul_comm, smul_mul_assoc]

/-- `boxD a u g = Δ_a(u) □ g` (DWZ (3.4), (3.5)). -/
noncomputable def boxD (a : Q.Arr) (u g : CPA Q k) : CPA Q k := extLin (boxT a g) 1 u

/-- `boxD` as a linear map in the second argument. -/
noncomputable def boxDLin' (a : Q.Arr) (u : CPA Q k) : CPA Q k →ₗ[k] CPA Q k where
  toFun g := boxD a u g
  map_add' g g' := by ext q; simp [boxD, extLin_coeff, boxT_add, mul_add, Finset.sum_add_distrib]
  map_smul' c g := by
    ext q; simp only [boxD, extLin_coeff, boxT_smul, coeff_smul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma boxD_single (a : Q.Arr) (p : Path Q) (g : CPA Q k) : boxD a (single p) g = boxT a g p :=
  extLin_single (fun p => boxT_mem a g p) p

lemma boxD_mem_of (a : Q.Arr) (u : CPA Q k) {n : ℕ} {g : CPA Q k} (hg : g ∈ (M n : Submodule k (CPA Q k))) :
    boxD a u g ∈ (M n : Submodule k (CPA Q k)) := extLin_mem_of (boxT_mem_of a hg) u

lemma cont_boxD_left (a : Q.Arr) (g : CPA Q k) : Cont (extLin (boxT a g) 1 : CPA Q k →ₗ[k] CPA Q k) :=
  cont_extLin _ _

lemma cont_boxD_right (a : Q.Arr) (u : CPA Q k) : Cont (boxDLin' a u) :=
  fun N => ⟨N, fun _ hg => boxD_mem_of a u hg⟩

/-- `Δ_a(u) □ g` lies in the closed ideal generated by `g`. -/
lemma boxD_mem_cl (a : Q.Arr) (u g : CPA Q k) :
    boxD a u g ∈ cl (TwoSidedIdeal.span ({g} : Set (CPA Q k)) : Set (CPA Q k)) := by
  intro n
  refine ⟨boxD a (trunc (n + 1) u) g, ?_, ?_⟩
  · simp only [boxD, trunc, map_sum, map_smul]
    refine sum_mem fun p _ => ?_
    rw [← boxD, boxD_single]
    have : boxT a g p ∈ TwoSidedIdeal.span ({g} : Set (CPA Q k)) := by
      refine sum_mem fun i _ => ?_
      split_ifs
      · exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _
          (TwoSidedIdeal.subset_span rfl))
      · exact zero_mem _
    rw [smul_eq_mul_algebraMap']
    exact TwoSidedIdeal.mul_mem_left _ _ _ this
  · rw [boxD, boxD, ← map_sub]
    exact extLin_mem (sub_trunc_mem (n + 1) u)


/-! ### The cyclic Leibniz rule -/

lemma single_mul_single_eq_zero {p q : Path Q} (h : p.tl ≠ q.hd) : (single p * single q : CPA Q k) = 0 := by
  rw [single_mul_single, dif_neg h]

lemma single_mul_single_eq {p q : Path Q} (h : p.tl = q.hd) :
    (single p * single q : CPA Q k) = single (p.comp q h) := by
  rw [single_mul_single, dif_pos h]

lemma rot_comp_eq {p q : Path Q} (h : p.tl = q.hd) (hc : (p.comp q h).IsCyc) {i : ℕ} (hi : i ≤ p.len) :
    rot^[i] (p.comp q h) = ((p.drop i).comp q (by simp [h])).comp (p.take i)
      (by have := hc.1; simp at this ⊢; exact this.symm) := by
  rw [iterate_eq_comp hc (by simp [Path.len_comp]; omega)]
  congr 1
  · exact Path.drop_comp_le p q h hi
  · exact Path.take_comp_le p q h hi

lemma rot_comp_len {p q : Path Q} (h : p.tl = q.hd) (hc : (p.comp q h).IsCyc) :
    rot^[p.len] (p.comp q h) = q.comp p (by have := hc.1; simpa using this.symm) := by
  rw [iterate_eq_comp hc (by simp [Path.len_comp])]
  congr 1
  · exact Path.drop_comp p q h
  · exact Path.take_comp p q h

/-- The first half of the cyclic derivative of `pq`: positions inside `p`. -/
lemma cder_half {p q : Path Q} (h : p.tl = q.hd) (hc : (p.comp q h).IsCyc) (a : Q.Arr) :
    (∑ i ∈ range p.len, if (rot^[i] (p.comp q h)).take 1 = Path.ofArr a then
      (single ((rot^[i] (p.comp q h)).drop 1) : CPA Q k) else 0) = boxT a (single q) p := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hq : q.tl = (p.take i).hd := by have := hc.1; simp at this ⊢; exact this.symm
  rw [rot_comp_eq h hc hi.le]
  have h1 : 1 ≤ ((p.drop i).comp q (by simp [h])).len := by simp [Path.len_comp]; omega
  have h1' : 1 ≤ (p.drop i).len := by simp; omega
  rw [Path.take_one_comp _ _ _ h1, Path.take_one_comp _ _ _ h1']
  by_cases ha : (p.drop i).take 1 = Path.ofArr a
  · rw [if_pos ha, if_pos ha, single_mul_single_eq (by simp [h]), single_mul_single_eq (by simpa using hq)]
    congr 1
    refine Path.eq_of_w_tl ?_ ?_
    · have hi' : i < p.w.length := hi
      simp only [Path.drop_w, Path.comp_w, Path.take_w, List.drop_one, List.append_assoc]
      rw [List.tail_append_of_ne_nil (by simp; omega), List.tail_drop]
    · simp
  · rw [if_neg ha, if_neg ha]

lemma boxT_eq_zero_of {a : Q.Arr} {g : CPA Q k} {p : Path Q}
    (h : ∀ i, single (p.drop (i + 1)) * g * single (p.take i) = 0) : boxT a g p = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs
  · exact h i
  · rfl

/-- **Cyclic Leibniz rule on paths.** -/
lemma cder_single_mul_single (a : Q.Arr) (p q : Path Q) :
    cder a (single p * single q : CPA Q k) = boxT a (single q) p + boxT a (single p) q := by
  by_cases h : p.tl = q.hd
  · rw [single_mul_single_eq h]
    by_cases hc : (p.comp q h).IsCyc
    · rw [cder_single_cyc a hc, Path.len_comp, Finset.sum_range_add, cder_half h hc]
      congr 1
      have h' : q.tl = p.hd := by have := hc.1; simpa using this.symm
      have hc' : (q.comp p h').IsCyc := by
        rw [← rot_comp_len h hc]; exact hc.iterate _
      rw [← cder_half h' hc']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_comm, Function.iterate_add_apply, rot_comp_len h hc]
    · rw [cder_single_not_cyc a hc]
      by_cases h' : q.tl = p.hd
      · have h0 : p.len = 0 ∧ q.len = 0 := by
          by_contra h0
          apply hc
          refine ⟨by simpa using h'.symm, ?_⟩
          simp only [Path.len_comp]; omega
        simp [boxT, h0.1, h0.2]
      · have t1 : boxT a (single q) p = (0 : CPA Q k) := boxT_eq_zero_of fun i => by
          rw [single_mul_single_eq (by simpa using h), single_mul_single_eq_zero (by simpa using h')]
        have t2 : boxT a (single p) q = (0 : CPA Q k) := boxT_eq_zero_of fun j => by
          rw [single_mul_single_eq_zero (by simpa using h'), zero_mul]
        rw [t1, t2, add_zero]
  · have t1 : boxT a (single q) p = (0 : CPA Q k) := boxT_eq_zero_of fun i => by
      rw [single_mul_single_eq_zero (by simpa using h), zero_mul]
    have t2 : boxT a (single p) q = (0 : CPA Q k) := boxT_eq_zero_of fun j => by
      by_cases h' : q.tl = p.hd
      · rw [single_mul_single_eq (by simpa using h'), single_mul_single_eq_zero (by simpa using h)]
      · rw [single_mul_single_eq_zero (by simpa using h'), zero_mul]
    have t0 : cder a (0 : CPA Q k) = 0 := (cderLin a).map_zero
    rw [single_mul_single_eq_zero h, t0, t1, t2, add_zero]

/-- **DWZ Lemma 3.8 (cyclic Leibniz rule)**: `∂_a (f g) = Δ_a(f) □ g + Δ_a(g) □ f` (for all `f, g`; DWZ state it
for `f ∈ e_i 𝒜 e_j`, `g ∈ e_j 𝒜 e_i`, but both sides vanish otherwise). -/
theorem cder_mul (a : Q.Arr) (f g : CPA Q k) : cder a (f * g) = boxD a f g + boxD a g f := by
  have step1 : ∀ p : Path Q, ∀ g : CPA Q k, cder a (single p * g) = boxD a (single p) g + boxD a g (single p) := by
    intro p
    have := eq_of_cont (L₁ := cderLin a ∘ₗ LinearMap.mulLeft k (single p))
      (L₂ := boxDLin' a (single p) + extLin (boxT a (single p)) 1)
      ((cont_cder a).comp (cont_mulLeft _)) ((cont_boxD_right a _).add (cont_extLin _ _)) (fun q => by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply]
        show cder a (single p * single q) = boxD a (single p) (single q) + boxD a (single q) (single p)
        rw [boxD_single, boxD_single, cder_single_mul_single])
    intro g
    exact congrArg (fun L => L g) this
  have := eq_of_cont (L₁ := cderLin a ∘ₗ LinearMap.mulRight k g)
    (L₂ := extLin (boxT a g) 1 + boxDLin' a g)
    ((cont_cder a).comp (cont_mulRight _)) ((cont_extLin _ _).add (cont_boxD_right a _)) (fun p => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply, LinearMap.add_apply]
      exact step1 p g)
  exact congrArg (fun L => L f) this


/-! ### `Δ_a` of a product -/

lemma boxT_single_comp (a : Q.Arr) (p q r : Path Q) (h : p.tl = q.hd) :
    boxT a (single r : CPA Q k) (p.comp q h) =
      boxT a (single q * single r : CPA Q k) p + boxT a (single r * single p : CPA Q k) q := by
  rw [boxT, Path.len_comp, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have h1 : 1 ≤ (p.drop i).len := by simp; omega
    rw [Path.drop_comp_le p q h hi.le, Path.take_one_comp _ _ _ h1, Path.drop_comp_le p q h (by omega : i + 1 ≤ p.len),
      Path.take_comp_le p q h hi.le]
    split_ifs
    · rw [← single_mul_single_eq (by simp [h])]; noncomm_ring
    · rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Path.drop_comp_add, show p.len + j + 1 = p.len + (j + 1) by omega, Path.drop_comp_add, Path.take_comp_add]
    split_ifs
    · rw [← single_mul_single_eq (by simp [h])]; noncomm_ring
    · rfl

lemma boxT_single_mul_eq_zero (a : Q.Arr) (p q r : Path Q) (h : p.tl ≠ q.hd) :
    boxT a (single q * single r : CPA Q k) p + boxT a (single r * single p : CPA Q k) q = (0 : CPA Q k) := by
  have t1 : boxT a (single q * single r) p = (0 : CPA Q k) := boxT_eq_zero_of fun i => by
    rw [← mul_assoc, single_mul_single_eq_zero (by simpa using h), zero_mul, zero_mul]
  have t2 : boxT a (single r * single p) q = (0 : CPA Q k) := boxT_eq_zero_of fun j => by
    rw [mul_assoc, mul_assoc, single_mul_single_eq_zero (p := p) (q := q.take j) (by simpa using h), mul_zero,
      mul_zero]
  rw [t1, t2, add_zero]

/-- `Δ_a (y z) □ g = Δ_a(y) □ (z g) + Δ_a(z) □ (g y)` (from DWZ (3.4), (3.5)). -/
theorem boxD_mul (a : Q.Arr) (y z g : CPA Q k) : boxD a (y * z) g = boxD a y (z * g) + boxD a z (g * y) := by
  -- reduce `g` to paths
  have hg : ∀ y z : CPA Q k, (∀ r : Path Q, boxD a (y * z) (single r) = boxD a y (z * single r) +
      boxD a z (single r * y)) → ∀ g, boxD a (y * z) g = boxD a y (z * g) + boxD a z (g * y) := by
    intro y z hr g
    have := eq_of_cont (L₁ := boxDLin' a (y * z))
      (L₂ := boxDLin' a y ∘ₗ LinearMap.mulLeft k z + boxDLin' a z ∘ₗ LinearMap.mulRight k y)
      (cont_boxD_right a _) (((cont_boxD_right a _).comp (cont_mulLeft _)).add
        ((cont_boxD_right a _).comp (cont_mulRight _))) (fun r => hr r)
    exact congrArg (fun L => L g) this
  refine hg y z (fun r => ?_) g
  -- reduce `y` to paths
  have hy := eq_of_cont (L₁ := extLin (boxT a (single r)) 1 ∘ₗ LinearMap.mulRight k z)
    (L₂ := extLin (boxT a (z * single r)) 1 + boxDLin' a z ∘ₗ LinearMap.mulLeft k (single r))
    ((cont_extLin _ _).comp (cont_mulRight _)) ((cont_extLin _ _).add ((cont_boxD_right a _).comp (cont_mulLeft _)))
    (fun p => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply, LinearMap.add_apply,
        LinearMap.mulLeft_apply]
      show boxD a (single p * z) (single r) = boxD a (single p) (z * single r) + boxD a z (single r * single p)
      -- reduce `z` to paths
      have hz := eq_of_cont (L₁ := extLin (boxT a (single r)) 1 ∘ₗ LinearMap.mulLeft k (single p))
        (L₂ := boxDLin' a (single p) ∘ₗ LinearMap.mulRight k (single r) + extLin (boxT a (single r * single p)) 1)
        ((cont_extLin _ _).comp (cont_mulLeft _))
        (((cont_boxD_right a _).comp (cont_mulRight _)).add (cont_extLin _ _))
        (fun q => by
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, LinearMap.add_apply,
            LinearMap.mulRight_apply]
          show boxD a (single p * single q) (single r) =
            boxD a (single p) (single q * single r) + boxD a (single q) (single r * single p)
          rw [boxD_single, boxD_single]
          by_cases h : p.tl = q.hd
          · rw [single_mul_single_eq h, boxD_single, boxT_single_comp a p q r h]
          · rw [single_mul_single_eq_zero h, boxT_single_mul_eq_zero a p q r h]
            show extLin (boxT a (single r)) 1 0 = 0
            exact map_zero _)
      exact congrArg (fun L => L z) hz)
  exact congrArg (fun L => L y) hy


/-! ### The cyclic chain rule -/

lemma cont_zero' : Cont (0 : CPA Q k →ₗ[k] CPA Q' k) := fun N => ⟨0, fun _ _ => by simp⟩

lemma Cont.sum {ι : Type*} (s : Finset ι) (L : ι → CPA Q k →ₗ[k] CPA Q' k) (h : ∀ i ∈ s, Cont (L i)) :
    Cont (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cont_zero'
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

lemma ev_mul_single (i : V) (p : Path Q) : (ev i * single p : CPA Q k) = if p.hd = i then single p else 0 := by
  rw [ev, single_mul_single]
  by_cases h : p.hd = i
  · rw [dif_pos (show (Path.vtx i : Path Q).tl = p.hd from h.symm), if_pos h]
    congr 1
    exact Path.eq_of_w_tl (by simp [Path.vtx, Path.comp]) rfl
  · rw [dif_neg (show ¬ (Path.vtx i : Path Q).tl = p.hd from fun h' => h h'.symm), if_neg h]

lemma boxD_mul_ev_of_corner (a : Q.Arr) {i j : V} {u : CPA Q k} (hu : IsCorner i j u) (h : CPA Q k) :
    boxD a u (h * ev i) = boxD a u h := by
  ext q
  rw [boxD, boxD, extLin_coeff, extLin_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h0 : u.coeff p = 0
  · rw [h0, zero_mul, zero_mul]
  · congr 2
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs
    · rw [← mul_assoc (single _) h (ev i), mul_assoc (single _ * h) (ev i), ev_mul_single,
        if_pos (by simp [(hu p h0).1])]
    · rfl

end CPA

namespace SubstData

variable {Q Q' : Quiv V}

lemma pathImg_take_drop_one (x : SubstData Q Q' k) {w : Path Q} {c : Q.Arr} (hc : w.take 1 = Path.ofArr c) :
    x.pathImg w = x.x c * x.pathImg (w.drop 1) := by
  have := x.pathImg_mul (w.take 1) (w.drop 1)
  rw [dif_pos (show (w.take 1).tl = (w.drop 1).hd from rfl), Path.comp_take_drop] at this
  rw [← this, hc, pathImg_ofArr]

lemma isCorner_x (x : SubstData Q Q' k) (a : Q.Arr) : CPA.IsCorner (Q.hd a) (Q.tl a) (x.x a) := by
  rw [CPA.isCorner_iff, x.left, x.right]

/-- `Δ_{a'}` of the image of a path: `Δ(x a₁ ⋯ x a_d) □ g = Σ_i Δ(x a_i) □ (x(a_{>i}) g x(a_{<i}))`. -/
theorem boxD_pathImg (x : SubstData Q Q' k) (a' : Q'.Arr) : ∀ (n : ℕ) (w : Path Q), w.len = n → ∀ g : CPA Q' k,
    boxD a' (x.pathImg w) g = ∑ i ∈ range w.len, ∑ c : Q.Arr, if (w.drop i).take 1 = Path.ofArr c then
      boxD a' (x.x c) (x.pathImg (w.drop (i + 1)) * g * x.pathImg (w.take i)) else 0 := by
  intro n
  induction n with
  | zero =>
    intro w hw g
    rw [hw, Finset.range_zero, Finset.sum_empty, Path.len_eq_zero hw]
    simp only [pathImg, Path.vtx, List.map_nil, List.prod_nil, mul_one]
    rw [ev, boxD_single]
    rfl
  | succ n ih =>
    intro w hw g
    obtain ⟨c, hc⟩ := Path.eq_ofArr_of_len_one (show (w.take 1).len = 1 by rw [Path.len_take]; omega)
    have hw' : (w.drop 1).len = n := by rw [Path.len_drop]; omega
    rw [x.pathImg_take_drop_one hc, boxD_mul, ih (w.drop 1) hw' (g * x.x c), hw, Finset.sum_range_succ',
      add_comm]
    congr 1
    · rw [hw']
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun e _ => ?_
      have e1 : (w.drop 1).drop i = w.drop (i + 1) := by
        have := Path.drop_drop w (by omega : 1 ≤ i + 1); rwa [Nat.add_sub_cancel] at this
      have e2 : (w.drop 1).drop (i + 1) = w.drop (i + 1 + 1) := by
        have := Path.drop_drop w (by omega : 1 ≤ i + 1 + 1); rwa [Nat.add_sub_cancel] at this
      have e3 : x.pathImg (w.take (i + 1)) = x.x c * x.pathImg ((w.drop 1).take i) := by
        have h1 : (w.take (i + 1)).take 1 = Path.ofArr c := by
          rw [Path.take_take w (by omega : 1 ≤ i + 1)]; exact hc
        rw [x.pathImg_take_drop_one h1, Path.drop_take w (by omega : 1 ≤ i + 1)]
        congr 3
      rw [e1, e2, e3, mul_assoc, mul_assoc, mul_assoc]
    · rw [Finset.sum_eq_single c]
      · rw [Path.drop_zero, if_pos hc, Path.take_zero]
        rw [show x.pathImg (Path.vtx w.hd) = ev w.hd by simp [pathImg, Path.vtx]]
        have hhd : Q.hd c = w.hd := by have := congrArg Path.hd hc; simpa [Path.ofArr] using this.symm
        rw [← hhd, boxD_mul_ev_of_corner a' (x.isCorner_x c)]
      · intro e _ he
        rw [Path.drop_zero, if_neg]; intro h'; apply he
        exact Path.ofArr_injective (h'.symm.trans hc)
      · simp

end SubstData

namespace CPA

variable {Q Q' : Quiv V}

lemma cder_pathImg_not_cyc (x : SubstData Q Q' k) (a' : Q'.Arr) {p : Path Q} (hp : ¬ p.IsCyc) :
    cder a' (x.pathImg p) = 0 := by
  by_cases hl : p.len = 0
  · rw [Path.len_eq_zero hl]
    rw [show x.pathImg (Path.vtx p.hd) = single (Path.vtx p.hd) by simp [SubstData.pathImg, Path.vtx, ev]]
    exact cder_single_not_cyc a' (fun h => by simpa [Path.IsCyc] using h.2)
  · have hne : p.hd ≠ p.tl := fun h => hp ⟨h, by omega⟩
    ext q
    rw [coeff_cder, coeff_zero]
    split_ifs with h
    · refine Finset.sum_eq_zero fun r _ => ?_
      by_contra h0
      have := isCorner_pathImg x p _ h0
      have hc := (isCyc_cons (h := h.1) h.2).iterate r
      exact hne (this.1.symm.trans (hc.1.trans this.2))
    · rfl

/-- **DWZ Lemma 3.9 (cyclic chain rule)**: `∂_{a'} (φ S) = Σ_a Δ_{a'}(φ a) □ φ(∂_a S)`. -/
theorem cder_hom (x : SubstData Q Q' k) (a' : Q'.Arr) (S : CPA Q k) :
    cder a' (x.hom S) = ∑ a, boxD a' (x.x a) (x.hom (cder a S)) := by
  have := eq_of_cont (L₁ := cderLin a' ∘ₗ x.hom.toLinearMap)
    (L₂ := ∑ a, boxDLin' a' (x.x a) ∘ₗ x.hom.toLinearMap ∘ₗ cderLin a)
    ((cont_cder a').comp x.cont_hom)
    (Cont.sum _ _ fun a _ => (cont_boxD_right a' _).comp (x.cont_hom.comp (cont_cder a))) (fun p => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, LinearMap.coe_sum,
        Finset.sum_apply]
      show cder a' (x.hom (single p)) = ∑ a, boxD a' (x.x a) (x.hom (cder a (single p)))
      rw [x.hom_single]
      by_cases hp : p.IsCyc
      · obtain ⟨c, hc⟩ := Path.eq_ofArr_of_len_one (show (p.take 1).len = 1 by rw [Path.len_take]; have := hp.2; omega)
        rw [x.pathImg_take_drop_one hc, cder_mul,
          SubstData.boxD_pathImg x a' _ (p.drop 1) rfl]
        simp only [cder_single_cyc _ hp, map_sum, apply_ite x.hom, map_zero, hom_single]
        have hb : ∀ (u : CPA Q' k) (s : Finset ℕ) (F : ℕ → CPA Q' k),
            boxD a' u (∑ i ∈ s, F i) = ∑ i ∈ s, boxD a' u (F i) := fun u s F => map_sum (boxDLin' a' u) F s
        have hb0 : ∀ (u : CPA Q' k) (P : Prop) [Decidable P] (F : CPA Q' k),
            boxD a' u (if P then F else 0) = if P then boxD a' u F else 0 := by
          intro u P _ F; split_ifs
          · rfl
          · exact (boxDLin' a' u).map_zero
        simp only [hb, hb0]
        conv_rhs => rw [Finset.sum_comm]
        have hL : 1 ≤ p.len := hp.2
        have hlen : p.len = (p.len - 1) + 1 := by omega
        rw [hlen, Finset.sum_range_succ', Path.len_drop, add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi
          have hrot : rot^[i + 1] p = (p.drop (i + 1)).comp (p.take (i + 1)) (by simp [hp.1]) :=
            iterate_eq_comp hp (by omega)
          have h1 : 1 ≤ (p.drop (i + 1)).len := by rw [Path.len_drop]; omega
          have e1 : (p.drop 1).drop i = p.drop (i + 1) := by
            have := Path.drop_drop p (by omega : 1 ≤ i + 1); rwa [Nat.add_sub_cancel] at this
          have e2 : (p.drop 1).drop (i + 1) = p.drop (i + 1 + 1) := by
            have := Path.drop_drop p (by omega : 1 ≤ i + 1 + 1); rwa [Nat.add_sub_cancel] at this
          have e3 : (rot^[i + 1] p).take 1 = (p.drop (i + 1)).take 1 := by
            rw [hrot, Path.take_one_comp _ _ _ h1]
          have e4 : x.pathImg ((rot^[i + 1] p).drop 1) =
              x.pathImg (p.drop (i + 1 + 1)) * x.x c * x.pathImg ((p.drop 1).take i) := by
            rw [hrot, Path.drop_comp_le _ _ _ h1]
            have := x.pathImg_mul ((p.drop (i + 1)).drop 1) (p.take (i + 1))
            rw [dif_pos (by simp [hp.1])] at this
            rw [← this]
            have hpt : (p.take (i + 1)).take 1 = Path.ofArr c := by
              rw [Path.take_take p (by omega : 1 ≤ i + 1)]; exact hc
            rw [x.pathImg_take_drop_one hpt, Path.drop_take p (by omega : 1 ≤ i + 1),
              show i + 1 - 1 = i by omega, ← mul_assoc]
            congr 2
            have := Path.drop_drop p (by omega : i + 1 ≤ i + 1 + 1)
            rw [show i + 1 + 1 - (i + 1) = 1 by omega] at this
            rw [this]
          rw [e1, e2]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [e3, e4]
        · rw [Finset.sum_eq_single c]
          · rw [if_pos (by simpa using hc)]; rfl
          · intro e _ he; rw [if_neg]; intro h'; apply he
            exact Path.ofArr_injective (h'.symm.trans (by simpa using hc))
          · simp
      · rw [cder_pathImg_not_cyc x a' hp]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [cder_single_not_cyc a hp, map_zero]
        exact (boxDLin' a' (x.x a)).map_zero)
  have h' := congrArg (fun L => L S) this
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, LinearMap.coe_sum,
    Finset.sum_apply] at h'
  exact h'


/-! ### DWZ Prop. 3.7 -/

lemma jac_le_comap (φ : CPA Q k ≃ₐ[k] CPA Q' k) (hφ : ∀ i, φ (ev i) = ev i) (S : CPA Q k) {f : CPA Q' k}
    (hf : f ∈ jac (φ S)) : φ.symm f ∈ jac S := by
  have hφ' : ∀ i, (φ : CPA Q k →ₐ[k] CPA Q' k) (ev i) = ev i := hφ
  have hψ : ∀ i, (φ.symm : CPA Q' k →ₐ[k] CPA Q k) (ev i) = ev i := by
    intro i; apply φ.injective; show φ (φ.symm (ev i)) = φ (ev i); rw [AlgEquiv.apply_symm_apply, hφ]
  set I : TwoSidedIdeal (CPA Q' k) := (jac S).comap (φ.symm : CPA Q' k →+* CPA Q k) with hI
  have hmem : ∀ g, g ∈ I ↔ φ.symm g ∈ jac S := fun g => TwoSidedIdeal.mem_comap _
  have hcont : Cont (φ.symm : CPA Q' k →ₐ[k] CPA Q k).toLinearMap := cont_of_fix _ hψ
  have hIcl : IsClosedSet (I : Set (CPA Q' k)) := by
    intro g hg
    rw [SetLike.mem_coe, hmem]
    have := hcont.map_cl hg
    refine isClosedSet_clIdeal _ (cl_mono ?_ this)
    rintro _ ⟨u, hu, rfl⟩
    exact (hmem u).mp hu
  have hgen : ∀ a, φ (cder a S) ∈ I := fun a => by
    rw [hmem]; simp only [AlgEquiv.symm_apply_apply]; exact cder_mem_jac S a
  have hspan : ∀ g, g ∈ I → cl (TwoSidedIdeal.span ({g} : Set (CPA Q' k)) : Set (CPA Q' k)) ⊆ I := by
    intro g hg
    have : TwoSidedIdeal.span ({g} : Set (CPA Q' k)) ≤ I := TwoSidedIdeal.span_le.mpr (by simpa using hg)
    exact (cl_mono this).trans hIcl
  have hder : ∀ a', cder a' (φ S) ∈ I := by
    intro a'
    have hc := cder_hom (dataOf (φ : CPA Q k →ₐ[k] CPA Q' k) hφ') a' S
    rw [← eq_hom _ hφ'] at hc
    show cder a' ((φ : CPA Q k →ₐ[k] CPA Q' k) S) ∈ I
    rw [hc]
    exact sum_mem fun a _ => hspan _ (hgen a) (boxD_mem_cl a' _ _)
  have hle : TwoSidedIdeal.span (Set.range fun a' => cder a' (φ S)) ≤ I :=
    TwoSidedIdeal.span_le.mpr (by rintro _ ⟨a', rfl⟩; exact hder a')
  have : f ∈ I := by
    rw [jac, mem_clIdeal] at hf
    exact hIcl (cl_mono hle hf)
  exact (hmem f).mp this

/-- **DWZ Prop. 3.7**: an algebra isomorphism `φ` fixing the vertex idempotents maps the Jacobian ideal `J(S)` onto
`J(φ(S))`: `g ∈ J(S) ↔ φ g ∈ J(φ S)`. -/
theorem mem_jac_iff_map (φ : CPA Q k ≃ₐ[k] CPA Q' k) (hφ : ∀ i, φ (ev i) = ev i) (S : CPA Q k) (g : CPA Q k) :
    g ∈ jac S ↔ φ g ∈ jac (φ S) := by
  have hψ : ∀ i, φ.symm (ev i) = ev i := by
    intro i; apply φ.injective; rw [AlgEquiv.apply_symm_apply, hφ]
  constructor
  · intro hg
    have := jac_le_comap φ.symm hψ (φ S) (f := g) (by rw [AlgEquiv.symm_apply_apply]; exact hg)
    simpa using this
  · intro hg
    have := jac_le_comap φ hφ S hg
    simpa using this

end CPA

end QuiverMutation.QP

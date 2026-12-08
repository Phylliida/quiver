import QuiverMutation.ST.Descent

/-!
# BMR, step 2: the relative descent lemma

`docs/formalization-survey/bmr/BLUEPRINT.md` §4. The descent lemma of `ST/Descent.lean`
(`docs/st-formalization/descent.md`), localized to a set `I` of terms.

* `homPairSetIn V I` (`H_I`): the terms of `I` occurring in a Hom-pair with another term of `I`.
* `IsRelDescentIndex V I c`: `c ∈ H_I` of minimal total dimension.
* `sizeIn V I = Σ_{a ∈ I} ‖[V a]‖₁`.
* **Lemma R2** (`rel_s_ne_of_mem_passSet`): at a relative descent index every term of `J(c)` has the
  opposite sign (any term, in `I` or not).
* **Lemma R5** (`rel_natAbs_cls_ncMut_le_pos/neg`): partners in `I` shrink coordinatewise.
* **Theorem R1** (`rel_descent_strong`, `sizeIn_ncMut_lt`): `sizeIn` strictly drops.

The proofs are adapted copies of the corresponding proofs in `ST/Descent.lean`; minimality is only
ever applied to a Hom-pair partner inside `I`.
-/

namespace QuiverMutation.BMR

open Matrix QuiverMutation.ST QuiverMutation.ST.Descent

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### Definitions -/

open Classical in
/-- `H_I`: the terms of `I` occurring in a Hom-pair with another term of `I`. -/
noncomputable def homPairSetIn (V : Fin n → SRep k B0) (I : Finset (Fin n)) : Finset (Fin n) :=
  I.filter fun c => ∃ d ∈ I, IsHomPair V c d ∨ IsHomPair V d c

/-- A **relative descent index**: an element of `H_I` of minimal total dimension. -/
def IsRelDescentIndex (V : Fin n → SRep k B0) (I : Finset (Fin n)) (c : Fin n) : Prop :=
  c ∈ homPairSetIn V I ∧ ∀ d ∈ homPairSetIn V I, (V c).X.totDim ≤ (V d).X.totDim

/-- `size_I V = Σ_{a ∈ I} ‖[V a]‖₁`. -/
noncomputable def sizeIn (V : Fin n → SRep k B0) (I : Finset (Fin n)) : ℕ :=
  ∑ a ∈ I, ∑ i, ((V a).cls i).natAbs

section HomPairsIn

variable {V : Fin n → SRep k B0} {I : Finset (Fin n)}

lemma mem_homPairSetIn {c : Fin n} :
    c ∈ homPairSetIn V I ↔ c ∈ I ∧ ∃ d ∈ I, IsHomPair V c d ∨ IsHomPair V d c := by
  classical
  simp [homPairSetIn]

lemma homPair_left_memIn {a b : Fin n} (h : IsHomPair V a b) (ha : a ∈ I) (hb : b ∈ I) :
    a ∈ homPairSetIn V I :=
  mem_homPairSetIn.2 ⟨ha, b, hb, Or.inl h⟩

lemma homPair_right_memIn {a b : Fin n} (h : IsHomPair V a b) (ha : a ∈ I) (hb : b ∈ I) :
    b ∈ homPairSetIn V I :=
  mem_homPairSetIn.2 ⟨hb, a, ha, Or.inr h⟩

lemma mem_of_mem_homPairSetIn {c : Fin n} (h : c ∈ homPairSetIn V I) : c ∈ I :=
  (mem_homPairSetIn.1 h).1

/-- A positive element of `H_I` is the left end of a Hom-pair inside `I`. -/
lemma exists_homPairIn_of_pos {c : Fin n} (hc : c ∈ homPairSetIn V I) (h0 : (V c).s = 0) :
    ∃ b ∈ I, IsHomPair V c b := by
  obtain ⟨-, d, hdI, hd | hd⟩ := mem_homPairSetIn.1 hc
  · exact ⟨d, hdI, hd⟩
  · have := hd.2.1; omega

/-- A negative element of `H_I` is the right end of a Hom-pair inside `I`. -/
lemma exists_homPairIn_of_neg {c : Fin n} (hc : c ∈ homPairSetIn V I) (h1 : (V c).s = -1) :
    ∃ a ∈ I, IsHomPair V a c := by
  obtain ⟨-, d, hdI, hd | hd⟩ := mem_homPairSetIn.1 hc
  · have := hd.1; omega
  · exact ⟨d, hdI, hd⟩

/-- A relative descent index exists as soon as `H_I ≠ ∅`. -/
lemma exists_isRelDescentIndex (hH : (homPairSetIn V I).Nonempty) :
    ∃ c, IsRelDescentIndex V I c := by
  obtain ⟨c, hc, hmin⟩ :=
    Finset.exists_min_image (homPairSetIn V I) (fun c => (V c).X.totDim) hH
  exact ⟨c, hc, hmin⟩

lemma IsRelDescentIndex.mem {c : Fin n} (hc : IsRelDescentIndex V I c) : c ∈ I :=
  mem_of_mem_homPairSetIn hc.1

end HomPairsIn

/-! ### Lemma R2: a relative descent index has no same-sign partner -/

section LemmaR2

variable {V : Fin n → SRep k B0} {I : Finset (Fin n)}

/-- **Lemma R2** (BLUEPRINT §4; relative form of descent.md Lemma 2): if `c` is a relative descent
index, every `j ∈ J(c)` (in `I` or not) has the sign opposite to `V c`. -/
theorem rel_s_ne_of_mem_passSet (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hV : IsNoncrossing V) {c j : Fin n} (hc : IsRelDescentIndex V I c)
    (hj : j ∈ passSet V c) : (V j).s ≠ (V c).s := by
  intro hs
  obtain ⟨hcH, hmin⟩ := hc
  have hcI := mem_of_mem_homPairSetIn hcH
  rcases hV.s_eq c with hc0 | hc1
  · -- `V c = (X, 0)`, `V j = (Y, 0)`, `Ext¹(X, Y) ≠ 0`; Hom-pair `(X, N)` in `I`
    have hj0 : (V j).s = 0 := hs.trans hc0
    have hext := (hV.mem_passSet_pos_pos hc0 hj0).1 hj
    obtain ⟨b, hbI, hb⟩ := exists_homPairIn_of_pos hcH hc0
    obtain ⟨f, hf⟩ := exists_ne_zero_of_homDim_ne_zero hb.2.2
    have h3 := hV.homDim_eq_zero_of_neg_pos hb.2.1 hc0
    rcases mono_or_epi (hV.isExc c).1 (hV.isExc b).1 h3.2 f hf with hm | he
    · -- mono: `Ext¹(X, Y) ≤ Ext¹(N, Y) = 0` (NC3)
      have h1 := extDim1_le_of_injective (V j).X f hm
      have h2 := (hV.homDim_eq_zero_of_neg_pos hb.2.1 hj0).2
      omega
    · -- epi: `n < x`, but `N ∈ H_I`
      have hlt := totDim_lt (dimv_le_of_surjective f he) (hV.dimv_ne hskew hup hb.ne.symm)
      have := hmin b (homPair_right_memIn hb hcI hbI)
      omega
  · -- `V c = (N, -1)`, `V j = (M, -1)`, `Ext¹(M, N) ≠ 0`; Hom-pair `(X, N)` in `I`
    have hj1 : (V j).s = -1 := hs.trans hc1
    have hext := (hV.mem_passSet_neg_neg hc1 hj1).1 hj
    obtain ⟨a, haI, ha⟩ := exists_homPairIn_of_neg hcH hc1
    obtain ⟨g, hg⟩ := exists_ne_zero_of_homDim_ne_zero ha.2.2
    have h3 := hV.homDim_eq_zero_of_neg_pos hc1 ha.1
    rcases mono_or_epi (hV.isExc a).1 (hV.isExc c).1 h3.2 g hg with hm | he
    · -- mono: `x < n`, but `X ∈ H_I`
      have hlt := totDim_lt (dimv_le_of_injective g hm) (hV.dimv_ne hskew hup ha.ne)
      have := hmin a (homPair_left_memIn ha haI hcI)
      omega
    · -- epi: `Ext¹(M, N) ≤ Ext¹(M, X) = 0` (NC3)
      have h1 := extDim1_le_of_surjective (V j).X g he
      have h2 := (hV.homDim_eq_zero_of_neg_pos hj1 ha.1).2
      omega

end LemmaR2

/-! ### Lemma R5: a relative descent index shrinks every partner in `I` -/

section LemmaR5

variable {V : Fin n → SRep k B0} {I : Finset (Fin n)}

/-- **Lemma R5, positive case** (relative form of descent.md Lemma 5): `V c = (X, 0)` a relative
descent index, `V j = (N, -1)` in `J(c)` with `j ∈ I`. Then `|[ncMut V c j]| ≤ |[V j]|`
coordinatewise. -/
theorem rel_natAbs_cls_ncMut_le_pos (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hV : IsNoncrossing V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) {c j : Fin n}
    (hc : IsRelDescentIndex V I c) (hjI : j ∈ I) (hc0 : (V c).s = 0) (hj1 : (V j).s = -1)
    (hj : j ∈ passSet V c) (i : Fin n) :
    ((ST.ncMut V c j).cls i).natAbs ≤ ((V j).cls i).natAbs := by
  have hS := isCartanLike_cartan hskew
  have hjc := ne_of_mem_passSet hj
  have hpair : IsHomPair V c j := ⟨hc0, hj1, (mem_passSet_pos_neg hc0 hj1).1 hj⟩
  have hh : 1 ≤ (homDim (V c).X (V j).X : ℤ) := by have := hpair.2.2; omega
  have h3 := hV.homDim_eq_zero_of_neg_pos hj1 hc0
  -- Step 1: `x ≤ n` (an epi `X ↠ N` would make `N` a smaller element of `H_I`)
  have hxn : (V c).X.dimv ≤ (V j).X.dimv := by
    obtain ⟨f, hf⟩ := exists_ne_zero_of_homDim_ne_zero hpair.2.2
    rcases mono_or_epi (hV.isExc c).1 (hV.isExc j).1 h3.2 f hf with hm | he
    · exact dimv_le_of_injective f hm
    · exfalso
      have hlt := totDim_lt (dimv_le_of_surjective f he) (hV.dimv_ne hskew hup hjc)
      have := hc.2 j (homPair_right_memIn hpair hc.mem hjI)
      omega
  -- the class of the new term `L = lmutD (V c) (V j)` is `h x - n`
  have hcls : (ST.ncMut V c j).cls =
      (homDim (V c).X (V j).X : ℤ) • (V c).X.dimv - (V j).X.dimv := by
    rw [hV.cls_ncMut_of_ne_pos hskew hup hc0 hjc, SRep.ext_eq_homDim (by rw [hc0, hj1]; norm_num),
      SRep.cls_of_s_eq_neg_one hj1, SRep.cls_of_s_eq_zero hc0]
    abel
  have hci : (ST.ncMut V c j).cls i =
      (homDim (V c).X (V j).X : ℤ) * (V c).X.dimv i - (V j).X.dimv i := by
    rw [hcls]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hcj : (V j).cls i = -(V j).X.dimv i := by rw [SRep.cls_of_s_eq_neg_one hj1]; rfl
  have hx0 := (V c).X.dimv_nonneg i
  have hn0 := (V j).X.dimv_nonneg i
  have hhx : 0 ≤ (homDim (V c).X (V j).X : ℤ) * (V c).X.dimv i := mul_nonneg (by omega) hx0
  have hxni := hxn i
  rcases (hV.ncMut c).s_eq j with hL0 | hL1
  · -- `L = (K, 0)` with `dim K = κ = h x - n ≥ 0`
    have hK : (ST.ncMut V c j).X.dimv =
        (homDim (V c).X (V j).X : ℤ) • (V c).X.dimv - (V j).X.dimv := by
      rw [← SRep.cls_of_s_eq_zero hL0, hcls]
    have hKi := (ST.ncMut V c j).X.dimv_nonneg i
    rw [hK] at hKi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hKi
    have hp := hV.pair_of_ext_ne_zero hjc.symm ((mem_passSet_of_pos hc0).1 hj).2
    obtain ⟨hKexc, -, hXK⟩ := lmutD_mod hp
    rw [← ncMut_of_mem_pos hc0 hj] at hKexc hXK
    -- `χ(κ, x) = h χ(x, x) - χ(n, x) = h`, so `Hom(K, X) ≠ 0`
    have he1 := euler hskew hup (ST.ncMut V c j).X (V c).X
    rw [hK, bil_smul_sub_left, ← euler hskew hup, ← euler hskew hup, (hV.isExc c).1,
      (hV.isExc c).2, h3.1, h3.2] at he1
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] at he1
    have hKX : homDim (ST.ncMut V c j).X (V c).X ≠ 0 := by omega
    obtain ⟨g, hg⟩ := exists_ne_zero_of_homDim_ne_zero hKX
    rcases mono_or_epi hKexc.1 (hV.isExc c).1 hXK g hg with hm | he
    · -- mono: `κ ≤ x ≤ n`
      have h1 := dimv_le_of_injective g hm i
      rw [hK] at h1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [hci, hcj, Int.natAbs_neg]
      exact natAbs_le_of_nonneg hKi (by linarith)
    · -- epi: `x ≤ κ = h x - n` and `x ≤ n`: no local minimum (Lemma 4)
      exfalso
      have h1 := dimv_le_of_surjective g he
      rw [hK] at h1
      refine no_local_min hskew hh ?_ ?_ (V c).X.dimv_nonneg (V j).X.dimv_nonneg
        (hV.dimv_ne hskew hup hjc.symm) (hV.homPair_bil hskew hup hpair)
        ⟨hxn, fun i => by
          have := h1 i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
          exact this⟩
      · rw [← SRep.cls_of_s_eq_zero hc0]; exact hroot c
      · have := (hroot j).neg hS
        rwa [SRep.cls_of_s_eq_neg_one hj1, neg_neg] at this
  · -- `L` negative: `h x - n ≤ 0`, so `|h x - n| = n - h x ≤ n`
    have h1 : (ST.ncMut V c j).cls i ≤ 0 := SRep.nonpos_cls_of_s_eq_neg_one hL1 i
    rw [hci] at h1
    rw [hci, hcj, Int.natAbs_neg]
    exact natAbs_le_of_nonpos h1 (by linarith)

/-- **Lemma R5, negative case** (relative form of descent.md Lemma 5): `V c = (N, -1)` a relative
descent index, `V j = (X, 0)` in `J(c)` with `j ∈ I`. Then `|[ncMut V c j]| ≤ |[V j]|`
coordinatewise. -/
theorem rel_natAbs_cls_ncMut_le_neg (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hV : IsNoncrossing V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) {c j : Fin n}
    (hc : IsRelDescentIndex V I c) (hjI : j ∈ I) (hc1 : (V c).s = -1) (hj0 : (V j).s = 0)
    (hj : j ∈ passSet V c) (i : Fin n) :
    ((ST.ncMut V c j).cls i).natAbs ≤ ((V j).cls i).natAbs := by
  have hS := isCartanLike_cartan hskew
  have hjc := ne_of_mem_passSet hj
  have hc' : (V c).s ≠ 0 := by omega
  have hpair : IsHomPair V j c := ⟨hj0, hc1, (mem_passSet_neg_pos hc1 hj0).1 hj⟩
  have hh : 1 ≤ (homDim (V j).X (V c).X : ℤ) := by have := hpair.2.2; omega
  have h3 := hV.homDim_eq_zero_of_neg_pos hc1 hj0
  -- Step 1: `n ≤ x` (a mono `X ↪ N` would make `X` a smaller element of `H_I`)
  have hnx : (V c).X.dimv ≤ (V j).X.dimv := by
    obtain ⟨f, hf⟩ := exists_ne_zero_of_homDim_ne_zero hpair.2.2
    rcases mono_or_epi (hV.isExc j).1 (hV.isExc c).1 h3.2 f hf with hm | he
    · exfalso
      have hlt := totDim_lt (dimv_le_of_injective f hm) (hV.dimv_ne hskew hup hjc)
      have := hc.2 j (homPair_left_memIn hpair hjI hc.mem)
      omega
    · exact dimv_le_of_surjective f he
  -- the class of the new term `R = rmutD (V j) (V c)` is `x - h n`
  have hcls : (ST.ncMut V c j).cls =
      (V j).X.dimv - (homDim (V j).X (V c).X : ℤ) • (V c).X.dimv := by
    rw [hV.cls_ncMut_of_ne_neg hskew hup hc1 hjc, SRep.ext_eq_homDim (by rw [hc1, hj0]; norm_num),
      SRep.cls_of_s_eq_neg_one hc1, SRep.cls_of_s_eq_zero hj0, smul_neg, ← sub_eq_add_neg]
  have hci : (ST.ncMut V c j).cls i =
      (V j).X.dimv i - (homDim (V j).X (V c).X : ℤ) * (V c).X.dimv i := by
    rw [hcls]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hcj : (V j).cls i = (V j).X.dimv i := by rw [SRep.cls_of_s_eq_zero hj0]
  have hx0 := (V j).X.dimv_nonneg i
  have hn0 := (V c).X.dimv_nonneg i
  have hhn : 0 ≤ (homDim (V j).X (V c).X : ℤ) * (V c).X.dimv i := mul_nonneg (by omega) hn0
  have hnxi := hnx i
  rcases (hV.ncMut c).s_eq j with hR0 | hR1
  · -- `R` positive: `x - h n ≥ 0`, so `|x - h n| ≤ x`
    have h1 : 0 ≤ (ST.ncMut V c j).cls i := SRep.nonneg_cls_of_s_eq_zero hR0 i
    rw [hci] at h1
    rw [hci, hcj]
    exact natAbs_le_of_nonneg h1 (by linarith)
  · -- `R = (C, -1)` with `dim C = γ = h n - x ≥ 0`
    have hC : (ST.ncMut V c j).X.dimv =
        (homDim (V j).X (V c).X : ℤ) • (V c).X.dimv - (V j).X.dimv := by
      have e := SRep.cls_of_s_eq_neg_one hR1
      rw [hcls] at e
      ext i'
      have := congrFun e i'
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at this ⊢
      linarith
    have hCi := (ST.ncMut V c j).X.dimv_nonneg i
    rw [hC] at hCi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hCi
    have hp := hV.pair_of_ext_ne_zero hjc ((mem_passSet_of_neg hc').1 hj).2
    obtain ⟨hCexc, -, hCN⟩ := rmutD_mod hp
    rw [← ncMut_of_mem_neg hc' hj] at hCexc hCN
    -- `χ(n, γ) = h χ(n, n) - χ(n, x) = h`, so `Hom(N, C) ≠ 0`
    have he1 := euler hskew hup (V c).X (ST.ncMut V c j).X
    rw [hC, bil_smul_sub_right, ← euler hskew hup, ← euler hskew hup, (hV.isExc c).1,
      (hV.isExc c).2, h3.1, h3.2] at he1
    simp only [Nat.cast_one, Nat.cast_zero, sub_zero, mul_one] at he1
    have hNC : homDim (V c).X (ST.ncMut V c j).X ≠ 0 := by omega
    obtain ⟨g, hg⟩ := exists_ne_zero_of_homDim_ne_zero hNC
    rcases mono_or_epi (hV.isExc c).1 hCexc.1 hCN g hg with hm | he
    · -- mono: `n ≤ γ = h n - x` and `n ≤ x`: no local minimum for the pair `(n, x)`
      exfalso
      have h1 := dimv_le_of_injective g hm
      rw [hC] at h1
      refine no_local_min hskew hh ?_ ?_ (V c).X.dimv_nonneg (V j).X.dimv_nonneg
        (hV.dimv_ne hskew hup hjc.symm) (hV.homPair_bil_swap hskew hup hpair)
        ⟨hnx, fun i => by
          have := h1 i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
          exact this⟩
      · have := (hroot c).neg hS
        rwa [SRep.cls_of_s_eq_neg_one hc1, neg_neg] at this
      · rw [← SRep.cls_of_s_eq_zero hj0]; exact hroot j
    · -- epi: `γ ≤ n ≤ x`
      have h1 := dimv_le_of_surjective g he i
      rw [hC] at h1
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [hci, hcj]
      exact natAbs_le_of_nonpos (by linarith) (by linarith)

end LemmaR5

/-! ### Theorem R1 -/

section TheoremR1

variable {V : Fin n → SRep k B0} {I : Finset (Fin n)}

/-- **Theorem R1, strong form** (BLUEPRINT §4): at a relative descent index `c ∈ I`, every class of
a term in `I` weakly shrinks coordinatewise in absolute value; every `j ∈ J(c) ∩ I` strictly shrinks
in `‖·‖₁`; and `J(c) ∩ I ≠ ∅`. -/
theorem rel_descent_strong (hskew : IsSkew B0) (hup : UpperLabelled B0) (hV : IsNoncrossing V)
    (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) {c : Fin n} (hc : IsRelDescentIndex V I c) :
    (∀ j ∈ I, ∀ i, ((ST.ncMut V c j).cls i).natAbs ≤ ((V j).cls i).natAbs) ∧
    (∀ j ∈ I, j ∈ passSet V c →
      ∑ i, ((ST.ncMut V c j).cls i).natAbs < ∑ i, ((V j).cls i).natAbs) ∧
    ∃ j ∈ I, j ∈ passSet V c := by
  have hle : ∀ j ∈ I, j ∈ passSet V c → ∀ i,
      ((ST.ncMut V c j).cls i).natAbs ≤ ((V j).cls i).natAbs := by
    intro j hjI hj i
    have hs := rel_s_ne_of_mem_passSet hskew hup hV hc hj
    rcases hV.s_eq c with hc0 | hc1
    · have hj1 : (V j).s = -1 := by
        rcases hV.s_eq j with h | h
        · exact absurd (h.trans hc0.symm) hs
        · exact h
      exact rel_natAbs_cls_ncMut_le_pos hskew hup hV hroot hc hjI hc0 hj1 hj i
    · have hj0 : (V j).s = 0 := by
        rcases hV.s_eq j with h | h
        · exact h
        · exact absurd (h.trans hc1.symm) hs
      exact rel_natAbs_cls_ncMut_le_neg hskew hup hV hroot hc hjI hc1 hj0 hj i
  refine ⟨fun j hjI i => ?_, fun j hjI hj => ?_, ?_⟩
  · by_cases hjc : j = c
    · subst hjc
      rw [hV.cls_ncMut_self, Pi.neg_apply, Int.natAbs_neg]
    · by_cases hj : j ∈ passSet V c
      · exact hle j hjI hj i
      · rw [ncMut_of_not_mem hjc hj]
  · -- strictness: the new class is `c_j + h c_c` with `h ≠ 0`, never `±c_j` (LI)
    have hjc := ne_of_mem_passSet hj
    obtain ⟨h, hh, hcls⟩ : ∃ h : ℤ, h ≠ 0 ∧ (ST.ncMut V c j).cls = (V j).cls + h • (V c).cls := by
      rcases hV.s_eq c with hc0 | hc1
      · exact ⟨_, by exact_mod_cast ((mem_passSet_of_pos hc0).1 hj).2,
          hV.cls_ncMut_of_ne_pos hskew hup hc0 hjc⟩
      · exact ⟨_, by exact_mod_cast ((mem_passSet_of_neg (by omega)).1 hj).2,
          hV.cls_ncMut_of_ne_neg hskew hup hc1 hjc⟩
    refine sum_natAbs_lt (SRep.cls_nonneg_or_nonpos _) (SRep.cls_nonneg_or_nonpos _)
      (hle j hjI hj) ?_ ?_
    · rw [hcls]; exact hV.add_smul_ne_self j c hh
    · rw [hcls]; exact hV.add_smul_ne_neg hskew hup hjc h
  · -- `J(c) ∩ I ≠ ∅`: the partner of a Hom-pair through `c` inside `I`
    rcases hV.s_eq c with hc0 | hc1
    · obtain ⟨b, hbI, hb⟩ := exists_homPairIn_of_pos hc.1 hc0
      exact ⟨b, hbI, (mem_passSet_pos_neg hc0 hb.2.1).2 hb.2.2⟩
    · obtain ⟨a, haI, ha⟩ := exists_homPairIn_of_neg hc.1 hc1
      exact ⟨a, haI, (mem_passSet_neg_pos hc1 ha.1).2 ha.2.2⟩

/-- **Theorem R1**: `size_I` strictly drops at a relative descent index. -/
theorem sizeIn_ncMut_lt (hskew : IsSkew B0) (hup : UpperLabelled B0) (hV : IsNoncrossing V)
    (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) {c : Fin n} (hc : IsRelDescentIndex V I c) :
    sizeIn (ST.ncMut V c) I < sizeIn V I := by
  obtain ⟨hle, hlt, ⟨j, hjI, hj⟩⟩ := rel_descent_strong hskew hup hV hroot hc
  exact Finset.sum_lt_sum (fun a ha => Finset.sum_le_sum fun i _ => hle a ha i)
    ⟨j, hjI, hlt j hjI hj⟩

end TheoremR1

end QuiverMutation.BMR

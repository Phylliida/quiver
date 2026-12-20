import QuiverMutation.TLPSurf.DCompl

/-!
# Flips of tagged triangulations (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Flips".

* `FlipData T k y`: `y` is valid, incompatible with `T k`, compatible with the other labels, and the
  only such arc. Then `update T k y` is a tagged triangulation (`FlipData.isDTri`) and the only other
  one through the remaining labels (`FlipData.eq`).
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ} {T : Fin m → DArc}

lemma dIncomp_irrefl {x : DArc} (hx : DValid n x) : ¬ DIncomp n x x := by
  unfold DIncomp PCross Cross Inside
  unfold DValid at hx
  intro h
  rcases h with ⟨-, -, h, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨-, h1, h⟩
  · exact h rfl
  · exact h2 h1
  · exact h1 h2
  · unfold IsRad at h1; omega

variable (n) in
/-- `y` replaces the label `k`: valid, incompatible with `T k`, compatible with all other labels, and
the only valid arc with these properties. -/
structure FlipData (T : Fin m → DArc) (k : Fin m) (y : DArc) : Prop where
  valid : DValid n y
  incomp : DIncomp n y (T k)
  compat : ∀ i, i ≠ k → ¬ DIncomp n y (T i)
  unique : ∀ z, DValid n z → (∀ i, i ≠ k → ¬ DIncomp n z (T i)) → DIncomp n z (T k) → z = y

variable (hT : IsDTri n T)
include hT

/-- **The flip is a tagged triangulation.** -/
theorem FlipData.isDTri {k : Fin m} {y : DArc} (h : FlipData n T k y) :
    IsDTri n (Function.update T k y) := by
  have hne : ∀ i, i ≠ k → T i ≠ y := by
    intro i hi e
    have := hT.comp i k
    rw [e] at this
    exact this h.incomp
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_, fun z hz hc => ?_⟩
  · by_cases hi : i = k
    · subst hi; rw [Function.update_self]; exact h.valid
    · rw [Function.update_of_ne hi]; exact hT.valid i
  · by_cases hi : i = k <;> by_cases hj : j = k
    · rw [hi, hj]
    · subst hi; rw [Function.update_self, Function.update_of_ne hj] at hij
      exact absurd hij.symm (hne j hj)
    · subst hj; rw [Function.update_self, Function.update_of_ne hi] at hij
      exact absurd hij (hne i hi)
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
      exact hT.inj hij
  · by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi; subst hj; rw [Function.update_self]; exact dIncomp_irrefl h.valid
    · subst hi; rw [Function.update_self, Function.update_of_ne hj]; exact h.compat j hj
    · subst hj; rw [Function.update_self, Function.update_of_ne hi]
      rw [dIncomp_symm (hT.valid i) h.valid]; exact h.compat i hi
    · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact hT.comp i j
  · have hc' : ∀ i, i ≠ k → ¬ DIncomp n z (T i) := fun i hi => by
      have := hc i; rwa [Function.update_of_ne hi] at this
    by_cases hx : DIncomp n z (T k)
    · exact ⟨k, by rw [Function.update_self]; exact (h.unique z hz hc' hx).symm⟩
    · obtain ⟨i, hi⟩ := hT.maximal z hz (fun i => by
        by_cases hik : i = k
        · subst hik; exact hx
        · exact hc' i hik)
      by_cases hik : i = k
      · exfalso
        subst hik
        have := hc i
        rw [Function.update_self, ← hi, dIncomp_symm (hT.valid i) h.valid] at this
        exact this h.incomp
      · exact ⟨i, by rw [Function.update_of_ne hik]; exact hi⟩

/-- **Uniqueness of the flip.** -/
theorem FlipData.eq {k : Fin m} {y y' : DArc} (h : FlipData n T k y) (hne : y' ≠ T k)
    (h' : IsDTri n (Function.update T k y')) : y' = y := by
  have hv : DValid n y' := by have := h'.valid k; rwa [Function.update_self] at this
  have hc : ∀ i, i ≠ k → ¬ DIncomp n y' (T i) := fun i hi => by
    have := h'.comp k i
    rwa [Function.update_self, Function.update_of_ne hi] at this
  by_cases hx : DIncomp n y' (T k)
  · exact h.unique y' hv hc hx
  · exfalso
    obtain ⟨i, hi⟩ := hT.maximal y' hv (fun i => by
      by_cases hik : i = k
      · subst hik; exact hx
      · exact hc i hik)
    by_cases hik : i = k
    · subst hik; exact hne hi.symm
    · have := h'.inj (a₁ := i) (a₂ := k) (by
        rw [Function.update_of_ne hik, Function.update_self]; exact hi)
      exact hik this

omit hT in
lemma eq_of_lift_per {z y : DArc} (hz : DValid n z) (hy : DValid n y) (hzr : ¬ IsRad n z)
    (hyr : ¬ IsRad n y) {s t : ℕ} (hs : Sh n s) (ht : Sh n t) (ha : z.a + s = y.a + t)
    (hb : z.b + s = y.b + t) : z = y := by
  unfold DValid at hz hy; unfold IsRad at hzr hyr; unfold Sh at hs ht
  have hst : s = t := by omega
  subst hst
  exact darc_eq (by omega) (by omega) (by
    rcases hz with ⟨-, ⟨-, -, h1⟩ | h⟩ <;> rcases hy with ⟨-, ⟨-, -, h2⟩ | h'⟩
    · rw [h1, h2]
    all_goals omega)

omit hT in
lemma eq_of_lift_rad {z y : DArc} (hz : DValid n z) (hy : DValid n y) (hzr : IsRad n z)
    (hyr : IsRad n y) {s t : ℕ} (hs : Sh n s) (ht : Sh n t) (ha : z.a + s = y.a + t)
    (htag : z.t = y.t) : z = y := by
  unfold DValid at hz hy; unfold IsRad at hzr hyr; unfold Sh at hs ht
  have hst : s = t := by omega
  subst hst
  exact darc_eq (by omega) (by omega) htag

omit hT in
/-- A point `b` with `n ≤ b < 4n` has a reduction `b - t < n` with `t ∈ {n, 2n, 3n}`. -/
lemma exists_red {b : ℕ} (h1 : n ≤ b) (h2 : b < 4 * n) :
    ∃ t, (t = n ∨ t = 2 * n ∨ t = 3 * n) ∧ t ≤ b ∧ b < t + n := by
  by_cases h3 : b < 2 * n
  · exact ⟨n, Or.inl rfl, h1, by omega⟩
  by_cases h4 : b < 3 * n
  · exact ⟨2 * n, Or.inr (Or.inl rfl), by omega, by omega⟩
  · exact ⟨3 * n, Or.inr (Or.inr rfl), by omega, by omega⟩

/-! ### Flip data for finite quadrilaterals -/

section QuadFin

variable {a b c d : ℕ} (hq : QuadD n T a b c (some d)) (ha : n ≤ a) (ha3 : a < 3 * n)
  (hd : d ≤ a + n)
include hq ha ha3 hd

/-- Flip data for `x = ac` in a finite quadrilateral: the new arc lifts to `(b, d)`. -/
theorem flipData_fin_ac {k : Fin m} (hk : ¬ IsRad n (T k)) {sx : ℕ}
    (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n) (hxa : (T k).a + sx = a) (hxc : (T k).b + sx = c) :
    ∃ y t, FlipData n T k y ∧ ¬ IsRad n y ∧ (t = n ∨ t = 2 * n ∨ t = 3 * n) ∧ y.a + t = b ∧
      y.b + t = d := by
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  have h3' := h3 d rfl
  have ck := valid_coord hT k
  obtain ⟨t, ht, ht1, ht2⟩ := exists_red (n := n) (b := b) (by omega) (by omega)
  set y : DArc := ⟨b - t, d - t, false⟩ with hy
  have hyv : DValid n y := ⟨by simp [hy]; omega, Or.inl ⟨by simp [hy]; omega, by simp [hy]; omega, rfl⟩⟩
  have hyr : ¬ IsRad n y := by unfold IsRad; simp [hy]; omega
  have hya : y.a + t = b := by simp [hy]; omega
  have hyd : y.b + t = d := by simp [hy]; omega
  have hq' : QuadD n T a b c (some d) := ⟨h1, h2, h3, eab, ebc, ecd, ead⟩
  -- the label `k` does not sit on the sides
  have hside : ∀ i, (Sits n T i (a, some b) ∨ Sits n T i (b, some c) ∨ Sits n T i (c, some d) ∨
      Sits n T i (a, some d)) → i ≠ k := by
    rintro i hi rfl
    rcases hi with hi | hi | hi | hi <;>
    · obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hi
      unfold Sh at hs; omega
  refine ⟨y, t, ⟨hyv, ?_, fun i hi hc => ?_, fun z hz hc hzx => ?_⟩, hyr, ht, hya, hyd⟩
  · -- `y` crosses `x`
    have hkr : ¬ (T k).b = (T k).a + n := fun e => hk ((ck.2.2.2.1).1 e)
    refine Or.inr (Or.inr (Or.inr ⟨hyr, hk, ?_⟩))
    unfold PCross Cross; simp only [hy]
    omega
  · -- compatibility with the other labels
    have hc' := (dIncomp_symm hyv (hT.valid i)).1 hc
    obtain ⟨hir, s, hs, e1, e2⟩ := compl_fin_bd hT hq' ha ha3 hd (hT.valid i) hyv hyr ht hya hyd hc'
      (fun j _ => hT.comp i j)
    have := eq_of_lift_per (hT.valid i) (hT.valid k) hir hk hs (s := s) (t := sx)
      (by unfold Sh; omega) (by omega) (by omega)
    exact hi (hT.inj this)
  · obtain ⟨hzr, s, hs, e1, e2⟩ := compl_fin_ac hT hq' ha ha3 hd hz (hT.valid k) hk hsx hxa hxc hzx
      (fun i hi => hc i (hside i hi))
    exact eq_of_lift_per hz hyv hzr hyr hs (t := t) (by unfold Sh; omega) (by omega) (by omega)

/-- Flip data for `x = bd` in a finite quadrilateral: the new arc lifts to `(a, c)`. -/
theorem flipData_fin_bd {k : Fin m} (hk : ¬ IsRad n (T k)) {sx : ℕ}
    (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n) (hxb : (T k).a + sx = b) (hxd : (T k).b + sx = d) :
    ∃ y t, FlipData n T k y ∧ ¬ IsRad n y ∧ (t = n ∨ t = 2 * n ∨ t = 3 * n) ∧ y.a + t = a ∧
      y.b + t = c := by
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  have h3' := h3 d rfl
  have ck := valid_coord hT k
  obtain ⟨t, ht, ht1, ht2⟩ := exists_red (n := n) (b := a) (by omega) (by omega)
  set y : DArc := ⟨a - t, c - t, false⟩ with hy
  have hyv : DValid n y := ⟨by simp [hy]; omega, Or.inl ⟨by simp [hy]; omega, by simp [hy]; omega, rfl⟩⟩
  have hyr : ¬ IsRad n y := by unfold IsRad; simp [hy]; omega
  have hya : y.a + t = a := by simp [hy]; omega
  have hyc : y.b + t = c := by simp [hy]; omega
  have hq' : QuadD n T a b c (some d) := ⟨h1, h2, h3, eab, ebc, ecd, ead⟩
  have hside : ∀ i, (Sits n T i (a, some b) ∨ Sits n T i (b, some c) ∨ Sits n T i (c, some d) ∨
      Sits n T i (a, some d)) → i ≠ k := by
    rintro i hi rfl
    rcases hi with hi | hi | hi | hi <;>
    · obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hi
      unfold Sh at hs; omega
  refine ⟨y, t, ⟨hyv, ?_, fun i hi hc => ?_, fun z hz hc hzx => ?_⟩, hyr, ht, hya, hyc⟩
  · have hkr : ¬ (T k).b = (T k).a + n := fun e => hk ((ck.2.2.2.1).1 e)
    refine Or.inr (Or.inr (Or.inr ⟨hyr, hk, ?_⟩))
    unfold PCross Cross; simp only [hy]
    omega
  · have hc' := (dIncomp_symm hyv (hT.valid i)).1 hc
    obtain ⟨hir, s, hs, e1, e2⟩ := compl_fin_ac hT hq' ha ha3 hd (hT.valid i) hyv hyr ht hya hyc hc'
      (fun j _ => hT.comp i j)
    have := eq_of_lift_per (hT.valid i) (hT.valid k) hir hk hs (s := s) (t := sx)
      (by unfold Sh; omega) (by omega) (by omega)
    exact hi (hT.inj this)
  · obtain ⟨hzr, s, hs, e1, e2⟩ := compl_fin_bd hT hq' ha ha3 hd hz (hT.valid k) hk hsx hxb hxd hzx
      (fun i hi => hc i (hside i hi))
    exact eq_of_lift_per hz hyv hzr hyr hs (t := t) (by unfold Sh; omega) (by omega) (by omega)

end QuadFin

/-! ### Flip data at the puncture -/

section QuadInf

variable {a b c : ℕ} (hq : QuadD n T a b c none) (ha : n ≤ a) (ha3 : a < 3 * n) (hc : c < a + n)
include hq ha ha3 hc

/-- Flip data for a sector base `x = ac` (outer face at the puncture): the new arc is the spoke at
`b` with the tag of the spokes. -/
theorem flipData_inf_ac {k : Fin m} (hk : ¬ IsRad n (T k)) {sx : ℕ}
    (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n) (hxa : (T k).a + sx = a) (hxc : (T k).b + sx = c) :
    ∃ y t ra, FlipData n T k y ∧ IsRad n y ∧ (t = n ∨ t = 2 * n ∨ t = 3 * n) ∧ y.a + t = b ∧
      Sits n T ra (a, none) ∧ y.t = (T ra).t := by
  obtain ⟨h1, h2, -, eab, ebc, ec, ea⟩ := hq
  rcases ec with h | ⟨rc, hrc⟩
  · simp at h
  rcases ea with h | ⟨ra, hra⟩
  · simp at h
  have ck := valid_coord hT k
  obtain ⟨hra1, sa, hsa, haa⟩ := sits_spoke hra
  obtain ⟨hrc1, sc, hsc, hcc⟩ := sits_spoke hrc
  obtain ⟨t, ht, ht1, ht2⟩ := exists_red (n := n) (b := b) (by omega) (by omega)
  set y : DArc := ⟨b - t, b - t + n, (T ra).t⟩ with hy
  have hyv : DValid n y := ⟨by simp [hy]; omega, Or.inr rfl⟩
  have hyr : IsRad n y := by unfold IsRad; simp [hy]
  have hya : y.a + t = b := by simp [hy]; omega
  have hq' : QuadD n T a b c none := ⟨h1, h2, fun w hw => by simp at hw, eab, ebc,
    Or.inr ⟨rc, hrc⟩, Or.inr ⟨ra, hra⟩⟩
  have hside : ∀ i, (Sits n T i (a, some b) ∨ Sits n T i (b, some c) ∨ Sits n T i (c, none) ∨
      Sits n T i (a, none)) → i ≠ k := by
    rintro i hi rfl
    have hks : ¬ SpokeLab n T (T i) := fun h => hk h.1
    rcases hi with hi | hi | hi | hi
    · obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hi; unfold Sh at hs; omega
    · obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hi; unfold Sh at hs; omega
    · exact hks (sits_spoke hi).1
    · exact hks (sits_spoke hi).1
  refine ⟨y, t, ra, ⟨hyv, ?_, fun i hi hc' => ?_, fun z hz hc' hzx => ?_⟩, hyr, ht, hya, hra, rfl⟩
  · refine Or.inr (Or.inl ⟨hyr, hk, ?_⟩)
    unfold Inside; simp only [hy]
    unfold IsRad at hk
    omega
  · have hc'' := (dIncomp_symm hyv (hT.valid i)).1 hc'
    have htc : (T rc).t = y.t := by simp only [hy]; exact spoke_tag hT hra1.2 hrc1.1 hra1.1
    obtain ⟨hir, s, hs, e1, e2⟩ := compl_inf_bd hT hq' ha ha3 hc (hT.valid i) hyv hyr ht hya hra hrc
      rfl htc hc'' (fun j _ => hT.comp i j)
    have := eq_of_lift_per (hT.valid i) (hT.valid k) hir hk hs (s := s) (t := sx)
      (by unfold Sh; omega) (by omega) (by omega)
    exact hi (hT.inj this)
  · obtain ⟨hzr, ⟨s, hs, e1⟩, htag⟩ := compl_inf_ac hT hq' ha ha3 hc hz (hT.valid k) hk hsx hxa hxc
      hzx (fun i hi => hc' i (hside i hi))
    exact eq_of_lift_rad hz hyv hzr hyr hs (t := t) (by unfold Sh; omega) (by omega) (htag ra hra)

/-- Flip data for a spoke `x` at `b` between the spokes at `a` and `c`: the new arc is the sector
base `(a, c)`. -/
theorem flipData_inf_bd {k : Fin m} (hk : SpokeLab n T (T k)) {sx : ℕ}
    (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n) (hxb : (T k).a + sx = b) :
    ∃ y t, FlipData n T k y ∧ ¬ IsRad n y ∧ (t = n ∨ t = 2 * n ∨ t = 3 * n) ∧ y.a + t = a ∧
      y.b + t = c := by
  obtain ⟨h1, h2, -, eab, ebc, ec, ea⟩ := hq
  rcases ec with h | ⟨rc, hrc⟩
  · simp at h
  rcases ea with h | ⟨ra, hra⟩
  · simp at h
  have ck := valid_coord hT k
  obtain ⟨hra1, sa, hsa, haa⟩ := sits_spoke hra
  obtain ⟨hrc1, sc, hsc, hcc⟩ := sits_spoke hrc
  obtain ⟨t, ht, ht1, ht2⟩ := exists_red (n := n) (b := a) (by omega) (by omega)
  set y : DArc := ⟨a - t, c - t, false⟩ with hy
  have hyv : DValid n y := ⟨by simp [hy]; omega, Or.inl ⟨by simp [hy]; omega, by simp [hy]; omega, rfl⟩⟩
  have hyr : ¬ IsRad n y := by unfold IsRad; simp [hy]; omega
  have hya : y.a + t = a := by simp [hy]; omega
  have hyc : y.b + t = c := by simp [hy]; omega
  have hq' : QuadD n T a b c none := ⟨h1, h2, fun w hw => by simp at hw, eab, ebc,
    Or.inr ⟨rc, hrc⟩, Or.inr ⟨ra, hra⟩⟩
  have hta : (T ra).t = (T k).t := spoke_tag hT hk.2 hra1.1 hk.1
  have htc : (T rc).t = (T k).t := spoke_tag hT hk.2 hrc1.1 hk.1
  have hside : ∀ i, (Sits n T i (a, some b) ∨ Sits n T i (b, some c) ∨ Sits n T i (c, none) ∨
      Sits n T i (a, none)) → i ≠ k := by
    rintro i hi rfl
    rcases hi with hi | hi | hi | hi
    · exact (sits_fin hi).1 hk
    · exact (sits_fin hi).1 hk
    · obtain ⟨-, s, hs, e1⟩ := sits_spoke hi; unfold Sh at hs; omega
    · obtain ⟨-, s, hs, e1⟩ := sits_spoke hi; unfold Sh at hs; omega
  refine ⟨y, t, ⟨hyv, ?_, fun i hi hc' => ?_, fun z hz hc' hzx => ?_⟩, hyr, ht, hya, hyc⟩
  · refine Or.inr (Or.inr (Or.inl ⟨hyr, hk.1, ?_⟩))
    unfold Inside; simp only [hy]
    omega
  · have hc'' := (dIncomp_symm hyv (hT.valid i)).1 hc'
    obtain ⟨hir, ⟨s, hs, e1⟩, htag⟩ := compl_inf_ac hT hq' ha ha3 hc (hT.valid i) hyv hyr ht hya hyc
      hc'' (fun j _ => hT.comp i j)
    have := eq_of_lift_rad (hT.valid i) (hT.valid k) hir hk.1 hs (s := s) (t := sx)
      (by unfold Sh; omega) (by omega) ((htag ra hra).trans hta)
    exact hi (hT.inj this)
  · obtain ⟨hzr, s, hs, e1, e2⟩ := compl_inf_bd hT hq' ha ha3 hc hz (hT.valid k) hk.1 hsx hxb hra hrc
      hta htc hzx (fun i hi => hc' i (hside i hi))
    exact eq_of_lift_per hz hyv hzr hyr hs (t := t) (by unfold Sh; omega) (by omega) (by omega)

end QuadInf

/-! ### Flip data for the two-radius configurations -/

/-- Flip data for a spoke `x` at `P` when the only other spoke class is at `a'` (`c' = a' + n`):
the new arc is the radius at `a'` with the other tag (the folded pair). -/
theorem flipData_S2 {k : Fin m} (hk : SpokeLab n T (T k)) {P a' sx : ℕ}
    (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n) (hxP : (T k).a + sx = P) (h1 : a' < P)
    (h2 : P < a' + n) (ha' : a' < 3 * n)
    (hsa : EdgeL n T (a', none)) (e1 : EdgeL n T (a', some P)) (e2 : EdgeL n T (P, some (a' + n)))
    (hno1 : ∀ p, a' < p → p < P → ¬ EdgeL n T (p, none))
    (hno2 : ∀ p, P < p → p < a' + n → ¬ EdgeL n T (p, none)) :
    ∃ r, Sits n T r (a', none) ∧ FlipData n T k ⟨(T r).a, (T r).a + n, !(T k).t⟩ := by
  rcases hsa with h | ⟨r, hr⟩
  · simp at h
  obtain ⟨hr1, sr, hsr, har⟩ := sits_spoke hr
  have ck := valid_coord hT k
  have cr := valid_coord hT r
  have hr' : Sits n T r (a' + n, none) := by
    have := sits_of_spoke hr1 (s := sr + n) (by unfold Sh at hsr ⊢; omega)
    rwa [show (T r).a + (sr + n) = a' + n by omega] at this
  have hrt : (T r).t = (T k).t := spoke_tag hT hk.2 hr1.1 hk.1
  set y : DArc := ⟨(T r).a, (T r).a + n, !(T k).t⟩ with hy
  have hyv : DValid n y := ⟨by simp [hy]; omega, Or.inr rfl⟩
  have hyr : IsRad n y := by unfold IsRad; simp [hy]
  refine ⟨r, hr, hyv, ?_, fun i hi hc => ?_, fun z hz hc hzx => ?_⟩
  · refine Or.inl ⟨hyr, hk.1, ?_, ?_⟩
    · simp only [hy]; unfold Sh at hsr; omega
    · simp only [hy]; cases (T k).t <;> simp
  · unfold DIncomp at hc
    rcases hc with ⟨-, ri, hne, ht⟩ | ⟨-, ri, hin⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · -- a radius at another point: it is the spoke `x`
      have his : SpokeLab n T (T i) := ⟨ri, hk.2⟩
      have ci := valid_coord hT i
      simp only [hy] at hne ht
      obtain ⟨s, hs, hs1, hs2⟩ : ∃ s, Sh n s ∧ a' < (T i).a + s ∧ (T i).a + s < a' + n := by
        unfold Sh at hsr
        by_cases hlt : (T r).a < (T i).a
        · exact ⟨sr, by unfold Sh; omega, by omega, by omega⟩
        · exact ⟨sr + n, by unfold Sh; omega, by omega, by omega⟩
      have he := (Or.inr ⟨i, sits_of_spoke his hs⟩ : EdgeL n T ((T i).a + s, none))
      have hP : (T i).a + s = P := by
        by_contra hne'
        rcases Nat.lt_or_gt_of_ne hne' with h | h
        · exact hno1 _ hs1 h he
        · exact hno2 _ h hs2 he
      have htt : (T i).t = (T k).t := spoke_tag hT hk.2 ri hk.1
      exact hi (hT.inj (eq_of_lift_rad (hT.valid i) (hT.valid k) ri hk.1 hs (t := sx)
        (by unfold Sh; omega) (by omega) htt))
    · exact hT.comp r i (Or.inr (Or.inl ⟨hr1.1, ri, by simpa [hy] using hin⟩))
    · exact h hyr
    · exact h hyr
  · have hcomp : ∀ i, (Sits n T i (a', some P) ∨ Sits n T i (P, some (a' + n)) ∨
        Sits n T i (a', none)) → ¬ DIncomp n z (T i) := by
      intro i hi
      refine hc i ?_
      rintro rfl
      rcases hi with hi | hi | hi
      · exact (sits_fin hi).1 hk
      · exact (sits_fin hi).1 hk
      · obtain ⟨-, s, hs, e⟩ := sits_spoke hi; unfold Sh at hs; omega
    obtain ⟨hzr, hza, hzt⟩ := compl_S2 hT hz (hT.valid k) hk.1 hsx hxP h1 h2 hr hr' hrt e1 e2 hzx
      hcomp
    have hzb : z.b = z.a + n := hzr
    refine darc_eq hza (by rw [hzb, hza]) ?_
    simp only
    cases hzt' : z.t <;> cases hkt : (T k).t <;> simp_all

/-- Flip data for a radius `x` of the folded pair at `x.a`: the new arc is the radius with the
other tag at the apex `b` of the base face `(A, b, A + n)`, `A = x.a + n`. -/
theorem flipData_S1 {k : Fin m} (hk : IsRad n (T k)) (hF : IsFolded n T) (hn : 2 ≤ n) :
    ∃ b t, n + (T k).a < b ∧ b < (T k).a + 2 * n ∧ EdgeL n T ((T k).a + n, some b) ∧
      EdgeL n T (b, some ((T k).a + 2 * n)) ∧ (t = n ∨ t = 2 * n) ∧ t ≤ b ∧ b < t + n ∧
      FlipData n T k ⟨b - t, b - t + n, !(T k).t⟩ := by
  have ck := valid_coord hT k
  have hks : ¬ SpokeLab n T (T k) := fun h => h.2 hF
  obtain ⟨a0, ha0⟩ := hF
  have e0 := folded_rad hT ha0 hk
  have hkb : (T k).b = (T k).a + n := hk
  -- the other tag
  obtain ⟨x', hx'⟩ : ∃ x', T x' = ⟨(T k).a, (T k).a + n, !(T k).t⟩ := by
    obtain ⟨⟨j0, hj0⟩, ⟨j1, hj1⟩⟩ := ha0
    rcases Bool.eq_false_or_eq_true (T k).t with h | h
    · exact ⟨j0, by rw [hj0, e0, h]; rfl⟩
    · exact ⟨j1, by rw [hj1, e0, h]; rfl⟩
  have hx'k : x' ≠ k := by
    intro e
    have := congrArg DArc.t hx'
    rw [e] at this
    simp only at this
    revert this
    cases (T k).t <;> decide
  set A := (T k).a + n with hA
  have hbase : EdgeL n T (A, some (A + n)) := Or.inr ⟨k, by
    have := sits_of_fin hks (s := n) (by unfold Sh; omega)
    rwa [hkb, show (T k).a + n + n = A + n by omega] at this⟩
  obtain ⟨b, hb1, hb2, eAb, ebA⟩ := exists_inner hT (P := A) (Q := A + n) (by omega) (by omega)
    (by omega) hbase
  obtain ⟨t, ht, ht1, ht2⟩ : ∃ t, (t = n ∨ t = 2 * n) ∧ t ≤ b ∧ b < t + n := by
    by_cases h : b < 2 * n
    · exact ⟨n, Or.inl rfl, by omega, by omega⟩
    · exact ⟨2 * n, Or.inr rfl, by omega, by omega⟩
  refine ⟨b, t, by omega, by omega, eAb, by rwa [show A + n = (T k).a + 2 * n by omega] at ebA, ht,
    ht1, ht2, ?_⟩
  set y : DArc := ⟨b - t, b - t + n, !(T k).t⟩ with hy
  have hyv : DValid n y := ⟨by simp [hy]; omega, Or.inr rfl⟩
  have hyr : IsRad n y := by unfold IsRad; simp [hy]
  refine ⟨hyv, ?_, fun i hi hc => ?_, fun z hz hc hzx => ?_⟩
  · refine Or.inl ⟨hyr, hk, ?_, ?_⟩
    · simp only [hy]; omega
    · simp only [hy]; cases (T k).t <;> simp
  · unfold DIncomp at hc
    rcases hc with ⟨-, ri, hne, htg⟩ | ⟨-, ri, hin⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · have ei := folded_rad hT ha0 ri
      have htt : (T i).t = (T k).t := by
        simp only [hy] at htg
        cases h1 : (T i).t <;> cases h2 : (T k).t <;> simp_all
      have := (valid_coord hT i).2.2.2.1.2 ri
      exact hi (hT.inj (darc_eq (by omega) (by omega) htt))
    · -- a peripheral label around `b`
      have ci := valid_coord hT i
      have hir : ¬ IsRad n (T i) := ri
      have hnk : ¬ Inside n (T k).a (T i) := fun h' => hT.comp k i (Or.inr (Or.inl ⟨hk, ri, h'⟩))
      unfold Inside at hin hnk; simp only [hy] at hin
      obtain ⟨s, hs, hs1, hs2⟩ : ∃ s, Sh n s ∧ (T i).a + s < b ∧ b < (T i).b + s := by
        rcases hin with h | h
        · exact ⟨t, by unfold Sh; omega, by omega, by omega⟩
        · exact ⟨t - n, by unfold Sh; omega, by omega, by omega⟩
      have n1 := side_nc hT (hT.valid i) hir eAb (fun j _ => hT.comp i j) hs
      have n2 := side_nc hT (hT.valid i) hir ebA (fun j _ => hT.comp i j) hs
      have := ci.2.2.2.2 ri
      have : ¬ (T i).b = (T i).a + n := fun h => ri (ci.2.2.2.1.1 h)
      unfold Sh at hs
      omega
    · exact h hyr
    · exact h hyr
  · have hcomp : ∀ i, (Sits n T i (A, some b) ∨ Sits n T i (b, some (A + n)) ∨ i = x') →
        ¬ DIncomp n z (T i) := by
      intro i hi
      refine hc i ?_
      rintro rfl
      rcases hi with hi | hi | hi
      · obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hi; unfold Sh at hs; omega
      · obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hi; unfold Sh at hs; omega
      · exact hx'k hi.symm
    obtain ⟨hzr, hzt, s, hs, hzs⟩ := compl_S1 hT hz hk hx' (s0 := n) (by omega) rfl hb1 hb2 ck.1
      eAb ebA hzx hcomp
    refine eq_of_lift_rad hz hyv hzr hyr hs (t := t) (by unfold Sh; omega) (by simp [hy]; omega) ?_
    simp only [hy]
    cases h1 : z.t <;> cases h2 : (T k).t <;> simp_all

/-! ### Every label can be flipped -/

/-- **Every label has flip data** (`n ≥ 2`): peripheral arcs (finite quadrilateral or sector base),
spokes (between two other spokes, or one of exactly two spoke classes), folded radii. -/
theorem exists_flipData (hn : 2 ≤ n) (k : Fin m) : ∃ y, FlipData n T k y := by
  have ck := valid_coord hT k
  by_cases hk : IsRad n (T k)
  · by_cases hF : IsFolded n T
    · obtain ⟨b, t, -, -, -, -, -, -, -, h⟩ := flipData_S1 hT hk hF hn
      exact ⟨_, h⟩
    · have hks : SpokeLab n T (T k) := ⟨hk, hF⟩
      obtain ⟨a', c', h1, h2, h3, h4, h5, hsa, hsc, e1, e2, hno1, hno2⟩ := exists_sector hT hks
      by_cases hc : c' < a' + n
      · have hq : QuadD n T a' ((T k).a + 2 * n) c' none :=
          ⟨by omega, by omega, fun w hw => by simp at hw, e1, e2, hsc, hsa⟩
        obtain ⟨y, -, h, -⟩ := flipData_inf_bd hT hq (by omega) (by omega) hc hks
          (sx := 2 * n) (by omega) rfl
        exact ⟨y, h⟩
      · have hc' : c' = a' + n := by omega
        subst hc'
        obtain ⟨r, -, h⟩ := flipData_S2 hT hks (sx := 2 * n) (by omega) rfl (by omega) (by omega)
          (by omega) hsa e1 e2 hno1 hno2
        exact ⟨_, h⟩
  · obtain ⟨a, b, c, d, hq, ha, hd4, hx⟩ := exists_quad_per hT hk
    have hkb := ck.2.2.2.2 hk
    have hkn : (T k).b < (T k).a + n := by
      have := ck.2.2.1; by_contra h; exact hk ((ck.2.2.2.1).1 (by omega))
    rcases d with _ | w
    · rcases hx with ⟨hxa, hxc⟩ | ⟨-, h⟩
      · obtain ⟨y, -, -, h, -⟩ := flipData_inf_ac hT hq ha (by omega) (by omega) hk (sx := 2 * n)
          (by omega) hxa hxc
        exact ⟨y, h⟩
      · simp at h
    · have hw := (hq.2.2.2.2.2.2.fin_lt hT)
      have hlt := hq.2.2.1 w rfl
      rcases hx with ⟨hxa, hxc⟩ | ⟨hxb, hxd⟩
      · obtain ⟨y, -, h, -⟩ := flipData_fin_ac hT hq ha (by omega) (by omega) hk (sx := 2 * n)
          (by omega) hxa hxc
        exact ⟨y, h⟩
      · simp only [Option.some.injEq] at hxd
        have := hq.1
        obtain ⟨y, -, h, -⟩ := flipData_fin_bd hT hq ha (by omega) (by omega) hk (sx := 2 * n)
          (by omega) hxb hxd
        exact ⟨y, h⟩

omit hT

variable (n) in
/-- The new arc of the flip at `k`: the other arc completing the remaining labels. -/
noncomputable def dflipArc (T : Fin m → DArc) (k : Fin m) : DArc :=
  if h : ∃ y, y ≠ T k ∧ IsDTri n (Function.update T k y) then h.choose else T k

variable (n) in
/-- **The flip at `k`**. -/
noncomputable def dflip (T : Fin m → DArc) (k : Fin m) : Fin m → DArc :=
  Function.update T k (dflipArc n T k)

include hT in
/-- The flip is given by any flip data. -/
theorem dflipArc_eq {k : Fin m} {y : DArc} (h : FlipData n T k y) : dflipArc n T k = y := by
  have hne : y ≠ T k := fun e => dIncomp_irrefl h.valid (by
    have := h.incomp; rw [← e] at this; exact this)
  have hex : ∃ y, y ≠ T k ∧ IsDTri n (Function.update T k y) := ⟨y, hne, h.isDTri hT⟩
  unfold dflipArc
  rw [dif_pos hex]
  exact h.eq hT hex.choose_spec.1 hex.choose_spec.2

include hT in
theorem isDTri_dflip (hn : 2 ≤ n) (k : Fin m) : IsDTri n (dflip n T k) := by
  obtain ⟨y, h⟩ := exists_flipData hT hn k
  unfold dflip; rw [dflipArc_eq hT h]; exact h.isDTri hT

include hT in
/-- **Flipping twice is the identity.** -/
theorem dflip_dflip (hn : 2 ≤ n) (k : Fin m) : dflip n (dflip n T k) k = T := by
  obtain ⟨y, h⟩ := exists_flipData hT hn k
  have e1 : dflip n T k = Function.update T k y := by unfold dflip; rw [dflipArc_eq hT h]
  have hT' := isDTri_dflip hT hn k
  rw [e1] at hT' ⊢
  obtain ⟨x, h'⟩ := exists_flipData hT' hn k
  have hne : T k ≠ Function.update T k y k := by
    rw [Function.update_self]
    intro e; exact dIncomp_irrefl (hT.valid k) (by have := h.incomp; rw [← e] at this; exact this)
  have hx : T k = x := h'.eq hT' hne (by rw [Function.update_idem, Function.update_eq_self]; exact hT)
  unfold dflip
  rw [dflipArc_eq hT' h', ← hx, Function.update_idem, Function.update_eq_self]

lemma dflip_apply_ne (T : Fin m → DArc) {k i : Fin m} (h : i ≠ k) : dflip n T k i = T i := by
  unfold dflip; rw [Function.update_of_ne h]

lemma dflip_apply_self (T : Fin m → DArc) (k : Fin m) : dflip n T k k = dflipArc n T k := by
  unfold dflip; rw [Function.update_self]

end QuiverMutation.TLP.Punctured

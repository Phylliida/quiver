import QuiverMutation.Tang.StrictPosTri
import QuiverMutation.Tang.InstanceSC2

/-!
# Strictly positive sources, part 2: the SC2 instance with negative copies and triangles (milestone SP3)

`docs/kernel-descent/journal-SP.md`; prover log `prover-logs/prover logs 33.txt`;
`docs/kernel-descent/FLAT-DECIDABILITY.md`, "Target A resolved". Built on the self-cancelling stage-2 instance
(`Tang/InstanceSC2.lean`).

* Coefficients `RSP = V4 × Bool`: the four data rows `(c, false)` and their negative copies `(c, true)`
  (`dataSP`), with coefficient block `FSP = [[F, −F], [−F, F]]` (`F = FSC2`). Every row of `CSP v X` sums to
  zero (`sum_CSP`).
* Odd distinct scales `pSP` (`2m² + 5 + 2·idx`), the scaled matrix `scale (lamG pSP) (CSP v X)`, and an
  oriented triangle of weight `16 p_f` through every coefficient (`QSPg`, `Tang/StrictPosTri.lean`).
* `xSP`: the kernel vector `P · Λ⁻¹ 𝟏` (`P = ∏ 2 p_f`), positive, with strict budgets on the main vertices.
* Gcd identification (`ident_SP`): `act ≤ K*`, coefficients `4 p_f` or `8 p_f`, private vertices `16 p_f`.
* Soundness: triangle exclusion, unscaling, restriction to the original four data rows
  (`restrict_fixG`), then SC2. Completeness: full four-vertex moves with eight coefficient rows
  (`mutEquivFixG_MSC_of_pairs` with `R = V4 × Bool`).
* **`refl_iff_mutEquivSPm`**, **`isTrivial_iff_mutEquivSP`**, **`NSP_eq : NSP rels = 4 · mTP rels + 24`**.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### Generic gcd identification for triangles on a scaled matrix -/

section GcdT

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

omit [DecidableEq α] in
lemma rowGcd_attachT_old (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (H : β → ℤ) (z : α ⊕ β)
    (hz : ∀ t, rowGcd B z ∣ attachT B H (Sum.inl z) (Sum.inr t)) :
    rowGcd (attachT B H) (Sum.inl z) = rowGcd B z := by
  apply Int.dvd_antisymm (rowGcd_nonneg _ _) (rowGcd_nonneg _ _)
  · exact dvd_rowGcd fun y => by simpa using rowGcd_dvd (attachT B H) (Sum.inl z) (Sum.inl y)
  · refine dvd_rowGcd fun y => ?_
    rcases y with y | t
    · simpa using rowGcd_dvd B z y
    · exact hz t

lemma rowGcd_attachT_priv (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) {H : β → ℤ} (hH : ∀ f, 0 < H f) (f : β)
    (b : Bool) : rowGcd (attachT B H) (Sum.inr (f, b)) = H f := by
  obtain ⟨ε, hε, h⟩ := triRows_attachT B H f
  have hrow : ∀ y, attachT B H (Sum.inr (f, b)) y =
      (if y = Sum.inl (Sum.inr f) then (if b then ε else -ε) * H f
        else if y = Sum.inr (f, !b) then (if b then -ε else ε) * H f else 0) := by
    intro y; cases b
    · rw [(h y).1]; simp
    · rw [(h y).2]; simp
  apply Int.dvd_antisymm (rowGcd_nonneg _ _) (hH f).le
  · have := rowGcd_dvd (attachT B H) (Sum.inr (f, b)) (Sum.inl (Sum.inr f))
    rw [hrow, if_pos rfl] at this
    rcases hε with rfl | rfl <;> cases b <;> simpa using this
  · refine dvd_rowGcd fun y => ?_
    rw [hrow]
    split_ifs <;> simp

/-- **Gcd identification.** -/
theorem ident_attachT {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ} {Kst : ℕ}
    (hB : RowHypS B Kst p) (hB' : RowHypS B' Kst p) (hinj : Function.Injective p)
    (hbig : ∀ f, Kst < 4 * p f) (hodd : ∀ f, Odd (p f))
    {ks : List ((α ⊕ β) ⊕ (β × Bool))} {π : Equiv.Perm ((α ⊕ β) ⊕ (β × Bool))}
    (h : gmutateSeq ks (attachT (scale (lamG p) B) fun f => 16 * (p f : ℤ)) =
      grelabel π (attachT (scale (lamG p) B') fun f => 16 * (p f : ℤ))) :
    (∀ f, π (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f)) ∧
      (∀ f b, ∃ b', π (Sum.inr (f, b)) = Sum.inr (f, b')) := by
  have hp0 : ∀ f, 0 < p f := fun f => by obtain ⟨r, hr⟩ := hodd f; omega
  have hg := rowGcd_of_gmutateSeq_eq h
  have hH : ∀ f, (0 : ℤ) < 16 * (p f : ℤ) := fun f => by have := hp0 f; omega
  -- the three kinds of rows
  have gA : ∀ {C : Matrix (α ⊕ β) (α ⊕ β) ℤ}, RowHypS C Kst p → ∀ a,
      0 < rowGcd (attachT (scale (lamG p) C) fun f => 16 * (p f : ℤ)) (Sum.inl (Sum.inl a)) ∧
      rowGcd (attachT (scale (lamG p) C) fun f => 16 * (p f : ℤ)) (Sum.inl (Sum.inl a)) ≤ Kst := by
    intro C hC a
    rw [rowGcd_attachT_old _ _ _ (fun t => by simp)]
    exact rowGcd_scale_act hC a
  have gF : ∀ {C : Matrix (α ⊕ β) (α ⊕ β) ℤ}, RowHypS C Kst p → ∀ f,
      rowGcd (attachT (scale (lamG p) C) fun f => 16 * (p f : ℤ)) (Sum.inl (Sum.inr f)) = 4 * (p f : ℤ) ∨
      rowGcd (attachT (scale (lamG p) C) fun f => 16 * (p f : ℤ)) (Sum.inl (Sum.inr f)) = 8 * (p f : ℤ) := by
    intro C hC f
    have h48 := rowGcd_scale_frozen hC hp0 f
    rw [rowGcd_attachT_old]
    · exact h48
    · intro t
      rw [attachT_fp]
      unfold triE
      have hd : rowGcd (scale (lamG p) C) (Sum.inr f) ∣ 16 * (p f : ℤ) := by
        rcases h48 with h3 | h3 <;> rw [h3]
        · exact ⟨4, by ring⟩
        · exact ⟨2, by ring⟩
      split_ifs
      · exact (dvd_neg).2 hd
      · exact hd
      · exact dvd_zero _
  have gP : ∀ (C : Matrix (α ⊕ β) (α ⊕ β) ℤ) f b,
      rowGcd (attachT (scale (lamG p) C) fun f => 16 * (p f : ℤ)) (Sum.inr (f, b)) = 16 * (p f : ℤ) :=
    fun C f b => rowGcd_attachT_priv _ hH f b
  refine ⟨fun f => ?_, fun f b => ?_⟩
  · have e := hg (Sum.inl (Sum.inr f))
    obtain ⟨r, hr⟩ := hodd f
    rcases hπ : π (Sum.inl (Sum.inr f)) with (a | f') | ⟨f', b'⟩
    · exfalso
      rw [hπ] at e
      have h1 := (gA hB' a).2
      have h2 := hbig f
      rcases gF hB f with h3 | h3 <;> rw [h3] at e <;> omega
    · rw [hπ] at e
      obtain ⟨r', hr'⟩ := hodd f'
      have hpp : p f = p f' := by
        rcases gF hB f with h3 | h3 <;> rcases gF hB' f' with h4 | h4 <;> rw [h3, h4] at e <;> omega
      rw [hinj hpp]
    · exfalso
      rw [hπ, gP] at e
      obtain ⟨r', hr'⟩ := hodd f'
      rcases gF hB f with h3 | h3 <;> rw [h3] at e <;> omega
  · have e := hg (Sum.inr (f, b))
    rw [gP] at e
    obtain ⟨r, hr⟩ := hodd f
    rcases hπ : π (Sum.inr (f, b)) with (a | f') | ⟨f', b'⟩
    · exfalso
      rw [hπ] at e
      have h1 := (gA hB' a).2
      have h2 := hbig f
      omega
    · exfalso
      rw [hπ] at e
      obtain ⟨r', hr'⟩ := hodd f'
      rcases gF hB' f' with h4 | h4 <;> rw [h4] at e <;> omega
    · rw [hπ, gP] at e
      have hpp : p f = p f' := by omega
      exact ⟨b', by rw [hinj hpp]⟩

end GcdT

/-! ### The coefficient rows and block -/

/-- `±1` (`true ↦ −1`). -/
def sgnB (b : Bool) : ℤ := if b then -1 else 1

@[simp] lemma sgnB_false : sgnB false = 1 := rfl
@[simp] lemma sgnB_true : sgnB true = -1 := rfl

/-- The coefficients: data rows `(c, false)` and negative copies `(c, true)`. -/
abbrev RSP := V4 × Bool

/-- The coefficient rows: `± X c`. -/
def dataSP {m : ℕ} (X : V4 → Fin m × Bool → ℤ) : RSP → Fin m × Bool → ℤ := fun c i => sgnB c.2 * X c.1 i

/-- The coefficient block `[[F, −F], [−F, F]]`. -/
def FSP : Matrix (Empty ⊕ RSP) (Empty ⊕ RSP) ℤ := fun f g => match f, g with
  | Sum.inr c, Sum.inr c' => sgnB c.2 * sgnB c'.2 * FSC2 (Sum.inr c.1) (Sum.inr c'.1)
  | _, _ => 0

@[simp] lemma FSP_inr_inr (c c' : RSP) :
    FSP (Sum.inr c) (Sum.inr c') = sgnB c.2 * sgnB c'.2 * FSC2 (Sum.inr c.1) (Sum.inr c'.1) := rfl

lemma FSP_skew (f g : Empty ⊕ RSP) : FSP g f = -FSP f g := by
  rcases f with e | c
  · exact e.elim
  rcases g with e | c'
  · exact e.elim
  simp only [FSP_inr_inr, FSC2_skew (Sum.inr c.1) (Sum.inr c'.1)]; ring

/-- The index of a coefficient (`0, …, 7`). -/
def idx8 (c : RSP) : ℕ := 4 * (if c.2 then 1 else 0) + (2 * c.1.1.val + c.1.2.val)

/-- The odd coefficient scales `2m² + 5 + 2 idx`. -/
def pSP (m : ℕ) : Empty ⊕ RSP → ℕ
  | Sum.inl e => e.elim
  | Sum.inr c => 2 * (m * m) + 5 + 2 * idx8 c

section Scales

variable {m : ℕ}

lemma pSP_injective : Function.Injective (pSP m) := by
  intro f g h
  rcases f with e | ⟨⟨c1, c2⟩, s⟩
  · exact e.elim
  rcases g with e | ⟨⟨c1', c2'⟩, s'⟩
  · exact e.elim
  simp only [pSP, idx8] at h
  have := c1.2; have := c2.2; have := c1'.2; have := c2'.2
  have hs : s = s' := by cases s <;> cases s' <;> simp at h ⊢ <;> omega
  subst hs
  rw [Fin.ext (by cases s <;> simp at h <;> omega : c1.val = c1'.val),
    Fin.ext (by cases s <;> simp at h <;> omega : c2.val = c2'.val)]

lemma pSP_odd (f : Empty ⊕ RSP) : Odd (pSP m f) := by
  rcases f with e | c
  · exact e.elim
  exact ⟨m * m + 2 + idx8 c, by simp only [pSP]; ring⟩

lemma pSP_big (f : Empty ⊕ RSP) : KstQ m < 4 * pSP m f := by
  rcases f with e | c
  · exact e.elim
  simp only [pSP, KstQ]; omega

lemma pSP_pos (f : Empty ⊕ RSP) : 0 < pSP m f := by
  obtain ⟨r, hr⟩ := pSP_odd (m := m) f; omega

end Scales

/-! ### The old matrix with copies -/

section Old

variable {m : ℕ} (v : Fin m → V4 → ℤ)

/-- The old matrix with copies. -/
def CSP (X : V4 → Fin m × Bool → ℤ) : Matrix (ISC (Fin m × Bool) Empty RSP) (ISC (Fin m × Bool) Empty RSP) ℤ :=
  MSC (EmatQ v) (noMark m) (dataSP X) FSP

variable {v}

theorem rowHypS_CSP (hv : FrameHyp m v) (X : V4 → Fin m × Bool → ℤ) :
    RowHypS (CSP v X) (KstQ m) (pSP m) where
  skew := MSC_skew (ehyp_EmatQ v hv).skew _ _ FSP_skew
  even x y := by
    have hE := (ehyp_EmatQ v hv).even
    rcases x with a | (e | c)
    · rcases y with b | (e | c)
      · exact (hE a.1 b.1).mul_left _
      · exact e.elim
      · simp only [CSP, MSC_mf, frSC_inr, even_neg]; exact ⟨dataSP X c a.1, by ring⟩
    · exact e.elim
    · rcases y with b | (e | c')
      · simp only [CSP, MSC_fm, frSC_inr]; exact ⟨dataSP X c b.1, by ring⟩
      · exact e.elim
      · refine ⟨sgnB c.2 * sgnB c'.2 * Int.sign (dIdx c'.1 - dIdx c.1), ?_⟩
        simp only [CSP, MSC_ff, FSP_inr_inr, FSC2_inr_inr]; ring
  act x := by
    obtain ⟨t, ht0, ht⟩ := EmatQ_small hv x.1
    refine ⟨(t, false), ?_, ?_⟩
    · simp only [CSP, MSC_mm]
      rw [← abs_ne_zero, abs_B0]; exact abs_ne_zero.2 ht0
    · simp only [CSP, MSC_mm]; rw [abs_B0]; simp only [KstQ]; push_cast; exact ht
  fr f := by
    rcases f with e | ⟨c, s⟩
    · exact e.elim
    obtain ⟨g, h, hg, hh, hgh⟩ := FSC2_partner c
    refine ⟨Sum.inr (g, s), Sum.inr (h, s), ?_, ?_, ?_, pSP_odd _⟩
    · simp only [CSP, MSC_ff, FSP_inr_inr, abs_mul]
      cases s <;> simp only [sgnB_true, sgnB_false, abs_neg, abs_one, one_mul] <;> exact hg
    · simp only [CSP, MSC_ff, FSP_inr_inr, abs_mul]
      cases s <;> simp only [sgnB_true, sgnB_false, abs_neg, abs_one, one_mul] <;> exact hh
    · simp only [pSP, idx8]
      omega

/-- **Every row sums to zero.** -/
theorem sum_CSP {X : V4 → Fin m × Bool → ℤ} (hX : ∀ c i, X c (i, true) = -X c (i, false))
    (x : ISC (Fin m × Bool) Empty RSP) : ∑ y, CSP v X x y = 0 := by
  rw [Fintype.sum_sum_type]
  rcases x with a | (e | c)
  · simp only [CSP, MSC_mm, MSC_mf]
    rw [sum_B0_row, zero_add, Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
    simp only [frSC_inr, dataSP]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Fintype.sum_bool]; simp only [sgnB_true, sgnB_false]; ring
  · exact e.elim
  · have h1 : ∑ a, CSP v X (Sum.inr (Sum.inr c)) (Sum.inl a) = 0 := by
      rw [Fintype.sum_prod_type]
      simp only [CSP, MSC_fm, frSC_inr, Fintype.sum_bool]
      rw [sum_finBool]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [dataSP]
      rw [hX c.1 i]; ring
    rw [h1, zero_add, Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
    simp only [CSP, MSC_ff, FSP_inr_inr]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c' _ => ?_
    rw [Fintype.sum_bool]; simp only [sgnB_true, sgnB_false]; ring

end Old

/-! ### The kernel vector -/

section Kernel

variable {m : ℕ} {v : Fin m → V4 → ℤ}

/-- The common value `P = ∏ 2 p_f`. -/
def PSP (m : ℕ) : ℤ := ∏ f : Empty ⊕ RSP, 2 * (pSP m f : ℤ)

lemma PSP_pos : 0 < PSP m := Finset.prod_pos fun f _ => by have := pSP_pos (m := m) f; omega

lemma lam_dvd_PSP (f : Empty ⊕ RSP) : 2 * (pSP m f : ℤ) ∣ PSP m :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ f)

/-- The kernel vector `P Λ⁻¹ 𝟏`. -/
def xSP (m : ℕ) : ISC (Fin m × Bool) Empty RSP → ℤ := fun z => match z with
  | Sum.inl _ => PSP m
  | Sum.inr f => PSP m / (2 * (pSP m f : ℤ))

lemma lam_xSP (z : ISC (Fin m × Bool) Empty RSP) : lamG (pSP m) z * xSP m z = PSP m := by
  rcases z with a | f
  · simp [xSP]
  · simp only [lamG_inr, xSP]; exact Int.mul_ediv_cancel' (lam_dvd_PSP f)

lemma xSP_pos (z : ISC (Fin m × Bool) Empty RSP) : 0 < xSP m z := by
  have h := lam_xSP (m := m) z
  have hl := lamG_pos (α := Kp (Fin m × Bool)) (pSP_pos (m := m)) z
  have hP := PSP_pos (m := m)
  by_contra hn
  push_neg at hn
  nlinarith

theorem scale_mulVec_xSP {X : V4 → Fin m × Bool → ℤ} (hX : ∀ c i, X c (i, true) = -X c (i, false)) :
    scale (lamG (pSP m)) (CSP v X) *ᵥ xSP m = 0 := by
  funext z
  simp only [mulVec, dotProduct, scale_apply, Pi.zero_apply]
  have : ∀ y, lamG (pSP m) z * lamG (pSP m) y * CSP v X z y * xSP m y =
      lamG (pSP m) z * PSP m * CSP v X z y := fun y => by
    rw [← lam_xSP (m := m) y]; ring
  simp only [this, ← Finset.mul_sum, sum_CSP hX, mul_zero]

lemma pos_mul_left' {l c : ℤ} (hl : 0 ≤ l) : pos (l * c) = l * pos c := by
  unfold pos; rw [mul_max_of_nonneg _ _ hl, mul_zero]

theorem budget_xSP {X : V4 → Fin m × Bool → ℤ} (hv : FrameHyp m v) (a : Kp (Fin m × Bool)) :
    2 * xSP m (Sum.inl a) < budget (scale (lamG (pSP m)) (CSP v X)) (xSP m) (Sum.inl a) := by
  have hP := PSP_pos (m := m)
  have hb : ∀ y, pos (scale (lamG (pSP m)) (CSP v X) (Sum.inl a) y) * xSP m y =
      PSP m * pos (CSP v X (Sum.inl a) y) := by
    intro y
    have hl := lamG_pos (α := Kp (Fin m × Bool)) (pSP_pos (m := m)) y
    rw [scale_apply, lamG_inl, one_mul, pos_mul_left' hl.le, ← lam_xSP (m := m) y]
    ring
  have hm : 2 < ∑ b, pos (CSP v X (Sum.inl a) (Sum.inl b)) := by
    simp only [CSP, MSC_mm]
    rw [sum_pos_B0_row]
    exact (ehyp_EmatQ v hv).budget a.1
  have hf : 0 ≤ ∑ f, pos (CSP v X (Sum.inl a) (Sum.inr f)) :=
    Finset.sum_nonneg fun f _ => pos_nonneg _
  have he : budget (scale (lamG (pSP m)) (CSP v X)) (xSP m) (Sum.inl a) =
      PSP m * (∑ b, pos (CSP v X (Sum.inl a) (Sum.inl b)) + ∑ f, pos (CSP v X (Sum.inl a) (Sum.inr f))) := by
    simp only [budget, hb, ← Finset.mul_sum, Fintype.sum_sum_type]
  rw [he]
  show 2 * PSP m < _
  nlinarith

end Kernel

/-! ### Restriction to the four original data rows -/

section Restrict

variable {m : ℕ} {v : Fin m → V4 → ℤ}

/-- The embedding of SC2's indices (drop the copies). -/
def phiSP (m : ℕ) : ISC2 m ↪ ISC (Fin m × Bool) Empty RSP where
  toFun z := match z with
    | Sum.inl a => Sum.inl a
    | Sum.inr (Sum.inl e) => e.elim
    | Sum.inr (Sum.inr c) => Sum.inr (Sum.inr (c, false))
  inj' := by
    intro x y h
    rcases x with a | (e | c) <;> rcases y with b | (e' | c')
    all_goals first | exact e.elim | exact e'.elim | skip
    · simp at h; rw [h]
    · simp at h
    · simp at h
    · simp at h; rw [h]

lemma CSP_submatrix (X : V4 → Fin m × Bool → ℤ) :
    (CSP v X).submatrix (phiSP m) (phiSP m) = MSC (EmatQ v) (noMark m) X FSC2 := by
  ext x y
  rcases x with a | (e | c)
  · rcases y with b | (e | c')
    · rfl
    · exact e.elim
    · simp [phiSP, CSP, dataSP]
  · exact e.elim
  · rcases y with b | (e | c')
    · simp [phiSP, CSP, dataSP]
    · exact e.elim
    · simp [phiSP, CSP]

theorem restrict_fixG {X Y : V4 → Fin m × Bool → ℤ} (h : MutEquivFixG (CSP v X) (CSP v Y)) :
    MutEquivFixG (MSC (EmatQ v) (noMark m) X FSC2) (MSC (EmatQ v) (noMark m) Y FSC2) := by
  obtain ⟨ks, π, hks⟩ := h
  refine ⟨ks, π, ?_⟩
  have h1 := congrArg (fun M => M.submatrix (phiSP m) (phiSP m)) hks
  simp only at h1
  have hw : (ks.map (Sum.inl : Kp (Fin m × Bool) → ISC (Fin m × Bool) Empty RSP)) =
      (ks.map (Sum.inl : Kp (Fin m × Bool) → ISC2 m)).map (phiSP m) := by
    rw [List.map_map]; rfl
  rw [hw, gmutateSeq_submatrix, CSP_submatrix] at h1
  rw [h1, ← CSP_submatrix Y]
  ext x y
  have hc : ∀ z, phiSP m ((π.sumCongr 1) z) = (π.sumCongr 1) (phiSP m z) := by
    intro z; rcases z with a | (e | c)
    · rfl
    · exact e.elim
    · rfl
  simp only [submatrix_apply, grelabel_apply, hc]

end Restrict

/-! ### The final matrix and the main equivalence -/

section Final

variable {m : ℕ} (v : Fin m → V4 → ℤ)

/-- The triangle weights `16 p_f`. -/
def HSP (m : ℕ) : Empty ⊕ RSP → ℤ := fun f => 16 * (pSP m f : ℤ)

/-- The final index type. -/
abbrev ISP (m : ℕ) := ISC (Fin m × Bool) Empty RSP ⊕ ((Empty ⊕ RSP) × Bool)

instance instDecidableEqISCSP (m : ℕ) : DecidableEq (ISC (Fin m × Bool) Empty RSP) := instDecidableEqSum

instance instDecidableEqISP (m : ℕ) : DecidableEq (ISP m) := instDecidableEqSum

/-- The final matrix on `ISP m`. -/
def QSPg (X : V4 → Fin m × Bool → ℤ) : Matrix (ISP m) (ISP m) ℤ :=
  attachT (scale (lamG (pSP m)) (CSP v X)) (HSP m)

/-- The size (the literal arithmetic expression of `eSP`'s type). -/
def NSPof (m : ℕ) : ℕ := m * 2 * 2 + (0 + 2 * 2 * 2) + (0 + 2 * 2 * 2) * 2

/-- **The size**: `4 m + 24`. -/
theorem NSPof_eq (m : ℕ) : NSPof m = 4 * m + 24 := by unfold NSPof; ring

/-- The coefficients numbered. -/
def eβSP : Empty ⊕ RSP ≃ Fin (0 + 2 * 2 * 2) :=
  (Equiv.sumCongr (Equiv.equivOfIsEmpty Empty (Fin 0))
    ((Equiv.prodCongr eV4T finTwoEquiv.symm).trans finProdFinEquiv)).trans finSumFinEquiv

/-- The numbering `ISP m ≃ Fin (NSPof m)` (computable). -/
def eSP (m : ℕ) : ISP m ≃ Fin (NSPof m) :=
  (Equiv.sumCongr ((Equiv.sumCongr (eKpTm m) eβSP).trans finSumFinEquiv)
    ((Equiv.prodCongr eβSP finTwoEquiv.symm).trans finProdFinEquiv)).trans finSumFinEquiv

/-- **The strictly positive quiver** for the normals `v` with data rows `X` (computable). -/
def quiverSPm (X : V4 → Fin m × Bool → ℤ) : Mat (NSPof m) :=
  Matrix.reindex (eSP m) (eSP m) (QSPg v X)

variable {v}

lemma HSP_gt (f : Empty ⊕ RSP) : 2 < HSP m f := by
  have := pSP_pos (m := m) f; simp only [HSP]; omega

lemma HSP_even (f : Empty ⊕ RSP) : Even (HSP m f) := ⟨8 * (pSP m f : ℤ), by simp only [HSP]; ring⟩

theorem QSPg_skew (hv : FrameHyp m v) (X : V4 → Fin m × Bool → ℤ) : GIsSkew (QSPg v X) :=
  attachT_skew (scale_skew (rowHypS_CSP hv X).skew _) _

theorem QSPg_even (hv : FrameHyp m v) (X : V4 → Fin m × Bool → ℤ) (x y : ISP m) : Even (QSPg v X x y) :=
  attachT_even (scale_even (rowHypS_CSP hv X).even _) HSP_even x y

/-- (⟸) Full moves carry the copies along. -/
theorem mutEquivFixG_CSP_of_refl (hv : FrameHyp m v) {L : Matrix V4 V4 ℤ} (l : List (Fin m))
    (hl : (l.map fun i => refl (v i)).prod = L) :
    MutEquivFixG (CSP v fun a => fRow v (Pi.single a 1)) (CSP v fun a => fRow v (L *ᵥ Pi.single a 1)) := by
  have hE := ehyp_EmatQ v hv
  have hD : Dof (EmatQ v) = DmatQ v := (DmatQ_eq_Dof v hv).symm
  have hd : ∀ (Z : V4 → Fin m × Bool → ℤ) (c : RSP),
      dataSP Z c = if c.2 then -Z c.1 else Z c.1 := by
    intro Z c; funext i; rcases c with ⟨c, s⟩; cases s <;> simp [dataSP]
  refine mutEquivFixG_MSC_of_pairs hE.skew EmatQ_blk noMark_mateAnti (fun e => e.elim) FSP_skew
    (fun l' c i => ?_) l.reverse (fun c => ?_)
  · rw [hd]
    split_ifs
    · rw [rowAct_neg, Pi.neg_apply, Pi.neg_apply, neg_inj, hD,
        FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ v hv)]
      exact fRow_anti v _ i
    · rw [hD, FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ v hv)]
      exact fRow_anti v _ i
  · rw [hd, hd]
    split_ifs
    · rw [rowAct_neg, hD, FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ v hv), List.reverse_reverse, hl]
    · rw [hD, FrameG.rowAct_flatMap_pairOf_fRowG (dhyp_DmatQ v hv), List.reverse_reverse, hl]

/-- **Membership in the reflection monoid as mutation equivalence of the strictly positive quivers.** -/
theorem refl_iff_mutEquivSPm (hv : FrameHyp m v) (hm : Even m) (hm3 : 3 ≤ m)
    (hv4 : ∀ i q, ((v i q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4)) (L L' : Matrix V4 V4 ℤ)
    (h1 : L * L' = 1) (h2 : L' * L = 1) (hL4 : red4 L = 1) :
    (∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L) ↔
      MutEquiv (quiverSPm v fun a => fRow v (Pi.single a 1))
        (quiverSPm v fun a => fRow v (L *ᵥ Pi.single a 1)) := by
  set X : V4 → Fin m × Bool → ℤ := fun a => fRow v (Pi.single a 1) with hX
  set Y : V4 → Fin m × Bool → ℤ := fun a => fRow v (L *ᵥ Pi.single a 1) with hY
  have hp0 : ∀ f, 0 < pSP m f := pSP_pos
  rw [quiverSPm, quiverSPm, mutEquiv_reindex_iff]
  constructor
  · rintro ⟨l, hl⟩
    exact gMutEquiv_attachT_of_fixG _
      ((mutEquivFixG_scale_iff hp0 _ _).2 (mutEquivFixG_CSP_of_refl hv l hl))
  · rintro ⟨ks, π, h⟩
    obtain ⟨hfix, htri⟩ := ident_attachT (rowHypS_CSP hv X) (rowHypS_CSP hv Y) pSP_injective
      pSP_big pSP_odd h
    have hfixG := mutEquivFixG_of_attachT HSP_gt HSP_even (scale_skew (rowHypS_CSP hv X).skew _)
      (scale_even (rowHypS_CSP hv X).even _) (scale_skew (rowHypS_CSP hv Y).skew _) xSP_pos
      (scale_mulVec_xSP (fun c i => fRow_anti v _ i)) (budget_xSP hv) h hfix htri
    have h4 := restrict_fixG ((mutEquivFixG_scale_iff hp0 _ _).1 hfixG)
    apply (refl_iff_mutEquivSC2m v hv hm hm3 hv4 L L' h1 h2 hL4).2
    rw [quiverOfSC2m, quiverOfSC2m, mutEquiv_reindex_iff]
    have hp2 : ∀ f, 0 < p2 m f := fun f => by obtain ⟨r, hr⟩ := p2_odd (m := m) f; omega
    obtain ⟨ks', π', hk⟩ := (mutEquivFixG_scale_iff hp2 _ _).2 h4
    exact ⟨ks'.map Sum.inl, π'.sumCongr 1, hk⟩

end Final

/-! ### The instance of a presentation -/

section T1

variable {k : ℕ} (ρ : LetterRep k) (rels : List (WordProblem.Word (k + 1)))

/-- The size of the strictly positive instance. -/
def NSP : ℕ := NSPof (mTP rels)

/-- The strictly positive quiver of the presentation with data rows `d` (computable). -/
def quiverSP (d : V4 → KTP rels → ℤ) : Mat (NSP rels) := quiverSPm (ρ.vTP rels) d

/-- **Tang's reduction with a strictly positive source**, for the presentation `rels` on `k + 1` generators
and any letter representation `ρ`. -/
theorem isTrivial_iff_mutEquivSP (u : WordProblem.Word (k + 1)) :
    WordProblem.IsTrivial rels u ↔
      MutEquiv (quiverSP ρ rels (XTP ρ rels)) (quiverSP ρ rels (YTP ρ rels u)) := by
  rw [ρ.isTrivial_iff_reflP rels u]
  exact refl_iff_mutEquivSPm (ρ.frameHyp_vTP rels) (mTP_even rels)
    (by have := mTP_ge rels; omega) (vTP_mod4 ρ rels) _ _ (ρ.LTP_mul_inv rels u)
    (ρ.LTP_inv_mul rels u) (LTP_mod4 ρ rels u)

/-- **The size**: `4 · mTP + 24`. -/
theorem NSP_eq : NSP rels = 4 * mTP rels + 24 := NSPof_eq _

/-- The size in terms of the SC2 size: `NSP = NSC2 + 20`. -/
theorem NSP_eq_NSC2 : NSP rels = NSC2 rels + 20 := by
  have := NSP_eq rels; have := NSC2_eq rels; omega

end T1

end Tang

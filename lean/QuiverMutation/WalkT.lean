import QuiverMutation.GenPSet

/-!
# The axis walk without representation theory

A port of `Walk.lean` (and the flip lemmas of `Intermediate.lean`) from a derived model to the
combinatorial transjective component: `u = tu`, classes `tclass`, positive systems `PSetT`. The
inputs that used representation theory are now `tu_arrow` (Corollary 1.2), `slice_pset'` (Lemma 3.2
and Theorem 2) and `perron_regular'`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B : Mat n}

namespace TF

lemma tu_succ_gt (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    (x : ℤ × Fin n) : tu sd x < tu sd (x.1 + 1, x.2) := by
  rw [tu_succ hskew hup sd]
  have := tu_pos hskew hup sd x
  have h1 : 1 < sd.ρ ^ 2 := by nlinarith [sd.one_lt]
  nlinarith

/-- `S'_J = S'_{u₋} ∪ J`. -/
def SJ (sd : SpectralData B) (um : ℝ) (J : Set (ℤ × Fin n)) : Set (ℤ × Fin n) :=
  {x | tu sd x < um} ∪ J


/-- `P_{S' ∪ {x₀}}` and `P_{S'}` differ only in the sign of `[x₀]`. -/
lemma pset_flip (hskew : IsSkew B) {S' : Set (ℤ × Fin n)} {x0 : ℤ × Fin n} (hx0 : x0 ∉ S')
    {w' : Mat n} (hw' : IsW (cartan B) w') (hP' : WPos B w' = PSetT B S') (v : Vec n) :
    v ∈ PSetT B S' ↔ (v ∈ PSetT B (insert x0 S') ∧ v ≠ tclass B x0.1 x0.2) ∨
      v = -tclass B x0.1 x0.2 := by
  have hneg : -tclass B x0.1 x0.2 ∈ PSetT B S' := Or.inr (Or.inr ⟨x0, hx0, rfl⟩)
  constructor
  · intro hv
    by_cases hv0 : v = -tclass B x0.1 x0.2
    · exact Or.inr hv0
    left
    refine ⟨?_, fun h => ?_⟩
    · rcases hv with ⟨x, hx, rfl⟩ | h | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, Set.mem_insert_of_mem _ hx, rfl⟩
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨x, fun hx' => ?_, rfl⟩)
        rcases hx' with rfl | hx'
        · exact hv0 rfl
        · exact hx hx'
    · subst h
      rw [← hP'] at hv hneg
      exact wPos_not_neg hskew hw' hv hneg
  · rintro (⟨hv, hne⟩ | rfl)
    · rcases hv with ⟨x, hx, rfl⟩ | h | ⟨x, hx, rfl⟩
      · rcases hx with rfl | hx
        · exact absurd rfl hne
        · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨x, fun h => hx (Set.mem_insert_of_mem _ h), rfl⟩)
    · exact hneg


/-- `P_{S' ∪ {x₀}}` in terms of `P_{S'}`: it differs only in the sign of `[x₀]`. -/
lemma pset_flip' (hskew : IsSkew B) {S' : Set (ℤ × Fin n)} {x0 : ℤ × Fin n} (hx0 : x0 ∉ S')
    {w : Mat n} (hw : IsW (cartan B) w) (hP : WPos B w = PSetT B (insert x0 S')) (v : Vec n) :
    v ∈ PSetT B (insert x0 S') ↔ (v ∈ PSetT B S' ∧ v ≠ -tclass B x0.1 x0.2) ∨
      v = tclass B x0.1 x0.2 := by
  have hpos : tclass B x0.1 x0.2 ∈ PSetT B (insert x0 S') := Or.inl ⟨x0, Set.mem_insert _ _, rfl⟩
  constructor
  · intro hv
    by_cases hv0 : v = tclass B x0.1 x0.2
    · exact Or.inr hv0
    left
    refine ⟨?_, fun h => ?_⟩
    · rcases hv with ⟨x, hx, rfl⟩ | h | ⟨x, hx, rfl⟩
      · rcases hx with rfl | hx
        · exact absurd rfl hv0
        · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨x, fun h => hx (Set.mem_insert_of_mem _ h), rfl⟩)
    · subst h
      rw [← hP] at hv hpos
      exact wPos_not_neg hskew hw hv (by rwa [neg_neg])
  · rintro (⟨hv, hne⟩ | rfl)
    · rcases hv with ⟨x, hx, rfl⟩ | h | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, Set.mem_insert_of_mem _ hx, rfl⟩
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨x, fun hx' => ?_, rfl⟩)
        rcases hx' with rfl | hx'
        · exact hne rfl
        · exact hx hx'
    · exact hpos

/-- **The standard chamber**: `P_{x₁ ≤ 0} = Δ⁺`. -/
theorem pset_standard (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) : PSetT B {x | x.1 ≤ 0} = WPos B 1 := by
  rw [slice_pset' hskew hup hconn hwild (isSection_zero B) (secFrame_zero hskew hup)]
  rfl

/-- Level sets `{X ∈ T : u(X) < u*} ∪ J` with `J ⊆ {u = u*}`. -/
def IsLevel (sd : SpectralData B) (S' : Set (ℤ × Fin n)) : Prop :=
  ∃ ustar : ℝ, 0 < ustar ∧ ∃ J : Set (ℤ × Fin n), (∀ x ∈ J, tu sd x = ustar) ∧
    S' = SJ sd ustar J

/-- The walk state: `Γ` is the simple system (in some order) of the chamber `P_{S'}` of a level
set `S'`. -/
def WState (sd : SpectralData B) (Γ : Fin n → Vec n) (S' : Set (ℤ × Fin n)) : Prop :=
  IsLevel sd S' ∧ ∃ (w : Mat n) (τ : Equiv.Perm (Fin n)), IsW (cartan B) w ∧
    WPos B w = PSetT B S' ∧ ∀ i, Γ i = w *ᵥ simple (τ i)

section Main

variable (sd : SpectralData B) (hskew : IsSkew B) (hup : UpperLabelled B)
include hskew hup

lemma uT_strictMono {m m' : ℤ} (hm : m < m') (i : Fin n) : tu sd (m, i) < tu sd (m', i) := by
  refine lt_of_le_of_lt (tu_mono hskew hup sd (show m ≤ m' - 1 by omega) i) ?_
  have := tu_succ_gt hskew hup sd (m' - 1, i)
  simpa using this

lemma finite_uT_Icc {c d : ℝ} (hc : 0 < c) :
    {x : ℤ × Fin n | c ≤ tu sd x ∧ tu sd x ≤ d}.Finite := by
  obtain ⟨M0, hM0⟩ := tlevel_lt hskew hup sd hc
  obtain ⟨M1, hM1⟩ := tlevel_gt hskew hup sd d
  refine ((Set.finite_Icc (M0 + 1) M1).prod (Set.finite_univ (α := Fin n))).subset ?_
  rintro x ⟨h1, h2⟩
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
  constructor
  · by_contra h; push Not at h; have := hM0 x (by omega); linarith
  · by_contra h; push Not at h; have := hM1 x h.le; linarith

lemma exists_min_compl {S' : Set (ℤ × Fin n)} (h : IsLevel sd S') :
    ∃ y ∉ S', ∀ z ∉ S', tu sd y ≤ tu sd z := by
  classical
  obtain ⟨ustar, hus, J, hJ, rfl⟩ := h
  obtain ⟨M1, hM1⟩ := tlevel_gt hskew hup sd ustar
  have hout : ∀ z, ustar < tu sd z → z ∉ SJ sd ustar J := by
    rintro z hz (h | h)
    · simp only [Set.mem_setOf_eq] at h; linarith
    · rw [hJ z h] at hz; exact lt_irrefl _ hz
  have hout' : ∀ z, z ∉ SJ sd ustar J → ustar ≤ tu sd z := fun z hz => by
    by_contra h; push Not at h; exact hz (Or.inl h)
  set z0 : ℤ × Fin n := (M1, ⟨0, pos_of_spectralData sd⟩)
  have hz0 : z0 ∉ SJ sd ustar J := hout z0 (hM1 z0 le_rfl)
  have hF : {z | z ∉ SJ sd ustar J ∧ tu sd z ≤ tu sd z0}.Finite :=
    (finite_tu_Icc hskew hup sd hus (d := tu sd z0)).subset fun z hz => ⟨hout' z hz.1, hz.2⟩
  obtain ⟨y, hyF, hmin⟩ := hF.toFinset.exists_min_image (tu sd) ⟨z0, by simp [hz0]⟩
  rw [Set.Finite.mem_toFinset] at hyF
  refine ⟨y, hyF.1, fun z hz => ?_⟩
  by_cases hzz : tu sd z ≤ tu sd z0
  · exact hmin z (by rw [Set.Finite.mem_toFinset]; exact ⟨hz, hzz⟩)
  · push Not at hzz; linarith [hyF.2]

lemma exists_max_mem {S' : Set (ℤ × Fin n)} (h : IsLevel sd S') :
    ∃ y ∈ S', ∀ z ∈ S', tu sd z ≤ tu sd y := by
  classical
  obtain ⟨ustar, hus, J, hJ, rfl⟩ := h
  obtain ⟨M0, hM0⟩ := tlevel_lt hskew hup sd hus
  have hle : ∀ z ∈ SJ sd ustar J, tu sd z ≤ ustar := by
    rintro z (h | h)
    · exact (show tu sd z < ustar from h).le
    · exact (hJ z h).le
  set z0 : ℤ × Fin n := (M0, ⟨0, pos_of_spectralData sd⟩)
  have hz0 : z0 ∈ SJ sd ustar J := Or.inl (hM0 z0 le_rfl)
  have hF : {z | z ∈ SJ sd ustar J ∧ tu sd z0 ≤ tu sd z}.Finite :=
    (finite_tu_Icc hskew hup sd (tu_pos hskew hup sd z0) (d := ustar)).subset
      fun z hz => ⟨hz.2, hle z hz.1⟩
  obtain ⟨y, hyF, hmax⟩ := hF.toFinset.exists_max_image (tu sd) ⟨z0, by simp [hz0]⟩
  rw [Set.Finite.mem_toFinset] at hyF
  refine ⟨y, hyF.1, fun z hz => ?_⟩
  by_cases hzz : tu sd z0 ≤ tu sd z
  · exact hmax z (by rw [Set.Finite.mem_toFinset]; exact ⟨hz, hzz⟩)
  · push Not at hzz; linarith [hyF.2]

omit hskew hup in
lemma level_insert_min {S' : Set (ℤ × Fin n)} (h : IsLevel sd S') {y : ℤ × Fin n} (hy : y ∉ S')
    (hmin : ∀ z ∉ S', tu sd y ≤ tu sd z) : IsLevel sd (insert y S') := by
  obtain ⟨ustar, hus, J, hJ, rfl⟩ := h
  have hy' : ustar ≤ tu sd y := by by_contra hc; push Not at hc; exact hy (Or.inl hc)
  rcases eq_or_lt_of_le hy' with heq | hlt
  · refine ⟨ustar, hus, insert y J, fun x hx => ?_, ?_⟩
    · rcases hx with rfl | hx
      · exact heq.symm
      · exact hJ x hx
    · ext x; simp only [SJ, Set.mem_insert_iff, Set.mem_union, Set.mem_setOf_eq]; tauto
  · refine ⟨tu sd y, by linarith, {y}, by simp, ?_⟩
    ext x
    simp only [SJ, Set.mem_insert_iff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | h | h)
      · exact Or.inr rfl
      · exact Or.inl (by linarith)
      · exact Or.inl (by rw [hJ x h]; exact hlt)
    · rintro (h | rfl)
      · right
        by_contra hx
        exact absurd (hmin x hx) (not_le.2 h)
      · exact Or.inl rfl

lemma level_erase_max {S' : Set (ℤ × Fin n)} (h : IsLevel sd S') {y : ℤ × Fin n} (hy : y ∈ S')
    (hmax : ∀ z ∈ S', tu sd z ≤ tu sd y) : IsLevel sd (S' \ {y}) := by
  obtain ⟨ustar, hus, J, hJ, rfl⟩ := h
  by_cases hyJ : y ∈ J
  · refine ⟨ustar, hus, J \ {y}, fun x hx => hJ x hx.1, ?_⟩
    ext x
    simp only [SJ, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, hne⟩
    · rintro (h | ⟨h, hne⟩)
      · refine ⟨Or.inl h, fun hxy => ?_⟩
        subst hxy; rw [hJ x hyJ] at h; exact lt_irrefl _ h
      · exact ⟨Or.inr h, hne⟩
  · have hyu : tu sd y < ustar := by
      rcases hy with h | h
      · exact h
      · exact absurd h hyJ
    have hJe : ∀ x, x ∉ J := fun x hx => by
      have := hmax x (Or.inr hx); rw [hJ x hx] at this; linarith
    have hv : 0 < tu sd y := tu_pos hskew hup sd y
    refine ⟨tu sd y, hv, {z | tu sd z = tu sd y} \ {y}, fun x hx => hx.1, ?_⟩
    ext x
    simp only [SJ, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h, hne⟩
      · rcases lt_or_eq_of_le (hmax x (Or.inl h)) with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h', hne⟩
      · exact absurd h (hJe x)
    · rintro (h | ⟨h, hne⟩)
      · exact ⟨Or.inl (by linarith), fun hxy => by subst hxy; exact lt_irrefl _ h⟩
      · exact ⟨Or.inl (by rw [h]; exact hyu), hne⟩

end Main

section Walk

variable (sd : SpectralData B) (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
  (hwild : IsWild B)
include hskew hup hconn hwild

/-- Level sets are `T_{≥Σ}` for sections, so their chambers are slice chambers. -/
theorem level_slice {S' : Set (ℤ × Fin n)} (h : IsLevel sd S') :
    ∃ (w : Mat n) (σ : Equiv.Perm (Fin n)), DerivedModel.IsSliceChamber B w σ ∧
      WPos B w = PSetT B S' := by
  obtain ⟨ustar, hus, J, hJ, rfl⟩ := h
  have hsucc : ∀ x y, TArrow B x y → x ∈ SJ sd ustar J → y ∈ SJ sd ustar J := by
    intro x y hxy hx
    have hlt := tu_arrow hskew hup sd hconn hwild hxy
    left
    show tu sd y < ustar
    rcases hx with hx | hx
    · exact lt_trans hlt hx
    · rw [← hJ x hx]; exact hlt
  have hdown : ∀ x ∈ SJ sd ustar J, ∀ m ≤ x.1, (m, x.2) ∈ SJ sd ustar J := by
    intro x hx m hm
    rcases hx with hx | hx
    · exact Or.inl (lt_of_le_of_lt (tu_mono hskew hup sd hm x.2) hx)
    · rcases eq_or_lt_of_le hm with rfl | hlt
      · exact Or.inr hx
      · left
        show tu sd (m, x.2) < ustar
        rw [← hJ x hx]; exact uT_strictMono sd hskew hup hlt x.2
  have hbdd : ∀ i, ∃ M, ∀ m, (m, i) ∈ SJ sd ustar J → m ≤ M := by
    intro i
    obtain ⟨M1, hM1⟩ := tlevel_gt hskew hup sd ustar
    refine ⟨M1, fun m hm => ?_⟩
    by_contra hc; push Not at hc
    have := hM1 (m, i) hc.le
    rcases hm with hm | hm
    · simp only [Set.mem_setOf_eq] at hm; linarith
    · rw [hJ _ hm] at this; exact lt_irrefl _ this
  have hne : ∀ i, ∃ m, (m, i) ∈ SJ sd ustar J := by
    intro i
    obtain ⟨M0, hM0⟩ := tlevel_lt hskew hup sd hus
    exact ⟨M0, Or.inl (hM0 (M0, i) le_rfl)⟩
  obtain ⟨k, hk, htail⟩ := DerivedModel.exists_section_of_tail _ hsucc hdown hbdd hne
  obtain ⟨w, hw⟩ := secFrame_exists hskew hup hk
  refine ⟨w, _, (hw.sliceChamber hskew hup hk).1, ?_⟩
  rw [slice_pset' hskew hup hconn hwild hk hw]
  congr 1; ext x; exact (htail x).symm

/-- A walk state is a slice chamber: in a suitable order its Euler Gram matrix is upper
unitriangular with nonpositive entries above the diagonal, and its quiver is mutation equivalent
to `B`. -/
theorem wstate_slice {Γ : Fin n → Vec n} {S' : Set (ℤ × Fin n)} (h : WState sd Γ S') :
    ∃ (w : Mat n) (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin n)), DerivedModel.IsSliceChamber B w σ ∧
      ∀ a, Γ (π a) = w *ᵥ simple (σ a) := by
  obtain ⟨hlev, w, τ, hw, hP, hΓ⟩ := h
  obtain ⟨w', σ', hsl, hP'⟩ := level_slice sd hskew hup hconn hwild hlev
  obtain ⟨ρ, hρ⟩ := exists_perm_of_simple hskew hsl.1
    (simple_system_unique hskew hsl.1 hw (hP'.trans hP.symm))
  refine ⟨w', σ', σ'.trans (ρ.trans τ.symm), hsl, fun a => ?_⟩
  simp only [Equiv.trans_apply]
  rw [hΓ, Equiv.apply_symm_apply, hρ]

/-- **Walking towards larger `u`**: one step adds an object of smallest `u` outside `S'`. -/
theorem walk_inc_step (i0 : Fin n) {Γ Γ' : Fin n → Vec n} {S' : Set (ℤ × Fin n)}
    (hst : WState sd Γ S') (hstep : WalkStep (cartan B) (ellP sd) (qF sd) Γ Γ') :
    ∃ y ∉ S', (∀ z ∉ S', tu sd y ≤ tu sd z) ∧ WState sd Γ' (insert y S') := by
  have hS := isCartanLike_cartan hskew
  obtain ⟨hlev, w, τ, hw, hP, hΓ⟩ := hst
  obtain ⟨i, hbi, hmin, rfl⟩ := hstep
  have hmem : ∀ j, Γ j ∈ PSetT B S' := fun j => by
    rw [← hP, hΓ j]; exact ⟨simple (τ j), posRoot_simple (τ j), rfl⟩
  have hpar : ∀ z, ev (ellP sd) (-tclass B z.1 z.2) / -ev (qF sd) (-tclass B z.1 z.2) =
      tu sd z := by
    intro z; rw [ev_neg, ev_neg, ev_ellP_eq sd, neg_neg, neg_neg]; rfl
  -- the crossed wall is `-[y]` with `y ∉ S'`
  obtain ⟨y, hyS, hyi⟩ : ∃ y ∉ S', Γ i = -tclass B y.1 y.2 := by
    rcases hmem i with ⟨x, -, hxe⟩ | ⟨hpr, h1, h2⟩ | ⟨y, hy, hye⟩
    · exfalso; rw [hxe] at hbi; exact absurd hbi (not_lt.2 (qF_tclass_pos hskew hup sd x.1 x.2).le)
    · exfalso
      linarith [(perron_regular' hskew hup hconn hwild sd hpr h1 h2).2]
    · exact ⟨y, hy, hye⟩
  -- an object of smallest `u` outside `S'` gives a wall `-[y*]`
  obtain ⟨ym, hymS, hymin⟩ := exists_min_compl sd hskew hup hlev
  obtain ⟨w2, σ2, hsl2, hP2⟩ := level_slice sd hskew hup hconn hwild
    (level_insert_min sd hlev hymS hymin)
  have hflip : ∀ v, v ∈ WPos B w2 ↔ (v ∈ WPos B w ∧ v ≠ -tclass B ym.1 ym.2) ∨
      v = -(-tclass B ym.1 ym.2) := by
    intro v; rw [hP2, hP, neg_neg]; exact pset_flip' hskew hymS hsl2.1 hP2 v
  obtain ⟨k, hk⟩ := simple_of_flip hskew hw hsl2.1
    (by rw [hP]; exact Or.inr (Or.inr ⟨ym, hymS, rfl⟩)) hflip
  have hj : Γ (τ.symm k) = -tclass B ym.1 ym.2 := by rw [hΓ, Equiv.apply_symm_apply, hk]
  have hbj : ev (qF sd) (Γ (τ.symm k)) < 0 := by
    have hq : 0 < ev (qF sd) (tclass B ym.1 ym.2) := qF_tclass_pos hskew hup sd ym.1 ym.2
    rw [hj, ev_neg]; linarith
  have hle := hmin _ hbj
  rw [hyi, hj, hpar, hpar] at hle
  have hymin' : ∀ z ∉ S', tu sd y ≤ tu sd z := fun z hz => le_trans hle (hymin z hz)
  refine ⟨y, hyS, hymin', ?_⟩
  -- the new chamber
  have hlev' := level_insert_min sd hlev hyS hymin'
  obtain ⟨w3, σ3, hsl3, hP3⟩ := level_slice sd hskew hup hconn hwild hlev'
  obtain ⟨N, -, hNw, hwN⟩ := hw.exists_inv hS
  refine ⟨hlev', w * reflMat (cartan B) (simple (τ i)), τ, hw.comp (isW_simple (τ i)), ?_,
    fun j => ?_⟩
  · ext v
    rw [wPos_mul_simple hskew hw (τ i) v, ← hΓ i, hyi, hP, pset_flip' hskew hyS hsl3.1 hP3 v,
      neg_neg]
  · show reflMat (cartan B) (Γ i) *ᵥ Γ j = _
    rw [hΓ i, hΓ j, reflMat_mulVec_conj hS hw hNw hwN, mulVec_mulVec, Matrix.mul_assoc _ N w, hNw,
      Matrix.mul_one]

/-- **Walking towards smaller `u`**: one step removes an object of largest `u` in `S'`. -/
theorem walk_dec_step (i0 : Fin n) {Γ Γ' : Fin n → Vec n} {S' : Set (ℤ × Fin n)}
    (hst : WState sd Γ S') (hstep : WalkStep (cartan B) (qF sd) (ellP sd) Γ Γ') :
    ∃ y ∈ S', (∀ z ∈ S', tu sd z ≤ tu sd y) ∧ WState sd Γ' (S' \ {y}) := by
  have hS := isCartanLike_cartan hskew
  obtain ⟨hlev, w, τ, hw, hP, hΓ⟩ := hst
  obtain ⟨i, hbi, hmax, rfl⟩ := hstep
  have hmem : ∀ j, Γ j ∈ PSetT B S' := fun j => by
    rw [← hP, hΓ j]; exact ⟨simple (τ j), posRoot_simple (τ j), rfl⟩
  have hpar : ∀ z, ev (qF sd) (tclass B z.1 z.2) / -ev (ellP sd) (tclass B z.1 z.2) =
      (tu sd z)⁻¹ := by
    intro z; rw [ev_ellP_eq sd, neg_neg]
    simp only [tu, uval, inv_div]
  have hins : ∀ y ∈ S', insert y (S' \ {y}) = S' := fun y hy => by
    rw [Set.insert_diff_singleton, Set.insert_eq_of_mem hy]
  have hnot : ∀ y, y ∉ S' \ {y} := fun y h => h.2 rfl
  -- the crossed wall is `[y]` with `y ∈ S'`
  obtain ⟨y, hyS, hyi⟩ : ∃ y ∈ S', Γ i = tclass B y.1 y.2 := by
    rcases hmem i with ⟨x, hx, hxe⟩ | ⟨hpr, h1, h2⟩ | ⟨y, -, hye⟩
    · exact ⟨x, hx, hxe⟩
    · exfalso; rw [ev_ellP_eq sd] at hbi
      linarith [(perron_regular' hskew hup hconn hwild sd hpr h1 h2).1]
    · exfalso; rw [hye, ev_neg, ev_ellP_eq sd, neg_neg] at hbi
      exact absurd hbi (not_lt.2 (pF_tclass_pos hskew hup sd y.1 y.2).le)
  -- an object of largest `u` in `S'` gives a wall `[y*]`
  obtain ⟨ym, hymS, hymax⟩ := exists_max_mem sd hskew hup hlev
  obtain ⟨w2, σ2, hsl2, hP2⟩ := level_slice sd hskew hup hconn hwild
    (level_erase_max sd hskew hup hlev hymS hymax)
  have hflip : ∀ v, v ∈ WPos B w2 ↔ (v ∈ WPos B w ∧ v ≠ tclass B ym.1 ym.2) ∨
      v = -tclass B ym.1 ym.2 := by
    intro v; rw [hP2, hP]
    have := pset_flip hskew (hnot ym) hsl2.1 hP2 v
    rwa [hins ym hymS] at this
  obtain ⟨k, hk⟩ := simple_of_flip hskew hw hsl2.1
    (by rw [hP]; exact Or.inl ⟨ym, hymS, rfl⟩) hflip
  have hj : Γ (τ.symm k) = tclass B ym.1 ym.2 := by rw [hΓ, Equiv.apply_symm_apply, hk]
  have hbj : ev (ellP sd) (Γ (τ.symm k)) < 0 := by
    have hp : 0 < ev (pF sd) (tclass B ym.1 ym.2) := pF_tclass_pos hskew hup sd ym.1 ym.2
    rw [hj, ev_ellP_eq sd]; linarith
  have hle := hmax _ hbj
  rw [hyi, hj, hpar, hpar] at hle
  have hymax' : ∀ z ∈ S', tu sd z ≤ tu sd y := by
    have h1 := tu_pos hskew hup sd y
    have h2 := tu_pos hskew hup sd ym
    have : tu sd ym ≤ tu sd y := (inv_le_inv₀ h1 h2).1 hle
    exact fun z hz => le_trans (hymax z hz) this
  refine ⟨y, hyS, hymax', ?_⟩
  -- the new chamber
  have hlev' := level_erase_max sd hskew hup hlev hyS hymax'
  obtain ⟨w3, σ3, hsl3, hP3⟩ := level_slice sd hskew hup hconn hwild hlev'
  obtain ⟨N, -, hNw, hwN⟩ := hw.exists_inv hS
  refine ⟨hlev', w * reflMat (cartan B) (simple (τ i)), τ, hw.comp (isW_simple (τ i)), ?_,
    fun j => ?_⟩
  · ext v
    rw [wPos_mul_simple hskew hw (τ i) v, ← hΓ i, hyi, pset_flip hskew (hnot y) hsl3.1 hP3 v,
      hins y hyS, hP]
  · show reflMat (cartan B) (Γ i) *ᵥ Γ j = _
    rw [hΓ i, hΓ j, reflMat_mulVec_conj hS hw hNw hwN, mulVec_mulVec, Matrix.mul_assoc _ N w, hNw,
      Matrix.mul_one]

/-- In a walk state, the axis leaves the chamber towards larger `u` through some wall. -/
lemma wstate_exit_inc {Γ : Fin n → Vec n} {S' : Set (ℤ × Fin n)} (hst : WState sd Γ S') :
    ∃ j, ev (qF sd) (Γ j) < 0 := by
  obtain ⟨hlev, w, τ, hw, hP, hΓ⟩ := hst
  obtain ⟨ym, hymS, hymin⟩ := exists_min_compl sd hskew hup hlev
  obtain ⟨w2, σ2, hsl2, hP2⟩ := level_slice sd hskew hup hconn hwild
    (level_insert_min sd hlev hymS hymin)
  have hflip : ∀ v, v ∈ WPos B w2 ↔ (v ∈ WPos B w ∧ v ≠ -tclass B ym.1 ym.2) ∨
      v = -(-tclass B ym.1 ym.2) := by
    intro v; rw [hP2, hP, neg_neg]; exact pset_flip' hskew hymS hsl2.1 hP2 v
  obtain ⟨k, hk⟩ := simple_of_flip hskew hw hsl2.1
    (by rw [hP]; exact Or.inr (Or.inr ⟨ym, hymS, rfl⟩)) hflip
  have hq : 0 < ev (qF sd) (tclass B ym.1 ym.2) := qF_tclass_pos hskew hup sd ym.1 ym.2
  exact ⟨τ.symm k, by rw [hΓ, Equiv.apply_symm_apply, ← hk, ev_neg]; linarith⟩

/-- In a walk state, the axis leaves the chamber towards smaller `u` through some wall. -/
lemma wstate_exit_dec {Γ : Fin n → Vec n} {S' : Set (ℤ × Fin n)} (hst : WState sd Γ S') :
    ∃ j, ev (ellP sd) (Γ j) < 0 := by
  obtain ⟨hlev, w, τ, hw, hP, hΓ⟩ := hst
  obtain ⟨ym, hymS, hymax⟩ := exists_max_mem sd hskew hup hlev
  obtain ⟨w2, σ2, hsl2, hP2⟩ := level_slice sd hskew hup hconn hwild
    (level_erase_max sd hskew hup hlev hymS hymax)
  have hflip : ∀ v, v ∈ WPos B w2 ↔ (v ∈ WPos B w ∧ v ≠ tclass B ym.1 ym.2) ∨
      v = -tclass B ym.1 ym.2 := by
    intro v; rw [hP2, hP]
    have := pset_flip hskew (fun h : ym ∈ S' \ {ym} => h.2 rfl) hsl2.1 hP2 v
    rwa [Set.insert_diff_singleton, Set.insert_eq_of_mem hymS] at this
  obtain ⟨k, hk⟩ := simple_of_flip hskew hw hsl2.1
    (by rw [hP]; exact Or.inl ⟨ym, hymS, rfl⟩) hflip
  have hp : 0 < ev (pF sd) (tclass B ym.1 ym.2) := pF_tclass_pos hskew hup sd ym.1 ym.2
  exact ⟨τ.symm k, by rw [hΓ, Equiv.apply_symm_apply, ← hk, ev_ellP_eq]; linarith⟩

/-- States reachable by the walk towards larger `u` are walk states. -/
theorem walk_inc_reach (i0 : Fin n) {Γ0 Γ : Fin n → Vec n} {S0 : Set (ℤ × Fin n)}
    (h0 : WState sd Γ0 S0)
    (h : Relation.ReflTransGen (WalkStep (cartan B) (ellP sd) (qF sd)) Γ0 Γ) :
    ∃ S', WState sd Γ S' := by
  induction h with
  | refl => exact ⟨S0, h0⟩
  | tail _ hstep ih =>
    obtain ⟨S', hS'⟩ := ih
    obtain ⟨y, -, -, hst⟩ := walk_inc_step sd hskew hup hconn hwild i0 hS' hstep
    exact ⟨_, hst⟩

/-- States reachable by the walk towards smaller `u` are walk states. -/
theorem walk_dec_reach (i0 : Fin n) {Γ0 Γ : Fin n → Vec n} {S0 : Set (ℤ × Fin n)}
    (h0 : WState sd Γ0 S0)
    (h : Relation.ReflTransGen (WalkStep (cartan B) (qF sd) (ellP sd)) Γ0 Γ) :
    ∃ S', WState sd Γ S' := by
  induction h with
  | refl => exact ⟨S0, h0⟩
  | tail _ hstep ih =>
    obtain ⟨S', hS'⟩ := ih
    obtain ⟨y, -, -, hst⟩ := walk_dec_step sd hskew hup hconn hwild i0 hS' hstep
    exact ⟨_, hst⟩

/-- **The walk towards larger `u` reaches the axis chamber at `u₁ ≥ u₀`** after `N` steps, `N` the
number of objects of `T` with `u₀ ≤ u < u₁`, whatever the choices at coinciding walls. -/
theorem walk_inc_reaches (i0 : Fin n) {u0 u1 : ℝ} (hu0 : 0 < u0) (hu01 : u0 ≤ u1)
    {Γ0 : Fin n → Vec n} (h0 : WState sd Γ0 {x | tu sd x < u0}) :
    ∃ N : ℕ, ∀ walk : ℕ → (Fin n → Vec n), walk 0 = Γ0 →
      (∀ k < N, WalkStep (cartan B) (ellP sd) (qF sd) (walk k) (walk (k + 1))) →
      WState sd (walk N) {x | tu sd x < u1} := by
  set F := {x : ℤ × Fin n | u0 ≤ tu sd x ∧ tu sd x < u1}
  have hF : F.Finite := (finite_tu_Icc hskew hup sd hu0 (d := u1)).subset fun x hx => ⟨hx.1, hx.2.le⟩
  refine ⟨F.ncard, fun walk hw0 hwalk => ?_⟩
  have key : ∀ k, k ≤ F.ncard → ∃ S', WState sd (walk k) S' ∧
      {x | tu sd x < u0} ⊆ S' ∧ S' ⊆ {x | tu sd x < u1} ∧
      ({x | tu sd x < u1} \ S').ncard + k = F.ncard := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨_, hw0 ▸ h0, subset_rfl, fun x hx => lt_of_lt_of_le hx hu01, ?_⟩
      rw [Nat.add_zero]; congr 1; ext x
      simp only [F, Set.mem_diff, Set.mem_setOf_eq, not_lt]; tauto
    | succ k ih =>
      intro hk
      obtain ⟨S', hst, hsub0, hsub1, hcard⟩ := ih (by omega)
      obtain ⟨y, hyS, hymin, hst'⟩ := walk_inc_step sd hskew hup hconn hwild i0 hst
        (hwalk k (by omega))
      have hfin : ({x | tu sd x < u1} \ S').Finite :=
        hF.subset fun x hx => ⟨by by_contra h; push Not at h; exact hx.2 (hsub0 h), hx.1⟩
      have hne : ({x | tu sd x < u1} \ S').ncard ≠ 0 := by omega
      obtain ⟨z, hz1, hzS⟩ := Set.nonempty_of_ncard_ne_zero hne
      have hy1 : tu sd y < u1 := lt_of_le_of_lt (hymin z hzS) hz1
      have hdiff : {x | tu sd x < u1} \ insert y S' = ({x | tu sd x < u1} \ S') \ {y} := by
        ext x; simp only [Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hcard' := Set.ncard_diff_singleton_of_mem (show y ∈ {x | tu sd x < u1} \ S' from
        ⟨hy1, hyS⟩)
      refine ⟨_, hst', fun x hx => Set.mem_insert_of_mem _ (hsub0 hx), ?_, ?_⟩
      · rintro x (rfl | hx)
        · exact hy1
        · exact hsub1 hx
      · rw [hdiff, hcard']; omega
  obtain ⟨S', hst, hsub0, hsub1, hcard⟩ := key _ le_rfl
  have hfin : ({x | tu sd x < u1} \ S').Finite :=
    hF.subset fun x hx => ⟨by by_contra h; push Not at h; exact hx.2 (hsub0 h), hx.1⟩
  have h0' : {x | tu sd x < u1} \ S' = ∅ := (Set.ncard_eq_zero hfin).1 (by omega)
  have : S' = {x | tu sd x < u1} := subset_antisymm hsub1 (Set.diff_eq_empty.1 h0')
  rwa [this] at hst

/-- **The walk towards smaller `u` reaches the axis chamber at `u₁ ≤ u₀`** after `N` steps, `N` the
number of objects of `T` with `u₁ ≤ u < u₀`. -/
theorem walk_dec_reaches (i0 : Fin n) {u0 u1 : ℝ} (hu1 : 0 < u1) (hu10 : u1 ≤ u0)
    {Γ0 : Fin n → Vec n} (h0 : WState sd Γ0 {x | tu sd x < u0}) :
    ∃ N : ℕ, ∀ walk : ℕ → (Fin n → Vec n), walk 0 = Γ0 →
      (∀ k < N, WalkStep (cartan B) (qF sd) (ellP sd) (walk k) (walk (k + 1))) →
      WState sd (walk N) {x | tu sd x < u1} := by
  set F := {x : ℤ × Fin n | u1 ≤ tu sd x ∧ tu sd x < u0}
  have hF : F.Finite := (finite_tu_Icc hskew hup sd hu1 (d := u0)).subset fun x hx => ⟨hx.1, hx.2.le⟩
  refine ⟨F.ncard, fun walk hw0 hwalk => ?_⟩
  have key : ∀ k, k ≤ F.ncard → ∃ S', WState sd (walk k) S' ∧
      {x | tu sd x < u1} ⊆ S' ∧ S' ⊆ {x | tu sd x < u0} ∧
      (S' \ {x | tu sd x < u1}).ncard + k = F.ncard := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨_, hw0 ▸ h0, fun x hx => lt_of_lt_of_le hx hu10, subset_rfl, ?_⟩
      rw [Nat.add_zero]; congr 1; ext x
      simp only [F, Set.mem_diff, Set.mem_setOf_eq, not_lt]; tauto
    | succ k ih =>
      intro hk
      obtain ⟨S', hst, hsub1, hsub0, hcard⟩ := ih (by omega)
      obtain ⟨y, hyS, hymax, hst'⟩ := walk_dec_step sd hskew hup hconn hwild i0 hst
        (hwalk k (by omega))
      have hfin : (S' \ {x | tu sd x < u1}).Finite :=
        hF.subset fun x hx => ⟨by by_contra h; push Not at h; exact hx.2 h, hsub0 hx.1⟩
      have hne : (S' \ {x | tu sd x < u1}).ncard ≠ 0 := by omega
      obtain ⟨z, hzS, hz1⟩ := Set.nonempty_of_ncard_ne_zero hne
      have hy1 : ¬ tu sd y < u1 := fun h => hz1 (lt_of_le_of_lt (hymax z hzS) h)
      have hdiff : (S' \ {y}) \ {x | tu sd x < u1} = (S' \ {x | tu sd x < u1}) \ {y} := by
        ext x; simp only [Set.mem_diff, Set.mem_singleton_iff]; tauto
      have hcard' := Set.ncard_diff_singleton_of_mem (show y ∈ S' \ {x | tu sd x < u1} from
        ⟨hyS, hy1⟩)
      refine ⟨_, hst', fun x hx => ⟨hsub1 hx, fun hxy => hy1 (hxy ▸ hx)⟩,
        fun x hx => hsub0 hx.1, ?_⟩
      rw [hdiff, hcard']; omega
  obtain ⟨S', hst, hsub1, hsub0, hcard⟩ := key _ le_rfl
  have hfin : (S' \ {x | tu sd x < u1}).Finite :=
    hF.subset fun x hx => ⟨by by_contra h; push Not at h; exact hx.2 h, hsub0 hx.1⟩
  have h0' : S' \ {x | tu sd x < u1} = ∅ := (Set.ncard_eq_zero hfin).1 (by omega)
  have : S' = {x | tu sd x < u1} := subset_antisymm (Set.diff_eq_empty.1 h0') hsub1
  rwa [this] at hst

/-- In the standard chamber the walk state is the standard basis, up to order. -/
theorem wstate_standard {Γ : Fin n → Vec n} (h : WState sd Γ {x | x.1 ≤ 0}) :
    ∃ π : Equiv.Perm (Fin n), ∀ a, Γ (π a) = simple a := by
  obtain ⟨-, w, τ, hw, hP, hΓ⟩ := h
  rw [pset_standard hskew hup hconn hwild] at hP
  obtain ⟨ρ, hρ⟩ := exists_perm_of_simple hskew hw (simple_system_unique hskew hw IsW.one hP)
  refine ⟨(τ.trans ρ).symm, fun a => ?_⟩
  rw [hΓ, hρ, one_mulVec]
  simp


end Walk

end TF

end QuiverMutation

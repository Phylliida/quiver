import QuiverMutation.TheoremM
import QuiverMutation.ProjRoots

/-!
# Sections, the Coxeter axis and slice chambers (writeup §§5.2, 5.4)

* Lemma `section`: a successor-closed subset of `ℤQ₀ᵒᵖ` meeting every `τ`-orbit in a nonempty proper
  tail is `T_{≥Σ}` for a section `Σ`.
* Real roots are `±[X]` with `X` transjective or regular (Kac's theorem).
* Lemma `axis`: `φ_u = u q - p` is generic iff `u ∉ u(T)`, and then its positive system is
  `{[R]} ∪ {[X] : u(X) < u} ∪ {-[X] : u(X) > u}`, with finite inversion set; and
  `φ_{ρ^{-2}u} ∘ Φ⁻¹ = ρ⁻¹ φ_u`.
* Corollary `slicechamber`: every chamber on the axis is the chamber of a slice: its positive
  system is `wΔ⁺` where `w e_1, …, w e_n` have a triangular Euler Gram matrix (the Euler matrix of a
  quiver `Q_Σ` mutation equivalent to `Q₀`). This is where Theorem M enters.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B : Mat n}

/-- **Lemma `section`.** If `S'` is closed under arrows of `ℤQ₀ᵒᵖ` and meets the orbit of `i` in
the tail `{(m, i) : m ≤ k_i}`, then `k` is a section. -/
theorem isSection_of_succClosed (S' : Set (ℤ × Fin n))
    (hsucc : ∀ x y, TArrow B x y → x ∈ S' → y ∈ S') (k : Fin n → ℤ)
    (htail : ∀ x : ℤ × Fin n, x ∈ S' ↔ x.1 ≤ k x.2) : IsSection B k := by
  intro i j hij
  have h1 : k i - 1 ≤ k j := by
    have := hsucc (k i, i) (k i - 1, j) (.up (k i) hij) ((htail _).2 le_rfl)
    exact (htail _).1 this
  have h2 : k j ≤ k i := by
    have := hsucc (k j, j) (k j, i) (.down (k j) hij) ((htail _).2 le_rfl)
    exact (htail _).1 this
  omega

/-- The functional `φ_u = u q - p` of the Coxeter axis. -/
noncomputable def phiU (sd : SpectralData B) (u : ℝ) : Fin n → ℝ := u • qF sd - pF sd

lemma ev_phiU (sd : SpectralData B) (u : ℝ) (v : Vec n) :
    ev (phiU sd u) v = u * ev (qF sd) v - ev (pF sd) v := by
  simp [phiU, ev, sub_mul, mul_assoc, Finset.mul_sum, Finset.sum_sub_distrib]

namespace DerivedModel

variable (D : DerivedModel B)

/-- Modules are preprojective, regular or preinjective. -/
lemma module_trichotomy {M : D.Obj} (hM : D.IsMod M) :
    (∃ x : ℤ × Fin n, x.1 ≤ 0 ∧ M = D.tobj x) ∨ D.IsRegular M ∨
      (∃ y : ℤ × Fin n, 1 ≤ y.1 ∧ M = D.sh (D.tobj y)) := by
  by_cases h1 : ∃ y, M = D.tobj y
  · obtain ⟨y, rfl⟩ := h1
    by_cases hy : y.1 ≤ 0
    · exact Or.inl ⟨y, hy, rfl⟩
    · exfalso
      have hm := D.sh_tobj_isMod (x := y) (by omega)
      have := D.mod_unique (D.tobj y) (D.sh (D.tobj y)) 0 (-1) hM hm (by
        rw [_root_.zpow_neg, zpow_one, perm_inv_apply]; simp)
      omega
  · by_cases h2 : ∃ y, M = D.sh (D.tobj y)
    · obtain ⟨y, rfl⟩ := h2
      by_cases hy : 1 ≤ y.1
      · exact Or.inr (Or.inr ⟨y, hy, rfl⟩)
      · exfalso
        have hm := D.tobj_isMod (x := y) (by omega)
        have := D.mod_unique (D.sh (D.tobj y)) (D.tobj y) 0 1 hM hm (by simp)
        omega
    · push Not at h1 h2
      exact Or.inr (Or.inl ⟨hM, h1, h2⟩)

variable (hskew : IsSkew B) (hup : UpperLabelled B)
include hskew hup

/-- Every real root is `±[X]` with `X ∈ T` or `X` regular (writeup (H4), via Kac's theorem). -/
lemma realRoot_cases [D.Extra] {β : Vec n} (hβ : IsRealRoot (cartan B) β) :
    (∃ x, β = D.cls (D.tobj x)) ∨ (∃ x, β = -D.cls (D.tobj x)) ∨
      (∃ R, D.IsRegular R ∧ β = D.cls R) ∨ (∃ R, D.IsRegular R ∧ β = -D.cls R) := by
  rcases realRoot_nonneg_or_nonpos B hskew hβ with hnn | hnp
  · obtain ⟨M, hM, hcls⟩ := D.kac β hβ hnn
    rcases D.module_trichotomy hM with ⟨x, -, rfl⟩ | hreg | ⟨y, -, rfl⟩
    · exact Or.inl ⟨x, hcls.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨M, hreg, hcls.symm⟩))
    · exact Or.inr (Or.inl ⟨y, by rw [← hcls, D.cls_sh]⟩)
  · have hβ' : IsRealRoot (cartan B) (-β) := hβ.neg (isCartanLike_cartan hskew)
    obtain ⟨M, hM, hcls⟩ := D.kac (-β) hβ' (fun i => by simpa using hnp i)
    rcases D.module_trichotomy hM with ⟨x, -, rfl⟩ | hreg | ⟨y, -, rfl⟩
    · exact Or.inr (Or.inl ⟨x, by rw [hcls, neg_neg]⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨M, hreg, by rw [hcls, neg_neg]⟩))
    · exact Or.inl ⟨y, by rw [D.cls_sh] at hcls; rw [← neg_neg β, ← hcls, neg_neg]⟩

lemma cls_tobj_isRealRoot (x : ℤ × Fin n) : IsRealRoot (cartan B) (D.cls (D.tobj x)) := by
  rw [D.cls_tobj hskew hup]; exact tclass_isRealRoot hskew hup x.1 x.2

/-- **Lemma `axis`(a)**: `φ_u([X]) = q(X)(u - u(X))` on `T`. -/
lemma ev_phiU_tobj (sd : SpectralData B) (u : ℝ) (x : ℤ × Fin n) :
    ev (phiU sd u) (D.cls (D.tobj x)) = D.qv sd (D.tobj x) * (u - D.uT sd x) := by
  rw [ev_phiU]
  have hq := D.qv_tobj_pos sd hskew hup x
  simp only [uT, pv, qv] at hq ⊢
  field_simp

/-- **Lemma `axis`(a)**: `φ_u([R]) > 0` for regular `R` and `u > 0`. -/
lemma ev_phiU_regular [D.Extra] (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) {u : ℝ}
    (hu : 0 < u) (i : Fin n) {R : D.Obj} (hR : D.IsRegular R) :
    0 < ev (phiU sd u) (D.cls R) := by
  obtain ⟨hp, hq⟩ := D.perron_regular hskew hup hconn hwild sd i hR
  rw [ev_phiU]; nlinarith

/-- **Lemma `axis`(b)**: genericity. -/
theorem phiU_generic [D.Extra] (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) {u : ℝ}
    (hu : 0 < u) (i : Fin n) (hgen : ∀ x, D.uT sd x ≠ u) : Generic B (phiU sd u) := by
  intro β hβ
  rcases D.realRoot_cases hskew hup hβ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩
  · rw [D.ev_phiU_tobj hskew hup]
    exact mul_ne_zero (D.qv_tobj_pos sd hskew hup x).ne' (sub_ne_zero.2 (hgen x).symm)
  · rw [ev_neg, D.ev_phiU_tobj hskew hup, neg_ne_zero]
    exact mul_ne_zero (D.qv_tobj_pos sd hskew hup x).ne' (sub_ne_zero.2 (hgen x).symm)
  · exact (D.ev_phiU_regular hskew hup hconn hwild sd hu i hR).ne'
  · rw [ev_neg, neg_ne_zero]; exact (D.ev_phiU_regular hskew hup hconn hwild sd hu i hR).ne'

/-- **Lemma `axis`(b)**: the positive system of `φ_u`. -/
theorem posSys_phiU [D.Extra] (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) {u : ℝ}
    (hu : 0 < u) (i : Fin n) (β : Vec n) :
    β ∈ PosSys B (phiU sd u) ↔
      ((∃ x : ℤ × Fin n, D.uT sd x < u ∧ β = D.cls (D.tobj x)) ∨
       (IsRealRoot (cartan B) β ∧ ∃ R, D.IsMod R ∧ D.cls R = β ∧
          (∀ x : ℤ × Fin n, R ≠ D.tobj x) ∧ (∀ x : ℤ × Fin n, R ≠ D.sh (D.tobj x))) ∨
       (∃ x : ℤ × Fin n, u < D.uT sd x ∧ β = -D.cls (D.tobj x))) := by
  constructor
  · rintro ⟨hβ, hpos⟩
    rcases D.realRoot_cases hskew hup hβ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩
    · rw [D.ev_phiU_tobj hskew hup] at hpos
      have hq := D.qv_tobj_pos sd hskew hup x
      exact Or.inl ⟨x, by nlinarith, rfl⟩
    · rw [ev_neg, D.ev_phiU_tobj hskew hup] at hpos
      have hq := D.qv_tobj_pos sd hskew hup x
      exact Or.inr (Or.inr ⟨x, by nlinarith, rfl⟩)
    · exact Or.inr (Or.inl ⟨hβ, R, hR.1, rfl, hR.2.1, hR.2.2⟩)
    · exfalso
      rw [ev_neg] at hpos
      linarith [D.ev_phiU_regular hskew hup hconn hwild sd hu i hR]
  · rintro (⟨x, hx, rfl⟩ | ⟨hβ, R, hR, rfl, h1, h2⟩ | ⟨x, hx, rfl⟩)
    · refine ⟨D.cls_tobj_isRealRoot hskew hup x, ?_⟩
      rw [D.ev_phiU_tobj hskew hup]
      exact mul_pos (D.qv_tobj_pos sd hskew hup x) (by linarith)
    · exact ⟨hβ, D.ev_phiU_regular hskew hup hconn hwild sd hu i ⟨hR, h1, h2⟩⟩
    · refine ⟨(D.cls_tobj_isRealRoot hskew hup x).neg (isCartanLike_cartan hskew), ?_⟩
      rw [ev_neg, D.ev_phiU_tobj hskew hup]
      have := D.qv_tobj_pos sd hskew hup x
      nlinarith

include D in
/-- **Lemma `axis`(b)**: the inversion set of `φ_u` is finite. -/
theorem invSet_phiU_finite [D.Extra] (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B)
    {u : ℝ} (hu : 0 < u) (i : Fin n) : (InvSet B (phiU sd u)).Finite := by
  obtain ⟨M0, hM0⟩ := D.exists_level_lt sd hskew hup hu
  obtain ⟨M1, hM1⟩ := D.exists_level_gt sd hskew hup u
  set F1 : Set (ℤ × Fin n) := {x | M0 < x.1 ∧ x.1 ≤ 0}
  set F2 : Set (ℤ × Fin n) := {x | 1 ≤ x.1 ∧ x.1 < M1}
  have hF1 : F1.Finite := by
    have : F1 = Set.Ioc M0 0 ×ˢ Set.univ := by ext z; simp [F1]
    rw [this]; exact (Set.finite_Ioc _ _).prod Set.finite_univ
  have hF2 : F2.Finite := by
    have : F2 = Set.Ico 1 M1 ×ˢ Set.univ := by ext z; simp [F2]
    rw [this]; exact (Set.finite_Ico _ _).prod Set.finite_univ
  refine ((hF1.image fun x => D.cls (D.tobj x)).union
    (hF2.image fun x => -D.cls (D.tobj x))).subset ?_
  rintro β ⟨⟨hβ, hnn⟩, hneg⟩
  have hne := realRoot_ne_zero hskew hβ
  rcases D.realRoot_cases hskew hup hβ with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩
  · rw [D.ev_phiU_tobj hskew hup] at hneg
    have hq := D.qv_tobj_pos sd hskew hup x
    have hux : u < D.uT sd x := by nlinarith
    have hx0 : x.1 ≤ 0 := by
      by_contra hc
      have hnp := D.tclass_nonpos hskew hup (m := x.1) (by omega) x.2
      rw [← D.cls_tobj hskew hup] at hnp
      exact hne (funext fun j => le_antisymm (hnp j) (hnn j))
    exact Or.inl ⟨x, ⟨by by_contra hc; push Not at hc; linarith [hM0 x hc], hx0⟩, rfl⟩
  · rw [ev_neg, D.ev_phiU_tobj hskew hup] at hneg
    have hq := D.qv_tobj_pos sd hskew hup x
    have hux : D.uT sd x < u := by nlinarith
    have hx1 : 1 ≤ x.1 := by
      by_contra hc
      have hm := D.cls_mod_nonneg _ (D.tobj_isMod (x := x) (by omega))
      exact hne (funext fun j => le_antisymm (by simpa using hm j) (hnn j))
    exact Or.inr ⟨x, ⟨hx1, by by_contra hc; push Not at hc; linarith [hM1 x hc]⟩, rfl⟩
  · exfalso; linarith [D.ev_phiU_regular hskew hup hconn hwild sd hu i hR]
  · exfalso
    have hm := D.cls_mod_nonneg R hR.1
    have hne' : D.cls R ≠ 0 := fun h => hne (by rw [h, neg_zero])
    exact hne' (funext fun j => le_antisymm (by simpa using hnn j) (hm j))

/-- **Lemma `axis`(c)**: `φ_{ρ⁻²u}(v) = ρ⁻¹ φ_u(Φ v)`. -/
lemma ev_phiU_shift (sd : SpectralData B) (u : ℝ) (v : Vec n) :
    ev (phiU sd (sd.ρ ^ (-2 : ℤ) * u)) v = sd.ρ⁻¹ * ev (phiU sd u) (coxeter B *ᵥ v) := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  rw [ev_phiU, ev_phiU, ev_qF_coxeter hskew hup, ev_pF_coxeter hskew hup]
  rw [_root_.zpow_neg, zpow_two]
  field_simp

/-- **Corollary `slicechamber`.** For `u > 0` not in `u(T)`, the set `{X ∈ T : u(X) < u}` is
`T_{≥Σ}` for a section `Σ`, and the positive system of `φ_u` is the positive system of the slice:
`wΔ⁺` with `w e_{σ 1}, …, w e_{σ n}` having upper unitriangular Euler Gram matrix with nonpositive
off-diagonal entries, whose quiver is mutation equivalent to `Q₀`. -/
theorem slicechamber [D.Extra] (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) {u : ℝ}
    (hu : 0 < u) (i : Fin n) (hgen : ∀ x, D.uT sd x ≠ u) :
    ∃ k : Fin n → ℤ, IsSection B k ∧ (∀ x : ℤ × Fin n, D.uT sd x < u ↔ x.1 ≤ k x.2) ∧
      ∃ (w : Mat n) (σ : Equiv.Perm (Fin n)), IsW (cartan B) w ∧
        PosSys B (phiU sd u) = WPos B w ∧
        IsUnitri ((colMat fun a => w *ᵥ simple (σ a))ᵀ * companion B *
          colMat fun a => w *ᵥ simple (σ a)) ∧
        (∀ a b, a < b → ((colMat fun a => w *ᵥ simple (σ a))ᵀ * companion B *
          colMat fun a => w *ᵥ simple (σ a)) a b ≤ 0) ∧
        (∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)),
          mutateSeq ks B = relabel π (quiverOfGram ((colMat fun a => w *ᵥ simple (σ a))ᵀ *
            companion B * colMat fun a => w *ᵥ simple (σ a)))) := by
  -- the levels `k_i`
  obtain ⟨M0, hM0⟩ := D.exists_level_lt sd hskew hup hu
  obtain ⟨M1, hM1⟩ := D.exists_level_gt sd hskew hup u
  have hk : ∀ j : Fin n, ∃ kj : ℤ, D.uT sd (kj, j) < u ∧ ∀ m, D.uT sd (m, j) < u → m ≤ kj := by
    intro j
    obtain ⟨kj, hkj, hmax⟩ := Int.exists_greatest_of_bdd (P := fun m => D.uT sd (m, j) < u)
      ⟨M1, fun m hm => by by_contra hc; push Not at hc; linarith [hM1 (m, j) hc.le]⟩
      ⟨M0, hM0 (M0, j) le_rfl⟩
    exact ⟨kj, hkj, hmax⟩
  choose k hk1 hk2 using hk
  have hmono : ∀ (x : ℤ × Fin n) (d : ℤ), 0 ≤ d → D.uT sd x ≤ D.uT sd (x.1 + d, x.2) := by
    intro x d hd
    rw [D.uT_shift sd hskew hup x d]
    have : 1 ≤ sd.ρ ^ (2 * d) := one_le_zpow₀ sd.one_lt.le (by omega)
    nlinarith [D.uT_pos sd hskew hup x]
  have htail : ∀ x : ℤ × Fin n, D.uT sd x < u ↔ x.1 ≤ k x.2 := by
    intro x
    refine ⟨fun h => hk2 x.2 x.1 h, fun h => ?_⟩
    have := hmono x (k x.2 - x.1) (by omega)
    simp only [add_sub_cancel] at this
    linarith [hk1 x.2]
  -- successor-closed by Theorem M
  have hsucc : ∀ x y, TArrow B x y → x ∈ {z | D.uT sd z < u} → y ∈ {z | D.uT sd z < u} := by
    intro x y hxy hx
    have hne : x ≠ y := by
      rintro rfl
      rcases TArrow.lex hskew hup hxy with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
    have := D.theoremM sd hskew hup hconn hwild x y hne (D.arrow_hom x y hxy)
    simp only [Set.mem_setOf_eq] at hx ⊢; linarith
  have hsec : IsSection B k :=
    isSection_of_succClosed {z | D.uT sd z < u} hsucc k (fun x => htail x)
  refine ⟨k, hsec, htail, ?_⟩
  obtain ⟨w, σ, hw, hG1, hG2, hmut, hroots⟩ := D.slice k hsec
  refine ⟨w, σ, hw, ?_, hG1, hG2, hmut⟩
  ext β
  rw [D.posSys_phiU hskew hup hconn hwild sd hu i]
  have := hroots β
  simp only [WPos, PosRoot, Set.mem_setOf_eq]
  constructor
  · rintro (⟨x, hx, rfl⟩ | hreg | ⟨x, hx, rfl⟩)
    · obtain ⟨v, hv1, hv2, hv3⟩ := this.2 (Or.inl ⟨x, (htail x).1 hx, rfl⟩)
      exact ⟨v, ⟨hv1, hv2⟩, hv3⟩
    · obtain ⟨v, hv1, hv2, hv3⟩ := this.2 (Or.inr (Or.inl hreg))
      exact ⟨v, ⟨hv1, hv2⟩, hv3⟩
    · have hx' : k x.2 < x.1 := by
        by_contra hc; push Not at hc; linarith [(htail x).2 hc]
      obtain ⟨v, hv1, hv2, hv3⟩ := this.2 (Or.inr (Or.inr ⟨x, hx', rfl⟩))
      exact ⟨v, ⟨hv1, hv2⟩, hv3⟩
  · rintro ⟨v, ⟨hv1, hv2⟩, hv3⟩
    rcases this.1 ⟨v, hv1, hv2, hv3⟩ with ⟨x, hx, rfl⟩ | hreg | ⟨x, hx, rfl⟩
    · exact Or.inl ⟨x, (htail x).2 hx, rfl⟩
    · exact Or.inr (Or.inl hreg)
    · refine Or.inr (Or.inr ⟨x, ?_, rfl⟩)
      by_contra hc; push Not at hc
      have : D.uT sd x < u := lt_of_le_of_ne hc (hgen x)
      linarith [(htail x).1 this]

end DerivedModel

end QuiverMutation

import QuiverMutation.GenSection

/-!
# Positive systems of slice chambers without representation theory

`docs/combinatorial-M/PROOF.md`, §4, built on the frames of `GenSection.lean`.

* `SecFrame.unique`: a section has exactly one frame; `SecFrame.move_gamma`: at a move up at `i`
  the crossed simple root is `-x'_i` (`i` is a source of `Q_k`), at a move down it is `x_i`.
* `tclass_inj`: distinct vertices of `T` have distinct classes.
* `SecFrame.tclass_mem` (anchored at an axis chamber, Theorem 2) and `SecFrame.nonT_mem` (anchored at
  the standard chamber): `wΔ⁺` contains `[x]` iff `x ∈ S'_k`, and agrees with `Δ⁺` off `±T`.
* `slice_pset'`: the positive system of the frame of `k` is `PSetT B S'_k`; with Theorem 2 this gives
  `posSys_phiU'` (Lemma `axis`(b) without Kac's theorem).
* `pq_ne_zero` (Corollary 2.3) and `perron_regular'` (`p < 0 < q` on positive real roots outside
  `±T`), replacing de la Peña–Takane.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B : Mat n}

lemma bil_sum_r (U : Mat n) (f : Fin n → Vec n) (y : Vec n) :
    bil U y (∑ c, f c) = ∑ c, bil U y (f c) := by
  simp [bil, mulVec_sum, dotProduct_sum]

/-! ### Uniqueness of frames and the root crossed at a move -/

theorem SecFrame.unique (hskew : IsSkew B) {k : Fin n → ℤ} {w w' : Mat n} (hw : SecFrame B k w)
    (hw' : SecFrame B k w') : w = w' := by
  obtain ⟨N, -, hNw, hwN⟩ := hw.1.exists_inv (isCartanLike_cartan hskew)
  have hcol : ∀ b, w *ᵥ simple b = w' *ᵥ simple b := by
    intro b
    set z := w *ᵥ simple b - w' *ᵥ simple b
    have hz : ∀ a, bil (companion B) (tclass B (k a) a) z = 0 := fun a => by
      rw [bil_sub_r, hw.2.1, hw'.2.1, sub_self]
    have hzN : z = ∑ c, (N *ᵥ z) c • (w *ᵥ simple c) := by
      rw [← mulVec_eq_sum_simple, mulVec_mulVec, hwN, one_mulVec]
    have h0 : N *ᵥ z = 0 := by
      funext a
      have := hz a
      rw [hzN, bil_sum_r] at this
      simp only [bil_smul_r, hw.2.1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true] at this
      exact this
    have : z = 0 := by rw [hzN, h0]; simp
    exact sub_eq_zero.1 this
  ext i j
  have := congrFun (hcol j) i
  simpa [mulVec, dotProduct, simple, Pi.single_apply] using this

/-- **The root crossed at a move**: moving up at `i` (`i` a source of `Q_k`) the simple root
`w e_i` is `-x'_i = -Φx_i`; moving down (`i` a sink) it is `x_i`. -/
theorem SecFrame.move_gamma (hskew : IsSkew B) (hup : UpperLabelled B) {k k' : Fin n → ℤ}
    {i : Fin n} {w : Mat n} (hw : SecFrame B k w) (h : IsMove B k k' i) :
    (k' i = k i + 1 → w *ᵥ simple i = -tclass B (k' i) i) ∧
      (k' i = k i - 1 → w *ᵥ simple i = tclass B (k i) i) := by
  have hii : secE B k i i = 1 := by simp [secE]
  constructor
  · intro hki
    rw [hw.gamma_eq' hskew hup i, Finset.sum_eq_single i, hii, one_smul, hki,
      tclass_succ hskew hup]
    · intro b _ hb
      rw [((h.euler hskew hb).1 hki).2.1, zero_smul]
    · simp
  · intro hki
    rw [hw.gamma_eq hskew i, Finset.sum_eq_single i, hii, one_smul]
    · intro b _ hb
      rw [((h.euler hskew hb).2 hki).1, zero_smul]
    · simp

/-- Any frame of `k'` is `w s_i` for the frame `w` of `k`. -/
lemma IsMove.frame_eq (hskew : IsSkew B) (hup : UpperLabelled B) {k k' : Fin n → ℤ} {i : Fin n}
    (h : IsMove B k k' i) {w' : Mat n} (hw' : SecFrame B k' w') :
    ∃ w, SecFrame B k w ∧ w' = w * reflMat (cartan B) (simple i) := by
  obtain ⟨w, hw⟩ := secFrame_exists hskew hup h.1
  exact ⟨w, hw, hw'.unique hskew (hw.move hskew hup h)⟩

/-! ### Generic values of `u` are dense -/

lemma finite_tu_Icc (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B) {c d : ℝ}
    (hc : 0 < c) : {x : ℤ × Fin n | c ≤ tu sd x ∧ tu sd x ≤ d}.Finite := by
  obtain ⟨M0, hM0⟩ := tlevel_lt hskew hup sd hc
  obtain ⟨M1, hM1⟩ := tlevel_gt hskew hup sd d
  refine ((Set.finite_Icc M0 M1).prod Set.finite_univ).subset ?_
  rintro x ⟨h1, h2⟩
  simp only [Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
  constructor
  · by_contra h; push Not at h; linarith [hM0 x h.le]
  · by_contra h; push Not at h; linarith [hM1 x h.le]

lemma exists_generic_between (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ u, a < u ∧ u < b ∧ ∀ x, tu sd x ≠ u := by
  have hF := finite_tu_Icc hskew hup sd (c := a) (d := b) ha
  obtain ⟨u, hu, hnot⟩ := (Set.Ioo_infinite hab).exists_notMem_finset ((hF.image (tu sd)).toFinset)
  refine ⟨u, hu.1, hu.2, fun x hx => hnot ?_⟩
  rw [Set.Finite.mem_toFinset]
  exact ⟨x, ⟨by rw [hx]; exact hu.1.le, by rw [hx]; exact hu.2.le⟩, hx⟩

/-! ### Classes of `T` -/

section T

variable (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
include hskew hup

lemma tclass_ne_neg (sd : SpectralData B) (x y : ℤ × Fin n) :
    tclass B x.1 x.2 ≠ -tclass B y.1 y.2 := by
  intro h
  have h1 := pF_tclass_pos hskew hup sd x.1 x.2
  have h2 := pF_tclass_pos hskew hup sd y.1 y.2
  rw [h, ev_neg] at h1; linarith

include hconn hwild

/-- **Distinct vertices of `T` have distinct classes.** Equal classes have equal `u = u*`; both
vertices then lie on the section `{u < ρu*}`, whose dual basis separates them. -/
theorem tclass_inj {x y : ℤ × Fin n} (h : tclass B x.1 x.2 = tclass B y.1 y.2) : x = y := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew hup hconn hwild
  have hρ1 := sd.one_lt
  have htu : tu sd x = tu sd y := by simp only [tu, h]
  set u := sd.ρ * tu sd x
  have hux := tu_pos hskew hup sd x
  have hu : 0 < u := by positivity
  obtain ⟨k, hk, htail, -, -⟩ := exists_section_of_u hskew hup hconn hwild sd hu
  have hlev : ∀ z : ℤ × Fin n, tu sd z = tu sd x → z.1 = k z.2 := by
    intro z hz
    have h1 : z.1 ≤ k z.2 := (htail z).1 (by rw [hz]; simp only [u]; nlinarith)
    have h2 : ¬ (z.1 + 1 ≤ k z.2) := by
      intro h2
      have := (htail (z.1 + 1, z.2)).2 h2
      rw [tu_succ hskew hup sd, show ((z.1, z.2) : ℤ × Fin n) = z from rfl, hz] at this
      simp only [u] at this
      nlinarith
    omega
  have hx := hlev x rfl
  have hy := hlev y htu.symm
  by_cases h2 : x.2 = y.2
  · exact Prod.ext (by rw [hx, hy, h2]) h2
  · exfalso
    obtain ⟨w, hw⟩ := secFrame_exists hskew hup hk
    have e1 := hw.2.1 x.2 x.2
    have e2 := hw.2.1 y.2 x.2
    rw [← hx] at e1
    rw [← hy, ← h, if_neg (Ne.symm h2)] at e2
    rw [if_pos rfl, e2] at e1
    exact absurd e1 (by norm_num)

end T

/-! ### The positive system of a frame -/

lemma wPos_or_neg (hskew : IsSkew B) {w : Mat n} (hw : IsW (cartan B) w) {v : Vec n}
    (hv : IsRealRoot (cartan B) v) : v ∈ WPos B w ∨ -v ∈ WPos B w := by
  obtain ⟨N, hN, hNw, hwN⟩ := hw.exists_inv (isCartanLike_cartan hskew)
  have hr := hN.isRealRoot hv
  have hback : w *ᵥ (N *ᵥ v) = v := by rw [mulVec_mulVec, hwN, one_mulVec]
  rcases (realRoot_nonneg_xor hskew hr).1 with h | h
  · exact Or.inl ⟨N *ᵥ v, ⟨hr, h⟩, hback.symm⟩
  · refine Or.inr ⟨-(N *ᵥ v), ⟨hr.neg (isCartanLike_cartan hskew), fun i => ?_⟩, ?_⟩
    · have := h i; simp only [Pi.neg_apply]; omega
    · rw [mulVec_neg, hback]

section Frame

variable (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
include hskew hup hconn hwild

/-- **Part 1**: the frame of `k` has `[x]` positive iff `x ∈ S'_k`. True at an axis chamber
(Theorem 2), and preserved by moves: a move flips exactly the class of the moved vertex. -/
theorem SecFrame.tclass_mem {k : Fin n → ℤ} (hk : IsSection B k) {w : Mat n}
    (hw : SecFrame B k w) (x : ℤ × Fin n) : tclass B x.1 x.2 ∈ WPos B w ↔ x.1 ≤ k x.2 := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew hup hconn hwild
  obtain ⟨u, hu1, -, hgen⟩ := exists_generic_between hskew hup sd one_pos one_lt_two
  obtain ⟨ks, w0, hks, htail, hw0, -, hP, -⟩ :=
    axis_chamber hskew hup hconn hwild sd (by linarith) hgen
  suffices key : ∀ w, SecFrame B k w → ∀ x : ℤ × Fin n,
      tclass B x.1 x.2 ∈ WPos B w ↔ x.1 ≤ k x.2 from key w hw x
  refine section_induction (P := fun k => ∀ w, SecFrame B k w → ∀ x : ℤ × Fin n,
    tclass B x.1 x.2 ∈ WPos B w ↔ x.1 ≤ k x.2) hskew hup hks ?_ ?_ hk
  · intro w hw x
    rw [hw.unique hskew hw0, ← hP, ← htail x]
    constructor
    · rintro ⟨-, h⟩
      rw [ev_phiU_tclass hskew hup sd] at h
      have := qF_tclass_pos hskew hup sd x.1 x.2
      by_contra hc; push Not at hc; nlinarith
    · intro h
      refine ⟨tclass_isRealRoot hskew hup x.1 x.2, ?_⟩
      rw [ev_phiU_tclass hskew hup sd]
      exact mul_pos (qF_tclass_pos hskew hup sd x.1 x.2) (sub_pos.2 h)
  · intro k k' i hm ih w' hw' x
    obtain ⟨w, hw, rfl⟩ := hm.frame_eq hskew hup hw'
    have hiff := ih w hw
    rw [wPos_mul_simple hskew hw.1]
    rcases hm.2.2 with hk' | hk'
    · have hki : k' i = k i + 1 := by rw [hk', Function.update_self]
      rw [(hw.move_gamma hskew hup hm).1 hki, neg_neg]
      have hne := tclass_ne_neg hskew hup sd x (k' i, i)
      constructor
      · rintro (⟨h1, -⟩ | h1)
        · have := (hiff x).1 h1
          by_cases hx : x.2 = i
          · have e1 : k x.2 = k i := by rw [hx]
            have e2 : k' x.2 = k' i := by rw [hx]
            omega
          · rw [hk', Function.update_of_ne hx]; exact this
        · have := tclass_inj hskew hup hconn hwild (y := (k' i, i)) h1
          rw [this]
      · intro h1
        by_cases hx : x = (k' i, i)
        · right; rw [hx]
        · left
          refine ⟨(hiff x).2 ?_, hne⟩
          by_cases hx2 : x.2 = i
          · have : x.1 ≠ k' i := fun h => hx (Prod.ext h hx2)
            have e1 : k x.2 = k i := by rw [hx2]
            have e2 : k' x.2 = k' i := by rw [hx2]
            omega
          · rwa [hk', Function.update_of_ne hx2] at h1
    · have hki : k' i = k i - 1 := by rw [hk', Function.update_self]
      rw [(hw.move_gamma hskew hup hm).2 hki]
      have hne := tclass_ne_neg hskew hup sd x (k i, i)
      constructor
      · rintro (⟨h1, h2⟩ | h1)
        · have := (hiff x).1 h1
          by_cases hx : x.2 = i
          · have hx1 : x.1 ≠ k i := fun h => h2 (by rw [h, hx])
            have e1 : k x.2 = k i := by rw [hx]
            have e2 : k' x.2 = k' i := by rw [hx]
            omega
          · rw [hk', Function.update_of_ne hx]; exact this
        · exact absurd h1 hne
      · intro h1
        left
        by_cases hx : x.2 = i
        · have e1 : k x.2 = k i := by rw [hx]
          have e2 : k' x.2 = k' i := by rw [hx]
          refine ⟨(hiff x).2 (by omega), fun h => ?_⟩
          have := tclass_inj hskew hup hconn hwild (y := (k i, i)) h
          rw [this] at h1; simp only at h1; omega
        · refine ⟨(hiff x).2 (by rwa [hk', Function.update_of_ne hx] at h1), fun h => ?_⟩
          have := tclass_inj hskew hup hconn hwild (y := (k i, i)) h
          exact hx (by rw [this])

/-- **Part 2**: off `±T`, the positive system of every frame is `Δ⁺`. -/
theorem SecFrame.nonT_mem {k : Fin n → ℤ} (hk : IsSection B k) {w : Mat n}
    (hw : SecFrame B k w) {β : Vec n} (h1 : ∀ x : ℤ × Fin n, β ≠ tclass B x.1 x.2)
    (h2 : ∀ x : ℤ × Fin n, β ≠ -tclass B x.1 x.2) : β ∈ WPos B w ↔ PosRoot B β := by
  have hpos : β ∈ WPos B 1 ↔ PosRoot B β := by
    constructor
    · rintro ⟨u, hu, rfl⟩; rwa [one_mulVec]
    · intro h; exact ⟨β, h, by rw [one_mulVec]⟩
  rw [← hpos]
  suffices key : ∀ w, SecFrame B k w → (β ∈ WPos B w ↔ β ∈ WPos B 1) from key w hw
  refine section_induction (P := fun k => ∀ w, SecFrame B k w → (β ∈ WPos B w ↔ β ∈ WPos B 1))
    hskew hup (isSection_zero B) ?_ ?_ hk
  · intro w hw; rw [hw.unique hskew (secFrame_zero hskew hup)]
  · intro k k' i hm ih w' hw'
    obtain ⟨w, hw, rfl⟩ := hm.frame_eq hskew hup hw'
    rw [wPos_mul_simple hskew hw.1, ← ih w hw]
    have hg : w *ᵥ simple i = -tclass B (k' i) i ∨ w *ᵥ simple i = tclass B (k i) i := by
      rcases hm.2.2 with hk' | hk'
      · left; exact (hw.move_gamma hskew hup hm).1 (by rw [hk', Function.update_self])
      · right; exact (hw.move_gamma hskew hup hm).2 (by rw [hk', Function.update_self])
    have hne1 : β ≠ w *ᵥ simple i := by
      rcases hg with hg | hg <;> rw [hg]
      · exact h2 (k' i, i)
      · exact h1 (k i, i)
    have hne2 : β ≠ -(w *ᵥ simple i) := by
      rcases hg with hg | hg <;> rw [hg]
      · rw [neg_neg]; exact h1 (k' i, i)
      · exact h2 (k i, i)
    constructor
    · rintro (⟨h, -⟩ | h)
      · exact h
      · exact absurd h hne2
    · intro h; exact Or.inl ⟨h, hne1⟩

end Frame

/-- A functional positive on a simple system is bounded below on real roots by its minimum on the
simple system. -/
lemma le_abs_of_frame (hskew : IsSkew B) {w : Mat n} (hw : IsW (cartan B) w) {φ : Fin n → ℝ} {h : ℝ}
    (hh : ∀ a, h ≤ ev φ (w *ᵥ simple a)) (h0 : 0 < h) {y : Vec n}
    (hy : IsRealRoot (cartan B) y) : h ≤ |ev φ y| := by
  have key : ∀ u : Vec n, PosRoot B u → h ≤ ev φ (w *ᵥ u) := by
    rintro u ⟨hu, hn⟩
    have hne := realRoot_ne_zero hskew hu
    obtain ⟨a1, ha1⟩ : ∃ a, u a ≠ 0 := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    rw [mulVec_eq_sum_simple, ev_sum_smul]
    have h1 : (1 : ℝ) ≤ u a1 := by exact_mod_cast lt_of_le_of_ne (hn a1) (Ne.symm ha1)
    calc h ≤ (u a1 : ℝ) * ev φ (w *ᵥ simple a1) := by nlinarith [hh a1]
      _ ≤ ∑ a, (u a : ℝ) * ev φ (w *ᵥ simple a) :=
        Finset.single_le_sum (f := fun a => (u a : ℝ) * ev φ (w *ᵥ simple a))
          (fun a _ => mul_nonneg (by exact_mod_cast hn a) (h0.le.trans (hh a)))
          (Finset.mem_univ a1)
  rcases wPos_or_neg hskew hw hy with ⟨u, hu, rfl⟩ | ⟨u, hu, hyu⟩
  · exact (key u hu).trans (le_abs_self _)
  · have := key u hu
    rw [← hyu, ev_neg] at this
    exact this.trans (neg_le_abs _)

/-- The positive system attached to a set `S'` of vertices of `T`: classes of `x ∈ S'`, positive
real roots outside `±T`, and negatives of classes of `x ∉ S'`. -/
def PSetT (B : Mat n) (S' : Set (ℤ × Fin n)) : Set (Vec n) :=
  {β | (∃ x ∈ S', β = tclass B x.1 x.2) ∨
    (PosRoot B β ∧ (∀ x : ℤ × Fin n, β ≠ tclass B x.1 x.2) ∧
      (∀ x : ℤ × Fin n, β ≠ -tclass B x.1 x.2)) ∨
    (∃ x ∉ S', β = -tclass B x.1 x.2)}

section PSet

variable (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B)
include hskew hup hconn hwild

/-- **Proposition `slice` without the derived category**: the positive system of the frame of a
section `k` is `PSetT B S'_k`. -/
theorem slice_pset' {k : Fin n → ℤ} (hk : IsSection B k) {w : Mat n} (hw : SecFrame B k w) :
    WPos B w = PSetT B {x | x.1 ≤ k x.2} := by
  have hS := isCartanLike_cartan hskew
  have P1 := hw.tclass_mem hskew hup hconn hwild hk
  ext β
  constructor
  · intro hβ
    by_cases hT : ∃ x : ℤ × Fin n, β = tclass B x.1 x.2
    · obtain ⟨x, rfl⟩ := hT
      exact Or.inl ⟨x, (P1 x).1 hβ, rfl⟩
    by_cases hT' : ∃ x : ℤ × Fin n, β = -tclass B x.1 x.2
    · obtain ⟨x, rfl⟩ := hT'
      refine Or.inr (Or.inr ⟨x, fun hx => ?_, rfl⟩)
      exact wPos_not_neg hskew hw.1 ((P1 x).2 hx) hβ
    push Not at hT hT'
    exact Or.inr (Or.inl ⟨(hw.nonT_mem hskew hup hconn hwild hk hT hT').1 hβ, hT, hT'⟩)
  · rintro (⟨x, hx, rfl⟩ | ⟨hpos, hT, hT'⟩ | ⟨x, hx, rfl⟩)
    · exact (P1 x).2 hx
    · exact (hw.nonT_mem hskew hup hconn hwild hk hT hT').2 hpos
    · rcases wPos_or_neg hskew hw.1 (tclass_isRealRoot hskew hup x.1 x.2) with h | h
      · exact absurd ((P1 x).1 h) hx
      · exact h

/-- **Lemma `axis`(b) without Kac's theorem**: for generic `u > 0` the positive system of `φ_u` is
`PSetT B {x : u(x) < u}`. -/
theorem posSys_phiU' {u : ℝ} (hu : 0 < u) (hgen : ∀ x, tu sd x ≠ u) :
    PosSys B (phiU sd u) = PSetT B {x | tu sd x < u} := by
  obtain ⟨k, w, hk, htail, hw, -, hP, -⟩ := axis_chamber hskew hup hconn hwild sd hu hgen
  rw [hP, slice_pset' hskew hup hconn hwild hk hw]
  congr 1; ext x; exact (htail x).symm

/-- **Corollary 2.3**: `p(β) ≠ 0` and `q(β) ≠ 0` for every real root `β`. -/
theorem pq_ne_zero {y : Vec n} (hy : IsRealRoot (cartan B) y) :
    ev (pF sd) y ≠ 0 ∧ ev (qF sd) y ≠ 0 := by
  have hn : 0 < n := pos_of_spectralData sd
  obtain ⟨u, hu1, -, hgen⟩ := exists_generic_between hskew hup sd one_pos one_lt_two
  have hu : 0 < u := by linarith
  obtain ⟨k, w, hk, -, hw, hpos, -, hG⟩ := axis_chamber hskew hup hconn hwild sd hu hgen
  obtain ⟨a0, -, ha0⟩ := Finset.exists_min_image Finset.univ
    (fun a => ev (phiU sd u) (w *ᵥ simple a)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set h := ev (phiU sd u) (w *ᵥ simple a0)
  have hh : 0 < h := hpos a0
  have hcart : cartan B = companion B + (companion B)ᵀ := cartan_eq_companion_add hskew hup
  have hroot : ∀ m : ℤ, IsRealRoot (cartan B) (coxPow (companion_isUnitri B) m *ᵥ y) := by
    intro m
    have := isW_coxPow (companion_isUnitri B) m
    rw [← hcart] at this
    exact this.isRealRoot hy
  have hlow : ∀ m : ℤ, h ≤ |ev (phiU sd u) (coxPow (companion_isUnitri B) m *ᵥ y)| := fun m =>
    le_abs_of_frame hskew hw.1 (fun a => ha0 a (Finset.mem_univ _)) hh (hroot m)
  have hval : ∀ m : ℤ, ev (phiU sd u) (coxPow (companion_isUnitri B) m *ᵥ y) =
      u * (sd.ρ ^ (-m) * ev (qF sd) y) - sd.ρ ^ m * ev (pF sd) y := by
    intro m; rw [ev_phiU, ev_qF_coxPow hskew hup, ev_pF_coxPow hskew hup]
  have hy0 := hG y hy
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  have hinv : sd.ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hpowinv : ∀ N : ℕ, sd.ρ ^ (-(N : ℤ)) = sd.ρ⁻¹ ^ N := fun N => by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow]
  constructor
  · intro hp
    have hq : ev (qF sd) y ≠ 0 := by
      intro hq; apply hy0; rw [ev_phiU, hp, hq]; ring
    have hqa : 0 < |ev (qF sd) y| := abs_pos.2 hq
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hh (mul_pos hu hqa)) hinv
    have h1 := hlow N
    rw [hval, hp, mul_zero, sub_zero] at h1
    have e : |u * (sd.ρ ^ (-(N : ℤ)) * ev (qF sd) y)| = sd.ρ⁻¹ ^ N * (u * |ev (qF sd) y|) := by
      rw [hpowinv, abs_mul, abs_mul, abs_of_pos hu, abs_of_pos (pow_pos (inv_pos.2 hρ0) N)]; ring
    rw [e] at h1
    rw [lt_div_iff₀ (mul_pos hu hqa)] at hN
    linarith
  · intro hq
    have hp : ev (pF sd) y ≠ 0 := by
      intro hp; apply hy0; rw [ev_phiU, hp, hq]; ring
    have hpa : 0 < |ev (pF sd) y| := abs_pos.2 hp
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hh hpa) hinv
    have h1 := hlow (-(N : ℤ))
    rw [hval, hq, mul_zero, mul_zero, zero_sub, abs_neg, abs_mul, hpowinv,
      abs_of_pos (pow_pos (inv_pos.2 hρ0) N)] at h1
    rw [lt_div_iff₀ hpa] at hN
    linarith

/-- **`p < 0 < q` on positive real roots outside `±T`** (replaces Lemma `perron`(e) and
de la Peña–Takane): such a root is positive for every generic `φ_u`, and generic values are dense. -/
theorem perron_regular' {β : Vec n} (hβ : PosRoot B β) (h1 : ∀ x : ℤ × Fin n, β ≠ tclass B x.1 x.2)
    (h2 : ∀ x : ℤ × Fin n, β ≠ -tclass B x.1 x.2) : ev (pF sd) β < 0 ∧ 0 < ev (qF sd) β := by
  have hall : ∀ u, 0 < u → (∀ x, tu sd x ≠ u) → 0 < u * ev (qF sd) β - ev (pF sd) β := by
    intro u hu hgen
    have hmem : β ∈ PosSys B (phiU sd u) := by
      rw [posSys_phiU' hskew hup hconn hwild sd hu hgen]; exact Or.inr (Or.inl ⟨hβ, h1, h2⟩)
    have := hmem.2; rwa [ev_phiU] at this
  obtain ⟨hp0, hq0⟩ := pq_ne_zero hskew hup hconn hwild sd hβ.1
  set p := ev (pF sd) β
  set q := ev (qF sd) β
  have hq : 0 < q := by
    by_contra hc; push Not at hc
    have hq' : q < 0 := lt_of_le_of_ne hc hq0
    set M := max 1 (p / q)
    obtain ⟨u, hu1, -, hgen⟩ := exists_generic_between hskew hup sd
      (lt_of_lt_of_le one_pos (le_max_left 1 (p / q))) (lt_add_one M)
    have := hall u (by linarith [le_max_left 1 (p / q)]) hgen
    have hpq : p / q < u := lt_of_le_of_lt (le_max_right _ _) hu1
    rw [div_lt_iff_of_neg hq'] at hpq
    linarith
  refine ⟨?_, hq⟩
  by_contra hc; push Not at hc
  have hp' : 0 < p := lt_of_le_of_ne hc (Ne.symm hp0)
  set ε := p / q
  have hε : 0 < ε := div_pos hp' hq
  obtain ⟨u, hu1, hu2, hgen⟩ := exists_generic_between hskew hup sd (half_pos hε) (half_lt_self hε)
  have := hall u (by linarith) hgen
  have : u * q < p := by rw [lt_div_iff₀ hq] at hu2; linarith
  linarith

end PSet

end QuiverMutation

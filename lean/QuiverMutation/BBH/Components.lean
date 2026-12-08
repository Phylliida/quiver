import QuiverMutation.BBH.Singular

/-!
# Beineke–Brüstle–Hille, Theorem 4.2 d), e): compact components and finite orbits

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), Thm 4.2 d), e).

* `exists_unbounded_path` — through every point of `V(C)` with a coordinate of absolute value `> 2`
  runs an unbounded connected subset of `V(C)` avoiding the singular points (move along the slice
  hyperbola).
* **`bbh_thm_4_2d_compact`** — Thm 4.2 d), 2nd sentence: all compact connected components of `V(C)` and
  of `V(C)_smooth = V(C) ∖ {singular points}` lie in `[−2, 2]³`.
* **`bbh_thm_4_2d_zero`** — Thm 4.2 d), 1st sentence: for `C = 0` the compact component is the point
  `(0, 0, 0)`.
* **`bbh_thm_4_2d_false`**, **`bbh_thm_4_2e_false`** — Thm 4.2 d), 3rd sentence ("all orbits in a
  non-compact connected component have a sequence of elements that converges to infinity") and
  Thm 4.2 e) ("all finite orbits are contained in the compact components or in the singular part") are
  false: `(3, 0, 0) ∈ V(9)` is a smooth point with the finite orbit `{(±3,0,0), (0,±3,0), (0,0,±3)}`,
  and its connected component (in `V(9)` and in `V(9)_smooth`) is not compact.
-/

namespace QuiverMutation.BBH

open Set

/-- The cyclic rotation `(x, y, z) ↦ (y, z, x)`. -/
def rot3 (p : R3) : R3 := (p.2.1, p.2.2, p.1)

lemma fM_rot3 (p : R3) : fM (rot3 p) = fM p := by
  obtain ⟨x, y, z⟩ := p; simp [rot3]; ring

lemma continuous_rot3 : Continuous rot3 := by unfold rot3; fun_prop

/-- `|x| + |y| + |z|`. -/
def asum (p : R3) : ℝ := |p.1| + |p.2.1| + |p.2.2|

lemma asum_rot3 (p : R3) : asum (rot3 p) = asum p := by
  obtain ⟨x, y, z⟩ := p; simp [asum, rot3]; ring

lemma asum_le_of_norm_le {p : R3} {R : ℝ} (h : ‖p‖ ≤ R) : asum p ≤ 3 * R := by
  obtain ⟨x, y, z⟩ := p
  have hx : |x| ≤ ‖((x, y, z) : R3)‖ := by
    have := norm_fst_le ((x, y, z) : R3); rwa [Real.norm_eq_abs] at this
  have hyz := norm_snd_le ((x, y, z) : R3)
  have hy : |y| ≤ ‖((y, z) : ℝ × ℝ)‖ := by
    have := norm_fst_le ((y, z) : ℝ × ℝ); rwa [Real.norm_eq_abs] at this
  have hz : |z| ≤ ‖((y, z) : ℝ × ℝ)‖ := by
    have := norm_snd_le ((y, z) : ℝ × ℝ); rwa [Real.norm_eq_abs] at this
  simp only [asum]
  simp only at hyz
  linarith

/-- A set on which `|x| + |y| + |z|` is unbounded is not bounded. -/
lemma not_isBounded_of_asum {S : Set R3} (h : ∀ R : ℝ, ∃ q ∈ S, R < asum q) :
    ¬ Bornology.IsBounded S := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  obtain ⟨q, hq, hlt⟩ := h (3 * R)
  have := hR hq
  rw [Metric.mem_closedBall, dist_zero_right] at this
  have := asum_le_of_norm_le this
  linarith

lemma not_mem_singSet_of {q : R3} (h : 2 < |q.1| ∨ 2 < |q.2.1| ∨ 2 < |q.2.2|) : q ∉ singSet := by
  intro hq
  simp only [singSet, mem_insert_iff, mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> norm_num at h

/-- Through a point of `V(C)` with `|z| > 2` runs an unbounded connected subset of `V(C)` on which
`|z| > 2` (along the slice hyperbola). -/
lemma exists_unbounded_path_z {C : ℝ} {p : R3} (hp : p ∈ VC C) (hz : 2 < |p.2.2|) :
    ∃ S ⊆ VC C, IsPreconnected S ∧ p ∈ S ∧ (∀ q ∈ S, 2 < |q.2.2|) ∧
      ∀ R : ℝ, ∃ q ∈ S, R < asum q := by
  obtain ⟨x, y, z⟩ := p
  simp only at hz
  simp only [VC, mem_setOf_eq, fM_mk] at hp
  set ε : ℝ := if 0 ≤ x then 1 else -1 with hε
  set w : ℝ := 2 * y - z * x with hw
  set τ : ℝ := if 0 ≤ w then 1 else -1 with hτ
  let D : ℝ → ℝ := fun X => (z ^ 2 - 4) * X ^ 2 - 4 * (z ^ 2 - C)
  have hz2 : 0 < z ^ 2 - 4 := by nlinarith [sq_abs z, abs_nonneg z]
  have hD0 : D x = w ^ 2 := by simp only [D, hw]; nlinarith [hp]
  let X : ℝ → ℝ := fun s => x + s * ε
  let γ : ℝ → R3 := fun s => (X s, (z * X s + τ * Real.sqrt (D (X s))) / 2, z)
  have hεsq : ε * ε = 1 := by simp only [hε]; split_ifs <;> norm_num
  have hτsq : τ * τ = 1 := by simp only [hτ]; split_ifs <;> norm_num
  have hXsq : ∀ s, 0 ≤ s → x ^ 2 ≤ X s ^ 2 := by
    intro s hs
    simp only [X, hε]
    split_ifs with h <;> nlinarith
  have hDnn : ∀ s, 0 ≤ s → 0 ≤ D (X s) := by
    intro s hs
    have := hXsq s hs
    have : D x ≤ D (X s) := by simp only [D]; nlinarith
    rw [hD0] at this; nlinarith [sq_nonneg w]
  have hγV : ∀ s, 0 ≤ s → γ s ∈ VC C := by
    intro s hs
    have hsq := Real.sq_sqrt (hDnn s hs)
    simp only [VC, mem_setOf_eq, fM_mk, γ]
    have : (τ * Real.sqrt (D (X s))) ^ 2 = D (X s) := by
      rw [mul_pow, hsq, show τ ^ 2 = τ * τ by ring, hτsq, one_mul]
    simp only [D] at this ⊢
    nlinarith [this]
  have hγ0 : γ 0 = (x, y, z) := by
    simp only [γ, X, zero_mul, add_zero, Prod.mk.injEq, true_and, and_true]
    rw [hD0, Real.sqrt_sq_eq_abs]
    simp only [hτ, hw]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.1 h)]; ring
  have hγc : Continuous γ := by
    simp only [γ, X, D]
    fun_prop
  refine ⟨γ '' Ici 0, ?_, isPreconnected_Ici.image _ hγc.continuousOn, ⟨0, left_mem_Ici, hγ0⟩,
    ?_, fun R => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hγV s hs
  · rintro _ ⟨s, -, rfl⟩; simpa [γ] using hz
  · refine ⟨γ (max R 0 + 1), ⟨_, by simp only [mem_Ici]; positivity, rfl⟩, ?_⟩
    simp only [asum, γ, X]
    have h1 : |x + (max R 0 + 1) * ε| ≥ max R 0 + 1 - 0 := by
      simp only [hε]
      split_ifs with h
      · rw [abs_of_nonneg (by positivity)]; linarith [le_max_right R 0]
      · rw [abs_of_neg (by nlinarith [le_max_right R 0])]; linarith
    have := le_max_left R 0
    have := abs_nonneg ((z * (x + (max R 0 + 1) * ε) +
      τ * Real.sqrt ((z ^ 2 - 4) * (x + (max R 0 + 1) * ε) ^ 2 - 4 * (z ^ 2 - C))) / 2)
    have := abs_nonneg z
    linarith

/-- **Unbounded paths.** Through every point of `V(C)` with some coordinate of absolute value `> 2`
runs an unbounded connected subset of `V(C)` avoiding the singular points. -/
lemma exists_unbounded_path {C : ℝ} {p : R3} (hp : p ∈ VC C)
    (h : 2 < |p.1| ∨ 2 < |p.2.1| ∨ 2 < |p.2.2|) :
    ∃ S ⊆ VC C, IsPreconnected S ∧ p ∈ S ∧ S ∩ singSet = ∅ ∧ ∀ R : ℝ, ∃ q ∈ S, R < asum q := by
  have hrot : ∀ q, rot3 (rot3 (rot3 q)) = q := fun q => rfl
  have hV : ∀ q, q ∈ VC C ↔ rot3 q ∈ VC C := fun q => by simp [VC, fM_rot3]
  rcases h with h | h | h
  · -- `|x| > 2`: rotate once so that `x` is the third coordinate, then rotate back twice
    have hp' : rot3 p ∈ VC C := (hV p).1 hp
    obtain ⟨S, hSV, hSc, hpS, hS2, hSu⟩ := exists_unbounded_path_z hp' (by simpa [rot3] using h)
    refine ⟨(fun q => rot3 (rot3 q)) '' S, ?_,
      hSc.image _ (continuous_rot3.comp continuous_rot3).continuousOn, ⟨_, hpS, hrot p⟩, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩; exact (hV _).1 ((hV q).1 (hSV hq))
    · ext r; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨q, hq, rfl⟩
      exact not_mem_singSet_of (by have := hS2 q hq; simp [rot3]; tauto)
    · intro R; obtain ⟨q, hq, hR⟩ := hSu R
      exact ⟨rot3 (rot3 q), ⟨q, hq, rfl⟩, by rwa [asum_rot3, asum_rot3]⟩
  · -- `|y| > 2`: rotate once
    have hp' : rot3 (rot3 (rot3 p)) ∈ VC C := by rwa [hrot]
    have hp'' : rot3 p ∈ VC C := (hV p).1 hp
    have hp3 : rot3 (rot3 p) ∈ VC C := (hV _).1 hp''
    obtain ⟨S, hSV, hSc, hpS, hS2, hSu⟩ :=
      exists_unbounded_path_z (p := rot3 (rot3 p)) hp3 (by simpa [rot3] using h)
    refine ⟨rot3 '' S, ?_, hSc.image _ continuous_rot3.continuousOn, ⟨_, hpS, hrot p⟩, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩; exact (hV q).1 (hSV hq)
    · ext r; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨q, hq, rfl⟩
      exact not_mem_singSet_of (by have := hS2 q hq; simp [rot3]; tauto)
    · intro R; obtain ⟨q, hq, hR⟩ := hSu R; exact ⟨rot3 q, ⟨q, hq, rfl⟩, by rwa [asum_rot3]⟩
  · obtain ⟨S, hSV, hSc, hpS, hS2, hSu⟩ := exists_unbounded_path_z hp h
    refine ⟨S, hSV, hSc, hpS, ?_, hSu⟩
    ext r; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hr; exact not_mem_singSet_of (Or.inr (Or.inr (hS2 r hr)))

/-- The smooth part `V(C)_smooth = V(C) ∖ {singular points}` (only `C = 4` has singular points;
the isolated point `0 ∈ V(0)` counts as smooth, as in the paper). -/
def VCs (C : ℝ) : Set R3 := VC C \ singSet

/-- **BBH Theorem 4.2 d), second sentence.** All compact connected components of `V(C)` and of
`V(C)_smooth` are contained in `[−2, 2]³`. -/
theorem bbh_thm_4_2d_compact (C : ℝ) :
    (∀ p ∈ VC C, IsCompact (connectedComponentIn (VC C) p) →
      ∀ q ∈ connectedComponentIn (VC C) p, |q.1| ≤ 2 ∧ |q.2.1| ≤ 2 ∧ |q.2.2| ≤ 2) ∧
    (∀ p ∈ VCs C, IsCompact (connectedComponentIn (VCs C) p) →
      ∀ q ∈ connectedComponentIn (VCs C) p, |q.1| ≤ 2 ∧ |q.2.1| ≤ 2 ∧ |q.2.2| ≤ 2) := by
  constructor
  · intro p hp hK q hq
    by_contra hc
    have h2 : 2 < |q.1| ∨ 2 < |q.2.1| ∨ 2 < |q.2.2| := by
      by_contra h'; push Not at h'; exact hc ⟨h'.1, h'.2.1, h'.2.2⟩
    have hqV : q ∈ VC C := connectedComponentIn_subset _ _ hq
    obtain ⟨S, hSV, hSc, hqS, -, hSu⟩ := exists_unbounded_path hqV h2
    have hsub : S ⊆ connectedComponentIn (VC C) p := by
      rw [connectedComponentIn_eq hq]; exact hSc.subset_connectedComponentIn hqS hSV
    exact not_isBounded_of_asum hSu (hK.isBounded.subset hsub)
  · intro p hp hK q hq
    by_contra hc
    have h2 : 2 < |q.1| ∨ 2 < |q.2.1| ∨ 2 < |q.2.2| := by
      by_contra h'; push Not at h'; exact hc ⟨h'.1, h'.2.1, h'.2.2⟩
    have hqV : q ∈ VCs C := connectedComponentIn_subset _ _ hq
    obtain ⟨S, hSV, hSc, hqS, hSs, hSu⟩ := exists_unbounded_path hqV.1 h2
    have hSV' : S ⊆ VCs C := fun r hr => ⟨hSV hr, fun hs => by
      have : r ∈ S ∩ singSet := ⟨hr, hs⟩
      rw [hSs] at this; exact this⟩
    have hsub : S ⊆ connectedComponentIn (VCs C) p := by
      rw [connectedComponentIn_eq hq]; exact hSc.subset_connectedComponentIn hqS hSV'
    exact not_isBounded_of_asum hSu (hK.isBounded.subset hsub)

/-- `V(0) ∩ [−2, 2]³ = {0}`. -/
lemma eq_zero_of_mem_VC0_cube {p : R3} (hp : p ∈ VC 0) (h : |p.1| ≤ 2 ∧ |p.2.1| ≤ 2 ∧ |p.2.2| ≤ 2) :
    p = 0 := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨hx, hy, hz⟩ := h
  simp only at hx hy hz
  simp only [VC, mem_setOf_eq, fM_mk] at hp
  have hxy : -(z * x * y) ≥ -(|z| * (|x| * |y|)) := by
    have : z * x * y ≤ |z * x * y| := le_abs_self _
    rw [abs_mul, abs_mul] at this; linarith
  have h2 : 2 * (|x| * |y|) ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)]
  have hxy' : |z| * (|x| * |y|) ≤ 2 * (|x| * |y|) := by
    nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have hz0 : z ^ 2 ≤ 0 := by nlinarith [abs_nonneg z]
  have hz' : z = 0 := by nlinarith [sq_nonneg z]
  subst hz'
  have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  simp [hx0, hy0]

/-- **BBH Theorem 4.2 d), first sentence.** For `C = 0` the (only) compact connected component of
`V(0)` is the point `(0, 0, 0)`. -/
theorem bbh_thm_4_2d_zero :
    connectedComponentIn (VC 0) 0 = {0} ∧
    ∀ p ∈ VC 0, IsCompact (connectedComponentIn (VC 0) p) ↔ p = 0 := by
  have h0V : (0 : R3) ∈ VC 0 := by simp [VC, fM]
  have hcomp : connectedComponentIn (VC 0) 0 = {0} := by
    apply Subset.antisymm _ (singleton_subset_iff.2 (mem_connectedComponentIn h0V))
    intro q hq
    by_contra hq0
    have hqV : q ∈ VC 0 := connectedComponentIn_subset _ _ hq
    have hq1 : 1 ≤ ‖q‖ := by
      by_contra h; push Not at h; exact hq0 (origin_isolated_VC0 hqV h)
    have hpc := isPreconnected_connectedComponentIn (F := VC 0) (x := 0)
    obtain ⟨r, hrK, hr1, hr2⟩ := hpc (Metric.ball 0 1) (Metric.closedBall 0 (1 / 2))ᶜ
      Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
      (fun r hr => by
        have hrV : r ∈ VC 0 := connectedComponentIn_subset _ _ hr
        by_cases hr0 : r = 0
        · left; subst hr0; simp
        · right
          have : 1 ≤ ‖r‖ := by
            by_contra h; push Not at h; exact hr0 (origin_isolated_VC0 hrV h)
          simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith)
      ⟨0, mem_connectedComponentIn h0V, by simp⟩
      ⟨q, hq, by simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]; linarith⟩
    have hrV : r ∈ VC 0 := connectedComponentIn_subset _ _ hrK
    have hr0 : r = 0 := origin_isolated_VC0 hrV (by simpa using hr1)
    subst hr0
    simp at hr2
  refine ⟨hcomp, fun p hp => ⟨fun hK => ?_, fun h => ?_⟩⟩
  · exact eq_zero_of_mem_VC0_cube hp
      ((bbh_thm_4_2d_compact 0).1 p hp hK p (mem_connectedComponentIn hp))
  · subst h; rw [hcomp]; exact isCompact_singleton

/-! ### The counterexample to Theorem 4.2 d) (third sentence) and e) -/

/-- The six points `(±u, 0, 0), (0, ±u, 0), (0, 0, ±u)`. -/
def sixPts (u : ℝ) : Set R3 := {(u, 0, 0), (-u, 0, 0), (0, u, 0), (0, -u, 0), (0, 0, u), (0, 0, -u)}

lemma sixPts_closed (u : ℝ) {t t' : R3} (ht : t ∈ sixPts u) (hg : RGen t t') : t' ∈ sixPts u := by
  simp only [sixPts, mem_insert_iff, mem_singleton_iff] at ht ⊢
  cases hg with
  | muStep k =>
    rcases rfin3_cases k with rfl | rfl | rfl <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  | s12 => rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  | s23 => rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma orbit_sub_sixPts (u : ℝ) {t : R3} (h : ROrbit (u, 0, 0) t) : t ∈ sixPts u := by
  induction h with
  | refl => simp [sixPts]
  | tail _ hs ih => exact sixPts_closed u ih hs

/-- The point `(3, 0, 0)`: in `V(9)`, smooth, with a finite `Γ̄`-orbit, in a non-compact connected
component of `V(9)` and of `V(9)_smooth`. -/
theorem three_zero_zero :
    ((3, 0, 0) : R3) ∈ VC 9 ∧ gradM (3, 0, 0) ≠ 0 ∧ {q | ROrbit (3, 0, 0) q}.Finite ∧
      ¬ IsCompact (connectedComponentIn (VC 9) (3, 0, 0)) ∧
      ¬ IsCompact (connectedComponentIn (VCs 9) (3, 0, 0)) := by
  have hV : ((3, 0, 0) : R3) ∈ VC 9 := by norm_num [VC]
  have hs : ((3, 0, 0) : R3) ∈ VCs 9 :=
    ⟨hV, not_mem_singSet_of (Or.inl (by norm_num))⟩
  refine ⟨hV, ?_, ?_, fun hK => ?_, fun hK => ?_⟩
  · simp [gradM]
  · have hf : (sixPts 3).Finite := by
      simp only [sixPts]
      exact ((((((finite_singleton _).insert _).insert _).insert _).insert _).insert _)
    exact hf.subset fun q hq => orbit_sub_sixPts 3 hq
  · have := (bbh_thm_4_2d_compact 9).1 _ hV hK _ (mem_connectedComponentIn hV)
    norm_num at this
  · have := (bbh_thm_4_2d_compact 9).2 _ hs hK _ (mem_connectedComponentIn hs)
    norm_num at this

/-- **BBH Theorem 4.2 d), third sentence, is false.** It is not true that every `Γ̄`-orbit in a
non-compact connected component of `V(C)` (or of `V(C)_smooth`) has a sequence of elements converging
to infinity: the orbit of `(3, 0, 0) ∈ V(9)` is finite (hence bounded). -/
theorem bbh_thm_4_2d_false :
    ¬ (∀ (C : ℝ) (p : R3), p ∈ VC C → ¬ IsCompact (connectedComponentIn (VC C) p) →
        ¬ Bornology.IsBounded {q | ROrbit p q}) ∧
    ¬ (∀ (C : ℝ) (p : R3), p ∈ VCs C → ¬ IsCompact (connectedComponentIn (VCs C) p) →
        ¬ Bornology.IsBounded {q | ROrbit p q}) := by
  obtain ⟨hV, hg, hfin, hK, hKs⟩ := three_zero_zero
  have hs : ((3, 0, 0) : R3) ∈ VCs 9 := ⟨hV, not_mem_singSet_of (Or.inl (by norm_num))⟩
  exact ⟨fun h => h 9 _ hV hK hfin.isBounded, fun h => h 9 _ hs hKs hfin.isBounded⟩

/-- **BBH Theorem 4.2 e) is false.** Not every finite `Γ̄`-orbit is contained in the compact
components or in the singular part: the orbit of `(3, 0, 0) ∈ V(9)` is finite, `(3, 0, 0)` is a smooth
point, and its connected component (in `V(9)` and in `V(9)_smooth`) is not compact. -/
theorem bbh_thm_4_2e_false :
    ¬ (∀ (C : ℝ) (p : R3), p ∈ VC C → {q | ROrbit p q}.Finite →
        IsCompact (connectedComponentIn (VC C) p) ∨ gradM p = 0) ∧
    ¬ (∀ (C : ℝ) (p : R3), p ∈ VCs C → {q | ROrbit p q}.Finite →
        IsCompact (connectedComponentIn (VCs C) p) ∨ p ∈ singSet) := by
  obtain ⟨hV, hg, hfin, hK, hKs⟩ := three_zero_zero
  have hs : ((3, 0, 0) : R3) ∈ VCs 9 := ⟨hV, not_mem_singSet_of (Or.inl (by norm_num))⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h 9 _ hV hfin with h' | h'
    · exact hK h'
    · exact hg h'
  · rcases h 9 _ hs hfin with h' | h'
    · exact hKs h'
    · exact hs.2 h'

end QuiverMutation.BBH

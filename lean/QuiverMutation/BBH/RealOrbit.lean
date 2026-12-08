import QuiverMutation.BBH.RealBasic

/-!
# Beineke–Brüstle–Hille over `ℝ`: the cluster-cyclic region, `F`, and the descent tree

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), §2, §5.

* `RClusterCyclic t` — a real triple is cluster-cyclic if it and every triple of its `Γ̄`-orbit have
  positive entries (BBH §2: a triple is cluster-acyclic iff its orbit contains a triple with a
  non-positive entry).
* `InSR` — the region `x, y, z ≥ 2`, `f ≤ 4`; it is `Γ̄`-invariant (`InSR.orbit`), so its points are
  cluster-cyclic (`InSR.clusterCyclic`).
* `InFR` — the fundamental domain `F = {x ≥ y ≥ z ≥ 2, yz ≥ 2x}` of BBH §5.
* `rdelta`, `rup_of_down` — in `InSR` at most one direction strictly decreases.
* `RDStep` (strict descent) and **`orbit_sub_descent`**: the `Γ̄`-orbit of an `(M1)`-point `m` of
  `InSR` consists of triples that descend to a permutation of `m` (no termination needed).
-/

namespace QuiverMutation.BBH

/-- Real cluster-cyclic triples (BBH §2). -/
def RClusterCyclic (t : R3) : Prop :=
  ∀ t', ROrbit t t' → 0 < t'.1 ∧ 0 < t'.2.1 ∧ 0 < t'.2.2

/-- The region `x, y, z ≥ 2`, `f ≤ 4`. -/
def InSR (t : R3) : Prop := 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2 ∧ fM t ≤ 4

/-- The fundamental domain `F = {(x, y, z) | x ≥ y ≥ z ≥ 2, yz ≥ 2x}` of BBH §5. -/
def InFR (t : R3) : Prop := t.2.1 ≤ t.1 ∧ t.2.2 ≤ t.2.1 ∧ 2 ≤ t.2.2 ∧ 2 * t.1 ≤ t.2.1 * t.2.2

lemma two_le_vieta_R {x y z : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hC : x ^ 2 + y ^ 2 + z ^ 2 - x * y * z ≤ 4) : 2 ≤ x * y - z := by
  by_contra hlt
  push Not at hlt
  have hid : (z - 2) * (x * y - z - 2) = (x - y) ^ 2 + 4 - (x ^ 2 + y ^ 2 + z ^ 2 - x * y * z) := by
    ring
  have h1 : 0 ≤ (z - 2) * (x * y - z - 2) := by rw [hid]; nlinarith [sq_nonneg (x - y)]
  have h2 : (z - 2) * (x * y - z - 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  rcases mul_eq_zero.1 (le_antisymm h2 h1) with h | h
  · have : 4 ≤ x * y := by nlinarith
    linarith
  · linarith

lemma InSR.rgen {t t' : R3} (h : InSR t) (hg : RGen t t') : InSR t' := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz, hC⟩ := h
  simp only [fM_mk] at hx hy hz hC
  cases hg with
  | muStep k =>
    rcases rfin3_cases k with rfl | rfl | rfl <;> simp only [InSR, rmu_zero, rmu_one, rmu_two, fM_mk]
    · refine ⟨?_, hy, hz, by nlinarith⟩
      have := two_le_vieta_R hy hz hx (by linarith); linarith
    · refine ⟨hx, ?_, hz, by nlinarith⟩
      have := two_le_vieta_R hx hz hy (by linarith); linarith
    · exact ⟨hx, hy, two_le_vieta_R hx hy hz hC, by nlinarith⟩
  | s12 => exact ⟨hy, hx, hz, by simp only [rsw12_mk, fM_mk]; linarith⟩
  | s23 => exact ⟨hx, hz, hy, by simp only [rsw23_mk, fM_mk]; linarith⟩

lemma InSR.orbit {t t' : R3} (h : InSR t) (ho : ROrbit t t') : InSR t' := by
  induction ho with
  | refl => exact h
  | tail _ hs ih => exact ih.rgen hs

/-- Triples of `InSR` are cluster-cyclic. -/
lemma InSR.clusterCyclic {t : R3} (h : InSR t) : RClusterCyclic t := fun t' ho => by
  have := h.orbit ho
  exact ⟨by linarith [this.1], by linarith [this.2.1], by linarith [this.2.2.1]⟩

/-- `F ⊆ InSR` (the computation of Lemma 3.3 over `ℝ`). -/
lemma InFR.inSR {t : R3} (h : InFR t) : InSR t := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  refine ⟨by linarith, by linarith, h3, ?_⟩
  simp only [fM_mk]
  have e : (x - 2) * (y * z - x - 2) = (y - z) ^ 2 + 4 - (x ^ 2 + y ^ 2 + z ^ 2 - x * y * z) := by
    ring
  have e2 : (x - 2) ^ 2 ≤ (x - 2) * (y * z - x - 2) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e3 : (y - z) ^ 2 ≤ (x - 2) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  linarith

/-! ### Increments and the descent tree -/

/-- The sum of the entries. -/
def rsum (t : R3) : ℝ := t.1 + t.2.1 + t.2.2

/-- `rdelta k t = (μ_k t)_k − t_k`. -/
def rdelta (k : Fin 3) (t : R3) : ℝ := rsum (rmu k t) - rsum t

@[simp] lemma rdelta_zero (x y z : ℝ) : rdelta 0 (x, y, z) = y * z - 2 * x := by
  simp [rdelta, rsum]; ring
@[simp] lemma rdelta_one (x y z : ℝ) : rdelta 1 (x, y, z) = x * z - 2 * y := by
  simp [rdelta, rsum]; ring
@[simp] lemma rdelta_two (x y z : ℝ) : rdelta 2 (x, y, z) = x * y - 2 * z := by
  simp [rdelta, rsum]; ring

lemma rdelta_rmu (k : Fin 3) (t : R3) : rdelta k (rmu k t) = -rdelta k t := by
  unfold rdelta; rw [rmu_rmu]; ring

lemma rmu_eq_self {k : Fin 3} {t : R3} (h : rdelta k t = 0) : rmu k t = t := by
  obtain ⟨x, y, z⟩ := t
  rcases rfin3_cases k with rfl | rfl | rfl <;> simp only [rdelta_zero, rdelta_one, rdelta_two] at h <;>
    simp only [rmu_zero, rmu_one, rmu_two] <;> ext <;> simp <;> linarith

lemma rsum_rmu (k : Fin 3) (t : R3) : rsum (rmu k t) = rsum t + rdelta k t := by
  unfold rdelta; ring

lemma rtwo_weak_core {x y z : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) (h1 : y * z ≤ 2 * x)
    (h2 : x * z ≤ 2 * y) : y * z = 2 * x ∧ x * z = 2 * y := by
  have h3 : y * z * z ≤ 2 * x * z := by nlinarith
  have h4 : y * z * z ≤ 4 * y := by nlinarith
  have hz2 : z = 2 := by
    by_contra hne
    have : 2 < z := lt_of_le_of_ne hz (Ne.symm hne)
    nlinarith
  subst hz2; constructor <;> linarith

/-- With entries `≥ 2`, two different weakly decreasing directions are both fixed. -/
lemma rtwo_weak_decreases {t : R3} (h2 : 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2) {a b : Fin 3}
    (hab : a ≠ b) (ha : rdelta a t ≤ 0) (hb : rdelta b t ≤ 0) :
    rdelta a t = 0 ∧ rdelta b t = 0 := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz⟩ := h2
  simp only at hx hy hz
  rcases rfin3_cases a with rfl | rfl | rfl <;> rcases rfin3_cases b with rfl | rfl | rfl <;>
    simp only [ne_eq, not_true_eq_false] at hab <;>
    simp only [rdelta_zero, rdelta_one, rdelta_two] at ha hb ⊢
  · have := rtwo_weak_core hx hy hz (by linarith) (by linarith); constructor <;> linarith
  · have := rtwo_weak_core hx hz hy (by linarith) (by linarith); constructor <;> linarith
  · have := rtwo_weak_core hx hy hz (by linarith) (by linarith); constructor <;> linarith
  · have := rtwo_weak_core hy hz hx (by linarith) (by linarith); constructor <;> linarith
  · have := rtwo_weak_core hx hz hy (by linarith) (by linarith); constructor <;> linarith
  · have := rtwo_weak_core hy hz hx (by linarith) (by linarith); constructor <;> linarith

/-- In the region `x, y, z ≥ 2`, if one direction strictly decreases, every other direction strictly
increases. -/
lemma rup_of_down {t : R3} (h2 : 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2) {a b : Fin 3} (hab : a ≠ b)
    (ha : rdelta a t < 0) : 0 < rdelta b t := by
  by_contra hb
  push Not at hb
  have := rtwo_weak_decreases h2 hab ha.le hb
  linarith [this.1]

lemma InSR.ge_two {t : R3} (h : InSR t) : 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2 := ⟨h.1, h.2.1, h.2.2.1⟩

/-- One strict descent step. -/
def RDStep (t t' : R3) : Prop := ∃ k, rdelta k t < 0 ∧ t' = rmu k t

/-- The paper's `(M1)`: `t ≤ μ_k t` for all `k`. -/
def RM1 (t : R3) : Prop := ∀ k, 0 ≤ rdelta k t

lemma RDStep.deterministic {t t1 t2 : R3} (h : InSR t) (h1 : RDStep t t1) (h2 : RDStep t t2) :
    t1 = t2 := by
  obtain ⟨k1, hk1, rfl⟩ := h1
  obtain ⟨k2, hk2, rfl⟩ := h2
  by_cases hk : k1 = k2
  · rw [hk]
  · exact absurd (rup_of_down h.ge_two hk hk1) (by linarith)

lemma RDStep.inSR {t t' : R3} (h : RDStep t t') (ht : InSR t) : InSR t' := by
  obtain ⟨k, -, rfl⟩ := h; exact ht.rgen (RGen.muStep k t)

lemma rdelta_rsw12 (k : Fin 3) (t : R3) : rdelta k (rsw12 t) = rdelta (Equiv.swap 0 1 k) t := by
  obtain ⟨x, y, z⟩ := t
  rcases rfin3_cases k with rfl | rfl | rfl <;> simp [Equiv.swap_apply_of_ne_of_ne] <;> ring

lemma rdelta_rsw23 (k : Fin 3) (t : R3) : rdelta k (rsw23 t) = rdelta (Equiv.swap 1 2 k) t := by
  obtain ⟨x, y, z⟩ := t
  rcases rfin3_cases k with rfl | rfl | rfl <;> simp [Equiv.swap_apply_of_ne_of_ne] <;> ring

lemma rmu_rsw12 (k : Fin 3) (t : R3) : rmu k (rsw12 t) = rsw12 (rmu (Equiv.swap 0 1 k) t) := by
  obtain ⟨x, y, z⟩ := t
  rcases rfin3_cases k with rfl | rfl | rfl <;> simp [Equiv.swap_apply_of_ne_of_ne] <;> ring

lemma rmu_rsw23 (k : Fin 3) (t : R3) : rmu k (rsw23 t) = rsw23 (rmu (Equiv.swap 1 2 k) t) := by
  obtain ⟨x, y, z⟩ := t
  rcases rfin3_cases k with rfl | rfl | rfl <;> simp [Equiv.swap_apply_of_ne_of_ne] <;> ring

lemma RDStep.rsw12 {t t' : R3} (h : RDStep t t') : RDStep (rsw12 t) (rsw12 t') := by
  obtain ⟨k, hk, rfl⟩ := h
  refine ⟨Equiv.swap 0 1 k, ?_, ?_⟩
  · rw [rdelta_rsw12, Equiv.swap_apply_self]; exact hk
  · rw [rmu_rsw12, Equiv.swap_apply_self]

lemma RDStep.rsw23 {t t' : R3} (h : RDStep t t') : RDStep (rsw23 t) (rsw23 t') := by
  obtain ⟨k, hk, rfl⟩ := h
  refine ⟨Equiv.swap 1 2 k, ?_, ?_⟩
  · rw [rdelta_rsw23, Equiv.swap_apply_self]; exact hk
  · rw [rmu_rsw23, Equiv.swap_apply_self]

lemma RM1.rsw12 {t : R3} (h : RM1 t) : RM1 (rsw12 t) := fun k => by rw [rdelta_rsw12]; exact h _
lemma RM1.rsw23 {t : R3} (h : RM1 t) : RM1 (rsw23 t) := fun k => by rw [rdelta_rsw23]; exact h _

lemma rtc_rsw12 {t t' : R3} (h : Relation.ReflTransGen RDStep t t') :
    Relation.ReflTransGen RDStep (rsw12 t) (rsw12 t') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail hs.rsw12

lemma rtc_rsw23 {t t' : R3} (h : Relation.ReflTransGen RDStep t t') :
    Relation.ReflTransGen RDStep (rsw23 t) (rsw23 t') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail hs.rsw23

/-- `t'` is a permutation of `t`. -/
def RIsPerm (t t' : R3) : Prop :=
  t' = (t.1, t.2.1, t.2.2) ∨ t' = (t.2.1, t.1, t.2.2) ∨ t' = (t.1, t.2.2, t.2.1) ∨
  t' = (t.2.1, t.2.2, t.1) ∨ t' = (t.2.2, t.1, t.2.1) ∨ t' = (t.2.2, t.2.1, t.1)

lemma RIsPerm.refl (t : R3) : RIsPerm t t := Or.inl rfl

lemma RIsPerm.rsw12 {t t' : R3} (h : RIsPerm t t') : RIsPerm t (rsw12 t') := by
  obtain ⟨x, y, z⟩ := t
  unfold RIsPerm at *
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma RIsPerm.rsw23 {t t' : R3} (h : RIsPerm t t') : RIsPerm t (rsw23 t') := by
  obtain ⟨x, y, z⟩ := t
  unfold RIsPerm at *
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma RIsPerm.orbit {t t' : R3} (h : RIsPerm t t') : ROrbit t t' := by
  obtain ⟨x, y, z⟩ := t
  have g12 : ∀ a b c : ℝ, ROrbit (a, b, c) (b, a, c) := fun a b c => (RGen.s12 (a, b, c)).orbit
  have g23 : ∀ a b c : ℝ, ROrbit (a, b, c) (a, c, b) := fun a b c => (RGen.s23 (a, b, c)).orbit
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ROrbit.refl _
  · exact g12 _ _ _
  · exact g23 _ _ _
  · exact (g12 _ _ _).trans (g23 _ _ _)
  · exact (g23 _ _ _).trans (g12 _ _ _)
  · exact ((g12 _ _ _).trans (g23 _ _ _)).trans (g12 _ _ _)

/-- **The descent tree.** Let `m ∈ InSR` satisfy `(M1)`. Every triple of the `Γ̄`-orbit of `m`
descends by strict descent steps to a permutation of `m`. -/
theorem orbit_sub_descent {m : R3} (hm : InSR m) (hM : RM1 m) {u : R3} (ho : ROrbit m u) :
    ∃ m', RIsPerm m m' ∧ Relation.ReflTransGen RDStep u m' := by
  induction ho with
  | refl => exact ⟨m, RIsPerm.refl m, Relation.ReflTransGen.refl⟩
  | @tail b c hab hs ih =>
    obtain ⟨m', hp, hd⟩ := ih
    have hbS : InSR b := hm.orbit hab
    have hm'M : RM1 m' := by
      obtain ⟨x, y, z⟩ := m
      unfold RIsPerm at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hM
      · exact hM.rsw12
      · exact hM.rsw23
      · exact hM.rsw12.rsw23
      · exact hM.rsw23.rsw12
      · exact hM.rsw12.rsw23.rsw12
    cases hs with
    | muStep k =>
      -- either `μ_k` is the descent direction of `b`, or it moves up (or fixes `b`)
      rcases Relation.ReflTransGen.cases_head hd with hbm | ⟨b1, hb1, hb1m⟩
      · -- `b = m'` is an `(M1)` point
        subst hbm
        rcases (hm'M k).lt_or_eq with hk | hk
        · refine ⟨b, hp, Relation.ReflTransGen.single ⟨k, ?_, (rmu_rmu k b).symm⟩⟩
          rw [rdelta_rmu]; linarith
        · rw [rmu_eq_self hk.symm]; exact ⟨b, hp, Relation.ReflTransGen.refl⟩
      · obtain ⟨j, hj, rfl⟩ := hb1
        by_cases hkj : k = j
        · subst hkj; exact ⟨m', hp, hb1m⟩
        · have hup : 0 < rdelta k b := rup_of_down hbS.ge_two (Ne.symm hkj) hj
          refine ⟨m', hp, Relation.ReflTransGen.head ⟨k, ?_, (rmu_rmu k b).symm⟩ hd⟩
          rw [rdelta_rmu]; linarith
    | s12 => exact ⟨rsw12 m', hp.rsw12, rtc_rsw12 hd⟩
    | s23 => exact ⟨rsw23 m', hp.rsw23, rtc_rsw23 hd⟩

end QuiverMutation.BBH

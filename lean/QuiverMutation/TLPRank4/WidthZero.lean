import QuiverMutation.TLPRank4.WidthLine

/-!
# The width lemma along a line with nonadjacent centres (TLP3)

[P10-PROOF, "Width lemma", first case: "suppose a, b are nonadjacent"]. With central weight `0`
the test at each centre is the same at every time (`ctest_mut_self`, `ctest_mut_far`), a centre
carrying a directed two-path carries one at every time, and the edge between `x` and `y` changes
only through such a path. If a directed two-path occurs its unit interval works (the edge, once
present, has the same interval, and the test at the other centre contains it by the triangle
windings); otherwise the edge is persistent, or absent and the chordless square gives equal cost
differences at the two centres (`IsLine.width_zero`).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

lemma ctest_vacuous {M : Mat n} (hM : IsSkew M) {G : Fin n → Fin n → ℤ} {x y v : Fin n}
    (h : M x v = 0 ∨ M y v = 0) (δ : ℤ) : CTest M G x y v δ := by
  rw [ctest_iff hM]
  rcases h with h | h <;>
    exact ⟨fun a b => by omega, fun a b => by omega, fun a b => by omega⟩

/-- A directed two-path through `v` between `x` and `y` (either direction). -/
def DirV (M : Mat n) (x y v : Fin n) : Prop :=
  (0 < M x v ∧ 0 < M v y) ∨ (0 < M y v ∧ 0 < M v x)

/-- A directed two-path test gives the edge test. -/
lemma etest_of_ctest_dir {M : Mat n} (hM : IsSkew M) {G : Fin n → Fin n → ℤ} (hG : IsRef M G)
    {x y v : Fin n} (hd : DirV M x y v) {δ : ℤ} (hc : CTest M G x y v δ) : ETest M G x y δ := by
  rcases hd with ⟨a, b⟩ | ⟨a, b⟩
  · exact etest_of_dir hM hG a b (hc.1 a b)
  · exact etest_symm.2 (etest_of_dir hM hG a b (by have := hc.2.1 a b; omega))

/-- With an edge present, the edge test gives the test at any centre. -/
lemma ctest_of_etest' {M : Mat n} (hM : IsSkew M) {G : Fin n → Fin n → ℤ} (hG : IsRef M G)
    {x y v : Fin n} (he : M x y ≠ 0) {δ : ℤ} (h : ETest M G x y δ) : CTest M G x y v δ := by
  by_cases hz : M x v = 0 ∨ M y v = 0
  · exact ctest_vacuous hM hz δ
  push Not at hz
  obtain ⟨hxv, hyv⟩ := hz
  have sx := hM x v; have sy := hM y v
  rw [ctest_iff hM]
  by_cases hd : DirV M x y v
  · rcases hd with ⟨a, b⟩ | ⟨a, b⟩
    · have := dir_of_etest hM hG a b he h
      have cx : cost M G x v = G x v := by unfold cost; rw [if_pos a]
      have cy : cost M G y v = 1 - G v y := by unfold cost; rw [if_neg (by omega)]
      rw [cx, cy]
      exact ⟨fun _ _ => by omega, fun c d => by omega, fun _ _ => by omega⟩
    · have := dir_of_etest hM hG a b (by have := hM x y; omega) (etest_symm.1 h)
      have cx : cost M G x v = 1 - G v x := by unfold cost; rw [if_neg (by omega)]
      have cy : cost M G y v = G y v := by unfold cost; rw [if_pos a]
      rw [cx, cy]
      exact ⟨fun c d => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
  · unfold DirV at hd
    push Not at hd
    have hs : 0 < M x v ↔ 0 < M y v := by
      constructor <;> intro h1 <;> by_contra h2
      · have := hd.1 h1; omega
      · have := hd.2 h1; omega
    exact ⟨fun a b => absurd b (by have := hs.1 a; omega), fun a b => absurd b (by have := hs.2 a; omega),
      fun a b => ctest_of_etest hM hG a b hs he h⟩

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
include L

lemma c_pair (t : ℤ) : (c t = c 0 ∧ c (t + 1) = c 1) ∨ (c t = c 1 ∧ c (t + 1) = c 0) := by
  refine int_spread (fun t => (c t = c 0 ∧ c (t + 1) = c 1) ∨ (c t = c 1 ∧ c (t + 1) = c 0)) 0
    (Or.inl ⟨rfl, by simp⟩) (fun t _ ih => ?_) (fun t _ ih => ?_) t
  · simp only at ih ⊢; rw [L.c_succ_succ]; tauto
  · simp only at ih ⊢; rw [L.c_succ_succ] at ih; tauto

lemma mem_pair (t : ℤ) {v : Fin n} (hv : v = c 0 ∨ v = c 1) : v = c t ∨ v = c (t + 1) := by
  rcases L.c_pair t with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto

lemma iff_const (P : ℤ → Prop) (h : ∀ t, P (t + 1) ↔ P t) (t : ℤ) : P t ↔ P 0 := by
  have := int_const (fun t => P t) (fun t => propext (h t)) t
  simp only at this; rw [this]

variable (hR : ∀ t, Bt t (c t) (c (t + 1)) = 0) {x y : Fin n} (hx : ∀ t, x ≠ c t)
  (hy : ∀ t, y ≠ c t)
include hR hx hy

/-- **The test at a centre is the same at all times.** -/
lemma ctest_const {v : Fin n} (hv : v = c 0 ∨ v = c 1) (δ : ℤ) (t : ℤ) :
    CTest (Bt t) (Gt t) x y v δ ↔ CTest (Bt 0) (Gt 0) x y v δ := by
  refine iff_const L (fun t => CTest (Bt t) (Gt t) x y v δ) (fun t => ?_) t
  have hM := L.skew t
  show CTest (Bt (t + 1)) (Gt (t + 1)) x y v δ ↔ CTest (Bt t) (Gt t) x y v δ
  rw [(L.gstep t).ctest (L.skew (t + 1)), L.step t]
  rcases L.mem_pair t hv with rfl | rfl
  · exact ctest_mut_self hM (hx t) (hy t)
  · exact ctest_mut_far hM (hR t) (hx t) (hy t) (L.ne t)

/-- **Directed two-paths through a centre persist.** -/
lemma dirV_const {v : Fin n} (hv : v = c 0 ∨ v = c 1) (t : ℤ) :
    DirV (Bt t) x y v ↔ DirV (Bt 0) x y v := by
  refine iff_const L (fun t => DirV (Bt t) x y v) (fun t => ?_) t
  have hM := L.skew t
  show DirV (Bt (t + 1)) x y v ↔ DirV (Bt t) x y v
  rw [L.step t]
  unfold DirV
  rcases L.mem_pair t hv with rfl | rfl
  · have sx := hM x (c t); have sy := hM y (c t)
    rw [mutate_apply_k_right, mutate_apply_k_right, mutate_apply_k_left, mutate_apply_k_left]
    constructor <;> rintro (⟨a, b⟩ | ⟨a, b⟩) <;> first | (left; constructor <;> linarith) | (right; constructor <;> linarith)
  · have e : ∀ u, u ≠ c t → mutate (c t) (Bt t) u (c (t + 1)) = Bt t u (c (t + 1)) ∧
        mutate (c t) (Bt t) (c (t + 1)) u = Bt t (c (t + 1)) u := by
      intro u hu
      have hz' : Bt t (c t) (c (t + 1)) = 0 := hR t
      have hz'' : Bt t (c (t + 1)) (c t) = 0 := by have := hM (c t) (c (t + 1)); rw [hz'] at this; simpa using this
      constructor
      · simp only [mutate, hu, L.ne t, or_self, if_false, hz', pos, neg_zero, max_self, mul_zero,
          sub_zero, add_zero]
      · simp only [mutate, hu, L.ne t, or_self, if_false, hz'', pos, neg_zero, max_self, zero_mul,
          sub_zero, add_zero]
    rw [(e x (hx t)).1, (e x (hx t)).2, (e y (hy t)).1, (e y (hy t)).2]

/-- Across a step at a centre without a directed two-path the edge is unchanged. -/
lemma etest_step0 {t : ℤ} (hnd : ¬ DirV (Bt t) x y (c t)) (δ : ℤ) :
    Bt (t + 1) x y = Bt t x y ∧
      (ETest (Bt (t + 1)) (Gt (t + 1)) x y δ ↔ ETest (Bt t) (Gt t) x y δ) := by
  have hM := L.skew t
  unfold DirV at hnd
  obtain ⟨e, h⟩ := etest_mut_nodir hM (G := Gt t) (δ := δ) (hx t) (hy t)
    (fun h => hnd (Or.inl h)) (fun h => hnd (Or.inr h))
  rw [← L.step t] at e h
  exact ⟨e, ((L.gstep t).etest).trans h⟩

/-- **Width lemma along a line with nonadjacent centres** [P10-PROOF, "Width lemma"]. -/
theorem width_zero (hall : ∀ t v, v ≠ x → v ≠ y → v = c t ∨ v = c (t + 1)) (hxy : x ≠ y) :
    ∃ m, ∀ t, PTest (Bt t) (Gt t) x y m ∧ PTest (Bt t) (Gt t) x y (m + 1) := by
  classical
  have hv0 : ∀ v, v ≠ x → v ≠ y → v = c 0 ∨ v = c 1 := fun v h1 h2 => by
    simpa using hall 0 v h1 h2
  -- reduce to the tests at time 0 at the two centres
  suffices hsuff : ∃ m, (∀ δ, (δ = m ∨ δ = m + 1) → ∀ t, ETest (Bt t) (Gt t) x y δ) ∧
      ∀ δ, (δ = m ∨ δ = m + 1) → CTest (Bt 0) (Gt 0) x y (c 0) δ ∧ CTest (Bt 0) (Gt 0) x y (c 1) δ by
    obtain ⟨m, hE, hC⟩ := hsuff
    refine ⟨m, fun t => ⟨?_, ?_⟩⟩ <;>
    · refine ptest_iff.2 ⟨hE _ (by simp) t, fun v h1 h2 => ?_⟩
      rcases hv0 v h1 h2 with rfl | rfl
      · exact (L.ctest_const hR hx hy (Or.inl rfl) _ t).2 (hC _ (by simp)).1
      · exact (L.ctest_const hR hx hy (Or.inr rfl) _ t).2 (hC _ (by simp)).2
  have hM0 := L.skew 0
  by_cases hD : ∃ v, (v = c 0 ∨ v = c 1) ∧ DirV (Bt 0) x y v
  · obtain ⟨v, hv, hdv⟩ := hD
    -- the directed interval at `v`
    obtain ⟨m, hm⟩ : ∃ m, ∀ δ, (δ = m ∨ δ = m + 1) → CTest (Bt 0) (Gt 0) x y v δ := by
      have sx := hM0 x v; have sy := hM0 y v
      rcases hdv with ⟨a, b⟩ | ⟨a, b⟩
      · refine ⟨cost (Bt 0) (Gt 0) x v - cost (Bt 0) (Gt 0) y v, fun δ hδ => ?_⟩
        rw [ctest_iff hM0]
        exact ⟨fun _ _ => by omega, fun c d => by omega, fun _ _ => by omega⟩
      · refine ⟨cost (Bt 0) (Gt 0) x v - cost (Bt 0) (Gt 0) y v - 1, fun δ hδ => ?_⟩
        rw [ctest_iff hM0]
        exact ⟨fun c d => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
    have hE : ∀ δ, (δ = m ∨ δ = m + 1) → ∀ t, ETest (Bt t) (Gt t) x y δ := fun δ hδ t =>
      etest_of_ctest_dir (L.skew t) (L.ref t) ((L.dirV_const hR hx hy hv t).2 hdv)
        ((L.ctest_const hR hx hy hv δ t).2 (hm δ hδ))
    -- a time with an edge
    obtain ⟨te, hte⟩ : ∃ te, Bt te x y ≠ 0 := by
      obtain ⟨t1, hc1⟩ : ∃ t1 : ℤ, c t1 = v := by
        rcases hv with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      by_cases ht1 : Bt t1 x y = 0
      · refine ⟨t1 + 1, ?_⟩
        have hd := (L.dirV_const hR hx hy hv t1).2 hdv
        rw [← hc1] at hd
        rw [L.step t1]
        have hM := L.skew t1
        simp only [mutate, hx t1, hy t1, or_self, if_false, ht1, zero_add]
        unfold pos
        rcases hd with ⟨a, b⟩ | ⟨a, b⟩
        · have a' : -Bt t1 x (c t1) ≤ 0 := by omega
          rw [max_eq_left a.le, max_eq_left b.le, max_eq_right a', zero_mul, sub_zero]
          exact (mul_pos a b).ne'
        · have a' : Bt t1 (c t1) y < 0 := by have := hM y (c t1); omega
          have b' : Bt t1 x (c t1) < 0 := by have := hM (c t1) x; omega
          rw [max_eq_right b'.le, max_eq_left (by omega : 0 ≤ -Bt t1 x (c t1)),
            max_eq_left (by omega : 0 ≤ -Bt t1 (c t1) y), zero_mul, zero_sub, neg_ne_zero]
          exact (mul_pos (by omega) (by omega)).ne'
      · exact ⟨t1, ht1⟩
    refine ⟨m, hE, fun δ hδ => ?_⟩
    have hEte := hE δ hδ te
    have h := fun w => ctest_of_etest' (L.skew te) (L.ref te) hte (v := w) hEte
    exact ⟨(L.ctest_const hR hx hy (Or.inl rfl) δ te).1 (h _),
      (L.ctest_const hR hx hy (Or.inr rfl) δ te).1 (h _)⟩
  · push Not at hD
    have hnd : ∀ t, ¬ DirV (Bt t) x y (c t) := fun t hd => by
      rcases L.c_pair t with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1] at hd; exact hD _ (Or.inl rfl) ((L.dirV_const hR hx hy (Or.inl rfl) t).1 hd)
      · rw [h1] at hd; exact hD _ (Or.inr rfl) ((L.dirV_const hR hx hy (Or.inr rfl) t).1 hd)
    have hconst : ∀ t, Bt t x y = Bt 0 x y ∧
        ∀ δ, ETest (Bt t) (Gt t) x y δ ↔ ETest (Bt 0) (Gt 0) x y δ := by
      refine int_spread _ 0 ⟨rfl, fun δ => Iff.rfl⟩ (fun t _ ih => ?_) (fun t _ ih => ?_)
      · exact ⟨(L.etest_step0 hR hx hy (hnd t) 0).1.trans ih.1,
          fun δ => ((L.etest_step0 hR hx hy (hnd t) δ).2).trans (ih.2 δ)⟩
      · exact ⟨(L.etest_step0 hR hx hy (hnd t) 0).1.symm.trans ih.1,
          fun δ => ((L.etest_step0 hR hx hy (hnd t) δ).2).symm.trans (ih.2 δ)⟩
    have s0 := hM0 x y
    by_cases hE0 : Bt 0 x y = 0
    · -- no edge ever: the centres alone
      have hE : ∀ δ t, ETest (Bt t) (Gt t) x y δ := fun δ t => by
        have e := (hconst t).1; have s := L.skew t x y
        exact ⟨fun h => by omega, fun h => by omega⟩
      have full : ∀ v, (v = c 0 ∨ v = c 1) → Bt 0 x v ≠ 0 → Bt 0 y v ≠ 0 →
          (0 < Bt 0 x v ↔ 0 < Bt 0 y v) := by
        intro v hv a b
        have sx := hM0 x v; have sy := hM0 y v
        have := hD v hv
        unfold DirV at this
        push Not at this
        constructor <;> intro h <;> by_contra h'
        · exact absurd (this.1 h) (by omega)
        · exact absurd (this.2 h) (by omega)
      have cs : ∀ v, (v = c 0 ∨ v = c 1) → Bt 0 x v ≠ 0 → Bt 0 y v ≠ 0 → ∀ δ,
          (cost (Bt 0) (Gt 0) x v - cost (Bt 0) (Gt 0) y v - 1 ≤ δ ∧
            δ ≤ cost (Bt 0) (Gt 0) x v - cost (Bt 0) (Gt 0) y v + 1) →
          CTest (Bt 0) (Gt 0) x y v δ := by
        intro v hv a b δ hδ
        have sx := hM0 x v; have sy := hM0 y v
        have hs := full v hv a b
        rw [ctest_iff hM0]
        exact ⟨fun c d => by have := hs.1 c; omega, fun c d => by have := hs.2 c; omega,
          fun _ _ => hδ⟩
      by_cases ha : Bt 0 x (c 0) ≠ 0 ∧ Bt 0 y (c 0) ≠ 0
      · refine ⟨cost (Bt 0) (Gt 0) x (c 0) - cost (Bt 0) (Gt 0) y (c 0) - 1,
          fun δ _ t => hE δ t, fun δ hδ => ⟨cs _ (Or.inl rfl) ha.1 ha.2 δ (by omega), ?_⟩⟩
        by_cases hb : Bt 0 x (c 1) ≠ 0 ∧ Bt 0 y (c 1) ≠ 0
        · have sq := square_cost hM0 (L.ref 0) (x := x) (y := y) (a := c 0) (b := c 1) hxy
            (by simpa using (L.ne 0).symm) (by simpa using hR 0) hE0 ha.1 ha.2 hb.1 hb.2
            (full _ (Or.inl rfl) ha.1 ha.2) (full _ (Or.inr rfl) hb.1 hb.2)
          exact cs _ (Or.inr rfl) hb.1 hb.2 δ (by omega)
        · exact ctest_vacuous hM0 (by tauto) δ
      · by_cases hb : Bt 0 x (c 1) ≠ 0 ∧ Bt 0 y (c 1) ≠ 0
        · refine ⟨cost (Bt 0) (Gt 0) x (c 1) - cost (Bt 0) (Gt 0) y (c 1) - 1,
            fun δ _ t => hE δ t, fun δ hδ => ⟨ctest_vacuous hM0 (by tauto) δ,
              cs _ (Or.inr rfl) hb.1 hb.2 δ (by omega)⟩⟩
        · exact ⟨0, fun δ _ t => hE δ t, fun δ _ =>
            ⟨ctest_vacuous hM0 (by tauto) δ, ctest_vacuous hM0 (by tauto) δ⟩⟩
    · -- a persistent edge
      obtain ⟨m, hm0, hm1⟩ : ∃ m, ETest (Bt 0) (Gt 0) x y m ∧ ETest (Bt 0) (Gt 0) x y (m + 1) := by
        rcases lt_or_gt_of_ne hE0 with h | h
        · exact ⟨-Gt 0 y x, ⟨fun a => by omega, fun _ => by omega⟩,
            ⟨fun a => by omega, fun _ => by omega⟩⟩
        · exact ⟨Gt 0 x y - 1, ⟨fun _ => by omega, fun a => by omega⟩,
            ⟨fun _ => by omega, fun a => by omega⟩⟩
      refine ⟨m, fun δ hδ t => ?_, fun δ hδ => ?_⟩
      · rcases hδ with rfl | rfl
        · exact ((hconst t).2 _).2 hm0
        · exact ((hconst t).2 _).2 hm1
      · have h0 : ETest (Bt 0) (Gt 0) x y δ := by rcases hδ with rfl | rfl; exact hm0; exact hm1
        exact ⟨ctest_of_etest' hM0 (L.ref 0) hE0 h0, ctest_of_etest' hM0 (L.ref 0) hE0 h0⟩

end IsLine

end QuiverMutation.TLP

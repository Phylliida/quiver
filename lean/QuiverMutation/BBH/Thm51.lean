import QuiverMutation.BBH.RealCyclic

/-!
# Beineke–Brüstle–Hille, Theorem 5.1 b) and the integral / `C < 4` parts of Theorem 5.1 a)

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), Thm 5.1.

* `inFR_unique` — two points of `F` in one real `Γ̄`-orbit coincide (descent tree, no termination).
* `nonterm_bound` — for `C ≤ 4 − ε` and entries `≤ X`, a descent step whose result is not `(M1)`
  lowers the entry sum by at least `8ε / (X²(X + 2))`.
* `descent_counted` — hence the descent from such a triple reaches an `(M1)`-triple after at most
  `N + 1` steps, where `N·8ε/(X²(X+2)) ≥` the entry sum.
* **`bbh_thm_5_1b`** — Thm 5.1 b): on `X = {x, y, z > 2, C < 4}`, `F° = {f ∈ F | C(f) < 4}` is a
  fundamental domain for `Γ̄` (every orbit meets it exactly once), and `S₃·F°` is one for `Γ`.
-/

namespace QuiverMutation.BBH

/-! ### Uniqueness of the `F`-point in a real orbit -/

lemma InFR.rm1 {t : R3} (h : InFR t) : RM1 t := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  intro k
  rcases rfin3_cases k with rfl | rfl | rfl <;> simp only [rdelta_zero, rdelta_one, rdelta_two]
  · linarith
  · nlinarith
  · nlinarith

lemma RIsPerm.eq_of_inFR {t t' : R3} (h : RIsPerm t t') (ht : InFR t) (ht' : InFR t') : t = t' := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨a, b, c⟩ := t'
  simp only [RIsPerm, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -, -⟩ := ht
  obtain ⟨h1', h2', -, -⟩ := ht'
  simp only at h1 h2 h1' h2'
  simp only [Prod.mk.injEq]
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma rm1_no_step {t t' : R3} (hM : RM1 t) (h : RDStep t t') : False := by
  obtain ⟨k, hk, -⟩ := h; linarith [hM k]

/-- **Uniqueness of the minimal representative over `ℝ`.** Two points of `F` in one `Γ̄`-orbit
coincide. -/
theorem inFR_unique {f f' : R3} (hf : InFR f) (hf' : InFR f') (ho : ROrbit f f') : f = f' := by
  obtain ⟨m', hp, hd⟩ := orbit_sub_descent hf.inSR hf.rm1 ho
  rcases Relation.ReflTransGen.cases_head hd with h | ⟨c, hc, -⟩
  · subst h; exact hp.eq_of_inFR hf hf'
  · exact (rm1_no_step hf'.rm1 hc).elim

lemma RIsPerm.symm {t t' : R3} (h : RIsPerm t t') : RIsPerm t' t := by
  obtain ⟨x, y, z⟩ := t
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RIsPerm]

lemma RIsPerm.rm1 {t t' : R3} (h : RIsPerm t t') (hM : RM1 t) : RM1 t' := by
  obtain ⟨x, y, z⟩ := t
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hM
  · exact hM.rsw12
  · exact hM.rsw23
  · exact hM.rsw12.rsw23
  · exact hM.rsw23.rsw12
  · exact hM.rsw12.rsw23.rsw12

lemma RIsPerm.inSR {t t' : R3} (h : RIsPerm t t') (hS : InSR t) : InSR t' := hS.orbit h.orbit

/-- Sorting an `(M1)`-triple of `InSR` gives a point of `F`. -/
lemma exists_sortedR {m : R3} (hm : InSR m) (hM : RM1 m) : ∃ f, RIsPerm m f ∧ InFR f := by
  obtain ⟨x, y, z⟩ := m
  obtain ⟨hx, hy, hz, -⟩ := hm
  simp only at hx hy hz
  have h0 := hM 0; have h1 := hM 1; have h2 := hM 2
  simp only [rdelta_zero, rdelta_one, rdelta_two] at h0 h1 h2
  rcases le_total y x with hxy | hxy <;> rcases le_total z y with hyz | hyz <;>
    rcases le_total z x with hxz | hxz
  · exact ⟨(x, y, z), Or.inl rfl, hxy, hyz, hz, by linarith⟩
  · exact ⟨(x, y, z), Or.inl rfl, hxy, hyz, hz, by linarith⟩
  · exact ⟨(x, z, y), Or.inr (Or.inr (Or.inl rfl)), hxz, hyz, hy, by linarith⟩
  · exact ⟨(z, x, y), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hxz, hxy, hy, by linarith⟩
  · exact ⟨(y, x, z), Or.inr (Or.inl rfl), hxy, hxz, hz, by linarith⟩
  · exact ⟨(y, z, x), Or.inr (Or.inr (Or.inr (Or.inl rfl))), hyz, hxz, hx, by linarith⟩
  · exact ⟨(y, x, z), Or.inr (Or.inl rfl), hxy, hxz, hz, by linarith⟩
  · exact ⟨(z, y, x), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hyz, hxy, hx, by linarith⟩

/-! ### Quantitative termination for `C < 4` -/

/-- The step bound `8ε / (X²(X + 2))`. -/
noncomputable def stepC (ε X : ℝ) : ℝ := 8 * ε / (X ^ 2 * (X + 2))

lemma nonterm_core {x y z X ε : ℝ} (hε : 0 < ε) (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hyX : y ≤ X) (hzX : z ≤ X) (hC : fM (x, y, z) ≤ 4 - ε) (hd : y * z - 2 * x < 0)
    (hnt : ¬ RM1 (y * z - x, y, z)) : stepC ε X ≤ x - (y * z - x) := by
  simp only [fM_mk] at hC
  have hx' : 2 ≤ y * z - x := two_le_vieta_R hy hz hx (by linarith)
  unfold RM1 at hnt
  push Not at hnt
  obtain ⟨j, hj⟩ := hnt
  set δ := 2 * x - y * z with hδ
  have hδp : 0 < δ := by linarith
  have hid : (y ^ 2 - 4) * (z ^ 2 - 4) = δ ^ 2 + 4 * (4 - (x ^ 2 + y ^ 2 + z ^ 2 - x * y * z)) := by
    rw [hδ]; ring
  have hX : 2 ≤ X := le_trans hy hyX
  have hXp : 0 < X ^ 2 * (X + 2) := by positivity
  have key : 4 * ε ≤ X ^ 2 * (δ / 2 * (X + 2)) := by
    rcases rfin3_cases j with rfl | rfl | rfl <;> simp only [rdelta_zero, rdelta_one, rdelta_two] at hj
    · linarith
    · -- `x' < y`, hence `2(z − 2) < δ`
      have hlt : y * z - x < y := by nlinarith
      have hz' : 2 * (z - 2) < δ := by nlinarith
      have e1 : z ^ 2 - 4 ≤ δ / 2 * (X + 2) := by nlinarith
      have e2 : y ^ 2 - 4 ≤ X ^ 2 := by nlinarith
      have e3 : (y ^ 2 - 4) * (z ^ 2 - 4) ≤ X ^ 2 * (δ / 2 * (X + 2)) :=
        mul_le_mul e2 e1 (by nlinarith) (by positivity)
      nlinarith [sq_nonneg δ]
    · have hlt : y * z - x < z := by nlinarith
      have hy' : 2 * (y - 2) < δ := by nlinarith
      have e1 : y ^ 2 - 4 ≤ δ / 2 * (X + 2) := by nlinarith
      have e2 : z ^ 2 - 4 ≤ X ^ 2 := by nlinarith
      have e3 : (y ^ 2 - 4) * (z ^ 2 - 4) ≤ δ / 2 * (X + 2) * X ^ 2 :=
        mul_le_mul e1 e2 (by nlinarith) (by positivity)
      nlinarith [sq_nonneg δ]
  unfold stepC
  rw [div_le_iff₀ hXp]
  nlinarith

lemma rm1_rsw12_iff {t : R3} : RM1 (rsw12 t) ↔ RM1 t :=
  ⟨fun h => by simpa using h.rsw12, fun h => h.rsw12⟩

lemma rm1_rsw23_iff {t : R3} : RM1 (rsw23 t) ↔ RM1 t :=
  ⟨fun h => by simpa using h.rsw23, fun h => h.rsw23⟩

/-- **The non-terminal step bound.** -/
lemma nonterm_bound {t : R3} {X ε : ℝ} (hε : 0 < ε) (ht : InSR t)
    (hX : t.1 ≤ X ∧ t.2.1 ≤ X ∧ t.2.2 ≤ X) (hC : fM t ≤ 4 - ε) {k : Fin 3} (hk : rdelta k t < 0)
    (hnt : ¬ RM1 (rmu k t)) : stepC ε X ≤ rsum t - rsum (rmu k t) := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz, -⟩ := ht
  obtain ⟨hxX, hyX, hzX⟩ := hX
  simp only at hx hy hz hxX hyX hzX
  rcases rfin3_cases k with rfl | rfl | rfl <;>
    simp only [rdelta_zero, rdelta_one, rdelta_two, rmu_zero, rmu_one, rmu_two] at hk hnt ⊢ <;>
    simp only [rsum]
  · have := nonterm_core hε hx hy hz hyX hzX hC hk hnt; linarith
  · have hnt' : ¬ RM1 (x * z - y, x, z) := by
      intro h; apply hnt; have := h.rsw12; simpa using this
    have hC' : fM (y, x, z) ≤ 4 - ε := by rw [← fM_rsw12]; simpa using hC
    have := nonterm_core hε hy hx hz hxX hzX hC' (by linarith) hnt'; linarith
  · have hnt' : ¬ RM1 (x * y - z, x, y) := by
      intro h; apply hnt; have := h.rsw12.rsw23; simpa using this
    have hC' : fM (z, x, y) ≤ 4 - ε := by
      have e : fM (z, x, y) = fM (x, y, z) := by simp; ring
      rw [e]; exact hC
    have := nonterm_core hε hz hx hy hxX hyX hC' (by linarith) hnt'; linarith

/-- Ascending along a word: `ractW (k :: w) m = μ_k (ractW w m)`. -/
def ractW : List (Fin 3) → R3 → R3
  | [], t => t
  | k :: w, t => rmu k (ractW w t)

/-- **Counted descent for `C < 4`.** -/
lemma descent_counted {ε X : ℝ} (hε : 0 < ε) (hX : 2 ≤ X) :
    ∀ N : ℕ, ∀ t : R3, InSR t → fM t ≤ 4 - ε → (t.1 ≤ X ∧ t.2.1 ≤ X ∧ t.2.2 ≤ X) →
      rsum t ≤ N * stepC ε X →
      ∃ m w, RM1 m ∧ Relation.ReflTransGen RDStep t m ∧ w.length ≤ N + 1 ∧ t = ractW w m := by
  have hc : 0 < stepC ε X := by unfold stepC; positivity
  intro N
  induction N with
  | zero =>
    intro t ht _ _ hs
    obtain ⟨h1, h2, h3, -⟩ := ht
    simp [rsum] at hs; linarith
  | succ N ih =>
    intro t ht hC hX' hs
    by_cases hM : RM1 t
    · exact ⟨t, [], hM, Relation.ReflTransGen.refl, by simp, rfl⟩
    · unfold RM1 at hM
      push Not at hM
      obtain ⟨k, hk⟩ := hM
      have ht1 : InSR (rmu k t) := ht.rgen (RGen.muStep k t)
      have hstep : RDStep t (rmu k t) := ⟨k, hk, rfl⟩
      by_cases hM1 : RM1 (rmu k t)
      · exact ⟨rmu k t, [k], hM1, Relation.ReflTransGen.single hstep, by simp,
          by simp [ractW]⟩
      · have hb := nonterm_bound hε ht hX' hC hk hM1
        have hC1 : fM (rmu k t) ≤ 4 - ε := by rw [fM_rmu]; exact hC
        have hX1 : (rmu k t).1 ≤ X ∧ (rmu k t).2.1 ≤ X ∧ (rmu k t).2.2 ≤ X := by
          obtain ⟨x, y, z⟩ := t
          obtain ⟨hxX, hyX, hzX⟩ := hX'
          simp only at hxX hyX hzX
          rcases rfin3_cases k with rfl | rfl | rfl <;>
            simp only [rdelta_zero, rdelta_one, rdelta_two] at hk <;>
            simp only [rmu_zero, rmu_one, rmu_two] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
        have hs1 : rsum (rmu k t) ≤ N * stepC ε X := by push_cast at hs; linarith
        obtain ⟨m, w, hm, hd, hw, he⟩ := ih _ ht1 hC1 hX1 hs1
        refine ⟨m, k :: w, hm, Relation.ReflTransGen.head hstep hd, by simp; omega, ?_⟩
        simp only [ractW]; rw [← he, rmu_rmu]

/-- For `C < 4` the descent terminates in an `(M1)`-triple. -/
lemma exists_rm1_of_lt_four {t : R3} (ht : InSR t) (hC : fM t < 4) :
    ∃ m, RM1 m ∧ Relation.ReflTransGen RDStep t m := by
  set ε := 4 - fM t with hε
  set X := t.1 + t.2.1 + t.2.2 with hXd
  have hεp : 0 < ε := by linarith
  have hX : 2 ≤ X := by linarith [ht.1, ht.2.1, ht.2.2.1]
  have hc : 0 < stepC ε X := by unfold stepC; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (rsum t / stepC ε X)
  have hs : rsum t ≤ N * stepC ε X := by rw [div_lt_iff₀ hc] at hN; linarith
  obtain ⟨m, -, hm, hd, -, -⟩ := descent_counted hεp hX N t ht (by linarith)
    ⟨by linarith [ht.2.1, ht.2.2.1], by linarith [ht.1, ht.2.2.1], by linarith [ht.1, ht.2.1]⟩ hs
  exact ⟨m, hm, hd⟩

lemma rtc_rdstep_orbit {t m : R3} (h : Relation.ReflTransGen RDStep t m) : ROrbit t m := by
  induction h with
  | refl => exact ROrbit.refl _
  | tail _ hs ih => obtain ⟨k, -, rfl⟩ := hs; exact ih.step (RGen.muStep k _)

/-- The `Γ`-orbit relation (mutations only) on real triples. -/
def RMuOrbit : R3 → R3 → Prop := Relation.ReflTransGen (fun t t' => ∃ k, t' = rmu k t)

lemma rtc_rdstep_muOrbit {t m : R3} (h : Relation.ReflTransGen RDStep t m) : RMuOrbit t m := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => obtain ⟨k, -, rfl⟩ := hs; exact ih.tail ⟨k, rfl⟩

lemma RMuOrbit.orbit {t t' : R3} (h : RMuOrbit t t') : ROrbit t t' := by
  induction h with
  | refl => exact ROrbit.refl _
  | tail _ hs ih => obtain ⟨k, rfl⟩ := hs; exact ih.step (RGen.muStep k _)

lemma RMuOrbit.symm {t t' : R3} (h : RMuOrbit t t') : RMuOrbit t' t := by
  refine Relation.ReflTransGen.symmetric (fun a b h => ?_) h
  obtain ⟨k, rfl⟩ := h; exact ⟨k, (rmu_rmu k a).symm⟩

/-- The descent tree for `Γ`: the `Γ`-orbit of an `(M1)`-point `m` of `InSR` descends to `m`. -/
theorem muOrbit_sub_descent {m : R3} (hm : InSR m) (hM : RM1 m) {u : R3} (ho : RMuOrbit m u) :
    Relation.ReflTransGen RDStep u m := by
  induction ho with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hab hs ih =>
    have hbS : InSR b := hm.orbit (RMuOrbit.orbit hab)
    obtain ⟨k, rfl⟩ := hs
    rcases Relation.ReflTransGen.cases_head ih with hbm | ⟨b1, hb1, hb1m⟩
    · subst hbm
      rcases (hM k).lt_or_eq with hk | hk
      · exact Relation.ReflTransGen.single ⟨k, by rw [rdelta_rmu]; linarith, (rmu_rmu k b).symm⟩
      · rw [rmu_eq_self hk.symm]
    · obtain ⟨j, hj, rfl⟩ := hb1
      by_cases hkj : k = j
      · subst hkj; exact hb1m
      · have hup : 0 < rdelta k b := rup_of_down hbS.ge_two (Ne.symm hkj) hj
        exact Relation.ReflTransGen.head ⟨k, by rw [rdelta_rmu]; linarith, (rmu_rmu k b).symm⟩ ih

/-! ### Theorem 5.1 b) -/

/-- The set `{(x, y, z) | x, y, z > 2, C(x, y, z) < 4}` of Thm 5.1 b). -/
def X51 : Set R3 := {t | 2 < t.1 ∧ 2 < t.2.1 ∧ 2 < t.2.2 ∧ fM t < 4}

/-- `F° = F ∖ {(x, x, 2) | x ≥ 2} = {f ∈ F | C(f) < 4}` (BBH §5). -/
def Fo : Set R3 := {f | InFR f ∧ fM f < 4}

/-- `S₃ · F°`. -/
def S3Fo : Set R3 := {u | ∃ f ∈ Fo, RIsPerm f u}

lemma two_lt_vieta_R {x y z : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 < z)
    (hC : x ^ 2 + y ^ 2 + z ^ 2 - x * y * z < 4) : 2 < x * y - z := by
  have hid : (z - 2) * (x * y - z - 2) = (x - y) ^ 2 + 4 - (x ^ 2 + y ^ 2 + z ^ 2 - x * y * z) := by
    ring
  have h1 : 0 < (z - 2) * (x * y - z - 2) := by rw [hid]; nlinarith [sq_nonneg (x - y)]
  by_contra h
  push Not at h
  have : (z - 2) * (x * y - z - 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

lemma X51_rgen {t t' : R3} (h : t ∈ X51) (hg : RGen t t') : t' ∈ X51 := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨hx, hy, hz, hC⟩ := h
  simp only [fM_mk] at hx hy hz hC
  cases hg with
  | muStep k =>
    rcases rfin3_cases k with rfl | rfl | rfl <;> simp only [X51, Set.mem_setOf_eq, rmu_zero,
      rmu_one, rmu_two, fM_mk]
    · exact ⟨two_lt_vieta_R hy.le hz.le hx (by linarith), hy, hz, by nlinarith⟩
    · exact ⟨hx, two_lt_vieta_R hx.le hz.le hy (by linarith), hz, by nlinarith⟩
    · exact ⟨hx, hy, two_lt_vieta_R hx.le hy.le hz hC, by nlinarith⟩
  | s12 => exact ⟨hy, hx, hz, by simp only [rsw12_mk, fM_mk]; linarith⟩
  | s23 => exact ⟨hx, hz, hy, by simp only [rsw23_mk, fM_mk]; linarith⟩

lemma X51_orbit {t t' : R3} (h : t ∈ X51) (ho : ROrbit t t') : t' ∈ X51 := by
  induction ho with
  | refl => exact h
  | tail _ hs ih => exact X51_rgen ih hs

lemma X51_inSR {t : R3} (h : t ∈ X51) : InSR t := ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

lemma Fo_sub_X51 : Fo ⊆ X51 := by
  rintro ⟨x, y, z⟩ ⟨⟨h1, h2, h3, h4⟩, hC⟩
  simp only at h1 h2 h3 h4
  simp only [fM_mk] at hC
  have hz : 2 < z := by
    rcases eq_or_lt_of_le h3 with h | h
    · subst h
      have : x = y := by linarith
      subst this
      exfalso; nlinarith
    · exact h
  exact ⟨by linarith, by linarith, hz, by simpa using hC⟩

/-- **BBH Theorem 5.1 b).** Consider `X = {(x, y, z) | x, y, z > 2, C(x, y, z) < 4}`. It is a union of
`Γ̄`-orbits; `F° ⊆ X` is a fundamental domain for the action of `Γ̄` on `X` (every orbit meets `F°` in
exactly one point), and `S₃ · F°` is a fundamental domain for the action of `Γ` (every `Γ`-orbit in `X`
meets `S₃ · F°` in exactly one point). -/
theorem bbh_thm_5_1b :
    Fo ⊆ X51 ∧ (∀ t ∈ X51, ∀ t', ROrbit t t' → t' ∈ X51) ∧
    (∀ t ∈ X51, ∃! f, f ∈ Fo ∧ ROrbit t f) ∧
    (∀ t ∈ X51, ∃! u, u ∈ S3Fo ∧ RMuOrbit t u) := by
  refine ⟨Fo_sub_X51, fun t ht t' ho => X51_orbit ht ho, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨m, hm, hd⟩ := exists_rm1_of_lt_four (X51_inSR ht) ht.2.2.2
    have hmo := rtc_rdstep_orbit hd
    obtain ⟨f, hp, hf⟩ := exists_sortedR ((X51_inSR ht).orbit hmo) hm
    have hfo : ROrbit t f := hmo.trans hp.orbit
    have hfC : fM f < 4 := by rw [hfo.fM_eq]; exact ht.2.2.2
    refine ⟨f, ⟨⟨hf, hfC⟩, hfo⟩, fun g ⟨⟨hg, _⟩, hgo⟩ => ?_⟩
    exact (inFR_unique hf hg (hfo.symm.trans hgo)).symm
  · obtain ⟨m, hm, hd⟩ := exists_rm1_of_lt_four (X51_inSR ht) ht.2.2.2
    have hmo := rtc_rdstep_muOrbit hd
    obtain ⟨f, hp, hf⟩ := exists_sortedR ((X51_inSR ht).orbit hmo.orbit) hm
    have hfC : fM f < 4 := by
      rw [hp.fM_eq, hmo.orbit.fM_eq]; exact ht.2.2.2
    refine ⟨m, ⟨⟨f, ⟨hf, hfC⟩, hp.symm⟩, hmo⟩, fun u ⟨⟨g, ⟨hg, _⟩, hgu⟩, huo⟩ => ?_⟩
    have huM : RM1 u := hgu.rm1 hg.rm1
    have hmS : InSR m := (X51_inSR ht).orbit hmo.orbit
    have hd' := muOrbit_sub_descent hmS hm (hmo.symm.trans huo)
    rcases Relation.ReflTransGen.cases_head hd' with h | ⟨c, hc, -⟩
    · exact h
    · exact (rm1_no_step huM hc).elim

end QuiverMutation.BBH

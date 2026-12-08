import QuiverMutation.BBH.Thm51

/-!
# Beineke–Brüstle–Hille, Theorem 5.1 a) (the true parts)

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), Thm 5.1 a):
"Let `(x, y, z)` be a real cluster-cyclic triple. Then there exists a unique triple `f(x, y, z)` in `F`
that is in the closure of the orbit `Γ̄(x, y, z)`. If the triple `(x, y, z)` is integral or of Markov
constant strictly less than `4` then `f(x, y, z) ∈ F ∩ Γ̄(x, y, z)`."

* `exists_F_in_closure` — existence holds for every real cluster-cyclic triple (if the descent does
  not terminate, a limit point of the descent sequence is an `(M1)`-point; Bolzano–Weierstrass).
* `orbit_inter_ball_finite` — for `C < 4` the orbit is discrete (counted descent).
* `closure_eq_of_int` — integral orbits are closed.
* **`bbh_thm_5_1a`** — existence for all real cluster-cyclic triples, and, when `C < 4` or the triple
  is integral, uniqueness in the closure and membership in the orbit. (Uniqueness fails in general:
  `bbh_thm_5_1a_false`.)
-/

namespace QuiverMutation.BBH

open Filter Topology Set

/-! ### Permutations and closures -/

lemma image_perm_sub {S : Set R3} (hS : ∀ u ∈ S, ∀ u', RIsPerm u u' → u' ∈ S) (σ : R3 → R3)
    (hσ : ∀ u, RIsPerm u (σ u)) (hc : Continuous σ) {L : R3} (hL : L ∈ closure S) :
    σ L ∈ closure S := by
  have h1 : σ '' closure S ⊆ closure (σ '' S) := image_closure_subset_closure_image hc
  have h2 : σ '' S ⊆ S := by rintro _ ⟨u, hu, rfl⟩; exact hS u hu _ (hσ u)
  exact closure_mono h2 (h1 ⟨L, hL, rfl⟩)

lemma closure_perm_closed {S : Set R3} (hS : ∀ u ∈ S, ∀ u', RIsPerm u u' → u' ∈ S) {L f : R3}
    (hL : L ∈ closure S) (hp : RIsPerm L f) : f ∈ closure S := by
  obtain ⟨x, y, z⟩ := L
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hL
  · exact image_perm_sub hS (fun u => (u.2.1, u.1, u.2.2)) (fun u => Or.inr (Or.inl rfl))
      (by fun_prop) hL
  · exact image_perm_sub hS (fun u => (u.1, u.2.2, u.2.1)) (fun u => Or.inr (Or.inr (Or.inl rfl)))
      (by fun_prop) hL
  · exact image_perm_sub hS (fun u => (u.2.1, u.2.2, u.1))
      (fun u => Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by fun_prop) hL
  · exact image_perm_sub hS (fun u => (u.2.2, u.1, u.2.1))
      (fun u => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by fun_prop) hL
  · exact image_perm_sub hS (fun u => (u.2.2, u.2.1, u.1))
      (fun u => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (by fun_prop) hL

lemma orbit_perm_closed (t : R3) :
    ∀ u ∈ {q | ROrbit t q}, ∀ u', RIsPerm u u' → u' ∈ {q | ROrbit t q} :=
  fun _ hu _ hp => ROrbit.trans hu hp.orbit

/-! ### Existence of an `F`-point in the closure -/

/-- `min(δ₀, δ₁, δ₂)`. -/
def rdmin (u : R3) : ℝ := min (rdelta 0 u) (min (rdelta 1 u) (rdelta 2 u))

lemma continuous_rdmin : Continuous rdmin := by
  have e : rdmin = fun u : R3 => min (u.2.1 * u.2.2 - 2 * u.1)
      (min (u.1 * u.2.2 - 2 * u.2.1) (u.1 * u.2.1 - 2 * u.2.2)) := by
    funext ⟨x, y, z⟩; simp [rdmin]
  rw [e]; fun_prop

lemma rdmin_le (k : Fin 3) (u : R3) : rdmin u ≤ rdelta k u := by
  unfold rdmin
  rcases rfin3_cases k with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

lemma rdmin_eq {u : R3} (hu : InSR u) {k : Fin 3} (hk : rdelta k u < 0) : rdmin u = rdelta k u := by
  have hge : ∀ j, rdelta k u ≤ rdelta j u := fun j => by
    by_cases hj : j = k
    · rw [hj]
    · exact le_of_lt (lt_trans hk (rup_of_down hu.ge_two (Ne.symm hj) hk))
  apply le_antisymm (rdmin_le k u)
  unfold rdmin
  exact le_min (hge 0) (le_min (hge 1) (hge 2))

lemma rm1_of_rdmin {u : R3} (h : 0 ≤ rdmin u) : RM1 u := fun k => le_trans h (rdmin_le k u)

lemma isClosed_InSR : IsClosed {u : R3 | InSR u} := by
  have : {u : R3 | InSR u} = {u | 2 ≤ u.1} ∩ {u | 2 ≤ u.2.1} ∩ {u | 2 ≤ u.2.2} ∩ {u | fM u ≤ 4} := by
    ext u; simp [InSR, and_assoc]
  rw [this]
  refine (((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const (continuous_fst.comp continuous_snd))).inter
    (isClosed_le continuous_const (continuous_snd.comp continuous_snd))).inter
    (isClosed_le continuous_fM continuous_const)

lemma norm_le_of_entries {u : R3} {X : ℝ} (h1 : |u.1| ≤ X) (h2 : |u.2.1| ≤ X) (h3 : |u.2.2| ≤ X) :
    ‖u‖ ≤ X := by
  obtain ⟨x, y, z⟩ := u
  simp only [Prod.norm_def, Real.norm_eq_abs] at *
  exact max_le h1 (max_le h2 h3)

lemma rmu_entries_le {u : R3} {k : Fin 3} {X : ℝ} (hk : rdelta k u < 0)
    (h : u.1 ≤ X ∧ u.2.1 ≤ X ∧ u.2.2 ≤ X) :
    (rmu k u).1 ≤ X ∧ (rmu k u).2.1 ≤ X ∧ (rmu k u).2.2 ≤ X := by
  obtain ⟨x, y, z⟩ := u
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  rcases rfin3_cases k with rfl | rfl | rfl <;> simp only [rdelta_zero, rdelta_one, rdelta_two] at hk <;>
    simp only [rmu_zero, rmu_one, rmu_two] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **Existence (all real cluster-cyclic triples).** -/
theorem exists_F_in_closure {t : R3} (ht : InSR t) :
    ∃ f, InFR f ∧ f ∈ closure {q | ROrbit t q} := by
  by_cases hterm : ∃ m, RM1 m ∧ Relation.ReflTransGen RDStep t m
  · obtain ⟨m, hm, hd⟩ := hterm
    have hmo := rtc_rdstep_orbit hd
    obtain ⟨f, hp, hf⟩ := exists_sortedR (ht.orbit hmo) hm
    exact ⟨f, hf, subset_closure (hmo.trans hp.orbit)⟩
  · push Not at hterm
    -- the descent sequence
    classical
    let next : R3 → R3 := fun u => if h : ∃ k, rdelta k u < 0 then rmu (Classical.choose h) u else u
    let d : ℕ → R3 := fun n => next^[n] t
    have hds : ∀ n, d (n + 1) = next (d n) := fun n => Function.iterate_succ_apply' _ _ _
    set X0 := t.1 + t.2.1 + t.2.2 with hX0
    have hinv : ∀ n, Relation.ReflTransGen RDStep t (d n) ∧ (d n).1 ≤ X0 ∧ (d n).2.1 ≤ X0 ∧
        (d n).2.2 ≤ X0 := by
      intro n
      induction n with
      | zero =>
        refine ⟨Relation.ReflTransGen.refl, ?_, ?_, ?_⟩ <;> simp only [d, Function.iterate_zero, id] <;>
          linarith [ht.1, ht.2.1, ht.2.2.1]
      | succ n ih =>
        obtain ⟨hr, h1, h2, h3⟩ := ih
        have hnm : ¬ RM1 (d n) := fun h => hterm _ h hr
        unfold RM1 at hnm; push Not at hnm
        have hex : ∃ k, rdelta k (d n) < 0 := hnm
        have hk := Classical.choose_spec hex
        have e : d (n + 1) = rmu (Classical.choose hex) (d n) := by
          rw [hds]; simp only [next, dif_pos hex]
        rw [e]
        exact ⟨hr.tail ⟨_, hk, rfl⟩, rmu_entries_le hk ⟨h1, h2, h3⟩⟩
    have hS : ∀ n, InSR (d n) := fun n => ht.orbit (rtc_rdstep_orbit (hinv n).1)
    have hstep : ∀ n, rdmin (d n) = rsum (d (n + 1)) - rsum (d n) := by
      intro n
      have hnm : ¬ RM1 (d n) := fun h => hterm _ h (hinv n).1
      unfold RM1 at hnm; push Not at hnm
      have hex : ∃ k, rdelta k (d n) < 0 := hnm
      have hk := Classical.choose_spec hex
      have e : d (n + 1) = rmu (Classical.choose hex) (d n) := by
        rw [hds]; simp only [next, dif_pos hex]
      rw [e, rsum_rmu, rdmin_eq (hS n) hk]; ring
    -- the entry sums converge, so `rdmin (d n) → 0`
    have hanti : Antitone (fun n => rsum (d n)) := by
      apply antitone_nat_of_succ_le
      intro n
      have h1 := hstep n
      have hnm : ¬ RM1 (d n) := fun h => hterm _ h (hinv n).1
      have : rdmin (d n) < 0 := by
        by_contra h; push Not at h; exact hnm (rm1_of_rdmin h)
      linarith
    have hbdd : BddBelow (range fun n => rsum (d n)) := by
      refine ⟨6, ?_⟩
      rintro _ ⟨n, rfl⟩
      have := hS n
      simp only [rsum]; linarith [this.1, this.2.1, this.2.2.1]
    have hconv := tendsto_atTop_ciInf hanti hbdd
    have hmin : Tendsto (fun n => rdmin (d n)) atTop (𝓝 0) := by
      have h2 := (hconv.comp (tendsto_add_atTop_nat 1)).sub hconv
      simp only [sub_self] at h2
      refine h2.congr fun n => ?_
      simp only [Function.comp_apply]; rw [hstep n]
    -- Bolzano–Weierstrass
    have hball : ∀ n, d n ∈ Metric.closedBall (0 : R3) X0 := by
      intro n
      rw [Metric.mem_closedBall, dist_zero_right]
      obtain ⟨-, h1, h2, h3⟩ := hinv n
      have hs := hS n
      exact norm_le_of_entries (by rw [abs_of_nonneg (by linarith [hs.1])]; exact h1)
        (by rw [abs_of_nonneg (by linarith [hs.2.1])]; exact h2)
        (by rw [abs_of_nonneg (by linarith [hs.2.2.1])]; exact h3)
    obtain ⟨L, -, φ, hφ, hL⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hball
    have hLS : InSR L := isClosed_InSR.mem_of_tendsto hL (Eventually.of_forall fun n => hS _)
    have hLmin : rdmin L = 0 := by
      have h1 : Tendsto (fun n => rdmin (d (φ n))) atTop (𝓝 (rdmin L)) :=
        (continuous_rdmin.tendsto L).comp hL
      have h2 : Tendsto (fun n => rdmin (d (φ n))) atTop (𝓝 0) := hmin.comp hφ.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hLM : RM1 L := rm1_of_rdmin hLmin.ge
    obtain ⟨f, hp, hf⟩ := exists_sortedR hLS hLM
    have hLc : L ∈ closure {q | ROrbit t q} :=
      mem_closure_of_tendsto hL (Eventually.of_forall fun n => rtc_rdstep_orbit (hinv (φ n)).1)
    exact ⟨f, hf, closure_perm_closed (orbit_perm_closed t) hLc hp⟩

/-! ### Discreteness of the orbit for `C < 4` -/

/-- The six permutations of a triple. -/
def perms6 (f : R3) : Set R3 :=
  {(f.1, f.2.1, f.2.2), (f.2.1, f.1, f.2.2), (f.1, f.2.2, f.2.1), (f.2.1, f.2.2, f.1),
    (f.2.2, f.1, f.2.1), (f.2.2, f.2.1, f.1)}

lemma perms6_finite (f : R3) : (perms6 f).Finite := by
  simp only [perms6]
  exact ((((((finite_singleton _).insert _).insert _).insert _).insert _).insert _)

lemma mem_perms6 {f m : R3} (h : RIsPerm f m) : m ∈ perms6 f := by
  simp only [perms6, mem_insert_iff, mem_singleton_iff]
  rcases h with h | h | h | h | h | h <;> simp [h]

lemma abs_le_norm_entries (u : R3) : |u.1| ≤ ‖u‖ ∧ |u.2.1| ≤ ‖u‖ ∧ |u.2.2| ≤ ‖u‖ := by
  obtain ⟨x, y, z⟩ := u
  simp only [Prod.norm_def, Real.norm_eq_abs]
  exact ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _)⟩

/-- **For `C < 4` the orbit meets every unit ball in finitely many points.** -/
theorem orbit_inter_ball_finite {t f : R3} (ht : InSR t) (hC : fM t < 4) (hf : InFR f)
    (hfo : ROrbit t f) (g : R3) : ({q | ROrbit t q} ∩ Metric.ball g 1).Finite := by
  set ε := 4 - fM t with hε
  have hεp : 0 < ε := by linarith
  set X := ‖g‖ + 3 with hX
  have hX2 : 2 ≤ X := by have := norm_nonneg g; linarith
  have hc : 0 < stepC ε X := by unfold stepC; positivity
  set N := ⌈3 * X / stepC ε X⌉₊ with hN
  have hfin : (image2 (fun w m => ractW w m) {w : List (Fin 3) | w.length ≤ N + 1}
      (perms6 f)).Finite :=
    (List.finite_length_le (Fin 3) (N + 1)).image2 _ (perms6_finite f)
  refine hfin.subset fun u ⟨huo, hub⟩ => ?_
  have huS : InSR u := ht.orbit huo
  have hnu : ‖u‖ ≤ ‖g‖ + 1 := by
    have h1 := norm_le_norm_add_norm_sub' u g
    rw [Metric.mem_ball, dist_eq_norm] at hub
    linarith
  obtain ⟨e1, e2, e3⟩ := abs_le_norm_entries u
  have hX' : u.1 ≤ X ∧ u.2.1 ≤ X ∧ u.2.2 ≤ X := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [le_abs_self u.1, le_abs_self u.2.1, le_abs_self u.2.2]
  have hs : rsum u ≤ N * stepC ε X := by
    have h1 : rsum u ≤ 3 * X := by simp only [rsum]; linarith [hX'.1, hX'.2.1, hX'.2.2]
    have h2 : 3 * X / stepC ε X ≤ N := Nat.le_ceil _
    rw [div_le_iff₀ hc] at h2; linarith
  have hCu : fM u ≤ 4 - ε := by rw [huo.fM_eq]; linarith [hε]
  obtain ⟨m, w, hm, hd, hw, he⟩ := descent_counted hεp hX2 N u huS hCu hX' hs
  have hmo : ROrbit t m := huo.trans (rtc_rdstep_orbit hd)
  obtain ⟨fm, hp, hfm⟩ := exists_sortedR (ht.orbit hmo) hm
  have hfe : f = fm := inFR_unique hf hfm (hfo.symm.trans (hmo.trans hp.orbit))
  subst hfe
  exact ⟨w, hw, m, mem_perms6 hp.symm, he.symm⟩

/-- A point of the closure of `S` lies in `S` if `S` meets the unit ball around it finitely. -/
lemma mem_of_mem_closure_of_finite {S : Set R3} {g : R3} (hg : g ∈ closure S)
    (hfin : (S ∩ Metric.ball g 1).Finite) : g ∈ S := by
  have h1 : g ∈ closure (S ∩ Metric.ball g 1) := by
    rw [mem_closure_iff_nhds] at hg ⊢
    intro U hU
    obtain ⟨q, hqU, hqS⟩ := hg (U ∩ Metric.ball g 1)
      (Filter.inter_mem hU (Metric.ball_mem_nhds g one_pos))
    exact ⟨q, hqU.1, hqS, hqU.2⟩
  rw [hfin.isClosed.closure_eq] at h1
  exact h1.1

/-! ### Integral triples -/

/-- `t` has integer entries. -/
def IsIntT (t : R3) : Prop := ∃ a b c : ℤ, t = ((a : ℝ), (b : ℝ), (c : ℝ))

lemma IsIntT.rgen {t t' : R3} (h : IsIntT t) (hg : RGen t t') : IsIntT t' := by
  obtain ⟨a, b, c, rfl⟩ := h
  cases hg with
  | muStep k =>
    rcases rfin3_cases k with rfl | rfl | rfl
    · exact ⟨b * c - a, b, c, by simp⟩
    · exact ⟨a, a * c - b, c, by simp⟩
    · exact ⟨a, b, a * b - c, by simp⟩
  | s12 => exact ⟨b, a, c, rfl⟩
  | s23 => exact ⟨a, c, b, rfl⟩

lemma IsIntT.orbit {t t' : R3} (h : IsIntT t) (ho : ROrbit t t') : IsIntT t' := by
  induction ho with
  | refl => exact h
  | tail _ hs ih => exact ih.rgen hs

/-- Sets of integral triples are closed. -/
lemma closure_eq_of_int {S : Set R3} (hS : ∀ s ∈ S, IsIntT s) : closure S = S := by
  apply subset_antisymm _ subset_closure
  intro g hg
  apply mem_of_mem_closure_of_finite hg
  set A := Finset.Icc (⌊g.1⌋ - 1) (⌈g.1⌉ + 1) ×ˢ (Finset.Icc (⌊g.2.1⌋ - 1) (⌈g.2.1⌉ + 1) ×ˢ
    Finset.Icc (⌊g.2.2⌋ - 1) (⌈g.2.2⌉ + 1))
  refine ((A : Set (ℤ × ℤ × ℤ)).toFinite.image
    (fun p : ℤ × ℤ × ℤ => ((p.1 : ℝ), (p.2.1 : ℝ), (p.2.2 : ℝ)))).subset ?_
  rintro s ⟨hsS, hsb⟩
  obtain ⟨a, b, c, rfl⟩ := hS s hsS
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hsb
  simp only [max_lt_iff] at hsb
  obtain ⟨h1, h2, h3⟩ := hsb
  rw [abs_lt] at h1 h2 h3
  refine ⟨(a, b, c), ?_, rfl⟩
  simp only [A, Finset.coe_product, Finset.coe_Icc, mem_prod, mem_Icc]
  have f1 := Int.floor_le g.1; have f2 := Int.floor_le g.2.1; have f3 := Int.floor_le g.2.2
  have c1 := Int.le_ceil g.1; have c2 := Int.le_ceil g.2.1; have c3 := Int.le_ceil g.2.2
  have l1 := Int.lt_floor_add_one g.1; have l2 := Int.lt_floor_add_one g.2.1
  have l3 := Int.lt_floor_add_one g.2.2
  have u1 := Int.ceil_lt_add_one g.1; have u2 := Int.ceil_lt_add_one g.2.1
  have u3 := Int.ceil_lt_add_one g.2.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    first
    | (have : ((⌊g.1⌋ - 1 : ℤ) : ℝ) < (a : ℝ) + 1 := by push_cast; linarith
       exact_mod_cast (Int.lt_add_one_iff.1 (by exact_mod_cast this)))
    | (have : (a : ℝ) < ((⌈g.1⌉ + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
       exact Int.lt_add_one_iff.1 (by exact_mod_cast this))
    | (have : ((⌊g.2.1⌋ - 1 : ℤ) : ℝ) < (b : ℝ) + 1 := by push_cast; linarith
       exact_mod_cast (Int.lt_add_one_iff.1 (by exact_mod_cast this)))
    | (have : (b : ℝ) < ((⌈g.2.1⌉ + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
       exact Int.lt_add_one_iff.1 (by exact_mod_cast this))
    | (have : ((⌊g.2.2⌋ - 1 : ℤ) : ℝ) < (c : ℝ) + 1 := by push_cast; linarith
       exact_mod_cast (Int.lt_add_one_iff.1 (by exact_mod_cast this)))
    | (have : (c : ℝ) < ((⌈g.2.2⌉ + 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
       exact Int.lt_add_one_iff.1 (by exact_mod_cast this))

/-- Integral descent steps lower the entry sum by at least `1`. -/
lemma int_step_le {u : R3} (hu : IsIntT u) {k : Fin 3} (hk : rdelta k u < 0) : rdelta k u ≤ -1 := by
  obtain ⟨a, b, c, rfl⟩ := hu
  rcases rfin3_cases k with rfl | rfl | rfl <;> simp only [rdelta_zero, rdelta_one, rdelta_two] at hk ⊢
  · have : ((b * c - 2 * a : ℤ) : ℝ) < 0 := by push_cast; linarith
    have : b * c - 2 * a ≤ -1 := by have := (Int.cast_lt_zero).1 this; omega
    have : ((b * c - 2 * a : ℤ) : ℝ) ≤ -1 := by exact_mod_cast this
    push_cast at this; linarith
  · have : ((a * c - 2 * b : ℤ) : ℝ) < 0 := by push_cast; linarith
    have : a * c - 2 * b ≤ -1 := by have := (Int.cast_lt_zero).1 this; omega
    have : ((a * c - 2 * b : ℤ) : ℝ) ≤ -1 := by exact_mod_cast this
    push_cast at this; linarith
  · have : ((a * b - 2 * c : ℤ) : ℝ) < 0 := by push_cast; linarith
    have : a * b - 2 * c ≤ -1 := by have := (Int.cast_lt_zero).1 this; omega
    have : ((a * b - 2 * c : ℤ) : ℝ) ≤ -1 := by exact_mod_cast this
    push_cast at this; linarith

lemma int_descent : ∀ N : ℕ, ∀ t : R3, IsIntT t → InSR t → rsum t ≤ N →
    ∃ m, RM1 m ∧ Relation.ReflTransGen RDStep t m := by
  intro N
  induction N with
  | zero => intro t _ ht hs; simp [rsum] at hs; linarith [ht.1, ht.2.1, ht.2.2.1]
  | succ N ih =>
    intro t hi ht hs
    by_cases hM : RM1 t
    · exact ⟨t, hM, Relation.ReflTransGen.refl⟩
    · unfold RM1 at hM; push Not at hM
      obtain ⟨k, hk⟩ := hM
      have h1 := int_step_le hi hk
      obtain ⟨m, hm, hd⟩ := ih (rmu k t) (hi.rgen (RGen.muStep k t)) (ht.rgen (RGen.muStep k t))
        (by rw [rsum_rmu]; push_cast at hs; linarith)
      exact ⟨m, hm, Relation.ReflTransGen.head ⟨k, hk, rfl⟩ hd⟩

/-! ### Theorem 5.1 a) -/

/-- **BBH Theorem 5.1 a) (corrected).** Let `t` be a real cluster-cyclic triple. Then some point of
`F` lies in the closure of `Γ̄ t`. If `C(t) < 4` or `t` is integral, there is a point `f ∈ F ∩ Γ̄ t`,
and it is the only point of `F` in the closure of `Γ̄ t`. (Without these hypotheses uniqueness fails:
`bbh_thm_5_1a_false`.) -/
theorem bbh_thm_5_1a (t : R3) (hcc : RClusterCyclic t) :
    (∃ f, InFR f ∧ f ∈ closure {q | ROrbit t q}) ∧
    ((fM t < 4 ∨ IsIntT t) →
      ∃ f, InFR f ∧ ROrbit t f ∧ ∀ g, InFR g → g ∈ closure {q | ROrbit t q} → g = f) := by
  have ht : InSR t := (real_clusterCyclic_iff t).1 hcc
  refine ⟨exists_F_in_closure ht, fun h => ?_⟩
  -- an `F`-point in the orbit
  obtain ⟨m, hm, hd⟩ : ∃ m, RM1 m ∧ Relation.ReflTransGen RDStep t m := by
    rcases h with h | h
    · exact exists_rm1_of_lt_four ht h
    · obtain ⟨N, hN⟩ := exists_nat_ge (rsum t)
      exact int_descent N t h ht hN
  have hmo := rtc_rdstep_orbit hd
  obtain ⟨f, hp, hf⟩ := exists_sortedR (ht.orbit hmo) hm
  have hfo : ROrbit t f := hmo.trans hp.orbit
  refine ⟨f, hf, hfo, fun g hg hgc => ?_⟩
  have hgo : ROrbit t g := by
    rcases h with h | h
    · exact mem_of_mem_closure_of_finite hgc (orbit_inter_ball_finite ht h hf hfo g)
    · rw [closure_eq_of_int (S := {q | ROrbit t q}) (fun s hs => h.orbit hs)] at hgc
      exact hgc
  exact (inFR_unique hf hg (hfo.symm.trans hgo)).symm

end QuiverMutation.BBH

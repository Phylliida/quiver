import QuiverMutation.BBH.Theorems

/-!
# Beineke–Brüstle–Hille: Lemma 2.1 b) and Corollary 1.3 (1)

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213).

* `mu_descent` — Vieta descent inside the `Γ`-orbit (mutations only): a positive triple outside `InS`
  reaches a triple with one entry `≤ 0` and two entries `> 0` (`IsLow`).
* **`bbh_lemma_2_1b`** — Lemma 2.1 b): in the `Γ`-orbit of `(x, y, z) ∈ ℤ³_{≥0}` there is a unique
  `(M1)`-triple or an `(M3)`-triple.
* **`bbh_cor_1_3_1`** — Cor. 1.3 (1): for `x ≥ y ≥ z ≥ 0` cluster-acyclic, the orbit `Γ̄(x, y, z)` is
  finite iff the triple is in the list of Thm 1.1 (3) or is `(x, 0, 0)` with `x > 2`.
-/

namespace QuiverMutation.BBH

open QuiverMutation

/-! ### Swap equivariance of the `Γ`-orbit -/

lemma MuOrbit.refl (t : Tri) : MuOrbit t t := Relation.ReflTransGen.refl

lemma MuOrbit.trans {t t' t'' : Tri} (h : MuOrbit t t') (h' : MuOrbit t' t'') : MuOrbit t t'' :=
  Relation.ReflTransGen.trans h h'

lemma MuOrbit.single (k : Fin 3) (t : Tri) : MuOrbit t (mu k t) :=
  Relation.ReflTransGen.single ⟨k, rfl⟩

lemma MuOrbit.sw12 {t t' : Tri} (h : MuOrbit t t') : MuOrbit (sw12 t) (sw12 t') := by
  induction h with
  | refl => exact MuOrbit.refl _
  | @tail b c _ hs ih =>
    obtain ⟨k, rfl⟩ := hs
    refine ih.trans (Relation.ReflTransGen.single ⟨Equiv.swap 0 1 k, ?_⟩)
    rw [mu_sw12, Equiv.swap_apply_self]

lemma MuOrbit.sw23 {t t' : Tri} (h : MuOrbit t t') : MuOrbit (sw23 t) (sw23 t') := by
  induction h with
  | refl => exact MuOrbit.refl _
  | @tail b c _ hs ih =>
    obtain ⟨k, rfl⟩ := hs
    refine ih.trans (Relation.ReflTransGen.single ⟨Equiv.swap 1 2 k, ?_⟩)
    rw [mu_sw23, Equiv.swap_apply_self]

/-! ### Vieta descent in the `Γ`-orbit -/

/-- One entry `≤ 0`, the other two `> 0`. -/
def IsLow (t : Tri) : Prop :=
  (t.1 ≤ 0 ∧ 0 < t.2.1 ∧ 0 < t.2.2) ∨ (0 < t.1 ∧ t.2.1 ≤ 0 ∧ 0 < t.2.2) ∨
    (0 < t.1 ∧ 0 < t.2.1 ∧ t.2.2 ≤ 0)

lemma IsLow.sw12 {t : Tri} (h : IsLow t) : IsLow (sw12 t) := by
  obtain ⟨x, y, z⟩ := t; unfold IsLow at *; simp only [sw12_mk] at *; omega

lemma IsLow.sw23 {t : Tri} (h : IsLow t) : IsLow (sw23 t) := by
  obtain ⟨x, y, z⟩ := t; unfold IsLow at *; simp only [sw23_mk] at *; omega

lemma mu_descent_step (N : ℤ) {a b c : ℤ}
    (IH : ∀ a' b' c' : ℤ, a' + b' + c' < N → 0 < a' → 0 < b' → 0 < c' → NotS a' b' c' →
      ∃ t', MuOrbit (a', b', c') t' ∧ IsLow t')
    (hN : a + b + c ≤ N) (hba : b ≤ a) (hca : c ≤ a) (hb : 0 < b) (hc : 0 < c)
    (hcond : NotS a b c) : ∃ t', MuOrbit (a, b, c) t' ∧ IsLow t' := by
  have hg : MuOrbit (a, b, c) (b * c - a, b, c) := MuOrbit.single 0 (a, b, c)
  by_cases hle : b * c - a ≤ 0
  · exact ⟨_, hg, Or.inl ⟨hle, hb, hc⟩⟩
  · push Not at hle
    have hb2 : 2 ≤ b := by
      by_contra h'
      have : b = 1 := by omega
      subst this; omega
    have hc2 : 2 ≤ c := by
      by_contra h'
      have : c = 1 := by omega
      subst this; omega
    have hC : 4 < markovC a b c := by
      unfold NotS at hcond; rcases hcond with h | h | h | h <;> [omega; omega; omega; exact h]
    have hlt : b * c - a < a := by
      by_contra hge
      push Not at hge
      have := markovC_le_four_of_max hba hca hb2 hc2 (by linarith)
      omega
    obtain ⟨t', ho, ht'⟩ := IH _ _ _ (by linarith) hle hb hc
      (by unfold NotS; rw [markovC_vieta1]; omega)
    exact ⟨t', hg.trans ho, ht'⟩

/-- **Vieta descent in `Γ`.** A positive triple outside `InS` has, in its `Γ`-orbit, a triple with one
entry `≤ 0` and two entries `> 0`. -/
theorem mu_descent : ∀ (n : ℕ) (a b c : ℤ), a + b + c ≤ n → 0 < a → 0 < b → 0 < c →
    NotS a b c → ∃ t', MuOrbit (a, b, c) t' ∧ IsLow t' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hn ha hb hc hcond
    have IH : ∀ a' b' c' : ℤ, a' + b' + c' < (n : ℤ) → 0 < a' → 0 < b' → 0 < c' → NotS a' b' c' →
        ∃ t', MuOrbit (a', b', c') t' ∧ IsLow t' :=
      fun a' b' c' hlt ha' hb' hc' hc'' =>
        ih (a' + b' + c').toNat (by omega) a' b' c' (by omega) ha' hb' hc' hc''
    -- the case where `c` is the largest weight, via `(c, b, a) = sw12 (sw23 (sw12 (a, b, c)))`
    have hcmax : b ≤ c → a ≤ c → ∃ t', MuOrbit (a, b, c) t' ∧ IsLow t' := fun hbc hac => by
      obtain ⟨t', ho, ht'⟩ := mu_descent_step n IH (by linarith) hbc hac hb ha hcond.swap13
      exact ⟨sw12 (sw23 (sw12 t')), ho.sw12.sw23.sw12, ht'.sw12.sw23.sw12⟩
    rcases le_total b a with hba | hab
    · rcases le_total c a with hca | hac
      · exact mu_descent_step n IH hn hba hca hb hc hcond
      · exact hcmax (by linarith) hac
    · rcases le_total c b with hcb | hbc
      · obtain ⟨t', ho, ht'⟩ := mu_descent_step n IH (by linarith) hab hcb ha hc hcond.comm12
        exact ⟨sw12 t', ho.sw12, ht'.sw12⟩
      · exact hcmax hbc (by linarith)

/-! ### Lemma 2.1 b) -/

lemma IsLow.m3 {t : Tri} (h : IsLow t) : M3 t := by
  obtain ⟨x, y, z⟩ := t
  unfold IsLow at h
  simp only at h
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine ⟨1, 2, by decide, ?_, ?_⟩ <;> simp only [delta_one, delta_two] <;> nlinarith
  · refine ⟨0, 2, by decide, ?_, ?_⟩ <;> simp only [delta_zero, delta_two] <;> nlinarith
  · refine ⟨0, 1, by decide, ?_, ?_⟩ <;> simp only [delta_zero, delta_one] <;> nlinarith

lemma M1.sw12 {t : Tri} (h : M1 t) : M1 (sw12 t) := fun k => by rw [delta_sw12]; exact h _
lemma M1.sw23 {t : Tri} (h : M1 t) : M1 (sw23 t) := fun k => by rw [delta_sw23]; exact h _

lemma M3.sw12 {t : Tri} (h : M3 t) : M3 (sw12 t) := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  refine ⟨Equiv.swap 0 1 a, Equiv.swap 0 1 b, (Equiv.swap 0 1).injective.ne hab, ?_, ?_⟩ <;>
    rw [delta_sw12, Equiv.swap_apply_self] <;> assumption

lemma M3.sw23 {t : Tri} (h : M3 t) : M3 (sw23 t) := by
  obtain ⟨a, b, hab, ha, hb⟩ := h
  refine ⟨Equiv.swap 1 2 a, Equiv.swap 1 2 b, (Equiv.swap 1 2).injective.ne hab, ?_, ?_⟩ <;>
    rw [delta_sw23, Equiv.swap_apply_self] <;> assumption

/-- The conclusion of Lemma 2.1 b). -/
def Lemma21b (t : Tri) : Prop :=
  (∃! s, MuOrbit t s ∧ M1 s) ∨ (∃ s, MuOrbit t s ∧ M3 s)

lemma lemma21b_of_sw12 {t : Tri} (h : Lemma21b (sw12 t)) : Lemma21b t := by
  rcases h with ⟨s, ⟨hs, hs1⟩, hu⟩ | ⟨s, hs, hs3⟩
  · refine Or.inl ⟨sw12 s, ⟨by simpa using hs.sw12, hs1.sw12⟩, fun r ⟨hr, hr1⟩ => ?_⟩
    have := hu (sw12 r) ⟨hr.sw12, hr1.sw12⟩
    rw [← this, sw12_sw12]
  · exact Or.inr ⟨sw12 s, by simpa using hs.sw12, hs3.sw12⟩

lemma lemma21b_of_sw23 {t : Tri} (h : Lemma21b (sw23 t)) : Lemma21b t := by
  rcases h with ⟨s, ⟨hs, hs1⟩, hu⟩ | ⟨s, hs, hs3⟩
  · refine Or.inl ⟨sw23 s, ⟨by simpa using hs.sw23, hs1.sw23⟩, fun r ⟨hr, hr1⟩ => ?_⟩
    have := hu (sw23 r) ⟨hr.sw23, hr1.sw23⟩
    rw [← this, sw23_sw23]
  · exact Or.inr ⟨sw23 s, by simpa using hs.sw23, hs3.sw23⟩

lemma muOrbit_u00 {u : ℤ} {t : Tri} (h : MuOrbit (u, 0, 0) t) : t = (u, 0, 0) ∨ t = (-u, 0, 0) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
    obtain ⟨k, rfl⟩ := hs
    rcases ih with rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;> simp

lemma lemma21b_u00 {u : ℤ} (hu : 0 ≤ u) : Lemma21b (u, 0, 0) := by
  left
  refine ⟨(-u, 0, 0), ⟨?_, ?_⟩, ?_⟩
  · have := MuOrbit.single 0 (u, 0, 0); simpa using this
  · intro k; rcases fin3_cases k with rfl | rfl | rfl <;> simp <;> omega
  · rintro s ⟨hs, hs1⟩
    rcases muOrbit_u00 hs with rfl | rfl
    · have := hs1 0; simp at this
      have : u = 0 := by omega
      subst this; simp
    · rfl

/-- **BBH Lemma 2.1 b).** For `(x, y, z) ∈ ℤ³_{≥0}`, the `Γ`-orbit of `(x, y, z)` contains either a
unique triple satisfying `(M1)` or a triple satisfying `(M3)`. -/
theorem bbh_lemma_2_1b (x y z : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (∃! s, MuOrbit (x, y, z) s ∧ M1 s) ∨ (∃ s, MuOrbit (x, y, z) s ∧ M3 s) := by
  show Lemma21b (x, y, z)
  by_cases hS : InST (x, y, z)
  · obtain ⟨m, hm, hmT⟩ := exists_reach hS
    have hmo : MuOrbit (x, y, z) m := by
      clear hmT
      induction hm with
      | refl => exact MuOrbit.refl _
      | tail _ hs ih => obtain ⟨k, -, rfl⟩ := hs; exact ih.trans (MuOrbit.single k _)
    refine Or.inl ⟨m, ⟨hmo, hmT⟩, fun s ⟨hs, hs1⟩ => ?_⟩
    exact (reach_eq_of_muOrbit hS hs ⟨hm, hmT⟩ ⟨Relation.ReflTransGen.refl, hs1⟩).symm
  · by_cases hpos : 0 < x ∧ 0 < y ∧ 0 < z
    · obtain ⟨t', ho, ht'⟩ := mu_descent (x + y + z).toNat x y z (by omega) hpos.1 hpos.2.1 hpos.2.2
        (notS_of_not_inS hS)
      exact Or.inr ⟨t', ho, ht'.m3⟩
    · -- some entry vanishes
      have hlow : ∀ t : Tri, IsLow t → Lemma21b t := fun t ht =>
        Or.inr ⟨t, MuOrbit.refl t, ht.m3⟩
      rcases eq_or_lt_of_le hx with rfl | hx'
      · rcases eq_or_lt_of_le hy with rfl | hy'
        · -- `(0, 0, z)`
          refine lemma21b_of_sw23 (lemma21b_of_sw12 ?_)
          exact lemma21b_u00 hz
        · rcases eq_or_lt_of_le hz with rfl | hz'
          · exact lemma21b_of_sw12 (lemma21b_u00 hy)
          · exact hlow _ (Or.inl ⟨le_rfl, hy', hz'⟩)
      · rcases eq_or_lt_of_le hy with rfl | hy'
        · rcases eq_or_lt_of_le hz with rfl | hz'
          · exact lemma21b_u00 hx
          · exact hlow _ (Or.inr (Or.inl ⟨hx', le_rfl, hz'⟩))
        · have hz0 : z = 0 := by omega
          subst hz0
          exact hlow _ (Or.inr (Or.inr ⟨hx', hy', le_rfl⟩))

/-! ### Corollary 1.3 (1) -/

lemma orbit_subset_of_closed (P : Tri → Prop) (hP : ∀ a b, P a → GammaGen a b → P b) {t : Tri}
    (h0 : P t) : ∀ t', GammaOrbit t t' → P t' := by
  intro t' ho
  induction ho with
  | refl => exact h0
  | tail _ hs ih => exact hP _ _ ih hs

lemma box_finite (B : ℤ) : {t : Tri | |t.1| ≤ B ∧ |t.2.1| ≤ B ∧ |t.2.2| ≤ B}.Finite := by
  have : {t : Tri | |t.1| ≤ B ∧ |t.2.1| ≤ B ∧ |t.2.2| ≤ B} =
      Set.Icc (-B) B ×ˢ (Set.Icc (-B) B ×ˢ Set.Icc (-B) B) := by
    ext ⟨a, b, c⟩; simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  rw [this]
  exact (Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))

lemma orbit_finite_of_closed (P : Tri → Prop) (B : ℤ) (hP : ∀ a b, P a → GammaGen a b → P b)
    (hB : ∀ t, P t → |t.1| ≤ B ∧ |t.2.1| ≤ B ∧ |t.2.2| ≤ B) {t : Tri} (h0 : P t) :
    {t' | GammaOrbit t t'}.Finite :=
  (box_finite B).subset fun t' ho => hB t' (orbit_subset_of_closed P hP h0 t' ho)

/-- Two zero entries and the third `±u`. -/
def PU (u : ℤ) (t : Tri) : Prop :=
  (t.2.1 = 0 ∧ t.2.2 = 0 ∧ (t.1 = u ∨ t.1 = -u)) ∨ (t.1 = 0 ∧ t.2.2 = 0 ∧ (t.2.1 = u ∨ t.2.1 = -u)) ∨
    (t.1 = 0 ∧ t.2.1 = 0 ∧ (t.2.2 = u ∨ t.2.2 = -u))

lemma PU_closed (u : ℤ) : ∀ a b, PU u a → GammaGen a b → PU u b := by
  rintro ⟨x, y, z⟩ b h hg
  unfold PU at h
  simp only at h
  cases hg with
  | muStep k =>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ <;> subst_vars <;>
      simp [PU]
  | s12 => unfold PU; simp only [sw12_mk]; omega
  | s23 => unfold PU; simp only [sw23_mk]; omega

lemma orbit_finite_u00 (u : ℤ) : {t' | GammaOrbit (u, 0, 0) t'}.Finite := by
  refine orbit_finite_of_closed (PU u) |u| (PU_closed u) ?_ (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)
  rintro ⟨x, y, z⟩ h
  unfold PU at h; simp only at h
  rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ <;> subst_vars <;> simp

/-- If `|b|, |c| ≤ 1` and `C(e, b, c) = 2` then `|e| ≤ 1`. -/
lemma entry_bound_two {e b c : ℤ} (hb1 : -1 ≤ b) (hb2 : b ≤ 1) (hc1 : -1 ≤ c) (hc2 : c ≤ 1)
    (hC : markovC e b c = 2) : -1 ≤ e ∧ e ≤ 1 := by
  unfold markovC at hC
  interval_cases b <;> interval_cases c <;> constructor <;> nlinarith

/-- If `|b|, |c| ≤ 2` and `C(e, b, c) = 4` then `|e| ≤ 2`. -/
lemma entry_bound_four {e b c : ℤ} (hb1 : -2 ≤ b) (hb2 : b ≤ 2) (hc1 : -2 ≤ c) (hc2 : c ≤ 2)
    (hC : markovC e b c = 4) : -2 ≤ e ∧ e ≤ 2 := by
  unfold markovC at hC
  interval_cases b <;> interval_cases c <;> constructor <;> nlinarith

/-- Entries in `[−K, K]` and Markov constant `C`. -/
def PB (K C : ℤ) (t : Tri) : Prop :=
  -K ≤ t.1 ∧ t.1 ≤ K ∧ -K ≤ t.2.1 ∧ t.2.1 ≤ K ∧ -K ≤ t.2.2 ∧ t.2.2 ≤ K ∧ markovT t = C

lemma PB_closed {K C : ℤ}
    (hbd : ∀ e b c : ℤ, -K ≤ b → b ≤ K → -K ≤ c → c ≤ K → markovC e b c = C → -K ≤ e ∧ e ≤ K) :
    ∀ a b, PB K C a → GammaGen a b → PB K C b := by
  rintro ⟨x, y, z⟩ b h hg
  obtain ⟨h1, h2, h3, h4, h5, h6, hC⟩ := h
  simp only [markovT_mk] at h1 h2 h3 h4 h5 h6 hC
  cases hg with
  | muStep k =>
    rcases fin3_cases k with rfl | rfl | rfl <;> unfold PB <;>
      simp only [mu_zero, mu_one, mu_two, markovT_mk]
    · have hC' : markovC (y * z - x) y z = C := by rw [markovC_vieta1]; exact hC
      have := hbd _ _ _ h3 h4 h5 h6 hC'
      exact ⟨this.1, this.2, h3, h4, h5, h6, hC'⟩
    · have hC' : markovC x (x * z - y) z = C := by rw [markovC_vieta2]; exact hC
      have := hbd _ _ _ h1 h2 h5 h6 (by rw [markovC_comm12]; exact hC')
      exact ⟨h1, h2, this.1, this.2, h5, h6, hC'⟩
    · have hC' : markovC x y (x * y - z) = C := by rw [markovC_vieta3]; exact hC
      have := hbd _ _ _ h1 h2 h3 h4 (by rw [← markovC_rot]; exact hC')
      exact ⟨h1, h2, h3, h4, this.1, this.2, hC'⟩
  | s12 => unfold PB; simp only [sw12_mk, markovT_mk]; rw [markovC_comm12]; omega
  | s23 => unfold PB; simp only [sw23_mk, markovT_mk]; rw [markovC_comm23]; omega

lemma orbit_finite_PB {K C : ℤ}
    (hbd : ∀ e b c : ℤ, -K ≤ b → b ≤ K → -K ≤ c → c ≤ K → markovC e b c = C → -K ≤ e ∧ e ≤ K)
    {t : Tri} (h : PB K C t) : {t' | GammaOrbit t t'}.Finite := by
  refine orbit_finite_of_closed (PB K C) K (PB_closed hbd) ?_ h
  rintro ⟨x, y, z⟩ ⟨h1, h2, h3, h4, h5, h6, -⟩
  simp only at *
  refine ⟨abs_le.2 ⟨h1, h2⟩, abs_le.2 ⟨h3, h4⟩, abs_le.2 ⟨h5, h6⟩⟩

lemma orbit_finite_P2 {t : Tri} (h : PB 1 2 t) : {t' | GammaOrbit t t'}.Finite :=
  orbit_finite_PB (fun _ _ _ h1 h2 h3 h4 hC => entry_bound_two h1 h2 h3 h4 hC) h

lemma orbit_finite_P4 {t : Tri} (h : PB 2 4 t) : {t' | GammaOrbit t t'}.Finite :=
  orbit_finite_PB (fun _ _ _ h1 h2 h3 h4 hC => entry_bound_four h1 h2 h3 h4 hC) h

lemma orbit_infinite_of_reach_G2 {t g : Tri} (ho : GammaOrbit t g) (hg : G2 g) (hne : g ≠ (2, 2, 2)) :
    {t' | GammaOrbit t t'}.Infinite :=
  (orbit_infinite hg hne).mono fun _ h => ho.trans h

lemma ne_two_of_markov {g : Tri} (h : markovT g ≠ 4) : g ≠ (2, 2, 2) := by
  rintro rfl; exact h (by simp [markovC])

/-- **BBH Corollary 1.3 (1).** The list of Theorem 1.1 (3) together with the orbits of `(x, 0, 0)`,
`x > 2`, is the list of all finite cluster-acyclic orbits containing a triple with `x ≥ y ≥ z ≥ 0`:
for a cluster-acyclic `(x, y, z)` with `x ≥ y ≥ z ≥ 0`, the orbit `Γ̄(x, y, z)` is finite iff
`(x, y, z)` is one of `(0,0,0), (1,0,0), (1,1,0), (1,1,1), (2,0,0), (2,1,1)` or `(x, 0, 0)` with
`x > 2`. -/
theorem bbh_cor_1_3_1 (x y z : ℤ) (hz : 0 ≤ z) (hzy : z ≤ y) (hyx : y ≤ x)
    (hA : MutationAcyclic (cycQ x y z)) :
    {t | GammaOrbit (x, y, z) t}.Finite ↔
      ((x, y, z) = (0, 0, 0) ∨ (x, y, z) = (1, 0, 0) ∨ (x, y, z) = (1, 1, 0) ∨
        (x, y, z) = (1, 1, 1) ∨ (x, y, z) = (2, 0, 0) ∨ (x, y, z) = (2, 1, 1)) ∨
      (y = 0 ∧ z = 0 ∧ 2 < x) := by
  constructor
  · intro hfin
    by_contra hne
    simp only [Prod.mk.injEq, not_or, not_and] at hne
    have hC : 4 < markovC x y z := by
      rcases (bbh_thm_1_1_list x y z hz hzy hyx).1 hA with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ |
          ⟨-, h | h⟩
      · exact h
      all_goals (simp only [Prod.mk.injEq] at h; omega)
    have hne4 : ∀ g, GammaOrbit (x, y, z) g → g ≠ (2, 2, 2) := fun g hg =>
      ne_two_of_markov (by rw [bbh_lemma_3_1 hg]; simp only [markovT_mk]; omega)
    have hy1 : 1 ≤ y := by
      by_contra hy0
      have hy0' : y = 0 := by omega
      have hz0 : z = 0 := by omega
      subst hy0' hz0
      have : 2 < x := by unfold markovC at hC; nlinarith
      exact absurd this (hne.2 rfl rfl)
    obtain ⟨g, ho, hg⟩ : ∃ g, GammaOrbit (x, y, z) g ∧ G2 g := by
      rcases (show 2 ≤ z ∨ z = 1 ∨ z = 0 by omega) with hz2 | rfl | rfl
      · exact ⟨_, GammaOrbit.refl _, by simp only [G2]; omega⟩
      · rcases (show 2 ≤ y ∨ y = 1 by omega) with hy2 | rfl
        · refine ⟨_, (GammaGen.muStep 2 (x, y, 1)).orbit, ?_⟩
          simp only [mu_two, G2]; refine ⟨by omega, hy2, by nlinarith⟩
        · have hx3 : 3 ≤ x := by unfold markovC at hC; nlinarith
          refine ⟨_, (GammaGen.muStep 1 (x, 1, 1)).orbit.step (GammaGen.muStep 2 _), ?_⟩
          simp only [mu_one, mu_two, G2]; refine ⟨by omega, by omega, by nlinarith⟩
      · rcases (show 2 ≤ y ∨ y = 1 by omega) with hy2 | rfl
        · refine ⟨_, (GammaGen.muStep 2 (x, y, 0)).orbit, ?_⟩
          simp only [mu_two, G2]; refine ⟨by omega, hy2, by nlinarith⟩
        · have hx2 : 2 ≤ x := by unfold markovC at hC; nlinarith
          refine ⟨_, (GammaGen.muStep 2 (x, 1, 0)).orbit.step (GammaGen.muStep 1 _), ?_⟩
          simp only [mu_one, mu_two, G2]; refine ⟨by omega, by nlinarith, by omega⟩
    exact orbit_infinite_of_reach_G2 ho hg (hne4 g ho) hfin
  · rintro (h | ⟨rfl, rfl, -⟩)
    · rcases h with h | h | h | h | h | h <;> rw [h]
      · exact orbit_finite_u00 0
      · exact orbit_finite_u00 1
      · exact orbit_finite_P2 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by simp [markovC]⟩
      · exact orbit_finite_P2 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by simp [markovC]⟩
      · exact orbit_finite_u00 2
      · exact orbit_finite_P4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
          by norm_num, by simp [markovC]⟩
    · exact orbit_finite_u00 x

end QuiverMutation.BBH

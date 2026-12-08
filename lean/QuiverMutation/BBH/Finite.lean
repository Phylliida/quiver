import QuiverMutation.BBH.Extra

/-!
# Beineke–Brüstle–Hille, Corollary 5.3: finitely many orbits for `C ≠ 4`

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), Cor. 5.3.

**`bbh_cor_5_3`**: for every integer `C ≠ 4` there is a finite set of triples meeting every integral
`Γ̄`-orbit in `V(C) = {C(x, y, z) = C}`; i.e. there are only finitely many such orbits. Together with
`bbh_infinitely_many_orbits_four`, `4` is the only value with infinitely many integral orbits.

Every orbit meets the box `[−B, B]³`, `B = 4 (|C| + 3)³`:
* a triple with `xyz ≤ 0` satisfies `x² + y² + z² ≤ C` (`abs_le_of_prod_nonpos`);
* a positive cluster-acyclic triple reaches such a triple by Vieta descent (`mu_descent`);
* a positive cluster-cyclic triple has its representative in `F`, bounded by the estimate of
  Lemma 5.2 (`inF_bound`);
* a triple with two negative entries is a sign change `(s₁x, s₂y, s₃z)`, `s₁s₂s₃ = 1`, of a positive
  one, and sign changes commute with `Γ̄` up to permuting the signs (`gammaOrbit_sact`).
-/

namespace QuiverMutation.BBH

open QuiverMutation

/-! ### Triples with non-positive product -/

lemma abs_le_sq (e : ℤ) : |e| ≤ e ^ 2 := by
  rcases le_total 0 e with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith

/-- If `xyz ≤ 0` then every entry has absolute value `≤ |C(x, y, z)|`. -/
lemma abs_le_of_prod_nonpos {x y z : ℤ} (h : x * y * z ≤ 0) :
    |x| ≤ |markovC x y z| ∧ |y| ≤ |markovC x y z| ∧ |z| ≤ |markovC x y z| := by
  have hC : x ^ 2 + y ^ 2 + z ^ 2 ≤ markovC x y z := by unfold markovC; linarith
  have h1 := abs_le_sq x; have h2 := abs_le_sq y; have h3 := abs_le_sq z
  have hC' : markovC x y z ≤ |markovC x y z| := le_abs_self _
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

lemma IsLow.prod_nonpos {t : Tri} (h : IsLow t) : t.1 * t.2.1 * t.2.2 ≤ 0 := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have : 0 ≤ t.2.1 * t.2.2 := by positivity
    rw [mul_assoc]; exact mul_nonpos_of_nonpos_of_nonneg h1 this
  · have : t.1 * t.2.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1.le h2
    exact mul_nonpos_of_nonpos_of_nonneg this h3.le
  · have : 0 ≤ t.1 * t.2.1 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos this h3

/-! ### The bound on `F` -/

/-- The box size `B(C) = 4 (|C| + 3)³`. -/
def boxB (C : ℤ) : ℤ := 4 * (|C| + 3) ^ 3

lemma abs_le_boxB (C : ℤ) : |C| ≤ boxB C := by
  unfold boxB
  have h0 := abs_nonneg C
  nlinarith [pow_pos (show (0 : ℤ) < |C| + 3 by linarith) 2]

/-- The estimate of Lemma 5.2 / Cor. 5.3: an element of `F` with `C ≠ 4` has entries `≤ B(C)`. -/
lemma inF_bound {x y z : ℤ} (h : InF (x, y, z)) (hC4 : markovC x y z ≠ 4) :
    x ≤ boxB (markovC x y z) ∧ y ≤ boxB (markovC x y z) ∧ z ≤ boxB (markovC x y z) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only at h1 h2 h3 h4
  set C := markovC x y z with hCdef
  have hz3 : 3 ≤ z := by
    by_contra hz
    have hz2 : z = 2 := by omega
    subst hz2
    have : x = y := by linarith
    subst this
    exact hC4 (by rw [hCdef]; unfold markovC; ring)
  set K := |C| + 3 with hK
  have hK3 : 3 ≤ K := by have := abs_nonneg C; omega
  have hid : 2 * C = (x - y) * (2 * x - y * z) - (z - 2) * (x * y + y ^ 2 - 2 * z ^ 2)
      + 2 * z ^ 2 * (3 - z) := by rw [hCdef]; unfold markovC; ring
  have E1 : (x - y) * (2 * x - y * z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have F3 : 0 ≤ x * y + y ^ 2 - 2 * z ^ 2 := by nlinarith
  have E3 : x * y + y ^ 2 - 2 * z ^ 2 ≤ (z - 2) * (x * y + y ^ 2 - 2 * z ^ 2) := by nlinarith
  have hCabs : -|C| ≤ C := neg_abs_le C
  -- `z ≤ K`
  have hzK : z ≤ K := by
    by_contra hzK
    push Not at hzK
    have h5 : z ^ 2 * (z - 3) ≤ |C| := by nlinarith
    have h6 : |C| + 1 ≤ z - 3 := by omega
    have h7 : z - 3 ≤ z ^ 2 * (z - 3) := by nlinarith
    omega
  -- `xy + y² ≤ 2z² + 2|C|`
  have hy2 : x * y + y ^ 2 ≤ 2 * z ^ 2 + 2 * |C| := by nlinarith
  have hyK : y ≤ 4 * K ^ 2 := by nlinarith
  have hxK : 2 * x ≤ 4 * K ^ 2 * K := by nlinarith
  have hB : boxB C = 4 * K ^ 3 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [hB] <;> nlinarith

/-! ### Sign changes -/

/-- Admissible sign vectors: entries `±1` with product `1`. -/
def SignOK (s : Tri) : Prop :=
  (s.1 = 1 ∨ s.1 = -1) ∧ (s.2.1 = 1 ∨ s.2.1 = -1) ∧ (s.2.2 = 1 ∨ s.2.2 = -1) ∧
    s.1 * s.2.1 * s.2.2 = 1

/-- The sign change `(x, y, z) ↦ (s₁x, s₂y, s₃z)`. -/
def sact (s t : Tri) : Tri := (s.1 * t.1, s.2.1 * t.2.1, s.2.2 * t.2.2)

lemma mu_sact {s : Tri} (hs : SignOK s) (k : Fin 3) (t : Tri) : mu k (sact s t) = sact s (mu k t) := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨x, y, z⟩ := t
  obtain ⟨ha, hb, hc, hp⟩ := hs
  simp only at ha hb hc hp
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num at hp <;>
    rcases fin3_cases k with rfl | rfl | rfl <;> simp [sact] <;> ring

lemma SignOK.sw12 {s : Tri} (hs : SignOK s) : SignOK (sw12 s) := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨ha, hb, hc, hp⟩ := hs
  exact ⟨hb, ha, hc, by simp only [sw12_mk] at *; linarith [hp, mul_comm a b]⟩

lemma SignOK.sw23 {s : Tri} (hs : SignOK s) : SignOK (sw23 s) := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨ha, hb, hc, hp⟩ := hs
  refine ⟨ha, hc, hb, ?_⟩
  simp only [sw23_mk] at *
  have : a * c * b = a * b * c := by ring
  rw [this]; exact hp

lemma sw12_sact (s t : Tri) : sw12 (sact s t) = sact (sw12 s) (sw12 t) := rfl
lemma sw23_sact (s t : Tri) : sw23 (sact s t) = sact (sw23 s) (sw23 t) := rfl

/-- Sign changes commute with `Γ̄` up to permuting the signs. -/
lemma gammaOrbit_sact {t t' : Tri} (h : GammaOrbit t t') {s : Tri} (hs : SignOK s) :
    ∃ s', SignOK s' ∧ GammaOrbit (sact s t) (sact s' t') := by
  induction h with
  | refl => exact ⟨s, hs, GammaOrbit.refl _⟩
  | @tail b c _ hg ih =>
    obtain ⟨s', hs', ho⟩ := ih
    cases hg with
    | muStep k =>
      refine ⟨s', hs', ho.step ?_⟩
      rw [← mu_sact hs']; exact GammaGen.muStep k _
    | s12 =>
      refine ⟨sw12 s', hs'.sw12, ho.step ?_⟩
      rw [← sw12_sact]; exact GammaGen.s12 _
    | s23 =>
      refine ⟨sw23 s', hs'.sw23, ho.step ?_⟩
      rw [← sw23_sact]; exact GammaGen.s23 _

lemma sact_sact {s : Tri} (hs : SignOK s) (t : Tri) : sact s (sact s t) = t := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨x, y, z⟩ := t
  obtain ⟨ha, hb, hc, -⟩ := hs
  simp only at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp [sact]

lemma abs_sact {s : Tri} (hs : SignOK s) (t : Tri) :
    |(sact s t).1| = |t.1| ∧ |(sact s t).2.1| = |t.2.1| ∧ |(sact s t).2.2| = |t.2.2| := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨ha, hb, hc, -⟩ := hs
  simp only at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp [sact, abs_neg]

lemma markovT_sact {s : Tri} (hs : SignOK s) (t : Tri) : markovT (sact s t) = markovT t := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨x, y, z⟩ := t
  obtain ⟨ha, hb, hc, hp⟩ := hs
  simp only at ha hb hc hp
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num at hp <;> simp [sact, markovC] <;> ring

/-! ### Every orbit meets the box -/

/-- The orbit of `t` contains a triple in the box `[−B, B]³`. -/
def MeetsBox (B : ℤ) (t : Tri) : Prop :=
  ∃ r, GammaOrbit t r ∧ |r.1| ≤ B ∧ |r.2.1| ≤ B ∧ |r.2.2| ≤ B

lemma meetsBox_of_prod_nonpos {t : Tri} (h : t.1 * t.2.1 * t.2.2 ≤ 0) :
    MeetsBox (boxB (markovT t)) t := by
  obtain ⟨x, y, z⟩ := t
  obtain ⟨h1, h2, h3⟩ := abs_le_of_prod_nonpos h
  have hB := abs_le_boxB (markovC x y z)
  exact ⟨(x, y, z), GammaOrbit.refl _, by simp only [markovT_mk] at *; omega,
    by simp only [markovT_mk] at *; omega, by simp only [markovT_mk] at *; omega⟩

lemma meetsBox_pos {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hC4 : markovC x y z ≠ 4) :
    MeetsBox (boxB (markovC x y z)) (x, y, z) := by
  by_cases hS : InST (x, y, z)
  · obtain ⟨f, ho, hf⟩ := exists_inF_of_inST hS
    have hCf : markovT f = markovC x y z := bbh_lemma_3_1 ho
    obtain ⟨a, b, c⟩ := f
    simp only [markovT_mk] at hCf
    have hb := inF_bound hf (by rw [hCf]; exact hC4)
    rw [hCf] at hb
    obtain ⟨h1, h2, h3, -⟩ := hf
    simp only at h1 h2 h3
    refine ⟨(a, b, c), ho, ?_, ?_, ?_⟩ <;> simp only <;>
      rw [abs_of_nonneg (by omega)] <;> omega
  · obtain ⟨t', ho, ht'⟩ := mu_descent (x + y + z).toNat x y z (by omega) hx hy hz
      (notS_of_not_inS hS)
    have hgo := MuOrbit.gammaOrbit ho
    obtain ⟨r, hr, hb⟩ := meetsBox_of_prod_nonpos (t := t') ht'.prod_nonpos
    rw [bbh_lemma_3_1 hgo] at hb
    exact ⟨r, hgo.trans hr, hb⟩

lemma meetsBox_all {t : Tri} (hC4 : markovT t ≠ 4) : MeetsBox (boxB (markovT t)) t := by
  obtain ⟨x, y, z⟩ := t
  simp only [markovT_mk] at hC4 ⊢
  by_cases hp : x * y * z ≤ 0
  · exact meetsBox_of_prod_nonpos (t := (x, y, z)) hp
  · push Not at hp
    -- choose signs making all entries positive
    obtain ⟨s, hs, hpos⟩ : ∃ s, SignOK s ∧ 0 < (sact s (x, y, z)).1 ∧ 0 < (sact s (x, y, z)).2.1 ∧
        0 < (sact s (x, y, z)).2.2 := by
      rw [mul_assoc] at hp
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hp with ⟨hx, hyz⟩ | ⟨hx, hyz⟩
      · rcases pos_and_pos_or_neg_and_neg_of_mul_pos hyz with ⟨hy, hz⟩ | ⟨hy, hz⟩
        · exact ⟨(1, 1, 1), ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, by norm_num⟩,
            by simp only [sact]; omega⟩
        · exact ⟨(1, -1, -1), ⟨Or.inl rfl, Or.inr rfl, Or.inr rfl, by norm_num⟩,
            by simp only [sact]; omega⟩
      · have hyz' : y * z < 0 := by
          by_contra h'; push Not at h'; nlinarith
        rcases lt_or_gt_of_ne (show y ≠ 0 by rintro rfl; simp at hyz') with hy | hy
        · have hz : 0 < z := by
            by_contra h'; push Not at h'; nlinarith
          exact ⟨(-1, -1, 1), ⟨Or.inr rfl, Or.inr rfl, Or.inl rfl, by norm_num⟩,
            by simp only [sact]; omega⟩
        · have hz : z < 0 := by
            by_contra h'; push Not at h'; nlinarith
          exact ⟨(-1, 1, -1), ⟨Or.inr rfl, Or.inl rfl, Or.inr rfl, by norm_num⟩,
            by simp only [sact]; omega⟩
    set t0 := sact s (x, y, z) with ht0
    obtain ⟨a, b, c⟩ := t0
    have hC0 : markovC a b c = markovC x y z := by
      have := markovT_sact hs (x, y, z); rw [← ht0] at this; simpa using this
    obtain ⟨r, hr, hb⟩ := meetsBox_pos hpos.1 hpos.2.1 hpos.2.2 (by rw [hC0]; exact hC4)
    rw [hC0] at hb
    obtain ⟨s', hs', ho⟩ := gammaOrbit_sact hr hs
    have hback : sact s (a, b, c) = (x, y, z) := by rw [ht0, sact_sact hs]
    rw [hback] at ho
    obtain ⟨e1, e2, e3⟩ := abs_sact hs' r
    exact ⟨sact s' r, ho, by rw [e1]; exact hb.1, by rw [e2]; exact hb.2.1, by rw [e3]; exact hb.2.2⟩

/-- **BBH Corollary 5.3.** For each integer `C ≠ 4` the number of integral `Γ̄`-orbits with Markov
constant `C` is finite: some finite set of triples meets every such orbit. -/
theorem bbh_cor_5_3 (C : ℤ) (hC : C ≠ 4) :
    ∃ R : Finset Tri, ∀ t : Tri, markovT t = C → ∃ r ∈ R, GammaOrbit t r := by
  refine ⟨Finset.Icc (-boxB C) (boxB C) ×ˢ (Finset.Icc (-boxB C) (boxB C) ×ˢ
    Finset.Icc (-boxB C) (boxB C)), fun t ht => ?_⟩
  obtain ⟨r, hr, h1, h2, h3⟩ := meetsBox_all (t := t) (by rw [ht]; exact hC)
  rw [ht] at h1 h2 h3
  refine ⟨r, ?_, hr⟩
  simp only [Finset.mem_product, Finset.mem_Icc]
  exact ⟨abs_le.1 h1, abs_le.1 h2, abs_le.1 h3⟩

end QuiverMutation.BBH

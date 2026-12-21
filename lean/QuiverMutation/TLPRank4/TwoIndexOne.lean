import QuiverMutation.TLPRank4.TwoIndexGe2

/-!
# Two-index words in arbitrary rank, VII: central weight one, the matrices (TLP5, M1)

[P10-PROOF, "For r = 1, the map (p, x) ↦ (x, [x]₊ - p) has order five … the quantity
`B_ij - (x_i z_j - z_i x_j)/r` is constant … Thus for r = 1 the labelled matrix returns after ten
steps"].

* `isRef_unique`: two references of the totally proper class differ by a coboundary on the arrows.
* `mem_edgeCons_cob`, `mem_endCons_cob`, `translate_cob`: a coboundary of the gauge which is
  constant `-k` on the centres and `0` elsewhere translates the slot bounds by `k`.
* `IsLine.det_step` (the invariant), **`IsLine.period_ten`**: `Bt (t + 10) = Bt t` for `r = 1`.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- **Two references of the totally proper class differ by a coboundary** (on the arrows). -/
lemma isRef_unique {B : Mat n} (hB : IsSkew B) {g g' : Fin n → Fin n → ℤ} (h : IsRef B g)
    (h' : IsRef B g') : ∃ π : Fin n → ℤ, EqOnArr B g' (cob g π) := by
  obtain ⟨o, p, hT, hd⟩ := h
  obtain ⟨o', p', hT', hd'⟩ := h'
  obtain ⟨q, hq⟩ := exists_isHeight hB (fn_thm_14_3 hB hT hT')
  refine ⟨p + q - p', fun i j hij => ?_⟩
  have e1 := hd i j hij
  have e2 := hd' i j hij
  have e3 : cutDeg o' i j = cutDeg o i j + q j - q i := hq i j hij
  simp only [cob, Pi.add_apply, Pi.sub_apply]
  linarith

lemma mem_edgeCons_cob {B : Mat n} {g : Fin n → Fin n → ℤ} (δ : Fin n → ℤ)
    (x : Fin n × Fin n × ℤ) :
    x ∈ edgeCons B (cob g δ) ↔ (x.1, x.2.1, x.2.2 - δ x.2.1 + δ x.1) ∈ edgeCons B g := by
  obtain ⟨a, b, v⟩ := x
  simp only [mem_edgeCons, cob, Prod.mk.injEq]
  constructor
  · rintro ⟨i, j, hij, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ <;> subst h1 h2
    · exact ⟨_, _, hij, Or.inl ⟨rfl, rfl, by rw [h3]; ring⟩⟩
    · exact ⟨_, _, hij, Or.inr ⟨rfl, rfl, by rw [h3]; ring⟩⟩
  · rintro ⟨i, j, hij, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ <;> subst h1 h2
    · exact ⟨_, _, hij, Or.inl ⟨rfl, rfl, by linarith⟩⟩
    · exact ⟨_, _, hij, Or.inr ⟨rfl, rfl, by linarith⟩⟩

lemma mem_endCons_cob {B : Mat n} {g : Fin n → Fin n → ℤ} (δ : Fin n → ℤ)
    (x : Fin n × Fin n × ℤ) :
    x ∈ endCons B (cob g δ) ↔ (x.1, x.2.1, x.2.2 - δ x.2.1 + δ x.1) ∈ endCons B g := by
  obtain ⟨a, b, v⟩ := x
  simp only [mem_endCons, cob, Prod.mk.injEq]
  constructor
  · rintro ⟨i, k, j, h1, h2, e1, e2, e3⟩
    subst e1 e2
    exact ⟨_, k, _, h1, h2, rfl, rfl, by rw [e3]; ring⟩
  · rintro ⟨i, k, j, h1, h2, e1, e2, e3⟩
    subst e1 e2
    exact ⟨_, k, _, h1, h2, rfl, rfl, by linarith⟩

section CobTranslate

variable (c : ℤ → Fin n) {t t' d k : ℤ} {C C' : List (Fin n × Fin n × ℤ)} (δ : Fin n → ℤ)
  (hC : ∀ x, x ∈ C' ↔ (x.1, x.2.1, x.2.2 - δ x.2.1 + δ x.1) ∈ C)
  (hδ : ∀ v, δ v = if IsCen c t v then -k else 0)
  (hcen : ∀ v, IsCen c t' v ↔ IsCen c t v)
  (hslot : ∀ v, IsCen c t' v → slotOf c t' v = slotOf c t v + d)
include hC hδ hcen hslot

lemma translate_cob_lows : Translate (lowsOf c t C) (lowsOf c t' C') d k := by
  intro y
  rw [mem_lowsOf, mem_lowsOf]
  constructor
  · rintro ⟨x, hx, h1, h2, rfl⟩
    refine ⟨_, (hC x).1 hx, by rwa [← hcen], by rwa [← hcen], ?_⟩
    simp only [hslot _ h2, hδ, if_pos ((hcen _).1 h2), if_neg (fun h => h1 ((hcen _).2 h))]
    ext <;> simp only <;> ring
  · rintro ⟨x, hx, h1, h2, hy⟩
    have h1' : ¬ IsCen c t' x.1 := by rwa [hcen]
    have h2' : IsCen c t' x.2.1 := by rwa [hcen]
    refine ⟨(x.1, x.2.1, x.2.2 + δ x.2.1 - δ x.1), (hC _).2 (by simp only; ring_nf; exact hx),
      h1', h2', ?_⟩
    rw [Prod.ext_iff] at hy; simp only at hy
    simp only [hslot _ h2', hδ, if_pos h2, if_neg h1]
    ext <;> simp only <;> omega

lemma translate_cob_ups : Translate (upsOf c t C) (upsOf c t' C') d k := by
  intro y
  rw [mem_upsOf, mem_upsOf]
  constructor
  · rintro ⟨x, hx, h1, h2, rfl⟩
    refine ⟨_, (hC x).1 hx, by rwa [← hcen], by rwa [← hcen], ?_⟩
    simp only [hslot _ h1, hδ, if_pos ((hcen _).1 h1), if_neg (fun h => h2 ((hcen _).2 h))]
    ext <;> simp only <;> ring
  · rintro ⟨x, hx, h1, h2, hy⟩
    have h1' : IsCen c t' x.1 := by rwa [hcen]
    have h2' : ¬ IsCen c t' x.2.1 := by rwa [hcen]
    refine ⟨(x.1, x.2.1, x.2.2 + δ x.2.1 - δ x.1), (hC _).2 (by simp only; ring_nf; exact hx),
      h1', h2', ?_⟩
    rw [Prod.ext_iff] at hy; simp only at hy
    simp only [hslot _ h1', hδ, if_pos h1, if_neg h2]
    ext <;> simp only <;> omega

omit hslot in
lemma constOK_cob : ConstOK c t' C' ↔ ConstOK c t C := by
  constructor
  · intro h x hx h1 h2
    have := h (x.1, x.2.1, x.2.2 + δ x.2.1 - δ x.1) ((hC _).2 (by simp only; ring_nf; exact hx))
      (by rwa [hcen]) (by rwa [hcen])
    simp only [hδ, if_neg h1, if_neg h2] at this; linarith
  · intro h x hx h1 h2
    have h1' : ¬ IsCen c t x.1 := by rwa [← hcen]
    have h2' : ¬ IsCen c t x.2.1 := by rwa [← hcen]
    have := h _ ((hC x).1 hx) h1' h2'
    simp only [hδ, if_neg h1', if_neg h2'] at this; linarith

end CobTranslate

lemma pos_ident (a b : ℤ) : pos a * pos (-b) - pos (-a) * pos b + pos a * b - a * pos b = 0 := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [pos_of_nonneg ha, pos_of_nonneg hb, pos_of_nonpos (by linarith : -b ≤ 0),
      pos_of_nonpos (by linarith : -a ≤ 0)]; ring
  · rw [pos_of_nonneg ha, pos_of_nonpos hb, pos_of_nonneg (by linarith : 0 ≤ -b),
      pos_of_nonpos (by linarith : -a ≤ 0)]; ring
  · rw [pos_of_nonpos ha, pos_of_nonneg hb, pos_of_nonpos (by linarith : -b ≤ 0),
      pos_of_nonneg (by linarith : 0 ≤ -a)]; ring
  · rw [pos_of_nonpos ha, pos_of_nonpos hb, pos_of_nonneg (by linarith : 0 ≤ -b),
      pos_of_nonneg (by linarith : 0 ≤ -a)]; ring

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
include L

lemma c_add_ten (t : ℤ) : c (t + 10) = c t := by
  have := L.c_add_two_mul t 5; rwa [show t + 2 * ((5 : ℕ) : ℤ) = t + 10 by push_cast; ring] at this

lemma ext_ext_step {u v : Fin n} (hu : ∀ t, u ≠ c t) (hv : ∀ t, v ≠ c t) (t : ℤ) :
    Bt (t + 1) u v = Bt t u v + pos (xs Bt c u t) * pos (-xs Bt c v t) -
      pos (-xs Bt c u t) * pos (xs Bt c v t) := by
  rw [L.step t]
  have := L.skew t v (c t)
  simp only [mutate, hu t, hv t, or_self, if_false]
  unfold xs
  rw [this, neg_neg]

variable (hR : ∀ t, Bt t (c t) (c (t + 1)) = 1)
include hR

/-- **The determinant invariant** (`r = 1`). -/
lemma det_step {u v : Fin n} (hu : ∀ t, u ≠ c t) (hv : ∀ t, v ≠ c t) (t : ℤ) :
    Bt (t + 1) u v - (xs Bt c u (t + 1) * (-xs Bt c v t) - (-xs Bt c u t) * xs Bt c v (t + 1)) =
      Bt t u v - (xs Bt c u t * (-xs Bt c v (t - 1)) - (-xs Bt c u (t - 1)) * xs Bt c v t) := by
  have ru := L.recSeq hR hu (by norm_num) t
  have rv := L.recSeq hR hv (by norm_num) t
  rw [L.ext_ext_step hu hv t, ru, rv]
  have := pos_ident (xs Bt c u t) (xs Bt c v t)
  linear_combination this

/-- **For `r = 1` the matrices have period ten.** -/
theorem period_ten (t : ℤ) : Bt (t + 10) = Bt t := by
  have p10 : ∀ {u : Fin n}, (∀ s, u ≠ c s) → ∀ s, xs Bt c u (s + 10) = xs Bt c u s := by
    intro u hu s
    have rs := L.recSeq hR hu (by norm_num)
    rw [show s + 10 = s + 5 + 5 by ring, rs.period, rs.period]
  have c0 := L.c_add_ten t
  have c1 : c (t + 10 + 1) = c (t + 1) := by rw [show t + 10 + 1 = t + 1 + 10 by ring, L.c_add_ten]
  have sk := L.skew t
  have sk' := L.skew (t + 10)
  -- exterior–centre entries
  have e_first : ∀ s u, Bt s u (c s) = xs Bt c u s := fun _ _ => rfl
  have e_second : ∀ s u, Bt s u (c (s + 1)) = -xs Bt c u (s - 1) := fun s u => by
    have := L.second u s; have := L.skew s (c (s + 1)) u; linarith
  ext i j
  by_cases hi : i = c t ∨ i = c (t + 1)
  · by_cases hj : j = c t ∨ j = c (t + 1)
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · have := sk (c t) (c t); have := sk' (c t) (c t); linarith
      · have h1 := hR (t + 10); rw [c0, c1] at h1; rw [h1, hR t]
      · have h1 := hR (t + 10); rw [c0, c1] at h1
        have := sk (c t) (c (t + 1)); have := sk' (c t) (c (t + 1)); rw [hR t] at *; linarith
      · have := sk (c (t + 1)) (c (t + 1)); have := sk' (c (t + 1)) (c (t + 1)); linarith
    · push Not at hj
      have hjall := L.ext_all hj.1 hj.2
      rcases hi with rfl | rfl
      · have a1 := e_first (t + 10) j; rw [c0, p10 hjall] at a1
        have := sk j (c t); have := sk' j (c t); rw [e_first] at *; linarith
      · have a1 := e_second (t + 10) j; rw [c1, show t + 10 - 1 = t - 1 + 10 by ring,
          p10 hjall] at a1
        have a2 := e_second t j
        have := sk j (c (t + 1)); have := sk' j (c (t + 1)); linarith
  · push Not at hi
    have hiall := L.ext_all hi.1 hi.2
    by_cases hj : j = c t ∨ j = c (t + 1)
    · rcases hj with rfl | rfl
      · have a1 := e_first (t + 10) i; rw [c0, p10 hiall] at a1; rw [a1]; rfl
      · have a1 := e_second (t + 10) i
        rw [c1, show t + 10 - 1 = t - 1 + 10 by ring, p10 hiall] at a1
        rw [a1, e_second t i]
    · push Not at hj
      have hjall := L.ext_all hj.1 hj.2
      -- the invariant is constant
      set I : ℤ → ℤ := fun s => Bt s i j - (xs Bt c i s * (-xs Bt c j (s - 1)) -
        (-xs Bt c i (s - 1)) * xs Bt c j s) with hI
      have hc : ∀ s, I (s + 1) = I s := fun s => by
        simp only [hI, add_sub_cancel_right]; exact L.det_step hR hiall hjall s
      have h1 := int_const I hc (t + 10)
      have h2 := int_const I hc t
      simp only [hI] at h1 h2
      rw [show t + 10 - 1 = t - 1 + 10 by ring] at h1
      simp only [p10 hiall, p10 hjall] at h1
      linarith

end IsLine

end QuiverMutation.TLP

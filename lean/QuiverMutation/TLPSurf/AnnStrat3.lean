import QuiverMutation.TLPSurf.AnnStrat2

/-!
# The sufficiency strategy: merges (TLPSURF4, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Sufficiency": a merge removes a bridge `k` and
creates a sector base. On a boundary with at least four marked points and other peripheral labels
the new base takes their common height; otherwise it takes `H k - 1` when that sign is legal and
`H k` is maximal, and `H k` else.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {m p q : ℕ}

section Strat

variable {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T) {k : Fin (m + 1)}
  (hk : k ≠ c) {a b e d : ℕ} (hq : Quad (p + q + 2) (T ∘ c.succAbove) a b e d)
  {H : Fin (m + 1) → ℤ} (ht : Test p q T H)
  (hdeg : ∀ i j, 0 < annB p q c T i j →
    0 ≤ gP p T i j + H j - H i ∧ gP p T i j + H j - H i ≤ 1)
include hT hk hq ht hdeg

/-- **Merge of two outer steps** (`bd ↦ ae`, `e ≤ p < d`). -/
theorem good_OOOI_bd (hkb : T k = (b, d)) (hep : e ≤ p) (hpd : p < d) :
    Good p q c T H k (a, e) (-1) := by
  have hq0 := hq
  obtain ⟨q1, q2, q3, eab, ebe, eed, ead⟩ := hq0
  have hN := ead.lt hT.tri; simp only at hN
  have hp := hT.hp; have hqq := hT.hq
  have hκ : Sits p c T k (b, d) := Or.inl hkb.symm
  have kbr : IsBr p (T k) := by rw [hkb]; unfold IsBr; simp only; omega
  obtain ⟨la, hsa⟩ := hT.sits_of_br ead (by unfold IsBr; simp only; omega)
  obtain ⟨le, hse⟩ := hT.sits_of_br eed (by unfold IsBr; simp only; omega)
  have hlak : la ≠ k := fun e' => by
    rw [e'] at hsa; have := sits_of_ne hk hsa; rw [hkb] at this
    simp only [Prod.mk.injEq] at this; omega
  have dla := hT.deg_of hdeg hsa hκ (by have h := hT.arrin_bd hk hq hkb hsa (Or.inr rfl); rwa [hkb] at h)
  have dle := hT.deg_of hdeg hκ hse (by have h := hT.arrout_bd hk hq hkb hse (Or.inr rfl); rwa [hkb] at h)
  have ga : gC p (a, d) (b, d) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  have ge : gC p (b, d) (e, d) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  rw [ga] at dla; rw [ge] at dle
  have labr : IsBr p (T la) := (hT.kind_sits hsa).1.1 (by unfold IsBr; simp only; omega)
  -- the peripheral neighbours
  have dbe : ∀ j, Sits p c T j (b, e) → H j ≤ H k ∧ H k - 1 ≤ H j := by
    intro j hj
    have := hT.deg_of hdeg hj hκ (by have h := hT.arrin_bd hk hq hkb hj (Or.inl rfl); rwa [hkb] at h)
    unfold gC IsBr at this; simp only at this; split_ifs at this <;> omega
  have dab : ∀ i, Sits p c T i (a, b) → H i ≤ H k ∧ H k - 1 ≤ H i := by
    intro i hi
    have := hT.deg_of hdeg hκ hi (by have h := hT.arrout_bd hk hq hkb hi (Or.inl rfl); rwa [hkb] at h)
    unfold gC IsBr at this; simp only at this; split_ifs at this <;> omega
  have outab : ∀ i, Sits p c T i (a, b) → IsOut p (T i) ∧ b ≥ a + 2 := by
    intro i hi
    have hper := hT.sits_per hi (by unfold IsBr; simp only; omega)
    have := hT.lt hper.2; rw [← hper.1] at this ⊢; unfold IsOut; simp only at this ⊢; omega
  have outbe : ∀ j, Sits p c T j (b, e) → IsOut p (T j) ∧ e ≥ b + 2 := by
    intro j hj
    have hper := hT.sits_per hj (by unfold IsBr; simp only; omega)
    have := hT.lt hper.2; rw [← hper.1] at this ⊢; unfold IsOut; simp only at this ⊢; omega
  have hlegal : ∀ s : ℤ, (s = 0 → (∀ i, Sits p c T i (a, b) → H i = H k - 1) ∧ H le = H k) →
      (s = 1 → (∀ j, Sits p c T j (b, e) → H j = H k) ∧ H la = H k) →
      Legal (annB p q c T) (fun i j => gP p T i j + H j - H i) k s := by
    intro s h0 h1
    refine hT.legal_of hκ (fun j h => hT.in_bd hk hq hkb h) (fun i h => hT.out_bd hk hq hkb h)
      (fun hs i x hx hx' => ?_) (fun hs j x hx hx' => ?_)
    · obtain ⟨h0a, h0e⟩ := h0 hs
      rcases hx' with rfl | rfl
      · have := h0a i hx; unfold gC IsBr; simp only; split_ifs <;> omega
      · rw [hT.sits_unique hx hse, ge]; omega
    · obtain ⟨h1b, h1a⟩ := h1 hs
      rcases hx' with rfl | rfl
      · have := h1b j hx; unfold gC IsBr; simp only; split_ifs <;> omega
      · rw [hT.sits_unique hx hsa, ga]; omega
  by_cases hb1 : 4 ≤ p ∧ ∃ i, IsOut p (T i)
  · obtain ⟨hp4, i0, hi0⟩ := hb1
    have hi0k : i0 ≠ k := fun e' => by rw [e'] at hi0; unfold IsOut IsBr at *; omega
    have hi0b : ¬ IsBr p (T i0) := by unfold IsOut IsBr at *; omega
    have c1 := ht.per_le i0 k hi0b kbr
    have c2 := ht.spread k i0
    refine ⟨H i0 - H k + 1, by omega, hlegal _ (fun hs => ⟨fun i hi => ?_, ?_⟩)
      (fun hs => ⟨fun j hj => ?_, ?_⟩), ?_⟩
    · have := ht.outer hp4 i i0 (outab i hi).1 hi0; omega
    · have := ht.spread le i0; omega
    · have := ht.outer hp4 j i0 (outbe j hj).1 hi0; omega
    · have := ht.per_le i0 la hi0b labr; omega
    · rw [show H k + (H i0 - H k + 1) + -1 = H i0 by ring]
      refine test_copy ht hi0k ?_
      have kk := hT.kind i0
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun _ => hi0, fun _ => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
      · unfold IsBr at h; simp only at h; omega
      · exact absurd h hi0b
      · unfold IsOut; simp only; omega
      · unfold IsIn at h; simp only at h; omega
      · have := hT.lt' i0; unfold IsIn IsOut at *; omega
  · by_cases hA : (∀ j, H j ≤ H k) ∧ (∀ i, Sits p c T i (a, b) → H i = H k - 1) ∧ H le = H k
    · obtain ⟨hM, hab, hle⟩ := hA
      refine ⟨0, Or.inl rfl, hlegal 0 (fun _ => ⟨hab, hle⟩) (fun h => absurd h (by norm_num)), ?_⟩
      rw [show H k + 0 + -1 = H k - 1 by ring]
      refine test_update ht (fun j _ => ⟨by have := ht.spread k j; omega, by have := hM j; omega⟩)
        (fun h => absurd h (by unfold IsBr; simp only; omega))
        (fun _ j _ _ => by have := ht.spread k j; omega)
        (fun _ hp4 i _ hi => absurd ⟨hp4, i, hi⟩ hb1) (fun h => absurd h (by unfold IsIn; simp only; omega))
    · -- the plus sign: `k` keeps its height
      have key : (∀ j, IsBr p (T j) → H k ≤ H j) ∧ (∀ j, Sits p c T j (b, e) → H j = H k) ∧
          H la = H k := by
        by_cases hM : ∀ j, H j ≤ H k
        · have hle : H le = H k := by have := hM le; omega
          have : ∃ i, Sits p c T i (a, b) ∧ H i = H k := by
            by_contra hc
            push Not at hc
            exact hA ⟨hM, fun i hi => by have := dab i hi; have := hc i hi; omega, hle⟩
          obtain ⟨i, hi, hik⟩ := this
          have iout := outab i hi
          have hib : ¬ IsBr p (T i) := by unfold IsOut IsBr at *; omega
          refine ⟨fun j hj => by have := ht.per_le i j hib hj; omega, fun j hj => ?_, ?_⟩
          · exfalso
            have := outbe j hj
            exact hb1 ⟨by omega, i, iout.1⟩
          · have := ht.per_le i la hib labr; omega
        · push Not at hM
          obtain ⟨j0, hj0⟩ := hM
          have hmin : ∀ j, H k ≤ H j := fun j => by have := ht.spread j0 j; omega
          exact ⟨fun j _ => hmin j, fun j hj => by have := dbe j hj; have := hmin j; omega,
            by have := hmin la; omega⟩
      obtain ⟨kb, kbe, kla⟩ := key
      refine ⟨1, Or.inr rfl, hlegal 1 (fun h => absurd h (by norm_num)) (fun _ => ⟨kbe, kla⟩), ?_⟩
      rw [show H k + 1 + -1 = H k by ring]
      refine test_update ht (fun j _ => ⟨ht.spread k j, ht.spread j k⟩)
        (fun h => absurd h (by unfold IsBr; simp only; omega))
        (fun _ j _ hj => kb j hj)
        (fun _ hp4 i _ hi => absurd ⟨hp4, i, hi⟩ hb1) (fun h => absurd h (by unfold IsIn; simp only; omega))

/-- **Merge of two inner steps** (`ae ↦ bd`, `a ≤ p < b`). -/
theorem good_OIII_ac (hka : T k = (a, e)) (hap : a ≤ p) (hpb : p < b) :
    Good p q c T H k (b, d) (-1) := by
  have hq0 := hq
  obtain ⟨q1, q2, q3, eab, ebe, eed, ead⟩ := hq0
  have hN := ead.lt hT.tri; simp only at hN
  have hp := hT.hp; have hqq := hT.hq
  have hκ : Sits p c T k (a, e) := Or.inl hka.symm
  have kbr : IsBr p (T k) := by rw [hka]; unfold IsBr; simp only; omega
  obtain ⟨lb, hsb⟩ := hT.sits_of_br eab (by unfold IsBr; simp only; omega)
  obtain ⟨ld, hsd⟩ := hT.sits_of_br ead (by unfold IsBr; simp only; omega)
  have dlb := hT.deg_of hdeg hsb hκ (by have h := hT.arrin_ac hk hq hka hsb (Or.inl rfl); rwa [hka] at h)
  have dld := hT.deg_of hdeg hκ hsd (by have h := hT.arrout_ac hk hq hka hsd (Or.inr rfl); rwa [hka] at h)
  have gb : gC p (a, b) (a, e) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  have gd : gC p (a, e) (a, d) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  rw [gb] at dlb; rw [gd] at dld
  have lbbr : IsBr p (T lb) := (hT.kind_sits hsb).1.1 (by unfold IsBr; simp only; omega)
  have ded : ∀ j, Sits p c T j (e, d) → H j ≤ H k ∧ H k - 1 ≤ H j := by
    intro j hj
    have := hT.deg_of hdeg hj hκ (by have h := hT.arrin_ac hk hq hka hj (Or.inr rfl); rwa [hka] at h)
    unfold gC IsBr at this; simp only at this; split_ifs at this <;> omega
  have dbe : ∀ i, Sits p c T i (b, e) → H i ≤ H k ∧ H k - 1 ≤ H i := by
    intro i hi
    have := hT.deg_of hdeg hκ hi (by have h := hT.arrout_ac hk hq hka hi (Or.inl rfl); rwa [hka] at h)
    unfold gC IsBr at this; simp only at this; split_ifs at this <;> omega
  have inbe : ∀ i, Sits p c T i (b, e) → IsIn p (T i) ∧ e ≥ b + 2 := by
    intro i hi
    have hper := hT.sits_per hi (by unfold IsBr; simp only; omega)
    have := hT.lt hper.2; rw [← hper.1] at this ⊢; unfold IsIn; simp only at this ⊢; omega
  have ined : ∀ j, Sits p c T j (e, d) → IsIn p (T j) ∧ d ≥ e + 2 := by
    intro j hj
    have hper := hT.sits_per hj (by unfold IsBr; simp only; omega)
    have := hT.lt hper.2; rw [← hper.1] at this ⊢; unfold IsIn; simp only at this ⊢; omega
  have hlegal : ∀ s : ℤ, (s = 0 → (∀ i, Sits p c T i (b, e) → H i = H k - 1) ∧ H ld = H k) →
      (s = 1 → (∀ j, Sits p c T j (e, d) → H j = H k) ∧ H lb = H k) →
      Legal (annB p q c T) (fun i j => gP p T i j + H j - H i) k s := by
    intro s h0 h1
    refine hT.legal_of hκ (fun j h => hT.in_ac hk hq hka h) (fun i h => hT.out_ac hk hq hka h)
      (fun hs i x hx hx' => ?_) (fun hs j x hx hx' => ?_)
    · obtain ⟨h0b, h0d⟩ := h0 hs
      rcases hx' with rfl | rfl
      · have := h0b i hx; unfold gC IsBr; simp only; split_ifs <;> omega
      · rw [hT.sits_unique hx hsd, gd]; omega
    · obtain ⟨h1e, h1b⟩ := h1 hs
      rcases hx' with rfl | rfl
      · rw [hT.sits_unique hx hsb, gb]; omega
      · have := h1e j hx; unfold gC IsBr; simp only; split_ifs <;> omega
  by_cases hb1 : 4 ≤ q ∧ ∃ i, IsIn p (T i)
  · obtain ⟨hq4, i0, hi0⟩ := hb1
    have hi0k : i0 ≠ k := fun e' => by rw [e'] at hi0; unfold IsIn IsBr at *; omega
    have hi0b : ¬ IsBr p (T i0) := by unfold IsIn IsBr at *; omega
    have c1 := ht.per_le i0 k hi0b kbr
    have c2 := ht.spread k i0
    refine ⟨H i0 - H k + 1, by omega, hlegal _ (fun hs => ⟨fun i hi => ?_, ?_⟩)
      (fun hs => ⟨fun j hj => ?_, ?_⟩), ?_⟩
    · have := ht.inner hq4 i i0 (inbe i hi).1 hi0; omega
    · have := ht.spread ld i0; omega
    · have := ht.inner hq4 j i0 (ined j hj).1 hi0; omega
    · have := ht.per_le i0 lb hi0b lbbr; omega
    · rw [show H k + (H i0 - H k + 1) + -1 = H i0 by ring]
      refine test_copy ht hi0k ?_
      refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun _ => hi0, fun _ => ?_⟩⟩
      · unfold IsBr at h; simp only at h; omega
      · exact absurd h hi0b
      · unfold IsOut at h; simp only at h; omega
      · have := hT.lt' i0; unfold IsIn IsOut at *; omega
      · unfold IsIn; simp only; omega
  · by_cases hA : (∀ j, H j ≤ H k) ∧ (∀ i, Sits p c T i (b, e) → H i = H k - 1) ∧ H ld = H k
    · obtain ⟨hM, hbe, hld⟩ := hA
      refine ⟨0, Or.inl rfl, hlegal 0 (fun _ => ⟨hbe, hld⟩) (fun h => absurd h (by norm_num)), ?_⟩
      rw [show H k + 0 + -1 = H k - 1 by ring]
      refine test_update ht (fun j _ => ⟨by have := ht.spread k j; omega, by have := hM j; omega⟩)
        (fun h => absurd h (by unfold IsBr; simp only; omega))
        (fun _ j _ _ => by have := ht.spread k j; omega)
        (fun h => absurd h (by unfold IsOut; simp only; omega))
        (fun _ hq4 i _ hi => absurd ⟨hq4, i, hi⟩ hb1)
    · have key : (∀ j, IsBr p (T j) → H k ≤ H j) ∧ (∀ j, Sits p c T j (e, d) → H j = H k) ∧
          H lb = H k := by
        by_cases hM : ∀ j, H j ≤ H k
        · have hld : H ld = H k := by have := hM ld; omega
          have : ∃ i, Sits p c T i (b, e) ∧ H i = H k := by
            by_contra hc
            push Not at hc
            exact hA ⟨hM, fun i hi => by have := dbe i hi; have := hc i hi; omega, hld⟩
          obtain ⟨i, hi, hik⟩ := this
          have iin := inbe i hi
          have hib : ¬ IsBr p (T i) := by unfold IsIn IsBr at *; omega
          refine ⟨fun j hj => by have := ht.per_le i j hib hj; omega, fun j hj => ?_, ?_⟩
          · exfalso
            have := ined j hj
            exact hb1 ⟨by omega, i, iin.1⟩
          · have := ht.per_le i lb hib lbbr; omega
        · push Not at hM
          obtain ⟨j0, hj0⟩ := hM
          have hmin : ∀ j, H k ≤ H j := fun j => by have := ht.spread j0 j; omega
          exact ⟨fun j _ => hmin j, fun j hj => by have := ded j hj; have := hmin j; omega,
            by have := hmin lb; omega⟩
      obtain ⟨kb, ked, klb⟩ := key
      refine ⟨1, Or.inr rfl, hlegal 1 (fun h => absurd h (by norm_num)) (fun _ => ⟨ked, klb⟩), ?_⟩
      rw [show H k + 1 + -1 = H k by ring]
      refine test_update ht (fun j _ => ⟨ht.spread k j, ht.spread j k⟩)
        (fun h => absurd h (by unfold IsBr; simp only; omega))
        (fun _ j _ hj => kb j hj)
        (fun h => absurd h (by unfold IsOut; simp only; omega))
        (fun _ hq4 i _ hi => absurd ⟨hq4, i, hi⟩ hb1)

end Strat

end QuiverMutation.TLP.Annulus

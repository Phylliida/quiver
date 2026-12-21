import QuiverMutation.TLPSurf.AnnStrat

/-!
# The sufficiency strategy: interior flips, splits and swaps (TLPSURF4, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Sufficiency". For a flip at `k` (not the cut)
in its quadrilateral `a < b < e < d`, `Good … k y cst`: some legal sign `s` keeps the test, the new
height being `H k + s + cst`. The new height is copied from a neighbour (`test_copy`):
interior flips (`OOOO`, `IIII`): the label on `ad`; splits: the tail bridge; swaps: the maximum
(resp. minimum) of the two neighbouring bridges.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {m p q : ℕ}

/-- Kinds of explicit chords. -/
macro "kind_tac" : tactic => `(tactic| (refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_,
  fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> (try simp only [IsBr, IsOut, IsIn] at *) <;>
  omega))

/-- A single kind equivalence of explicit chords. -/
macro "kind1_tac" : tactic => `(tactic| (constructor <;> intro h <;>
  (try simp only [IsBr, IsOut, IsIn] at *) <;> omega))

/-- Some legal sign keeps the test. -/
def Good (p q : ℕ) (c : Fin (m + 1)) (T : Fin (m + 1) → ℕ × ℕ) (H : Fin (m + 1) → ℤ)
    (k : Fin (m + 1)) (y : ℕ × ℕ) (cst : ℤ) : Prop :=
  ∃ s : ℤ, (s = 0 ∨ s = 1) ∧ Legal (annB p q c T) (fun i j => gP p T i j + H j - H i) k s ∧
    Test p q (Function.update T k y) (Function.update H k (H k + s + cst))

lemma AnnTri.sits_unique {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T) {i j : Fin (m + 1)} {x : ℕ × ℕ} (hi : Sits p c T i x)
    (hj : Sits p c T j x) : i = j := by
  rcases hi with hi | ⟨rfl, hi⟩ <;> rcases hj with hj | ⟨rfl, hj⟩
  · exact hT.inj' (hi.symm.trans hj)
  · exact absurd (hi.symm.trans hj) (hT.ne_s2 i)
  · exact absurd (hj.symm.trans hi) (hT.ne_s2 j)
  · rfl

section Strat

variable {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T) {k : Fin (m + 1)}
  (hk : k ≠ c) {a b e d : ℕ} (hq : Quad (p + q + 2) (T ∘ c.succAbove) a b e d)
  {H : Fin (m + 1) → ℤ} (ht : Test p q T H)
  (hdeg : ∀ i j, 0 < annB p q c T i j →
    0 ≤ gP p T i j + H j - H i ∧ gP p T i j + H j - H i ≤ 1)
include hT hk hq ht hdeg

/-- **Interior flip in an outer sector** (`ae ↦ bd`). -/
theorem good_OOOO_ac (hka : T k = (a, e)) (hdp : d ≤ p) : Good p q c T H k (b, d) 0 := by
  have hq0 := hq
  obtain ⟨q1, q2, q3, eab, ebe, eed, ead⟩ := hq0
  have hN := ead.lt hT.tri; simp only at hN
  have hp := hT.hp; have hqq := hT.hq
  have hκ : Sits p c T k (a, e) := Or.inl hka.symm
  obtain ⟨l, hlc, hTl⟩ := hT.sits_of_diag ead (by simp only; omega) (by simp only; omega)
  have hsl : Sits p c T l (a, d) := Or.inl hTl.symm
  have hlk : l ≠ k := fun e' => by rw [e', hka] at hTl; simp only [Prod.mk.injEq] at hTl; omega
  have dl := hT.deg_of hdeg hκ hsl (hT.arrout_ac hk hq hka hsl (Or.inr rfl) |> fun h => by
    rwa [hka] at h)
  have gl : gC p (a, e) (a, d) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  rw [gl] at dl
  have kout : IsOut p (T k) := by rw [hka]; unfold IsOut; simp only; omega
  have lout : IsOut p (T l) := by rw [hTl]; unfold IsOut; simp only; omega
  refine ⟨H l - H k, by omega, hT.legal_of hκ (fun j h => hT.in_ac hk hq hka h)
    (fun i h => hT.out_ac hk hq hka h) (fun hs i x hx hx' => ?_) (fun hs j x hx hx' => ?_), ?_⟩
  · rcases hx' with rfl | rfl
    · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
      by_cases hp4 : 4 ≤ p
      · have := ht.outer hp4 i k (by rw [← hper.1]; unfold IsOut; simp only; omega) kout
        unfold gC IsBr; simp only; split_ifs <;> omega
      · have := hT.lt hper.2; rw [← hper.1] at this; simp only at this; omega
    · rw [hT.sits_unique hx hsl, gl]; omega
  · by_cases hp4 : 4 ≤ p
    · have := ht.outer hp4 l k lout kout; omega
    · rcases hx' with rfl | rfl
      · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
        have := hT.lt hper.2; rw [← hper.1] at this; simp only at this; omega
      · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
        have := hT.lt hper.2; rw [← hper.1] at this; simp only at this; omega
  · rw [show H k + (H l - H k) + 0 = H l by ring]
    refine test_copy ht hlk ?_
    rw [hTl]; kind_tac

/-- **Interior flip in an inner sector** (`ae ↦ bd`). -/
theorem good_IIII_ac (hka : T k = (a, e)) (hap : p < a) : Good p q c T H k (b, d) 0 := by
  have hq0 := hq
  obtain ⟨q1, q2, q3, eab, ebe, eed, ead⟩ := hq0
  have hN := ead.lt hT.tri; simp only at hN
  have hp := hT.hp; have hqq := hT.hq
  have hκ : Sits p c T k (a, e) := Or.inl hka.symm
  obtain ⟨l, hlc, hTl⟩ := hT.sits_of_diag ead (by simp only; omega) (by simp only; omega)
  have hsl : Sits p c T l (a, d) := Or.inl hTl.symm
  have hlk : l ≠ k := fun e' => by rw [e', hka] at hTl; simp only [Prod.mk.injEq] at hTl; omega
  have dl := hT.deg_of hdeg hκ hsl (by have h := hT.arrout_ac hk hq hka hsl (Or.inr rfl); rwa [hka] at h)
  have gl : gC p (a, e) (a, d) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  rw [gl] at dl
  have kin : IsIn p (T k) := by rw [hka]; unfold IsIn; simp only; omega
  have lin : IsIn p (T l) := by rw [hTl]; unfold IsIn; simp only; omega
  refine ⟨H l - H k, by omega, hT.legal_of hκ (fun j h => hT.in_ac hk hq hka h)
    (fun i h => hT.out_ac hk hq hka h) (fun hs i x hx hx' => ?_) (fun hs j x hx hx' => ?_), ?_⟩
  · rcases hx' with rfl | rfl
    · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
      by_cases hq4 : 4 ≤ q
      · have := ht.inner hq4 i k (by rw [← hper.1]; unfold IsIn; simp only; omega) kin
        unfold gC IsBr; simp only; split_ifs <;> omega
      · have := hT.lt hper.2; rw [← hper.1] at this; simp only at this; omega
    · rw [hT.sits_unique hx hsl, gl]; omega
  · by_cases hq4 : 4 ≤ q
    · have := ht.inner hq4 l k lin kin; omega
    · rcases hx' with rfl | rfl
      · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
        have := hT.lt hper.2; rw [← hper.1] at this; simp only at this; omega
      · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
        have := hT.lt hper.2; rw [← hper.1] at this; simp only at this; omega
  · rw [show H k + (H l - H k) + 0 = H l by ring]
    refine test_copy ht hlk ?_
    rw [hTl]; kind_tac

/-- **Interior flip in an outer sector** (`bd ↦ ae`). -/
theorem good_OOOO_bd (hkb : T k = (b, d)) (hdp : d ≤ p) : Good p q c T H k (a, e) (-1) := by
  have hq0 := hq
  obtain ⟨q1, q2, q3, eab, ebe, eed, ead⟩ := hq0
  have hN := ead.lt hT.tri; simp only at hN
  have hp := hT.hp; have hqq := hT.hq
  have hκ : Sits p c T k (b, d) := Or.inl hkb.symm
  obtain ⟨l, hlc, hTl⟩ := hT.sits_of_diag ead (by simp only; omega) (by simp only; omega)
  have hsl : Sits p c T l (a, d) := Or.inl hTl.symm
  have hlk : l ≠ k := fun e' => by rw [e', hkb] at hTl; simp only [Prod.mk.injEq] at hTl; omega
  have dl := hT.deg_of hdeg hsl hκ (by have h := hT.arrin_bd hk hq hkb hsl (Or.inr rfl); rwa [hkb] at h)
  have gl : gC p (a, d) (b, d) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  rw [gl] at dl
  have kout : IsOut p (T k) := by rw [hkb]; unfold IsOut; simp only; omega
  have lout : IsOut p (T l) := by rw [hTl]; unfold IsOut; simp only; omega
  refine ⟨H l - H k + 1, by omega, hT.legal_of hκ (fun j h => hT.in_bd hk hq hkb h)
    (fun i h => hT.out_bd hk hq hkb h) (fun hs i x hx hx' => ?_) (fun hs j x hx hx' => ?_), ?_⟩
  · by_cases hp4 : 4 ≤ p
    · have := ht.outer hp4 l k lout kout; omega
    · rcases hx' with rfl | rfl
      · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
        have := hT.lt hper.2; rw [← hper.1] at this; simp only at this; omega
      · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
        have := hT.lt hper.2; rw [← hper.1] at this; simp only at this; omega
  · rcases hx' with rfl | rfl
    · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
      by_cases hp4 : 4 ≤ p
      · have := ht.outer hp4 j k (by rw [← hper.1]; unfold IsOut; simp only; omega) kout
        unfold gC IsBr; simp only; split_ifs <;> omega
      · have := hT.lt hper.2; rw [← hper.1] at this; simp only at this; omega
    · rw [hT.sits_unique hx hsl, gl]; omega
  · rw [show H k + (H l - H k + 1) + -1 = H l by ring]
    refine test_copy ht hlk ?_
    rw [hTl]; kind_tac

/-- **Interior flip in an inner sector** (`bd ↦ ae`). -/
theorem good_IIII_bd (hkb : T k = (b, d)) (hap : p < a) : Good p q c T H k (a, e) (-1) := by
  have hq0 := hq
  obtain ⟨q1, q2, q3, eab, ebe, eed, ead⟩ := hq0
  have hN := ead.lt hT.tri; simp only at hN
  have hp := hT.hp; have hqq := hT.hq
  have hκ : Sits p c T k (b, d) := Or.inl hkb.symm
  obtain ⟨l, hlc, hTl⟩ := hT.sits_of_diag ead (by simp only; omega) (by simp only; omega)
  have hsl : Sits p c T l (a, d) := Or.inl hTl.symm
  have hlk : l ≠ k := fun e' => by rw [e', hkb] at hTl; simp only [Prod.mk.injEq] at hTl; omega
  have dl := hT.deg_of hdeg hsl hκ (by have h := hT.arrin_bd hk hq hkb hsl (Or.inr rfl); rwa [hkb] at h)
  have gl : gC p (a, d) (b, d) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  rw [gl] at dl
  have kin : IsIn p (T k) := by rw [hkb]; unfold IsIn; simp only; omega
  have lin : IsIn p (T l) := by rw [hTl]; unfold IsIn; simp only; omega
  refine ⟨H l - H k + 1, by omega, hT.legal_of hκ (fun j h => hT.in_bd hk hq hkb h)
    (fun i h => hT.out_bd hk hq hkb h) (fun hs i x hx hx' => ?_) (fun hs j x hx hx' => ?_), ?_⟩
  · by_cases hq4 : 4 ≤ q
    · have := ht.inner hq4 l k lin kin; omega
    · rcases hx' with rfl | rfl
      · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
        have := hT.lt hper.2; rw [← hper.1] at this; simp only at this; omega
      · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
        have := hT.lt hper.2; rw [← hper.1] at this; simp only at this; omega
  · rcases hx' with rfl | rfl
    · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
      by_cases hq4 : 4 ≤ q
      · have := ht.inner hq4 j k (by rw [← hper.1]; unfold IsIn; simp only; omega) kin
        unfold gC IsBr; simp only; split_ifs <;> omega
      · have := hT.lt hper.2; rw [← hper.1] at this; simp only at this; omega
    · rw [hT.sits_unique hx hsl, gl]; omega
  · rw [show H k + (H l - H k + 1) + -1 = H l by ring]
    refine test_copy ht hlk ?_
    rw [hTl]; kind_tac

/-- **Split of an outer step** (`ae ↦ bd`, `e ≤ p < d`): the new bridge copies the tail `ad`. -/
theorem good_OOOI_ac (hka : T k = (a, e)) (hep : e ≤ p) (hpd : p < d) :
    Good p q c T H k (b, d) 0 := by
  have hq0 := hq
  obtain ⟨q1, q2, q3, eab, ebe, eed, ead⟩ := hq0
  have hN := ead.lt hT.tri; simp only at hN
  have hp := hT.hp; have hqq := hT.hq
  have hκ : Sits p c T k (a, e) := Or.inl hka.symm
  obtain ⟨l, hsl⟩ := hT.sits_of_br ead (by unfold IsBr; simp only; omega)
  have hlk : l ≠ k := fun e' => by
    rw [e'] at hsl; have := sits_of_ne hk hsl; rw [hka] at this
    simp only [Prod.mk.injEq] at this; omega
  have dl := hT.deg_of hdeg hκ hsl (by have h := hT.arrout_ac hk hq hka hsl (Or.inr rfl); rwa [hka] at h)
  have gl : gC p (a, e) (a, d) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  rw [gl] at dl
  have kl := hT.kind_sits hsl
  have lbr : IsBr p (T l) := kl.1.1 (by unfold IsBr; simp only; omega)
  refine ⟨H l - H k, by omega, hT.legal_of hκ (fun j h => hT.in_ac hk hq hka h)
    (fun i h => hT.out_ac hk hq hka h) (fun hs i x hx hx' => ?_) (fun hs j x hx hx' => ?_), ?_⟩
  · rcases hx' with rfl | rfl
    · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
      have di := hT.deg_of hdeg hκ hx (by have h := hT.arrout_ac hk hq hka hx (Or.inl rfl); rwa [hka] at h)
      have := ht.per_le i l (by rw [← hper.1]; unfold IsBr; simp only; omega) lbr
      unfold gC IsBr at di ⊢; simp only at di ⊢; split_ifs at di ⊢ <;> omega
    · rw [hT.sits_unique hx hsl, gl]; omega
  · rcases hx' with rfl | rfl
    · have dj := hT.deg_of hdeg hx hκ (by have h := hT.arrin_ac hk hq hka hx (Or.inl rfl); rwa [hka] at h)
      have := ht.spread l j
      unfold gC IsBr at dj ⊢; simp only at dj ⊢; split_ifs at dj ⊢ <;> omega
    · have ar : ArrE (AE p q c T) (a, d) (e, d) :=
        Or.inr (Or.inl ⟨rfl, q1.trans q2, by rw [← hka]; exact hT.edge hk⟩)
      have dj := hT.deg_of hdeg hsl hx ar
      have := ht.spread j k
      unfold gC IsBr at dj ⊢; simp only at dj ⊢; split_ifs at dj ⊢ <;> omega
  · rw [show H k + (H l - H k) + 0 = H l by ring]
    refine test_copy ht hlk ⟨Iff.trans ?_ kl.1, Iff.trans ?_ kl.2.1, Iff.trans ?_ kl.2.2⟩ <;>
      kind1_tac

/-- **Split of an inner step** (`bd ↦ ae`, `a ≤ p < b`): the new bridge copies the tail `ab`. -/
theorem good_OIII_bd (hkb : T k = (b, d)) (hap : a ≤ p) (hpb : p < b) :
    Good p q c T H k (a, e) 0 := by
  have hq0 := hq
  obtain ⟨q1, q2, q3, eab, ebe, eed, ead⟩ := hq0
  have hN := ead.lt hT.tri; simp only at hN
  have hp := hT.hp; have hqq := hT.hq
  have hκ : Sits p c T k (b, d) := Or.inl hkb.symm
  obtain ⟨l, hsl⟩ := hT.sits_of_br eab (by unfold IsBr; simp only; omega)
  have hlk : l ≠ k := fun e' => by
    rw [e'] at hsl; have := sits_of_ne hk hsl; rw [hkb] at this
    simp only [Prod.mk.injEq] at this; omega
  have dl := hT.deg_of hdeg hκ hsl (by have h := hT.arrout_bd hk hq hkb hsl (Or.inl rfl); rwa [hkb] at h)
  have gl : gC p (b, d) (a, b) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  rw [gl] at dl
  have kl := hT.kind_sits hsl
  have lbr : IsBr p (T l) := kl.1.1 (by unfold IsBr; simp only; omega)
  refine ⟨H l - H k, by omega, hT.legal_of hκ (fun j h => hT.in_bd hk hq hkb h)
    (fun i h => hT.out_bd hk hq hkb h) (fun hs i x hx hx' => ?_) (fun hs j x hx hx' => ?_), ?_⟩
  · rcases hx' with rfl | rfl
    · rw [hT.sits_unique hx hsl, gl]; omega
    · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
      have di := hT.deg_of hdeg hκ hx (by have h := hT.arrout_bd hk hq hkb hx (Or.inr rfl); rwa [hkb] at h)
      have := ht.per_le i l (by rw [← hper.1]; unfold IsBr; simp only; omega) lbr
      unfold gC IsBr at di ⊢; simp only at di ⊢; split_ifs at di ⊢ <;> omega
  · rcases hx' with rfl | rfl
    · have dj := hT.deg_of hdeg hx hκ (by have h := hT.arrin_bd hk hq hkb hx (Or.inl rfl); rwa [hkb] at h)
      have := ht.spread l j
      unfold gC IsBr at dj ⊢; simp only at dj ⊢; split_ifs at dj ⊢ <;> omega
    · have ar : ArrE (AE p q c T) (a, b) (a, d) :=
        Or.inl ⟨rfl, q2.trans q3, by rw [← hkb]; exact hT.edge hk⟩
      have dj := hT.deg_of hdeg hsl hx ar
      have := ht.spread j k
      unfold gC IsBr at dj ⊢; simp only at dj ⊢; split_ifs at dj ⊢ <;> omega
  · rw [show H k + (H l - H k) + 0 = H l by ring]
    refine test_copy ht hlk ⟨Iff.trans ?_ kl.1, Iff.trans ?_ kl.2.1, Iff.trans ?_ kl.2.2⟩ <;>
      kind1_tac

/-- **Swap at a source bridge** (`ae ↦ bd`, `b ≤ p < e`): the maximum of the two bridges. -/
theorem good_OOII_ac (hka : T k = (a, e)) (hbp : b ≤ p) (hpe : p < e) :
    Good p q c T H k (b, d) 0 := by
  have hq0 := hq
  obtain ⟨q1, q2, q3, eab, ebe, eed, ead⟩ := hq0
  have hN := ead.lt hT.tri; simp only at hN
  have hp := hT.hp; have hqq := hT.hq
  have hκ : Sits p c T k (a, e) := Or.inl hka.symm
  obtain ⟨l1, hs1⟩ := hT.sits_of_br ebe (by unfold IsBr; simp only; omega)
  obtain ⟨l2, hs2⟩ := hT.sits_of_br ead (by unfold IsBr; simp only; omega)
  have hl1 : l1 ≠ k := fun e' => by
    rw [e'] at hs1; have := sits_of_ne hk hs1; rw [hka] at this
    simp only [Prod.mk.injEq] at this; omega
  have hl2 : l2 ≠ k := fun e' => by
    rw [e'] at hs2; have := sits_of_ne hk hs2; rw [hka] at this
    simp only [Prod.mk.injEq] at this; omega
  have d1 := hT.deg_of hdeg hκ hs1 (by have h := hT.arrout_ac hk hq hka hs1 (Or.inl rfl); rwa [hka] at h)
  have d2 := hT.deg_of hdeg hκ hs2 (by have h := hT.arrout_ac hk hq hka hs2 (Or.inr rfl); rwa [hka] at h)
  have g1 : gC p (a, e) (b, e) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  have g2 : gC p (a, e) (a, d) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  rw [g1] at d1; rw [g2] at d2
  obtain ⟨l, hsl, hlk, hmax⟩ : ∃ l, (Sits p c T l (b, e) ∨ Sits p c T l (a, d)) ∧ l ≠ k ∧
      H l1 ≤ H l ∧ H l2 ≤ H l := by
    by_cases hm : H l1 ≤ H l2
    · exact ⟨l2, Or.inr hs2, hl2, hm, le_rfl⟩
    · exact ⟨l1, Or.inl hs1, hl1, le_rfl, by omega⟩
  have hlv : H l = H l1 ∨ H l = H l2 := by
    rcases hsl with h | h
    · exact Or.inl (by rw [hT.sits_unique h hs1])
    · exact Or.inr (by rw [hT.sits_unique h hs2])
  have kl : (IsBr p (b, d) ↔ IsBr p (T l)) ∧ (IsOut p (b, d) ↔ IsOut p (T l)) ∧
      (IsIn p (b, d) ↔ IsIn p (T l)) := by
    rcases hsl with h | h
    · have kk := hT.kind_sits h
      exact ⟨Iff.trans (by kind1_tac) kk.1, Iff.trans (by kind1_tac) kk.2.1,
        Iff.trans (by kind1_tac) kk.2.2⟩
    · have kk := hT.kind_sits h
      exact ⟨Iff.trans (by kind1_tac) kk.1, Iff.trans (by kind1_tac) kk.2.1,
        Iff.trans (by kind1_tac) kk.2.2⟩
  refine ⟨H l - H k, by omega, hT.legal_of hκ (fun j h => hT.in_ac hk hq hka h)
    (fun i h => hT.out_ac hk hq hka h) (fun hs i x hx hx' => ?_) (fun hs j x hx hx' => ?_), ?_⟩
  · rcases hx' with rfl | rfl
    · rw [hT.sits_unique hx hs1, g1]; omega
    · rw [hT.sits_unique hx hs2, g2]; omega
  · rcases hx' with rfl | rfl
    · have dj := hT.deg_of hdeg hx hκ (by have h := hT.arrin_ac hk hq hka hx (Or.inl rfl); rwa [hka] at h)
      have := ht.spread l j
      unfold gC IsBr at dj ⊢; simp only at dj ⊢; split_ifs at dj ⊢ <;> omega
    · have dj := hT.deg_of hdeg hx hκ (by have h := hT.arrin_ac hk hq hka hx (Or.inr rfl); rwa [hka] at h)
      have := ht.spread l j
      unfold gC IsBr at dj ⊢; simp only at dj ⊢; split_ifs at dj ⊢ <;> omega
  · rw [show H k + (H l - H k) + 0 = H l by ring]
    exact test_copy ht hlk kl

/-- **Swap at a sink bridge** (`bd ↦ ae`, `b ≤ p < e`): the minimum of the two bridges. -/
theorem good_OOII_bd (hkb : T k = (b, d)) (hbp : b ≤ p) (hpe : p < e) :
    Good p q c T H k (a, e) (-1) := by
  have hq0 := hq
  obtain ⟨q1, q2, q3, eab, ebe, eed, ead⟩ := hq0
  have hN := ead.lt hT.tri; simp only at hN
  have hp := hT.hp; have hqq := hT.hq
  have hκ : Sits p c T k (b, d) := Or.inl hkb.symm
  obtain ⟨l1, hs1⟩ := hT.sits_of_br ebe (by unfold IsBr; simp only; omega)
  obtain ⟨l2, hs2⟩ := hT.sits_of_br ead (by unfold IsBr; simp only; omega)
  have hl1 : l1 ≠ k := fun e' => by
    rw [e'] at hs1; have := sits_of_ne hk hs1; rw [hkb] at this
    simp only [Prod.mk.injEq] at this; omega
  have hl2 : l2 ≠ k := fun e' => by
    rw [e'] at hs2; have := sits_of_ne hk hs2; rw [hkb] at this
    simp only [Prod.mk.injEq] at this; omega
  have d1 := hT.deg_of hdeg hs1 hκ (by have h := hT.arrin_bd hk hq hkb hs1 (Or.inl rfl); rwa [hkb] at h)
  have d2 := hT.deg_of hdeg hs2 hκ (by have h := hT.arrin_bd hk hq hkb hs2 (Or.inr rfl); rwa [hkb] at h)
  have g1 : gC p (b, e) (b, d) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  have g2 : gC p (a, d) (b, d) = 0 := by unfold gC IsBr; simp only; split_ifs <;> omega
  rw [g1] at d1; rw [g2] at d2
  obtain ⟨l, hsl, hlk, hmin⟩ : ∃ l, (Sits p c T l (b, e) ∨ Sits p c T l (a, d)) ∧ l ≠ k ∧
      H l ≤ H l1 ∧ H l ≤ H l2 := by
    by_cases hm : H l1 ≤ H l2
    · exact ⟨l1, Or.inl hs1, hl1, le_rfl, hm⟩
    · exact ⟨l2, Or.inr hs2, hl2, by omega, le_rfl⟩
  have hlv : H l = H l1 ∨ H l = H l2 := by
    rcases hsl with h | h
    · exact Or.inl (by rw [hT.sits_unique h hs1])
    · exact Or.inr (by rw [hT.sits_unique h hs2])
  have kl : (IsBr p (a, e) ↔ IsBr p (T l)) ∧ (IsOut p (a, e) ↔ IsOut p (T l)) ∧
      (IsIn p (a, e) ↔ IsIn p (T l)) := by
    rcases hsl with h | h
    · have kk := hT.kind_sits h
      exact ⟨Iff.trans (by kind1_tac) kk.1, Iff.trans (by kind1_tac) kk.2.1,
        Iff.trans (by kind1_tac) kk.2.2⟩
    · have kk := hT.kind_sits h
      exact ⟨Iff.trans (by kind1_tac) kk.1, Iff.trans (by kind1_tac) kk.2.1,
        Iff.trans (by kind1_tac) kk.2.2⟩
  have lbr : IsBr p (T l) := kl.1.1 (by unfold IsBr; simp only; omega)
  refine ⟨H l - H k + 1, by omega, hT.legal_of hκ (fun j h => hT.in_bd hk hq hkb h)
    (fun i h => hT.out_bd hk hq hkb h) (fun hs i x hx hx' => ?_) (fun hs j x hx hx' => ?_), ?_⟩
  · rcases hx' with rfl | rfl
    · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
      have di := hT.deg_of hdeg hκ hx (by have h := hT.arrout_bd hk hq hkb hx (Or.inl rfl); rwa [hkb] at h)
      have := ht.per_le i l (by rw [← hper.1]; unfold IsBr; simp only; omega) lbr
      unfold gC IsBr at di ⊢; simp only at di ⊢; split_ifs at di ⊢ <;> omega
    · have hper := hT.sits_per hx (by unfold IsBr; simp only; omega)
      have di := hT.deg_of hdeg hκ hx (by have h := hT.arrout_bd hk hq hkb hx (Or.inr rfl); rwa [hkb] at h)
      have := ht.per_le i l (by rw [← hper.1]; unfold IsBr; simp only; omega) lbr
      unfold gC IsBr at di ⊢; simp only at di ⊢; split_ifs at di ⊢ <;> omega
  · rcases hx' with rfl | rfl
    · rw [hT.sits_unique hx hs1, g1]; omega
    · rw [hT.sits_unique hx hs2, g2]; omega
  · rw [show H k + (H l - H k + 1) + -1 = H l by ring]
    exact test_copy ht hlk kl

end Strat

end QuiverMutation.TLP.Annulus

import QuiverMutation.TLPSurf.AnnStrat3

/-!
# Sufficiency: the family of tested states (TLPSURF4, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Sufficiency".

* `AnnTri.flip_good`: every flip away from the cut has a weak gauge certificate and a legal sign
  keeping the test (dispatch over the ten quadrilateral types).
* `dstep_bounds`: a legal sign keeps all degrees in `{0, 1}`.
* `fam_step`: one step of the strategy from any state; `Fam`, `Fam.nxt` (the family of states with
  heights passing the test and degrees in `{0,1}`), `fam_hstep`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {m p q : ℕ}

lemma aflip_update {c k : Fin (m + 1)} (T : Fin (m + 1) → ℕ × ℕ) :
    aflip p q c T k = Function.update T k (aflip p q c T k k) := by
  funext i
  by_cases hi : i = k
  · rw [hi, Function.update_self]
  · rw [Function.update_of_ne hi, aflip_apply_ne T hi]

/-- **Every flip away from the cut has a certificate and a good sign.** -/
theorem AnnTri.flip_good {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
    {k : Fin (m + 1)} (hk : k ≠ c) : ∃ cst : ℤ,
      WCert (annB p q c T) k (gP p T) (gP p (Annulus.aflip p q c T k)) cst ∧
      ∀ H : Fin (m + 1) → ℤ, Test p q T H →
        (∀ i j, 0 < annB p q c T i j → 0 ≤ gP p T i j + H j - H i ∧ gP p T i j + H j - H i ≤ 1) →
        Good p q c T H k (Annulus.aflip p q c T k k) cst := by
  obtain ⟨k', hk'⟩ := exists_pre hk
  obtain ⟨a, b, e, d, hq, hka | hkb⟩ := exists_quad hT.tri k'
  · simp only [Function.comp_apply, hk'] at hka
    have hfl : Annulus.aflip p q c T k = Function.update T k (b, d) := by
      rw [aflip_eq T hk hk', flipD_ac hT.tri hq (by simp only [Function.comp_apply, hk']; exact hka)]
    rw [hfl, Function.update_self]
    refine ⟨_, hT.wcert_ac hk hq hka, fun H ht hdeg => ?_⟩
    have hq' : Quad (p + q + 2) (T ∘ c.succAbove) a b e d := hq
    obtain ⟨q1, q2, q3, -, -, -, ead⟩ := hq
    have hN := ead.lt hT.tri; simp only at hN
    by_cases h1 : d ≤ p
    · rw [if_neg (by omega)]; exact good_OOOO_ac hT hk hq' ht hdeg hka h1
    by_cases h2 : e ≤ p
    · rw [if_neg (by omega)]; exact good_OOOI_ac hT hk hq' ht hdeg hka h2 (by omega)
    by_cases h3 : b ≤ p
    · rw [if_neg (by omega)]; exact good_OOII_ac hT hk hq' ht hdeg hka h3 (by omega)
    by_cases h4 : a ≤ p
    · rw [if_pos (by omega)]; exact good_OIII_ac hT hk hq' ht hdeg hka h4 (by omega)
    · rw [if_neg (by omega)]; exact good_IIII_ac hT hk hq' ht hdeg hka (by omega)
  · simp only [Function.comp_apply, hk'] at hkb
    have hfl : Annulus.aflip p q c T k = Function.update T k (a, e) := by
      rw [aflip_eq T hk hk', flipD_bd hT.tri hq (by simp only [Function.comp_apply, hk']; exact hkb)]
    have h2 := hT.update_quad hk hq (Or.inr ⟨hkb, rfl⟩)
    have hq2 : Quad (p + q + 2) (Function.update T k (a, e) ∘ c.succAbove) a b e d := by
      rw [update_comp_succAbove T c hk']
      exact hq.update (Or.inr (by simp only [Function.comp_apply, hk']; exact hkb)) _
    have hc := h2.wcert_ac hk hq2 (Function.update_self _ _ _)
    have hB := h2.annB_update_ac hk hq2 (Function.update_self _ _ _)
    rw [Function.update_idem, ← hkb, Function.update_eq_self] at hc hB
    have hinv := hc.inv (annB_isSkew p q c _)
    rw [← hB] at hinv
    rw [hfl, Function.update_self]
    refine ⟨_, hinv, fun H ht hdeg => ?_⟩
    have hq' : Quad (p + q + 2) (T ∘ c.succAbove) a b e d := hq
    obtain ⟨q1, q2, q3, -, -, -, ead⟩ := hq
    have hN := ead.lt hT.tri; simp only at hN
    by_cases h1 : d ≤ p
    · rw [if_neg (by omega), show (-1 : ℤ) - 0 = -1 by norm_num]
      exact good_OOOO_bd hT hk hq' ht hdeg hkb h1
    by_cases h2 : e ≤ p
    · rw [if_neg (by omega), show (-1 : ℤ) - 0 = -1 by norm_num]
      exact good_OOOI_bd hT hk hq' ht hdeg hkb h2 (by omega)
    by_cases h3 : b ≤ p
    · rw [if_neg (by omega), show (-1 : ℤ) - 0 = -1 by norm_num]
      exact good_OOII_bd hT hk hq' ht hdeg hkb h3 (by omega)
    by_cases h4 : a ≤ p
    · rw [if_pos (by omega), show (-1 : ℤ) - -1 = 0 by norm_num]
      exact good_OIII_bd hT hk hq' ht hdeg hkb h4 (by omega)
    · rw [if_neg (by omega), show (-1 : ℤ) - 0 = -1 by norm_num]
      exact good_IIII_bd hT hk hq' ht hdeg hkb (by omega)

/-- **A legal sign keeps the degrees in `{0, 1}`.** -/
lemma dstep_bounds {n : ℕ} {B : Mat n} (hB : IsSkew B) {D : Fin n → Fin n → ℤ} {k : Fin n} {s : ℤ}
    (hs : s = 0 ∨ s = 1) (hleg : Legal B D k s) (hdeg : ∀ i j, 0 < B i j → 0 ≤ D i j ∧ D i j ≤ 1)
    {i j : Fin n} (hij : 0 < mutate k B i j) :
    0 ≤ dstep B k D s i j ∧ dstep B k D s i j ≤ 1 := by
  unfold dstep
  by_cases hi : i = k
  · subst hi
    rw [if_pos rfl]
    rw [mutate_apply_k_left] at hij
    have hji : 0 < B j i := by have := hB i j; linarith
    have := hdeg j i hji
    rcases hs with rfl | rfl
    · omega
    · have := hleg.2 rfl j hji; omega
  · rw [if_neg hi]
    by_cases hj : j = k
    · subst hj
      rw [if_pos rfl]
      rw [mutate_apply_k_right] at hij
      have hji : 0 < B j i := by have := hB i j; linarith
      have := hdeg j i hji
      rcases hs with rfl | rfl
      · have := hleg.1 rfl i hji; omega
      · omega
    · rw [if_neg hj]
      by_cases h0 : 0 < B i j
      · rw [if_pos h0]; exact hdeg i j h0
      · rw [if_neg h0]
        obtain ⟨p1, p2⟩ := pos_of_mutate' hi hj hij h0
        have := hdeg i k p1; have := hdeg k j p2
        rcases hs with rfl | rfl
        · have := hleg.1 rfl j p2; omega
        · have := hleg.2 rfl i p1; omega

namespace ASt

/-- The degrees of a state with heights `H`. -/
noncomputable def D (x : ASt p q m) (H : Fin (m + 1) → ℤ) (i j : Fin (m + 1)) : ℤ :=
  gP p x.T i j + H j - H i

/-- **One step of the strategy.** -/
theorem fam_step (x : ASt p q m) (H : Fin (m + 1) → ℤ) (ht : Test p q x.T H)
    (hdeg : ∀ i j, 0 < x.B i j → 0 ≤ x.D H i j ∧ x.D H i j ≤ 1) (k : Fin (m + 1)) :
    ∃ H' : Fin (m + 1) → ℤ, ∃ s : ℤ, (s = 0 ∨ s = 1) ∧ Test p q (x.step k).T H' ∧
      ∀ i j, 0 < (x.step k).B i j → 0 ≤ (x.step k).D H' i j ∧ (x.step k).D H' i j ≤ 1 ∧
        dstep x.B k (x.D H) s i j = (x.step k).D H' i j := by
  set y := x.base k with hy
  have hk : k ≠ y.c := Ne.symm (x.base_c k)
  obtain ⟨cst, W, G⟩ := y.h.flip_good hk
  have hty : Test p q y.T H := test_congr (x.base_kind k) ht
  have hBy : y.B = x.B := x.base_B k
  have hdy : ∀ i j, 0 < annB p q y.c y.T i j →
      0 ≤ gP p y.T i j + H j - H i ∧ gP p y.T i j + H j - H i ≤ 1 := by
    intro i j hij
    have hij' : 0 < x.B i j := by rw [← hBy]; exact hij
    rw [x.base_gP k (ne_of_gt hij')]; exact hdeg i j hij'
  obtain ⟨s, hs, hleg, htest⟩ := G H hty hdy
  refine ⟨Function.update H k (H k + s + cst), s, hs, ?_, fun i j hij => ?_⟩
  · have e : (x.step k).T = Function.update y.T k (Annulus.aflip p q y.c y.T k k) :=
      aflip_update y.T
    rw [e]; exact htest
  · have hij' : 0 < mutate k x.B i j := by rw [← x.step_B]; exact hij
    have hB := x.B_isSkew
    have e1 : dstep x.B k (x.D H) s i j = dstep y.B k (fun i j => gP p y.T i j + H j - H i) s i j := by
      rw [hBy]
      exact dstep_congr hB (fun i j h => by unfold D; rw [x.base_gP k (ne_of_gt h)]) s hij'
    have hij'' : 0 < mutate k y.B i j := by rw [hBy]; exact hij'
    have e2 := dstep_of_wcert (y.B_isSkew) W H s i j hij''
    have hb := dstep_bounds (y.B_isSkew) hs hleg hdy hij''
    have e3 : (x.step k).D (Function.update H k (H k + s + cst)) i j =
        gP p (Annulus.aflip p q y.c y.T k) i j + Function.update H k (H k + s + cst) j -
          Function.update H k (H k + s + cst) i := rfl
    rw [e3, ← e2, e1]
    exact ⟨hb.1, hb.2, rfl⟩

end ASt

/-- **The family of tested states.** -/
def Fam (p q m : ℕ) : Type :=
  {z : ASt p q m × (Fin (m + 1) → ℤ) // Test p q z.1.T z.2 ∧
    ∀ i j, 0 < z.1.B i j → 0 ≤ z.1.D z.2 i j ∧ z.1.D z.2 i j ≤ 1}

namespace Fam

/-- The next member of the family. -/
noncomputable def nxt (z : Fam p q m) (k : Fin (m + 1)) : Fam p q m :=
  ⟨(z.1.1.step k, (ASt.fam_step z.1.1 z.1.2 z.2.1 z.2.2 k).choose),
    (ASt.fam_step z.1.1 z.1.2 z.2.1 z.2.2 k).choose_spec.choose_spec.2.1,
    fun i j hij => ⟨((ASt.fam_step z.1.1 z.1.2 z.2.1 z.2.2 k).choose_spec.choose_spec.2.2 i j
      hij).1, ((ASt.fam_step z.1.1 z.1.2 z.2.1 z.2.2 k).choose_spec.choose_spec.2.2 i j hij).2.1⟩⟩

lemma nxt_state (z : Fam p q m) (k : Fin (m + 1)) : (z.nxt k).1.1 = z.1.1.step k := rfl

lemma hmut (z : Fam p q m) (k : Fin (m + 1)) : (z.nxt k).1.1.B = mutate k z.1.1.B :=
  z.1.1.step_B k

lemma hstep (z : Fam p q m) (k : Fin (m + 1)) : ∃ s : ℤ, (s = 0 ∨ s = 1) ∧
    ∀ i j, 0 < (z.nxt k).1.1.B i j → 0 ≤ (z.nxt k).1.1.D (z.nxt k).1.2 i j ∧
      dstep z.1.1.B k (z.1.1.D z.1.2) s i j = (z.nxt k).1.1.D (z.nxt k).1.2 i j := by
  obtain ⟨s, hs, -, h⟩ := (ASt.fam_step z.1.1 z.1.2 z.2.1 z.2.2 k).choose_spec
  exact ⟨s, hs, fun i j hij => ⟨(h i j hij).1, (h i j hij).2.2⟩⟩

end Fam

end QuiverMutation.TLP.Annulus

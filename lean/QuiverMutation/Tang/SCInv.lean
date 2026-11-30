import QuiverMutation.Tang.FrameP

/-!
# The principal pairing matrix is invertible for even `m` (self-cancelling stage 1, milestone SC1)

`docs/size-reduction/SELF-CANCEL.md`, claim 3 and the Lean plan. The backward extraction of Prop 5.1 needs
equal mates; with only two global markers they come from the kernel equations of the main component,
`(B0 v)_{(s,ε)} = sgn ε · (E z)_s` with `z_s = v_{s0} − v_{s1}`, provided `E z = 0 → z = 0`.

**No new construction of `E` is needed.** If `m` is even, every even `E` with `Dof E = D` for a `D` satisfying
`DHyp v D` (`Tang/FrameG.lean`) has `det (E / 2)` odd: in every off-diagonal `2 × 2` block of `E / 2`, the two
entries of each row and of each column have different parities (their doubles differ by `± A_ij ≡ 2 mod 4`),
so the block is a permutation matrix mod `2`, and the diagonal blocks vanish. Over `F₂` the kernel is then
trivial (`zmod2_mulVec_inj`: summing the two rows of a block gives `Σ_{j ≠ i} u_j = 0` for the block sums
`u_j`, so all `u_j` agree, and `m − 1` odd forces them to vanish; the same argument once more on the now
mate-constant vector).

* `zmod2_mulVec_inj`, `mulVec_inj_of_parity`;
* `mulVec_inj_of_dhyp`: from `DHyp v D`, `Dof E = D`, `E` even and skew, `FrameHyp`, `Even m`;
* **`EmatP_mulVec_inj`**: `EmatP v *ᵥ z = 0 → z = 0` for even `m` (per-pair offsets, `Tang/FrameP.lean`);
  also `Emat_mulVec_inj` for the committed `Emat`.
-/

namespace Tang

open QuiverMutation Matrix

variable {m : ℕ}

/-- Sums over `Fin m × Bool` as sums of the two members of each block. -/
lemma sum_finBool {M : Type*} [AddCommMonoid M] (f : Fin m × Bool → M) :
    ∑ t, f t = ∑ j, (f (j, false) + f (j, true)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool, add_comm]

lemma natCast_even_zmod2 (hm : Even m) : (m : ZMod 2) = 0 := by
  obtain ⟨r, rfl⟩ := hm
  rw [Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]

lemma sum_ite_ne_zmod2 (u : Fin m → ZMod 2) (i : Fin m) :
    ∑ j, (if j = i then 0 else u j) = ∑ j, u j - u i := by
  calc ∑ j, (if j = i then 0 else u j) = ∑ j, (u j - if j = i then u j else 0) :=
        Finset.sum_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]
    _ = ∑ j, u j - u i := by rw [Finset.sum_sub_distrib]; simp

/-- **Mod-2 injectivity.** A matrix over `F₂` on `Fin m × Bool` with vanishing diagonal blocks and
permutation-matrix off-diagonal blocks (each row and column of a block sums to `1`) is injective when `m` is
even. -/
theorem zmod2_mulVec_inj (hm : Even m) (G : Matrix (Fin m × Bool) (Fin m × Bool) (ZMod 2))
    (hdiag : ∀ i b b', G (i, b) (i, b') = 0)
    (hrow : ∀ s j, s.1 ≠ j → G s (j, false) + G s (j, true) = 1)
    (hcol : ∀ i t, i ≠ t.1 → G (i, false) t + G (i, true) t = 1)
    (w : Fin m × Bool → ZMod 2) (hw : G *ᵥ w = 0) : w = 0 := by
  have hm2 := natCast_even_zmod2 hm
  have hrowsum : ∀ s, ∑ t, G s t * w t = 0 := fun s => by
    have := congrFun hw s; simpa [mulVec, dotProduct] using this
  -- step 1: the block sums vanish
  set u : Fin m → ZMod 2 := fun j => w (j, false) + w (j, true) with hu
  have hsum1 : ∀ i, ∑ j, (if j = i then 0 else u j) = 0 := by
    intro i
    have e : ∀ t, (G (i, false) t + G (i, true) t) * w t =
        if t.1 = i then 0 else w t := by
      intro t
      by_cases h : t.1 = i
      · rw [if_pos h, ← h, hdiag, hdiag, add_zero, zero_mul]
      · rw [if_neg h, hcol i t (Ne.symm h), one_mul]
    have h0 : ∑ t, (G (i, false) t + G (i, true) t) * w t = 0 := by
      simp only [add_mul, Finset.sum_add_distrib, hrowsum, add_zero]
    rw [Finset.sum_congr rfl fun t _ => e t, sum_finBool] at h0
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h0
    by_cases h : j = i <;> simp [h, hu]
  have hui : ∀ i, u i = ∑ j, u j := by
    intro i
    have := hsum1 i
    rw [sum_ite_ne_zmod2] at this
    exact (sub_eq_zero.1 this).symm
  have hS : ∑ j, u j = 0 := by
    have : ∑ j, u j = ∑ _j : Fin m, ∑ j, u j := Finset.sum_congr rfl fun i _ => hui i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm2, zero_mul] at this
    exact this
  have hu0 : ∀ i, w (i, true) = w (i, false) := by
    intro i
    have h := hui i
    rw [hS] at h
    have : w (i, true) = -w (i, false) := eq_neg_of_add_eq_zero_right h
    rw [this, ZMod.neg_eq_self_mod_two]
  -- step 2: the vector is mate-constant, and the same argument applies
  set y : Fin m → ZMod 2 := fun j => w (j, false) with hy
  have hsum2 : ∀ i, ∑ j, (if j = i then 0 else y j) = 0 := by
    intro i
    have h0 := hrowsum (i, false)
    rw [sum_finBool] at h0
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h0
    rw [hu0 j, ← add_mul]
    by_cases h : j = i
    · rw [if_pos h, h, hdiag, hdiag, add_zero, zero_mul]
    · rw [if_neg h, hrow (i, false) j (Ne.symm h), one_mul]
  have hyi : ∀ i, y i = ∑ j, y j := by
    intro i
    have := hsum2 i
    rw [sum_ite_ne_zmod2] at this
    exact (sub_eq_zero.1 this).symm
  have hY : ∑ j, y j = 0 := by
    have : ∑ j, y j = ∑ _j : Fin m, ∑ j, y j := Finset.sum_congr rfl fun i _ => hyi i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm2, zero_mul] at this
    exact this
  funext t
  obtain ⟨i, b⟩ := t
  have h1 : w (i, false) = 0 := by have := hyi i; rw [hY] at this; exact this
  cases b
  · exact h1
  · rw [hu0 i, h1]; rfl

/-- **Injectivity from parities.** An even integer matrix on `Fin m × Bool` with vanishing diagonal blocks
whose halves have the parity pattern of `zmod2_mulVec_inj` is injective (`m` even). -/
theorem mulVec_inj_of_parity (hm : Even m) (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ)
    (hEe : ∀ s t, Even (E s t)) (hdiag : ∀ i b b', E (i, b) (i, b') = 0)
    (hrow : ∀ s j, s.1 ≠ j → (E s (j, false) / 2 + E s (j, true) / 2) % 2 = 1)
    (hcol : ∀ i t, i ≠ t.1 → (E (i, false) t / 2 + E (i, true) t / 2) % 2 = 1)
    (z : Fin m × Bool → ℤ) (hz : E *ᵥ z = 0) : z = 0 := by
  set G : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := fun s t => E s t / 2 with hG
  have hEG : ∀ s t, E s t = 2 * G s t := fun s t => by
    obtain ⟨r, hr⟩ := hEe s t
    simp only [hG, hr]; omega
  have hGz : G *ᵥ z = 0 := by
    funext s
    have h := congrFun hz s
    simp only [mulVec, dotProduct, Pi.zero_apply] at h ⊢
    have : ∑ t, E s t * z t = 2 * ∑ t, G s t * z t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by rw [hEG]; ring
    omega
  set f := Int.castRingHom (ZMod 2)
  have cast1 : ∀ a : ℤ, a % 2 = 1 → f a = 1 := by
    intro a ha
    have := ZMod.intCast_mod a 2
    simp only [Nat.cast_ofNat] at this
    rw [show f a = (a : ZMod 2) from rfl, ← this, ha]; rfl
  have hdet : G.det ≠ 0 := by
    intro h0
    have h1 : (f.mapMatrix G).det = 0 := by rw [← RingHom.map_det, h0, map_zero]
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    refine hw0 (zmod2_mulVec_inj hm (f.mapMatrix G) ?_ ?_ ?_ w hw)
    · intro i b b'
      simp [RingHom.mapMatrix_apply, hG, hdiag]
    · intro s j hsj
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ← map_add]
      exact cast1 _ (hrow s j hsj)
    · intro i t hit
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, ← map_add]
      exact cast1 _ (hcol i t hit)
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet hGz

section DHyp

variable {v : Fin m → V4 → ℤ} {D : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}

/-- Two even integers whose absolute values differ by `± A` with `A ≡ 2 mod 4` have halves of different
parity. -/
lemma halves_odd {a b A : ℤ} (ha : Even a) (hb : Even b) (hA : A % 4 = 2)
    (h : |a| - |b| = A ∨ |a| - |b| = -A) : (a / 2 + b / 2) % 2 = 1 := by
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  have e1 : (r + r) / 2 = r := by omega
  have e2 : (q + q) / 2 = q := by omega
  rw [e1, e2]
  rcases abs_cases (r + r) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (q + q) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rw [h1, h2] at h <;> omega

/-- **Injectivity of `E` from `DHyp`** (for even `m`). -/
theorem mulVec_inj_of_dhyp (hv : FrameHyp m v) (hm : Even m) (hD : DHyp v D)
    {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ} (hED : Dof E = D) (hEe : ∀ s t, Even (E s t))
    (hEs : ∀ s t, E t s = -E s t) (z : Fin m × Bool → ℤ) (hz : E *ᵥ z = 0) : z = 0 := by
  have hoff : ∀ s t, s ≠ t → D s t = -|E s t| := by
    intro s t hst; rw [← hED, Dof_of_ne E hst]
  have hA : ∀ i j, Amat v i j % 4 = 2 := hv.mod4
  have hAneg : ∀ i j, (-Amat v i j) % 4 = 2 := by intro i j; have := hA i j; omega
  refine mulVec_inj_of_parity hm E hEe ?_ ?_ ?_ z hz
  · intro i b b'
    by_cases hb : b = b'
    · subst hb; have := hEs (i, b) (i, b); omega
    · have hne : (i, b) ≠ (i, b') := by simp [hb]
      have h0 : D (i, b) (i, b') = 0 := by
        cases b <;> cases b'
        · exact absurd rfl hb
        · exact hD.mate i
        · rw [hD.symm]; exact hD.mate i
        · exact absurd rfl hb
      rw [hoff _ _ hne] at h0
      exact abs_eq_zero.1 (by linarith)
  · intro s j hsj
    have hf : s ≠ (j, false) := fun e => hsj (by rw [e])
    have ht : s ≠ (j, true) := fun e => hsj (by rw [e])
    have hdiff := hD.diff j s
    rw [hD.symm (j, false) s, hD.symm (j, true) s, hoff _ _ hf, hoff _ _ ht] at hdiff
    apply halves_odd (hEe _ _) (hEe _ _) (hA j s.1)
    cases hs2 : s.2
    · right; rw [hs2, sgn_false] at hdiff; linarith
    · left; rw [hs2, sgn_true] at hdiff; linarith
  · intro i t hit
    have hf : (i, false) ≠ t := fun e => hit (by rw [← e])
    have ht : (i, true) ≠ t := fun e => hit (by rw [← e])
    have hdiff := hD.diff i t
    rw [hoff _ _ hf, hoff _ _ ht] at hdiff
    apply halves_odd (hEe _ _) (hEe _ _) (hA i t.1)
    cases ht2 : t.2
    · right; rw [ht2, sgn_false] at hdiff; linarith
    · left; rw [ht2, sgn_true] at hdiff; linarith

end DHyp

/-- **The per-pair-offset pairing matrix is invertible** for even `m`. -/
theorem EmatP_mulVec_inj {v : Fin m → V4 → ℤ} (hv : FrameHyp m v) (hm : Even m)
    (z : Fin m × Bool → ℤ) (hz : EmatP v *ᵥ z = 0) : z = 0 :=
  mulVec_inj_of_dhyp hv hm (dhyp_DmatP v hv) (DmatP_eq_Dof v hv).symm (ehyp_EmatP v hv).even
    (ehyp_EmatP v hv).skew z hz

/-- The same for the committed `Emat` (global offset). -/
theorem Emat_mulVec_inj {v : Fin m → V4 → ℤ} (hv : FrameHyp m v) (hm : Even m)
    (z : Fin m × Bool → ℤ) (hz : Emat v *ᵥ z = 0) : z = 0 :=
  mulVec_inj_of_dhyp hv hm (dhyp_Dmat v hv) (Dmat_eq_Dof v hv).symm (ehyp_Emat v hv).even
    (ehyp_Emat v hv).skew z hz

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsSC.lean`, 2026-11-30): the main theorems of this file depend on
[propext, Classical.choice, Quot.sound].
-/

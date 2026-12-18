import QuiverMutation.Paper.Spectral.Walls

/-!
# Paper §3: the unnumbered claims of the running text

* `text_3_eigenlines` (§3.1, after Prop 3.1): `η` and `ξ` span the eigenlines of `Φ` for `ρ⁻¹`
  and `ρ`.
* `text_3_reflect` (§3.2, the reflection at a sink): the matrix of `χ_E` on the reflected basis is
  the Euler matrix of the quiver with the arrows at `i` reversed (so `i` becomes a source);
  reflecting twice at `i` is the identity (reflection at a source is the inverse operation); in a
  simple basis every real root is positive or negative; and the positive roots of two neighbouring
  simple bases differ exactly in `f_i` / `-f_i`.
-/

namespace QuiverMutation.Paper

open Matrix

variable {n : ℕ} {Q : Mat n}

/-- **Paper §3.1, after Proposition 3.1**: `η` spans the eigenline of `Φ` for `ρ⁻¹` and `ξ` the
eigenline for `ρ`. -/
theorem text_3_eigenlines (hS : Standing Q) {ρ : ℝ} {η ξ : Fin n → ℝ} (hP : PerronData Q ρ η ξ) :
    (∀ x : Fin n → ℝ, toReal (coxeter Q) *ᵥ x = ρ • x → ∃ c : ℝ, x = c • ξ) ∧
    (∀ x : Fin n → ℝ, toReal (coxeter Q) *ᵥ x = ρ⁻¹ • x → ∃ c : ℝ, x = c • η) := by
  set sd := hP.toSD hS
  have hn := pos_of_spectralData sd
  have hρ0 : ρ ≠ 0 := by linarith [hP.one_lt hS]
  constructor
  · intro x hx
    have hs : (toReal (coxeter Q)).charpoly.rootMultiplicity ρ = 1 := by
      rw [charpoly_toReal_coxeter]; exact sd.simple
    exact eq_smul_of_eigvec hs sd.yp_eig (vec_ne_zero_of_pos hn sd.yp_pos) hx
  · intro x hx
    set Ψ := coxPow (companion_isUnitri Q) (-1)
    have hΨΦ : Ψ * coxeter Q = 1 := mul_eq_one_comm.1 (coxeter_mul_psiM hS.skew hS.up)
    have hinv : ∀ y : Fin n → ℝ, toReal (coxeter Q) *ᵥ y = ρ⁻¹ • y → toReal Ψ *ᵥ y = ρ • y := by
      intro y hy
      have := congrArg (toReal Ψ *ᵥ ·) hy
      simp only [mulVec_mulVec, ← toReal_mul, hΨΦ, toReal_one, one_mulVec, mulVec_smul] at this
      calc toReal Ψ *ᵥ y = ρ • (ρ⁻¹ • toReal Ψ *ᵥ y) := by
            rw [smul_smul, mul_inv_cancel₀ hρ0, one_smul]
        _ = ρ • y := by rw [← this]
    have hs : (toReal Ψ).charpoly.rootMultiplicity ρ = 1 := by
      rw [show (toReal Ψ).charpoly = coxPoly ℝ Q by
        rw [show toReal Ψ = Ψ.map (Int.castRingHom ℝ) from rfl,
          charpoly_map, charpoly_coxInv hS.skew hS.up]; rfl]
      exact sd.simple
    exact eq_smul_of_eigvec hs (hinv _ sd.ym_eig) (vec_ne_zero_of_pos hn sd.ym_pos) (hinv x hx)

/-- The `f`-coordinates of `v` are nonnegative. -/
def PosIn (f : Fin n → Vec n) (v : Vec n) : Prop := ∃ c : Vec n, Nonneg c ∧ v = ∑ b, c b • f b

lemma posIn_fb {w N : Mat n} (hNw : N * w = 1) (hwN : w * N = 1) (v : Vec n) :
    PosIn (fb w) v ↔ Nonneg (N *ᵥ v) := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    have : ∑ b, c b • fb w b = w *ᵥ c := by rw [mulVec_eq_sum_simple w c]; rfl
    rw [this, mulVec_mulVec, hNw, one_mulVec]; exact hc
  · intro h
    refine ⟨N *ᵥ v, h, ?_⟩
    have : ∑ b, (N *ᵥ v) b • fb w b = w *ᵥ (N *ᵥ v) := by rw [mulVec_eq_sum_simple w]; rfl
    rw [this, mulVec_mulVec, hwN, one_mulVec]

/-- **Paper §3.2, the reflection at a sink.** Let `f` be a simple basis and `f' = s_{f_i}(f)`.
1. If `i` is a sink of `f`, the matrix of `χ_E` on `f'` is that of the quiver with the arrows at `i`
   reversed: entries away from `i` are unchanged, `χ_E(f'_i, f'_b) = χ_E(f_b, f_i)`,
   `χ_E(f'_b, f'_i) = χ_E(f_i, f_b)`, `χ_E(f'_i, f'_i) = 1`; so `i` is a source of `f'`.
2. Reflecting twice at `i` gives back `f` (reflection at a source is the inverse operation).
3. Every real root is a nonnegative or a nonpositive integer combination of `f`.
4. If `i` is a sink or a source of `f`, the positive roots for `f` and for `f'` differ exactly in one
   root: a real root is positive for `f` and not for `f'` iff it is `f_i`, and positive for `f'` and
   not for `f` iff it is `-f_i`. -/
theorem text_3_reflect (hskew : IsSkew Q) (hup : UpperLabelled Q) {f : Fin n → Vec n}
    (hf : IsSimpleBasis Q f) (i : Fin n) :
    (IsSinkB Q f i →
      (∀ a b, a ≠ i → b ≠ i →
        bil (companion Q) (reflB Q f i a) (reflB Q f i b) = bil (companion Q) (f a) (f b)) ∧
      (∀ b, b ≠ i → bil (companion Q) (reflB Q f i i) (reflB Q f i b) = bil (companion Q) (f b) (f i) ∧
        bil (companion Q) (reflB Q f i b) (reflB Q f i i) = bil (companion Q) (f i) (f b)) ∧
      bil (companion Q) (reflB Q f i i) (reflB Q f i i) = 1 ∧ IsSourceB Q (reflB Q f i) i) ∧
    reflB Q (reflB Q f i) i = f ∧
    (∀ v, IsRealRoot (cartan Q) v → ∃ c : Vec n, v = ∑ b, c b • f b ∧ (Nonneg c ∨ Nonpos c)) ∧
    (IsSinkB Q f i ∨ IsSourceB Q f i → ∀ v, IsRealRoot (cartan Q) v →
      ((PosIn f v ∧ ¬ PosIn (reflB Q f i) v) ↔ v = f i) ∧
      ((PosIn (reflB Q f i) v ∧ ¬ PosIn f v) ↔ v = -f i)) := by
  obtain ⟨k, w, -, hw, rfl⟩ := simpleBasis_section hskew hup hf
  have hSc := isCartanLike_cartan hskew
  have hW := hw.1
  obtain ⟨N, hN, hNw, hwN⟩ := hW.exists_inv hSc
  have hii : bil (companion Q) (fb w i) (fb w i) = 1 := by
    rw [simpleBasis_gram hw]; simp [secE]
  have hcart : ∀ x y, bil (cartan Q) x y = bil (companion Q) x y + bil (companion Q) y x := by
    intro x y
    rw [cartan_eq_companion_add hskew hup]
    simp only [bil, add_mulVec, dotProduct_add]
    congr 1
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have hrefl : ∀ j, reflB Q (fb w) i j =
      fb w j - (bil (companion Q) (fb w i) (fb w j) + bil (companion Q) (fb w j) (fb w i)) • fb w i := by
    intro j; rw [reflB, reflMat_mulVec, hcart]
  have hrefl_i : reflB Q (fb w) i i = -fb w i := by
    rw [hrefl, hii]; ext; simp; ring
  refine ⟨fun hsink => ?_, ?_, fun v hv => ?_, fun hss v hv => ?_⟩
  · have hs : ∀ b, b ≠ i → bil (companion Q) (fb w i) (fb w b) = 0 := hsink
    refine ⟨fun a b ha hb => ?_, fun b hb => ⟨?_, ?_⟩, ?_, fun b hb => ?_⟩
    · rw [hrefl, hrefl, hs a ha, hs b hb]
      simp only [zero_add, bil_sub_l, bil_sub_r, bil_smul_l, bil_smul_r, hii, hs b hb]
      ring
    · rw [hrefl_i, hrefl, hs b hb, zero_add, bil_neg_l, bil_sub_r, bil_smul_r, hii, hs b hb]; ring
    · rw [hrefl_i, hrefl, hs b hb, zero_add, bil_neg_r, bil_sub_l, bil_smul_l, hii]; ring
    · rw [hrefl_i, bil_neg_l, bil_neg_r, hii, neg_neg]
    · rw [hrefl_i, hrefl, hs b hb, zero_add, bil_neg_r, bil_sub_l, bil_smul_l, hii]; ring
  · funext j
    simp only [reflB]
    rw [show reflMat (cartan Q) (fb w i) *ᵥ fb w i = -fb w i from by
      have := hrefl_i; simp only [reflB] at this; exact this]
    have hneg : reflMat (cartan Q) (-fb w i) = reflMat (cartan Q) (fb w i) := by
      ext a b; simp [reflMat, vecMulVec, neg_vecMul]
    have hbs : bil (cartan Q) (fb w i) (fb w i) = 2 := by rw [hcart, hii]; rfl
    rw [hneg, mulVec_mulVec, reflMat_mul_self hbs, one_mulVec]
  · set x := N *ᵥ v
    have hx : IsRealRoot (cartan Q) x := hN.isRealRoot hv
    refine ⟨x, ?_, (realRoot_nonneg_xor hskew hx).1⟩
    rw [show ∑ b, x b • fb w b = w *ᵥ x by rw [mulVec_eq_sum_simple w x]; rfl, mulVec_mulVec, hwN,
      one_mulVec]
  · -- coordinates for `f' = (w s_i) e`
    rw [reflB_fb hskew hW i]
    set s := reflMat (cartan Q) (simple i)
    have hss : s * s = 1 := reflMat_mul_self (bil_simple_simple hSc i)
    have h1 : (s * N) * (w * s) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc N, hNw, Matrix.one_mul, hss]
    have h2 : (w * s) * (s * N) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc s, hss, Matrix.one_mul, hwN]
    rw [posIn_fb hNw hwN, posIn_fb h1 h2, ← mulVec_mulVec]
    set x := N *ᵥ v
    have hx : IsRealRoot (cartan Q) x := hN.isRealRoot hv
    have hvx : v = w *ᵥ x := by simp only [x, mulVec_mulVec, hwN, one_mulVec]
    have hsi : s *ᵥ simple i = -simple i := by
      rw [reflMat_mulVec, bil_simple_simple hSc]; ext; simp; ring
    have hnotneg : ¬ Nonneg (-simple i : Vec n) := fun h => by
      have := h i; simp [simple] at this
    have hnotneg' : ¬ Nonneg (s *ᵥ simple i) := by rw [hsi]; exact hnotneg
    have hsx : IsRealRoot (cartan Q) (s *ᵥ x) := hx.reflect i
    constructor
    · constructor
      · rintro ⟨hp, hnp⟩
        by_contra hne
        apply hnp
        exact reflSimple_nonneg_of_ne hskew hx hp (fun h => hne (by rw [hvx, h]; rfl))
      · intro hv'
        have hxe : x = simple i := by rw [show x = N *ᵥ v from rfl, hv', fb, mulVec_mulVec, hNw,
          one_mulVec]
        refine ⟨by rw [hxe]; intro j; simp [simple, Pi.single_apply]; split_ifs <;> norm_num, ?_⟩
        rw [hxe]; exact hnotneg'
    · constructor
      · rintro ⟨hp, hnp⟩
        by_contra hne
        apply hnp
        have hsne : s *ᵥ x ≠ simple i := by
          intro h
          apply hne
          have : x = s *ᵥ (s *ᵥ x) := by rw [mulVec_mulVec, hss, one_mulVec]
          rw [hvx, this, h, hsi, mulVec_neg]; rfl
        have := reflSimple_nonneg_of_ne hskew hsx hp hsne
        rwa [mulVec_mulVec, hss, one_mulVec] at this
      · intro hv'
        have hxe : x = -simple i := by
          rw [show x = N *ᵥ v from rfl, hv', fb, mulVec_neg, mulVec_mulVec, hNw, one_mulVec]
        refine ⟨?_, ?_⟩
        · rw [hxe, mulVec_neg, hsi, neg_neg]; intro j; simp [simple, Pi.single_apply]
          split_ifs <;> norm_num
        · rw [hxe]; exact hnotneg

end QuiverMutation.Paper

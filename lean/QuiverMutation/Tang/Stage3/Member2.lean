import QuiverMutation.Tang.MembershipJ
import QuiverMutation.Tang.Stage3.Frame2

/-!
# Stage 3: eq. (membership) with two data rows

`docs/size-reduction/SELF-CANCEL.md`, stage 3, item (a). For a representation `ρ` with a letter `q₀ ↦ [[1,0],[4,1]]`
and a word `w` of zero `q₀`-exponent:

  `w ∈ N ⟺` some product `M` of the reflections in the normals of `[] :: TL` agrees with `Λ(ρ w, 1)` on
  `L₀ = span(e₀₀, e₁₀)`.

* (⟹) is the four-row statement `mem_NJ_iff_refl`.
* (⟸) Write `M = Λ̂(m)` or `M = Λ̂(m) · S` with `m ∈ M` (`prod_mem_OmegaJ`).
  - The second case is impossible, since the rows of `adj(b)` would be dependent (`lam_agree_B`).
  - In the first case, agreement on `L₀` forces `a = ρ w` and `b = [[1,0],[c,1]]` with `4 ∣ c` (`lam_agree_A`, level
    4). So `ρ m₂ = ρ(q₀^{c/4})`, hence `m₂ = q₀^{c/4}` by faithfulness. Then the `q₀`-exponent (zero on `M` and on
    `w`) gives `c = 0`.

No free-group centralizer lemma is needed.
-/

namespace Tang

open Matrix

variable {A : Type}

/-- `(Λ(a, b) X_c)_{(i,j)} = a_{ic} · adj(b)_{0j}`. -/
lemma lam_Xd (a b : Matrix (Fin 2) (Fin 2) ℤ) (c i j : Fin 2) :
    (Lam a b *ᵥ Xd c) (i, j) = a i c * adj2 b 0 j := by
  simp [Xd, Lam]

lemma det_col_ne {a : Matrix (Fin 2) (Fin 2) ℤ} (ha : a.det = 1) (c : Fin 2) : ∃ i, a i c ≠ 0 := by
  rw [det_fin_two] at ha
  by_contra h
  push Not at h
  fin_cases c
  · have h0 := h 0; have h1 := h 1
    simp only [Fin.zero_eta, Fin.isValue] at h0 h1
    rw [h0, h1] at ha; simp at ha
  · have h0 := h 0; have h1 := h 1
    simp only [Fin.mk_one, Fin.isValue] at h0 h1
    rw [h0, h1] at ha; simp at ha

/-- Agreement of `Λ(a, b)` with `X ↦ W X` on `L₀` (level 4). -/
lemma lam_agree_A {W a b : Matrix (Fin 2) (Fin 2) ℤ} (ha : a.det = 1) (hb : b.det = 1)
    (hb4 : ((b 1 1 : ℤ) : ZMod 4) = 1) (h : ∀ c, Lam a b *ᵥ Xd c = Lam W 1 *ᵥ Xd c) :
    a = W ∧ b 0 0 = 1 ∧ b 0 1 = 0 ∧ b 1 1 = 1 := by
  have e : ∀ c i j, a i c * adj2 b 0 j = W i c * adj2 1 0 j := fun c i j => by
    rw [← lam_Xd, ← lam_Xd, h c]
  have hb01 : b 0 1 = 0 := by
    obtain ⟨i, hi⟩ := det_col_ne ha 0
    have := e 0 i 1
    simp [adj2] at this
    rcases this with h1 | h1
    · exact absurd h1 hi
    · exact h1
  have hdet : b 0 0 * b 1 1 = 1 := by
    rw [det_fin_two, hb01] at hb; linarith
  have hb11 : b 1 1 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact h2
    · rw [h2] at hb4; exact absurd hb4 (by decide)
  have hb00 : b 0 0 = 1 := by rw [hb11, mul_one] at hdet; exact hdet
  refine ⟨?_, hb00, hb01, hb11⟩
  ext i c
  have := e c i 0
  simpa [adj2, hb11] using this

/-- `Λ(a, b) · S` never agrees with `X ↦ W X` on `L₀`. -/
lemma lam_agree_B {W a b : Matrix (Fin 2) (Fin 2) ℤ} (ha : a.det = 1) (hb : b.det = 1)
    (h : ∀ c, (Lam a b * Smat) *ᵥ Xd c = Lam W 1 *ᵥ Xd c) : False := by
  have e : ∀ c i j, ((Lam a b * Smat) *ᵥ Xd c) (i, j) = W i c * adj2 1 0 j := fun c i j => by
    rw [h c, lam_Xd]
  obtain ⟨i, hi⟩ := det_col_ne ha 1
  have e0 := e 0 i 1
  have e1 := e 1 i 1
  simp [Xd, mulVec_single_one, Lam, Smat, refl, jvec, vec2, Matrix.mul_apply, sum_V4, adj2] at e0 e1
  rw [det_fin_two] at hb
  have hb00 : b 0 0 = 0 := by
    rcases e0 with h1 | h1
    · exact absurd h1 hi
    · exact h1
  have hb01 : b 0 1 = 0 := by
    rcases e1 with h1 | h1
    · exact absurd h1 hi
    · exact h1
  rw [hb00, hb01] at hb
  simp at hb

/-- The `q₀`-exponent. -/
def expQ [DecidableEq A] (q₀ : A) : FreeGroup A →* Multiplicative ℤ :=
  FreeGroup.lift fun q => if q = q₀ then Multiplicative.ofAdd 1 else 1

lemma expQ_MsubJ [DecidableEq A] (q₀ : A) (TL : List (AWord A)) {p : FreeGroup A × FreeGroup A}
    (hp : p ∈ MsubJ TL) : expQ q₀ p.1 * expQ q₀ p.2 = 1 := by
  induction hp using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, _, rfl⟩ := hx
    simp
  | one => simp
  | mul x y _ _ hx hy =>
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    calc expQ q₀ x.1 * expQ q₀ y.1 * (expQ q₀ x.2 * expQ q₀ y.2)
        = (expQ q₀ x.1 * expQ q₀ x.2) * (expQ q₀ y.1 * expQ q₀ y.2) := by ac_rfl
      _ = 1 := by rw [hx, hy, one_mul]
  | inv x _ hx =>
    simp only [Prod.fst_inv, Prod.snd_inv, map_inv]
    rw [← mul_inv, hx, inv_one]

namespace RepJ

variable (ρ : RepJ A)

/-- Powers of the letter `q₀ ↦ [[1,0],[4,1]]`. -/
lemma phi_zpow (q₀ : A) (hq₀ : ρ.mat q₀ = !![1, 0; 4, 1]) (k : ℤ) :
    ((ρ.phi (FreeGroup.of q₀ ^ k) : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; 4 * k, 1] := by
  have h1 : ((ρ.phi (FreeGroup.of q₀) : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; 4, 1] := by
    rw [phi, FreeGroup.lift_apply_of]; exact hq₀
  induction k using Int.induction_on with
  | zero => simp; exact (Matrix.one_fin_two).trans (by simp)
  | succ n ih =>
    rw [_root_.zpow_add_one, map_mul, Matrix.SpecialLinearGroup.coe_mul, ih, h1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  | pred n ih =>
    have e : FreeGroup.of q₀ ^ (-(n : ℤ) - 1) * FreeGroup.of q₀ = FreeGroup.of q₀ ^ (-(n : ℤ)) := by
      rw [← _root_.zpow_add_one]; ring_nf
    have := congrArg (fun g => ((ρ.phi g : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) e
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul, ih, h1] at this
    have hdet := Matrix.SpecialLinearGroup.det_coe (ρ.phi (FreeGroup.of q₀ ^ (-(n : ℤ) - 1)))
    set X := ((ρ.phi (FreeGroup.of q₀ ^ (-(n : ℤ) - 1)) : SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ)
    have c00 := congrFun (congrFun this 0) 0
    have c01 := congrFun (congrFun this 0) 1
    have c10 := congrFun (congrFun this 1) 0
    have c11 := congrFun (congrFun this 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at c00 c01 c10 c11
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> push_cast <;> linarith

variable {TL : List (AWord A)}

/-- **Eq. (membership) with two data rows.** -/
theorem mem_NJ_iff_refl2 [DecidableEq A] (q₀ : A) (hq₀ : ρ.mat q₀ = !![1, 0; 4, 1]) (h : HasGensJ TL)
    (w : AWord A) (hw : expQ q₀ (FreeGroup.mk w) = 1) :
    FreeGroup.mk w ∈ NsubJ TL ↔ ∃ l : List (Fin ([] :: TL).length),
      ∀ c, (l.map fun i => refl (ρ.vJ ([] :: TL) i)).prod *ᵥ Xd c = Lam (ρ.wmat w) 1 *ᵥ Xd c := by
  constructor
  · intro hmem
    obtain ⟨l, hl⟩ := (ρ.mem_NJ_iff_refl h w).1 hmem
    exact ⟨l, fun c => by rw [hl]⟩
  · rintro ⟨l, hl⟩
    obtain ⟨m, hm, hcase⟩ := ρ.prod_mem_OmegaJ TL (l.map fun i => refl (ρ.vJ ([] :: TL) i))
      (fun y hy => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
        exact ⟨i, rfl⟩)
    have hdet1 := Matrix.SpecialLinearGroup.det_coe (ρ.phi m.1)
    have hdet2 := Matrix.SpecialLinearGroup.det_coe (ρ.phi m.2)
    rcases hcase with hA | hB
    · rw [hA] at hl
      have g4 := CongruenceSubgroup.Gamma_mem.1 (ρ.phi_mem_gamma4 m.2)
      obtain ⟨ha, hb00, hb01, hb11⟩ := lam_agree_A hdet1 hdet2 g4.2.2.2 hl
      -- `m.1 = w`
      have hm1 : m.1 = FreeGroup.mk w := ρ.phi_injective (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
        rw [ha, wmat_eq_phi])
      -- `m.2 = q₀ ^ k`
      obtain ⟨k, hk⟩ : (4 : ℤ) ∣ ((ρ.phi m.2 : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 g4.2.2.1
      have hm2 : m.2 = FreeGroup.of q₀ ^ k := ρ.phi_injective (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
        rw [ρ.phi_zpow q₀ hq₀ k]
        fin_cases i <;> fin_cases j <;> simp [hb00, hb01, hb11, hk])
      -- the exponent
      have hexp := expQ_MsubJ q₀ TL hm
      rw [hm1, hm2, hw, one_mul, map_zpow] at hexp
      have hq : expQ q₀ (FreeGroup.of q₀) = Multiplicative.ofAdd 1 := by simp [expQ]
      rw [hq, ← ofAdd_zsmul, smul_eq_mul, mul_one] at hexp
      have hk0 : k = 0 := by simpa using hexp
      have : m = (FreeGroup.mk w, 1) := Prod.ext hm1 (by rw [hm2, hk0, zpow_zero])
      rw [mem_NJ_iff_mem_MJ h, ← this]
      exact hm
    · rw [hB] at hl
      exact (lam_agree_B hdet1 hdet2 hl).elim

end RepJ

end Tang

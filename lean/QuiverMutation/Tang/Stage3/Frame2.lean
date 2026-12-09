import QuiverMutation.Tang.Stage3.Iso

/-!
# Stage 3: the frame equation with two data rows

`docs/size-reduction/SELF-CANCEL.md`, stage 3. The two data rows are `f(X₀), f(X₁)` with `X_c = e_{(c,0)}`, spanning
the maximal isotropic plane `L₀ = {[[a,0],[b,0]]}`.

**Theorem** (`frame2_iff`). For an isometry `L` of `bil`, the rows `f(X_c)` are carried simultaneously to `f(L X_c)` iff
some product `M` of the reflections `refl (v i)` agrees with `L` on `L₀`.

Proof of (⟹), following `frame_iffG`:
1. Reverse the word.
2. Pair the final row `x = ks · x₀` with the antisymmetric rows `f(z)`. Adjointness and `f(z) D = f(Φ z)`, where
   `Φ z = Σ_i bil(z, v_i) v_i`, give `bil(Z, Φ z) = ⟨ks⁻¹ · f(Φ z), −𝟙⟩`. Choosing `z = adj Φ · L X_c` makes this
   vanish, so `Z ⊥ L L₀`.
3. Hence `Z ∈ L L₀` and `bil Z Z = 0`.
4. `x0_isotropy'`: every syllable is full.
5. The word acts on `f`-rows as a reflection product; `f` is injective.

* `phiM`, `phiM_mulVec`, `fRow_vecMul`, `det_phiM_ne`, `bil_phi_eq_dot`; **`frame2_iff`**.
-/

namespace Tang

open QuiverMutation Matrix Frame FrameG

variable {m : ℕ} {v : Fin m → V4 → ℤ} {D : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}

/-- The frame operator `Φ z = Σ_i bil(z, v_i) v_i`. -/
def phiM (v : Fin m → V4 → ℤ) : Matrix V4 V4 ℤ := fun a b => ∑ i, v i a * jvec (v i) b

lemma phiM_mulVec (z : V4 → ℤ) : phiM v *ᵥ z = ∑ i, bil z (v i) • v i := by
  funext a
  simp only [phiM, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bil_comm, bil_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

lemma bil_phiM (z y : V4 → ℤ) : bil y (phiM v *ᵥ z) = ∑ i, bil z (v i) * bil y (v i) := by
  rw [phiM_mulVec, bil_eq_sum y]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bil_eq_sum y (v i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- `f(z) D = f(Φ z)`. -/
lemma fRow_vecMul (hD : DHyp v D) (z : V4 → ℤ) : fRow v z ᵥ* D = fRow v (phiM v *ᵥ z) := by
  funext t
  simp only [vecMul, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, fRow, sgn_true, sgn_false]
  rw [bil_comm (phiM v *ᵥ z) (v t.1), bil_phiM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd := hD.diff i t
  unfold Amat at hd
  rw [bil_comm (v t.1) (v i)]
  linear_combination bil z (v i) * hd

lemma phiM_inj_core (hv : FrameCore m v) {z : V4 → ℤ} (h : phiM v *ᵥ z = 0) : z = 0 := by
  have h0 : bil z (phiM v *ᵥ z) = 0 := by rw [h]; simp [bil]
  rw [bil_phiM] at h0
  have hsq : ∀ i, bil z (v i) = 0 := by
    intro i
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ bil z (v j) * bil z (v j) := fun j _ => mul_self_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 i (Finset.mem_univ _)
    exact mul_self_eq_zero.1 this
  exact hv.span z hsq

lemma det_phiM_ne_core (hv : FrameCore m v) : (phiM v).det ≠ 0 := by
  intro h0
  obtain ⟨z, hz, hz0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hz (phiM_inj_core hv hz0)

lemma phiM_inj (hv : FrameHyp m v) {z : V4 → ℤ} (h : phiM v *ᵥ z = 0) : z = 0 :=
  phiM_inj_core hv.core h

lemma det_phiM_ne (hv : FrameHyp m v) : (phiM v).det ≠ 0 := det_phiM_ne_core hv.core

/-- Pairing the final row with an antisymmetric row. -/
lemma bil_phi_eq_dot (hD : DHyp v D) (ks : List (Fin m × Bool)) {Z : V4 → ℤ}
    (hZ : RepA v (rowAct D ks (x0G D)) Z) (z : V4 → ℤ) :
    bil Z (phiM v *ᵥ z) = rowAct D ks.reverse (fRow v (phiM v *ᵥ z)) ⬝ᵥ (fun _ => (-1 : ℤ)) := by
  have hadj := adjointG hD ks (fun _ => (-1 : ℤ)) (fRow v z)
  rw [fRow_vecMul hD z] at hadj
  rw [← hadj]
  have hx0 : x0G D = (fun _ => (-1 : ℤ)) ᵥ* D := rfl
  rw [← hx0]
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, fRow, sgn_true, sgn_false]
  rw [bil_phiM]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hZ i]; ring

/-- The data matrices `X_c = e_{(c,0)}`. -/
def Xd (c : Fin 2) : V4 → ℤ := Pi.single (c, 0) 1

/-- **The frame equation with two data rows.** -/
theorem frame2_iff_core (hv : FrameCore m v) (hD : DHyp v D) (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1)
    (hiso : ∀ x y, bil (L *ᵥ x) (L *ᵥ y) = bil x y) :
    RowOrbit D (fun c : Fin 2 => fRow v (Xd c)) (fun c => fRow v (L *ᵥ Xd c)) ↔
      ∃ l : List (Fin m), ∀ c : Fin 2, (l.map fun i => refl (v i)).prod *ᵥ Xd c = L *ᵥ Xd c := by
  constructor
  · rintro ⟨ks, hks⟩
    have hks' : ∀ c, rowAct D ks (fRow v (Xd c)) = fRow v (L *ᵥ Xd c) := hks
    -- 1. reversing the word
    have hrev : ∀ c, rowAct D ks.reverse (fRow v (L *ᵥ Xd c)) = fRow v (Xd c) := fun c => by
      rw [← hks' c, rowAct_reverse_rowAct (fun s => hD.self s)]
    -- 2. `Z ⊥ L L₀`
    set Z := zAct v D ks (x0G D) 0 with hZdef
    have hZ : RepA v (rowAct D ks (x0G D)) Z := repA_rowAct hD ks _ _ (repA_x0 hD)
    have horth : ∀ c, bil Z (L *ᵥ Xd c) = 0 := by
      intro c
      have hphi : phiM v *ᵥ (adjugate (phiM v) *ᵥ (L *ᵥ Xd c)) = (phiM v).det • (L *ᵥ Xd c) := by
        rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
      have e := bil_phi_eq_dot hD ks hZ (adjugate (phiM v) *ᵥ (L *ᵥ Xd c))
      rw [hphi, fRow_smul, rowAct_smul, hrev c, bil_smul_right, smul_dotProduct,
        dot_anti_neg_one (fRow_anti _), smul_zero] at e
      exact (mul_eq_zero.1 e).resolve_left (det_phiM_ne_core hv)
    -- 3. `bil Z Z = 0`
    have hiso0 : bil Z Z = 0 := by
      set Z' := L' *ᵥ Z with hZ'
      have hLZ : L *ᵥ Z' = Z := by rw [hZ', mulVec_mulVec, h1, one_mulVec]
      have hc : ∀ c, bil Z' (Xd c) = 0 := fun c => by rw [← hiso, hLZ]; exact horth c
      have a := hc 0
      have b := hc 1
      simp only [Xd, bil, Pi.single_apply, Prod.mk.injEq] at a b
      norm_num at a b
      rw [← hLZ, hiso]
      simp only [bil]
      rw [a, b]; ring
    -- 4. every syllable is full
    have hZs : RepA v (stackActG D (sylStack ks) (x0G D)) Z := by
      rw [← rowAct_eq_stackActG hD]; exact hZ
    have hfull := (x0_isotropy_rep_core hv hD (sylStack ks) (sylReduced_sylStack ks) hZs).2 hiso0
    set l := (sylStack ks).reverse.map Prod.fst with hl
    have hact : ∀ x, rowAct D ks x = rowAct D (l.flatMap pairOf) x := by
      intro x
      rw [rowAct_eq_stackActG hD, stackActG, flatMap_sylLetters_full _
        (fun q hq => hfull q (List.mem_reverse.1 hq))]
    -- 5. injectivity of `f`
    refine ⟨l.reverse, fun c => ?_⟩
    have hf : Function.Injective (fRow v) := by
      intro u w huw
      apply sub_eq_zero.mp
      apply hv.span
      intro i
      have e := congrFun huw (i, false)
      simp only [fRow, sgn_false, one_mul] at e
      simp only [bil, Pi.sub_apply] at e ⊢
      linarith
    apply hf
    rw [← rowAct_flatMap_pairOf_fRowG hD, ← hact, hks' c]
  · rintro ⟨l, hl⟩
    refine ⟨l.reverse.flatMap pairOf, fun c => ?_⟩
    rw [rowAct_flatMap_pairOf_fRowG hD, List.reverse_reverse, hl]

/-- **The frame equation with two data rows.** -/
theorem frame2_iff (hv : FrameHyp m v) (hD : DHyp v D) (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1)
    (hiso : ∀ x y, bil (L *ᵥ x) (L *ᵥ y) = bil x y) :
    RowOrbit D (fun c : Fin 2 => fRow v (Xd c)) (fun c => fRow v (L *ᵥ Xd c)) ↔
      ∃ l : List (Fin m), ∀ c : Fin 2, (l.map fun i => refl (v i)).prod *ᵥ Xd c = L *ᵥ Xd c :=
  frame2_iff_core hv.core hD L L' h1 hiso

end Tang

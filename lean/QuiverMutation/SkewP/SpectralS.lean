import QuiverMutation.SkewP.SpecConnS

/-!
# Spectral data of a connected wild skew-symmetrizable matrix (SKEWP, M3)

**`spectralDataS_nonempty`**: for a connected wild skew-symmetrizable `B` (no orientation hypothesis is needed:
`coxeter B` only depends on `cartan B`), the Coxeter element
`Φ = coxeter B` (product of the simple reflections of the GCM `cartan B`, i.e. `-U⁻¹Uᵀ` for `U = companionS d B`)
has spectral data: a simple root `ρ > 1` of its characteristic polynomial dominating all roots in modulus, with
positive eigenvectors for `ρ` and `ρ⁻¹` (the library's `SpectralData B`; for GCMs this is Ringel's theorem,
*The spectral radius of the Coxeter transformations for a generalized Cartan matrix*, Math. Ann. 300 (1994)).

Proof by unfolding. Make the symmetrizer primitive (`Finset.extract_gcd`). The unfolded quiver `B̃ = Bt e B`
(`SpecUnfoldS.lean`) is skew-symmetric, upper labelled, connected (`isConnected_Bt`) and wild, so the library's
`spectralData_nonempty` gives spectral data `(ρ, ỹ⁺, ỹ⁻)` of `Φ̃ = coxeter B̃`. Then:
* every eigenvalue of `Φ` is one of `Φ̃` (`Φ̃ P = P Φ`, `P` injective): `B̃` is wild and `ρ` dominates;
* the orbit sums intertwine `Φ̃` with `Φ' = D Φ D⁻¹`, so `y± = D⁻¹ σ(ỹ±) > 0` are eigenvectors of `Φ`;
* `ρ` is simple: `P` embeds the generalized `ρ`-eigenspace of `Φ` into that of `Φ̃`, which is a line.
-/

namespace QuiverMutation.SkewP

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-! ### Integer matrix identities -/

/-- The lift as a matrix. -/
def Pm (d : Fin n → ℤ) : Matrix (Fin (NL d)) (Fin n) ℤ := Matrix.of fun a i => if ob (d := d) a = i then 1 else 0

/-- The orbit sum as a matrix. -/
def Sm (d : Fin n → ℤ) : Matrix (Fin n) (Fin (NL d)) ℤ := Matrix.of fun i a => if ob (d := d) a = i then 1 else 0

lemma Pm_mulVec (x : Vec n) : Pm d *ᵥ x = Pv x := by
  ext a
  simp only [Pm, mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Pv]

lemma Sm_mulVec (z : Vec (NL d)) : Sm d *ᵥ z = Sv z := by
  ext i
  simp only [Sm, mulVec, dotProduct, of_apply, ite_mul, one_mul, zero_mul, Sv]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

lemma mat_ext_cols {m k : ℕ} {M N : Matrix (Fin m) (Fin k) ℤ} (h : ∀ x : Fin k → ℤ, M *ᵥ x = N *ᵥ x) : M = N := by
  ext a j
  have := congrFun (h (Pi.single j 1)) a
  simpa [mulVec_single_one] using this

lemma coxeter_Bt_mul_Pm (h : IsSymz d B) : coxeter (Bt d B) * Pm d = Pm d * coxeter B :=
  mat_ext_cols fun x => by rw [← mulVec_mulVec, ← mulVec_mulVec, Pm_mulVec, Pm_mulVec, coxeter_Bt_Pv h]

lemma Sm_mul_coxeter_Bt (h : IsSymz d B) : Sm d * coxeter (Bt d B) = coxT B * Sm d :=
  mat_ext_cols fun z => by rw [← mulVec_mulVec, ← mulVec_mulVec, Sm_mulVec, Sm_mulVec, Sv_coxeter_Bt h]

lemma coxT_mul_diag (h : IsSymz d B) : coxT B * diagonal d = diagonal d * coxeter B :=
  mat_ext_cols fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    have e1 : diagonal d *ᵥ x = fun j => d j * x j := by ext j; simp [mulVec_diagonal]
    have e2 : diagonal d *ᵥ (coxeter B *ᵥ x) = fun j => d j * (coxeter B *ᵥ x) j := by
      ext j; simp [mulVec_diagonal]
    rw [e1, e2, coxT_diag h]

/-! ### Transfer of eigenvalues -/

lemma exists_eigvec_of_isRoot {K : Type*} [Field K] {m : ℕ} {M : Matrix (Fin m) (Fin m) K} {μ : K}
    (hμ : M.charpoly.IsRoot μ) : ∃ v : Fin m → K, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [IsRoot.def, Matrix.eval_charpoly] at hμ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hμ
  refine ⟨v, hv0, ?_⟩
  rw [sub_mulVec] at hv
  have : scalar (Fin m) μ *ᵥ v = μ • v := by ext i; simp [Matrix.scalar_apply]
  rw [this] at hv
  exact (sub_eq_zero.1 hv).symm

lemma isRoot_of_eigvec {K : Type*} [Field K] {m : ℕ} {M : Matrix (Fin m) (Fin m) K} {μ : K}
    {v : Fin m → K} (hv0 : v ≠ 0) (hv : M *ᵥ v = μ • v) : M.charpoly.IsRoot μ := by
  rw [IsRoot.def, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, ?_⟩
  rw [sub_mulVec, hv]
  ext i; simp [Matrix.scalar_apply]

/-- The lift is injective (every orbit is nonempty). -/
lemma Pm_map_injective (h : IsSymz d B) {K : Type*} [CommRing K] (v : Fin n → K)
    (hv : (Pm d).map (Int.castRingHom K) *ᵥ v = 0) : v = 0 := by
  funext i
  have := congrFun hv ((eL d).symm ⟨i, ⟨0, dn_pos h i⟩⟩)
  simpa [Pm, mulVec, dotProduct, ob, Finset.sum_ite_eq, ite_mul] using this

/-- Every root of the Coxeter polynomial of `B` is one of the unfolding. -/
lemma isRoot_coxPoly_Bt (h : IsSymz d B) {μ : ℂ} (hμ : (coxPoly ℂ B).IsRoot μ) :
    (coxPoly ℂ (Bt d B)).IsRoot μ := by
  rw [coxPoly, ← Matrix.charpoly_map] at hμ ⊢
  obtain ⟨v, hv0, hv⟩ := exists_eigvec_of_isRoot hμ
  set c := Int.castRingHom ℂ
  refine isRoot_of_eigvec (v := (Pm d).map c *ᵥ v) (fun h0 => hv0 (Pm_map_injective h v h0)) ?_
  rw [mulVec_mulVec, ← Matrix.map_mul, coxeter_Bt_mul_Pm h, Matrix.map_mul, ← mulVec_mulVec, hv, mulVec_smul]

/-! ### Simplicity -/

/-- If `F P = P G` with `P` injective, the multiplicity of `ρ` in `charpoly G` is at most that in `charpoly F`. -/
lemma rootMult_le_of_intertwine {m k : ℕ} (F : Matrix (Fin m) (Fin m) ℝ) (G : Matrix (Fin k) (Fin k) ℝ)
    (P : Matrix (Fin m) (Fin k) ℝ) (hP : F * P = P * G) (hinj : ∀ v, P *ᵥ v = 0 → v = 0) (ρ : ℝ) :
    G.charpoly.rootMultiplicity ρ ≤ F.charpoly.rootMultiplicity ρ := by
  rw [← Matrix.charpoly_toLin' G, ← Matrix.charpoly_toLin' F, ← LinearMap.finrank_maxGenEigenspace_eq,
    ← LinearMap.finrank_maxGenEigenspace_eq]
  have hstep : ∀ w, (toLin' F - ρ • (1 : Module.End ℝ (Fin m → ℝ))) (P *ᵥ w) =
      P *ᵥ ((toLin' G - ρ • (1 : Module.End ℝ (Fin k → ℝ))) w) := fun w => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, toLin'_apply, mulVec_mulVec,
      hP, mulVec_sub, mulVec_smul]
  have hpow : ∀ (j : ℕ) w, ((toLin' F - ρ • (1 : Module.End ℝ (Fin m → ℝ))) ^ j) (P *ᵥ w) =
      P *ᵥ (((toLin' G - ρ • (1 : Module.End ℝ (Fin k → ℝ))) ^ j) w) := by
    intro j
    induction j with
    | zero => intro w; simp
    | succ j ih => intro w; rw [pow_succ', Module.End.mul_apply, ih, hstep, pow_succ', Module.End.mul_apply]
  have hmem : ∀ v ∈ Module.End.maxGenEigenspace (toLin' G) ρ,
      toLin' P v ∈ Module.End.maxGenEigenspace (toLin' F) ρ := by
    intro v hv
    rw [Module.End.mem_maxGenEigenspace] at hv ⊢
    obtain ⟨j, hj⟩ := hv
    exact ⟨j, by rw [toLin'_apply, hpow, hj, mulVec_zero]⟩
  refine LinearMap.finrank_le_finrank_of_injective (f := (toLin' P).restrict hmem) fun v w hvw => ?_
  have : P *ᵥ ((v : Fin k → ℝ) - w) = 0 := by
    have := congrArg Subtype.val hvw
    simp only [LinearMap.restrict_apply, toLin'_apply] at this
    rw [mulVec_sub, this, sub_self]
  exact Subtype.ext (sub_eq_zero.1 (hinj _ this))

/-! ### The theorem -/

/-- A primitive symmetrizer. -/
lemma exists_primitive (h : IsSymz d B) (hn : 0 < n) :
    ∃ e : Fin n → ℤ, IsSymz e B ∧ Finset.univ.gcd e = 1 := by
  obtain ⟨e, he, hg⟩ := Finset.extract_gcd d (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩)
  set G := Finset.univ.gcd d with hGdef
  have hG0 : 0 ≤ G := by rw [hGdef, ← Finset.normalize_gcd, ← Int.abs_eq_normalize]; exact abs_nonneg _
  have hGpos : 0 < G := by
    rcases hG0.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have := he ⟨0, hn⟩ (Finset.mem_univ _)
      rw [← h1, zero_mul] at this
      exact (h.pos _).ne' this
  refine ⟨e, ⟨fun i => ?_, fun i j => ?_⟩, hg⟩
  · have h1 := he i (Finset.mem_univ _)
    have h2 := h.pos i
    rw [h1] at h2
    by_contra h3; push Not at h3
    nlinarith
  · have h1 := h.2 i j
    rw [he i (Finset.mem_univ _), he j (Finset.mem_univ _)] at h1
    have h2 : G * (e i * B i j) = G * (-(e j * B j i)) := by rw [← mul_assoc, h1]; ring
    exact mul_left_cancel₀ hGpos.ne' h2

lemma Sm_map_mulVec_pos (h : IsSymz d B) {y : Fin (NL d) → ℝ} (hy : ∀ a, 0 < y a) (i : Fin n) :
    0 < ((Sm d).map (Int.castRingHom ℝ) *ᵥ y) i / d i := by
  apply div_pos _ (by exact_mod_cast h.pos i)
  simp only [Sm, mulVec, dotProduct, map_apply, of_apply]
  refine Finset.sum_pos' (fun a _ => ?_) ⟨(eL d).symm ⟨i, ⟨0, dn_pos h i⟩⟩, Finset.mem_univ _, ?_⟩
  · split_ifs <;> simp [(hy a).le]
  · simp [ob, hy]

/-- **Spectral data of a connected wild skew-symmetrizable matrix** (Ringel's theorem for the GCM `cartan B`,
Math. Ann. 300 (1994); the library's `spectralData_nonempty` is the skew-symmetric case). -/
theorem spectralDataS_nonempty (h : IsSymz d B) (hconn : IsConnected B) (hwild : IsWild B) :
    Nonempty (SpectralData B) := by
  have hn := pos_of_wild hwild
  obtain ⟨e, he, hg⟩ := exists_primitive h hn
  have hwild' : IsWild (Bt e B) := by
    obtain ⟨μ, hμ, h1⟩ := hwild; exact ⟨μ, isRoot_coxPoly_Bt he hμ, h1⟩
  obtain ⟨sd⟩ := spectralData_nonempty (Bt_skew he) Bt_upper (isConnected_Bt he hconn hg) hwild'
  set c := Int.castRingHom ℝ with hc
  have hP : toReal (coxeter (Bt e B)) * (Pm e).map c = (Pm e).map c * toReal (coxeter B) := by
    simp only [toReal]; rw [← Matrix.map_mul, coxeter_Bt_mul_Pm he, Matrix.map_mul]
  have hS : (Sm e).map c * toReal (coxeter (Bt e B)) = (coxT B).map c * (Sm e).map c := by
    simp only [toReal]; rw [← Matrix.map_mul, Sm_mul_coxeter_Bt he, Matrix.map_mul]
  have hD : (coxT B).map c * (diagonal e).map c = (diagonal e).map c * toReal (coxeter B) := by
    simp only [toReal]; rw [← Matrix.map_mul, coxT_mul_diag he, Matrix.map_mul]
  have hdiag : (diagonal e).map c = diagonal fun i => (e i : ℝ) := by
    rw [Matrix.diagonal_map (map_zero c)]; rfl
  have he0 : ∀ i, (e i : ℝ) ≠ 0 := fun i => by exact_mod_cast (he.pos i).ne'
  -- eigenvectors of `Φ̃` give eigenvectors of `Φ`
  have key : ∀ (r : ℝ) (y : Fin (NL e) → ℝ), toReal (coxeter (Bt e B)) *ᵥ y = r • y →
      toReal (coxeter B) *ᵥ (fun i => ((Sm e).map c *ᵥ y) i / e i) =
        r • (fun i => ((Sm e).map c *ᵥ y) i / e i) := by
    intro r y hy
    set z : Fin n → ℝ := fun i => ((Sm e).map c *ᵥ y) i / e i with hz
    have hDz : (diagonal e).map c *ᵥ z = (Sm e).map c *ᵥ y := by
      ext i; rw [hdiag, mulVec_diagonal, hz]; field_simp [he0 i]
    have h1 : (diagonal e).map c *ᵥ (toReal (coxeter B) *ᵥ z) = (diagonal e).map c *ᵥ (r • z) := by
      rw [mulVec_mulVec, ← hD, ← mulVec_mulVec, hDz, mulVec_mulVec, ← hS, ← mulVec_mulVec, hy, mulVec_smul,
        mulVec_smul, hDz]
    ext i
    have := congrFun h1 i
    rw [hdiag, mulVec_diagonal, mulVec_diagonal] at this
    exact mul_left_cancel₀ (he0 i) this
  set yp : Fin n → ℝ := fun i => ((Sm e).map c *ᵥ sd.yp) i / e i with hyp_def
  set ym : Fin n → ℝ := fun i => ((Sm e).map c *ᵥ sd.ym) i / e i with hym_def
  have hyp := key sd.ρ sd.yp sd.yp_eig
  have hym := key sd.ρ⁻¹ sd.ym sd.ym_eig
  have hyp_pos : ∀ i, 0 < yp i := Sm_map_mulVec_pos he sd.yp_pos
  have hym_pos : ∀ i, 0 < ym i := Sm_map_mulVec_pos he sd.ym_pos
  have hcp : coxPoly ℝ B = (toReal (coxeter B)).charpoly := (Matrix.charpoly_map _ _).symm
  have hcp' : coxPoly ℝ (Bt e B) = (toReal (coxeter (Bt e B))).charpoly := (Matrix.charpoly_map _ _).symm
  have hroot : (coxPoly ℝ B).IsRoot sd.ρ := by
    rw [hcp]
    refine isRoot_of_eigvec (v := yp) (fun h0 => ?_) hyp
    have := hyp_pos ⟨0, hn⟩; rw [h0] at this; exact lt_irrefl _ this
  have hsimple : (coxPoly ℝ B).rootMultiplicity sd.ρ = 1 := by
    have hle := rootMult_le_of_intertwine (toReal (coxeter (Bt e B))) (toReal (coxeter B)) ((Pm e).map c) hP
      (fun v hv => Pm_map_injective he v hv) sd.ρ
    have hs := sd.simple
    rw [hcp'] at hs
    have hge : 0 < (coxPoly ℝ B).rootMultiplicity sd.ρ :=
      (rootMultiplicity_pos (by rw [hcp]; exact (Matrix.charpoly_monic _).ne_zero)).2 hroot
    rw [hcp] at hge ⊢
    omega
  exact ⟨⟨sd.ρ, sd.one_lt, hroot, hsimple, fun μ hμ => sd.maximal μ (isRoot_coxPoly_Bt he hμ), yp, ym,
    hyp_pos, hym_pos, hyp, hym⟩⟩

end QuiverMutation.SkewP

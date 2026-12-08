import QuiverMutation.Kac.MatRep

/-!
# Kac's theorem, S3c: coefficient splitting and the Noether–Deuring argument (Lemma B of KAC-PROOF.md)

For a finite field extension `K → L` (`[Algebra K L] [FiniteDimensional K L]`) and matrix representations
`M, N` over `K`:
* `coef b t X`: the `t`-th coordinate (in a `K`-basis `b` of `L`) of an `L`-matrix family; `sum_coef`:
  `X = Σ_t b_t • X_t`; `IsHomM.coef`: coordinates of intertwiners are intertwiners over `K`.
* `split_mono_of_ext` (trace trick): `M` indecomposable over `K`, `F : M_L → N_L`, `G : N_L → M_L`, `GF = 1`
  ⟹ `M` is a direct summand of `N` over `K` (split monomorphism).
* `iso_of_ext` (Noether–Deuring for indecomposables): `M` indecomposable, `M_L ≅ N_L` ⟹ `M ≅ N`.
* `brick_ext`, `not_range_ext`: bricks stay bricks; non-trivial extension classes stay non-trivial.
-/

namespace QuiverMutation.KacThm

open Module ST Gabriel Matrix

variable {n : ℕ} {B0 : Mat n} {K L : Type} [Field K] [Field L] [Algebra K L]

local notation "ι" => algebraMap K L

/-! ### Applying a `K`-linear functional entrywise -/

section Functional

variable (lf : L →ₗ[K] K)

lemma functional_mul_map {a b c : ℕ} (A : Matrix (Fin a) (Fin b) L) (B : Matrix (Fin b) (Fin c) K) :
    (A * B.map ι).map lf = A.map lf * B := by
  ext x y
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma functional_map_mul {a b c : ℕ} (B : Matrix (Fin a) (Fin b) K) (A : Matrix (Fin b) (Fin c) L) :
    (B.map ι * A).map lf = B * A.map lf := by
  ext x y
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma functional_smul_map {a b : ℕ} (c : L) (A : Matrix (Fin a) (Fin b) K) :
    (c • A.map ι).map lf = lf c • A := by
  ext x y
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

lemma functional_add {a b : ℕ} (A B : Matrix (Fin a) (Fin b) L) :
    (A + B).map lf = A.map lf + B.map lf := by
  ext x y; simp

lemma functional_sum {a b : ℕ} {τ : Type*} (s : Finset τ) (A : τ → Matrix (Fin a) (Fin b) L) :
    (∑ t ∈ s, A t).map lf = ∑ t ∈ s, (A t).map lf := by
  ext x y; simp [Matrix.sum_apply]

lemma functional_one {a : ℕ} (h1 : lf 1 = 1) : (1 : Matrix (Fin a) (Fin a) L).map lf = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [h1]
  · simp [Matrix.one_apply_ne hxy]

lemma functional_sub {a b : ℕ} (A B : Matrix (Fin a) (Fin b) L) :
    (A - B).map lf = A.map lf - B.map lf := by
  ext x y; simp

end Functional

/-- A `K`-linear functional on `L` with value `1` at `1`. -/
lemma exists_functional_one : ∃ lf : L →ₗ[K] K, lf 1 = 1 := by
  classical
  let b := Basis.ofVectorSpace K L
  have h1 : (1 : L) ≠ 0 := one_ne_zero
  have : ∃ t, b.repr 1 t ≠ 0 := by
    by_contra h
    push_neg at h
    exact h1 (b.repr.injective (by ext t; simp [h t]))
  obtain ⟨t, ht⟩ := this
  refine ⟨(b.repr 1 t)⁻¹ • b.coord t, ?_⟩
  simp [Basis.coord_apply, ht]

/-! ### Coordinates in a basis -/

section Coef

variable {τ : Type} [Fintype τ] (b : Basis τ K L) {α β : Fin n → ℕ}

/-- The `t`-th coordinate of a family of `L`-matrices. -/
noncomputable def coef (t : τ) (X : VM L α β) : VM K α β := fun i => (X i).map (b.coord t)

lemma sum_coef (X : VM L α β) : X = ∑ t, b t • VM.map ι (coef b t X) := by
  funext i
  ext x y
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply, VM.map, coef,
    Matrix.map_apply, Basis.coord_apply, smul_eq_mul]
  conv_lhs => rw [← b.sum_repr (X i x y)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Algebra.smul_def, mul_comm]

lemma IsHomM.coef {M : MR K B0 α} {N : MR K B0 β} {X : VM L α β}
    (h : IsHomM (MR.map ι M) (MR.map ι N) X) (t : τ) : IsHomM M N (KacThm.coef b t X) := by
  intro p
  have := congrArg (fun A => A.map (b.coord t)) (h p)
  simp only [MR.map] at this
  rw [functional_mul_map, functional_map_mul] at this
  exact this

end Coef

/-! ### The trace trick -/

section Trace

variable [FiniteDimensional K L] {α β : Fin n → ℕ}

omit [FiniteDimensional K L] in
lemma expand_map (lf : L →ₗ[K] K) {τ : Type} [Fintype τ] {a b c : ℕ} (bb : τ → L)
    (A : τ → Matrix (Fin a) (Fin b) K) (B : τ → Matrix (Fin b) (Fin c) K) :
    ((∑ l, bb l • (A l).map ι) * (∑ k, bb k • (B k).map ι)).map lf =
      ∑ l, ∑ k, lf (bb l * bb k) • (A l * B k) := by
  rw [Matrix.sum_mul, functional_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_sum, functional_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul, functional_smul_map]

omit [FiniteDimensional K L] in
lemma matOfHom_smul {M : MR K B0 α} {N : MR K B0 β} (c : K) (f : HomSp (ofM M) (ofM N)) :
    matOfHom (c • f) = c • matOfHom f := by
  funext i; exact LinearMap.toMatrix'.map_smul c _

/-- **Trace trick** (Lemma B(iii)): if `M` is indecomposable over `K` and `M_L` is a direct summand of `N_L`,
then `M` is a direct summand of `N` over `K`. -/
theorem split_mono_of_ext {M : MR K B0 α} {N : MR K B0 β} (hM : IsIndec (ofM M))
    {F : VM L α β} {G : VM L β α} (hF : IsHomM (MR.map ι M) (MR.map ι N) F)
    (hG : IsHomM (MR.map ι N) (MR.map ι M) G) (hGF : ∀ i, G i * F i = 1) :
    ∃ f : VM K α β, IsHomM M N f ∧ ∃ g : VM K β α, IsHomM N M g ∧ ∀ i, g i * f i = 1 := by
  classical
  obtain ⟨lf, h1⟩ := exists_functional_one (K := K) (L := L)
  let b := Basis.ofVectorSpace K L
  let hkl : (Basis.ofVectorSpaceIndex K L) × (Basis.ofVectorSpaceIndex K L) → HomSp (ofM M) (ofM M) :=
    fun lk => lf (b lk.1 * b lk.2) • HomSp.comp (homOfM (coef b lk.1 G) (hG.coef b lk.1))
      (homOfM (coef b lk.2 F) (hF.coef b lk.2))
  have hmat : ∀ lk i, matOfHom (hkl lk) i = lf (b lk.1 * b lk.2) • (coef b lk.1 G i * coef b lk.2 F i) := by
    intro lk i
    simp only [hkl, matOfHom_smul, matOfHom_comp, matOfHom_homOfM, Pi.smul_apply]
  have hsum : ∑ lk ∈ Finset.univ, hkl lk = HomSp.id (ofM M) := by
    apply matOfHom_injective
    rw [matOfHom_sum, matOfHom_id]
    funext i
    have key : (G i * F i).map lf = 1 := by rw [hGF i]; exact functional_one lf h1
    have hF' : F i = ∑ t, b t • (coef b t F i).map ι := by
      conv_lhs => rw [sum_coef b F]
      simp [Finset.sum_apply, VM.map]
    have hG' : G i = ∑ t, b t • (coef b t G i).map ι := by
      conv_lhs => rw [sum_coef b G]
      simp [Finset.sum_apply, VM.map]
    rw [hF', hG', expand_map] at key
    rw [Finset.sum_apply, ← key, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    exact hmat (l, k) i
  obtain ⟨lk, -, hinv⟩ := hM.exists_isInv_of_sum_eq_id Finset.univ hkl hsum
  set u := HomSp.inv hinv
  refine ⟨coef b lk.2 F, hF.coef b lk.2,
    matOfHom (HomSp.comp u (lf (b lk.1 * b lk.2) • homOfM (coef b lk.1 G) (hG.coef b lk.1))),
    isHomM_matOfHom _, fun i => ?_⟩
  have e1 := congrArg (fun f => matOfHom f i) (HomSp.inv_comp hinv)
  simp only [matOfHom_comp, matOfHom_id] at e1
  rw [← e1, hmat lk i, matOfHom_comp]
  simp only [matOfHom_smul, matOfHom_homOfM, Pi.smul_apply]
  rw [Matrix.mul_assoc, Matrix.smul_mul]

/-- **Noether–Deuring for indecomposables** (Lemma B(iv)): if `M` is indecomposable over `K` and
`M_L ≅ N_L`, then `M ≅ N`. -/
theorem iso_of_ext {M N : MR K B0 α} (hM : IsIndec (ofM M))
    (h : Nonempty (RepIso (ofM (MR.map ι M)) (ofM (MR.map ι N)))) :
    Nonempty (RepIso (ofM M) (ofM N)) := by
  obtain ⟨F, G, hF, hG, hGF, -⟩ := (iso_ofM_iff _ _).1 h
  obtain ⟨f, hf, g, hg, hgf⟩ := split_mono_of_ext hM hF hG hGF
  exact (iso_ofM_iff M N).2 ⟨f, g, hf, hg, hgf, fun i => mul_eq_one_comm.1 (hgf i)⟩

/-- **Bricks stay bricks** (Lemma B(ii)). -/
theorem brick_ext {M : MR K B0 α}
    (hb : ∀ e : VM K α α, IsHomM M M e → ∃ c : K, e = fun i => c • (1 : Matrix (Fin (α i)) (Fin (α i)) K))
    (X : VM L α α) (hX : IsHomM (MR.map ι M) (MR.map ι M) X) :
    ∃ c : L, X = fun i => c • (1 : Matrix (Fin (α i)) (Fin (α i)) L) := by
  classical
  let b := Basis.ofVectorSpace K L
  choose c hc using fun t => hb (coef b t X) (hX.coef b t)
  refine ⟨∑ t, b t * ι (c t), ?_⟩
  rw [sum_coef b X]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, VM.map, hc, Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  · simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_ne hxy, smul_eq_mul, mul_zero,
      map_zero]

end Trace

/-! ### Ringel's map in matrix terms -/

section Delta

variable {α : Fin n → ℕ}

/-- Ringel's map `δ(h)_a = M_a h_i − h_j M_a` for a matrix representation. -/
def deltaM (M : MR K B0 α) (h : VM K α α) : MR K B0 α := fun p => M p * h p.1 - h p.2.1 * M p

omit [Algebra K L] in
lemma isHomM_iff_deltaM (M : MR K B0 α) (h : VM K α α) : IsHomM M M h ↔ deltaM M h = 0 := by
  constructor
  · intro hh; funext p; simp [deltaM, hh p]
  · intro hh p; have := congrFun hh p; simp only [deltaM, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm

/-- Non-trivial classes in `C1/im δ` stay non-trivial after a field extension (Lemma B(ii)). -/
theorem not_range_ext {M D : MR K B0 α} (hD : ∀ h : VM K α α, deltaM M h ≠ D) (h : VM L α α) :
    deltaM (MR.map ι M) h ≠ MR.map ι D := by
  obtain ⟨lf, h1⟩ := exists_functional_one (K := K) (L := L)
  intro hc
  apply hD (fun i => (h i).map lf)
  funext p
  have := congrArg (fun A => A.map lf) (congrFun hc p)
  simp only [deltaM, MR.map] at this
  rw [functional_sub, functional_map_mul, functional_mul_map] at this
  show M p * (h p.1).map lf - (h p.2.1).map lf * M p = D p
  rw [this]
  ext x y
  simp only [Matrix.map_apply]
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]

end Delta

end QuiverMutation.KacThm

import QuiverMutation.Kac.IndecCount

/-!
# Kac's theorem, S3b: matrix representations over arbitrary fields

* `MR k B0 α`: representations of dimension `α` given by matrices; `ofM M : Rep k B0`.
* `VM k α β`: vertexwise matrices `kᵅ → kᵝ`; `IsHomM M N X`: `X` intertwines (`X_j M_a = N_a X_i`).
* `matOfHom`/`homOfM`: `HomSp (ofM M) (ofM N) ≃ {X // IsHomM M N X}`, compatible with composition.
* `isIndec_ofM_iff`: indecomposable ⟺ `α ≠ 0` and only trivial idempotent intertwiners.
* `iso_ofM_iff`: isomorphism ⟺ mutually inverse intertwiners.
* Base change along a field homomorphism (`MR.map`, `VM.map`), and invariance under field automorphisms.
-/

namespace QuiverMutation.KacThm

open Module ST Gabriel Matrix

variable {n : ℕ} {B0 : Mat n} {k : Type} [Field k]

/-- Matrix representations of dimension `α`. -/
abbrev MR (k : Type) (B0 : Mat n) (α : Fin n → ℕ) :=
  (p : ST.Arrow B0) → Matrix (Fin (α p.2.1)) (Fin (α p.1)) k

/-- Vertexwise matrices from dimension `α` to dimension `β`. -/
abbrev VM (k : Type) (α β : Fin n → ℕ) := (i : Fin n) → Matrix (Fin (β i)) (Fin (α i)) k

/-- The representation with arrow matrices `M`. -/
def ofM {α : Fin n → ℕ} (M : MR k B0 α) : Rep k B0 where
  V i := Fin (α i) → k
  arr i j a := Matrix.toLin' (M ⟨i, j, a⟩)

lemma dimN_ofM {α : Fin n → ℕ} (M : MR k B0 α) : dimN (ofM M) = α := by
  funext i; exact Module.finrank_fin_fun k

/-- `X` is a homomorphism `M → N`. -/
def IsHomM {α β : Fin n → ℕ} (M : MR k B0 α) (N : MR k B0 β) (X : VM k α β) : Prop :=
  ∀ p : ST.Arrow B0, X p.2.1 * M p = N p * X p.1

section Hom

variable {α β γ : Fin n → ℕ} {M : MR k B0 α} {N : MR k B0 β} {P : MR k B0 γ}

/-- The homomorphism given by intertwining matrices. -/
def homOfM (X : VM k α β) (hX : IsHomM M N X) : HomSp (ofM M) (ofM N) :=
  ⟨fun i => Matrix.toLin' (X i), mem_HomSp.2 fun i j a => by
    apply LinearMap.ext; intro x
    change N ⟨i, j, a⟩ *ᵥ (X i *ᵥ x) = X j *ᵥ (M ⟨i, j, a⟩ *ᵥ x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hX ⟨i, j, a⟩]⟩

/-- The matrices of a homomorphism. -/
noncomputable def matOfHom (f : HomSp (ofM M) (ofM N)) : VM k α β := fun i =>
  LinearMap.toMatrix' (f.1 i : (Fin (α i) → k) →ₗ[k] (Fin (β i) → k))

lemma toLin'_matOfHom (f : HomSp (ofM M) (ofM N)) (i : Fin n) :
    Matrix.toLin' (matOfHom f i) = (f.1 i : (Fin (α i) → k) →ₗ[k] (Fin (β i) → k)) :=
  Matrix.toLin'_toMatrix' _

lemma isHomM_matOfHom (f : HomSp (ofM M) (ofM N)) : IsHomM M N (matOfHom f) := by
  intro p
  obtain ⟨i, j, a⟩ := p
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, toLin'_matOfHom, toLin'_matOfHom]
  exact (mem_HomSp.1 f.2 i j a).symm

lemma homOfM_matOfHom (f : HomSp (ofM M) (ofM N)) : homOfM (matOfHom f) (isHomM_matOfHom f) = f := by
  apply Subtype.ext; funext i
  exact toLin'_matOfHom f i

lemma matOfHom_homOfM (X : VM k α β) (hX : IsHomM M N X) : matOfHom (homOfM X hX) = X := by
  funext i; exact LinearMap.toMatrix'_toLin' _

lemma matOfHom_comp (g : HomSp (ofM N) (ofM P)) (f : HomSp (ofM M) (ofM N)) :
    matOfHom (HomSp.comp g f) = fun i => matOfHom g i * matOfHom f i := by
  funext i; exact LinearMap.toMatrix'_comp _ _

lemma matOfHom_id : matOfHom (HomSp.id (ofM M)) = fun _ => 1 := by
  funext i; exact LinearMap.toMatrix'_id

lemma matOfHom_zero : matOfHom (0 : HomSp (ofM M) (ofM N)) = 0 := by
  funext i; exact LinearMap.toMatrix'.map_zero

lemma matOfHom_injective : Function.Injective (matOfHom : HomSp (ofM M) (ofM N) → VM k α β) := by
  intro f g h
  rw [← homOfM_matOfHom f, ← homOfM_matOfHom g]
  congr 1

lemma matOfHom_add (f g : HomSp (ofM M) (ofM N)) : matOfHom (f + g) = matOfHom f + matOfHom g := by
  funext i; exact LinearMap.toMatrix'.map_add _ _

lemma matOfHom_sum {ι : Type*} (s : Finset ι) (f : ι → HomSp (ofM M) (ofM N)) :
    matOfHom (∑ t ∈ s, f t) = ∑ t ∈ s, matOfHom (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matOfHom_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, matOfHom_add, ih]

lemma isHomM_comp {X : VM k α β} {Y : VM k β γ} (hX : IsHomM M N X) (hY : IsHomM N P Y) :
    IsHomM M P (fun i => Y i * X i) := by
  intro p
  simp only
  rw [Matrix.mul_assoc, hX p, ← Matrix.mul_assoc, hY p, Matrix.mul_assoc]

lemma isHomM_one : IsHomM M M (fun _ => 1) := by
  intro p; simp

lemma isHomM_zero : IsHomM M N 0 := by
  intro p; simp

lemma isHomM_add {X Y : VM k α β} (hX : IsHomM M N X) (hY : IsHomM M N Y) : IsHomM M N (X + Y) := by
  intro p; simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add, hX p, hY p]

lemma isHomM_smul (c : k) {X : VM k α β} (hX : IsHomM M N X) : IsHomM M N (c • X) := by
  intro p; simp only [Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, hX p]

lemma isHomM_sum {ι : Type*} (s : Finset ι) {X : ι → VM k α β} (hX : ∀ t ∈ s, IsHomM M N (X t)) :
    IsHomM M N (∑ t ∈ s, X t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isHomM_zero : IsHomM M N 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomM_add (hX a (Finset.mem_insert_self a s))
      (ih fun t ht => hX t (Finset.mem_insert_of_mem ht))

end Hom

/-! ### Indecomposability and isomorphism in matrix terms -/

section Indec

variable {α β : Fin n → ℕ}

lemma isZero_ofM_iff (M : MR k B0 α) : (ofM M).IsZero ↔ α = 0 := by
  rw [isZero_iff_dimN, dimN_ofM]

/-- Indecomposability of a matrix representation. -/
theorem isIndec_ofM_iff (M : MR k B0 α) :
    IsIndec (ofM M) ↔ α ≠ 0 ∧ ∀ e : VM k α α, IsHomM M M e → (∀ i, e i * e i = e i) →
      e = 0 ∨ e = fun _ => 1 := by
  rw [isIndec_iff_idem, isZero_ofM_iff]
  refine and_congr Iff.rfl ⟨fun h e he hee => ?_, fun h e hee => ?_⟩
  · have h1 : HomSp.comp (homOfM e he) (homOfM e he) = homOfM e he := by
      apply matOfHom_injective
      rw [matOfHom_comp, matOfHom_homOfM]
      funext i; exact hee i
    rcases h (homOfM e he) h1 with h2 | h2
    · left
      have := congrArg matOfHom h2
      rwa [matOfHom_homOfM, matOfHom_zero] at this
    · right
      have := congrArg matOfHom h2
      rwa [matOfHom_homOfM, matOfHom_id] at this
  · have h1 : ∀ i, matOfHom e i * matOfHom e i = matOfHom e i := by
      intro i
      have := congrArg (fun f => matOfHom f i) hee
      simpa [matOfHom_comp] using this
    rcases h (matOfHom e) (isHomM_matOfHom e) h1 with h2 | h2
    · left; apply matOfHom_injective; rw [h2, matOfHom_zero]
    · right; apply matOfHom_injective; rw [h2, matOfHom_id]

/-- Isomorphism of matrix representations of the same dimension. -/
theorem iso_ofM_iff (M M' : MR k B0 α) :
    Nonempty (RepIso (ofM M) (ofM M')) ↔ ∃ g h : VM k α α, IsHomM M M' g ∧ IsHomM M' M h ∧
      (∀ i, h i * g i = 1) ∧ (∀ i, g i * h i = 1) := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨matOfHom φ.hom, matOfHom φ.symm.hom, isHomM_matOfHom _, isHomM_matOfHom _,
      fun i => ?_, fun i => ?_⟩
    · have : HomSp.comp φ.symm.hom φ.hom = HomSp.id (ofM M) := by
        apply Subtype.ext; funext i; apply LinearMap.ext; intro x
        exact (φ.e i).symm_apply_apply x
      have := congrArg (fun f => matOfHom f i) this
      simpa [matOfHom_comp, matOfHom_id] using this
    · have : HomSp.comp φ.hom φ.symm.hom = HomSp.id (ofM M') := by
        apply Subtype.ext; funext i; apply LinearMap.ext; intro x
        exact (φ.e i).apply_symm_apply x
      have := congrArg (fun f => matOfHom f i) this
      simpa [matOfHom_comp, matOfHom_id] using this
  · rintro ⟨g, h, hg, hh, hhg, hgh⟩
    refine ⟨⟨fun i => LinearEquiv.ofLinear (Matrix.toLin' (g i)) (Matrix.toLin' (h i)) ?_ ?_,
      fun i j a x => ?_⟩⟩
    · exact LinearMap.ext fun x => by
        change g i *ᵥ (h i *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hgh i, Matrix.one_mulVec]
    · exact LinearMap.ext fun x => by
        change h i *ᵥ (g i *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hhg i, Matrix.one_mulVec]
    · exact LinearMap.congr_fun (mem_HomSp.1 (homOfM g hg).2 i j a) x

/-- Every representation is isomorphic to a matrix representation. -/
theorem exists_ofM (V : Rep k B0) {α : Fin n → ℕ} (hα : dimN V = α) :
    ∃ M : MR k B0 α, Nonempty (RepIso V (ofM M)) := by
  subst hα
  have e : ∀ i, V.V i ≃ₗ[k] (Fin (dimN V i) → k) := fun i =>
    LinearEquiv.ofFinrankEq _ _ (Module.finrank_fin_fun k).symm
  refine ⟨fun p => LinearMap.toMatrix' ((e p.2.1 : _ →ₗ[k] _) ∘ₗ V.arr p.1 p.2.1 p.2.2 ∘ₗ
    ((e p.1).symm : _ →ₗ[k] _)), ⟨⟨e, fun i j a x => ?_⟩⟩⟩
  change Matrix.toLin' (LinearMap.toMatrix' _) (e i x) = _
  rw [Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

end Indec

/-! ### Base change along field homomorphisms -/

section Map

variable {L : Type} [Field L] (f : k →+* L) {α β γ : Fin n → ℕ}

/-- Base change of a matrix representation. -/
def MR.map (M : MR k B0 α) : MR L B0 α := fun p => (M p).map f

/-- Base change of vertexwise matrices. -/
def VM.map (X : VM k α β) : VM L α β := fun i => (X i).map f

lemma VM.map_mul (X : VM k α β) (Y : VM k β γ) (i : Fin n) :
    (Y i * X i).map f = VM.map f Y i * VM.map f X i := Matrix.map_mul

lemma IsHomM.map {M : MR k B0 α} {N : MR k B0 β} {X : VM k α β} (h : IsHomM M N X) :
    IsHomM (MR.map f M) (MR.map f N) (VM.map f X) := by
  intro p
  simp only [MR.map, VM.map, ← Matrix.map_mul, h p]

lemma VM.map_one : VM.map f (fun i => (1 : Matrix (Fin (α i)) (Fin (α i)) k)) = fun i => 1 := by
  funext i; exact Matrix.map_one _ f.map_zero f.map_one

lemma VM.map_zero : VM.map f (0 : VM k α β) = 0 := by
  funext i; exact Matrix.map_zero _ f.map_zero

lemma VM.map_injective : Function.Injective (VM.map (α := α) (β := β) f) := by
  intro X Y h
  funext i a b
  have := congrFun (congrFun (congrFun h i) a) b
  exact f.injective this

/-- Isomorphism is preserved by base change. -/
theorem iso_map {M M' : MR k B0 α} (h : Nonempty (RepIso (ofM M) (ofM M'))) :
    Nonempty (RepIso (ofM (MR.map f M)) (ofM (MR.map f M'))) := by
  obtain ⟨g, h', hg, hh, hhg, hgh⟩ := (iso_ofM_iff M M').1 h
  refine (iso_ofM_iff _ _).2 ⟨VM.map f g, VM.map f h', hg.map f, hh.map f, fun i => ?_, fun i => ?_⟩
  · rw [← VM.map_mul, hhg i]; exact Matrix.map_one _ f.map_zero f.map_one
  · rw [← VM.map_mul, hgh i]; exact Matrix.map_one _ f.map_zero f.map_one

/-- Isomorphism of possibly differently typed dimension vectors. -/
theorem iso_map' {α' : Fin n → ℕ} {M : MR k B0 α} {M' : MR k B0 α'}
    (h : Nonempty (RepIso (ofM M) (ofM M'))) :
    Nonempty (RepIso (ofM (MR.map f M)) (ofM (MR.map f M'))) := by
  have hα : α = α' := (dimN_ofM M).symm.trans ((dimN_of_iso h.some).trans (dimN_ofM M'))
  subst hα
  exact iso_map f h

/-- If the base change is indecomposable, so is the representation. -/
theorem isIndec_of_map {M : MR k B0 α} (h : IsIndec (ofM (MR.map f M))) : IsIndec (ofM M) := by
  rw [isIndec_ofM_iff] at h ⊢
  refine ⟨h.1, fun e he hee => ?_⟩
  rcases h.2 (VM.map f e) (he.map f) (fun i => by rw [← VM.map_mul, hee i]; rfl) with h2 | h2
  · left; apply VM.map_injective f; rw [h2, VM.map_zero]
  · right; apply VM.map_injective f; rw [h2, VM.map_one]

lemma MR.map_map {L' : Type} [Field L'] (g : L →+* L') (M : MR k B0 α) :
    MR.map g (MR.map f M) = MR.map (g.comp f) M := by
  funext p; simp [MR.map, Matrix.map_map]

lemma VM.map_map {L' : Type} [Field L'] (g : L →+* L') (X : VM k α β) :
    VM.map g (VM.map f X) = VM.map (g.comp f) X := by
  funext i; simp [VM.map, Matrix.map_map]

end Map

section Aut

variable (σ : k ≃+* k) {α : Fin n → ℕ}

lemma MR.map_symm (M : MR k B0 α) :
    MR.map (σ.symm : k →+* k) (MR.map (σ : k →+* k) M) = M := by
  rw [MR.map_map]
  funext p; ext a b; simp [MR.map]

/-- Indecomposability is invariant under field automorphisms. -/
theorem isIndec_map_aut_iff (M : MR k B0 α) : IsIndec (ofM (MR.map (σ : k →+* k) M)) ↔ IsIndec (ofM M) := by
  refine ⟨isIndec_of_map _, fun h => ?_⟩
  apply isIndec_of_map (σ.symm : k →+* k)
  rwa [MR.map_symm]

end Aut

end QuiverMutation.KacThm

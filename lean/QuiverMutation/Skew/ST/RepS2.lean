import QuiverMutation.Skew.ST.RepS
import QuiverMutation.ST.Rep

/-!
# Morphisms, short exact sequences and functoriality of Ringel's complex for species (SKEW, M1)

The species version of the second part of `ST/Rep.lean`:

* morphisms `HomSpS X Y` (families `f i : Xᵢ →ₗ[F i] Yᵢ` with `Y_p ∘ (1 ⊗ f_{src p}) = f_{tgt p} ∘ X_p`),
  identity, composition, bilinear composition `HomSpS.compL`;
* short exact sequences `SESS A B C` (vertexwise);
* pre- and postcomposition in both degrees of Ringel's complex, commuting with `δ` (`delta_comp_postC0S`,
  `delta_comp_preC0S`), and the induced maps on `Hom` and `Ext¹`;
* exactness of the rows (`SESS.postC0_exact`, …, `SESS.preC1_exact`): for degree `1` of the contravariant row this
  uses that `E p ⊗[F (src p)] -` is exact (right exactness of `⊗`, and flatness of the vector space `E p`);
* `SESS.dimv_eq`: dimension vectors are additive.

The generic linear-algebra lemmas (`ST.postcomp_exact`, `ST.precomp_exact`, …) are reused from `ST/Rep.lean`,
applied over the vertex fields.
-/

namespace QuiverMutation.Skew

open Module TensorProduct

variable {n : ℕ} {k : Type} [Field k] {S : SpeciesS k n}

/-! ### `1 ⊗ f` as a function -/

section Tens

variable (p : S.Arr) {M N P : Type} [AddCommGroup M] [Module (S.F (S.src p)) M]
  [AddCommGroup N] [Module (S.F (S.src p)) N] [AddCommGroup P] [Module (S.F (S.src p)) P]

lemma tens1_coe (f : M →ₗ[S.F (S.src p)] N) : ⇑(tens1 p f) = ⇑(LinearMap.lTensor (S.E p) f) := by
  funext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e m => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

@[simp] lemma tens1_id : tens1 p (LinearMap.id : M →ₗ[S.F (S.src p)] M) = LinearMap.id := by
  apply LinearMap.coe_injective
  rw [tens1_coe, LinearMap.lTensor_id]; rfl

lemma tens1_comp (g : N →ₗ[S.F (S.src p)] P) (f : M →ₗ[S.F (S.src p)] N) :
    tens1 p (g ∘ₗ f) = tens1 p g ∘ₗ tens1 p f := by
  apply LinearMap.coe_injective
  rw [LinearMap.coe_comp, tens1_coe, tens1_coe, tens1_coe, LinearMap.lTensor_comp, LinearMap.coe_comp]

lemma tens1_injective {f : M →ₗ[S.F (S.src p)] N} (hf : Function.Injective f) :
    Function.Injective (tens1 p f) := by
  rw [tens1_coe]; exact Module.Flat.lTensor_preserves_injective_linearMap f hf

lemma tens1_surjective {g : N →ₗ[S.F (S.src p)] P} (hg : Function.Surjective g) :
    Function.Surjective (tens1 p g) := by
  rw [tens1_coe]; exact LinearMap.lTensor_surjective _ hg

lemma tens1_exact {f : M →ₗ[S.F (S.src p)] N} {g : N →ₗ[S.F (S.src p)] P}
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact (tens1 p f) (tens1 p g) := by
  rw [tens1_coe, tens1_coe]; exact lTensor_exact _ hfg hg

end Tens

/-! ### Morphisms -/

@[simp] lemma deltaS_apply (X Y : RepS S) (f : C0S X Y) (p : S.Arr) :
    deltaS X Y f p = Y.arr p ∘ₗ tens1 p (f (S.src p)) - f (S.tgt p) ∘ₗ X.arr p := rfl

lemma mem_HomSpS {X Y : RepS S} {f : C0S X Y} :
    f ∈ HomSpS X Y ↔ ∀ p, Y.arr p ∘ₗ tens1 p (f (S.src p)) = f (S.tgt p) ∘ₗ X.arr p := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h p; exact sub_eq_zero.1 (congrFun h p)
  · intro h; funext p; exact sub_eq_zero.2 (h p)

/-- The naturality square of a morphism, applied to a vector. -/
lemma HomSpS.comm {X Y : RepS S} (f : HomSpS X Y) (p : S.Arr)
    (x : S.E p ⊗[S.F (S.src p)] X.V (S.src p)) :
    Y.arr p (tens1 p (f.1 (S.src p)) x) = f.1 (S.tgt p) (X.arr p x) :=
  LinearMap.congr_fun (mem_HomSpS.1 f.2 p) x

/-- The identity morphism. -/
noncomputable def HomSpS.id (X : RepS S) : HomSpS X X :=
  ⟨fun _ => LinearMap.id, mem_HomSpS.2 fun p => by rw [tens1_id]; rfl⟩

@[simp] lemma HomSpS.id_apply (X : RepS S) (i : Fin n) : (HomSpS.id X).1 i = LinearMap.id := rfl

/-- Composition `g ∘ f` of morphisms. -/
noncomputable def HomSpS.comp {X Y Z : RepS S} (g : HomSpS Y Z) (f : HomSpS X Y) : HomSpS X Z :=
  ⟨fun i => g.1 i ∘ₗ f.1 i, mem_HomSpS.2 fun p => by
    rw [tens1_comp, ← LinearMap.comp_assoc, mem_HomSpS.1 g.2, LinearMap.comp_assoc, mem_HomSpS.1 f.2,
      LinearMap.comp_assoc]⟩

@[simp] lemma HomSpS.comp_apply {X Y Z : RepS S} (g : HomSpS Y Z) (f : HomSpS X Y) (i : Fin n) :
    (HomSpS.comp g f).1 i = g.1 i ∘ₗ f.1 i := rfl

lemma HomSpS.comp_id {X Y : RepS S} (f : HomSpS X Y) : HomSpS.comp f (HomSpS.id X) = f := rfl

lemma HomSpS.id_comp {X Y : RepS S} (f : HomSpS X Y) : HomSpS.comp (HomSpS.id Y) f = f := rfl

lemma HomSpS.comp_assoc {W X Y Z : RepS S} (h : HomSpS Y Z) (g : HomSpS X Y) (f : HomSpS W X) :
    HomSpS.comp (HomSpS.comp h g) f = HomSpS.comp h (HomSpS.comp g f) := rfl

/-- Composition is `k`-bilinear. -/
noncomputable def HomSpS.compL (X Y Z : RepS S) : HomSpS Y Z →ₗ[k] HomSpS X Y →ₗ[k] HomSpS X Z :=
  LinearMap.mk₂ k HomSpS.comp
    (fun g g' f => by ext i x; simp [HomSpS.comp])
    (fun c g f => by ext i x; simp [HomSpS.comp])
    (fun g f f' => by ext i x; simp [HomSpS.comp])
    (fun c g f => by ext i x; simp [HomSpS.comp])

@[simp] lemma HomSpS.compL_apply {X Y Z : RepS S} (g : HomSpS Y Z) (f : HomSpS X Y) :
    HomSpS.compL X Y Z g f = HomSpS.comp g f := rfl

/-! ### Short exact sequences -/

/-- A short exact sequence `0 → A → B → C → 0`, vertexwise. -/
structure SESS (A B C : RepS S) where
  f : HomSpS A B
  g : HomSpS B C
  inj : ∀ i, Function.Injective (f.1 i)
  surj : ∀ i, Function.Surjective (g.1 i)
  exact : ∀ i, Function.Exact (f.1 i) (g.1 i)

/-! ### Functoriality of Ringel's complex -/

section Functoriality

variable (X : RepS S) {Y Z : RepS S}

/-- Postcomposition in degree `0`. -/
def postC0S (φ : C0S Y Z) : C0S X Y →ₗ[k] C0S X Z where
  toFun f i := φ i ∘ₗ f i
  map_add' f g := by ext i x; simp
  map_smul' c f := by ext i x; simp

/-- Postcomposition in degree `1`. -/
def postC1S (φ : C0S Y Z) : C1S X Y →ₗ[k] C1S X Z where
  toFun h p := φ (S.tgt p) ∘ₗ h p
  map_add' f g := by ext p x; simp
  map_smul' c f := by ext p x; simp

@[simp] lemma postC0S_apply (φ : C0S Y Z) (f : C0S X Y) (i : Fin n) :
    postC0S X φ f i = φ i ∘ₗ f i := rfl

@[simp] lemma postC1S_apply (φ : C0S Y Z) (h : C1S X Y) (p : S.Arr) :
    postC1S X φ h p = φ (S.tgt p) ∘ₗ h p := rfl

lemma delta_comp_postC0S {φ : C0S Y Z} (hφ : φ ∈ HomSpS Y Z) :
    deltaS X Z ∘ₗ postC0S X φ = postC1S X φ ∘ₗ deltaS X Y := by
  refine LinearMap.ext fun f => funext fun p => ?_
  change Z.arr p ∘ₗ tens1 p (φ (S.src p) ∘ₗ f (S.src p)) - (φ (S.tgt p) ∘ₗ f (S.tgt p)) ∘ₗ X.arr p =
    φ (S.tgt p) ∘ₗ (Y.arr p ∘ₗ tens1 p (f (S.src p)) - f (S.tgt p) ∘ₗ X.arr p)
  rw [tens1_comp, ← LinearMap.comp_assoc, mem_HomSpS.1 hφ p, LinearMap.comp_sub]
  rfl

/-- `Hom(X, -)` on morphisms. -/
noncomputable def homPostS (φ : HomSpS Y Z) : HomSpS X Y →ₗ[k] HomSpS X Z :=
  (postC0S X φ.1).restrict fun f hf => by
    rw [LinearMap.mem_ker] at hf ⊢
    rw [← LinearMap.comp_apply, delta_comp_postC0S X φ.2, LinearMap.comp_apply, hf, map_zero]

@[simp] lemma homPostS_apply (φ : HomSpS Y Z) (f : HomSpS X Y) :
    homPostS X φ f = HomSpS.comp φ f := rfl

/-- `Ext¹(X, -)` on morphisms. -/
noncomputable def extPostS (φ : HomSpS Y Z) : ExtSpS X Y →ₗ[k] ExtSpS X Z :=
  Submodule.mapQ _ _ (postC1S X φ.1) fun h hh => by
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hh
    rw [Submodule.mem_comap, ← LinearMap.comp_apply, ← delta_comp_postC0S X φ.2]
    exact LinearMap.mem_range_self _ _

@[simp] lemma extPostS_mk (φ : HomSpS Y Z) (h : C1S X Y) :
    extPostS X φ (Submodule.Quotient.mk h) = Submodule.Quotient.mk (postC1S X φ.1 h) := rfl

end Functoriality

section FunctorialityPre

variable (Y : RepS S) {W X : RepS S}

/-- Precomposition in degree `0`. -/
def preC0S (ψ : C0S W X) : C0S X Y →ₗ[k] C0S W Y where
  toFun f i := f i ∘ₗ ψ i
  map_add' f g := by ext i x; simp
  map_smul' c f := by ext i x; simp

/-- Precomposition in degree `1`: `h ↦ h ∘ (1 ⊗ ψ_{src p})`. -/
noncomputable def preC1S (ψ : C0S W X) : C1S X Y →ₗ[k] C1S W Y where
  toFun h p := h p ∘ₗ tens1 p (ψ (S.src p))
  map_add' f g := by ext p x; simp
  map_smul' c f := by ext p x; simp

@[simp] lemma preC0S_apply (ψ : C0S W X) (f : C0S X Y) (i : Fin n) :
    preC0S Y ψ f i = f i ∘ₗ ψ i := rfl

@[simp] lemma preC1S_apply (ψ : C0S W X) (h : C1S X Y) (p : S.Arr) :
    preC1S Y ψ h p = h p ∘ₗ tens1 p (ψ (S.src p)) := rfl

lemma delta_comp_preC0S {ψ : C0S W X} (hψ : ψ ∈ HomSpS W X) :
    deltaS W Y ∘ₗ preC0S Y ψ = preC1S Y ψ ∘ₗ deltaS X Y := by
  refine LinearMap.ext fun f => funext fun p => ?_
  change Y.arr p ∘ₗ tens1 p (f (S.src p) ∘ₗ ψ (S.src p)) - (f (S.tgt p) ∘ₗ ψ (S.tgt p)) ∘ₗ W.arr p =
    (Y.arr p ∘ₗ tens1 p (f (S.src p)) - f (S.tgt p) ∘ₗ X.arr p) ∘ₗ tens1 p (ψ (S.src p))
  rw [tens1_comp, LinearMap.comp_assoc, ← mem_HomSpS.1 hψ p, LinearMap.sub_comp]
  rfl

/-- `Hom(-, Y)` on morphisms. -/
noncomputable def homPreS (ψ : HomSpS W X) : HomSpS X Y →ₗ[k] HomSpS W Y :=
  (preC0S Y ψ.1).restrict fun f hf => by
    rw [LinearMap.mem_ker] at hf ⊢
    rw [← LinearMap.comp_apply, delta_comp_preC0S Y ψ.2, LinearMap.comp_apply, hf, map_zero]

@[simp] lemma homPreS_apply (ψ : HomSpS W X) (f : HomSpS X Y) :
    homPreS Y ψ f = HomSpS.comp f ψ := rfl

/-- `Ext¹(-, Y)` on morphisms. -/
noncomputable def extPreS (ψ : HomSpS W X) : ExtSpS X Y →ₗ[k] ExtSpS W Y :=
  Submodule.mapQ _ _ (preC1S Y ψ.1) fun h hh => by
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.1 hh
    rw [Submodule.mem_comap, ← LinearMap.comp_apply, ← delta_comp_preC0S Y ψ.2]
    exact LinearMap.mem_range_self _ _

@[simp] lemma extPreS_mk (ψ : HomSpS W X) (h : C1S X Y) :
    extPreS Y ψ (Submodule.Quotient.mk h) = Submodule.Quotient.mk (preC1S Y ψ.1 h) := rfl

end FunctorialityPre

/-! ### Exactness of the rows of Ringel's complex -/

section Rows

variable {A B C : RepS S} (E : SESS A B C)

lemma SESS.postC0_injective (X : RepS S) : Function.Injective (postC0S X E.f.1) :=
  Function.Injective.piMap fun i => ST.postcomp_injective (E.inj i)

lemma SESS.postC0_exact (X : RepS S) : Function.Exact (postC0S X E.f.1) (postC0S X E.g.1) :=
  ST.exact_piMap fun i => ST.postcomp_exact (E.inj i) (E.exact i)

lemma SESS.postC0_surjective (X : RepS S) : Function.Surjective (postC0S X E.g.1) :=
  Function.Surjective.piMap fun i => ST.postcomp_surjective (E.surj i)

lemma SESS.postC1_injective (X : RepS S) : Function.Injective (postC1S X E.f.1) :=
  Function.Injective.piMap fun p => ST.postcomp_injective (E.inj (S.tgt p))

lemma SESS.postC1_exact (X : RepS S) : Function.Exact (postC1S X E.f.1) (postC1S X E.g.1) :=
  ST.exact_piMap fun p => ST.postcomp_exact (E.inj (S.tgt p)) (E.exact (S.tgt p))

lemma SESS.postC1_surjective (X : RepS S) : Function.Surjective (postC1S X E.g.1) :=
  Function.Surjective.piMap fun p => ST.postcomp_surjective (E.surj (S.tgt p))

lemma SESS.preC0_injective (Y : RepS S) : Function.Injective (preC0S Y E.g.1) :=
  Function.Injective.piMap fun i => ST.precomp_injective (E.surj i)

lemma SESS.preC0_exact (Y : RepS S) : Function.Exact (preC0S Y E.g.1) (preC0S Y E.f.1) :=
  ST.exact_piMap fun i => ST.precomp_exact (E.surj i) (E.exact i)

lemma SESS.preC0_surjective (Y : RepS S) : Function.Surjective (preC0S Y E.f.1) :=
  Function.Surjective.piMap fun i => ST.precomp_surjective (E.inj i)

lemma SESS.preC1_injective (Y : RepS S) : Function.Injective (preC1S Y E.g.1) :=
  Function.Injective.piMap fun p => ST.precomp_injective (tens1_surjective p (E.surj (S.src p)))

lemma SESS.preC1_exact (Y : RepS S) : Function.Exact (preC1S Y E.g.1) (preC1S Y E.f.1) :=
  ST.exact_piMap fun p => ST.precomp_exact (tens1_surjective p (E.surj (S.src p)))
    (tens1_exact p (E.exact (S.src p)) (E.surj (S.src p)))

lemma SESS.preC1_surjective (Y : RepS S) : Function.Surjective (preC1S Y E.f.1) :=
  Function.Surjective.piMap fun p => ST.precomp_surjective (tens1_injective p (E.inj (S.src p)))

/-- Dimension vectors are additive on short exact sequences. -/
theorem SESS.dimv_eq (E : SESS A B C) : B.dimv = A.dimv + C.dimv := by
  funext i
  have h1 := LinearMap.finrank_range_add_finrank_ker (E.g.1 i)
  rw [LinearMap.range_eq_top.2 (E.surj i), finrank_top, (E.exact i).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (E.inj i)] at h1
  simp only [RepS.dimv, Pi.add_apply]
  omega

end Rows

end QuiverMutation.Skew

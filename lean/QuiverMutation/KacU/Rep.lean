import QuiverMutation.KacU.Mat

/-!
# Kac's theorem for fields in every universe, part 2: representations

`URep K B0` is the universe-polymorphic copy of `ST.Rep` (`ST/Rep.lean`): for a field `K : Type u`, a
finite-dimensional representation of the quiver of `B0` (`(B0 i j).toNat` arrows `i → j`) with spaces in
`Type u`. (Spaces in a smaller universe would not do: a large field has no nonzero vector spaces there.)
`URepIso`, `URep.sum`, `URep.IsZero`, `UIsIndec` copy `RepIso`, `Rep.sum`, `Rep.IsZero`, `Gabriel.IsIndec`
(the literature definition: nonzero, and every decomposition `V ≅ X ⊕ Y` has `X = 0` or `Y = 0`).

* `uisIndec_iff_idem`: `UIsIndec V ↔ V ≠ 0 ∧` the only idempotent endomorphisms are `0, 1`;
* `uisIndec_ofMU_iff`, `iso_ofMU_iff`, `exists_ofMU`: the bridge to matrix representations (`KacU/Mat.lean`);
* `kac_theorem_rep`: **Kac's theorem** over every algebraically closed field `K : Type u`.
-/

universe u

namespace QuiverMutation.KacU

open Module Matrix ST Gabriel KacThm

variable {n : ℕ} {B0 : Mat n}

/-- A finite-dimensional representation of the quiver of `B0` over `K : Type u`, spaces in `Type u`. -/
structure URep (K : Type u) [Field K] (B0 : Mat n) where
  /-- The space at vertex `i`. -/
  V : Fin n → Type u
  [acg : ∀ i, AddCommGroup (V i)]
  [mod : ∀ i, Module K (V i)]
  [fd : ∀ i, FiniteDimensional K (V i)]
  /-- The linear map of the `a`-th arrow `i → j`. -/
  arr : ∀ i j : Fin n, Fin (B0 i j).toNat → V i →ₗ[K] V j

attribute [instance] URep.acg URep.mod URep.fd

variable {K : Type u} [Field K]

/-- The dimension vector (in `ℕ`). -/
noncomputable def URep.dimN (X : URep K B0) : Fin n → ℕ := fun i => finrank K (X.V i)

/-- The dimension vector (in `ℤ`). -/
noncomputable def URep.dimv (X : URep K B0) : Vec n := fun i => (finrank K (X.V i) : ℤ)

lemma URep.dimv_eq (X : URep K B0) : X.dimv = toZ X.dimN := rfl

/-- The zero representation (dimension vector `0`). -/
def URep.IsZero (X : URep K B0) : Prop := X.dimv = 0

lemma URep.isZero_iff (X : URep K B0) : X.IsZero ↔ ∀ i, Subsingleton (X.V i) := by
  unfold URep.IsZero URep.dimv
  constructor
  · intro h i
    have := congrFun h i
    simp only [Pi.zero_apply, Nat.cast_eq_zero] at this
    exact Module.finrank_zero_iff.1 this
  · intro h; funext i
    simp only [Pi.zero_apply, Nat.cast_eq_zero]
    exact Module.finrank_zero_iff.2 (h i)

/-- An isomorphism of representations: vertexwise linear equivalences commuting with the arrows. -/
structure URepIso (X Y : URep K B0) where
  /-- The linear equivalence at vertex `i`. -/
  e : ∀ i, X.V i ≃ₗ[K] Y.V i
  comm : ∀ i j (a : Fin (B0 i j).toNat) (x : X.V i), Y.arr i j a (e i x) = e j (X.arr i j a x)

/-- The identity isomorphism. -/
def URepIso.refl (X : URep K B0) : URepIso X X := ⟨fun _ => LinearEquiv.refl K _, fun _ _ _ _ => rfl⟩

/-- The inverse isomorphism. -/
def URepIso.symm {X Y : URep K B0} (φ : URepIso X Y) : URepIso Y X where
  e i := (φ.e i).symm
  comm i j a y := by
    apply (φ.e j).injective
    rw [LinearEquiv.apply_symm_apply, ← φ.comm, LinearEquiv.apply_symm_apply]

/-- Composition of isomorphisms. -/
def URepIso.trans {X Y Z : URep K B0} (φ : URepIso X Y) (ψ : URepIso Y Z) : URepIso X Z where
  e i := (φ.e i).trans (ψ.e i)
  comm i j a x := by
    simp only [LinearEquiv.trans_apply]
    rw [ψ.comm, φ.comm]

lemma URepIso.dimN_eq {X Y : URep K B0} (φ : URepIso X Y) : X.dimN = Y.dimN :=
  funext fun i => (φ.e i).finrank_eq

/-- Direct sum of representations. -/
abbrev URep.sum (X Y : URep K B0) : URep K B0 where
  V i := X.V i × Y.V i
  arr i j a := LinearMap.prodMap (X.arr i j a) (Y.arr i j a)

/-- **Indecomposable** representation: nonzero, and not isomorphic to a direct sum of two nonzero
representations (`Gabriel.IsIndec`). -/
def UIsIndec (V : URep K B0) : Prop :=
  ¬ V.IsZero ∧ ∀ X Y : URep K B0, URepIso V (X.sum Y) → X.IsZero ∨ Y.IsZero

/-- The only idempotent endomorphisms are `0` and `1`. -/
def UIdemTriv (X : URep K B0) : Prop :=
  ∀ e : ∀ i, X.V i →ₗ[K] X.V i, (∀ i j a x, X.arr i j a (e i x) = e j (X.arr i j a x)) →
    (∀ i x, e i (e i x) = e i x) → (∀ i x, e i x = 0) ∨ (∀ i x, e i x = x)

/-! ### Indecomposable iff only trivial idempotents -/

section Idem

variable {X : URep K B0} (e : ∀ i, X.V i →ₗ[K] X.V i)
  (hc : ∀ i j a x, X.arr i j a (e i x) = e j (X.arr i j a x)) (he : ∀ i x, e i (e i x) = e i x)

include hc in
/-- The image subrepresentation of a commuting endomorphism. -/
abbrev imU : URep K B0 where
  V i := LinearMap.range (e i)
  arr i j a := (X.arr i j a).restrict fun x hx => by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨X.arr i j a y, (hc i j a y).symm⟩

include hc in
/-- The kernel subrepresentation of a commuting endomorphism. -/
abbrev kerU : URep K B0 where
  V i := LinearMap.ker (e i)
  arr i j a := (X.arr i j a).restrict fun x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hc, hx, map_zero]

include he in
/-- `X ≅ im e ⊕ ker e` for an idempotent `e`. -/
def idemSplitU : URepIso X ((imU e hc).sum (kerU e hc)) where
  e i :=
    { toFun := fun x => (⟨e i x, LinearMap.mem_range_self _ x⟩,
        ⟨x - e i x, by rw [LinearMap.mem_ker, map_sub, he, sub_self]⟩)
      invFun := fun p => ((p.1 : LinearMap.range (e i)) : X.V i) + ((p.2 : LinearMap.ker (e i)) : X.V i)
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact map_add _ _ _
        · change (x + y) - e i (x + y) = (x - e i x) + (y - e i y)
          rw [map_add]; abel
      map_smul' := fun c x => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact map_smul _ _ _
        · change c • x - e i (c • x) = c • (x - e i x)
          rw [map_smul, smul_sub]
      left_inv := fun x => by simp
      right_inv := fun p => by
        obtain ⟨⟨_, y, rfl⟩, ⟨z, hz⟩⟩ := p
        rw [LinearMap.mem_ker] at hz
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp [he, hz]
        · simp [he, hz] }
  comm i j a x := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact hc i j a x
    · change X.arr i j a (x - e i x) = X.arr i j a x - e j (X.arr i j a x)
      rw [map_sub, hc]

end Idem

/-- Indecomposable iff nonzero with only trivial idempotent endomorphisms. -/
theorem uisIndec_iff_idem (X : URep K B0) : UIsIndec X ↔ ¬ X.IsZero ∧ UIdemTriv X := by
  refine and_congr Iff.rfl ⟨fun h e hc he => ?_, fun h Y Z φ => ?_⟩
  · rcases h _ _ (idemSplitU e hc he) with h0 | h0 <;> rw [URep.isZero_iff] at h0
    · left; intro i x
      have := (h0 i).elim (⟨e i x, LinearMap.mem_range_self _ x⟩ : LinearMap.range (e i)) 0
      exact congrArg Subtype.val this
    · right; intro i x
      have h1 : (⟨x - e i x, by rw [LinearMap.mem_ker, map_sub, he, sub_self]⟩ :
          LinearMap.ker (e i)) = 0 := (h0 i).elim _ _
      have := congrArg Subtype.val h1
      simp only [ZeroMemClass.coe_zero] at this
      exact (sub_eq_zero.1 this).symm
  · -- the projection onto `Y` is idempotent
    let p : ∀ i, X.V i →ₗ[K] X.V i := fun i =>
      ((φ.e i).symm : _ →ₗ[K] _) ∘ₗ (LinearMap.inl K (Y.V i) (Z.V i) ∘ₗ LinearMap.fst K (Y.V i) (Z.V i)) ∘ₗ
        ((φ.e i) : _ →ₗ[K] _)
    have hp : ∀ i x, p i x = (φ.e i).symm ((φ.e i x).1, 0) := fun i x => rfl
    have hsymm : ∀ i j a (q : (Y.sum Z).V i),
        X.arr i j a ((φ.e i).symm q) = (φ.e j).symm ((Y.sum Z).arr i j a q) := fun i j a q =>
      φ.symm.comm i j a q
    have hc : ∀ i j a x, X.arr i j a (p i x) = p j (X.arr i j a x) := by
      intro i j a x
      rw [hp, hp, hsymm, ← φ.comm]
      congr 1
      ext <;> simp
    have he : ∀ i x, p i (p i x) = p i x := by
      intro i x
      rw [hp, hp, LinearEquiv.apply_symm_apply]
    rcases h p hc he with h0 | h1
    · left
      rw [URep.isZero_iff]
      refine fun i => ⟨fun y y' => ?_⟩
      have key : ∀ y : Y.V i, y = 0 := fun y => by
        have := h0 i ((φ.e i).symm (y, 0))
        rw [hp, LinearEquiv.apply_symm_apply, LinearEquiv.map_eq_zero_iff] at this
        exact congrArg Prod.fst this
      rw [key y, key y']
    · right
      rw [URep.isZero_iff]
      refine fun i => ⟨fun z z' => ?_⟩
      have key : ∀ z : Z.V i, z = 0 := fun z => by
        have := h1 i ((φ.e i).symm (0, z))
        rw [hp, LinearEquiv.apply_symm_apply] at this
        have := congrArg (φ.e i) this
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
        exact (congrArg Prod.snd this).symm
      rw [key z, key z']

lemma URep.isZero_of_iso {X Y : URep K B0} (φ : URepIso X Y) (h : X.IsZero) : Y.IsZero := by
  rw [URep.isZero_iff] at h ⊢
  exact fun i => (φ.e i).symm.injective.subsingleton

lemma uidemTriv_of_iso {X Y : URep K B0} (φ : URepIso X Y) (h : UIdemTriv X) : UIdemTriv Y := by
  intro e hc he
  let e' : ∀ i, X.V i →ₗ[K] X.V i := fun i =>
    ((φ.e i).symm : _ →ₗ[K] _) ∘ₗ e i ∘ₗ ((φ.e i) : _ →ₗ[K] _)
  have he' : ∀ i x, e' i x = (φ.e i).symm (e i (φ.e i x)) := fun i x => rfl
  have hc' : ∀ i j a x, X.arr i j a (e' i x) = e' j (X.arr i j a x) := by
    intro i j a x
    rw [he', he', ← φ.comm, ← hc]
    exact φ.symm.comm i j a _
  have hee : ∀ i x, e' i (e' i x) = e' i x := by
    intro i x; rw [he', he', LinearEquiv.apply_symm_apply, he]
  rcases h e' hc' hee with h0 | h1
  · left; intro i y
    have := h0 i ((φ.e i).symm y)
    rwa [he', LinearEquiv.apply_symm_apply, LinearEquiv.map_eq_zero_iff] at this
  · right; intro i y
    have := congrArg (φ.e i) (h1 i ((φ.e i).symm y))
    rwa [he', LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this

lemma UIsIndec.of_iso {X Y : URep K B0} (φ : URepIso X Y) (h : UIsIndec X) : UIsIndec Y := by
  rw [uisIndec_iff_idem] at h ⊢
  exact ⟨fun hY => h.1 (URep.isZero_of_iso φ.symm hY), uidemTriv_of_iso φ h.2⟩

/-! ### Matrix representations -/

/-- The representation with arrow matrices `M`. -/
abbrev ofMU {α : Fin n → ℕ} (M : UMR K B0 α) : URep K B0 where
  V i := Fin (α i) → K
  arr i j a := Matrix.toLin' (M ⟨i, j, a⟩)

lemma dimN_ofMU {α : Fin n → ℕ} (M : UMR K B0 α) : (ofMU M).dimN = α :=
  funext fun _ => Module.finrank_fin_fun K

lemma isZero_ofMU_iff {α : Fin n → ℕ} (M : UMR K B0 α) : (ofMU M).IsZero ↔ α = 0 := by
  rw [URep.IsZero, URep.dimv_eq, dimN_ofMU]
  exact ⟨fun h => toZ_injective h, fun h => by rw [h]; rfl⟩

lemma uidemTriv_ofMU_iff {α : Fin n → ℕ} (M : UMR K B0 α) :
    UIdemTriv (ofMU M) ↔ ∀ e : UVM K α α, UIsHomM M M e → (∀ i, e i * e i = e i) →
      e = 0 ∨ e = fun _ => 1 := by
  constructor
  · intro h E hE hEE
    have hc : ∀ i j a x, (ofMU M).arr i j a (Matrix.toLin' (E i) x) =
        Matrix.toLin' (E j) ((ofMU M).arr i j a x) := by
      intro i j a x
      change M ⟨i, j, a⟩ *ᵥ (E i *ᵥ x) = E j *ᵥ (M ⟨i, j, a⟩ *ᵥ x)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hE ⟨i, j, a⟩]
    have he : ∀ i x, Matrix.toLin' (E i) (Matrix.toLin' (E i) x) = Matrix.toLin' (E i) x := by
      intro i x
      change E i *ᵥ (E i *ᵥ x) = E i *ᵥ x
      rw [Matrix.mulVec_mulVec, hEE]
    rcases h (fun i => Matrix.toLin' (E i)) hc he with h0 | h1
    · left; funext i
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun x => ?_
      have := h0 i x
      simp only at this
      rw [this]; simp
    · right; funext i
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun x => ?_
      have := h1 i x
      simp only at this
      rw [this]; simp
  · intro h e hc he
    have hE : UIsHomM M M (fun i => LinearMap.toMatrix' (e i)) := by
      rintro ⟨i, j, a⟩
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun x => ?_
      simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix']
      exact (hc i j a x).symm
    have hEE : ∀ i, LinearMap.toMatrix' (e i) * LinearMap.toMatrix' (e i) = LinearMap.toMatrix' (e i) := by
      intro i
      rw [← LinearMap.toMatrix'_comp]
      congr 1
      refine LinearMap.ext fun x => ?_
      exact he i x
    rcases h _ hE hEE with h0 | h1
    · left; intro i x
      have := congrFun h0 i
      have h2 : e i = 0 := by
        apply LinearMap.toMatrix'.injective; simpa using this
      rw [h2]; rfl
    · right; intro i x
      have := congrFun h1 i
      have h2 : e i = LinearMap.id := by
        apply LinearMap.toMatrix'.injective; rw [LinearMap.toMatrix'_id]; exact this
      rw [h2]; rfl

/-- Indecomposability of a matrix representation. -/
theorem uisIndec_ofMU_iff {α : Fin n → ℕ} (M : UMR K B0 α) : UIsIndec (ofMU M) ↔ IndecM M := by
  rw [uisIndec_iff_idem, isZero_ofMU_iff, uidemTriv_ofMU_iff]
  rfl

/-- Isomorphism of matrix representations of the same dimension. -/
theorem iso_ofMU_iff {α : Fin n → ℕ} (M M' : UMR K B0 α) :
    Nonempty (URepIso (ofMU M) (ofMU M')) ↔ IsoM M M' := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨fun i => LinearMap.toMatrix' (φ.e i : _ →ₗ[K] _),
      fun i => LinearMap.toMatrix' ((φ.e i).symm : _ →ₗ[K] _), ?_, ?_, fun i => ?_, fun i => ?_⟩
    · rintro ⟨i, j, a⟩
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun x => ?_
      simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix']
      exact (φ.comm i j a x).symm
    · rintro ⟨i, j, a⟩
      apply Matrix.toLin'.injective
      refine LinearMap.ext fun x => ?_
      simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix']
      exact (φ.symm.comm i j a x).symm
    · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
      congr 1
      refine LinearMap.ext fun x => ?_
      exact (φ.e i).symm_apply_apply x
    · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
      congr 1
      refine LinearMap.ext fun x => ?_
      exact (φ.e i).apply_symm_apply x
  · rintro ⟨g, h, hg, hh, hhg, hgh⟩
    refine ⟨⟨fun i => LinearEquiv.ofLinear (Matrix.toLin' (g i)) (Matrix.toLin' (h i)) ?_ ?_,
      fun i j a x => ?_⟩⟩
    · exact LinearMap.ext fun x => by
        change g i *ᵥ (h i *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hgh i, Matrix.one_mulVec]
    · exact LinearMap.ext fun x => by
        change h i *ᵥ (g i *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hhg i, Matrix.one_mulVec]
    · change M' ⟨i, j, a⟩ *ᵥ (g i *ᵥ x) = g j *ᵥ (M ⟨i, j, a⟩ *ᵥ x)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg ⟨i, j, a⟩]

/-- Every representation is isomorphic to a matrix representation. -/
theorem exists_ofMU (V : URep K B0) {α : Fin n → ℕ} (hα : V.dimN = α) :
    ∃ M : UMR K B0 α, Nonempty (URepIso V (ofMU M)) := by
  subst hα
  have e : ∀ i, V.V i ≃ₗ[K] (Fin (V.dimN i) → K) := fun i =>
    LinearEquiv.ofFinrankEq _ _ (Module.finrank_fin_fun K).symm
  refine ⟨fun p => LinearMap.toMatrix' ((e p.2.1 : _ →ₗ[K] _) ∘ₗ V.arr p.1 p.2.1 p.2.2 ∘ₗ
    ((e p.1).symm : _ →ₗ[K] _)), ⟨⟨e, fun i j a x => ?_⟩⟩⟩
  change Matrix.toLin' (LinearMap.toMatrix' _) (e i x) = _
  rw [Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

lemma IsoM.symm' {α : Fin n → ℕ} {M M' : UMR K B0 α} (h : IsoM M M') : IsoM M' M := by
  obtain ⟨g, h, hg, hh, hhg, hgh⟩ := h
  exact ⟨h, g, hh, hg, hgh, hhg⟩

/-! ### Kac's theorem -/

variable (K) in
/-- `α` is the dimension vector of an indecomposable representation. -/
def UIsIndecDim (B0 : Mat n) (α : Vec n) : Prop :=
  ∃ V : URep K B0, UIsIndec V ∧ V.dimv = α

lemma dimN_eq_of_dimv {V : URep K B0} {α : Fin n → ℕ} (h : V.dimv = toZ α) : V.dimN = α :=
  toZ_injective (by rw [← URep.dimv_eq, h])

lemma phiM_one_iff (α : Fin n → ℕ) : PhiM K B0 α 1 ↔ UIsIndecDim K B0 (toZ α) := by
  constructor
  · rintro ⟨M, hM, -⟩
    exact ⟨ofMU (M 0), (uisIndec_ofMU_iff _).2 (hM 0), by rw [URep.dimv_eq, dimN_ofMU]⟩
  · rintro ⟨V, hV, hd⟩
    obtain ⟨M, ⟨φ⟩⟩ := exists_ofMU V (dimN_eq_of_dimv hd)
    exact ⟨fun _ => M, fun _ => (uisIndec_ofMU_iff M).1 (hV.of_iso φ), fun a b _ => Subsingleton.elim a b⟩

/-- **Kac's theorem** ([Kac80, Thm. 1, Thm. 2], [Kac83]) over an algebraically closed field `K : Type u` in
any universe (generalizing `KacThm.kac_theorem_rep`, `K : Type`), for a finite quiver `B0` without loops, with
`Δ⁺ = IsKMPosRoot (gcm B0)` the positive roots of the symmetric generalized Cartan matrix of the underlying
graph:
(a) the dimension vectors of indecomposable representations are exactly the positive roots;
(b) for a positive real root `α`, any two indecomposable representations of dimension `α` are isomorphic;
for a positive imaginary root there are `N` pairwise non-isomorphic indecomposables of dimension `α` for
every `N`. -/
theorem kac_theorem_rep (K : Type u) [Field K] [IsAlgClosed K] (B0 : Mat n) (hl : LoopFree B0)
    (α : Fin n → ℕ) :
    (UIsIndecDim K B0 (toZ α) ↔ IsKMPosRoot (gcm B0) (toZ α)) ∧
    (IsPosRe (gcm B0) (toZ α) → ∀ V W : URep K B0, UIsIndec V → UIsIndec W → V.dimv = toZ α →
      W.dimv = toZ α → Nonempty (URepIso V W)) ∧
    (IsPosIm (gcm B0) (toZ α) → ∀ N, ∃ f : Fin N → URep K B0, (∀ i, UIsIndec (f i) ∧ (f i).dimv = toZ α) ∧
      ∀ i j, Nonempty (URepIso (f i) (f j)) → i = j) := by
  obtain ⟨ha, hb, hc⟩ := kac_theorem_mat K B0 hl α
  refine ⟨(phiM_one_iff α).symm.trans ha, fun hre V W hV hW hVd hWd => ?_, fun him N => ?_⟩
  · obtain ⟨M, ⟨φ⟩⟩ := exists_ofMU V (dimN_eq_of_dimv hVd)
    obtain ⟨M', ⟨ψ⟩⟩ := exists_ofMU W (dimN_eq_of_dimv hWd)
    have hiso : IsoM M M' := by
      by_contra hne
      apply (hb hre).2
      refine ⟨![M, M'], fun i => ?_, fun i j hij => ?_⟩
      · fin_cases i
        · exact (uisIndec_ofMU_iff M).1 (hV.of_iso φ)
        · exact (uisIndec_ofMU_iff M').1 (hW.of_iso ψ)
      · fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij.symm' hne
        · rfl
    obtain ⟨χ⟩ := (iso_ofMU_iff M M').2 hiso
    exact ⟨(φ.trans χ).trans ψ.symm⟩
  · obtain ⟨M, hM, hinj⟩ := hc him N
    refine ⟨fun i => ofMU (M i), fun i => ⟨(uisIndec_ofMU_iff _).2 (hM i), ?_⟩, fun i j h => ?_⟩
    · rw [URep.dimv_eq, dimN_ofMU]
    · exact hinj i j ((iso_ofMU_iff _ _).1 h)

end QuiverMutation.KacU

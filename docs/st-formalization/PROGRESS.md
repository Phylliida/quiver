# Progress: formalizing Speyer–Thomas, Theorem 1.4

Each milestone records what was built, the **actual** statements where they differ from
`BLUEPRINT.md`, and notes for the next agent. Journals: `M<k>-journal.md`.

---

## M1 — representations, Hom/Ext¹, Euler form (2026-11-19, done)

Files (new; nothing else edited):
* `lean/QuiverMutation/ST/Prelim.lean` (343 lines). Imports `QuiverMutation.{Seeds,Coxeter,Kac}`.
* `lean/QuiverMutation/ST/Rep.lean` (835 lines). Imports `ST.Prelim` and Mathlib only.

Acceptance: `lake build QuiverMutation.ST.Prelim QuiverMutation.ST.Rep` succeeds with no warnings
from `ST/`. There is no `sorry`, `admit`, `native_decide` or `axiom`. `#print axioms` on all
32 checked declarations (every main theorem below, plus the copied Prelim lemmas) gives
`[propext, Classical.choice, Quot.sound]`. `QuiverMutation.Axioms.Literature` and
`QuiverMutation.Weyl` are **not** in the import closure (checked with `Environment.getModuleIdx?`).

### Prelim (namespace `QuiverMutation.ST`)
Copied verbatim from `TheoremA`/`IgusaSchiffler`/`Weyl`/`NZ`: `colMat`, `colMat_mulVec_simple`,
`bil_mulVec_mulVec`, `transpose_colMat_mul_mul_apply`, `reflMat_mul_transport`,
`list_prod_mul_comm`, `reflProd_mul_colMat`. The `IsW` API: `IsW`, `reflSimple_mul_self`,
`IsW.comp`, `isW_simple`, `IsW.exists_inv`, `IsW.bil_mulVec`, `IsW.isRealRoot`,
`isRealRoot_iff_exists`, `bil_mulVec_of_inv`, `reflMat_mulVec_conj`, `reflMat_neg`,
`reflMat_mulVec_self`, `reflMat_mul_self`, `IsRealRoot.reflMat_isW`. NZ: `rowE`,
`transpose_rowE_mul_apply`, `mul_rowE_apply`, `pos_identity`, `mutate_eq_transpose_mul_mul`,
`mutate_C_eq_mul`, `seedOf_append_singleton`. Appendix A: `det_of_isUnitri`,
`eq_zero_of_det_mul`, `reflProd_eq_coxeter_of_gram`.

Differences from the originals:
* `reflMat_mulVec_conj`: the unused hypothesis is named `_hNM`. Its position is unchanged.
* Positivity is derived from `Kac.realRoot_sign`, not from the `Literature` wrapper:
  `ST.realRoot_nonneg_or_nonpos (hB : IsSkew B) (hv : IsRealRoot (cartan B) v)`. Here `B` is
  implicit, unlike the root-namespace `realRoot_nonneg_or_nonpos B0 hskew hv`. Also
  `ST.reflSimple_nonneg_of_ne` and `ST.realRoot_nonneg_xor` (from `Weyl`).
* Not copied: `NZ.cvec_signCoherent` and `NZ.exchange_eq_cT_mul_mul_c`, which use the axiom.
  M7 re-proves them.

### Rep: definitions (BLUEPRINT §4.2, as typechecked)
* `Rep k B0` (fields `V : Fin n → Type`, instances `acg`/`mod`/`fd`, and
  `arr : ∀ i j, Fin (B0 i j).toNat → V i →ₗ[k] V j`); `Rep.dimv`.
* `Arrow B0 := (i : Fin n) × (j : Fin n) × Fin (B0 i j).toNat`. `C0 X Y := ∀ i, X.V i →ₗ Y.V i`
  and `C1 X Y := ∀ p : Arrow B0, X.V p.1 →ₗ Y.V p.2.1` (abbrevs). `delta X Y : C0 X Y →ₗ[k] C1 X Y`
  (`delta_apply` is simp).
* `HomSp X Y := ker (delta X Y)` and `ExtSp X Y := C1 X Y ⧸ range (delta X Y)` (abbrevs), with
  `homDim`, `extDim1`, `IsExc` exactly as in the blueprint. `FiniteDimensional` instances for
  `C0`, `C1`, `HomSp`, `ExtSp`.
* `simpleRep i` (as in the blueprint; `simpleRep_arr` is simp, plus `finrank_simpleRep`).
  `Rep.pow X p` has `arr i j a := LinearMap.piMap fun _ => X.arr i j a`, which is definitionally
  the blueprint's `LinearMap.pi fun c => X.arr i j a ∘ₗ LinearMap.proj c`.
* `SES A B C` (fields `f g : HomSp _ _`, `inj`/`surj`/`exact` vertexwise, written with `f.1 i`).
  It is defined early in the file, before the functoriality section.
* `SRep` (`X`, `s`), `SRep.ext`, `SRep.cls`, `IsTri` (`ses`, and `rot` with shift `X.s + 1`),
  `IsExcSeq`, `IsNoncrossing`: verbatim from the blueprint. Added `SRep.shift`
  (`shift_X`, `shift_s` simp), `SRep.ext_shift` and `SRep.ext_of_ne`.

### Rep: main theorems (final statements)
```lean
theorem euler_general (X Y : Rep k B0) :
    (homDim X Y : ℤ) - extDim1 X Y =
      ∑ i, X.dimv i * Y.dimv i - ∑ i, ∑ j, ((B0 i j).toNat : ℤ) * (X.dimv i * Y.dimv j)
theorem euler (hskew : IsSkew B0) (hup : UpperLabelled B0) (X Y : Rep k B0) :
    (homDim X Y : ℤ) - extDim1 X Y = bil (companion B0) X.dimv Y.dimv
theorem dimv_simpleRep (i : Fin n) : (simpleRep (k := k) (B0 := B0) i).dimv = simple i
theorem homDim_simple (i j : Fin n) :
    homDim (simpleRep (k := k) (B0 := B0) i) (simpleRep j) = if i = j then 1 else 0
theorem extDim1_simple (i j : Fin n) :
    extDim1 (simpleRep (k := k) (B0 := B0) i) (simpleRep j) = (B0 i j).toNat
theorem isExc_simpleRep (hskew : IsSkew B0) (i : Fin n) : IsExc (simpleRep (k := k) (B0 := B0) i)
theorem dimv_pow (X : Rep k B0) (p : ℕ) : (X.pow p).dimv = (p : ℤ) • X.dimv
theorem homDim_pow_left  (X Y : Rep k B0) (p : ℕ) : homDim (X.pow p) Y = p * homDim X Y
theorem homDim_pow_right (X Y : Rep k B0) (p : ℕ) : homDim X (Y.pow p) = p * homDim X Y
theorem extDim1_pow_left  (X Y : Rep k B0) (p : ℕ) : extDim1 (X.pow p) Y = p * extDim1 X Y
theorem extDim1_pow_right (X Y : Rep k B0) (p : ℕ) : extDim1 X (Y.pow p) = p * extDim1 X Y
```
**Deviations from the blueprint's M1 statements:**
* `euler` needs `hskew` as well as `hup`. With `(B0 i j).toNat` arrows, the Euler form equals
  `bil (companion B0)` only if `B0 i i ≤ 0` (no loops) and `B0 i j ≤ 0` for `i > j`, and both
  need skew-symmetry. `euler_general` holds for any `B0`.
* `extDim1_simple` needs no hypotheses. `isExc_simpleRep` needs only `hskew`.

### Rep: extra API (for M2 onwards)
* Morphisms: `mem_HomSp` (commuting squares), `HomSp.comm` (naturality applied to a vector),
  `HomSp.id`, `HomSp.comp g f` (`= g ∘ f`; `comp_apply`, `comp_id`, `id_comp`, `comp_assoc` all
  `rfl`), and the bilinear `HomSp.compL`. **Do not write `g.comp f`.** `HomSp X Y` is a subtype
  `↥(ker δ)`, so dot notation resolves to `Subtype.comp`.
* Functoriality of Ringel's complex. With the source fixed: `postC0 X φ : C0 X Y →ₗ C0 X Z` and
  `postC1 X φ` for any `φ : C0 Y Z`. With the target fixed: `preC0 Y ψ : C0 X Y →ₗ C0 W Y` and
  `preC1 Y ψ` for any `ψ : C0 W X`. Then
  `delta_comp_postC0 X (hφ : φ ∈ HomSp Y Z) : delta X Z ∘ₗ postC0 X φ = postC1 X φ ∘ₗ delta X Y`
  and `delta_comp_preC0 Y (hψ : ψ ∈ HomSp W X) : delta W Y ∘ₗ preC0 Y ψ = preC1 Y ψ ∘ₗ delta X Y`.
  The induced maps are `homPost X φ`, `extPost X φ` (`Submodule.mapQ`), `homPre Y ψ` and
  `extPre Y ψ`, with simp lemmas `homPost_apply`, `extPost_mk`, `homPre_apply`, `extPre_mk`.
* Exact rows: `SES.postC0_injective/exact/surjective`, `SES.postC1_*` (for `X` fixed;
  `0 → C•(X,A) → C•(X,B) → C•(X,C) → 0`), and `SES.preC0_injective/exact/surjective`,
  `SES.preC1_*` (for `Y` fixed; `0 → C•(C,Y) → C•(B,Y) → C•(A,Y) → 0`). Generic versions:
  `postcomp_*`, `precomp_*`, `exact_piMap`.
* `SES.dimv_eq (E : SES A B C) : B.dimv = A.dimv + C.dimv`. The blueprint's M2 called this
  `SES.dimv`; it is done.
* `RepIso X Y` (vertexwise `≃ₗ` commuting with the arrows), `RepIso.refl`, `RepIso.symm`,
  `RepIso.dimv_eq`, `homDim_congr eX eY : homDim X Y = homDim X' Y'` and `extDim1_congr`.
* Linear algebra: `finrank_coker_eq` (`dim coker = dim M₁ − dim M₀ + dim ker`, in ℤ),
  `finrank_ker_eq_of_comm` and `finrank_coker_eq_of_comm` (maps related by linear equivalences),
  `kerPiMapEquiv`, `finrank_fun`, `finrank_ker_piMap`, `finrank_coker_piMap`, `finrank_C0`,
  `finrank_C1`, `homDim_add_finrank_range`, `extDim1_add_finrank_range`, and
  `extDim1_eq : (extDim1 X Y : ℤ) = homDim X Y - finrank (C0 X Y) + finrank (C1 X Y)`.

### Notes for M2
* **Snake lemma: verified to instantiate** (scratch probe, compiled with `lake env lean`
  against the M1 files). Paste it into `ST/LES.lean` as the starting point:
  ```lean
  /-- Connecting map `Hom(X, C) → Ext¹(X, A)` of `0 → A → B → C → 0`. -/
  noncomputable def connPost {A B C : Rep k B0} (E : SES A B C) (X : Rep k B0) :
      HomSp X C →ₗ[k] ExtSp X A :=
    SnakeLemma.δ' (delta X A) (delta X B) (delta X C) (postC0 X E.f.1) (postC0 X E.g.1)
      (E.postC0_exact X) (postC1 X E.f.1) (postC1 X E.g.1) (E.postC1_exact X)
      (delta_comp_postC0 X E.f.2).symm (delta_comp_postC0 X E.g.2).symm
      (HomSp X C).subtype (LinearMap.exact_subtype_ker_map _)
      (LinearMap.range (delta X A)).mkQ (LinearMap.exact_map_mkQ_range _)
      (E.postC0_surjective X) (E.postC1_injective X)

  lemma exact_homPost_connPost {A B C : Rep k B0} (E : SES A B C) (X : Rep k B0) :
      Function.Exact (homPost X E.g) (connPost E X) := by
    unfold connPost
    exact SnakeLemma.exact_δ'_right _ _ _ _ _ _ _ _ _ _ _ (HomSp X B).subtype
      (LinearMap.exact_subtype_ker_map _) _ _ _ _ _ _ (homPost X E.g) (by ext; rfl)
      (Submodule.injective_subtype _)

  lemma exact_connPost_extPost {A B C : Rep k B0} (E : SES A B C) (X : Rep k B0) :
      Function.Exact (connPost E X) (extPost X E.f) := by
    unfold connPost
    exact SnakeLemma.exact_δ'_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (LinearMap.range (delta X B)).mkQ
      (LinearMap.exact_map_mkQ_range _) _ _ (extPost X E.f) (by ext; rfl)
      (Submodule.mkQ_surjective _)

  /-- Contravariant connecting map `Hom(A, Y) → Ext¹(C, Y)`. -/
  noncomputable def connPre {A B C : Rep k B0} (E : SES A B C) (Y : Rep k B0) :
      HomSp A Y →ₗ[k] ExtSp C Y :=
    SnakeLemma.δ' (delta C Y) (delta B Y) (delta A Y) (preC0 Y E.g.1) (preC0 Y E.f.1)
      (E.preC0_exact Y) (preC1 Y E.g.1) (preC1 Y E.f.1) (E.preC1_exact Y)
      (delta_comp_preC0 Y E.g.2).symm (delta_comp_preC0 Y E.f.2).symm
      (HomSp A Y).subtype (LinearMap.exact_subtype_ker_map _)
      (LinearMap.range (delta C Y)).mkQ (LinearMap.exact_map_mkQ_range _)
      (E.preC0_surjective Y) (E.preC1_injective Y)
  ```
  (Needs `import Mathlib.Algebra.Module.SnakeLemma`.) The module snake lemma gives only
  exactness at the connecting map. The other four exactness statements of each 6-term sequence
  are direct chases: `homPost` injective/exact from the row lemmas restricted to kernels;
  `extPost X E.g` surjective from `SES.postC1_surjective`; and exactness at `Ext¹(X, B)`, a
  standard chase using `SES.postC1_exact` and `SES.postC0_surjective`.
* `ext` on a linear map whose **domain** is a pi type (such as `C0 X Y →ₗ _`) applies
  `LinearMap.pi_ext` and splits the domain. Use
  `refine LinearMap.ext fun f => funext fun p => LinearMap.ext fun x => ?_` instead.
* Kernels `↥(LinearMap.ker (f.1 i))` and quotients `Y.V i ⧸ range (f.1 i)` live in `Type`, so
  kernel and cokernel `Rep`s fit `Rep.V : Fin n → Type`. Use `RepIso` + `homDim_congr` to replace
  a constructed object by an isomorphic one.
* `lake env lean` ignores the package's `autoImplicit := false`; confirm with `lake build`.

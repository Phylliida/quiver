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

---

## M2 — kernels/cokernels, 6-term exact sequences, extension class, triangles (2026-11-19, done)

Files (new; nothing else edited, `Rep.lean`/`Prelim.lean` untouched):
* `lean/QuiverMutation/ST/SubRep.lean` (203 lines). Imports `ST.Rep` only.
* `lean/QuiverMutation/ST/LES.lean` (695 lines). Imports `ST.SubRep` and
  `Mathlib.Algebra.Module.SnakeLemma`. **Downstream should `import QuiverMutation.ST.LES`** (it
  re-exports everything).

Acceptance: `lake build QuiverMutation.ST.SubRep QuiverMutation.ST.LES` succeeds with no warnings
from `ST/`; no `sorry`/`admit`/`native_decide`/`axiom`. `#print axioms` on all 105 declarations of
the two files gives `[propext, Classical.choice, Quot.sound]` (two generic chase lemmas need only
`[propext, Quot.sound]`). `Axioms.Literature`, `Weyl`, `NZ`, `TheoremA`, `Certificate` are not in the
import closure (checked with `Environment.getModuleIdx?`). Journal: `M2-journal.md`.

### SubRep (kernels, cokernels, images)
For `φ : HomSp X Y`:
* `kerRep φ` (`V i := ker (φ.1 i)`), `cokerRep φ` (`V i := Y.V i ⧸ range (φ.1 i)`),
  `imRep φ` (`V i := range (φ.1 i)`). These are **`abbrev`s**, so `(x : (kerRep φ).V i)` coerces
  to `X.V i` with `↑x` (with `def` the coercion is not found).
* Morphisms `kerIncl φ`, `cokerProj φ`, `imIncl φ`, `imProj φ`; `imIncl_comp_imProj : comp
  (imIncl φ) (imProj φ) = φ` (rfl); `comp_kerIncl`, `cokerProj_comp` (`= 0`); vertexwise
  injectivity/surjectivity lemmas; simp lemmas `kerIncl_apply`, `cokerProj_apply`, `imIncl_apply`,
  `imProj_apply_coe`, `kerRep_arr_coe`, `imRep_arr_coe`, `cokerRep_arr_mk`.
* SESs: `kerSES g (hg : ∀ i, Surjective (g.1 i)) : SES (kerRep g) B C`,
  `cokerSES f (hf : ∀ i, Injective (f.1 i)) : SES A B (cokerRep f)` (**M11 export (a)**),
  `imSESLeft φ : SES (kerRep φ) X (imRep φ)`, `imSESRight φ : SES (imRep φ) Y (cokerRep φ)`;
  `dimv_kerRep`, `dimv_cokerRep`, `dimv_imRep`, `dimv_imRep'`.
* Every SES is isomorphic to these: `SES.kerIso E : RepIso A (kerRep E.g)`,
  `SES.cokerIso E : RepIso (cokerRep E.f) C` (use with `homDim_congr`/`extDim1_congr`).

### LES: the two 6-term exact sequences (explicit maps)
For `E : SES A B C`:
```
0 → Hom(X,A) --homPost X E.f--> Hom(X,B) --homPost X E.g--> Hom(X,C) --connPost E X-->
    Ext¹(X,A) --extPost X E.f--> Ext¹(X,B) --extPost X E.g--> Ext¹(X,C) → 0
0 → Hom(C,Y) --homPre Y E.g--> Hom(B,Y) --homPre Y E.f--> Hom(A,Y) --connPre E Y-->
    Ext¹(C,Y) --extPre Y E.g--> Ext¹(B,Y) --extPre Y E.f--> Ext¹(A,Y) → 0
```
Exactness (all `Function.Injective`/`Function.Exact`/`Function.Surjective`):
`SES.homPost_injective`, `SES.exact_homPost`, `SES.exact_homPost_connPost`,
`SES.exact_connPost_extPost`, `SES.exact_extPost`, `SES.extPost_surjective`, and
`SES.homPre_injective`, `SES.exact_homPre`, `SES.exact_homPre_connPre`, `SES.exact_connPre_extPre`,
`SES.exact_extPre`, `SES.extPre_surjective` (each takes `E` and the fixed object explicitly).
* `connPost`/`connPre` are `SnakeLemma.δ'` exactly as in the M1 probe. Characterizations
  `connPost_eq_mk` (lift `ψ` to `β : C0 X B`, write `δβ = f ∘ α`; value `[α]`) and
  `connPre_eq_mk`.
* The four non-snake exactness facts come from generic chase lemmas `chase_ker_injective`,
  `chase_ker_exact`, `chase_coker_exact`, `chase_coker_surjective` (any commutative ladder with
  exact rows; reusable for other diagrams).
* Dimension forms ("each term ≤ sum of neighbours"): `SES.homDim_post_A/B/C`,
  `SES.extDim1_post_A/B/C`, `SES.homDim_pre_A/B/C`, `SES.extDim1_pre_A/B/C`, e.g.
  `SES.extDim1_post_A : extDim1 M A ≤ homDim M C + extDim1 M B`. Generic:
  `finrank_le_of_exact`.

### LES: extension class, connecting maps, functoriality
```lean
noncomputable def SES.extClass (E : SES A B C) : ExtSp C A := connPost E C (HomSp.id C)
lemma SES.exists_section : ∃ s : C0 C B, ∀ i, E.g.1 i ∘ₗ s i = LinearMap.id
lemma SES.exists_cocycle (hs : ∀ i, E.g.1 i ∘ₗ s i = LinearMap.id) :
    ∃ η : C1 C A, postC1 C E.f.1 η = delta C B s          -- fⱼ ηₐ = Bₐ sᵢ - sⱼ Cₐ
theorem SES.extClass_eq (hs : …) (hη : postC1 C E.f.1 η = delta C B s) :
    E.extClass = Submodule.Quotient.mk η                    -- any section, any cocycle
theorem SES.connPost_eq (X) (ψ : HomSp X C) : connPost E X ψ = extPre A ψ E.extClass
theorem SES.connPre_eq (Y) (φ : HomSp A Y) : connPre E Y φ = -extPost C φ E.extClass
theorem SES.extClass_eq_zero_iff : E.extClass = 0 ↔ ∃ σ : HomSp C B, HomSp.comp E.g σ = HomSp.id C
lemma SES.connPost_comp / SES.connPre_comp                 -- naturality
```
**Sign:** the covariant connecting map is pullback of `[E]` with no sign; the contravariant one is
**minus** the pushout. (Irrelevant for dimension arguments; matters if M3 compares maps.)
Functoriality: `homPost_id`, `homPost_comp`, `homPre_id`, `homPre_comp`, `homPre_comp_homPost`,
`extPost_id`, `extPost_comp`, `extPre_id`, `extPre_comp` (contravariant: `extPre Y (comp ψ φ) =
extPre Y φ ∘ₗ extPre Y ψ`), `extPre_comp_extPost` (bifunctor), `extPost_add/smul`,
`extPre_add/smul`.

### LES: right exactness (hereditary) — **M11 export (b)**
```lean
theorem extPost_surjective (X) (g : HomSp B C) (hg : ∀ i, Surjective (g.1 i)) : Surjective (extPost X g)
theorem extPre_surjective (Y) (f : HomSp A B) (hf : ∀ i, Injective (f.1 i)) : Surjective (extPre Y f)
theorem extDim1_le_of_surjective (M) (g) (hg) : extDim1 M C ≤ extDim1 M B
theorem extDim1_le_of_injective (Y) (f) (hf) : extDim1 A Y ≤ extDim1 B Y
theorem homPost_injective / homPre_injective / homDim_le_of_injective / homDim_le_of_surjective
```
(no SES needed: any vertexwise surjective / injective morphism).

### LES: triangles (final statements = blueprint)
Index shifts checked on paper before proving (journal): with `SRep.ext A B r = Ext^{r-A.s+B.s}`
and rotation `X → Y → Z ⇝ Y → Z → X[1]`, the blueprint's `ext_left`/`ext_right` are exactly the
"term ≤ sum of neighbours" inequalities of the covariant / contravariant triangle LES.
```lean
theorem IsTri.ext_left {X Y Z : SRep k B0} (h : IsTri X Y Z) (W : SRep k B0) (r : ℤ) :
    W.ext Y r ≤ W.ext X r + W.ext Z r ∧ W.ext X r ≤ W.ext Z (r - 1) + W.ext Y r ∧
      W.ext Z r ≤ W.ext Y r + W.ext X (r + 1)
theorem IsTri.ext_right {X Y Z : SRep k B0} (h : IsTri X Y Z) (W : SRep k B0) (r : ℤ) :
    Y.ext W r ≤ X.ext W r + Z.ext W r ∧ X.ext W r ≤ Y.ext W r + Z.ext W (r + 1) ∧
      Z.ext W r ≤ X.ext W (r - 1) + Y.ext W r
theorem IsTri.cls {X Y Z : SRep k B0} (h : IsTri X Y Z) : Y.cls = X.cls + Z.cls
```
Triangle API: `IsTri.ses_rot1 E (ht : t = s + 1) : IsTri ⟨B,s⟩ ⟨C,s⟩ ⟨A,t⟩`,
`IsTri.ses_rot2 E (ht : t = s + 1) : IsTri ⟨C,s⟩ ⟨A,t⟩ ⟨B,t⟩` (the equation argument avoids
`-1 + 1` vs `0` mismatches), `IsTri.shift h t`, `IsTri.rot_inv h : IsTri (Z.shift (-1)) X Y`.
`SRep` lemmas: `shift_zero`, `shift_shift` (simp), `ext_shift_right : W.ext (X.shift t) r =
W.ext X (r + t)`, `ext_shift_left : (X.shift t).ext W r = X.ext W (r - t)`, `ext_rot_right/left`
(same for the `⟨X.X, X.s + 1⟩` form produced by `IsTri.rot`), `ext_eq_homDim (h : r - A.s + B.s =
0)`, `ext_eq_extDim1 (h : … = 1)`, `ext_pow_left/right` (`X^p[s]`: multiply by `p`), `cls_pow`,
`cls_shift_one : (X.shift 1).cls = -X.cls`.

### Deviations from the blueprint's M2
* Split into `SubRep.lean` + `LES.lean` (import `ST.LES`).
* `SES.dimv` is M1's `SES.dimv_eq` (not duplicated).
* `extDim1_surj_of_ses` is realised as `extPost_surjective`/`extPre_surjective` (map form, for any
  vertexwise epi/mono, no SES needed) plus `SES.extPost_surjective`/`SES.extPre_surjective` and the
  dimension forms `extDim1_le_of_surjective`/`extDim1_le_of_injective`.
* `IsTri.ext_left`, `IsTri.ext_right`, `IsTri.cls`: exactly as in the blueprint, no hypotheses
  added.
* Nothing in the blueprint's M2 was wrong or harder than planned; M2 came in well under the
  1.2–1.8k line estimate (≈ 900 lines), mostly because the M1 interface was ready-made.

### Notes for M3
* **Extension from a cocycle.** For `η : C1 X Y` build `E_i = Y_i × X_i` (`Y.V i × X.V i` is a
  `Type`), `E_a (y, x) = (Y_a y + η_a x, X_a x)`, `f = inl`, `g = snd`. With the section
  `s_i = inr` one has `postC1 X f η = delta X E s` on the nose, so
  `SES.extClass_eq hs hη : E.extClass = mk η` (**no sign**). Then `connPost_eq` gives the
  covariant connecting map `ψ ↦ ψ^*[η]` and `connPre_eq` gives `φ ↦ -[φ ∘ η]`.
* **Splitting:** `SES.extClass_eq_zero_iff` (class 0 ⇔ `E.g` has a section in `HomSp`). For
  Happel–Ringel with `End = k`: a split SES `0 → K → M → I → 0` gives the idempotent
  `σ ∘ g ∈ End M`; `homDim M M = 1` forces it to be `0` or `id`, i.e. `I = 0` or `K = 0`
  (no Krull–Schmidt needed). Use `imSESLeft`/`imSESRight` for the factorization `X ↠ im f ↪ Y`
  and `extPre_surjective` for `Ext¹(Y, X) ↠ Ext¹(im f, X)`.
* **Universal extension** `0 → Y → U → X^e → 0`: `connPost E X : Hom(X, X^e) → Ext¹(X, Y)` is
  `ψ ↦ ψ^*[E]` by `SES.connPost_eq`; use `Rep.pow` (`V j := Fin e → X.V j`) and a basis of
  `ExtSp X Y` (`Module.finBasis`) lifted to cocycles `η_c` with `Submodule.Quotient.mk_surjective`.
* `extPre` is linear in the morphism only up to `map_add` (`extPre_add` is not `rfl`), whereas
  `extPost_add` is `rfl` on representatives.
* Dimension chases: put the six `SES.*_post_*`/`SES.*_pre_*` facts (or `IsTri.ext_*`) in context
  and close with `omega` (it treats `homDim …`/`extDim1 …` as atoms); after `simp only
  [SRep.ext]`, `split_ifs <;> omega` disposes of the shift case analysis.
* Pitfalls: a section `variable (E : SES A B C)` is not included in a theorem whose statement does
  not mention `E` — add `include E`. Never put `@[ext]` on `SRep` (`SRep.ext` is the Ext dimension).
  `HomSp X Y` is a subtype: write `HomSp.comm φ …`, not `φ.comm …`.

---

## M3 — extensions, Happel–Ringel, Riedtmann–Schofield, L 4.1, Hom-Ext acyclicity (2026-11-19, done)

File (new; nothing else edited): `lean/QuiverMutation/ST/Ext1.lean` (≈ 1020 lines). Imports
`QuiverMutation.ST.LES` only. **Downstream should `import QuiverMutation.ST.Ext1`.**

Acceptance: `lake build QuiverMutation.ST.Ext1` succeeds with no warnings from `ST/`; no
`sorry`/`admit`/`native_decide`/`axiom`. `#print axioms` on all 114 declarations of the file gives
`[propext, Classical.choice, Quot.sound]`. `Axioms.Literature`, `Weyl`, `NZ`, `TheoremA`,
`Certificate` are not in the import closure (checked with `Environment.getModuleIdx?`). Journal:
`M3-journal.md`. Sources checked: [Hub] 0812.1475 Prop 4 / Cor 5 / Cor 6; [BRT1] 1005.0276
L 1.3, Thm 1.4; [ST] main.tex L 4.1 and §4.1.

### Main theorems (final statements)
```lean
theorem mono_or_epi {X Y : Rep k B0} (hX : homDim X X = 1) (hY : homDim Y Y = 1)
    (hYX : extDim1 Y X = 0) (f : HomSp X Y) (hf : f ≠ 0) :
    (∀ i, Function.Injective ((f : (i : Fin n) → X.V i →ₗ[k] Y.V i) i)) ∨
      (∀ i, Function.Surjective ((f : (i : Fin n) → X.V i →ₗ[k] Y.V i) i))      -- = blueprint
noncomputable def univMapIn  (X Y) : HomSp (X.pow (homDim X Y)) Y   -- Σ_c b_c ∘ proj_c
noncomputable def univMapOut (X Y) : HomSp X (Y.pow (homDim X Y))   -- Σ_c incl_c ∘ b_c
theorem univMapIn_mono_or_epi (hX : IsExc X) (hY : IsExc Y) (hYX : homDim Y X = 0 ∧ extDim1 Y X = 0) :
    (∀ i, Function.Injective ((univMapIn X Y).1 i)) ∨ (∀ i, Function.Surjective ((univMapIn X Y).1 i))
theorem univMapOut_mono_or_epi (same hypotheses) : … (univMapOut X Y).1 i …
theorem univMapIn_mono_or_epi_of  (hX : homDim X X = 1) (hY : homDim Y Y = 1) (hYX : extDim1 Y X = 0) : …
theorem univMapOut_mono_or_epi_of (hX : homDim X X = 1) (hY : homDim Y Y = 1) (hYX : extDim1 Y X = 0) : …
theorem hom_eq_zero_or_ext_eq_zero {E F : Rep k B0} (hE : IsExc E) (hF : IsExc F)
    (h : homDim F E = 0 ∧ extDim1 F E = 0) : homDim E F = 0 ∨ extDim1 E F = 0  -- = blueprint
theorem hom_eq_zero_or_ext_eq_zero_of_ext (hE : IsExc E) (hF : IsExc F) (hFE : extDim1 F E = 0) : …
def homExtArrow {m : ℕ} (E : Fin m → Rep k B0) (a b : Fin m) : Prop :=
  a ≠ b ∧ (homDim (E a) (E b) ≠ 0 ∨ extDim1 (E b) (E a) ≠ 0)                     -- = blueprint
theorem homExt_acyclic {m : ℕ} {E : Fin m → Rep k B0}
    (hE : (∀ a, IsExc (E a)) ∧ ∀ a b, a < b → homDim (E b) (E a) = 0 ∧ extDim1 (E b) (E a) = 0) :
    ∀ a, ¬ Relation.TransGen (homExtArrow E) a a                                  -- = blueprint
theorem IsExcSeq.homExt_acyclic {E : Fin m → SRep k B0} (hE : IsExcSeq E) :
    ∀ a, ¬ Relation.TransGen (homExtArrow fun b => (E b).X) a a
```

### Universal maps and universal extensions (interface for M4)
* `powProj X p c : HomSp (X.pow p) X`, `powIncl X p c : HomSp X (X.pow p)` (simp:
  `powProj_apply`, `powIncl_apply`), `powProj_comp_powIncl` (`if c = d then id else 0`),
  `HomSp.ext_powLeft` / `HomSp.ext_powRight` (morphisms out of / into a power are determined by
  summands / components).
* `homBasis X Y := Module.finBasis k (HomSp X Y)`; `univMapIn_comp_powIncl : u ∘ incl_d = b_d`,
  `powProj_comp_univMapOut : proj_c ∘ u = b_c`.
* Universal properties: `homPost_univMapIn_surjective` (`Hom(X, X^h) → Hom(X, Y)` onto),
  `homPost_univMapIn_bijective (hX : homDim X X = 1)`, `homPre_univMapOut_surjective`
  (`Hom(Y^h, Y) → Hom(X, Y)` onto), `homPre_univMapOut_bijective (hY : homDim Y Y = 1)`.
* Cocycle extensions: `cocycleRep η` (`V i = Y.V i × X.V i`, simp `cocycleRep_arr_fst/snd`),
  `cocycleInl`, `cocycleSnd`, `cocycleSES η : SES Y (cocycleRep η) X`,
  `cocycleSES_extClass : (cocycleSES η).extClass = mk η` (**no sign**), `cocycleSES_split_iff`,
  `exists_ses_extClass` (every class is realised); pushout/pullback morphisms `cocyclePushMap φ η`,
  `cocyclePullMap ψ η` with their commuting squares and `cocycleSES_extClass_push/pull`
  (`= φ_* [η]`, `ψ^* [η]`).
* `extBasis X Y := Module.finBasis k (ExtSp X Y)`, `extLift` (cocycle lifts, `mk_extLift`).
* `univExtR X Y : SES Y (univExtRObj X Y) (X.pow (extDim1 X Y))` and
  `univExtL X Y : SES (Y.pow (extDim1 X Y)) (univExtLObj X Y) X` (objects are `abbrev`s of
  `cocycleRep`). `connPost_univExtR_surjective`, `connPost_univExtR_bijective (hX : homDim X X = 1)`,
  `connPre_univExtL_surjective`, `connPre_univExtL_bijective (hY : homDim Y Y = 1)`.
  Ready-made consequences: `homDim_univExtR (hX) : homDim X U = homDim X Y`,
  `extDim1_univExtR : extDim1 X U = extDim1 X Y * extDim1 X X`,
  `homDim_univExtL (hY) : homDim U Y = homDim X Y`,
  `extDim1_univExtL : extDim1 U Y = extDim1 X Y * extDim1 Y Y`.

### Helpers
* `descent.md` §5 exports: `exists_ne_zero_of_homDim_ne_zero : homDim X Y ≠ 0 → ∃ f : HomSp X Y,
  f ≠ 0`, `dimv_le_of_injective f hf : X.dimv ≤ Y.dimv`, `dimv_le_of_surjective f hf :
  Y.dimv ≤ X.dimv` (Pi order, so `h i` gives the coordinate).
* `homDim_eq_zero_iff`, `extDim1_eq_zero_iff` (`∀ f, f = 0`), `HomSp.id_ne_zero`,
  `HomSp.eq_smul_id (h : homDim X X = 1) φ : ∃ c, φ = c • HomSp.id X`, `IsExc.dimv_ne_zero`.
* **Euler additivity:** `SES.euler_post E M : χ(M,B) = χ(M,A) + χ(M,C)` and `SES.euler_pre E M :
  χ(B,M) = χ(A,M) + χ(C,M)` (as `(homDim … : ℤ) - extDim1 …`, from `euler_general`, no
  hypotheses on `B0`).
* Morphism algebra: `HomSp.ext'`, `HomSp.comp_zero/zero_comp/comp_smul/smul_comp/comp_sub/sub_comp/
  comp_sum/sum_comp`, simp `HomSp.zero_apply/add_apply'/sub_apply'/neg_apply'/smul_apply'`,
  `HomSp.sum_apply'`, `extPost_zero`, `extPre_zero`.
* Exact-sequence counting: `finrank_eq_of_exact_inj` (`0 → U → V → W ↪ Z` ⇒ `U ≅ V`),
  `finrank_eq_of_exact_surj` (`T ↠ U → V → W → 0` ⇒ `V ≅ W`), `finrank_le_of_exact_surj`,
  `finrank_le_of_exact_inj`.
* General mono/epi criteria: `mono_or_epi_of_leftMin (hX : homDim X X = 1) (hTX : extDim1 T X = 0)
  u (hmin : ∀ φ : HomSp T T, comp φ u = 0 → φ = 0)` and the dual `mono_or_epi_of_rightMin`.

### Deviations from the blueprint's M3
* **Proof of Happel–Ringel differs from [Hub, Prop 4]**: no pushout, no Krull–Schmidt (see the
  module docstring). Pushouts/pullbacks of extensions are provided (`cocyclePushMap`,
  `cocyclePullMap`) but nothing uses them.
* Riedtmann–Schofield needs only `End X = End Y = k` and `Ext¹(Y, X) = 0` (`_of` versions);
  `Hom(Y, X) = 0` is unused. The blueprint versions use `(univMapIn X Y).1 i` (`univMapIn` is a
  `HomSp`, not a bare family).
* L 4.1 needs only `Ext¹(F, E) = 0` (`hom_eq_zero_or_ext_eq_zero_of_ext`).
* "Connecting map an iso" for universal extensions = `…_surjective` (always) + `…_bijective`
  (`End = k`).
* `homExt_acyclic` does not use L 4.1 and holds for every exceptional sequence (complete or not).
  The minimal-cycle argument of [BRT1, Thm 1.4] is replaced by a path invariant `HomExt.NF`
  (normal forms `m`, `m? x⁺`, `m? x* e`); [BRT1, L 1.3 (a)] is proved via dimension vectors and
  `euler_general` (no inverse morphisms). Note: [BRT1]'s proof of Thm 1.4 cites L 1.3 (e) where
  (d) (`e x ⇒ x`) is meant.
* Came in at ≈ 1.0k lines (blueprint: 1.4–2.0k).

### Notes for M4
* **The four module cases** (`(A, B)` exceptional pair, `κ` from L 4.1: `homDim A B ≠ 0` ⇒
  `Ext¹(A,B) = 0`, use maps; `extDim1 A B ≠ 0` ⇒ `Hom(A,B) = 0`, use extensions; both `0` ⇒ plain
  commutation):
  * `L_A B`, Hom case: `univMapIn A.X B.X` mono ⇒ `cokerSES` (cone = coker); epi ⇒ `kerSES`
    (cone = ker shifted by 1, triangle `IsTri.ses_rot1`).
  * `L_A B`, Ext case: `univExtR A.X B.X : 0 → B → U → A^e → 0`, `L = U`.
  * `R_B A`, Hom case: `univMapOut A.X B.X` mono ⇒ cocone = coker shifted by −1; epi ⇒ cocone = ker.
  * `R_B A`, Ext case: `univExtL A.X B.X : 0 → B^e → U → A → 0`, `R = U`.
* **Dimension chases work with Euler additivity**: put `SES.euler_post/euler_pre`, the M2
  inequalities (`SES.extDim1_pre_A`, …), `homDim_pow_left/right`, `extDim1_pow_left/right` in
  context, `rw` the known zeros/ones, close with `omega`. Only vanishing of a `Hom` *into a kernel*
  needs an injectivity statement (`homPost_univMapIn_bijective.1` + `SES.homPost_injective` +
  `exact_homPost`). A scratch probe (compiled against `ST.Ext1`, ≈ 40 lines) proves the whole epi
  case of `L_A B`: `homDim A K = 0`, `extDim1 A K = 0`, `IsExc K` for `K = kerRep (univMapIn A B)`:
  ```lean
  have h1 : homDim A K = 0 := by
    rw [homDim_eq_zero_iff]; intro f
    apply S.homPost_injective A; apply (homPost_univMapIn_bijective A B hA.1).1
    rw [map_zero, map_zero]; exact (S.exact_homPost A).apply_apply_eq_zero f
  -- then: e1 := S.euler_post A, e2 := S.euler_pre K, e3 := S.euler_post B,
  -- r1 := S.extDim1_pre_A K, pow facts, `omega`.
  ```
* `univMapIn X Y` lives on `X.pow (homDim X Y)`; with `homDim X Y = 0` it is the zero map from the
  zero rep (both mono and epi conclusions are then trivial/degenerate) — case on `κ` first.
* `homBasis`/`extBasis` are fixed choices (`Module.finBasis`), so `univMapIn`, `univExtR`, … are
  definite objects; compare to other constructions only through `RepIso` / dimensions.
* Pitfalls: `rw [map_sum]` on vectors of `(X.pow p).V i` fails (instance path through `Rep.acg`);
  use `LinearMap.pi_ext` / `HomSp.ext_powLeft`. Write `HomSp.comp g f`, never `g.comp f`.
  `HomSp.comp_assoc` is `rfl`, so `rw [HomSp.comp_assoc]` and `change` both work.

---

## M4 — mutation of exceptional pairs in shifted form (2026-11-19, done)

File (new; nothing else edited): `lean/QuiverMutation/ST/Mutation.lean` (≈ 1150 lines). Imports
`QuiverMutation.ST.Ext1` only. **Downstream should `import QuiverMutation.ST.Mutation`.**

Acceptance: `lake build QuiverMutation.ST.Mutation` succeeds with no warnings from `ST/`; no
`sorry`/`admit`/`native_decide`/`axiom`. `#print axioms` on all 89 declarations of the file gives
`[propext, Classical.choice, Quot.sound]` (one sign lemma needs only `[propext, Quot.sound]`).
`Axioms.Literature`, `Weyl`, `NZ`, `TheoremA`, `Certificate` are not in the import closure
(`Environment.getModuleIdx?`). Journal: `M4-journal.md`.

### Conventions (checked against [ST] §4.1)
* An **exceptional pair** `(A, B)` is always passed as
  `hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0`.
* `lmutD A B` = `L_A B`: `A` moves right, `B` changes; [ST]'s `μ_i^{-1}(A, B) = (lmutD A B, A)`.
  Triangle `lmutD_tri hp : IsTri (lmutSrc A B) B (lmutD A B)`, `lmutSrc A B = A[-κ]^h`.
* `rmutD A B` = `R_B A`: `B` moves left, `A` changes; [ST]'s `μ_i(A, B) = (B, rmutD A B)`.
  Triangle `rmutD_tri hp : IsTri (rmutD A B) A (rmutTgt A B)`, `rmutTgt A B = B[κ]^h`.
* Degree data: `pairDeg X Y ∈ {0,1}` (module degree), `pairMult X Y` (`h`), `SRep.deg A B :=
  A.s - B.s + pairDeg A.X B.X` (`κ`); `SRep.ext_deg : A.ext B (A.deg B) = pairMult A.X B.X`;
  [ST, L 4.1] in degree form: `SRep.eq_deg_of_ext_ne_zero hp : A.ext B r ≠ 0 → r = A.deg B`,
  `SRep.deg_unique`.
* Module cases (`X = A.X`, `Y = B.X`; equation lemmas `lmutD_of_mono/_of_not_mono/_of_ext/_of_zero`,
  same for `rmutD`, `lmutSrc_of_*`, `rmutTgt_of_*`):

  | case | `lmutD A B` | `rmutD A B` |
  |---|---|---|
  | `Hom ≠ 0`, universal map mono | `⟨coker (X^h → Y), B.s⟩` | `⟨coker (X → Y^h), A.s - 1⟩` |
  | `Hom ≠ 0`, not mono (⇒ epi) | `⟨ker (X^h → Y), B.s + 1⟩` | `⟨ker (X → Y^h), A.s⟩` |
  | `Hom = 0 ≠ Ext¹` | `⟨univExtRObj X Y, B.s⟩` | `⟨univExtLObj X Y, A.s⟩` |
  | `Ext^•(A, B) = 0` | `B` (`lmutD_eq_self`) | `A` (`rmutD_eq_self`) |

  The `if`s use `Classical`; never unfold `lmutD`/`rmutD`, use the equation lemmas.

### Main theorems (final statements)
```lean
theorem lmutD_spec (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) :
    IsExc (lmutD A B).X ∧ (∀ r, A.ext (lmutD A B) r = 0) ∧
      (lmutD A B).cls = reflMat (cartan B0) A.cls *ᵥ B.cls                       -- = blueprint
theorem rmutD_spec (hskew) (hup) (hp : IsExc A.X ∧ IsExc B.X ∧ ∀ r, B.ext A r = 0) :
    IsExc (rmutD A B).X ∧ (∀ r, (rmutD A B).ext B r = 0) ∧
      (rmutD A B).cls = reflMat (cartan B0) B.cls *ᵥ A.cls                       -- = blueprint
-- pieces without hskew/hup: lmutD_isExc hp, ext_lmutD_eq_zero hp, lmutD_mod hp (module form);
-- rmutD_isExc, ext_rmutD_eq_zero, rmutD_mod; classes: lmutD_cls hskew hup hp, rmutD_cls.
theorem lmutD_s (A B) : (lmutD A B).s = B.s ∨ (lmutD A B).s = B.s + 1
theorem rmutD_s (A B) : (rmutD A B).s = A.s ∨ (rmutD A B).s = A.s - 1
theorem lmutD_s_of_ext (hp) (he : extDim1 A.X B.X ≠ 0) : (lmutD A B).s = B.s
theorem rmutD_s_of_ext (hp) (he : extDim1 A.X B.X ≠ 0) : (rmutD A B).s = A.s
/-- [ST, L 4.6], both directions. The `_of` forms need only the two exceptional pairs. -/
theorem ext_lmutD_lmutD_of (hXA : IsExc X.X ∧ IsExc A.X ∧ ∀ r, A.ext X r = 0)
    (hXB : IsExc X.X ∧ IsExc B.X ∧ ∀ r, B.ext X r = 0) (r : ℤ) :
    (lmutD X A).ext (lmutD X B) r = A.ext B r
theorem ext_lmutD_lmutD (h : IsExcSeq ![X, A, B]) (r : ℤ) :
    (lmutD X A).ext (lmutD X B) r = A.ext B r                                     -- = blueprint
theorem ext_rmutD_rmutD_of (hAX : IsExc A.X ∧ IsExc X.X ∧ ∀ r, X.ext A r = 0)
    (hBX : IsExc B.X ∧ IsExc X.X ∧ ∀ r, X.ext B r = 0) (r : ℤ) :
    (rmutD A X).ext (rmutD B X) r = A.ext B r
theorem ext_rmutD_rmutD (h : IsExcSeq ![A, B, X]) (r : ℤ) :
    (rmutD A X).ext (rmutD B X) r = A.ext B r
/-- [ST, L 4.7], general degree form (`hp` for the pair `(A, B)`; `W` arbitrary). -/
theorem ext_lmutD_right_eq_zero (hp) (hA : ∀ κ, A.ext B κ ≠ 0 → W.ext A (r + 1 - κ) = 0)
    (hB : W.ext B r = 0) : W.ext (lmutD A B) r = 0
theorem ext_lmutD_left_eq_zero (hp) (hA : ∀ κ, A.ext B κ ≠ 0 → A.ext W (r - 1 + κ) = 0)
    (hB : B.ext W r = 0) : (lmutD A B).ext W r = 0
theorem ext_rmutD_right_eq_zero (hp) (hA : W.ext A r = 0)
    (hB : ∀ κ, A.ext B κ ≠ 0 → W.ext B (r - 1 + κ) = 0) : W.ext (rmutD A B) r = 0
theorem ext_rmutD_left_eq_zero (hp) (hA : A.ext W r = 0)
    (hB : ∀ κ, A.ext B κ ≠ 0 → B.ext W (r + 1 - κ) = 0) : (rmutD A B).ext W r = 0
-- [ST]'s literal form, valid for κ = 1 (h1 : A.ext B 1 ≠ 0), hypotheses W.ext A r = 0, W.ext B r = 0
-- (resp. A.ext W r = 0, B.ext W r = 0):
--   ext_lmutD_right_eq_zero_of_one, ext_lmutD_left_eq_zero_of_one,
--   ext_rmutD_right_eq_zero_of_one, ext_rmutD_left_eq_zero_of_one;
-- all-degree forms (∀ r hypotheses ⇒ ∀ r conclusion): ext_{l,r}mutD_{right,left}_eq_zero_of_forall.
theorem ext_lmutD_self_eq_zero (hp) (hr : ∀ κ, A.ext B κ ≠ 0 → r + κ ≠ 1) : (lmutD A B).ext A r = 0
theorem ext_rmutD_self_eq_zero (hp) (hr : ∀ κ, A.ext B κ ≠ 0 → r + κ ≠ 1) : B.ext (rmutD A B) r = 0
theorem IsExcSeq.lmut_adj (hE : IsExcSeq E) {i j : Fin m} (hij : (j : ℕ) = i + 1) :
    IsExcSeq (fun c => if c = i then lmutD (E i) (E j) else if c = j then E i else E c)
theorem IsExcSeq.rmut_adj (hE : IsExcSeq E) {i j : Fin m} (hij : (j : ℕ) = i + 1) :
    IsExcSeq (fun c => if c = i then E j else if c = j then rmutD (E i) (E j) else E c)
theorem IsExcSeq.lmut_block (hE : IsExcSeq E) {p q : Fin m} (hpq : p ≤ q) {F : Fin m → SRep k B0}
    (hout : ∀ c, c < p ∨ q < c → F c = E c) (hq : F q = E p)
    (hin : ∀ c d : Fin m, p ≤ c → c < q → (d : ℕ) = c + 1 → F c = lmutD (E p) (E d)) : IsExcSeq F
theorem IsExcSeq.rmut_block (hE : IsExcSeq E) {p q : Fin m} (hpq : p ≤ q) {F : Fin m → SRep k B0}
    (hout : ∀ c, c < p ∨ q < c → F c = E c) (hp : F p = E q)
    (hin : ∀ c d : Fin m, p < c → c ≤ q → (c : ℕ) = d + 1 → F c = rmutD (E d) (E q)) : IsExcSeq F
theorem IsExcSeq.of_X_eq (hE : IsExcSeq E) (h : ∀ c, (F c).X = (E c).X) : IsExcSeq F
```
Helpers: `SRep.forall_ext_eq_zero_iff : (∀ r, A.ext B r = 0) ↔ homDim A.X B.X = 0 ∧ extDim1 A.X B.X
= 0`, `SRep.forall_ext_pow_left/right_eq_zero`, `SRep.ext_self_eq_zero (hA : IsExc A.X) (hr : r ≠ 0)`,
`IsExcSeq.ext_eq_zero hE (hab : a < b) : ∀ r, (E b).ext (E a) r = 0`, `ext_lmutSrc_right/left`,
`ext_rmutTgt_right/left` (`= h · Ext^{r∓κ}`), `sesZeroLeft/Right` (`0 → Y → Y`, `Y → Y → 0`),
`bil_cartan_cls : ([A],[B]) = (-1)^a (-1)^b (χ(X,Y) + χ(Y,X))`,
`bil_companion_cls : χ([A],[B]) = (-1)^a (-1)^b (hom − ext)` (both need `hskew hup`; signs are
`(-1 : ℤ) ^ s.natAbs`), `neg_one_pow_natAbs_sub_one`, `neg_one_pow_natAbs_mul_self`, the six module
cases `lmono_spec`, `lepi_spec`, `lext_spec`, `rmono_spec`, `repi_spec`, `rext_spec`.

### Deviations from the blueprint's M4
* **[ST, L 4.7] is false as literally stated when `κ ≠ 1`.** The triangle `A[-κ]^h → B → L_A B`
  gives `Ext^r(W, L_A B) ≤ Ext^r(W, B) + h·Ext^{r+1-κ}(W, A)`, not `… Ext^r(W, A)`. Brute force in
  type `A₃`/`A₄` (interval modules, shifts in `{-1,0,1}`; script `scratchpad/m4/l47check.py`):
  78 resp. 390 failures of the literal statement, all with `κ ≠ 1`, e.g.
  `A = S₁[-1], B = S₂[-1], C = S₃` (`κ = 0`, `r = 0`: `Ext^0(A, L_B C) = Ext¹(S₁, P₂) ≠ 0`); the
  general form held in every case. [ST, L 4.18] only uses `κ = 1` (`J_2` = SRep degree 1), so the
  `_of_one` forms are exactly what it needs. Also the reading `(A, C', B, D) = μ_2(…)` must be
  `μ_2^{-1}` (`C' = L_B C`); the position of `W` plays no role.
* **[ST, L 4.6] is stated in [ST] for `μ_1 μ_2` (the `R` direction)**, but L 4.18 case 3a braids
  `V_i` to the right (`L`). Both directions are proved. The `_of` forms drop the hypothesis
  `Ext^•(B, A) = 0` (only the pairs `(X, A)`, `(X, B)` are needed).
* The vanishing/exceptional parts need no `hskew`/`hup` (only the class formulas do, via `euler`).
  `lmutD_spec`/`rmutD_spec` keep the planned signature.
* Additions beyond the blueprint: degree form of L 4.1, shift lemmas, `ext_*_self_eq_zero` (the case
  `k = i` of L 4.18), block versions of `lmut_adj`/`rmut_adj`, `IsExcSeq.of_X_eq`,
  `bil_companion_cls`.
* Size ≈ 1150 lines (blueprint: 1.5–2.2k). Nothing was harder than planned; the uniform triangles
  (with `0 → B → B` in the commutation case) made L 4.6/4.7 a few lines each.

### Notes for M5
* Shift invariance of `IsExcSeq` is `IsExcSeq.of_X_eq` (it only sees `.X`); `SRep.ext_shift`
  (Rep.lean) and `SRep.ext_shift_left/right` (LES.lean) cover `ext`.
* Gram matrix entries: `bil_companion_cls hskew hup` gives `χ([V_a],[V_b]) = ±(hom − ext)`; with
  `IsExcSeq` (later → earlier vanish) entries below the diagonal are 0, the diagonal is
  `(-1)^{2|s|}·1 = 1` (`neg_one_pow_natAbs_mul_self`). Use `SRep.forall_ext_eq_zero_iff` to move
  between `IsExcSeq`'s module form and `SRep.ext`.
* Condition (2): `bil_cartan_cls` + noncrossing gives `(v_a, v_b) = −ext ≤ 0` for equal shifts.

### Notes for M6
* `ncMut` as planned uses `lmutD (V i) (V j)` (`V i ∈ S`) and `rmutD (V j) (V i)` (`V i ∈ S[-1]`):
  exactly these argument orders. The pair hypothesis for `(V i, V j)` (resp. `(V j, V i)`) comes
  from the exceptional ordering with `V_i` before (resp. after) `J_2`; for opposite shifts it also
  follows from noncrossing alone.
* `j ∈ J_2` means `(V i).ext (V j) 1 ≠ 0` (case 3a) or `(V j).ext (V i) 1 ≠ 0` (case 3b); then
  `SRep.eq_deg_of_ext_ne_zero` gives `κ = 1` and all the `_of_one` lemmas apply.
* Noncrossing check of L 4.18: both in `J_2`: `ext_lmutD_lmutD_of` / `ext_rmutD_rmutD_of` (no
  relative order of `j, k` needed). One in `J_2`, other `V_k ∉ J_2 ∪ {i}`: the four `_of_one` lemmas
  at `r = 0, -1`. `k = i`: `ext_lmutD_self_eq_zero` with `κ = 1` gives
  `(lmutD (V i) (V j)).ext (V i) r = 0` for `r ≠ 0`, and `Ext^r(V'_j, V_i[-1]) =
  (V'_j).ext (V i) (r - 1)` by `SRep.ext_shift_right`; `j = i` vs `J_2`: `ext_lmutD_eq_zero`.
  Mirror for 3b with `rmutD`/`ext_rmutD_self_eq_zero`/`ext_rmutD_eq_zero`.
* Shifts stay in `{0, -1}`: `lmutD_s` (`B.s` or `B.s + 1`) and `lmutD_s_of_ext` (`= B.s` when
  `Ext¹ ≠ 0`); `rmutD_s`, `rmutD_s_of_ext`.
* Exceptional order of `ncMut V i`: arrange `J_1 < i < J_2 < J_3` (positions `p` of `V_i`, `q` of the
  last `J_2` term), then `IsExcSeq.lmut_block` with `F = ncMut V i ∘ (τ * Fin.cycleIcc p q)`
  (Mathlib: `Fin.cycleIcc_of_le_of_le`, `cycleIcc_of_lt`, `cycleIcc_of_gt`, `cycleIcc_of_last`; they
  need `[NeZero n]`) after `IsExcSeq.of_X_eq` (the term at `q` is `V_i[-1]`, not `V_i`). Terms of the
  block not in `J_2` satisfy `Ext^•(V_i, V_k) = 0`, so `lmutD_eq_self` turns them into commutations.
  Case 3b: `IsExcSeq.rmut_block` with `(Fin.cycleIcc p q)⁻¹`.
* Classes: `lmutD_cls`/`rmutD_cls` give `s_{c_i} c_j = c_j − (c_i, c_j) c_i`; the §2.4(C) sign
  computation is `bil_cartan_cls` / `bil_companion_cls` plus `ω(x, y) = χ(y, x) − χ(x, y)`.
* `IsExcSeq ![X, A, B]` entries reduce by `rfl` (`h.1 1 : IsExc A.X` typechecks directly).

---

## M5 — exceptional sequences, noncrossing families, the conditions (2026-11-20, done)

File (new; nothing else edited): `lean/QuiverMutation/ST/Noncrossing.lean` (633 lines). Imports
`QuiverMutation.ST.Mutation` and `Mathlib.Data.Fin.Tuple.Sort` only. **Downstream should
`import QuiverMutation.ST.Noncrossing`.** Journal: `M5-journal.md`.

Acceptance: `lake build QuiverMutation.ST.Noncrossing` succeeds with no warnings from `ST/`; no
`sorry`/`admit`/`native_decide`/`axiom`. `#print axioms` on all 60 declarations: 58 give
`[propext, Classical.choice, Quot.sound]`, `skew_eq_companion` gives `[propext, Quot.sound]`,
`acyclic_of_lt` none. `Axioms.Literature`, `Weyl`, `NZ`, `TheoremA`, `Certificate`, `SeedOrder`,
`IgusaSchiffler` are not in the import closure (`Environment.getModuleIdx?`). Checked against [ST]
§1.1 (definition of noncrossing), §1.2 (Thm 1.4), §8 ("only if" proof) and L 6.1 (positives first).

### Main theorems (final statements = blueprint)
```lean
def baseNC : Fin n → SRep k B0 := fun i => ⟨simpleRep i, 0⟩       -- simp: baseNC_X, baseNC_s
theorem isNoncrossing_baseNC (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    IsNoncrossing (baseNC (k := k) (B0 := B0))
theorem IsNoncrossing.gram_unitri (hskew) (hup) (hV : IsNoncrossing V) :
    ∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ ((V (τ a)).s = -1 ∧ (V (τ b)).s = 0)) ∧
      IsUnitri ((colMat fun a => (V (τ a)).cls)ᵀ * companion B0 * colMat fun a => (V (τ a)).cls)
theorem IsNoncrossing.conditions (hskew) (hup) (hV : IsNoncrossing V)
    (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) :
    let v := fun a => (V a).cls
    (∀ a, IsRealRoot (cartan B0) (v a)) ∧
    (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
    (∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
      reflProd (cartan B0) (v ∘ τ) = coxeter B0)
```
Pieces without `hroot`: `IsNoncrossing.bil_cartan_nonpos hskew hup hV hab hs` (condition (2)),
`IsNoncrossing.exists_coxeter hskew hup hV` (condition (3)). Also, for **any** complete exceptional
sequence `E : Fin n → SRep` (no noncrossing needed): `IsExcSeq.gram_unitri hskew hup hE`,
`IsExcSeq.gram_dimv_unitri` (same with dimension vectors) and
`IsExcSeq.reflProd_eq_coxeter : reflProd (cartan B0) (fun a => (E a).cls) = coxeter B0`.
`baseNC_cls i : (baseNC i).cls = simple i`, `isExcSeq_baseNC hskew hup`.

### Sorting / linear extensions
```lean
theorem exists_perm_lt_iff_of_injective {m} {α} [LinearOrder α] (f : Fin m → α) (hf : Injective f) :
    ∃ σ : Equiv.Perm (Fin m), ∀ a b, f (σ a) < f (σ b) ↔ a < b          -- Mathlib `Tuple.sort`
theorem exists_perm_of_acyclic {m} (R : Fin m → Fin m → Prop) (hR : ∀ a, ¬ Relation.TransGen R a a) :
    ∃ σ : Equiv.Perm (Fin m), ∀ a b, R (σ a) (σ b) → a < b
lemma acyclic_of_lt (f : Fin m → ℕ) (hf : ∀ a b, R a b → f a < f b) : ∀ a, ¬ TransGen R a a
theorem isExcSeq_comp_perm (hE : ∀ a, IsExc (E a).X) (σ)
    (h : ∀ a b, a ≠ b → (homDim (E a).X (E b).X ≠ 0 ∨ extDim1 (E a).X (E b).X ≠ 0) →
      σ.symm a < σ.symm b) : IsExcSeq (E ∘ σ)
theorem IsExcSeq.symm_lt_of_ne_zero (hE : IsExcSeq (E ∘ τ)) (hab : a ≠ b)
    (h : homDim (E a).X (E b).X ≠ 0 ∨ extDim1 (E a).X (E b).X ≠ 0) : τ.symm a < τ.symm b
theorem exists_isExcSeq_of_acyclic (hE : ∀ a, IsExc (E a).X) (R) (hR : acyclic)
    (hext : ∀ a b, a ≠ b → (hom ≠ 0 ∨ ext ≠ 0) → R a b) :
    ∃ σ, IsExcSeq (E ∘ σ) ∧ ∀ a b, R (σ a) (σ b) → a < b
theorem IsNoncrossing.exists_posFirst (hV) :
    ∃ τ, IsExcSeq (V ∘ τ) ∧ ∀ a b, a < b → ¬ ((V (τ a)).s = -1 ∧ (V (τ b)).s = 0)
theorem IsNoncrossing.exists_posFirst_of (hV) (hτ : IsExcSeq (V ∘ τ)) : ∃ σ, IsExcSeq (V ∘ σ) ∧
    (positives first) ∧ ∀ a b, (V a).s = (V b).s → (σ.symm a < σ.symm b ↔ τ.symm a < τ.symm b)
```
Convention: a permutation `σ` is an order, "position `p` holds index `σ p`"; `σ.symm a` is the
position of `a`.

### Shifts, signs, the skew form
`neg_one_pow_natAbs_add`, `SRep.cls_shift : (A.shift t).cls = (-1)^|t| • A.cls`,
`SRep.cls_shift_neg_one`, `IsExcSeq.shift hE t` (any termwise shifts), `Rep.dimv_nonneg`,
`SRep.dimv_eq_smul_cls`, `SRep.cls_of_s_eq_zero`, `SRep.cls_of_s_eq_neg_one`,
`SRep.cls_nonneg_or_nonpos` (sign-coherence), `SRep.nonneg_cls_of_s_eq_zero`,
`SRep.nonpos_cls_of_s_eq_neg_one`, `SRep.cls_ne_zero (h : IsExc A.X)`,
`eq_zero_of_nonneg_of_nonpos`. Skew form: `skew_eq_companion` (verbatim copy of the `SeedOrder`
lemma, in namespace `ST`), `bil_skew_eq hskew : bil B0 x y = bil U y x - bil U x y`,
`bil_skew_cls hskew hup : bil B0 [A] [B] = (-1)^|a| (-1)^|b| ((hom(Y,X) - ext(Y,X)) - (hom(X,Y) -
ext(X,Y)))`.

### Noncrossing API (descent.md §2)
* (NC1)/(NC2) `IsNoncrossing.homDim_eq_zero_of_s_eq hV (hab : a ≠ b) (hs : (V a).s = (V b).s)`;
  (NC3) `IsNoncrossing.homDim_eq_zero_of_neg_pos hV (ha : s = -1) (hb : s = 0) : hom = 0 ∧ ext = 0`
  and `forall_ext_eq_zero_of_neg_pos` (`∀ r, (V a).ext (V b) r = 0`); (EX) `IsNoncrossing.isExc`;
  Lemma 0's L 4.1 step `hom_eq_zero_or_ext_eq_zero_of_pos_neg hV (ha : s = 0) (hb : s = -1)`.
* Constructor `isNoncrossing_of hs hE h12 h3` and `isNoncrossing_iff` (same four conditions).
* `IsNoncrossing.comp_perm hV σ : IsNoncrossing (V ∘ σ)`, `IsNoncrossing.s_eq`.
* Signs: `cls_ne_zero`, `nonneg_cls_iff : Nonneg (V a).cls ↔ (V a).s = 0`, `nonpos_cls_iff`,
  `sameSign_iff : SameSign … ↔ (V a).s = (V b).s`, `sign_cls : (if Nonneg (V a).cls then 1 else -1)
  = (-1)^|s|` (the `ε` of `cmut`).
* (LI): `det_colMat hskew hup hV : det (colMat cls) = 1 ∨ = -1`, `linearIndependent : LinearIndependent
  ℤ fun a => (V a).cls`, `smul_add_smul_eq_zero (hjl : j ≠ l) (h : p • c_j + q • c_l = 0) : p = 0 ∧
  q = 0`, `smul_eq_smul` (non-parallel: `p • c_j = q • c_l → p = 0 ∧ q = 0`), `cls_ne`, `cls_ne_neg`,
  `cls_injective`, `add_smul_ne_self (hh : h ≠ 0) : c_j + h • c_l ≠ c_j` (no `hskew`/`hup`, any
  `j, l`), `add_smul_ne_neg (hjl) (h) : c_j + h • c_l ≠ -c_j` and `add_smul_ne_zero (hjl) (h)` (any
  `h`, including `0`), `dimv_ne (hjl) : (V j).X.dimv ≠ (V l).X.dimv`. All LI lemmas except
  `add_smul_ne_self` take `hskew hup hV` in that order.

### Deviations from the blueprint's M5
* None in the statements: `baseNC`, `isNoncrossing_baseNC`, `IsNoncrossing.gram_unitri`,
  `IsNoncrossing.conditions` are verbatim. `hroot` in `conditions` is used only for (1).
* Linear extensions are built directly (`Tuple.sort` on an injective key; topological sort with key
  `#predecessors · m + index`), not via `Order/Extension/Linear.lean`.
* Condition (3) holds for **every** complete exceptional sequence (`IsExcSeq.reflProd_eq_coxeter`);
  noncrossing is used only to put positives first. This replaces [ST, §8]'s appeal to
  Crawley-Boevey/Ringel transitivity, as planned.
* Nothing in the blueprint was wrong or harder than planned. 633 lines (blueprint 0.7–1.1k),
  mostly because M4's `bil_companion_cls`, `bil_cartan_cls`, `IsExcSeq.of_X_eq` were ready.

### Notes for M6
* **Ordering lemma without cycle reasoning.** Rather than proving `¬ TransGen R a a` for
  `R = Ext-arrows ∪ (J_2 → J_3)`, build an injective potential and sort with
  `exists_perm_lt_iff_of_injective`, then get exceptionality from `isExcSeq_comp_perm`. Case 3a
  (`V_i = (X_i, 0)`): let `D` be the set of indices reachable from `J_3` by `ReflTransGen` of the
  precedence arrows `u → v :⇔ u ≠ v ∧ (hom(X_u,X_v) ≠ 0 ∨ ext(X_u,X_v) ≠ 0)`, and
  `f a = [V a negative]·2n + [a ∈ D]·n + τ⁻¹ a` for an exceptional order `τ`. Then `f` strictly
  increases along precedence arrows (signs never go negative → positive by NC3; `D` is closed;
  positions increase by `IsExcSeq.symm_lt_of_ne_zero`) and along `J_2 → J_3` (sign up for `J_2^+`;
  for `J_2^-` use `J_2^- ∩ D = ∅`). The single nontrivial fact `J_2^- ∩ D = ∅` is [ST]'s argument:
  `b ∈ J_2^- ∩ D` gives a Hom-Ext cycle `i → b ⇝ k → i` (`hom(X_i, M_b) ≠ 0`; reversed precedence
  arrows among negatives are `homExtArrow`s because NC2 kills `Hom`; `ext(X_i, M_k) ≠ 0` for
  `k ∈ J_3`), contradicting M3's `IsExcSeq.homExt_acyclic` applied to the **whole** family `V ∘ τ`,
  so no subsequence needs to be built. (In [ST]'s proof, "`A_0 ∈ J_3, A_1 ∈ J_2^-`" should read
  "`A_m ∈ J_2^-`".) `J_2 ∩ J_3 = ∅` is `hom_eq_zero_or_ext_eq_zero_of_pos_neg`. Unwound: for
  `V_i = (X,0)`, `j ∈ J_2` iff `(V i).ext (V j) 1 ≠ 0`, i.e. `ext(X, Y) ≠ 0` for `V_j = (Y,0)` and
  `hom(X, N) ≠ 0` for `V_j = (N,-1)`; `J_3` = `{(N,-1) : ext(X, N) ≠ 0}` (`ext … 2 ≠ 0`).
* §2.4(C): `cmut`'s `c i ⬝ᵥ (B0 *ᵥ c j)` is `bil B0 (c i) (c j)` by `rfl`; use `bil_skew_cls` and
  `sign_cls` (`ε = (-1)^|s_i|`), and `neg_one_pow_natAbs_mul_self` to cancel `ε²`.
* To prove `IsNoncrossing (ncMut V i)` use `isNoncrossing_of` (shifts, an exceptional order,
  NC1/NC2, NC3) or the blueprint form directly, whichever matches the L 4.18 case split.

### Notes for M7 / M12b
* M7 base case: `isNoncrossing_baseNC`, `baseNC_cls`, `IsRealRoot.simple`. For
  `speyerThomas_onlyIf` with `v a = cvec (ℓ a)`: apply `conditions` to `V ∘ ℓ`
  (`hV.comp_perm ℓ`), then `funext` to identify `v` with `fun a => (V (ℓ a)).cls` (the `let` in
  `conditions` unfolds by `intro`/`simp only []`).
* M12b Lemma 6: `IsExcSeq.gram_dimv_unitri` gives `G = Dᵀ U D` unitriangular for `D = colMat` of the
  dimension vectors in an exceptional order; entries above the diagonal are `hom - ext` by
  `transpose_colMat_mul_mul_apply` + `euler`. Lemma 0: `hom_eq_zero_or_ext_eq_zero_of_pos_neg`,
  `dimv_ne`. Strictness in Theorem 1: `add_smul_ne_self`, `add_smul_ne_neg`.

---

## M6 — noncrossing mutation, [ST, L 4.18] (`CanMutate`), class rule (2026-11-20, done)

File (new; nothing else edited): `lean/QuiverMutation/ST/CanMutate.lean` (824 lines). Imports
`QuiverMutation.ST.Noncrossing` only. **Downstream should `import QuiverMutation.ST.CanMutate`.**
Journal: `M6-journal.md`. Checked against [ST] main.tex L 4.18 (l. 852–918), L 6.1, L 6.3.

Acceptance: `lake build QuiverMutation.ST.CanMutate` succeeds with no warnings from `ST/`; no
`sorry`/`admit`/`native_decide`/`axiom`. `Lean.collectAxioms` on all 49 declarations of the file:
only `propext`, `Classical.choice`, `Quot.sound`. `Axioms.Literature`, `Weyl`, `NZ`, `TheoremA`,
`Certificate`, `SeedOrder`, `IgusaSchiffler` are not in the import closure
(`Environment.getModuleIdx?`). **Case 3b is done** (mirrored, no duality), so M6 is complete.

### Definitions (final)
```lean
noncomputable def passSet (V : Fin n → SRep k B0) (i : Fin n) : Finset (Fin n) :=   -- open Classical
  Finset.univ.filter fun j => j ≠ i ∧
    if (V i).s = 0 then (V i).ext (V j) 1 ≠ 0 else (V j).ext (V i) 1 ≠ 0
noncomputable def ncMut (V : Fin n → SRep k B0) (i : Fin n) : Fin n → SRep k B0 :=   -- = blueprint
  fun j => if j = i then ⟨(V i).X, if (V i).s = 0 then -1 else 0⟩
           else if j ∈ passSet V i then
             (if (V i).s = 0 then lmutD (V i) (V j) else rmutD (V j) (V i))
           else V j
def cmut (B0 : Mat n) (i : Fin n) (c : Fin n → Vec n) : Fin n → Vec n := fun j =>   -- = blueprint
  if j = i then -c i
  else c j + pos ((if Nonneg (c i) then 1 else -1) * (c i ⬝ᵥ (B0 *ᵥ c j))) • c i
```
`passSet` contains the explicit `j ≠ i`, so `i ∉ passSet V i` holds without hypotheses
(`self_not_mem_passSet`, `ne_of_mem_passSet`).

### Main theorems (final statements)
```lean
theorem IsNoncrossing.ncMut (hV : IsNoncrossing V) (i : Fin n) : IsNoncrossing (ncMut V i)
theorem IsNoncrossing.cls_ncMut (hskew : IsSkew B0) (hup : UpperLabelled B0) (hV : IsNoncrossing V)
    (i : Fin n) : (fun j => (ncMut V i j).cls) = cmut B0 i (fun j => (V j).cls)          -- = blueprint
theorem IsNoncrossing.isRealRoot_ncMut (hskew) (hup) (hV) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls)
    (i : Fin n) : ∀ a, IsRealRoot (cartan B0) (ncMut V i a).cls
theorem IsNoncrossing.cls_ncMut_self (hV) (i) : (ncMut V i i).cls = -(V i).cls
theorem IsNoncrossing.cls_ncMut_of_ne_pos (hskew) (hup) (hV) (hi : (V i).s = 0) (hji : j ≠ i) :
    (ncMut V i j).cls = (V j).cls + ((V i).ext (V j) 1 : ℤ) • (V i).cls
theorem IsNoncrossing.cls_ncMut_of_ne_neg (hskew) (hup) (hV) (hi : (V i).s = -1) (hji : j ≠ i) :
    (ncMut V i j).cls = (V j).cls + ((V j).ext (V i) 1 : ℤ) • (V i).cls
theorem IsNoncrossing.pos_omega_pos (hskew) (hup) (hV) (hi : (V i).s = 0) (hji : j ≠ i) :
    pos ((if Nonneg (V i).cls then 1 else -1) * bil B0 (V i).cls (V j).cls) = ((V i).ext (V j) 1 : ℤ)
theorem IsNoncrossing.pos_omega_neg (…) (hi : (V i).s = -1) (hji) : … = ((V j).ext (V i) 1 : ℤ)
```
(`cmut`'s `c i ⬝ᵥ (B0 *ᵥ c j)` is `bil B0 (c i) (c j)` by `change`/`rfl`.)

### Interface for descent.md §5 / M12b
* `@[simp] ncMut_self : ncMut V i i = ⟨(V i).X, if (V i).s = 0 then -1 else 0⟩`;
  `ncMut_self_of_pos (hi : s = 0) : … = (V i).shift (-1)`, `ncMut_self_of_neg (hi : s = -1) : … =
  (V i).shift 1`.
* `@[simp] ncMut_of_not_mem (hji : j ≠ i) (h : j ∉ passSet V i) : ncMut V i j = V j`;
  `ncMut_of_mem`, `ncMut_of_mem_pos (hi : (V i).s = 0) (h : j ∈ passSet V i) : … = lmutD (V i) (V j)`,
  `ncMut_of_mem_neg (hi : (V i).s ≠ 0) h : … = rmutD (V j) (V i)`.
* `mem_passSet_of_pos (hi : s = 0) : j ∈ passSet V i ↔ j ≠ i ∧ (V i).ext (V j) 1 ≠ 0`,
  `mem_passSet_of_neg (hi : s ≠ 0) : … ↔ j ≠ i ∧ (V j).ext (V i) 1 ≠ 0`.
* The table (descent.md §2):
  `IsNoncrossing.mem_passSet_pos_pos hV (hk : (V k).s = 0) (hj : (V j).s = 0) : j ∈ passSet V k ↔ extDim1 (V k).X (V j).X ≠ 0`,
  `mem_passSet_pos_neg (hk : s = 0) (hj : s = -1) : … ↔ homDim (V k).X (V j).X ≠ 0`,
  `IsNoncrossing.mem_passSet_neg_neg hV (hk : s = -1) (hj : s = -1) : … ↔ extDim1 (V j).X (V k).X ≠ 0`,
  `mem_passSet_neg_pos (hk : s = -1) (hj : s = 0) : … ↔ homDim (V j).X (V k).X ≠ 0`
  (the opposite-sign ones need no `hV`).
* Pair hypothesis for M4 lemmas: `IsNoncrossing.pair_of_ext_ne_zero hV (hab : a ≠ b) (h : (V a).ext
  (V b) r ≠ 0) : IsExc (V a).X ∧ IsExc (V b).X ∧ ∀ r, (V b).ext (V a) r = 0`.
* Ordering: `precArrow E u v` (`u ≠ v ∧ (hom ≠ 0 ∨ ext ≠ 0)`), the generic
  `exists_isExcSeq_sep (hτ : IsExcSeq (E ∘ τ)) S T (hST : ∀ s t, S s → T t → ¬ ReflTransGen (precArrow E) t s) :
  ∃ σ, IsExcSeq (E ∘ σ) ∧ ∀ s t, S s → T t → σ.symm s < σ.symm t`, `IsNoncrossing.exists_order_pos/neg`,
  `IsNoncrossing.homExt_acyclic` (Hom-Ext quiver of the family indexed by `Fin n`),
  `s_eq_neg_one_of_prec/rtg`, `homExtArrow_of_prec`, `rtg_homExt_of_rtg`.
* Exceptional orders of the mutated family: `IsNoncrossing.exists_isExcSeq_ncMut_pos/neg`; shifts
  `ncMut_s_pos/neg`; vanishing `ext_ncMut_pos/neg (hab : a ≠ b) (hr : r = 0 ∨ r = -1)`.

### Deviations from the blueprint's M6
* `IsNoncrossing.ncMut` takes **no `hskew`/`hup`** (they are not used: the noncrossing check is pure
  dimension chasing). `cls_ncMut` keeps them (class formulas go through `euler`).
* Ordering lemma: instead of topologically sorting "forced order + `J_2^- < J_3`", a generic
  separation lemma `exists_isExcSeq_sep` with potential `[reachable from T]·m + position` (M5's
  advice, simplified: no sign term is needed). For case 3a, `T = J_3` is taken as "`l ≠ i`,
  `l ∉ J_2`, `Ext^•(V i, V l) ≠ 0`", which is exactly what the block argument needs; the proof
  derives `V l = (N, -1)`, `ext(X_i, N) ≠ 0` from it. Only `J_2 < J_3` is arranged; `J_1 < i < J_2` is
  automatic in every exceptional order.
* Size: 824 lines (blueprint 2.0–3.0k). [ST]'s case analysis (3a/3b × positive/negative partner ×
  mono/epi) collapses because M4's lemmas are uniform in the module case and need no relative
  positions: each of the 8 pair cases (`a, b ∈ {i} ∪ J ∪ rest`) is one M4 lemma or a shift computation.
* Classes: besides `cls_ncMut`, the sharper `[V'_j] = [V_j] + dim Ext¹ · [V_i]` (`cls_ncMut_of_ne_*`)
  holds for **all** `j ≠ i` (the coefficient is `0` off `J`), and `[ε ω(c_i, c_j)]₊` equals the same
  `dim Ext¹` (`pos_omega_*`): `ε ω = e − d` with `e = dim Ext¹`, `d ≥ 0`, and `e ≠ 0 → d = 0`
  (by the pair condition, resp. [ST, L 4.1]).
* **[ST] remarks** (no new errors beyond those already recorded): (i) "we can order `J_2^-` before
  `J_3`" needs more than excluding chains `J_3 ⇝ J_2^-` (one must still extend the order; done by the
  potential); (ii) terms with no `Ext` to `V_i` inside the braided block, and terms in none of
  `J_1, J_2, J_3`, are not mentioned in the case analysis; both are covered by `lmutD_eq_self` and the
  `κ = 1` form of L 4.7 (`*_of_one`), which needs no position information; (iii) the typo
  `A_1 ∈ J_2^-` → `A_m ∈ J_2^-` (M5). The literal [ST, L 4.7] is false for `κ ≠ 1` (M4), but L 4.18
  only uses `κ = 1`, as M4 predicted.

### Notes for M7
* Induction step of `exists_noncrossing_of_seed`: with `V` for `seedOf B0 ks`, take `ncMut V k`;
  use `hV.ncMut k`, `hV.isRealRoot_ncMut hskew hup hroot k`, and
  `congrFun (hV.cls_ncMut hskew hup k) a` together with M7's `cvec_mutate_eq_cmut` (rewrite
  `t.cvec = fun a => (V a).cls` by `funext`). Sign-coherence for `cvec_mutate_eq_cmut`:
  `SRep.cls_nonneg_or_nonpos`. `seedOf_append_singleton` is in `Prelim`.
* `cmut`'s sign is `if Nonneg (c i) then 1 else -1`. The seed-side rule is `cvec_mutate_ne`
  (`SeedOrder.lean` l. 44, not importable; a 10-line copy from `Seeds.lean` definitions): `Nonneg c_k →
  c'_j = c_j + [b_kj]₊ c_k` and `Nonpos c_k → c'_j = c_j + [-b_kj]₊ c_k`. In the `Nonpos` branch the
  `cmut` sign is `-1` only if `c_k ≠ 0` (`IsNoncrossing.cls_ne_zero`), and `b_kj = c_k ⬝ᵥ (B0 *ᵥ c_j)`
  needs `B = Cᵀ B0 C` (an entry computation).

### Notes for M12b
* `J(k) = passSet V k`; the table lemmas above; `(ncMut V k) j = lmutD (V k) (V j)` resp.
  `rmutD (V j) (V k)` on `J(k)`; the pair hypothesis for `lmutD_spec`/`rmutD_spec` is
  `hV.pair_of_ext_ne_zero (ne_of_mem_passSet hj).symm ((mem_passSet_of_pos hk).1 hj).2` (positive `k`)
  resp. `hV.pair_of_ext_ne_zero (ne_of_mem_passSet hj) ((mem_passSet_of_neg hk').1 hj).2`.
* Classes for Lemma 5 / strictness: `cls_ncMut_self`, `cls_ncMut_of_ne_pos/neg` (`c_j + h c_k`, with
  `h` a `SRep.ext` that `SRep.ext_eq_homDim`/`ext_eq_extDim1 (by omega)` turns into `hom`/`ext`; for
  `j ∈ J(k)`, `h ≠ 0` is the membership itself). Shift of the new term: `hV.ncMut k` plus
  `IsNoncrossing.nonneg_cls_iff`.
* Corollary 2 induction: `hV.ncMut k` and `hV.isRealRoot_ncMut hskew hup hroot k`.
* **Pitfall:** inside `namespace IsNoncrossing` (or after `open IsNoncrossing`), `ncMut V i` means the
  theorem `IsNoncrossing.ncMut`; write `ST.ncMut V i`.

---

## M7 — the "only if" half (2026-11-20, done)

File (new; nothing else edited): `lean/QuiverMutation/ST/OnlyIf.lean` (191 lines). Imports
`QuiverMutation.ST.CanMutate` only. **Downstream should `import QuiverMutation.ST.OnlyIf`.**
Journal: `M7-journal.md`.

Acceptance: `lake build QuiverMutation.ST.OnlyIf` succeeds with no warnings from `ST/`; no
`sorry`/`admit`/`native_decide`/`axiom`. `#print axioms` on all 12 declarations of the file:
`[propext, Classical.choice, Quot.sound]` (`cvec_mutate_self`, `C_eq_colMat_cvec`:
`[propext, Quot.sound]`). `Axioms.Literature`, `Weyl`, `NZ`, `TheoremA`, `Certificate`, `SeedOrder`,
`IgusaSchiffler` are not in the import closure (`Environment.getModuleIdx?`).
**Type check against the axiom** (scratch file importing `ST.OnlyIf`, `NZ`, `SeedOrder`, outside
`ST/`):
```lean
example {n : ℕ} : type_of% (@ST.speyerThomas_onlyIf n) =
    type_of% (fun (B0 : Mat n) h1 h2 v => (speyerThomas B0 h1 h2 v).1) := by with_reducible rfl
example : @ST.speyerThomas_onlyIf = fun {n} (B0 : Mat n) h1 h2 v => (speyerThomas B0 h1 h2 v).1 := rfl
example : type_of% @ST.cvec_signCoherent' = type_of% @cvec_signCoherent := by with_reducible rfl
example : type_of% @ST.exchange_eq_cT_mul_mul_c' = type_of% @exchange_eq_cT_mul_mul_c := by
  with_reducible rfl
```
All pass (`with_reducible rfl`: the statements agree syntactically, up to binder names).

### Main theorems (final statements; namespace `QuiverMutation.ST`)
```lean
theorem cvec_mutate_eq_cmut {B0 : Mat n} {t : Seed n} (hB : t.B = t.Cᵀ * B0 * t.C)
    (hsign : ∀ a, Nonneg (t.cvec a) ∨ Nonpos (t.cvec a)) (i : Fin n) :
    (t.mutate i).cvec = cmut B0 i t.cvec                                          -- = blueprint
theorem exists_noncrossing_of_seed {k : Type} [Field k] {B0 : Mat n} (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (ks : List (Fin n)) :
    ∃ V : Fin n → SRep k B0, IsNoncrossing V ∧ (∀ a, IsRealRoot (cartan B0) (V a).cls) ∧
      (seedOf B0 ks).B = (seedOf B0 ks).Cᵀ * B0 * (seedOf B0 ks).C ∧
      ∀ a, (seedOf B0 ks).cvec a = (V a).cls                                       -- = blueprint
theorem speyerThomas_onlyIf {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) :
    (∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a) →
    ((∀ a, IsRealRoot (cartan B0) (v a)) ∧
     (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
     (∃ τ : Equiv.Perm (Fin n),
        (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProd (cartan B0) (v ∘ τ) = coxeter B0))
theorem cvec_signCoherent' {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (a : Fin n) :
    Nonneg ((seedOf B0 ks).cvec a) ∨ Nonpos ((seedOf B0 ks).cvec a)               -- = NZ
theorem exchange_eq_cT_mul_mul_c' (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) : (seedOf B0 ks).B = (seedOf B0 ks).Cᵀ * B0 * (seedOf B0 ks).C  -- = NZ
```
Helpers: `cvec_mutate_ne`, `cvec_mutate_self` (verbatim copies from `SeedOrder.lean`; same types,
checked), `C_eq_colMat_cvec : t.C = colMat t.cvec`, `transpose_mul_mul_apply_eq_dotProduct :
(t.Cᵀ * B0 * t.C) a b = t.cvec a ⬝ᵥ (B0 *ᵥ t.cvec b)`, and the one-step invariant
```lean
theorem IsNoncrossing.seed_mutate (hskew) (hup) (hV : IsNoncrossing V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls)
    {t : Seed n} (htB : IsSkew t.B) (hB : t.B = t.Cᵀ * B0 * t.C) (hc : ∀ a, t.cvec a = (V a).cls) (i : Fin n) :
    IsNoncrossing (ST.ncMut V i) ∧ (∀ a, IsRealRoot (cartan B0) (ST.ncMut V i a).cls) ∧
      (t.mutate i).B = (t.mutate i).Cᵀ * B0 * (t.mutate i).C ∧ ∀ a, (t.mutate i).cvec a = (ST.ncMut V i a).cls
```
Exports for M10:
```lean
theorem cvec_seedOf_append (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) (i : Fin n) :
    (seedOf B0 (ks ++ [i])).cvec = cmut B0 i (seedOf B0 ks).cvec
lemma cmut_comp_perm (B0 : Mat n) (ℓ : Equiv.Perm (Fin n)) (i : Fin n) (c : Fin n → Vec n) :
    cmut B0 (ℓ i) c ∘ ℓ = cmut B0 i (c ∘ ℓ)
```

### Deviations from the blueprint's M7
* `exists_noncrossing_of_seed` holds over **any** field (`k` implicit); the three main theorems
  instantiate `k := ℚ`.
* `cvec_mutate_eq_cmut` needs no nonvanishing of `c_i` (M6's advice to use `cls_ne_zero` turned out
  unnecessary): the proof branches on `Nonneg (c i)` exactly as `cmut` does; if `c_i = 0` the
  `Nonneg` branch is taken, and otherwise `Nonpos` comes from `hsign`.
* `speyerThomas_onlyIf` has the hypothesis as the antecedent of an implication (`(∃ …) → …`) rather
  than a named binder `(h : ∃ …)`; this is the same type up to the binder name, and matches the
  axiom's `.1` syntactically.
* Size: 191 lines (blueprint 0.5–0.9k). M5's `conditions`/`comp_perm`, M6's `cls_ncMut`/
  `isRealRoot_ncMut` and Prelim's NZ algebra were all ready; the B-identity step is the NZ induction
  step verbatim, with the sign taken from `SRep.cls_nonneg_or_nonpos` instead of the axiom.
* Nothing was wrong or harder than planned. Two Lean pitfalls: (i) M6's name clash appears in the
  *signature* of any declaration named `IsNoncrossing.*` (write `ST.ncMut`); (ii) a lemma named
  `Seed.foo` declared inside `namespace QuiverMutation.ST` becomes `ST.Seed.foo`, so `t.foo` dot
  notation does not find it (hence the plain name `C_eq_colMat_cvec`).

### Optional early payoff (BLUEPRINT §4.1.8; needs the user's approval, edits existing files)
The axiom can now be split: `speyerThomas_onlyIf` is a theorem, so `NZ.cvec_signCoherent` /
`exchange_eq_cT_mul_mul_c` can be replaced by `ST.cvec_signCoherent'` / `ST.exchange_eq_cT_mul_mul_c'`
(identical types), and only the "if" half would remain an axiom.

### Notes for M8 / M9
* Nothing from M7 is needed by M8 (pure combinatorics) or M9. M9's `exists_noncrossing_of_conditions`
  is stated for general `k`; M10/M13 use `k := ℚ`, which is fine since M7 is field-agnostic.

### Notes for M10
* `reachable_cmut_iff`, direction `Reachable [V] → Reachable [ncMut V i]`: from `⟨ks, ℓ, h⟩` take
  `⟨ks ++ [ℓ i], ℓ, _⟩`; then `(seedOf B0 (ks ++ [ℓ i])).cvec ∘ ℓ = cmut B0 (ℓ i) cvec ∘ ℓ =
  cmut B0 i (cvec ∘ ℓ) = cmut B0 i [V] = [ncMut V i]` by `cvec_seedOf_append`, `cmut_comp_perm`,
  `funext h`, `(hV.cls_ncMut hskew hup i).symm`. It does **not** need the M7 invariant beyond what
  `cvec_seedOf_append` packages (no relation between `V` and the seed's own noncrossing family).
* The other direction: apply the first to `hV.ncMut i` and use `cmut_cmut` (or
  `[ncMut (ncMut V i) i] = [V]` via `cls_ncMut` twice + `cmut_cmut`). For `cmut_cmut` you need
  `bil B0 x x = 0` for skew `B0`: not in the repo as a lemma, but `bil_skew_eq hskew` (M5) with
  `x = y` gives it; `Nonneg (-c) ↔ Nonpos c`, and `¬ Nonneg (-c)` for `Nonneg c`, `c ≠ 0`
  (`hV.cls_ne_zero`, `eq_zero_of_nonneg_of_nonpos`).
* `reachable_of_signedSimple`: can be done purely at the `c`-vector level with
  `cvec_seedOf_append` (compute `cmut` on `±e_j` families; at a sink `j` with `c = e_j`,
  `[b_jl]₊ = 0` so only the sign flips), no representations needed.
* `exists_noncrossing_of_seed (k := ℚ)` is the bridge "reachable ⇒ class family of a noncrossing
  family" if M10 needs it (e.g. to apply `cmut_cmut`'s side conditions to seed `c`-vectors:
  sign-coherence is `cvec_signCoherent'`, nonvanishing via `IsNoncrossing.cls_ne_zero`).

### Notes for M13
* The type-equality test pattern above works; for `speyerThomas'` use
  `example {n : ℕ} : type_of% (@speyerThomas' n) = type_of% (@speyerThomas n) := by with_reducible rfl`
  (or the proof-term equality `@speyerThomas' = @speyerThomas := rfl`, which typechecks only if the
  types agree). Mind the implicit `{n}`: `type_of% @foo` works when both have the same binder kinds.

---

## M8 — Hurwitz transitivity, [IS, Thm 1.4] (2026-11-20, done)

Files (new; nothing else edited). Journal: `M8-journal.md`.
* `lean/QuiverMutation/ST/HurwitzBasic.lean` (567 lines). Imports `ST.Prelim` only.
* `lean/QuiverMutation/ST/HurwitzWords.lean` (294 lines). Imports `ST.HurwitzBasic`.
* `lean/QuiverMutation/ST/Hurwitz.lean` (851 lines). Imports `ST.HurwitzWords`.
  **Downstream should `import QuiverMutation.ST.Hurwitz`.**

Acceptance: `lake build QuiverMutation.ST.Hurwitz` succeeds with no warnings from the three files;
no `sorry`/`admit`/`native_decide`/`axiom`. `#print axioms` on 16 declarations (the two main
theorems, `minFact_hr_canon`, `main_aux`, `tail_empty`, `lemma33`, `sign_of_split`, `eq_canon`,
`lprod_presRoots`, `exists_signChange`, `prod_ne_one_of_nodup`, `HR.symm`, `HR.of_lprod_eq`,
`IsMinFact.pairwise`, `ofFn_hurwitzWord`, `exists_prefix_min`): all `[propext, Classical.choice,
Quot.sound]`. `Axioms.Literature`, `Weyl`, `NZ`, `TheoremA`, `Certificate`, `SeedOrder`,
`IgusaSchiffler` are not in the import closure (`Environment.getModuleIdx?`). A scratch file
importing `ST.OnlyIf` and `ST.Hurwitz` together compiles (no name clashes with M1–M7).

### Main theorems (final statements; namespace `QuiverMutation.ST`)
```lean
def hurwitz (S : Mat n) {m : ℕ} (g : Bool × ℕ) (β : Fin m → Vec n) : Fin m → Vec n   -- pointwise:
  -- if g.2 + 1 < m: position g.2 ↦ (g.1 ? s_{β i} β (i+1) : β (i+1)),
  --                 position g.2+1 ↦ (g.1 ? β i : s_{β (i+1)} β i); otherwise identity
def hurwitzWord (S : Mat n) {m : ℕ} (w : List (Bool × ℕ)) (β : Fin m → Vec n) : Fin m → Vec n :=
  w.foldl (fun β g => hurwitz S g β) β                                         -- = blueprint
theorem reflProd_hurwitzWord (S : Mat n) (hS : IsCartanLike S) (w : List (Bool × ℕ))
    (β : Fin n → Vec n) (hβ : ∀ a, bil S (β a) (β a) = 2) :
    reflProd S (hurwitzWord S w β) = reflProd S β                              -- = blueprint
theorem hurwitz_transitive {B0 : Mat n} (hskew : IsSkew B0) (_hup : UpperLabelled B0)
    (r : Fin n → Vec n) (hr : ∀ a, IsRealRoot (cartan B0) (r a))
    (hprod : reflProd (cartan B0) r = coxeter B0) :
    ∃ w : List (Bool × ℕ), ∀ a,
      hurwitzWord (cartan B0) w simple a = r a ∨ hurwitzWord (cartan B0) w simple a = -r a
```
`hurwitz_transitive` is the blueprint statement (checked by applying it positionally to the
blueprint's binders in a scratch file); `hup` is unused (Hurwitz transitivity holds for every skew
`B0`), hence the name `_hup`. Also `minFact_hr_canon (hB : IsSkew B) (hβ : IsMinFact (cartan B) β) :
HR (cartan B) β (canon (cartan B)) ∧ β.length = n`: every factorization of `c` of minimal length has
length `n` (so the reflection length of `c` is `n`, a by-product of [IS]'s argument).

### API (for M9 and later)
* `HurwitzBasic`: list action `hurL`/`hwL` (recursive; `hurL_zero_cons_cons`, `hurL_succ_cons`,
  `hurL_eq_set`), bridges `ofFn_hurwitz`, `ofFn_hurwitzWord : List.ofFn (hurwitzWord S w β) =
  hwL S w (List.ofFn β)`, `hurwitzWord_nil/cons/append`; `lprod S l` (product of reflections of a
  list), `reflProd_eq_lprod`, `lprod_hurL/hwL` (norm-2 entries), `hurL_inv`, `invW`, `hwL_invW`;
  `bil_reflMat`, `reflMat_reflMat_mulVec` (`s_{s_x y} = s_x s_y s_x` for `(x,x) = 2`),
  `eq_or_eq_neg_of_reflMat_eq` (a norm-2 vector is determined up to sign by its reflection),
  `lprod_cancel_left/right`.
* `SignEq l l'` (entrywise `y = x ∨ y = -x`, a `Forall₂`) and the relation
  `HR S l l' := ∃ w, SignEq (hwL S w l) l'` with `refl`, `trans`, `symm` (needs `Norm2 S l`),
  `cons`, `append_left`, `move`, `of_signEq`, `length_eq`, `lprod_eq`, `norm2`, `realRoot`, and the
  move sequences `HR.toFront τ x B : HR S (τ ++ x :: B) (x :: (τ.map (s_x ·) ++ B))` and
  `HR.pullFront τ x B : HR S (τ ++ x :: B) ((lprod S τ *ᵥ x) :: (τ ++ B))`.
* `HurwitzWords`: `prod_mul_prod_reverse`, `prod_cancel_left/right`, `reflMat_prod_mul`
  (`s_{u v} u = u s_v`), `prod_ne_one_of_nodup`, `exists_signChange` (first sign change along any
  word), presentations `fullWord`/`gaps`/`presRoots` with **Lemma A** `lprod_presRoots`.

### How [IS]'s proof was formalized, and its gaps in this setting
* **Conventions.** [IS] write `s_{β_1} ⋯ s_{β_m} = C⁻¹ = s_n ⋯ s_1`; relabelling `s'_i = s_{n+1-i}`
  gives our `s_{r_0} ⋯ s_{r_{n-1}} = s_0 ⋯ s_{n-1}` with factors in the same order. Projective roots
  become `q_l = s_{n-1} ⋯ s_{l+1} e_l` (`prod(A) e_s` for `rword n = [n-1..0] = A ++ s :: C`), [IS]'s
  final sequence `(p_1, …, p_n)` is `canon = (q_{n-1}, …, q_0)`.
* **Minimal `m`.** [IS] take `m` minimal to get distinct `β`'s. We do the same
  (`IsMinFact`, `IsMinFact.pairwise`: entries pairwise `≠` and `≠ -`); the main argument is run on a
  minimal factorization, proving `m = n` on the way; then both `(e_i)` and `(r_i)` (length `n`) are
  minimal and Hurwitz equivalent to `canon`. Without minimality we would need `ℓ_T(c) = n`
  (Dyer), which is not available.
* **Words instead of reduced expressions** (as the blueprint suggested). A presentation is a list of
  pairs `(w_t, j_t)`; [IS]'s lexicographic minimality of `(ℓ(w_1), …)` is replaced by a
  "prefix-lexicographic" minimal presentation (`exists_prefix_min`: equal entries before position `p`
  ⇒ `|w_p|` not smaller). The exchange condition is replaced by the first sign change along a word.
* **Gap in [IS, L 1.10] (filled).** When the sign-change letter lies in a `w_p` with `p ≤ k` (inside
  the projective prefix), moving `β_i` to position `p` leaves the tail orbit, so [IS]'s
  "contradicts minimality of `L`" does not apply. The correct argument is the one [IS] give at the
  end of L 1.12: `β_i` is then a projective `p_j` with `j_{p-1} < j < j_p`, contradicting
  [IS, L 1.8(2)]. Also the letter can be one of the `s_{j_p}` *inside the prefix*; then `β_i = ±β_p`
  (distinctness). Both cases are in `tail_empty`.
* **Greedy prefix ([IS, L 1.8])** is the induction `main_aux` on the tail length, with invariant
  `hinv` ("for each split `Ppr = Q1 ++ (w, j) :: Q2`, no orbit element of `β.drop |Q1|` has an entry
  `±q` at an R-position before `j`"); the next prefix root is the one with the smallest R-position
  (`Nat.find`).
* **[IS, Cor 1.9]** "a product of distinct simple reflections is trivial only if empty (cancel letters
  two at a time)" is replaced by a coordinate argument (`prod_ne_one_of_nodup`: the last letter's
  coordinate of `u e_a` is `-1`).
* Signs: our sequences have arbitrary signs; `HR` allows sign changes, so the conclusion is `±`, as in
  the blueprint.

### Deviations from the blueprint's M8
* Three files instead of one (`HurwitzBasic`, `HurwitzWords`, `Hurwitz`); import `ST.Hurwitz`.
* `hup` unused (named `_hup`). The internal theory works with lists (`List (Vec n)`), connected to the
  `Fin`-indexed `hurwitz`/`hurwitzWord` by `ofFn_hurwitz(Word)`.
* Size: 1712 lines (blueprint 1.5–2.5k). `Kac.lean`'s word machinery (`Kac.prod`, `r_mul_r`,
  `r_mul_reflMat_mul_r`) and `ST.reflSimple_nonneg_of_ne` were enough; no group length was needed.

### Notes for M9
* `hurwitzWord` acts **first letter first** (`foldl`). `(true, i)` acts on positions `i, i+1`
  (0-indexed) by `(x, y) ↦ (s_x y, x)`, `(false, i)` by `(x, y) ↦ (y, s_y x)`; identity if
  `i + 1 ≥ m`. So `braidAct (true, i)` should put `lmutD (E i) (E (i+1))` (class `s_{[E_i]}[E_{i+1}]`)
  at position `i` and `E i` at `i+1`; `braidAct (false, i)` puts `E (i+1)` at `i` and
  `rmutD (E i) (E (i+1))` (class `s_{[E_{i+1}]}[E_i]`) at `i+1` — exactly the blueprint's M9 table.
  `cls_braidWord` then follows by induction on `w` with `hurwitzWord_cons` and a pointwise check of
  one move (`unfold hurwitz`, `split_ifs`), using M4's class formulas `[L_A B] = t_{[A]}[B]`,
  `[R_B A] = t_{[B]}[A]`.
* For `exists_noncrossing_of_conditions`: apply `hurwitz_transitive hskew hup (v ∘ τ) (h1 ∘ τ) hprod`
  to get `w` with `hurwitzWord (cartan B0) w simple a = ±v (τ a)`; braid `(S_1, …, S_n)` (classes
  `simple`, `dimv_simpleRep`) by `w`, then reshift each term by the sign.
* If a list form is more convenient, `ofFn_hurwitzWord` and `HR` are available; `HR.symm` needs
  norm-2 entries (`norm2_of_realRoot`).

---

## M9 — braid lifting and [ST, §8] "if" (2026-11-20, done)

File (new; nothing else edited): `lean/QuiverMutation/ST/Braid.lean` (282 lines). Imports
`QuiverMutation.ST.Noncrossing` and `QuiverMutation.ST.Hurwitz` only. **Downstream should
`import QuiverMutation.ST.Braid`** (and `ST.OnlyIf` / `ST.CanMutate` separately as needed; a scratch
file importing `ST.Braid` and `ST.OnlyIf` together compiles). Journal: `M9-journal.md`.

Acceptance: `lake build QuiverMutation.ST.Braid` succeeds with no warnings from `ST/Braid.lean`; no
`sorry`/`admit`/`native_decide`/`axiom`. `#print axioms` on all 14 checked declarations
(`braidAct`, `braidWord`, `braidAct_true/false`, `braidWord_append`, `IsExcSeq.braidAct`,
`IsExcSeq.braidWord`, `cls_braidAct`, `cls_braidWord`, `cls_reshift`, `IsExcSeq.isNoncrossing`,
`exists_isExcSeq_of_reflProd`, `exists_noncrossing_of_conditions`; `reshift`): `[propext,
Classical.choice, Quot.sound]` (`reshift`: `[propext, Quot.sound]`). `Axioms.Literature`, `Weyl`,
`NZ`, `TheoremA`, `Certificate`, `SeedOrder`, `IgusaSchiffler` are not in the import closure
(`Environment.getModuleIdx?`). The blueprint statements were checked by applying the theorems
positionally to the blueprint's binders in a scratch file, and `exists_noncrossing_of_conditions
(k := ℚ)` elaborates. Sources checked: [ST] main.tex §8 (l. 1151–1217), L 4.1; [HK] Prop `pr:braidaction`
(braid action on real exceptional sequences) and §4 ("The braid group action", Prop 4.6); [IS] Thm 4.1.

### Main theorems (final statements; namespace `QuiverMutation.ST`)
```lean
noncomputable def braidAct {m : ℕ} (g : Bool × ℕ) (E : Fin m → SRep k B0) : Fin m → SRep k B0
  -- same shape as `hurwitz`: if g.2 + 1 < m, position g.2 ↦ (g.1 ? lmutD (E i) (E (i+1)) : E (i+1)),
  -- position g.2 + 1 ↦ (g.1 ? E i : rmutD (E i) (E (i+1))); otherwise identity     -- = blueprint
noncomputable def braidWord {m : ℕ} (w : List (Bool × ℕ)) (E : Fin m → SRep k B0) :=
  w.foldl (fun E g => braidAct g E) E                    -- braidWord_nil/cons (simp), braidWord_append
theorem IsExcSeq.braidAct {m : ℕ} {E : Fin m → SRep k B0} (hE : IsExcSeq E) (g : Bool × ℕ) :
    IsExcSeq (ST.braidAct g E)                                                     -- no hskew/hup
theorem IsExcSeq.braidWord (hE : IsExcSeq E) (w : List (Bool × ℕ)) : IsExcSeq (ST.braidWord w E)
theorem cls_braidAct (hskew : IsSkew B0) (hup : UpperLabelled B0) (hE : IsExcSeq E) (g) (a : Fin m) :
    (ST.braidAct g E a).cls = hurwitz (cartan B0) g (fun b => (E b).cls) a
theorem cls_braidWord (hskew : IsSkew B0) (hup : UpperLabelled B0) {m : ℕ} {E : Fin m → SRep k B0}
    (hE : IsExcSeq E) (w : List (Bool × ℕ)) (a : Fin m) :
    ((w.foldl (fun E g => ST.braidAct g E) E) a).cls =
      hurwitzWord (cartan B0) w (fun b => (E b).cls) a                             -- = blueprint
def reshift (E : Fin m → SRep k B0) (u : Fin m → Vec n) : Fin m → SRep k B0 :=
  fun p => ⟨(E p).X, if Nonneg (u p) then 0 else -1⟩          -- reshift_X (simp), reshift_s, IsExcSeq.reshift
lemma cls_reshift (hE : IsExc (E p).X) (hu : (E p).cls = u p ∨ (E p).cls = -u p) :
    (reshift E u p).cls = u p
/-- [ST, §8], noncrossing check. -/
theorem IsExcSeq.isNoncrossing (hskew) (hup) {F : Fin n → SRep k B0} (hF : IsExcSeq F)
    (hs : ∀ p, (F p).s = 0 ∨ (F p).s = -1)
    (hpos : ∀ p q, p < q → ¬ ((F p).s = -1 ∧ (F q).s = 0))
    (h2 : ∀ p q, p ≠ q → (F p).s = (F q).s → bil (cartan B0) (F p).cls (F q).cls ≤ 0) :
    IsNoncrossing F
/-- [IS, Thm 4.1] (2)⇒(1), shifted form. -/
theorem exists_isExcSeq_of_reflProd (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (r : Fin n → Vec n) (hr : ∀ a, IsRealRoot (cartan B0) (r a))
    (hprod : reflProd (cartan B0) r = coxeter B0) :
    ∃ E : Fin n → SRep k B0, IsExcSeq E ∧ (∀ a, (E a).s = 0 ∨ (E a).s = -1) ∧ ∀ a, (E a).cls = r a
theorem exists_noncrossing_of_conditions (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) (h1 : ∀ a, IsRealRoot (cartan B0) (v a))
    (h2 : ∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0)
    (h3 : ∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
      reflProd (cartan B0) (v ∘ τ) = coxeter B0) :
    ∃ V : Fin n → SRep k B0, IsNoncrossing V ∧ ∀ a, (V a).cls = v a                 -- = blueprint
```
`k` is implicit (`variable {k : Type} [Field k]`), as in M7. Helpers: `braidAct_of_not_lt`,
`braidAct_true h : braidAct (true, i) E = fun c => if c = ⟨i,_⟩ then lmutD … else if c = ⟨i+1,h⟩
then E ⟨i,_⟩ else E c` and `braidAct_false` (the exact shapes of M4's `lmut_adj`/`rmut_adj`).

### [ST, §8] checked against the source
* The argument is correct. One step is implicit: [ST] check `Hom(E_i, E_j) = 0` for same-sign
  `i < j` (via (2) and L 4.1) and say the pair `E_i ∈ S`, `E_j ∈ S[-1]` (`i < j`) is automatic,
  but noncrossing also needs `Hom = 0 = Ext^{-1}` from a **negative** term to a **positive** one
  (`Ext¹(N, X) = 0 = Hom(N, X)`). This holds because the sequence is ordered positives first
  (condition (3)), so every negative term comes after every positive term and exceptionality
  kills `Ext^•(later, earlier)`. Hence the hypothesis `hpos` of `IsExcSeq.isNoncrossing` is
  needed. Checked example (`A_2`, `b_12 = 1`): `F = (S_1[-1], S_2)` is exceptional (its modules
  `(S_1, S_2)` are), (2) holds vacuously, but `Hom(S_1[-1], S_2) = Ext¹(S_1, S_2) = k ≠ 0`, so `F`
  is not noncrossing. Consistently, `(-e_1, e_2)` violates (3) (the only positives-first order gives
  `s_2 s_1 ≠ s_1 s_2`) and is not a c-vector family (the two mutations of the base seed give
  `(-e_1, e_1 + e_2)` and `(e_1, -e_2)`).
* Minor: "`[E_i]` is the reflection in `v_i`" should read "`t_{[E_i]}` is the reflection in `v_i`".
  The `b_ij ≥ 0` for `i ≥ j` typo is already in BLUEPRINT §1.
* [IS] state Thm 4.1 for algebraically closed `K` and modules (classes `±`); here no field
  hypothesis is needed and classes are exact, because the lifted braid moves are M4's shifted
  mutations (proved over any field) and the exceptional sequence starts from the simples.

### Deviations from the blueprint's M9
* None in the four planned statements (`braidAct`, `IsExcSeq.braidAct`, `cls_braidWord`,
  `exists_noncrossing_of_conditions`); `IsExcSeq.braidAct` needs no `hskew`/`hup` (it is pure
  M4), so the blueprint's `(hskew) (hup)` binders were dropped there.
* Additions: `braidWord` (the blueprint's `foldl`, by `rfl`), `cls_braidAct`, `reshift`/
  `cls_reshift`, `IsExcSeq.isNoncrossing` ([ST, §8] as a standalone lemma), and
  `exists_isExcSeq_of_reflProd` ([IS, Thm 4.1] (2)⇒(1) with exact classes).
* Size: 282 lines (blueprint 0.9–1.4k). M4's `lmut_adj`/`rmut_adj`/`lmutD_cls`/`rmutD_cls`, M5's
  `isNoncrossing_of`/`comp_perm` and M8's `hurwitz_transitive` fitted directly; defining
  `braidAct` with exactly the `if`-structure of `hurwitz` made the class check a single
  `simp only [braidAct, hurwitz, dif_pos h]; split_ifs`.

### Notes for M10
* `speyerThomas_if_of_connected`: from the conditions, `obtain ⟨V, hV, hcls⟩ :=
  exists_noncrossing_of_conditions (k := ℚ) hskew hup v h1 h2 h3`; real roots of the classes are
  `fun a => hcls a ▸ h1 a` (needed for the status-note version of `NCConnected`). Then
  `hc V hV …` gives `is` with `IsSignedSimple (is.foldl ST.ncMut V)`;
  `reachable_of_signedSimple` (applied to `(hV.ncMut …)`-iterated noncrossing, by induction) and
  `reachable_cmut_iff` along `is` (induction on `is` **generalizing `V`**:
  `(i :: is).foldl ncMut V = is.foldl ncMut (ncMut V i)`, `hV.ncMut i : IsNoncrossing (ncMut V i)`).
  Finally rewrite `fun a => (V a).cls = v` by `funext hcls`.
* `exists_noncrossing_of_conditions` produces `V = F ∘ τ.symm` with `F` an exceptional sequence;
  nothing about `V` beyond `IsNoncrossing V` and the classes should be needed.
* Pitfall (same as M6's): inside `namespace IsExcSeq`, `braidAct`/`braidWord`/`reshift` resolve to
  the theorems `IsExcSeq.braidAct` etc.; write `ST.braidAct`.

---

## M10 — reachability calculus (2026-11-20, done)

File (new; nothing else edited): `lean/QuiverMutation/ST/Reach.lean` (348 lines). Imports
`QuiverMutation.ST.OnlyIf` and `QuiverMutation.ST.Braid` only. **Downstream should
`import QuiverMutation.ST.Reach`** (it re-exports M7's `speyerThomas_onlyIf` and M9's
`exists_noncrossing_of_conditions` through its imports). Journal: `M10-journal.md`.

Acceptance: `lake build QuiverMutation.ST.Reach` succeeds with no warnings from `ST/Reach.lean`; no
`sorry`/`admit`/`native_decide`/`axiom`. `#print axioms` on all 22 declarations of the file:
`[propext, Classical.choice, Quot.sound]` (`nonneg_neg_iff`: `[propext, Quot.sound]`).
`Axioms.Literature`, `Weyl`, `NZ`, `TheoremA`, `Certificate`, `SeedOrder`, `IgusaSchiffler` are not
in the import closure (`Environment.getModuleIdx?`). **Shape check against the axiom** (scratch file
importing only `ST.Reach`; the axiom text of `Axioms/Literature.lean` l. 40–48 copied verbatim, not
imported):
```lean
example {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hc : ST.NCConnected B0) (v : Fin n → Vec n) : <the axiom's iff, verbatim> :=
  ⟨ST.speyerThomas_onlyIf B0 hskew hup v, ST.speyerThomas_if_of_connected hskew hup hc v⟩
example … : type_of% (ST.speyerThomas_if_of_connected hskew hup hc v) =
    (<axiom right side> → <axiom left side>) := by with_reducible rfl
example {n : ℕ} (B0 : Mat n) : ST.NCConnected B0 = <descent.md §5 statement> := rfl
```
All three pass.

### Definitions (final)
```lean
def Reachable (B0 : Mat n) (c : Fin n → Vec n) : Prop :=                         -- = blueprint
  ∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = c a
def IsSignedSimple {k : Type} [Field k] {B0 : Mat n} (V : Fin n → SRep k B0) : Prop :=   -- = blueprint
  ∀ a, ∃ j, (V a).cls = simple j ∨ (V a).cls = -simple j
def NCConnected (B0 : Mat n) : Prop :=                                    -- = descent.md §5
  ∀ V : Fin n → SRep ℚ B0, IsNoncrossing V → (∀ a, IsRealRoot (cartan B0) (V a).cls) →
    ∃ is : List (Fin n), IsSignedSimple (is.foldl ncMut V)
```

### Main theorems (final statements; namespace `QuiverMutation.ST`, `{B0 : Mat n}` implicit)
```lean
theorem cmut_cmut (B0 : Mat n) (hskew : IsSkew B0) (i : Fin n) (c : Fin n → Vec n)
    (hsc : Nonneg (c i) ∨ Nonpos (c i)) (hne : c i ≠ 0) : cmut B0 i (cmut B0 i c) = c  -- = blueprint
theorem reachable_cmut (hskew) (hup) {c} (h : Reachable B0 c) (i) : Reachable B0 (cmut B0 i c)
theorem reachable_cmut_iff' (hskew) (hup) {c} (i) (hsc : Nonneg (c i) ∨ Nonpos (c i)) (hne : c i ≠ 0) :
    Reachable B0 (cmut B0 i c) ↔ Reachable B0 c
theorem reachable_cmut_iff (hskew : IsSkew B0) (hup : UpperLabelled B0) {V : Fin n → SRep k B0}
    (hV : IsNoncrossing V) (i : Fin n) :
    Reachable B0 (fun a => (ncMut V i a).cls) ↔ Reachable B0 (fun a => (V a).cls)  -- any field k
theorem reachable_foldl_ncMut_iff (hskew) (hup) (hV : IsNoncrossing V) (is : List (Fin n)) :
    Reachable B0 (fun a => (is.foldl ncMut V a).cls) ↔ Reachable B0 (fun a => (V a).cls)
theorem exists_seedOf_cvec_signed (hskew) (hup) (S : Finset (Fin n))
    (hS : ∀ x ∈ S, ∀ l ∉ S, B0 x l ≤ 0) :
    ∃ ks : List (Fin n), (seedOf B0 ks).cvec = fun l => if l ∈ S then -simple l else simple l
theorem reachable_of_signedSimple (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {V : Fin n → SRep k B0} (hV : IsNoncrossing V) (hs : IsSignedSimple V) :
    Reachable B0 (fun a => (V a).cls)                                              -- = blueprint
theorem reachable_of_connected (hskew) (hup) (hc : NCConnected B0) {V : Fin n → SRep ℚ B0}
    (hV : IsNoncrossing V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) :
    Reachable B0 (fun a => (V a).cls)
theorem reachable_of_conditions (hskew) (hup) (hc : NCConnected B0) (v : Fin n → Vec n)
    (h : <conditions (1)–(3), verbatim>) : Reachable B0 v
theorem speyerThomas_if_of_connected (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hc : NCConnected B0) (v : Fin n → Vec n)
    (h : (∀ a, IsRealRoot (cartan B0) (v a)) ∧
      (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
      (∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProd (cartan B0) (v ∘ τ) = coxeter B0)) :
    ∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a  -- = blueprint
```
For M12b: `IsNoncrossing.foldl_ncMut (hV) (is) : IsNoncrossing (is.foldl ST.ncMut V)`,
`IsNoncrossing.isRealRoot_foldl_ncMut (hskew) (hup) (hV) (hroot) (is)` (M6's `isRealRoot_ncMut`
along a list; the one-step version `IsNoncrossing.isRealRoot_ncMut` is M6's), and
```lean
theorem ncConnected_of_measure (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (μ : (Fin n → SRep ℚ B0) → ℕ)
    (hμ : ∀ V : Fin n → SRep ℚ B0, IsNoncrossing V → (∀ a, IsRealRoot (cartan B0) (V a).cls) →
      ¬ IsSignedSimple V → ∃ i, μ (ncMut V i) < μ V) : NCConnected B0
```
Helpers (all in namespace `ST`; **do not redeclare these names**): `bil_self_eq_zero hskew x :
bil B0 x x = 0`, `bil_simple_simple_apply S i j : bil S (simple i) (simple j) = S i j`,
`nonneg_neg_iff : Nonneg (-v) ↔ Nonpos v`, `cmut_self B0 i c : cmut B0 i c i = -c i`,
`cmut_of_ne B0 c (hji : j ≠ i) : cmut B0 i c j = c j + pos (ε * bil B0 (c i) (c j)) • c i`
(`ε = if Nonneg (c i) then 1 else -1`), `IsNoncrossing.noArrow_of_signed hskew hup hV (ha : s = -1)
(hb : s = 0) (hxa : [V a] = -e_x) (hlb : [V b] = e_l) : B0 x l ≤ 0`.

### Deviations from the blueprint's M10
* `NCConnected` carries the real-root hypothesis (descent.md §5), as instructed.
* `reachable_cmut_iff` (and `reachable_of_signedSimple`, `reachable_foldl_ncMut_iff`) hold over
  **any** field `k` (implicit), not just `ℚ`; only `NCConnected`, `reachable_of_connected` and
  `ncConnected_of_measure` are `ℚ`-specific. Callers are unaffected (`k` is inferred).
* `reachable_cmut` (forward direction) needs no noncrossing family at all: seed `c`-vectors are
  always sign-coherent with `B = Cᵀ B⁰ C`, which `cvec_seedOf_append` packages (M7's advice was
  exact). The noncrossing hypothesis of `reachable_cmut_iff` is used only in the backward direction,
  for the side conditions of `cmut_cmut` (`SRep.cls_nonneg_or_nonpos`, `hV.cls_ne_zero`).
* `reachable_of_signedSimple` is proved at the `c`-vector level, through the order-free statement
  `exists_seedOf_cvec_signed` ("no arrow from `S` to its complement" ⇒ the seed with `c`-vectors
  `-e_l` on `S`, `e_l` off `S` is reachable). Induction `Finset.induction_on_min`: the minimum of `S`
  is mutated last, i.e. vertices are mutated in decreasing order (sinks first, since arrows go
  `i → j` for `i < j`). For a noncrossing signed-simple `V`, the vertex map `a ↦ j(a)` is injective
  by `cls_ne`/`cls_ne_neg` (hence a permutation `ℓ`), and "no arrow negative → positive" is (NC3)
  plus the Euler form: `χ(-e_x, e_l) = 0`, so `b⁰_xl = 0` for `x < l` and `b⁰_xl ≤ 0` for `x > l` by
  `hup`. Only this direction of the blueprint's "noncrossing ⇔ no arrow from a negative vertex to a
  positive one" is needed.
* Additions: `reachable_cmut`, `reachable_cmut_iff'`, `reachable_foldl_ncMut_iff`,
  `reachable_of_connected`, `reachable_of_conditions` (the requested packaging
  "`NCConnected B0` → (conditions → `Reachable`)"), `IsNoncrossing.foldl_ncMut`,
  `IsNoncrossing.isRealRoot_foldl_ncMut`, `ncConnected_of_measure`, and the helpers above.
* Size: 348 lines (blueprint 0.6–1.0k). Nothing in the blueprint was wrong or harder than planned.

### Notes for M12a
* M12a does not need M10. **Name-clash pitfall:** M12a imports only `ST/Prelim`, so it cannot see
  M10's helper names. If it declares, e.g., `ST.bil_self_eq_zero` or `ST.nonneg_neg_iff`, any later
  file importing both `ST.Chain` and `ST.Reach` fails ("environment already contains"). Before
  naming a lemma, `command grep -rn "lemma <name>\|theorem <name>" lean/QuiverMutation/ST/`.
  (`ST/HurwitzBasic.lean` already has `bil_neg_left/right`, `ST/Hurwitz.lean` has `simple_nonneg`.)

### Notes for M12b
* Target: `theorem ncConnected (hskew) (hup) : NCConnected B0`. Easiest:
  `ncConnected_of_measure hskew hup (fun V => …) (fun V hV hroot hns => ncMut_descent …)`, with
  `ncMut_descent` proved over a general field and instantiated at `k := ℚ`. The measure must be
  `ℕ`-valued: either define `size` with `natAbs` (`∑ a, ∑ j, ((V a).cls j).natAbs`), or use
  `fun V => (size V).toNat` with `Int.toNat_lt_toNat` (needs `0 < size V`, true since classes are
  nonzero) for the blueprint's `ℤ`-valued `size`.
* Lemma 6's conclusion must be `IsSignedSimple V` exactly: `∀ a, ∃ j, (V a).cls = simple j ∨
  (V a).cls = -simple j` (`simple j = Pi.single j 1`).
* Inside `namespace IsNoncrossing`, write `ST.ncMut` (M6 pitfall); `is.foldl ST.ncMut V` unfolds by
  `List.foldl_cons` (`(i :: is).foldl ncMut V = is.foldl ncMut (ncMut V i)`, definitional).
* The identifier `is` is fine in Lean 4 (used in `NCConnected`).

### Notes for M13
* `ST/Main.lean`: `import QuiverMutation.ST.Reach` and `QuiverMutation.ST.Descent`. The proof is the
  blueprint's term verbatim:
  `⟨ST.speyerThomas_onlyIf B0 hskew hup v, ST.speyerThomas_if_of_connected hskew hup (ST.ncConnected hskew hup) v⟩`;
  with `hc` in place of `ST.ncConnected hskew hup` this already compiles against the copied axiom
  text (shape check above).
* `Reachable B0 v` is definitionally the axiom's left side (`Iff.rfl`), so either form can be used.

---

## M12a — chain lemma, no local minimum, Lemma 6 (2026-11-20, done)

Files (new; nothing else edited). Both import **only** `QuiverMutation.ST.Prelim`. Journal:
`M12a-journal.md`.
* `lean/QuiverMutation/ST/Chain.lean` (256 lines): descent.md Lemmas 3 and 4.
* `lean/QuiverMutation/ST/SignedSimple.lean` (178 lines): descent.md Lemma 6 (the matrix lemma).

Acceptance: `lake build QuiverMutation.ST.Chain QuiverMutation.ST.SignedSimple` succeeds with no
warnings from either file; no `sorry`/`admit`/`native_decide`/`axiom`. `#print axioms` on
`no_nonneg_chain`, `no_local_min`, `exists_simple_of_gram`, `SignedSimple.eq_simple_aux`,
`Chain.roots`, `Chain.twoSided_rec`: `[propext, Classical.choice, Quot.sound]`.
`Axioms.Literature`, `Weyl`, `Checker` are not in the import closure. **Clash check:** a scratch
file importing `ST.Chain`, `ST.SignedSimple`, `ST.Reach`, `ST.CanMutate` and every other `ST/`
module compiles, and the two `example`s restating descent.md §5 verbatim typecheck against the
theorems.

### Main theorems (final statements = descent.md §5; namespace `QuiverMutation.ST`, `{n} {B0 : Mat n}` implicit)
```lean
theorem no_nonneg_chain (hskew : IsSkew B0) {h : ℤ} (hh : 3 ≤ h) (y : ℤ → Vec n)
    (hrec : ∀ m, y (m + 1) + y (m - 1) = h • y m)
    (h0 : IsRealRoot (cartan B0) (y 0)) (h1 : IsRealRoot (cartan B0) (y 1))
    (hp : bil (cartan B0) (y 0) (y 1) = h) (hpos : ∀ m, Nonneg (y m)) : False
theorem no_local_min (hskew : IsSkew B0) {x v : Vec n} {h : ℤ} (hh : 1 ≤ h)
    (hx : IsRealRoot (cartan B0) x) (hv : IsRealRoot (cartan B0) v)
    (hxn : Nonneg x) (hvn : Nonneg v) (hne : x ≠ v) (hp : bil (cartan B0) x v = h) :
    ¬ ((∀ i, x i ≤ v i) ∧ ∀ i, x i ≤ h * x i - v i)
theorem exists_simple_of_gram {U : Mat n} (hU : IsUnitri U) {w : Fin n → Vec n}
    (hw : ∀ a, Nonneg (w a)) (hG : IsUnitri ((colMat w)ᵀ * U * colMat w))
    (hle : ∀ a b, a < b → bil U (w a) (w b) ≤ 0) : ∀ a, ∃ i, w a = simple i
```
No auxiliary hypothesis was changed. Lemma 6 is stated for a family `w` (so `D = colMat w`, whose
column `a` is `w a`), matching `IsExcSeq.gram_dimv_unitri`'s shape.

### Helpers (namespaced; no clash risk)
* `ST.Chain`: `eq_simple_of_support` (a nonneg real root of a Cartan-like `S` supported on `{i}`
  is `e_i`), `step`, `roots` (Lemma 3 (a): `∀ m, root (y m) ∧ root (y (m+1)) ∧ (y m, y (m+1)) = h`,
  any Cartan-like `S`), `ne_simple` (Lemma 3 (b)), `sum_reflSimple`, `bil_self_eq_sum`,
  `shiftPerm`, `twoSided h x v : ℤ → Vec n` (two-sided solution of the recurrence with
  `y 0 = x`, `y 1 = v`, via `zpow` in `Equiv.Perm (Vec n × Vec n)`), `twoSided_rec`,
  `twoSided_zero/one/neg_one`, `nonneg_forward`.
* `ST.SignedSimple`: `restrict` (delete the last vertex), `restrict_isUnitri`, `bil_restrict`,
  `eq_simple_aux` (Lemma 6 with the Gram hypotheses written as `bil U (w a) (w b)` = 1 / = 0 / ≤ 0).

### How the paper proofs went
* All three proofs were formalized exactly as written in descent.md §3.3 / §3.5; **no gaps**.
* Lemma 3 (c): ordinary induction on `N : ℕ` with `∑ i, y 0 i < N` (no `height`: it lives in
  `Checker.lean`, outside Prelim's closure; no `toNat` needed).
* Lemma 6: induction on `n`, deleting vertex `Fin.last n` (`Fin.sum_univ_castSucc`) and the vector
  `w b₀` (`b₀.succAbove`, strictly monotone, so triangularity is kept). `α = D⁻¹ *ᵥ e_last` over
  `ℤ` (`det D * det D = det G = 1`, `mul_nonsing_inv`); `α ≥ 0` by `WellFoundedLT.induction`. So the
  reindexing of `B0` that descent.md §3.5 worried about never arises: `U` is arbitrary.

### Notes for M12b
* **Lemma 5, positive case** (`V_k = (X,0)`, `V_j = (N,-1)`): apply
  `no_local_min hskew (h := hom(X,N)) _ hx hn X.dimv_nonneg N.dimv_nonneg hne hp ⟨hxn, hxκ⟩` with
  `x = X.dimv = (V k).cls`, `v = N.dimv = -(V j).cls` (real root by `IsRealRoot.neg
  (isCartanLike_cartan hskew)`), `hne` from `dimv_ne`, and `hp : bil (cartan B0) x n = h` from
  `bil_cartan_cls` / `euler` with `ext(X,N) = hom(N,X) = ext(N,X) = 0` (Lemma 0). The second
  conjunct is coordinatewise: from `x ≤ dim K = h • x - n` use `Pi.sub_apply, Pi.smul_apply,
  smul_eq_mul`. Negative case: the same theorem for the pair `(n, x)`.
* `hh : 1 ≤ h` is `Nat.one_le_iff_ne_zero`/`Int` cast of `homDim X N ≠ 0`.
* **Lemma 6 application:** with `τ` the exceptional order of `IsNoncrossing.gram_unitri`/(EX) and
  `w a = (V (τ a)).X.dimv`:
  `exists_simple_of_gram (companion_isUnitri B0) (fun a => (V (τ a)).X.dimv_nonneg)
   (IsExcSeq.gram_dimv_unitri hskew hup hE) hle`, where `hle a b hab` rewrites
  `bil (companion B0) _ _` with `← euler hskew hup` and uses `hom = 0` (NC1–NC3 plus `H = ∅`).
  Then `(V (τ a)).cls = ±(V (τ a)).X.dimv` (`SRep.cls_of_s_eq_zero` / `cls_of_s_eq_neg_one`) gives
  `IsSignedSimple V` after reindexing by `τ` (`τ.surjective`).
* Do not redeclare `Chain.*`/`SignedSimple.*`; `ST.restrict` etc. are free only inside those
  namespaces.

---

## M12b — descent lemma, `NCConnected` (2026-11-20, done)

File (new; nothing else edited): `lean/QuiverMutation/ST/Descent.lean` (546 lines). Imports
`QuiverMutation.ST.Reach`, `QuiverMutation.ST.Chain`, `QuiverMutation.ST.SignedSimple` only.
**Downstream (M13) should `import QuiverMutation.ST.Descent`** (it re-exports `ST.Reach`). Journal:
`M12b-journal.md`.

Acceptance: `lake build QuiverMutation.ST.Descent` succeeds with **no warnings from
`ST/Descent.lean`** (checked on a forced rebuild); no `sorry`/`admit`/`native_decide`/`axiom`.
`#print axioms` on `ncConnected`, `ncMut_descent`, `descent_strong`, `size_ncMut_lt`,
`s_ne_of_mem_passSet`, `natAbs_cls_ncMut_le_pos/neg`, `isSignedSimple_of_no_homPair`,
`homPairSet_nonempty`, the five Lemma 0 facts, `exists_isDescentIndex`, `descentIndex_spec`,
`Descent.sum_natAbs_lt`: all `[propext, Classical.choice, Quot.sound]`. `Axioms.Literature`, `Weyl`,
`NZ`, `TheoremA`, `Certificate`, `SeedOrder`, `IgusaSchiffler`, `Checker` are not in the import
closure (`Environment.getModuleIdx?`). **Clash check:** a scratch file importing every `ST/` module
(including `Descent`) compiles. **Final-theorem check:** a scratch file importing only `ST.Reach`
and `ST.Descent` proves the axiom's statement (copied verbatim from `Axioms/Literature.lean`
l. 40–48) as
`⟨ST.speyerThomas_onlyIf B0 hskew hup v, ST.speyerThomas_if_of_connected hskew hup (ST.ncConnected hskew hup) v⟩`,
and `#print axioms` on it gives `[propext, Classical.choice, Quot.sound]`.

### Main theorems (final statements = descent.md §5; namespace `QuiverMutation.ST`, `{n} {k} [Field k] {B0 : Mat n}` implicit)
```lean
noncomputable def size (V : Fin n → SRep k B0) : ℕ := ∑ a, ∑ i, ((V a).cls i).natAbs
theorem ncMut_descent (hskew : IsSkew B0) (hup : UpperLabelled B0) {V : Fin n → SRep k B0}
    (hV : IsNoncrossing V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls)
    (hns : ¬ IsSignedSimple V) : ∃ i, size (ST.ncMut V i) < size V          -- any field k
theorem ncConnected (hskew : IsSkew B0) (hup : UpperLabelled B0) : NCConnected B0
```
`ncConnected` is `ncConnected_of_measure hskew hup size fun _ hV hroot hns => ncMut_descent …`.

### Definitions and the other statements
```lean
noncomputable def Rep.totDim (X : Rep k B0) : ℤ := ∑ i, X.dimv i
def IsHomPair (V) (a b : Fin n) : Prop := (V a).s = 0 ∧ (V b).s = -1 ∧ homDim (V a).X (V b).X ≠ 0
noncomputable def homPairSet (V) : Finset (Fin n) :=          -- descent.md's `H` (open Classical)
  Finset.univ.filter fun c => ∃ d, IsHomPair V c d ∨ IsHomPair V d c
def IsDescentIndex (V) (c : Fin n) : Prop :=
  c ∈ homPairSet V ∧ ∀ d ∈ homPairSet V, (V c).X.totDim ≤ (V d).X.totDim
lemma exists_isDescentIndex (hH : (homPairSet V).Nonempty) : ∃ c, IsDescentIndex V c   -- exists_min_image
noncomputable def descentIndex (V) (c₀ : Fin n) : Fin n        -- the argmin (junk `c₀` if `H = ∅`)
lemma descentIndex_spec (hH : (homPairSet V).Nonempty) (c₀) : IsDescentIndex V (descentIndex V c₀)
-- Lemma 0 (namespace IsNoncrossing; `h : IsHomPair V a b`):
theorem homPair_extDim1 (hV) (h) : extDim1 (V a).X (V b).X = 0
theorem homPair_euler (hV) (hskew) (hup) (h) : bil (companion B0) (V a).X.dimv (V b).X.dimv = homDim (V a).X (V b).X
theorem homPair_euler_swap (…) : bil (companion B0) (V b).X.dimv (V a).X.dimv = 0
theorem homPair_bil (…) : bil (cartan B0) (V a).X.dimv (V b).X.dimv = homDim (V a).X (V b).X
theorem homPair_bil_swap (…) : bil (cartan B0) (V b).X.dimv (V a).X.dimv = homDim (V a).X (V b).X
-- Lemma 6, application:
theorem IsNoncrossing.isSignedSimple_of_no_homPair (hskew) (hup) (hV) (hno : ∀ a b, ¬ IsHomPair V a b) :
    IsSignedSimple V
theorem IsNoncrossing.homPairSet_nonempty (hskew) (hup) (hV) (hns : ¬ IsSignedSimple V) : (homPairSet V).Nonempty
-- Lemma 2:
theorem IsNoncrossing.s_ne_of_mem_passSet (hskew) (hup) (hV) (hc : IsDescentIndex V c)
    (hj : j ∈ passSet V c) : (V j).s ≠ (V c).s
-- Lemma 5:
theorem IsNoncrossing.natAbs_cls_ncMut_le_pos (hskew) (hup) (hV) (hroot) (hc : IsDescentIndex V c)
    (hc0 : (V c).s = 0) (hj1 : (V j).s = -1) (hj : j ∈ passSet V c) (i : Fin n) :
    ((ST.ncMut V c j).cls i).natAbs ≤ ((V j).cls i).natAbs
theorem IsNoncrossing.natAbs_cls_ncMut_le_neg (…) (hc1 : (V c).s = -1) (hj0 : (V j).s = 0) (…) : (same)
-- Theorem 1, strong form, and the size drop at a descent index:
theorem IsNoncrossing.descent_strong (hskew) (hup) (hV) (hroot) (hc : IsDescentIndex V c) :
    (∀ j i, ((ST.ncMut V c j).cls i).natAbs ≤ ((V j).cls i).natAbs) ∧
    (∀ j ∈ passSet V c, (V j).s ≠ (V c).s ∧
      ∑ i, ((ST.ncMut V c j).cls i).natAbs < ∑ i, ((V j).cls i).natAbs) ∧
    (passSet V c).Nonempty
theorem IsNoncrossing.size_ncMut_lt (hskew) (hup) (hV) (hroot) (hc : IsDescentIndex V c) :
    size (ST.ncMut V c) < size V
```
Helpers (namespace `ST.Descent`, opened in the file): `totDim_lt` (`x ≤ y`, `x ≠ y` ⇒ `‖x‖ < ‖y‖`),
`sum_natAbs_lt` (sign-coherent `u, v`, `|u| ≤ |v|` coordinatewise, `u ≠ ±v` ⇒ `‖u‖₁ < ‖v‖₁`),
`natAbs_le_of_nonneg/nonpos`, `bil_cartan_dimv` (`(x, y) = χ(x, y) + χ(y, x)` on dimension
vectors), `bil_smul_sub_left/right`.

### How descent.md's proof went
* **No gap.** Lemmas 0, 2, 5, the application of Lemma 6, and Theorem 1 were formalized exactly as
  written in descent.md §3, with the case splits of §5 (shift of `V c`; mono/epi from `mono_or_epi`;
  shift of the new term).
* Lemma 5 reads the module data of the new term from M4's **module form** `lmutD_mod hp` /
  `rmutD_mod hp` (`IsExc`, `hom = ext = 0` against `V c`) rather than `lmutD_spec`, and its class
  from M6's `cls_ncMut_of_ne_pos/neg` (`c_j + h c_c`, `h = SRep.ext … 1 = homDim` by
  `SRep.ext_eq_homDim`). The shift of the new term is `(hV.ncMut c).s_eq j`; then
  `SRep.cls_of_s_eq_zero/neg_one` gives `dim K = h x - n` (resp. `dim C = h n - x`). The Euler
  computation `χ(κ, x) = h` is `euler` + `bil_smul_sub_left` + `euler` backwards on `χ(x,x)`,
  `χ(n,x)`.
* Strictness (descent.md §3.6) uses `sum_natAbs_lt` with `add_smul_ne_self` / `add_smul_ne_neg` (M5).
* The real-root hypothesis is used only in Lemma 5 (`no_local_min`); Lemma 2 and the Lemma 6
  application do not need it.

### Deviations from the blueprint / descent.md
* `size` is `ℕ`-valued (`natAbs`), as M10 advised, so `ncConnected_of_measure` applies directly.
* The argmin is over the `ℤ`-valued `Rep.totDim`; `descentIndex` is provided but the proofs use
  the predicate `IsDescentIndex` (any minimizer works).
* Size: 546 lines (descent.md estimate for M12b: 1.0–1.8k), because M12a had already done Lemma 6 and
  M4–M6 exported exactly the interfaces descent.md §5 asked for.
* Pitfall met: `omega` failed on goals `(t).natAbs ≤ (s).natAbs` when many atoms were in context
  (it did not split the `natAbs` cases); stating two tiny helpers and closing with `linarith` fixed it.

### Notes for M13
* `ST/Main.lean`: `import QuiverMutation.ST.Descent` (already brings `ST.Reach`). The proof is the
  blueprint's term verbatim:
  ```lean
  theorem speyerThomas' {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) (hup : UpperLabelled B0)
      (v : Fin n → Vec n) : <axiom statement verbatim> :=
    ⟨ST.speyerThomas_onlyIf B0 hskew hup v,
      ST.speyerThomas_if_of_connected hskew hup (ST.ncConnected hskew hup) v⟩
  ```
  This exact term already compiles against the verbatim axiom text in a scratch file (see
  Acceptance) with the standard three axioms. Put it in `namespace QuiverMutation` (the axiom's
  statement uses root-namespace names `seedOf`, `IsRealRoot`, `cartan`, …) or `open QuiverMutation`.
* The M10 shape check `type_of% … = type_of% (speyerThomas …)` can be repeated in a test file that
  imports both `ST.Main` and `Axioms.Literature` (outside `ST/`); `ST.Main` itself must not import
  the axiom.

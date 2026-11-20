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

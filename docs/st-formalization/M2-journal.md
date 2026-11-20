# M2 journal (LES, triangles)

2026-11-19 start. Read BLUEPRINT (status, §1, §4, §5 M1–M6), PROGRESS (M1 + snake probe),
descent.md §5, ST/Rep.lean.

## Index-shift check (done on paper before proving)
`SRep.ext A B r = Ext^{r - A.s + B.s}`; triangle `X → Y → Z → X[1]`, rotation `Y → Z → X[1]`.
Covariant LES `… → E^r(W,X) → E^r(W,Y) → E^r(W,Z) → E^{r+1}(W,X) → …` gives exactly the
blueprint's `ext_left` (Y ≤ X+Z; X ≤ Z(r-1)+Y; Z ≤ Y+X(r+1)). Contravariant
`… → E^{r-1}(X,W) → E^r(Z,W) → E^r(Y,W) → E^r(X,W) → E^{r+1}(Z,W) → …` gives exactly
`ext_right` (Y ≤ X+Z; X ≤ Y+Z(r+1); Z ≤ X(r-1)+Y). Blueprint statements are correct.
Rotation step: `W.ext ⟨X.X, X.s+1⟩ r = W.ext X (r+1)`, `⟨X.X, X.s+1⟩.ext W r = X.ext W (r-1)`;
the three inequalities of the rotated triangle are a permutation (with index shift) of the
original three. So induction on `IsTri` reduces to the SES base case = 6 exactness facts each.

## Connecting maps vs. extension class (computed on paper)
Ext class of E: section s of g (vertexwise), `f_j η_a = B_a s_i − s_j C_a`, `cls = [η] ∈ Ext¹(C,A)`.
* `connPost E X ψ = extPre A ψ cls` (no sign).
* `connPre E Y φ = − extPost C φ cls` (sign!). Proof: with χ f = φ, ξ g = δχ:
  `ξ_a + φ_j η_a = δ(χ∘s)_a`. No compatible splitting needed.

## Plan
1. `ST/LES.lean`: Ker/Coker/Im reps, SESs; connecting maps; 6-term exactness (12 facts);
   ext class + characterization; functoriality lemmas (extPost_comp etc.); right exactness.
2. `ST/Tri.lean` (maybe same file): `ext` shift lemmas, IsTri.ext_left/right/cls, rotations,
   shift, rot_inv, dimension corollaries; M11 export items.

## Log
- SubRep.lean draft written; building
- SubRep.lean builds (kerRep/cokerRep/imRep are `abbrev` so that `↑x` coercions work on
  `(kerRep φ).V i`; with `def` the coercion from `(kerRep φ).V i` to `X.V i` is not found).
- Next: LES.lean (generic snake chases, connPost/connPre, 12 exactness facts, extClass,
  functoriality, right exactness, SES dim inequalities, IsTri layer).
- LES.lean part 1 builds: generic chases (chase_ker_injective/exact, chase_coker_exact/surjective),
  right exactness (extPost_surjective, extPre_surjective, extDim1_le_of_*), connPost/connPre with
  `connPost_eq_mk`/`connPre_eq_mk` (SnakeLemma.δ'_eq with 17 underscores works), all 12 exactness
  facts (SES.homPost_injective … SES.extPre_surjective).
- Next: SES dimension inequalities, extClass (+ exists_section, exists_cocycle, extClass_eq,
  connPost_eq, connPre_eq), functoriality lemmas, triangle layer.
- LES.lean full draft BUILDS (653 lines): SES dim inequalities (`SES.homDim_post_A` …
  `SES.extDim1_pre_A`), extClass + connPost_eq (no sign) + connPre_eq (minus sign), functoriality,
  triangles (ext_left/ext_right/cls exactly as blueprint; shift, rot_inv, ses_rot1/2).
  Pitfall: section `variable (E)` not mentioned in statement ⇒ need `include E`.
- Next: clean warnings, axioms check, maybe extra API for M3 (cocycle extension? no — M3's job),
  PROGRESS.md.
- Added extClass_eq_zero_iff (split ⇔ class 0), connPost_comp/connPre_comp (naturality),
  SRep.ext_eq_homDim/ext_eq_extDim1, SRep.ext_pow_left/right, SRep.cls_pow. Builds clean.
- Axioms: 105 decls checked (scratchpad/m2/Ax.lean): all ⊆ [propext, Classical.choice, Quot.sound].
  Closure: Literature/Weyl/NZ/TheoremA/Certificate not imported.
- Next: review file once, write PROGRESS.md M2 section.
- PROGRESS.md M2 section appended. DONE pending final verification build.

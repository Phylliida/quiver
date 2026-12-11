import QuiverMutation.DecideWild
import QuiverMutation.SkewSel.CheckRootS
import QuiverMutation.SkewSel.TheoremAS
import QuiverMutation.SkewSel.CoxeterS
import QuiverMutation.SkewUG.RootTestB
import QuiverMutation.SkewUG.RootTestCostS

/-!
# The certificate stage for skew-symmetrizable inputs

`certStageCS d B' σ Φ Xc fuel Γ : Costed Bool` (computable) is the species form of `DecideW.certStageC`.
Let `U = companionAtS d B' σ` (diagonal `d ∘ σ`).
1. Order `Γ` so that its Euler Gram matrix is upper triangular with entries `≤ 0` above the diagonal:
   `UserImpl.tri_order` on the Gram matrix with its diagonal replaced by `1` (`diagOneS`; `tri_order` reads
   only off-diagonal entries after its diagonal test). Let `P = colMat (Γ ∘ π)`, `G = Pᵀ U P` and
   `d0 = diag G` (the root lengths of the columns).
2. `P⁻¹ = G⁻¹ Pᵀ U` by exact integral back substitution (`triSolveS`, `n` Jacobi rounds), with no Neumann series.
   `G` has diagonal `d0`, not `1`.
3. Run the capped doubling search `m = 1, 2, 4, …, 2^fuel` on `Φ^m`. At each level form the rows
   `g P⁻¹ Φ^m e_k` (`g = ±1`) and the certificate `⟨quiverOfGramS d0 G, r ∘ τ, τ.trans σ⟩` with `τ` the stable
   sign partition. Check it with `checkWithRootsCS _ d0 d B'` and the fast root test `SkewUG.rootTestCS`.

Main results (standard axioms only):
* `certStageCS_sound`: a `true` answer means `MutationAcyclic B'`. It holds for every integer matrix `B'` and
  needs no hypothesis.
* `certStageCS_complete`: for `IsSymz d B'`, assume some order `π'` of `Γ` has an acyclic Gram matrix
  (`IsAcyclicGramS`) and `det (colMat (Γ ∘ π'))` is a unit. Assume the cap test passes at the levels
  `i' ≤ i ≤ fuel`, the level-`i` coordinates are real roots of the Gram quiver, and `StOk` holds for their
  signs. Then the stage returns `true` with `Φ = coxeterAtS B' σ`.
* `cost_certStageCS_le`: the cost is at most `cCertS n Xc fuel`, a polynomial in `n`, `fuel` and `size Xc`
  (`cCertS_le`).
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew Costed
open QuiverMutation.DecideW (partPerm partPerm_first partPerm_apply partList partList_length
  getD_ofFn_perm mul_apply_eq_mulVec_simple nonneg_comp_iff cartan_submatrix colMat_comp_reorder gram_reorder)

variable {n : ℕ}

/-! ### The stable sign partition has crossings only from positive to negative -/

/-- In `partList p`, the index `a` lies in the first block iff `p (partPerm p a)`. -/
lemma partPerm_p_iff (p : Fin n → Prop) [DecidablePred p] (a : Fin n) :
    p (partPerm p a) ↔ a.val < ((List.finRange n).filter (fun x => p x)).length := by
  set L1 := (List.finRange n).filter (fun x => p x)
  set L2 := (List.finRange n).filter (fun x => ¬ p x)
  have hlen : (partList p).length = n := partList_length p
  have hL : partList p = L1 ++ L2 := rfl
  have hlen' : L1.length + L2.length = n := by rw [← List.length_append, ← hL, hlen]
  rw [partPerm_apply]
  simp only [hL]
  by_cases ha : a.val < L1.length
  · rw [List.getElem_append_left ha]
    simp only [ha, iff_true]
    simpa using (List.mem_filter.1 (List.getElem_mem (l := L1) (n := a.val) ha)).2
  · rw [List.getElem_append_right (by omega)]
    simp only [ha, iff_false]
    have := (List.mem_filter.1 (List.getElem_mem (l := L2) (n := a.val - L1.length)
      (by have := a.isLt; omega))).2
    simpa using this

/-- **The stable partition preserves the order inside each block.** An inverted pair goes from a `p`-index
to a non-`p` index. -/
lemma partPerm_cross (p : Fin n → Prop) [DecidablePred p] :
    ∀ a b, a < b → partPerm p b < partPerm p a → p (partPerm p a) ∧ ¬ p (partPerm p b) := by
  set L1 := (List.finRange n).filter (fun x => p x)
  set L2 := (List.finRange n).filter (fun x => ¬ p x)
  have hlen : (partList p).length = n := partList_length p
  have hL : partList p = L1 ++ L2 := rfl
  have hlen' : L1.length + L2.length = n := by rw [← List.length_append, ← hL, hlen]
  have hs1 : L1.Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
  have hs2 : L2.Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
  intro a b hab hba
  have hab' := Fin.lt_def.1 hab
  by_cases hb : p (partPerm p b)
  · exfalso
    have hb1 : b.val < L1.length := (partPerm_p_iff p b).1 hb
    rw [partPerm_apply, partPerm_apply] at hba
    simp only [hL] at hba
    rw [List.getElem_append_left hb1, List.getElem_append_left (by omega)] at hba
    exact absurd (List.pairwise_iff_getElem.1 hs1 a.val b.val (by omega) hb1 hab') (not_lt.2 hba.le)
  · refine ⟨?_, hb⟩
    by_contra ha
    have ha1 : ¬ a.val < L1.length := fun h => ha ((partPerm_p_iff p a).2 h)
    have hb1 : ¬ b.val < L1.length := fun h => hb ((partPerm_p_iff p b).2 h)
    rw [partPerm_apply, partPerm_apply] at hba
    simp only [hL] at hba
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hba
    have := List.pairwise_iff_getElem.1 hs2 (a.val - L1.length) (b.val - L1.length)
      (by have := a.isLt; omega) (by have := b.isLt; omega) (by omega)
    exact absurd this (not_lt.2 hba.le)

/-! ### Theorem A with the explicit labelling -/

/-- **Theorem A, Gram form, with an explicit sign order `τ`** (the proof is that of `theoremA_coreS`). -/
theorem theoremA_coreS_at {d0 d : Fin n → ℤ} {B G : Mat n} (hB : IsSymz d B) (σ : Equiv.Perm (Fin n))
    (hG : IsAcyclicGramS d0 G) (r : Fin n → Vec n)
    (hgram : ∀ a b, bil G (r a) (r b) = companionAtS d B σ a b)
    (hroots : ∀ a, IsRealRoot (cartan (quiverOfGramS d0 G)) (r a))
    (hst : StOk (companionAtS d B σ) (fun a => if Nonneg (r a) then 1 else -1))
    (τ : Equiv.Perm (Fin n)) (hpos : ∀ a b, a < b → Nonneg (r (τ b)) → Nonneg (r (τ a)))
    (hcross : ∀ a b, a < b → τ b < τ a → Nonneg (r (τ a)) ∧ ¬ Nonneg (r (τ b))) :
    (CertificateS.mk (quiverOfGramS d0 G) (r ∘ τ) (τ.trans σ)).Valid d0 d B := by
  let U := companionAtS d B σ
  let B0 := quiverOfGramS d0 G
  have hsym : IsSymz d0 B0 := quiverOfGram_isSymzS hG
  have hup : UpperLabelled B0 := quiverOfGram_upperS hG
  have hUlow (a b : Fin n) (hba : b < a) : U a b = 0 := companionS_lower _ _ a b hba
  have hUdiag (a : Fin n) : U a a = d (σ a) := companionS_diag _ _ a
  have hE (a b : Fin n) : bil (companionS d0 B0) (r a) (r b) = U a b := by
    rw [companion_quiverOfGramS hG]
    exact hgram a b
  have hsymForm (a b : Fin n) : bil (symz d0 B0) (r a) (r b) = U a b + U b a := by
    rw [bil_symz_addS hsym hup, hE, hE]
  have hneSign (a : Fin n) (hn : Nonpos (r a)) : ¬ Nonneg (r a) :=
    fun hp => (realRoot_nonneg_xorS hsym (hroots a)).2 ⟨hp, hn⟩
  have hstPair {a b : Fin n} (hab : a < b) (hss : SameSign (r a) (r b)) : U a b ≤ 0 := by
    apply (hst a b hab).1
    rcases hss with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [ha, hb]
    · simp [hneSign a ha, hneSign b hb]
  have hob (a b : Fin n) (hab : a ≠ b) (hss : SameSign (r a) (r b)) :
      bil (symz d0 B0) (r a) (r b) ≤ 0 := by
    rw [hsymForm]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [hUlow b a h, add_zero]
      exact hstPair h hss
    · rw [hUlow a b h, zero_add]
      exact hstPair h (hss.imp And.symm And.symm)
  have hsσ : IsSymz (d ∘ σ) (relabel σ B) :=
    ⟨fun a => hB.pos (σ a), fun a b => hB.2 (σ a) (σ b)⟩
  have hUex : Uᵀ - U = Om (d ∘ σ) (relabel σ B) := transpose_sub_companionS hsσ
  have hex (a b : Fin n) : Om d B (σ a) (σ b) = bil (Om d0 B0) (r a) (r b) := by
    have hab := congrFun (congrFun hUex a) b
    change U b a - U a b = Om d B (σ a) (σ b) at hab
    rw [← hab, ← transpose_sub_companionS hsym]
    have hsub : bil ((companionS d0 B0)ᵀ - companionS d0 B0) (r a) (r b) =
        bil (companionS d0 B0)ᵀ (r a) (r b) - bil (companionS d0 B0) (r a) (r b) := by
      simp only [bil, sub_mulVec, dotProduct_sub]
    rw [hsub, bil_transposeS, hE, hE]
  refine ⟨hsym, hup, fun a => hroots (τ a), fun a b hab => hob (τ a) (τ b) (τ.injective.ne hab),
    ?_, ?_, ?_, fun a b => hex (τ a) (τ b)⟩
  · rintro a b hab ⟨ha, hb⟩
    exact hneSign (τ a) ha (hpos a b hab hb)
  · intro a b hba
    change bil (companionS d0 B0) (r (τ a)) (r (τ b)) = 0
    rw [hE]
    rcases lt_trichotomy (τ b) (τ a) with h | h | h
    · exact hUlow (τ a) (τ b) h
    · exact ((ne_of_lt hba) (τ.injective h)).elim
    · obtain ⟨hp, hn⟩ := hcross b a hba h
      exact (hst (τ a) (τ b) h).2 (by simp [hn]) (by simp [hp])
  · intro a
    change bil (companionS d0 B0) (r (τ a)) (r (τ a)) = d (σ (τ a))
    rw [hE, hUdiag]

/-! ### Ordering a Gram matrix with arbitrary diagonal -/

/-- The matrix with its diagonal replaced by `1` (the input of `UserImpl.tri_order`). -/
def diagOneS (G : Mat n) : Mat n := fun i j => if i = j then 1 else G i j

lemma diagOneS_submatrix (G : Mat n) (π : Equiv.Perm (Fin n)) :
    (diagOneS G).submatrix π π = diagOneS (G.submatrix π π) := by
  ext a b
  simp only [diagOneS, submatrix_apply, π.injective.eq_iff]

/-- The Gram matrix `Pᵀ U P` of the columns `C ∘ π`. -/
abbrev gramAt (U : Mat n) (C : Fin n → Vec n) (π : Equiv.Perm (Fin n)) : Mat n :=
  (colMat (C ∘ π))ᵀ * U * colMat (C ∘ π)

lemma gramAt_eq (U : Mat n) (C : Fin n → Vec n) (π : Equiv.Perm (Fin n)) :
    gramAt U C π = (Matrix.of C * U * (Matrix.of C)ᵀ).submatrix π π :=
  (UserImpl.gram_rows_submatrix U C π).symm

/-- **Soundness of the order**: an output of `tri_order` on `diagOneS` of the Gram matrix is an order with upper
triangular Gram matrix and entries `≤ 0` above the diagonal. -/
theorem tri_orderS_sound {U : Mat n} {C : Fin n → Vec n} {l : List (Fin n)}
    (h : UserImpl.tri_order (diagOneS (Matrix.of C * U * (Matrix.of C)ᵀ)) = some l) :
    ∃ π : Equiv.Perm (Fin n), List.ofFn π = l ∧ (∀ a b, b < a → gramAt U C π a b = 0) ∧
      ∀ a b, a < b → gramAt U C π a b ≤ 0 := by
  obtain ⟨π, hl, hU, hneg⟩ := UserImpl.tri_order_sound h
  refine ⟨π, hl, fun a b hba => ?_, fun a b hab => ?_⟩
  · have := hU.lower a b hba
    rw [diagOneS_submatrix] at this
    simpa [diagOneS, ne_of_gt hba, gramAt_eq] using this
  · have := hneg a b hab
    simpa [diagOneS, π.injective.ne (ne_of_lt hab), gramAt_eq] using this

/-- **Completeness of the order**: if some order has an upper triangular Gram matrix with entries `≤ 0` above the
diagonal, `tri_order` succeeds. -/
theorem tri_orderS_complete {U : Mat n} {C : Fin n → Vec n} {π : Equiv.Perm (Fin n)}
    (hlow : ∀ a b, b < a → gramAt U C π a b = 0) (hneg : ∀ a b, a < b → gramAt U C π a b ≤ 0) :
    (UserImpl.tri_order (diagOneS (Matrix.of C * U * (Matrix.of C)ᵀ))).isSome := by
  refine UserImpl.tri_order_complete ⟨π, ⟨fun a => ?_, fun a b hba => ?_⟩, fun a b hab => ?_⟩
  · simp [diagOneS]
  · rw [diagOneS_submatrix]
    have := hlow a b hba
    rw [gramAt_eq] at this
    simpa [diagOneS, ne_of_gt hba] using this
  · have := hneg a b hab
    rw [gramAt_eq, submatrix_apply] at this
    simpa [diagOneS, π.injective.ne (ne_of_lt hab)] using this

/-! ### Exact back substitution -/

/-- One Jacobi round for `G X = Y` with `G` upper triangular. -/
def triStepS (G Y X : Mat n) : Mat n :=
  Matrix.of fun i k => (Y i k - ∑ j, if i < j then G i j * X j k else 0) / G i i

/-- `t` Jacobi rounds from `0`. -/
def triSolveS (G Y : Mat n) : ℕ → Mat n
  | 0 => 0
  | t + 1 => triStepS G Y (triSolveS G Y t)

/-- After `t` rounds the rows `i` with `n ≤ i + t` are exact. -/
lemma triSolveS_rows {G Y X : Mat n} (hlow : ∀ i j, j < i → G i j = 0) (hdiag : ∀ i, G i i ≠ 0)
    (hX : G * X = Y) : ∀ (t : ℕ) (i k : Fin n), n ≤ i.val + t → triSolveS G Y t i k = X i k := by
  intro t
  induction t with
  | zero => intro i k h; exact absurd i.isLt (by omega)
  | succ t ih =>
    intro i k h
    simp only [triSolveS, triStepS, of_apply]
    have hsum : (∑ j, if i < j then G i j * triSolveS G Y t j k else 0) =
        ∑ j, if i < j then G i j * X j k else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rw [ih j k (by have := Fin.lt_def.1 hij; omega)]
      · rfl
    have hY : Y i k = G i i * X i k + ∑ j, if i < j then G i j * X j k else 0 := by
      rw [← hX, mul_apply]
      have hsplit : ∀ j, G i j * X j k =
          (if j = i then G i i * X i k else 0) + (if i < j then G i j * X j k else 0) := by
        intro j
        rcases lt_trichotomy j i with hj | rfl | hj
        · rw [hlow i j hj, zero_mul, if_neg (ne_of_lt hj), if_neg (not_lt.2 hj.le), add_zero]
        · simp
        · rw [if_neg (ne_of_gt hj), if_pos hj, zero_add]
      rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsum, hY, add_sub_cancel_right, Int.mul_ediv_cancel_left _ (hdiag i)]

/-- **Back substitution is exact**: for `G` upper triangular with nonzero diagonal, `n` rounds solve
`G X = Y` whenever an integral solution exists. -/
theorem triSolveS_eq {G Y X : Mat n} (hlow : ∀ i j, j < i → G i j = 0) (hdiag : ∀ i, G i i ≠ 0)
    (hX : G * X = Y) : triSolveS G Y n = X := by
  ext i k
  exact triSolveS_rows hlow hdiag hX n i k (by omega)

/-- The costed back substitution: `n` rounds of `n²` entries, each a sum of `n` products. -/
def triSolveCS (G Y : Mat n) : Costed (Mat n) := do
  tick (n * (3 * n * n * n + 2 * n * n))
  pure (triSolveS G Y n)

/-! ### The search -/

/-- The candidate certificate at the coordinate matrix `R` and sign `g`: rows `g · R e_k`, labelled by the
stable sign partition. -/
def certS (B0 : Mat n) (σ : Equiv.Perm (Fin n)) (R : Mat n) (g : ℤ) : CertificateS n :=
  let r : Fin n → Vec n := fun k => g • fun i => R i k
  ⟨B0, r ∘ partPerm (fun k => Nonneg (r k)), (partPerm (fun k => Nonneg (r k))).trans σ⟩

/-- One sign `g`: build the candidate and run the costed checker with the fast real-root test. -/
def tryGS (d0 d : Fin n → ℤ) (B' : Mat n) (σ : Equiv.Perm (Fin n)) (B0 R : Mat n) (g : ℤ) : Costed Bool := do
  tick (2 * n * n)
  checkWithRootsCS (certS B0 σ R g) d0 d B' (SkewUG.rootTestCS (cartan B0))

/-- **The capped doubling search.** At `M = Φ^m`: the rows `R = P⁻¹ M`, the cap test, both signs, and, if
neither passes and fuel is left, `M ↦ M²`. -/
def searchCS (d0 d : Fin n → ℤ) (B' : Mat n) (σ : Equiv.Perm (Fin n)) (B0 Pinv : Mat n) (Xc : ℕ) :
    ℕ → Mat n → Costed Bool
  | f, M => do
    tick (2 * n * n * n + n * n)
    if ∀ i j, |(Pinv * M) i j| ≤ (Xc : ℤ) then do
      let b1 ← tryGS d0 d B' σ B0 (Pinv * M) 1
      let b2 ← tryGS d0 d B' σ B0 (Pinv * M) (-1)
      if b1 || b2 then pure true
      else match f with
        | 0 => pure false
        | f + 1 => do
          tick (2 * n * n * n)
          searchCS d0 d B' σ B0 Pinv Xc f (M * M)
    else pure false

/-- **The certificate stage** for a symmetrizer `d` of `B'`, the order `σ`, the Coxeter matrix `Φ`, the cap
`Xc`, `fuel` doublings, and the output `Γ` of ACCEL-R. -/
def certStageCS (d : Fin n → ℤ) (B' : Mat n) (σ : Equiv.Perm (Fin n)) (Φ : Mat n) (Xc fuel : ℕ)
    (Γ : Fin n → Vec n) : Costed Bool := do
  tick (DecideW.cTri n + n * n)
  let U := companionAtS d B' σ
  match UserImpl.tri_order (diagOneS (Matrix.of Γ * U * (Matrix.of Γ)ᵀ)) with
  | none => pure false
  | some l => do
    tick (4 * n * n * n + 2 * n * n)
    let P := colMat fun a => Γ (l.getD a.val a)
    let G := Pᵀ * U * P
    let Pinv ← triSolveCS G (Pᵀ * U)
    searchCS (fun a => G a a) d B' σ (quiverOfGramS (fun a => G a a) G) Pinv Xc fuel Φ

/-! ### Soundness -/

lemma tryGS_sound {d0 d : Fin n → ℤ} {B' : Mat n} {σ : Equiv.Perm (Fin n)} {B0 R : Mat n} {g : ℤ}
    (h : (tryGS d0 d B' σ B0 R g).val = true) : MutationAcyclic B' := by
  simp only [tryGS, val_bind] at h
  have e := val_checkWithRootsCS (c := certS B0 σ R g) (d0 := d0) (d := d) (B := B')
    (SkewUG.rootTestCS (cartan B0)) (fun hs v => SkewUG.rootTestCS_iff_cartan hs v)
  rw [e] at h
  exact CertificateS.mutationAcyclic_of_check h

lemma searchCS_sound {d0 d : Fin n → ℤ} {B' : Mat n} {σ : Equiv.Perm (Fin n)} {B0 Pinv : Mat n} {Xc : ℕ} :
    ∀ (f : ℕ) (M : Mat n), (searchCS d0 d B' σ B0 Pinv Xc f M).val = true → MutationAcyclic B' := by
  intro f
  induction f with
  | zero =>
    intro M h
    simp only [searchCS, val_bind] at h
    split_ifs at h with h1
    simp only [val_bind] at h
    split_ifs at h with h2
    · rcases Bool.or_eq_true_iff.1 h2 with h3 | h3
      · exact tryGS_sound h3
      · exact tryGS_sound h3
  | succ f ih =>
    intro M h
    simp only [searchCS, val_bind] at h
    split_ifs at h with h1
    simp only [val_bind] at h
    split_ifs at h with h2
    · rcases Bool.or_eq_true_iff.1 h2 with h3 | h3
      · exact tryGS_sound h3
      · exact tryGS_sound h3
    · simp only [val_bind] at h; exact ih _ h

/-- **Soundness of the certificate stage.** A `true` answer proves that `B'` is mutation-acyclic. There are no
hypotheses: every accepted certificate is checked exactly. -/
theorem certStageCS_sound {d : Fin n → ℤ} {B' : Mat n} {σ : Equiv.Perm (Fin n)} {Φ : Mat n} {Xc fuel : ℕ}
    {Γ : Fin n → Vec n} (h : (certStageCS d B' σ Φ Xc fuel Γ).val = true) : MutationAcyclic B' := by
  simp only [certStageCS, val_bind] at h
  split at h
  · simp at h
  · simp only [val_bind, triSolveCS] at h
    exact searchCS_sound _ _ h

/-! ### Completeness -/

lemma coxPowS_two_pow_succ (B : Mat n) (e : ℕ) :
    coxPowS B ((2 ^ e : ℕ) : ℤ) * coxPowS B ((2 ^ e : ℕ) : ℤ) = coxPowS B ((2 ^ (e + 1) : ℕ) : ℤ) := by
  rw [← coxPowS_add]; congr 1; push_cast; ring

lemma tryGS_complete {d0 d : Fin n → ℤ} {B' : Mat n} {σ : Equiv.Perm (Fin n)} {B0 R : Mat n} {g : ℤ}
    (hv : (certS B0 σ R g).Valid d0 d B') : (tryGS d0 d B' σ B0 R g).val = true := by
  simp only [tryGS, val_bind]
  have e := val_checkWithRootsCS (c := certS B0 σ R g) (d0 := d0) (d := d) (B := B')
    (SkewUG.rootTestCS (cartan B0)) (fun hs v => SkewUG.rootTestCS_iff_cartan hs v)
  rw [e]
  exact CertificateS.check_complete hv

/-- **Completeness of the doubling search**: if at some level `i ≤ f` (exponent `2^{e+i}`) one of the signs
passes, and the cap test passes at all levels up to `i`, the search returns `true`. -/
lemma searchCS_complete {d0 d : Fin n → ℤ} {B' : Mat n} {σ : Equiv.Perm (Fin n)} {B0 Pinv : Mat n} {Xc : ℕ}
    (Bσ : Mat n) :
    ∀ (f e : ℕ), (∃ i ≤ f, (∀ i' ≤ i, ∀ a b,
        |(Pinv * coxPowS Bσ ((2 ^ (e + i') : ℕ) : ℤ)) a b| ≤ (Xc : ℤ)) ∧
      ((tryGS d0 d B' σ B0 (Pinv * coxPowS Bσ ((2 ^ (e + i) : ℕ) : ℤ)) 1).val = true ∨
        (tryGS d0 d B' σ B0 (Pinv * coxPowS Bσ ((2 ^ (e + i) : ℕ) : ℤ)) (-1)).val = true)) →
      (searchCS d0 d B' σ B0 Pinv Xc f (coxPowS Bσ ((2 ^ e : ℕ) : ℤ))).val = true := by
  intro f
  induction f with
  | zero =>
    rintro e ⟨i, hi, hcap, hpass⟩
    obtain rfl : i = 0 := by omega
    have hc0 := hcap 0 le_rfl
    simp only [add_zero] at hc0 hpass
    simp only [searchCS, val_bind]
    rw [if_pos hc0]
    simp only [val_bind]
    have : ((tryGS d0 d B' σ B0 (Pinv * coxPowS Bσ ((2 ^ e : ℕ) : ℤ)) 1).val ||
        (tryGS d0 d B' σ B0 (Pinv * coxPowS Bσ ((2 ^ e : ℕ) : ℤ)) (-1)).val) = true := by
      rcases hpass with h | h <;> simp only [h, Bool.true_or, Bool.or_true]
    rw [if_pos this]; rfl
  | succ f ih =>
    rintro e ⟨i, hi, hcap, hpass⟩
    simp only [searchCS, val_bind]
    have hc0 := hcap 0 (Nat.zero_le _)
    simp only [add_zero] at hc0
    rw [if_pos hc0]
    simp only [val_bind]
    by_cases h2 : ((tryGS d0 d B' σ B0 (Pinv * coxPowS Bσ ((2 ^ e : ℕ) : ℤ)) 1).val ||
        (tryGS d0 d B' σ B0 (Pinv * coxPowS Bσ ((2 ^ e : ℕ) : ℤ)) (-1)).val) = true
    · rw [if_pos h2]; rfl
    · rw [if_neg h2]
      simp only [val_bind]
      rw [coxPowS_two_pow_succ]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exfalso; apply h2
        simp only [add_zero] at hpass
        rcases hpass with h | h <;> simp only [h, Bool.true_or, Bool.or_true]
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        refine ih (e + 1) ⟨i', by omega, fun i'' hi'' => ?_, ?_⟩
        · have := hcap (i'' + 1) (by omega)
          rwa [show e + (i'' + 1) = e + 1 + i'' by ring] at this
        · rwa [show e + (i' + 1) = e + 1 + i' by ring] at hpass

lemma submatrix_id_mulVecS (A : Mat n) (ρ : Equiv.Perm (Fin n)) (x : Vec n) :
    A.submatrix ρ id *ᵥ x = (A *ᵥ x) ∘ ρ := by
  ext i; simp [mulVec, dotProduct]

/-- **Changing the order of the basis**: the inverse of the reordered column matrix is the row-reordered
inverse. -/
lemma inv_reorderS {Γ : Fin n → Vec n} {π' π : Equiv.Perm (Fin n)} (hdet : IsUnit (colMat (Γ ∘ π')).det) :
    (colMat (Γ ∘ π)) * ((colMat (Γ ∘ π'))⁻¹).submatrix (π.trans π'.symm) id = 1 ∧
      (colMat (Γ ∘ π))⁻¹ = ((colMat (Γ ∘ π'))⁻¹).submatrix (π.trans π'.symm) id := by
  have hPP : (colMat (Γ ∘ π'))⁻¹ * colMat (Γ ∘ π') = 1 := nonsing_inv_mul _ hdet
  have hcol : colMat (Γ ∘ π) = (colMat (Γ ∘ π')).submatrix id (π.trans π'.symm) := by
    ext i a; simp [colMat, Equiv.trans_apply]
  have hleft : ((colMat (Γ ∘ π'))⁻¹).submatrix (π.trans π'.symm) id * colMat (Γ ∘ π) = 1 := by
    rw [hcol, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hPP, Matrix.submatrix_one_equiv]
  exact ⟨mul_eq_one_comm.1 hleft, Matrix.inv_eq_left_inv hleft⟩

/-- **Validity at the computed order.** If the order `π'` of `Γ` has an acyclic Gram matrix and a unimodular
column matrix, and the level-`m` coordinates are real roots of its Gram quiver with `StOk` signs, then for every
order `π` with upper triangular obtuse Gram matrix the candidate `certS` at `π` is valid. -/
theorem valid_reorderS {d : Fin n → ℤ} {B' : Mat n} (hB' : IsSymz d B') (σ : Equiv.Perm (Fin n))
    {Γ : Fin n → Vec n} {π' π : Equiv.Perm (Fin n)}
    (hG' : IsAcyclicGramS (fun a => gramAt (companionAtS d B' σ) Γ π' a a) (gramAt (companionAtS d B' σ) Γ π'))
    (hdet : IsUnit (colMat (Γ ∘ π')).det)
    (hlow : ∀ a b, b < a → gramAt (companionAtS d B' σ) Γ π a b = 0)
    (hneg : ∀ a b, a < b → gramAt (companionAtS d B' σ) Γ π a b ≤ 0)
    (m : ℤ) {g : ℤ} (hg : g = 1 ∨ g = -1)
    (hroots : ∀ k, IsRealRoot (cartan (quiverOfGramS (fun a => gramAt (companionAtS d B' σ) Γ π' a a)
        (gramAt (companionAtS d B' σ) Γ π')))
      ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPowS (relabel σ B') m *ᵥ simple k)))
    (hst : StOk (companionAtS d B' σ) (fun k => if Nonneg (g • ((colMat (Γ ∘ π'))⁻¹ *ᵥ
      (coxPowS (relabel σ B') m *ᵥ simple k))) then 1 else -1)) :
    (certS (quiverOfGramS (fun a => gramAt (companionAtS d B' σ) Γ π a a) (gramAt (companionAtS d B' σ) Γ π)) σ
      ((colMat (Γ ∘ π))⁻¹ * coxPowS (relabel σ B') m) g).Valid
        (fun a => gramAt (companionAtS d B' σ) Γ π a a) d B' := by
  obtain ⟨hPinv1, hinv⟩ := inv_reorderS (π := π) hdet
  rw [← hinv] at hPinv1
  have hpres : (coxPowS (relabel σ B') m)ᵀ * companionAtS d B' σ * coxPowS (relabel σ B') m =
      companionAtS d B' σ :=
    coxPowS_preserves (d := d ∘ σ) ⟨fun a => hB'.pos (σ a), fun a b => hB'.2 (σ a) (σ b)⟩ m
  set U := companionAtS d B' σ with hUdef
  set ρ := π.trans π'.symm with hρ
  set M := coxPowS (relabel σ B') m with hM
  set P := colMat (Γ ∘ π) with hPdef
  set P' := colMat (Γ ∘ π') with hP'def
  have hG : gramAt U Γ π = (gramAt U Γ π').submatrix ρ ρ := gram_reorder U Γ π' π
  have hAG : IsAcyclicGramS (fun a => gramAt U Γ π a a) (gramAt U Γ π) := by
    refine ⟨fun a => ?_, hlow, fun a => rfl, hneg, fun a b => ?_⟩
    · rw [hG, submatrix_apply]; exact hG'.pos (ρ a)
    · rw [hG, submatrix_apply, submatrix_apply, submatrix_apply]; exact hG'.dvd (ρ a) (ρ b)
  have hq : quiverOfGramS (fun a => gramAt U Γ π a a) (gramAt U Γ π) =
      (quiverOfGramS (fun a => gramAt U Γ π' a a) (gramAt U Γ π')).submatrix ρ ρ := by
    ext a b; simp only [quiverOfGramS, hG, submatrix_apply]
  have hsσ : IsSymz (d ∘ σ) (relabel σ B') := ⟨fun a => hB'.pos (σ a), fun a b => hB'.2 (σ a) (σ b)⟩
  have hsym' : IsSymz (fun a => gramAt U Γ π' a a) (quiverOfGramS (fun a => gramAt U Γ π' a a) (gramAt U Γ π')) :=
    quiverOfGram_isSymzS hG'
  -- the rows
  set r : Fin n → Vec n := fun k => g • (P⁻¹ *ᵥ (M *ᵥ simple k)) with hrdef
  set v : Fin n → Vec n := fun k => g • (P'⁻¹ *ᵥ (M *ᵥ simple k)) with hvdef
  have hR : (fun k => g • fun i => (P⁻¹ * M) i k) = r := by
    funext k; congr 1; funext i; exact mul_apply_eq_mulVec_simple _ _ i k
  have hrv : ∀ k, r k = v k ∘ ρ := by
    intro k; ext i
    simp only [hrdef, hvdef, hinv, submatrix_id_mulVecS, Pi.smul_apply, Function.comp_apply]
  have hPr : ∀ k, P *ᵥ r k = g • (M *ᵥ simple k) := by
    intro k; simp only [hrdef, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, hPinv1, Matrix.one_mul]
  have hvroot : ∀ k, IsRealRoot (cartan (quiverOfGramS (fun a => gramAt U Γ π' a a) (gramAt U Γ π'))) (v k) := by
    intro k
    rcases hg with rfl | rfl
    · simpa [hvdef] using hroots k
    · simpa [hvdef] using Skew.realRoot_neg hsym' (hroots k)
  have hcert : certS (quiverOfGramS (fun a => gramAt U Γ π a a) (gramAt U Γ π)) σ (P⁻¹ * M) g =
      CertificateS.mk (quiverOfGramS (fun a => gramAt U Γ π a a) (gramAt U Γ π))
        (r ∘ partPerm (fun k => Nonneg (r k))) ((partPerm (fun k => Nonneg (r k))).trans σ) := by
    have key : ∀ r' : Fin n → Vec n, r' = r →
        CertificateS.mk (quiverOfGramS (fun a => gramAt U Γ π a a) (gramAt U Γ π))
          (r' ∘ partPerm (fun k => Nonneg (r' k))) ((partPerm (fun k => Nonneg (r' k))).trans σ) =
        CertificateS.mk (quiverOfGramS (fun a => gramAt U Γ π a a) (gramAt U Γ π))
          (r ∘ partPerm (fun k => Nonneg (r k))) ((partPerm (fun k => Nonneg (r k))).trans σ) := by
      rintro r' rfl; rfl
    exact key _ hR
  rw [hcert]
  refine theoremA_coreS_at hB' σ hAG r (fun a b => ?_) (fun a => ?_) ?_ _
    (partPerm_first (fun k => Nonneg (r k))) (partPerm_cross (fun k => Nonneg (r k)))
  · change bil (Pᵀ * U * P) (r a) (r b) = U a b
    rw [← ST.bil_mulVec_mulVec, hPr a, hPr b]
    have hsign (x y : Vec n) : bil U (g • x) (g • y) = bil U x y := by
      rcases hg with rfl | rfl
      · simp only [one_smul]
      · simp [bil, mulVec_neg]
    rw [hsign, ST.bil_mulVec_mulVec, hpres]
    exact Skew.bil_simple_simple _ a b
  · rw [hq, cartan_submatrix, hrv a]
    exact AdjDescent.isRealRoot_reindex (hvroot a) ρ
  · have e : (fun k => if Nonneg (r k) then (1 : ℤ) else -1) = fun k => if Nonneg (v k) then 1 else -1 := by
      funext k; rw [hrv k]; exact if_congr (nonneg_comp_iff _ ρ) rfl rfl
    rw [e]; exact hst

/-- **Completeness of the certificate stage.** Let `B'` have symmetrizer `d`, and let `π'` be an order of `Γ`
whose Euler Gram matrix (for `U = companionAtS d B' σ`) is acyclic (`IsAcyclicGramS` with its own diagonal) and
whose column matrix is unimodular. Suppose at a level `i ≤ fuel` the coordinates of `Φ^{2^i} e_k` in this basis
are real roots of the Gram quiver whose signs, multiplied by `g = ±1`, satisfy `StOk`, and the cap test passes
at all levels up to `i`. Then the certificate stage with `Φ = coxeterAtS B' σ` returns `true`. -/
theorem certStageCS_complete {d : Fin n → ℤ} {B' : Mat n} (hB' : IsSymz d B') (σ : Equiv.Perm (Fin n))
    {Xc fuel : ℕ} {Γ : Fin n → Vec n} {π' : Equiv.Perm (Fin n)}
    (hG' : IsAcyclicGramS (fun a => gramAt (companionAtS d B' σ) Γ π' a a) (gramAt (companionAtS d B' σ) Γ π'))
    (hdet : IsUnit (colMat (Γ ∘ π')).det)
    {i : ℕ} (hi : i ≤ fuel)
    (hcap : ∀ i' ≤ i, ∀ a b,
      |((colMat (Γ ∘ π'))⁻¹ * coxPowS (relabel σ B') ((2 ^ i' : ℕ) : ℤ)) a b| ≤ (Xc : ℤ))
    {g : ℤ} (hg : g = 1 ∨ g = -1)
    (hroots : ∀ k, IsRealRoot (cartan (quiverOfGramS (fun a => gramAt (companionAtS d B' σ) Γ π' a a)
        (gramAt (companionAtS d B' σ) Γ π')))
      ((colMat (Γ ∘ π'))⁻¹ *ᵥ (coxPowS (relabel σ B') ((2 ^ i : ℕ) : ℤ) *ᵥ simple k)))
    (hst : StOk (companionAtS d B' σ) (fun k => if Nonneg (g • ((colMat (Γ ∘ π'))⁻¹ *ᵥ
      (coxPowS (relabel σ B') ((2 ^ i : ℕ) : ℤ) *ᵥ simple k))) then 1 else -1)) :
    (certStageCS d B' σ (coxeterAtS B' σ) Xc fuel Γ).val = true := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1
    (tri_orderS_complete (U := companionAtS d B' σ) (C := Γ) (π := π') hG'.lower hG'.nonpos)
  obtain ⟨π, hπl, hlow, hneg⟩ := tri_orderS_sound hl
  have hP : (colMat fun a => Γ (l.getD a.val a)) = colMat (Γ ∘ π) := by
    congr 1; funext a; rw [← hπl, getD_ofFn_perm]; rfl
  obtain ⟨hPinv1, hinv⟩ := inv_reorderS (π := π) hdet
  rw [← hinv] at hPinv1
  have hX : gramAt (companionAtS d B' σ) Γ π * (colMat (Γ ∘ π))⁻¹ =
      (colMat (Γ ∘ π))ᵀ * companionAtS d B' σ := by
    simp only [gramAt, Matrix.mul_assoc, hPinv1, Matrix.mul_one]
  have hdiag : ∀ a, gramAt (companionAtS d B' σ) Γ π a a ≠ 0 := by
    intro a
    have hG : gramAt (companionAtS d B' σ) Γ π =
        (gramAt (companionAtS d B' σ) Γ π').submatrix (π.trans π'.symm) (π.trans π'.symm) :=
      gram_reorder _ Γ π' π
    rw [hG, submatrix_apply]
    exact (hG'.pos _).ne'
  have hsolve := triSolveS_eq hlow hdiag hX
  simp only [certStageCS, val_bind, hl, hP, triSolveCS, val_pure]
  change (searchCS (fun a => gramAt (companionAtS d B' σ) Γ π a a) d B' σ
    (quiverOfGramS (fun a => gramAt (companionAtS d B' σ) Γ π a a) (gramAt (companionAtS d B' σ) Γ π))
    (triSolveS (gramAt (companionAtS d B' σ) Γ π) ((colMat (Γ ∘ π))ᵀ * companionAtS d B' σ) n) Xc fuel
    (coxeterAtS B' σ)).val = true
  rw [hsolve, show coxeterAtS B' σ = coxPowS (relabel σ B') ((2 ^ 0 : ℕ) : ℤ) by simp [coxeterAtS]]
  refine searchCS_complete (relabel σ B') fuel 0 ⟨i, hi, fun i' hi' a b => ?_, ?_⟩
  · rw [zero_add, hinv]
    have := hcap i' hi' ((π.trans π'.symm) a) b
    have e : ((colMat (Γ ∘ π'))⁻¹.submatrix (π.trans π'.symm) id *
        coxPowS (relabel σ B') ((2 ^ i' : ℕ) : ℤ)) a b =
        ((colMat (Γ ∘ π'))⁻¹ * coxPowS (relabel σ B') ((2 ^ i' : ℕ) : ℤ)) ((π.trans π'.symm) a) b := by
      simp only [mul_apply, submatrix_apply, id]
    rw [e]; exact this
  · rw [zero_add]
    have hv := valid_reorderS hB' σ hG' hdet hlow hneg ((2 ^ i : ℕ) : ℤ) hg hroots hst
    rcases hg with rfl | rfl
    · exact Or.inl (tryGS_complete hv)
    · exact Or.inr (tryGS_complete hv)

/-! ### Cost -/

/-- The cost bound of one fast root test on a vector with entries `≤ Xc` (`SkewUG.cost_rootTestCS_poly`). -/
def rootBS (n Xc : ℕ) : ℕ := 10 ^ 8 * (n + 2) ^ 35 * (n + Nat.size Xc + 2)

/-- The cost bound of one sign: the rows, the algebraic checks, and `n` root tests. -/
def cTryS (n Xc : ℕ) : ℕ := 2 * n * n + (checkBaseS n + n * rootBS n Xc)

lemma cost_tryGS_le {d0 d : Fin n → ℤ} {B' : Mat n} {σ : Equiv.Perm (Fin n)} {B0 R : Mat n} {Xc : ℕ}
    (hR : ∀ i j, |R i j| ≤ (Xc : ℤ)) {g : ℤ} (hg : g = 1 ∨ g = -1) :
    (tryGS d0 d B' σ B0 R g).cost ≤ cTryS n Xc := by
  have hbd : ∀ a i, |(certS B0 σ R g).r a i| ≤ (Xc : ℤ) := by
    intro a i
    simp only [certS, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rcases hg with rfl | rfl
    · simpa using hR _ _
    · simpa using hR _ _
  have h := cost_checkWithRootsCS_le (c := certS B0 σ R g) (d0 := d0) (d := d) (B := B')
    (SkewUG.rootTestCS (cartan B0)) (rootBS n Xc) (fun a => SkewUG.cost_rootTestCS_poly _ _ (hbd a))
  simp only [tryGS, cost_bind, cost_tick]
  unfold cTryS; omega

/-- The cost bound of the doubling search with `f` doublings. -/
def cSearchS (n Xc f : ℕ) : ℕ := (f + 1) * (2 * n * n * n + n * n + 2 * cTryS n Xc + 2 * n * n * n)

lemma cost_searchCS_le (d0 d : Fin n → ℤ) (B' : Mat n) (σ : Equiv.Perm (Fin n)) (B0 Pinv : Mat n) (Xc : ℕ) :
    ∀ (f : ℕ) (M : Mat n), (searchCS d0 d B' σ B0 Pinv Xc f M).cost ≤ cSearchS n Xc f := by
  intro f
  induction f with
  | zero =>
    intro M
    simp only [searchCS, cost_bind, cost_tick]
    split_ifs with h1
    · simp only [cost_bind]
      have e1 := cost_tryGS_le (d0 := d0) (d := d) (B' := B') (σ := σ) (B0 := B0) h1 (Or.inl rfl)
      have e2 := cost_tryGS_le (d0 := d0) (d := d) (B' := B') (σ := σ) (B0 := B0) h1 (Or.inr rfl)
      split_ifs <;> simp only [cost_pure] <;> unfold cSearchS <;> omega
    · simp only [cost_pure]; unfold cSearchS; omega
  | succ f ih =>
    intro M
    simp only [searchCS, cost_bind, cost_tick]
    split_ifs with h1
    · simp only [cost_bind]
      have e1 := cost_tryGS_le (d0 := d0) (d := d) (B' := B') (σ := σ) (B0 := B0) h1 (Or.inl rfl)
      have e2 := cost_tryGS_le (d0 := d0) (d := d) (B' := B') (σ := σ) (B0 := B0) h1 (Or.inr rfl)
      have e3 := ih (M * M)
      split_ifs
      · simp only [cost_pure]; unfold cSearchS at *; nlinarith
      · simp only [cost_bind, cost_tick]; unfold cSearchS at *; nlinarith
    · simp only [cost_pure]; unfold cSearchS
      have h2 := Nat.le_mul_of_pos_left (2 * n * n * n + n * n + 2 * cTryS n Xc + 2 * n * n * n)
        (show 0 < f + 1 + 1 by omega)
      omega

/-- The cost bound of the certificate stage. -/
def cCertS (n Xc f : ℕ) : ℕ :=
  DecideW.cTri n + n * n + (4 * n * n * n + 2 * n * n) + n * (3 * n * n * n + 2 * n * n) + cSearchS n Xc f

/-- **The cost of the certificate stage** (every input). -/
theorem cost_certStageCS_le (d : Fin n → ℤ) (B' : Mat n) (σ : Equiv.Perm (Fin n)) (Φ : Mat n) (Xc f : ℕ)
    (Γ : Fin n → Vec n) : (certStageCS d B' σ Φ Xc f Γ).cost ≤ cCertS n Xc f := by
  have hS := fun d0 B0 Pinv => cost_searchCS_le (n := n) d0 d B' σ B0 Pinv Xc f Φ
  simp only [certStageCS, cost_bind, cost_tick]
  split
  · simp only [cost_pure]; unfold cCertS; omega
  · simp only [cost_bind, cost_tick, triSolveCS, cost_pure, val_bind, val_pure]
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (hS _ _ _) _) _) _) ?_
    unfold cCertS; omega

/-- **The cost of the certificate stage is polynomial**: at most `10⁹ (n+2)³⁶ (n + size Xc + 2) (f + 1)`. -/
theorem cCertS_le (n Xc f : ℕ) : cCertS n Xc f ≤ 10 ^ 9 * (n + 2) ^ 36 * (n + Nat.size Xc + 2) * (f + 1) := by
  set s := n + Nat.size Xc + 2 with hs
  have hs1 : 1 ≤ s := by omega
  have hn2 : 1 ≤ n + 2 := by omega
  have hN : n ≤ n + 2 := by omega
  set N := n + 2 with hNdef
  have hpow : ∀ k ≤ 36, N ^ k ≤ N ^ 36 := fun k hk => Nat.pow_le_pow_right hn2 hk
  have h3 : n * n * n ≤ N ^ 36 := by
    calc n * n * n ≤ N * N * N := by gcongr
      _ = N ^ 3 := by ring
      _ ≤ N ^ 36 := hpow 3 (by norm_num)
  have h2 : n * n ≤ N ^ 36 := by
    calc n * n ≤ N * N := by gcongr
      _ = N ^ 2 := by ring
      _ ≤ N ^ 36 := hpow 2 (by norm_num)
  have h4 : n * (n * n * n) ≤ N ^ 36 := by
    calc n * (n * n * n) ≤ N * (N * N * N) := by gcongr
      _ = N ^ 4 := by ring
      _ ≤ N ^ 36 := hpow 4 (by norm_num)
  have hcb : checkBaseS n ≤ 128 * N ^ 36 := by
    unfold checkBaseS
    have : (n + 1) ^ 4 ≤ N ^ 36 := (Nat.pow_le_pow_left (by omega) 4).trans (hpow 4 (by norm_num))
    omega
  have hroot : n * rootBS n Xc ≤ 10 ^ 8 * N ^ 36 * s := by
    unfold rootBS
    calc n * (10 ^ 8 * (n + 2) ^ 35 * (n + Nat.size Xc + 2)) ≤ N * (10 ^ 8 * N ^ 35 * s) := by gcongr
      _ = 10 ^ 8 * N ^ 36 * s := by ring
  have htry : cTryS n Xc ≤ (10 ^ 8 + 130) * N ^ 36 * s := by
    unfold cTryS
    have : N ^ 36 ≤ N ^ 36 * s := Nat.le_mul_of_pos_right _ hs1
    nlinarith
  have htri : DecideW.cTri n ≤ 8 * N ^ 36 := by
    have e : DecideW.cTri n = 5 * (n * n * n) + 3 * (n * n) := by unfold DecideW.cTri; ring
    omega
  have hsearch : cSearchS n Xc f ≤ (f + 1) * ((2 * 10 ^ 8 + 300) * N ^ 36 * s) := by
    unfold cSearchS
    have : N ^ 36 ≤ N ^ 36 * s := Nat.le_mul_of_pos_right _ hs1
    gcongr
    nlinarith
  have hc : cCertS n Xc f = DecideW.cTri n + 3 * (n * n) + 6 * (n * n * n) + 3 * (n * (n * n * n)) +
      cSearchS n Xc f := by unfold cCertS; ring
  have : N ^ 36 ≤ N ^ 36 * s := Nat.le_mul_of_pos_right _ hs1
  have hf : N ^ 36 * s ≤ N ^ 36 * s * (f + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have e2 : (f + 1) * ((2 * 10 ^ 8 + 300) * N ^ 36 * s) = (2 * 10 ^ 8 + 300) * (N ^ 36 * s * (f + 1)) := by ring
  have e3 : 10 ^ 9 * N ^ 36 * s * (f + 1) = 10 ^ 9 * (N ^ 36 * s * (f + 1)) := by ring
  rw [hc, e3]
  rw [e2] at hsearch
  omega

end QuiverMutation.SkewSel

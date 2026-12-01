import QuiverMutation.Tang.StrictPosSC2
import QuiverMutation.Tang.ComputabilitySC2
import QuiverMutation.Tang.MainS
import QuiverMutation.Exec.PerProgramSC2

/-!
# Strictly positive sources, part 3: positivity on `Mat N`, computability, undecidability (milestone SP4)

`docs/kernel-descent/journal-SP.md`. The companion to `KDesc.kdDecide_iff`:

* **Corank one is decidable** (`KDesc/Main.lean`, `kdDecide_iff`): for a strict source with a one-dimensional
  kernel (`InKD B`), `kdDecide B B' = true ↔ MutEquiv B B'`.
* **Strictly positive kernel vectors do not suffice** (this file, `undecidable_strictPos_of_rels`, and
  `KLR/StrictPos.lean`, `strictPos_undecidable`): there is a skew-symmetric all-even `B₀` with a kernel vector
  `v > 0` and strict budgets `2 v_k < budget B₀ v k` at every vertex whose mutation class is undecidable.

Contents:

* `vSPm m`: the kernel vector on `Fin (NSPof m)`; **`strictPos_quiverSPm`**: skew, all-even, `v > 0`,
  `B *ᵥ v = 0`, strict budgets, for every data matrix with mate-antisymmetric rows (sources and targets alike).
* Computability: entries affine in the data (`QSPg_affine`, `quiverSPm_affine`), and
  **`primrec_quiverSP_YTP`**.
* Two generators: `srcQSPtwo`, `tgtQSPtwo`, `isTrivial_iff_mutEquivSPtwo`, **`NSP_twoGen : 24 r + 48`**, and
  **`undecidable_strictPos_of_rels`**.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### Reindexing -/

section Reindex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

lemma reindex_mulVec_comp (e : ι ≃ Fin N) (M : Matrix ι ι ℤ) (w : ι → ℤ) :
    reindex e e M *ᵥ (w ∘ e.symm) = (M *ᵥ w) ∘ e.symm := by
  rw [reindex_apply, submatrix_mulVec_equiv]
  congr 2
  funext y; simp

lemma budget_reindex (e : ι ≃ Fin N) (M : Matrix ι ι ℤ) (w : ι → ℤ) (k : Fin N) :
    budget (reindex e e M) (w ∘ e.symm) k = budget M w (e.symm k) := by
  unfold budget
  simp only [reindex_apply, submatrix_apply, Function.comp_apply]
  exact Equiv.sum_comp e.symm (fun y => pos (M (e.symm k) y) * w y)

end Reindex

/-! ### Strict positivity on `Mat N` -/

section Pos

variable {m : ℕ} {v : Fin m → V4 → ℤ}

/-- The kernel vector on `Fin (NSPof m)`. -/
def vSPm (m : ℕ) : Fin (NSPof m) → ℤ := extT (xSP m) ∘ (eSP m).symm

theorem budget_QSPg_act (X : V4 → Fin m × Bool → ℤ) (a : Kp (Fin m × Bool)) :
    budget (QSPg v X) (extT (xSP m)) (Sum.inl (Sum.inl a)) =
      budget (scale (lamG (pSP m)) (CSP v X)) (xSP m) (Sum.inl a) := by
  simp only [budget, QSPg, Fintype.sum_sum_type, attachT_oo, extT_inl, attachT_ap, pos, max_self,
    zero_mul, Finset.sum_const_zero, add_zero]

/-- **The strictly positive package**: skew-symmetric, all-even, a positive kernel vector, and strict budgets
at every vertex. -/
theorem strictPos_quiverSPm (hv : FrameHyp m v) {X : V4 → Fin m × Bool → ℤ}
    (hX : ∀ c i, X c (i, true) = -X c (i, false)) :
    IsSkew (quiverSPm v X) ∧ (∀ i j, Even (quiverSPm v X i j)) ∧ (∀ i, 0 < vSPm m i) ∧
      quiverSPm v X *ᵥ vSPm m = 0 ∧ (∀ k, 2 * vSPm m k < budget (quiverSPm v X) (vSPm m) k) := by
  have hker : QSPg v X *ᵥ extT (xSP m) = 0 := attachT_mulVec_extT _ (scale_mulVec_xSP hX)
  have hpos : ∀ z, 0 < extT (β := Empty ⊕ RSP) (xSP m) z := by
    intro z; rcases z with z | t
    · exact xSP_pos z
    · exact xSP_pos (m := m) (Sum.inr t.1)
  refine ⟨fun i j => QSPg_skew hv X _ _, fun i j => QSPg_even hv X _ _, fun i => hpos _, ?_, fun k => ?_⟩
  · rw [quiverSPm, vSPm, reindex_mulVec_comp, hker]; rfl
  · rw [quiverSPm, vSPm, budget_reindex]
    show 2 * extT (xSP m) ((eSP m).symm k) < _
    generalize (eSP m).symm k = z
    by_cases hz : ∃ a, z = Sum.inl (Sum.inl a)
    · obtain ⟨a, rfl⟩ := hz
      rw [budget_QSPg_act]
      exact budget_xSP hv a
    · push Not at hz
      exact sInc_of_triRows HSP_gt (QSPg_skew hv X) (triRows_attachT _ _) hpos
        (fun t => by rw [hker]; rfl) z hz

end Pos

/-! ### Computability -/

section Affine

variable {m : ℕ} (v : Fin m → V4 → ℤ)

lemma QSPg_affine (d d' : V4 → Fin m × Bool → ℤ) (c : ℤ) (x y : ISP m) :
    QSPg v (d + c • d') x y = QSPg v d x y + c * (QSPg v d' x y - QSPg v 0 x y) := by
  rcases x with (a | (⟨⟩ | f)) | t <;> rcases y with (b | (⟨⟩ | g)) | t' <;>
    simp [QSPg, CSP, dataSP] <;> ring

lemma quiverSPm_apply (d : V4 → Fin m × Bool → ℤ) (i j : Fin (NSPof m)) :
    quiverSPm v d i j = QSPg v d ((eSP m).symm i) ((eSP m).symm j) := rfl

lemma quiverSPm_sum (s : Finset V4) (c : V4 → ℤ) (D : V4 → V4 → Fin m × Bool → ℤ)
    (i j : Fin (NSPof m)) :
    quiverSPm v (∑ q ∈ s, c q • D q) i j =
      quiverSPm v 0 i j + ∑ q ∈ s, c q * (quiverSPm v (D q) i j - quiverSPm v 0 i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (c a • D a)]
    simp only [quiverSPm_apply] at ih ⊢
    rw [QSPg_affine, ih]
    ring

/-- The constant part of the entries. -/
def kappaSP0 (i j : Fin (NSPof m)) : ℤ := quiverSPm v 0 i j

/-- The coefficient of `W q` in the entries. -/
def kappaSP (i j : Fin (NSPof m)) (q : V4) : ℤ :=
  quiverSPm v (YofP v (ebasis q)) i j - quiverSPm v 0 i j

theorem quiverSPm_affine (W : Matrix (Fin 2) (Fin 2) ℤ) (i j : Fin (NSPof m)) :
    quiverSPm v (YofP v W) i j = kappaSP0 v i j + ∑ q : V4, kappaSP v i j q * W q.1 q.2 := by
  rw [YofP_eq_sum, quiverSPm_sum]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun q _ => mul_comm _ _)

end Affine

section Comp

variable {k : ℕ} (ρ : LetterRep k) (rels : List (WordProblem.Word (k + 1)))

attribute [local irreducible] kappaSP0 kappaSP quiverSPm

/-- **`u ↦ quiverSP ρ rels (YTP ρ rels u)` is primrec.** -/
theorem primrec_quiverSP_YTP :
    Primrec fun u : WordProblem.Word (k + 1) => quiverSP ρ rels (YTP ρ rels u) := by
  refine primrec_mat_of_entry ?_
  set v := ρ.vTP rels
  have hW := primrec_wmatP_commWP ρ
  have hk0' : Primrec fun ij : Fin (NSP rels) × Fin (NSP rels) => kappaSP0 v ij.1 ij.2 :=
    Primrec.dom_finite _
  have hk0 : Primrec fun p : (WordProblem.Word (k + 1) × Fin (NSP rels)) × Fin (NSP rels) =>
      kappaSP0 v p.1.2 p.2 :=
    hk0'.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hκ : Primrec fun z : (Fin (NSP rels) × Fin (NSP rels)) × V4 => kappaSP v z.1.1 z.1.2 z.2 :=
    Primrec.dom_finite _
  have hin : Primrec₂ fun (x : ((WordProblem.Word (k + 1) × Fin (NSP rels)) × Fin (NSP rels)) × Fin 2)
      (b : Fin 2) => kappaSP v x.1.1.2 x.1.2 (x.2, b) * ρ.wmat (commWP x.1.1.1) x.2 b := by
    refine Primrec.int_mul ?_ ?_
    · exact hκ.comp (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
    · exact Primrec.fin_app.comp (Primrec.fin_app.comp
        (hW.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hmid : Primrec₂ fun (p : (WordProblem.Word (k + 1) × Fin (NSP rels)) × Fin (NSP rels))
      (a : Fin 2) => ∑ b : Fin 2, kappaSP v p.1.2 p.2 (a, b) * ρ.wmat (commWP p.1.1) a b :=
    primrec_int_sum hin
  have hsum := primrec_int_sum hmid
  refine (Primrec.int_add hk0 hsum).of_eq fun p => ?_
  show _ = quiverSPm v (YofP v (ρ.wmat (commWP p.1.1))) p.1.2 p.2
  rw [quiverSPm_affine, Fintype.sum_prod_type]

end Comp

/-! ### Two generators and undecidability -/

section Two

open WordProblem

variable {k : ℕ} (rels : List (Word k))

/-- The strictly positive source quiver of the two-generator presentation. -/
def srcQSPtwo : Mat (NSP (twoGenRels rels)) :=
  quiverSP (repNP 1) (twoGenRels rels) (XTP (repNP 1) (twoGenRels rels))

/-- The strictly positive target quiver (computable). -/
def tgtQSPtwo (u : Word k) : Mat (NSP (twoGenRels rels)) :=
  quiverSP (repNP 1) (twoGenRels rels) (YTP (repNP 1) (twoGenRels rels) (twoGenWord u))

theorem isTrivial_iff_mutEquivSPtwo (u : Word k) :
    IsTrivial rels u ↔ MutEquiv (srcQSPtwo rels) (tgtQSPtwo rels u) :=
  (isTrivial_twoGen_iff rels u).symm.trans
    (isTrivial_iff_mutEquivSP (repNP 1) (twoGenRels rels) (twoGenWord u))

/-- **The size**: `24 r + 48`. -/
theorem NSP_twoGen : NSP (twoGenRels rels) = 24 * rels.length + 48 := by
  rw [NSP_eq_NSC2, Exec.NSC2_twoGen]

theorem tgtQSPtwo_computable : Computable fun u : Word k => tgtQSPtwo rels u :=
  ((primrec_quiverSP_YTP (repNP 1) (twoGenRels rels)).comp (primrec_twoGenWord k)).to_comp

/-- The kernel vector of the two-generator instance. -/
def vSPtwo : Fin (NSP (twoGenRels rels)) → ℤ := vSPm (mTP (twoGenRels rels))

/-- **Undecidable word problem ⇒ a strictly positive source with undecidable mutation class.** -/
theorem undecidable_strictPos_of_rels (h : ¬ ComputablePred (fun u : Word k => IsTrivial rels u)) :
    IsSkew (srcQSPtwo rels) ∧ (∀ i j, Even (srcQSPtwo rels i j)) ∧ (∀ i, 0 < vSPtwo rels i) ∧
      srcQSPtwo rels *ᵥ vSPtwo rels = 0 ∧
      (∀ i, 2 * vSPtwo rels i < budget (srcQSPtwo rels) (vSPtwo rels) i) ∧
      ¬ ComputablePred (fun B : Mat (NSP (twoGenRels rels)) => MutEquiv (srcQSPtwo rels) B) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := strictPos_quiverSPm ((repNP 1).frameHyp_vTP (twoGenRels rels))
    (X := XTP (repNP 1) (twoGenRels rels)) (fun c i => fRow_anti _ _ i)
  refine ⟨h1, h2, h3, h4, h5, fun hq => h ?_⟩
  have hred : (fun u : Word k => IsTrivial rels u) ≤₀
      (fun B : Mat (NSP (twoGenRels rels)) => MutEquiv (srcQSPtwo rels) B) :=
    ⟨fun u => tgtQSPtwo rels u, tgtQSPtwo_computable rels, fun u => isTrivial_iff_mutEquivSPtwo rels u⟩
  exact ComputablePred.computable_of_manyOneReducible hred hq

end Two

end Tang

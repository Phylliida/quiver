import QuiverMutation.Tang.MembershipN

/-!
# Trim T1: the paddings as `t₀, s₀` (word data and letters)

`docs/size-reduction/TRIM.md`, §T1 and milestone 4. A presentation on `K = k + 1` generators
(`rels : List (Word (k+1))`) is substituted into Tang's free group on `Gen k` by

    a₀ ↦ pad₀ · pad₁,   a_{i+1} ↦ t_i · s_i,

so the two paddings do the work of an extra pair `t, s`, and Tang's set `𝒯` becomes
`allGens ∪ substP(rels) ∪ allGens · substP(rels)` with `mTP = (2K + 2)(r + 1)` normals
(instead of `(2K + 4)(r + 1)`).

* Word data: `substLetterP`, `substWP`, `commWP`, `TWP`, `gListP`, `mTP`, **`mTP_eq`**; bridges
  `mk_substWP`, `mk_commWP` to the homomorphism `substP` and `wOfP u = [x, substP u]`;
  `hasGens_TWP`, `frameHead_gListP` (positions `0–3` are again `[], x, pad₀, pad₁`).
* For any letter representation `ρ` (`Tang/LetterRep.lean`): the normals `ρ.vTP rels`,
  `ρ.frameHyp_vTP`, the target `ρ.LTP rels u = Lam (ρ.wmat (commWP u)) 1`, `LTP_mul_inv`,
  `LTP_inv_mul`.
* **`repNP k`**: parabolic letters adapted to T1 (reduction R3 of `docs/bitsize/BLUEPRINT-BITS.md`
  for this substitution). With `nielsenP : t i ↦ t i s i, s i ↦ s i⁻¹, pad₀ ↦ pad₀ pad₁,
  pad₁ ↦ pad₁⁻¹` (an involution) and the half-spaced family `gmatH`, `repNP_letter`:
  **every substituted generator `a_j` maps to the single parabolic `gmatH j`** (so a two-generator
  presentation gets the letters `a ↦ !![1,0;4,1]`, `t ↦ !![9,−16;4,−7]` of the blueprint).
-/

namespace Tang

open Matrix
open scoped commutatorElement

variable {k : ℕ}

/-! ### Word data -/

/-- The word of the substituted generator `a_i`: `a₀ ↦ pad₀ pad₁`, `a_{i+1} ↦ t_i s_i`. -/
def substLetterP : Fin (k + 1) → GWord k :=
  Fin.cases [(.pad 0, true), (.pad 1, true)] fun j => [(.t j, true), (.s j, true)]

/-- The substitution of trim T1 on words. -/
def substWP (u : WordProblem.Word (k + 1)) : GWord k :=
  u.flatMap fun p => if p.2 then substLetterP p.1 else invW (substLetterP p.1)

/-- The commutator word `[x, substP u]`. -/
def commWP (u : WordProblem.Word (k + 1)) : GWord k :=
  [(.x, true)] ++ substWP u ++ [(.x, false)] ++ invW (substWP u)

/-- Tang's set `𝒯` for the substitution `substWP`: generators, substituted relators, and
generator·relator. -/
def TWP (rels : List (WordProblem.Word (k + 1))) : List (GWord k) :=
  (allGens k).map (fun q => [(q, true)]) ++ rels.map substWP ++
    (allGens k).flatMap (fun q => (rels.map substWP).map ((q, true) :: ·))

/-- The list `g_0 = 1, g_1, …` of reflection normals (as words). -/
def gListP (rels : List (WordProblem.Word (k + 1))) : List (GWord k) := [] :: TWP rels

/-- The number of reflection normals. -/
def mTP (rels : List (WordProblem.Word (k + 1))) : ℕ := (gListP rels).length

lemma length_allGens (k : ℕ) : (allGens k).length = 2 * k + 3 := by
  simp only [allGens, List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
  omega

/-- **The number of normals**: `mTP = (2K + 2)(r + 1)` for `K = k + 1` generators and `r`
relators. -/
theorem mTP_eq (rels : List (WordProblem.Word (k + 1))) :
    mTP rels = (2 * (k + 1) + 2) * (rels.length + 1) := by
  simp only [mTP, gListP, TWP, List.length_cons, List.length_append, List.length_map,
    List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, length_allGens]
  ring

lemma mTP_ge (rels : List (WordProblem.Word (k + 1))) : 4 ≤ mTP rels := by
  rw [mTP_eq]; nlinarith

/-- The substitution homomorphism of trim T1. -/
def substP (k : ℕ) : FreeGroup (Fin (k + 1)) →* FreeGroup (Gen k) :=
  FreeGroup.lift fun i => FreeGroup.mk (substLetterP i)

lemma substP_of (i : Fin (k + 1)) : substP k (FreeGroup.of i) = FreeGroup.mk (substLetterP i) :=
  FreeGroup.lift_apply_of

lemma substP_of_zero :
    substP k (FreeGroup.of 0) = FreeGroup.of (.pad 0) * FreeGroup.of (.pad 1) := by
  rw [substP_of, substLetterP, Fin.cases_zero, mk_cons]; rfl

lemma substP_of_succ (j : Fin k) :
    substP k (FreeGroup.of j.succ) = FreeGroup.of (.t j) * FreeGroup.of (.s j) := by
  rw [substP_of, substLetterP, Fin.cases_succ, mk_cons]; rfl

/-- Tang's `w = [x, u]` with `u` substituted by `substP`. -/
def wOfP (u : WordProblem.Word (k + 1)) : FreeGroup (Gen k) :=
  ⁅FreeGroup.of (Gen.x : Gen k), substP k (FreeGroup.mk u)⁆

theorem mk_substWP (u : WordProblem.Word (k + 1)) :
    FreeGroup.mk (substWP u) = substP k (FreeGroup.mk u) := by
  induction u with
  | nil => exact (map_one (substP k)).symm
  | cons p u ih =>
    rw [mk_cons p u, map_mul, ← ih]
    simp only [substWP, List.flatMap_cons]
    rw [← FreeGroup.mul_mk]
    congr 1
    rcases p with ⟨i, b⟩
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [mk_false, map_inv, substP_of, mk_invW]
    · simp only [if_true]
      rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl, substP_of]

theorem mk_commWP (u : WordProblem.Word (k + 1)) : FreeGroup.mk (commWP u) = wOfP u := by
  rw [wOfP, commutatorElement_def, commWP, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
    ← FreeGroup.mul_mk, mk_invW, mk_substWP, mk_false]
  rfl

theorem hasGens_TWP (rels : List (WordProblem.Word (k + 1))) : HasGens (TWP rels) := fun q =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (mem_allGens q)))

theorem frameHead_gListP (rels : List (WordProblem.Word (k + 1))) :
    LetterRep.FrameHead (gListP rels) := ⟨_, rfl⟩

/-! ### Normals and target for a letter representation -/

namespace LetterRep

variable (ρ : LetterRep k)

/-- The reflection normals of trim T1. -/
def vTP (rels : List (WordProblem.Word (k + 1))) (i : Fin (mTP rels)) : V4 → ℤ :=
  ρ.vL (gListP rels) i

theorem frameHyp_vTP (rels : List (WordProblem.Word (k + 1))) : FrameHyp (mTP rels) (ρ.vTP rels) :=
  ρ.frameHyp_vL (frameHead_gListP rels)

/-- The target matrix of eq. (membership) for trim T1 (`rels` only fixes `k`). -/
def LTP (_rels : List (WordProblem.Word (k + 1))) (u : WordProblem.Word (k + 1)) :
    Matrix V4 V4 ℤ :=
  Lam (ρ.wmat (commWP u)) 1

theorem LTP_mul_inv (rels : List (WordProblem.Word (k + 1))) (u : WordProblem.Word (k + 1)) :
    ρ.LTP rels u * Lam (adj2 (ρ.wmat (commWP u))) 1 = 1 :=
  ρ.lam_wmat_mul_inv _

theorem LTP_inv_mul (rels : List (WordProblem.Word (k + 1))) (u : WordProblem.Word (k + 1)) :
    Lam (adj2 (ρ.wmat (commWP u))) 1 * ρ.LTP rels u = 1 :=
  ρ.lam_wmat_inv_mul _

lemma LTP_eq (rels : List (WordProblem.Word (k + 1))) (u : WordProblem.Word (k + 1)) :
    ρ.LTP rels u = Lam ((ρ.phi (wOfP u) : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 := by
  rw [LTP, wmat_eq_phi, mk_commWP]

end LetterRep

/-! ### Parabolic letters adapted to T1 -/

/-- `t i ↦ t i · s i`, `s i ↦ (s i)⁻¹`, `pad₀ ↦ pad₀ · pad₁`, `pad₁ ↦ pad₁⁻¹`, `x` fixed. -/
def nielsenP (k : ℕ) : FreeGroup (Gen k) →* FreeGroup (Gen k) :=
  FreeGroup.lift fun q => match q with
    | .t i => FreeGroup.of (.t i) * FreeGroup.of (.s i)
    | .s i => (FreeGroup.of (.s i))⁻¹
    | .pad e => if e = 0 then FreeGroup.of (.pad 0) * FreeGroup.of (.pad 1) else (FreeGroup.of (.pad 1))⁻¹
    | .x => FreeGroup.of .x

theorem nielsenP_nielsenP (k : ℕ) : (nielsenP k).comp (nielsenP k) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun q => ?_
  cases q with
  | pad e => fin_cases e <;> simp [nielsenP]
  | _ => simp [nielsenP]

theorem nielsenP_injective (k : ℕ) : Function.Injective (nielsenP k) := by
  intro a b h
  have := congrArg (nielsenP k) h
  simpa [← MonoidHom.comp_apply, nielsenP_nielsenP] using this

/-- The index map: `t i ↦ i + 1`, `pad e ↦ −2e`, `x ↦ −1`, `s i ↦ −3 − i`. -/
def idxNP : Gen k → ℤ
  | .t i => i + 1
  | .x => -1
  | .pad e => -2 * e
  | .s i => -3 - i

theorem idxNP_injective (k : ℕ) : Function.Injective (idxNP (k := k)) := by
  intro q q' h
  cases q <;> cases q' <;> simp only [idxNP] at h <;> first
    | rfl
    | omega
    | (congr 1; ext; omega)

/-- `φNP = lift (genH idxNP) ∘ nielsenP` (injective). -/
def phiNP (k : ℕ) : FreeGroup (Gen k) →* SpecialLinearGroup (Fin 2) ℤ :=
  (FreeGroup.lift (genH (idxNP (k := k)))).comp (nielsenP k)

theorem phiNP_injective (k : ℕ) : Function.Injective (phiNP k) :=
  (genH_injective _ (idxNP_injective k)).comp (nielsenP_injective k)

theorem phiNP_mem_gamma4 (k : ℕ) (w : FreeGroup (Gen k)) : phiNP k w ∈ CongruenceSubgroup.Gamma 4 := by
  have : (FreeGroup.lift (genH (idxNP (k := k)))).range ≤ CongruenceSubgroup.Gamma 4 :=
    FreeGroup.range_lift_le (by rintro _ ⟨q, rfl⟩; exact genH_mem_gamma4 _ q)
  exact this ⟨_, rfl⟩

/-- The letter matrices of `φNP`. -/
def matNP : Gen k → Matrix (Fin 2) (Fin 2) ℤ
  | .t i => gmatH (i + 1) * gmatH (-3 - i)
  | .s i => adj2 (gmatH (-3 - i))
  | .pad e => if e = 0 then gmatH 0 * gmatH (-2) else adj2 (gmatH (-2))
  | .x => gmatH (-1)

lemma det_matNP (q : Gen k) : (matNP q).det = 1 := by
  cases q with
  | pad e => simp only [matNP]; split_ifs <;> simp [det_mul, det_adj2, det_gmatH]
  | _ => simp only [matNP, det_mul, det_adj2, det_gmatH, mul_one]

theorem lift_matNP (k : ℕ) :
    FreeGroup.lift (fun q : Gen k => toSL (matNP q) (det_matNP q)) = phiNP k := by
  refine FreeGroup.ext_hom _ _ fun q => ?_
  rw [FreeGroup.lift_apply_of]
  ext i j
  cases q with
  | t i => simp [phiNP, nielsenP, genH, idxNP, matNP]
  | s i =>
    simp only [phiNP, nielsenP, MonoidHom.comp_apply, FreeGroup.lift_apply_of, map_inv,
      Matrix.SpecialLinearGroup.coe_inv, ← adj2_eq_adjugate]
    simp [genH, idxNP, matNP]
  | x => simp [phiNP, nielsenP, genH, idxNP, matNP]
  | pad e =>
    fin_cases e
    · simp [phiNP, nielsenP, genH, idxNP, matNP]
    · simp [phiNP, nielsenP, genH, idxNP, matNP, adj2_eq_adjugate]

/-- (F4) for the fixed normals `1, gmatH (−1), gmatH 0 · gmatH (−2), gmatH (−2)⁻¹`. -/
theorem spanNP (z : V4 → ℤ) (e0 : bil z (vec2 1) = 0) (e1 : bil z (vec2 (gmatH (-1))) = 0)
    (e2 : bil z (vec2 (gmatH 0 * gmatH (-2))) = 0) (e3 : bil z (vec2 (adj2 (gmatH (-2)))) = 0) :
    z = 0 := by
  have hp : gmatH 0 * gmatH (-2) = !![-15, -64; -56, -239] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gmatH, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hp] at e2
  simp [bil, gmatH, vec2, adj2] at e0 e1 e2 e3
  funext q
  rcases q with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp <;> omega

/-- **The parabolic letter representation for trim T1.** -/
def repNP (k : ℕ) : LetterRep k where
  mat := matNP
  det := det_matNP
  inj := by rw [lift_matNP]; exact phiNP_injective k
  gamma4 q := by
    have h := phiNP_mem_gamma4 k (FreeGroup.of q)
    rwa [← lift_matNP, FreeGroup.lift_apply_of] at h
  span z e0 e1 e2 e3 := spanNP z e0 e1 (by simpa [matNP] using e2) (by simpa [matNP] using e3)

lemma coe_repNP_phi (w : FreeGroup (Gen k)) :
    ((repNP k).phi w : SpecialLinearGroup (Fin 2) ℤ) = phiNP k w := by
  rw [← lift_matNP]; rfl

/-- **Every substituted generator is a single parabolic**: `a_j ↦ gmatH j`. -/
theorem repNP_letter (j : Fin (k + 1)) : (repNP k).wmat (substLetterP j) = gmatH j := by
  rw [LetterRep.wmat_eq_phi, coe_repNP_phi, ← substP_of]
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [substP_of_zero]
    simp [phiNP, nielsenP, genH, idxNP]
  · rw [substP_of_succ]
    simp [phiNP, nielsenP, genH, idxNP]

end Tang

/-
Axiom check (`lean/scratch-BL/AxiomsT.lean`, 2026-11-30): `repNP`, `repNP_letter` (and `mTP_eq` on [propext, Quot.sound]) depend on
[propext, Classical.choice, Quot.sound].
-/

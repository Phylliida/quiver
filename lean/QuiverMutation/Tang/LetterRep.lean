import QuiverMutation.Tang.PingPongN
import QuiverMutation.Tang.Membership

/-!
# Letter representations of `F(Gen k)` (bit-size track L, milestone B-L2)

`docs/bitsize/BLUEPRINT-BITS.md`, §2.3 (reduction R3, "Lean design").

`Membership.lean` uses the representation `φ = phi k` of Tang's free group only through
injectivity, `Γ(4)`, the matrices of words, and the span of the first four normals. This file
packages exactly these properties:

* `LetterRep k`: computable letter matrices `mat : Gen k → Mat₂(ℤ)` of determinant `1`, whose
  lift `F(Gen k) → SL(2, ℤ)` is injective with image in `Γ(4)`, such that `1, mat x, mat pad₀,
  mat pad₁` satisfy the spanning condition (F4);
* for `ρ : LetterRep k`: `ρ.phi`, `ρ.wletter`, `ρ.wmat` and the bridges `wmat_eq_phi`, `det_wmat`,
  `wmat_gamma4`, `wmat_invW`;
* the normals `ρ.vL G` of **any** list of words `G` that starts with `[], x, pad₀, pad₁`
  (`FrameHead G`), and `frameHyp_vL : FrameHyp G.length (ρ.vL G)`. For Tang's list `gList rels`:
  `ρ.vT rels`, `ρ.frameHyp_vT`, the target `ρ.LT rels u = Lam (ρ.wmat (commW u)) 1`,
  `LT_mul_inv`, `LT_inv_mul`;
* instances: `repN k` (R3: `t i ↦ gmatH i · gmatH (−4−i)`, `s i ↦ gmatH (−4−i)⁻¹`, `x ↦ gmatH (−1)`,
  `pad e ↦ gmatH (−2−e)`, so that `t i s i ↦ gmatH i` is a single parabolic), and the committed
  representation `repTang k` (cross-check: `repTang_vT`, `repTang_LT` hold by `rfl`).
-/

namespace Tang

open Matrix
open scoped commutatorElement

/-- A `2 × 2` integer matrix of determinant `1` as an element of `SL(2, ℤ)`. -/
def toSL (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det = 1) : SpecialLinearGroup (Fin 2) ℤ := ⟨A, h⟩

@[simp] lemma coe_toSL (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det = 1) :
    ((toSL A h : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = A := rfl

/-- A faithful `Γ(4)` representation of `F(Gen k)` with computable letter matrices and spanning
fixed normals `1, mat x, mat pad₀, mat pad₁`. -/
structure LetterRep (k : ℕ) where
  /-- The matrix of a generator. -/
  mat : Gen k → Matrix (Fin 2) (Fin 2) ℤ
  det : ∀ q, (mat q).det = 1
  inj : Function.Injective (FreeGroup.lift fun q => toSL (mat q) (det q))
  gamma4 : ∀ q, toSL (mat q) (det q) ∈ CongruenceSubgroup.Gamma 4
  span : ∀ z : V4 → ℤ, bil z (vec2 1) = 0 → bil z (vec2 (mat .x)) = 0 →
    bil z (vec2 (mat (.pad 0))) = 0 → bil z (vec2 (mat (.pad 1))) = 0 → z = 0

namespace LetterRep

variable {k : ℕ} (ρ : LetterRep k)

/-! ### The representation and the matrices of words -/

/-- The generator images in `SL(2, ℤ)`. -/
def gen (q : Gen k) : SpecialLinearGroup (Fin 2) ℤ := toSL (ρ.mat q) (ρ.det q)

/-- The representation `F(Gen k) → SL(2, ℤ)`. -/
def phi : FreeGroup (Gen k) →* SpecialLinearGroup (Fin 2) ℤ := FreeGroup.lift ρ.gen

theorem phi_injective : Function.Injective ρ.phi := ρ.inj

theorem phi_mem_gamma4 (w : FreeGroup (Gen k)) : ρ.phi w ∈ CongruenceSubgroup.Gamma 4 :=
  FreeGroup.range_lift_le (by rintro _ ⟨q, rfl⟩; exact ρ.gamma4 q) ⟨w, rfl⟩

/-- The matrix of a letter. -/
def wletter (q : Gen k × Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  if q.2 then ρ.mat q.1 else adj2 (ρ.mat q.1)

/-- The matrix of a word (computable). -/
def wmat (w : GWord k) : Matrix (Fin 2) (Fin 2) ℤ := (w.map ρ.wletter).prod

lemma coe_phi_mk_single (q : Gen k × Bool) :
    ((ρ.phi (FreeGroup.mk [q]) : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      ρ.wletter q := by
  rcases q with ⟨g, b⟩
  cases b
  · rw [mk_false, map_inv, phi, FreeGroup.lift_apply_of, Matrix.SpecialLinearGroup.coe_inv,
      wletter, ← adj2_eq_adjugate]
    rfl
  · rw [show FreeGroup.mk [(g, true)] = FreeGroup.of g from rfl, phi, FreeGroup.lift_apply_of]
    rfl

theorem wmat_eq_phi (w : GWord k) :
    ρ.wmat w = ((ρ.phi (FreeGroup.mk w) : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
  induction w with
  | nil =>
    rw [show FreeGroup.mk ([] : GWord k) = 1 from rfl, map_one]
    rfl
  | cons q w ih =>
    rw [mk_cons, map_mul, Matrix.SpecialLinearGroup.coe_mul, coe_phi_mk_single, ← ih]
    simp [wmat]

theorem det_wmat (w : GWord k) : (ρ.wmat w).det = 1 := by
  rw [wmat_eq_phi]; exact Matrix.SpecialLinearGroup.det_coe _

lemma wmat_nil : ρ.wmat [] = 1 := rfl

lemma wmat_append (w w' : GWord k) : ρ.wmat (w ++ w') = ρ.wmat w * ρ.wmat w' := by
  simp [wmat, List.prod_append]

lemma wmat_single (q : Gen k) : ρ.wmat [(q, true)] = ρ.mat q := by
  simp [wmat, wletter]

lemma wmat_gamma4 (w : GWord k) :
    ((ρ.wmat w 0 0 : ℤ) : ZMod 4) = 1 ∧ ((ρ.wmat w 0 1 : ℤ) : ZMod 4) = 0 ∧
      ((ρ.wmat w 1 0 : ℤ) : ZMod 4) = 0 ∧ ((ρ.wmat w 1 1 : ℤ) : ZMod 4) = 1 := by
  rw [wmat_eq_phi]
  exact CongruenceSubgroup.Gamma_mem.1 (ρ.phi_mem_gamma4 _)

theorem wmat_invW (w : GWord k) : ρ.wmat (invW w) = adj2 (ρ.wmat w) := by
  rw [wmat_eq_phi, wmat_eq_phi, mk_invW, map_inv, Matrix.SpecialLinearGroup.coe_inv,
    adj2_eq_adjugate]

/-! ### The normals of a list of words -/

/-- The normals `vec (g_i)` of a list of words `G = [g_0, g_1, …]`. -/
def vL (G : List (GWord k)) (i : Fin G.length) : V4 → ℤ := vec2 (ρ.wmat (G.get i))

/-- `G` starts with the fixed words `[], x, pad₀, pad₁` (which give the spanning condition). -/
def FrameHead (G : List (GWord k)) : Prop :=
  ∃ L, G = [] :: [(.x, true)] :: [(.pad 0, true)] :: [(.pad 1, true)] :: L

theorem frameHyp_vL {G : List (GWord k)} (hG : FrameHead G) : FrameHyp G.length (ρ.vL G) where
  two := by obtain ⟨L, rfl⟩ := hG; simp
  norm i := by
    unfold vL vec2
    rw [bil_self_vec, det_wmat]; norm_num
  mod4 i j := by
    obtain ⟨a1, a2, a3, a4⟩ := ρ.wmat_gamma4 (G.get i)
    obtain ⟨b1, b2, b3, b4⟩ := ρ.wmat_gamma4 (G.get j)
    have h : ((bil (ρ.vL G i) (ρ.vL G j) : ℤ) : ZMod 4) = ((2 : ℤ) : ZMod 4) := by
      unfold bil vL vec2
      push_cast
      rw [a1, a2, a3, a4, b1, b2, b3, b4]
      norm_num
    rw [ZMod.intCast_eq_intCast_iff'] at h
    simpa using h
  span z hz := by
    obtain ⟨L, rfl⟩ := hG
    have e0 := hz ⟨0, by simp⟩
    have e1 := hz ⟨1, by simp⟩
    have e2 := hz ⟨2, by simp⟩
    have e3 := hz ⟨3, by simp⟩
    simp only [vL, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
      wmat_single] at e0 e1 e2 e3
    exact ρ.span z e0 e1 e2 e3

/-- The fixed normal `vec 1` at position `0`. -/
lemma vL_zero (L : List (GWord k)) : ρ.vL ([] :: L) ⟨0, by simp⟩ = vec2 1 := rfl

/-! ### Tang's list `gList rels` and the target matrix -/

/-- The reflection normals of the presentation `rels` (Tang's `g_0 = 1, g_1, …`). -/
def vT (rels : List (WordProblem.Word k)) (i : Fin (mT rels)) : V4 → ℤ := ρ.vL (gList rels) i

theorem frameHead_gList (rels : List (WordProblem.Word k)) : FrameHead (gList rels) := ⟨_, rfl⟩

theorem frameHyp_vT (rels : List (WordProblem.Word k)) : FrameHyp (mT rels) (ρ.vT rels) :=
  ρ.frameHyp_vL (frameHead_gList rels)

/-- `Lam W 1 · Lam W⁻¹ 1 = 1` for the matrix `W` of a word. -/
theorem lam_wmat_mul_inv (w : GWord k) : Lam (ρ.wmat w) 1 * Lam (adj2 (ρ.wmat w)) 1 = 1 := by
  rw [← Lam_mul, adj2_eq_adjugate, mul_adjugate, det_wmat, one_smul, one_mul, Lam_one]

theorem lam_wmat_inv_mul (w : GWord k) : Lam (adj2 (ρ.wmat w)) 1 * Lam (ρ.wmat w) 1 = 1 := by
  rw [← Lam_mul, adj2_eq_adjugate, adjugate_mul, det_wmat, one_smul, one_mul, Lam_one]

/-- The target matrix of eq. (membership) for the input word `u` (`rels` only fixes `k`). -/
def LT (_rels : List (WordProblem.Word k)) (u : WordProblem.Word k) : Matrix V4 V4 ℤ :=
  Lam (ρ.wmat (commW u)) 1

theorem LT_mul_inv (rels : List (WordProblem.Word k)) (u : WordProblem.Word k) :
    ρ.LT rels u * Lam (adj2 (ρ.wmat (commW u))) 1 = 1 :=
  ρ.lam_wmat_mul_inv _

theorem LT_inv_mul (rels : List (WordProblem.Word k)) (u : WordProblem.Word k) :
    Lam (adj2 (ρ.wmat (commW u))) 1 * ρ.LT rels u = 1 :=
  ρ.lam_wmat_inv_mul _

end LetterRep

/-! ### R3: the parabolic letters -/

/-- R3: `t i ↦ gmatH i · gmatH (−4−i)`, `s i ↦ gmatH (−4−i)⁻¹`, `x ↦ gmatH (−1)`,
`pad e ↦ gmatH (−2−e)` (the images of the generators under `φN = lift genH ∘ nielsen`). -/
def matN {k : ℕ} : Gen k → Matrix (Fin 2) (Fin 2) ℤ
  | .t i => gmatH i * gmatH (-4 - i)
  | .s i => adj2 (gmatH (-4 - i))
  | .x => gmatH (-1)
  | .pad e => gmatH (-2 - e)

lemma det_adj2 (a : Matrix (Fin 2) (Fin 2) ℤ) : (adj2 a).det = a.det := by
  rw [adj2, det_fin_two_of, det_fin_two]; ring

lemma det_matN {k : ℕ} (q : Gen k) : (matN q).det = 1 := by
  cases q <;> simp only [matN, det_mul, det_adj2, det_gmatH, mul_one]

/-- The lift of the letter matrices `matN` is `φN`. -/
theorem lift_matN (k : ℕ) :
    FreeGroup.lift (fun q : Gen k => toSL (matN q) (det_matN q)) = phiN k := by
  refine FreeGroup.ext_hom _ _ fun q => ?_
  rw [FreeGroup.lift_apply_of]
  ext i j
  cases q with
  | t i => simp [phiN, nielsen, genH, idxN, matN]
  | s i =>
    simp only [phiN, nielsen, MonoidHom.comp_apply, FreeGroup.lift_apply_of, map_inv,
      Matrix.SpecialLinearGroup.coe_inv, ← adj2_eq_adjugate]
    simp [genH, idxN, matN]
  | x => simp [phiN, nielsen, genH, idxN, matN]
  | pad e => simp [phiN, nielsen, genH, idxN, matN]

/-- **The R3 letter representation**: `φN(t i · s i) = gmatH i` (`phiN_ts`). -/
def repN (k : ℕ) : LetterRep k where
  mat := matN
  det := det_matN
  inj := by rw [lift_matN]; exact phiN_injective k
  gamma4 q := by
    have h := phiN_mem_gamma4 k (FreeGroup.of q)
    rwa [← lift_matN, FreeGroup.lift_apply_of] at h
  span z e0 e1 e2 e3 := by
    have h2 : matN (k := k) (.pad 0) = gmatH (-2) := by simp [matN]
    have h3 : matN (k := k) (.pad 1) = gmatH (-3) := by simp [matN]
    rw [h2] at e2; rw [h3] at e3
    exact spanH z e0 e1 e2 e3

theorem repN_ts (k : ℕ) (i : Fin k) :
    (repN k).wmat [(.t i, true), (.s i, true)] = gmatH i := by
  rw [LetterRep.wmat_eq_phi]
  have h := phiN_ts k i
  rw [← lift_matN] at h
  rw [← h]
  rfl

/-- The committed representation (`Gen.idx`, `gmat`) as a `LetterRep`. -/
def repTang (k : ℕ) : LetterRep k where
  mat q := gmat q.idx
  det q := det_gmat _
  inj := phi_injective k
  gamma4 q := genSL_mem_gamma4 q
  span z e0 e1 e2 e3 := by
    simp [bil, gmat, vec2, Gen.idx] at e0 e1 e2 e3
    funext q
    rcases q with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp <;> omega

/-- Cross-check: the committed normals are those of `repTang`. -/
theorem repTang_vT {k : ℕ} (rels : List (WordProblem.Word k)) : (repTang k).vT rels = vT rels := rfl

theorem repTang_LT {k : ℕ} (rels : List (WordProblem.Word k)) (u : WordProblem.Word k) :
    (repTang k).LT rels u = LT rels u := rfl

end Tang

/-
Axiom check (`lean/scratch-BL/AxiomsL.lean`, 2026-11-30): `LetterRep.frameHyp_vL`, `LetterRep.frameHyp_vT`, `repN`, `repN_ts`, `repTang`, `repTang_vT`,
`lift_matN` depend on
[propext, Classical.choice, Quot.sound].
-/

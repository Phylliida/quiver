import QuiverMutation.FinChecks.Register5

/-!
# The connected 11-vertex `F₂ × F₂` register (wiki CONSTRUCTIONS "P₅ ⊕ P₅ / joined")

`docs/kernel-descent/register11_check.py` (`prover-logs/improved-gadget-3.txt` lines 6186–7206).
Two copies of `P₅` (vertices `0–4`, `5–9`) joined through vertex `10` with row `r = (0,0,6,6,−6)` to both.

* `P11_v`, `budget_P11`, `connected_P11`: the kernel vector `(1,2,2,2,4,1,2,2,2,4,1)` with strict budgets;
  the quiver is connected.
* `mutateSeq_U1` …: the four words `U₁, V₁, U₂, V₂` restore `P₁₁`.
* `register11_faithful`: words in `U₁, V₁` (block 1) followed by words in `U₂, V₂` (block 2) act on the
  kernel faithfully as `F₂ × F₂` (each block by `R_U, R_V` of `P₅`, `register5`).
-/

namespace FinChecks

open QuiverMutation Matrix

def P11 : Mat 11 :=
  !![0, 0, 6, 6, -6, 0, 0, 0, 0, 0, 0;
     0, 0, -6, -6, 6, 0, 0, 0, 0, 0, 0;
     -6, 6, 0, 0, 0, 0, 0, 0, 0, 0, -6;
     -6, 6, 0, 0, 0, 0, 0, 0, 0, 0, -6;
     6, -6, 0, 0, 0, 0, 0, 0, 0, 0, 6;
     0, 0, 0, 0, 0, 0, 0, 6, 6, -6, 0;
     0, 0, 0, 0, 0, 0, 0, -6, -6, 6, 0;
     0, 0, 0, 0, 0, -6, 6, 0, 0, 0, -6;
     0, 0, 0, 0, 0, -6, 6, 0, 0, 0, -6;
     0, 0, 0, 0, 0, 6, -6, 0, 0, 0, 6;
     0, 0, 6, 6, -6, 0, 0, 6, 6, -6, 0]

lemma isSkew_P11 : IsSkew P11 := by decide

/-- The blocks are copies of `P₅` and the joining row is `r = (0,0,6,6,−6)`. -/
theorem P11_blocks (i j : Fin 5) : P11 (Fin.castLE (by omega) i) (Fin.castLE (by omega) j) = P5 i j ∧
    P11 ⟨i + 5, by omega⟩ ⟨j + 5, by omega⟩ = P5 i j ∧ P11 10 (Fin.castLE (by omega) j) = ![0, 0, 6, 6, -6] j ∧
    P11 10 ⟨j + 5, by omega⟩ = ![0, 0, 6, 6, -6] j := by
  revert i j; decide

def v11 : Vec 11 := ![1, 2, 2, 2, 4, 1, 2, 2, 2, 4, 1]

theorem P11_v : P11 *ᵥ v11 = 0 := by decide

theorem budget_P11 (k : Fin 11) : 2 * v11 k < Tang.budget P11 v11 k := by
  revert k; decide

/-- Connectivity: every vertex is joined to vertex `10` by a path of length `≤ 2`. -/
theorem connected_P11 (i : Fin 11) : i = 10 ∨ P11 i 10 ≠ 0 ∨ ∃ j, P11 i j ≠ 0 ∧ P11 j 10 ≠ 0 := by
  revert i; decide

def wU1 : List (Fin 11) := [0, 1, 2, 4, 0, 1, 2, 4]
def wV1 : List (Fin 11) := [0, 1, 3, 4, 0, 1, 3, 4]
def wU2 : List (Fin 11) := [5, 6, 7, 9, 5, 6, 7, 9]
def wV2 : List (Fin 11) := [5, 6, 8, 9, 5, 6, 8, 9]

theorem mutateSeq_U1 : mutateSeq wU1 P11 = P11 := by decide +kernel
theorem mutateSeq_V1 : mutateSeq wV1 P11 = P11 := by decide +kernel
theorem mutateSeq_U2 : mutateSeq wU2 P11 = P11 := by decide +kernel
theorem mutateSeq_V2 : mutateSeq wV2 P11 = P11 := by decide +kernel
theorem mutateSeq_U1r : mutateSeq wU1.reverse P11 = P11 := by decide +kernel
theorem mutateSeq_V1r : mutateSeq wV1.reverse P11 = P11 := by decide +kernel
theorem mutateSeq_U2r : mutateSeq wU2.reverse P11 = P11 := by decide +kernel
theorem mutateSeq_V2r : mutateSeq wV2.reverse P11 = P11 := by decide +kernel

/-- Kernel coordinates `(t₁, t₂) ↦ (E₅ t₁, E₅ t₂, 0)`. -/
def E11m : Matrix (Fin 11) (Fin 6) ℤ :=
  !![1, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0; 0, 1, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 0]

def pv (x : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : Fin 6 → ℤ := ![x.1 0, x.1 1, x.1 2, x.2 0, x.2 1, x.2 2]

def E11 (x : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : Vec 11 := E11m *ᵥ pv x

theorem P11_E11m : P11 * E11m = 0 := by decide

lemma E11_ker (x : (Fin 3 → ℤ) × (Fin 3 → ℤ)) : P11 *ᵥ E11 x = 0 := by
  rw [E11, mulVec_mulVec, P11_E11m, zero_mulVec]

lemma E11_injective : Function.Injective E11 := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have e : ∀ i : Fin 11, E11 (a, b) i = E11 (c, d) i := fun i => congrFun h i
  have h0 := e 0; have h2 := e 2; have h3 := e 3; have h5 := e 5; have h7 := e 7; have h8 := e 8
  simp [E11, E11m, pv, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h2 h3 h5 h7 h8
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simpa

/-- Block-diagonal `M ⊕ I` and `I ⊕ M` on the six kernel coordinates. -/
def bd1 (M : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 6) (Fin 6) ℤ := fun i j =>
  if hi : i.val < 3 then (if hj : j.val < 3 then M ⟨i, hi⟩ ⟨j, hj⟩ else 0) else (if i = j then 1 else 0)
def bd2 (M : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 6) (Fin 6) ℤ := fun i j =>
  if hi : 3 ≤ i.val then (if hj : 3 ≤ j.val then M ⟨i - 3, by omega⟩ ⟨j - 3, by omega⟩ else 0)
  else (if i = j then 1 else 0)

lemma bd1_pv (M : Matrix (Fin 3) (Fin 3) ℤ) (x : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    bd1 M *ᵥ pv x = pv (M *ᵥ x.1, x.2) := by
  funext i; fin_cases i <;> simp [bd1, pv, mulVec, dotProduct, Fin.sum_univ_succ]
lemma bd2_pv (M : Matrix (Fin 3) (Fin 3) ℤ) (x : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    bd2 M *ᵥ pv x = pv (x.1, M *ᵥ x.2) := by
  funext i; fin_cases i <;> simp [bd2, pv, mulVec, dotProduct, Fin.sum_univ_succ]

theorem TM_U1 : TM wU1 P11 * E11m = E11m * bd1 RU := by decide +kernel
theorem TM_V1 : TM wV1 P11 * E11m = E11m * bd1 RV := by decide +kernel
theorem TM_U2 : TM wU2 P11 * E11m = E11m * bd2 RU := by decide +kernel
theorem TM_V2 : TM wV2 P11 * E11m = E11m * bd2 RV := by decide +kernel
theorem TM_U1r : TM wU1.reverse P11 * E11m = E11m * bd1 RU.adjugate := by decide +kernel
theorem TM_V1r : TM wV1.reverse P11 * E11m = E11m * bd1 RV.adjugate := by decide +kernel
theorem TM_U2r : TM wU2.reverse P11 * E11m = E11m * bd2 RU.adjugate := by decide +kernel
theorem TM_V2r : TM wV2.reverse P11 * E11m = E11m * bd2 RV.adjugate := by decide +kernel

lemma run11 {w : List (Fin 11)} {M : Matrix (Fin 6) (Fin 6) ℤ} (hw : mutateSeq w P11 = P11)
    (hT : TM w P11 * E11m = E11m * M) (x : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    Tang.St.run w ⟨P11, E11 x⟩ = ⟨P11, E11m *ᵥ (M *ᵥ pv x)⟩ := by
  rw [E11, run_eq _ _ isSkew_P11, hw, mulVec_mulVec, hT, ← mulVec_mulVec]

/-- Letter words of block 1 and block 2. -/
def lwA (l : Fin 2 × Bool) : List (Fin 11) :=
  if l.1 = 0 then (if l.2 then wU1 else wU1.reverse) else (if l.2 then wV1 else wV1.reverse)
def lwB (l : Fin 2 × Bool) : List (Fin 11) :=
  if l.1 = 0 then (if l.2 then wU2 else wU2.reverse) else (if l.2 then wV2 else wV2.reverse)

lemma lgen5_coe (l : Fin 2 × Bool) : (lgen5 l : Matrix (Fin 3) (Fin 3) ℤ) =
    if l.1 = 0 then (if l.2 then RU else RU.adjugate) else (if l.2 then RV else RV.adjugate) := by
  obtain ⟨i, b⟩ := l
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals cases b <;> simp [lgen5, gU, gV, Matrix.SpecialLinearGroup.coe_inv]

lemma run_lwA (l : Fin 2 × Bool) (x : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    Tang.St.run (lwA l) ⟨P11, E11 x⟩ = ⟨P11, E11 ((lgen5 l : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ x.1, x.2)⟩ := by
  rw [lgen5_coe]
  obtain ⟨i, b⟩ := l
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals cases b
  · rw [show lwA (0, false) = wU1.reverse from rfl, run11 mutateSeq_U1r TM_U1r, bd1_pv]; rfl
  · rw [show lwA (0, true) = wU1 from rfl, run11 mutateSeq_U1 TM_U1, bd1_pv]; rfl
  · rw [show lwA (1, false) = wV1.reverse from rfl, run11 mutateSeq_V1r TM_V1r, bd1_pv]; rfl
  · rw [show lwA (1, true) = wV1 from rfl, run11 mutateSeq_V1 TM_V1, bd1_pv]; rfl

lemma run_lwB (l : Fin 2 × Bool) (x : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    Tang.St.run (lwB l) ⟨P11, E11 x⟩ = ⟨P11, E11 (x.1, (lgen5 l : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ x.2)⟩ := by
  rw [lgen5_coe]
  obtain ⟨i, b⟩ := l
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  all_goals cases b
  · rw [show lwB (0, false) = wU2.reverse from rfl, run11 mutateSeq_U2r TM_U2r, bd2_pv]; rfl
  · rw [show lwB (0, true) = wU2 from rfl, run11 mutateSeq_U2 TM_U2, bd2_pv]; rfl
  · rw [show lwB (1, false) = wV2.reverse from rfl, run11 mutateSeq_V2r TM_V2r, bd2_pv]; rfl
  · rw [show lwB (1, true) = wV2 from rfl, run11 mutateSeq_V2 TM_V2, bd2_pv]; rfl

lemma foldr_A (L : List (Fin 2 × Bool)) (x : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    L.foldr (fun a g => (fun y : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
      ((lgen5 a : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ y.1, y.2)) ∘ g) id x =
      (((L.map lgen5).prod : SpecialLinearGroup (Fin 3) ℤ) *ᵥ x.1, x.2) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, Function.comp_apply, ih, List.map_cons, List.prod_cons,
      Matrix.SpecialLinearGroup.coe_mul, mulVec_mulVec]

lemma foldr_B (L : List (Fin 2 × Bool)) (x : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    L.foldr (fun a g => (fun y : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
      (y.1, (lgen5 a : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ y.2)) ∘ g) id x =
      (x.1, ((L.map lgen5).prod : SpecialLinearGroup (Fin 3) ℤ) *ᵥ x.2) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, Function.comp_apply, ih, List.map_cons, List.prod_cons,
      Matrix.SpecialLinearGroup.coe_mul, mulVec_mulVec]

lemma regRep_eq_prod (g : FreeGroup (Fin 2)) :
    regRep g = ((FreeGroup.toWord g).map lgen5).prod := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := g)]
  rw [regRep, FreeGroup.lift_mk]; rfl

/-- The mutation word of `(g, h) ∈ F₂ × F₂`: block-1 word of `g`, then block-2 word of `h`. -/
def mword11 (g h : FreeGroup (Fin 2)) : List (Fin 11) :=
  ((FreeGroup.toWord g).reverse.map lwA).flatten ++ ((FreeGroup.toWord h).reverse.map lwB).flatten

theorem run_mword11 (g h : FreeGroup (Fin 2)) (x : (Fin 3 → ℤ) × (Fin 3 → ℤ)) :
    Tang.St.run (mword11 g h) ⟨P11, E11 x⟩ =
      ⟨P11, E11 ((regRep g : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ x.1,
        (regRep h : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ x.2)⟩ := by
  rw [mword11, run_append', run_letters_gen P11 E11 lwA _ run_lwA, foldr_A,
    run_letters_gen P11 E11 lwB _ run_lwB, foldr_B, regRep_eq_prod, regRep_eq_prod]

lemma regRep_ext {g g' : FreeGroup (Fin 2)}
    (h : ∀ t, (regRep g : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ t = (regRep g' : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ t) :
    g = g' :=
  regRep_injective (Subtype.ext (Matrix.toLin'.injective (LinearMap.ext fun t => by
    simpa [Matrix.toLin'_apply] using h t)))

/-- **`F₂ × F₂` register.** Two pairs `(g, h)`, `(g', h')` give mutation words with the same kernel
transport on every kernel vector of `P₁₁` iff they are equal: the restoring words act on `ker P₁₁` as a
faithful `F₂ × F₂`. -/
theorem register11_faithful (g h g' h' : FreeGroup (Fin 2)) :
    (∀ v : Vec 11, P11 *ᵥ v = 0 →
      Tang.St.run (mword11 g h) ⟨P11, v⟩ = Tang.St.run (mword11 g' h') ⟨P11, v⟩) ↔ g = g' ∧ h = h' := by
  constructor
  · intro H
    have key : ∀ t1 t2 : Fin 3 → ℤ, ((regRep g : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ t1,
        (regRep h : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ t2) = ((regRep g' : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ t1,
        (regRep h' : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ t2) := by
      intro t1 t2
      have := H (E11 (t1, t2)) (E11_ker _)
      rw [run_mword11, run_mword11] at this
      simp only [Tang.St.mk.injEq, true_and] at this
      exact E11_injective this
    exact ⟨regRep_ext fun t => congrArg Prod.fst (key t 0),
      regRep_ext fun t => congrArg Prod.snd (key 0 t)⟩
  · rintro ⟨rfl, rfl⟩ _ _
    rfl

end FinChecks

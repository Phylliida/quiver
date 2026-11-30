import QuiverMutation.Tang.Frame

/-!
# The frame argument for an abstract matrix `D` (bit-size reduction, milestone B-F1)

`docs/bitsize/BLUEPRINT-BITS.md`, §2.1 (reduction R1).

The committed `Tang/Frame.lean` proves `frame_iff` for Tang's matrix `Dmat v`, whose off-block entries
are `−Lodd ± A_ij/2` with one global odd constant `Lodd`. The argument (syllable normal form, Tang's
positivity invariant, adjointness, injectivity of `fRow`) only uses seven local facts about `D`,
collected in `DHyp v D`:
* `D s s = 2` and `D (i,+) (i,−) = 0` (with symmetry, the diagonal blocks are `2·1`);
* `D` is symmetric;
* off-block entries are `≤ −3` (the positivity step);
* `D (i,+) t − D (i,−) t = sgn · A_{i,t.1}` (pairs act on `f`-rows as reflections);
* `D (i,+) (j,b) + D (i,−) (j,b)` does not depend on `b` (full syllables keep symmetric rows symmetric);
* every column sum is negative (so `x₀ = −𝟙ᵀ D` is positive).

This file is the committed proof (lines 216–827 of `Frame.lean`) with `Dmat v` replaced by an arbitrary
`D` satisfying `DHyp v D`; the `Dmat`-free definitions and lemmas of `Frame.lean` (`sylLetters`,
`Frame.sylStack`, `syl`, `SylReduced`, `IsSymRow`, `IsAntiRow`, `SylInv`, `negMass`, `adjoint_gen`, …)
are reused. Names of the copied `D`-dependent declarations carry the suffix `G`.

* `DHyp`, `dhyp_Dmat` (the committed `Dmat` is an instance);
* `rowAct_eq_sylG`, `adjointG`, **`frame_iffG`**.
-/

namespace Tang

open QuiverMutation Matrix Frame

variable {m : ℕ} (v : Fin m → V4 → ℤ)

/-- The properties of Tang's matrix `D` used by the frame argument (Tang §3). -/
structure DHyp (D : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) : Prop where
  self : ∀ s, D s s = 2
  mate : ∀ i, D (i, false) (i, true) = 0
  symm : ∀ s t, D s t = D t s
  off_le : ∀ s t, s.1 ≠ t.1 → D s t ≤ -3
  diff : ∀ i t, D (i, false) t - D (i, true) t = sgn t.2 * Amat v i t.1
  sum : ∀ i j, D (i, false) (j, false) + D (i, true) (j, false) =
    D (i, false) (j, true) + D (i, true) (j, true)
  colsum : ∀ t, ∑ u, D u t < 0

/-- The committed `Dmat` satisfies `DHyp`. -/
theorem dhyp_Dmat (hv : FrameHyp m v) : DHyp v (Dmat v) where
  self s := Dmat_self s
  mate i := Dmat_ft i
  symm s t := Dmat_symm s t
  off_le _ _ h := Dmat_off_le hv h
  diff i t := Dmat_diff hv i t
  sum i j := by rw [Dmat_sum, Dmat_sum]
  colsum t := by
    rw [sum_Dmat_col hv t]
    have h3 : (3 : ℤ) ≤ Lodd v := by
      have := Lodd_pos (v := v)
      unfold Lodd
      have : (0 : ℤ) ≤ ((Finset.univ.sup fun q : Fin m × Fin m => (Amat v q.1 q.2).natAbs : ℕ) : ℤ) :=
        Int.natCast_nonneg _
      omega
    have h2 : (2 : ℤ) ≤ m := by exact_mod_cast hv.two
    nlinarith

variable (D : Matrix (Fin m × Bool) (Fin m × Bool) ℤ)

/-- The action of the syllable `(i, p)` on a row. -/
def sylActG (i : Fin m) (p : Bool × Bool) (x : Fin m × Bool → ℤ) : Fin m × Bool → ℤ :=
  rowAct D (sylLetters (i, p)) x

/-- The action of a syllable stack (head = last syllable). -/
def stackActG (st : List (Fin m × Bool × Bool)) (x : Fin m × Bool → ℤ) : Fin m × Bool → ℤ :=
  rowAct D (st.reverse.flatMap sylLetters) x

/-- `x₀ = −𝟙ᵀ D`. -/
def x0G : Fin m × Bool → ℤ := (fun _ => (-1 : ℤ)) ᵥ* D

namespace FrameG

variable {v D}

/-! ### Consequences of `DHyp` on the diagonal blocks -/

section Blocks

variable (hD : DHyp v D)
include hD

lemma D_ft (i : Fin m) : D (i, false) (i, true) = 0 := hD.mate i
lemma D_tf (i : Fin m) : D (i, true) (i, false) = 0 := by rw [hD.symm]; exact hD.mate i
lemma D_ff (i : Fin m) : D (i, false) (i, false) = 2 := hD.self _
lemma D_tt (i : Fin m) : D (i, true) (i, true) = 2 := hD.self _

end Blocks

private lemma bil_sub_leftG (x x' y : V4 → ℤ) : bil (x - x') y = bil x y - bil x' y := by
  simp only [bil, Pi.sub_apply]; ring

/-! ### Rows: pairs of mates, syllables, stacks -/

section Rows

variable (hD : DHyp v D)
include hD

lemma rowRefl_involG (s : Fin m × Bool) (y : Fin m × Bool → ℤ) :
    rowRefl D s (rowRefl D s y) = y :=
  rowRefl_rowRefl (hD.self s) y

lemma rowRefl_mate_commG (i : Fin m) (y : Fin m × Bool → ℤ) :
    rowRefl D (i, false) (rowRefl D (i, true) y) = rowRefl D (i, true) (rowRefl D (i, false) y) :=
  rowRefl_comm (D_ft hD i) (D_tf hD i) y

/-- Firing both mates of block `i`, closed form. -/
lemma rowAct_pairOf_applyG (x : Fin m × Bool → ℤ) (i : Fin m) (t : Fin m × Bool) :
    rowAct D (pairOf i) x t = x t - D (i, false) t * x (i, false) - D (i, true) t * x (i, true) := by
  simp only [pairOf, rowAct_cons, rowAct_nil, rowRefl_apply, D_ft hD]
  ring

/-- Closed form of a syllable (the two mates do not interact). -/
lemma sylAct_applyG (i : Fin m) (p : Bool × Bool) (x : Fin m × Bool → ℤ) (t : Fin m × Bool) :
    sylActG D i p x t = x t - (if p.1 then D (i, false) t * x (i, false) else 0)
      - (if p.2 then D (i, true) t * x (i, true) else 0) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> simp [sylActG, sylLetters, D_ft hD]

lemma sylAct_blockG (i : Fin m) (p : Bool × Bool) (x : Fin m × Bool → ℤ) (b : Bool) :
    sylActG D i p x (i, b) = if cond b p.2 p.1 then -x (i, b) else x (i, b) := by
  rw [sylAct_applyG hD]
  rcases p with ⟨_ | _, _ | _⟩ <;> cases b <;>
    simp [D_ft hD, D_tf hD, D_ff hD, D_tt hD] <;> ring

omit hD in
lemma sylAct_fullG (i : Fin m) (x : Fin m × Bool → ℤ) :
    sylActG D i (true, true) x = rowAct D (pairOf i) x := rfl

lemma sylAct_full_involG (i : Fin m) (y : Fin m × Bool → ℤ) :
    sylActG D i (true, true) (sylActG D i (true, true) y) = y := by
  simp only [sylActG, sylLetters, if_true, List.cons_append, List.nil_append, rowAct_cons,
    rowAct_nil, rowRefl_mate_commG hD, rowRefl_involG hD]

/-- Appending a letter to a syllable of the same block. -/
lemma sylAct_xorG (i : Fin m) (p : Bool × Bool) (b : Bool) (y : Fin m × Bool → ℤ) :
    sylActG D i (sylXor p (sylBit b)) y = rowRefl D (i, b) (sylActG D i p y) := by
  rcases p with ⟨_ | _, _ | _⟩ <;> cases b <;>
    simp [sylActG, sylLetters, sylXor, sylBit, rowRefl_involG hD, rowRefl_mate_commG hD]

omit hD in
lemma sylAct_bitG (s : Fin m × Bool) (y : Fin m × Bool → ℤ) :
    sylActG D s.1 (sylBit s.2) y = rowRefl D s y := by
  obtain ⟨i, b⟩ := s
  cases b <;> simp [sylActG, sylLetters, sylBit]

omit hD in
@[simp] lemma stackAct_nilG (x : Fin m × Bool → ℤ) : stackActG D [] x = x := rfl

omit hD in
lemma stackAct_consG (q : Fin m × Bool × Bool) (st : List (Fin m × Bool × Bool))
    (x : Fin m × Bool → ℤ) : stackActG D (q :: st) x = sylActG D q.1 q.2 (stackActG D st x) := by
  simp only [stackActG, sylActG, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
    rowAct_append, Prod.mk.eta]

lemma stackAct_pushG (s : Fin m × Bool) (st : List (Fin m × Bool × Bool)) (x : Fin m × Bool → ℤ) :
    stackActG D (sylPush s st) x = rowRefl D s (stackActG D st x) := by
  cases st with
  | nil =>
    simp only [sylPush, stackAct_consG, stackAct_nilG]
    exact sylAct_bitG s x
  | cons q rest =>
    simp only [sylPush]
    by_cases hq : q.1 = s.1
    · rw [if_pos hq]
      have key := sylAct_xorG hD q.1 q.2 s.2 (stackActG D rest x)
      have hs : s = (q.1, s.2) := by rw [hq]
      split_ifs with h0
      · rw [h0] at key
        rw [stackAct_consG, hs, ← key]
        simp [sylActG, sylLetters]
      · rw [stackAct_consG, stackAct_consG, key, hs]
    · rw [if_neg hq, stackAct_consG, sylAct_bitG]

lemma stackAct_foldlG (ks : List (Fin m × Bool)) (st : List (Fin m × Bool × Bool))
    (x : Fin m × Bool → ℤ) :
    stackActG D (ks.foldl (fun st s => sylPush s st) st) x = rowAct D ks (stackActG D st x) := by
  induction ks generalizing st with
  | nil => rfl
  | cons s ks ih => rw [List.foldl_cons, ih, stackAct_pushG hD, rowAct_cons]

lemma rowAct_eq_stackActG (ks : List (Fin m × Bool)) (x : Fin m × Bool → ℤ) :
    rowAct D ks x = stackActG D (sylStack ks) x :=
  (stackAct_foldlG hD ks [] x).symm

omit hD in
lemma rowAct_flatMapG {α : Type*} (f : α → List (Fin m × Bool)) (l : List α) (x : Fin m × Bool → ℤ) :
    rowAct D (l.flatMap f) x = l.foldl (fun x q => rowAct D (f q) x) x := by
  induction l generalizing x with
  | nil => rfl
  | cons q l ih => rw [List.flatMap_cons, rowAct_append, ih, List.foldl_cons]

end Rows

/-! ### Symmetric rows under full syllables -/

lemma sylAct_full_symG (hD : DHyp v D) {x : Fin m × Bool → ℤ} (hx : IsSymRow x) (i : Fin m) :
    IsSymRow (sylActG D i (true, true) x) := by
  intro j
  rw [sylAct_applyG hD, sylAct_applyG hD]
  simp only [if_true]
  rw [hx j, hx i]
  have h := hD.sum i j
  linear_combination (-x (i, true)) * h

/-! ### The positivity invariant -/

/-- **The step lemma** (Tang's faithfulness argument): firing a syllable at a block whose
coordinates are positive and dominate the negative mass `N` elsewhere. -/
lemma inv_coreG (hD : DHyp v D) {x : Fin m × Bool → ℤ} {i : Fin m} {p : Bool × Bool}
    (hp : p ≠ (false, false)) (N : ℤ) (h1 : ∀ b, 0 < x (i, b) ∧ N ≤ x (i, b))
    (h2 : ∀ t : Fin m × Bool, t.1 ≠ i → -N ≤ x t) : SylInv (sylActG D i p x) i p := by
  obtain ⟨ha, haN⟩ := h1 false
  obtain ⟨hc, hcN⟩ := h1 true
  have hblock := sylAct_blockG hD i p x
  have hoff : ∀ t : Fin m × Bool, t.1 ≠ i →
      2 * x (i, false) ≤ -(D (i, false) t * x (i, false)) ∧
      2 * x (i, true) ≤ -(D (i, true) t * x (i, true)) := by
    intro t ht
    have d1 := hD.off_le (i, false) t (Ne.symm ht)
    have d2 := hD.off_le (i, true) t (Ne.symm ht)
    constructor <;> nlinarith
  rcases p with ⟨_ | _, _ | _⟩
  · exact absurd rfl hp
  · -- (false, true)
    have hneg : negMass (sylActG D i (false, true) x) i = x (i, true) := by
      unfold negMass; rw [hblock false, hblock true]
      simp only [cond_false, cond_true, if_true, Bool.false_eq_true, if_false, neg_neg]
      rw [pos_eq_zero (by omega), pos_eq_self (by omega), zero_add]
    refine ⟨fun t ht => ?_, fun b => ?_, fun b => ?_⟩
    · rw [hneg, sylAct_applyG hD]
      have := hoff t ht; have := h2 t ht
      simp only [Bool.false_eq_true, if_false, if_true, sub_zero]
      constructor <;> linarith
    · cases b <;> simp [hblock] <;> omega
    · cases b <;> simp [hblock] <;> omega
  · -- (true, false)
    have hneg : negMass (sylActG D i (true, false) x) i = x (i, false) := by
      unfold negMass; rw [hblock false, hblock true]
      simp only [cond_false, cond_true, if_true, Bool.false_eq_true, if_false, neg_neg]
      rw [pos_eq_self (by omega), pos_eq_zero (by omega), add_zero]
    refine ⟨fun t ht => ?_, fun b => ?_, fun b => ?_⟩
    · rw [hneg, sylAct_applyG hD]
      have := hoff t ht; have := h2 t ht
      simp only [Bool.false_eq_true, if_false, if_true, sub_zero]
      constructor <;> linarith
    · cases b <;> simp [hblock] <;> omega
    · cases b <;> simp [hblock] <;> omega
  · -- (true, true)
    have hneg : negMass (sylActG D i (true, true) x) i = x (i, false) + x (i, true) := by
      unfold negMass; rw [hblock false, hblock true]
      simp only [cond_false, cond_true, if_true, neg_neg]
      rw [pos_eq_self (by omega), pos_eq_self (by omega)]
    refine ⟨fun t ht => ?_, fun b => ?_, fun b => ?_⟩
    · rw [hneg, sylAct_applyG hD]
      have := hoff t ht; have := h2 t ht
      simp only [if_true]
      constructor <;> linarith
    · cases b <;> simp [hblock] <;> omega
    · cases b <;> simp [hblock] <;> omega

/-- Along a nonempty reduced stack started at a positive row, the invariant holds for the last
syllable. -/
lemma inv_stackG (hD : DHyp v D) {x₀ : Fin m × Bool → ℤ} (hx₀ : ∀ t, 0 < x₀ t)
    (st : List (Fin m × Bool × Bool)) :
    ∀ q : Fin m × Bool × Bool, SylReduced (q :: st) → SylInv (stackActG D (q :: st) x₀) q.1 q.2 := by
  induction st with
  | nil =>
    intro q h
    rw [stackAct_consG, stackAct_nilG]
    exact inv_coreG hD (h.2 q List.mem_cons_self) 0 (fun b => ⟨hx₀ _, (hx₀ _).le⟩)
      (fun t _ => by have := hx₀ t; omega)
  | cons q' st ih =>
    intro q h
    have hne : q.1 ≠ q'.1 := (List.isChain_cons_cons.1 h.1).1
    have hinv := ih q' h.tail
    rw [stackAct_consG]
    refine inv_coreG hD (h.2 q List.mem_cons_self) (negMass (stackActG D (q' :: st) x₀) q'.1)
      (fun b => hinv.1 (q.1, b) hne) (fun t _ => ?_)
    by_cases htj : t.1 = q'.1
    · obtain ⟨j, c⟩ := t
      simp only at htj
      subst htj
      exact neg_negMass_le _ _ c
    · have := (hinv.1 t htj).1
      have := negMass_nonneg (stackActG D (q' :: st) x₀) q'.1
      omega

/-- If the final row of a reduced stack started at a positive row is symmetric, every syllable
is full. -/
lemma full_of_symG (hD : DHyp v D) {x₀ : Fin m × Bool → ℤ} (hx₀ : ∀ t, 0 < x₀ t)
    (st : List (Fin m × Bool × Bool)) :
    SylReduced st → IsSymRow (stackActG D st x₀) → ∀ q ∈ st, q.2 = (true, true) := by
  induction st with
  | nil => intro _ _ q hq; simp at hq
  | cons q st ih =>
    intro hred hsym
    have hinv := inv_stackG hD hx₀ st q hred
    obtain ⟨i, p⟩ := q
    have hp : p = (true, true) := by
      have e := hsym i
      have hz := hinv.2.1
      have hs := hinv.2.2
      have hne := hred.2 (i, p) List.mem_cons_self
      simp only at hz hs hne e
      rcases p with ⟨_ | _, _ | _⟩
      · exact absurd rfl hne
      · have a1 := (hs true).2 rfl
        have a2 := hs false
        have a3 := hz false
        simp only [cond_false, Bool.false_eq_true, iff_false] at a2
        omega
      · have a1 := (hs false).2 rfl
        have a2 := hs true
        have a3 := hz true
        simp only [cond_true, Bool.false_eq_true, iff_false] at a2
        omega
      · rfl
    subst hp
    have hrest : IsSymRow (stackActG D st x₀) := by
      have e : stackActG D st x₀ =
          sylActG D i (true, true) (stackActG D ((i, true, true) :: st) x₀) := by
        rw [stackAct_consG, sylAct_full_involG hD]
      rw [e]
      exact sylAct_full_symG hD hsym i
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · rfl
    · exact ih hred.tail hrest r hr

/-! ### Pairs on `f`-rows -/

lemma rowAct_pairOf_fRowG (hD : DHyp v D) (i : Fin m) (z : V4 → ℤ) :
    rowAct D (pairOf i) (fRow v z) = fRow v (refl (v i) *ᵥ z) := by
  funext t
  rw [rowAct_pairOf_applyG hD, refl_mulVec]
  have hd := hD.diff i t
  simp only [fRow, sgn_false, sgn_true, one_mul, neg_one_mul]
  rw [bil_sub_leftG, bil_smul_left, bil_comm (v i) z]
  have e : D (i, false) t = D (i, true) t + sgn t.2 * Amat v i t.1 := by linarith
  rw [e]
  unfold Amat
  ring

lemma rowAct_flatMap_pairOf_fRowG (hD : DHyp v D) (l : List (Fin m)) (z : V4 → ℤ) :
    rowAct D (l.flatMap pairOf) (fRow v z) =
      fRow v ((l.reverse.map fun i => refl (v i)).prod *ᵥ z) := by
  induction l generalizing z with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons, rowAct_append, rowAct_pairOf_fRowG hD, ih]
    simp [List.prod_append, Matrix.mulVec_mulVec]

/-! ### The row `x₀ = −𝟙ᵀ D` -/

lemma x0_posG (hD : DHyp v D) (t : Fin m × Bool) : 0 < x0G D t := by
  have h := hD.colsum t
  simp only [x0G, vecMul, dotProduct, neg_one_mul, Finset.sum_neg_distrib]
  linarith

lemma vecMul_uG (hD : DHyp v D) (i : Fin m) :
    (Pi.single (i, false) 1 - Pi.single (i, true) 1) ᵥ* D = fRow v (v i) := by
  funext t
  rw [sub_vecMul, single_one_vecMul, single_one_vecMul, Pi.sub_apply]
  show D (i, false) t - D (i, true) t = _
  rw [hD.diff]
  rfl

end FrameG

open FrameG

/-! ### Exported statements -/

variable {v D}

/-- Every row word acts like its syllable normal form. -/
theorem rowAct_eq_sylG (hD : DHyp v D) (ks : List (Fin m × Bool)) (x : Fin m × Bool → ℤ) :
    rowAct D ks x = (syl ks).foldl (fun x q => sylActG D q.1 q.2 x) x := by
  rw [rowAct_eq_stackActG hD, stackActG, ← syl, rowAct_flatMapG]
  rfl

/-- **Adjointness** for `D`. -/
theorem adjointG (hD : DHyp v D) (ks : List (Fin m × Bool)) (y y' : Fin m × Bool → ℤ) :
    dotProduct (rowAct D ks (vecMul y D)) y' = dotProduct (rowAct D ks.reverse (vecMul y' D)) y :=
  adjoint_gen (fun s t => hD.symm s t) ks y y'

/-- **Tang's §3** (eq. (frame)) for any `D` with `DHyp v D`: the rows `f(e_a)` are carried
simultaneously to the rows `f(L e_a)` iff `L` is a product of the reflections `refl (v i)`. -/
theorem frame_iffG (hv : FrameHyp m v) (hD : DHyp v D) (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1)
    (_h2 : L' * L = 1) :
    RowOrbit D (fun a : V4 => fRow v (Pi.single a 1)) (fun a => fRow v (L *ᵥ Pi.single a 1))
      ↔ ∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L := by
  constructor
  · rintro ⟨ks, hks⟩
    have hks' : ∀ a : V4, rowAct D ks (fRow v (Pi.single a 1)) = fRow v (L *ᵥ Pi.single a 1) := hks
    -- 1. reversing the word
    have hz : ∀ z : V4 → ℤ, z = ∑ a, z a • (Pi.single a 1 : V4 → ℤ) := fun z => by
      funext q; simp [Finset.sum_apply, Pi.single_apply]
    have hrev : ∀ z : V4 → ℤ, rowAct D ks.reverse (fRow v (L *ᵥ z)) = fRow v z := by
      intro z
      calc rowAct D ks.reverse (fRow v (L *ᵥ z))
          = rowAct D ks.reverse (fRow v (L *ᵥ ∑ a, z a • Pi.single a 1)) := by
            rw [← hz z]
        _ = ∑ a, z a • rowAct D ks.reverse (fRow v (L *ᵥ Pi.single a 1)) := by
            rw [mulVec_sum, fRow_sum, rowAct_sum]
            simp only [mulVec_smul, fRow_smul, rowAct_smul]
        _ = ∑ a, z a • fRow v (Pi.single a 1) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← hks' a, rowAct_reverse_rowAct (fun s => hD.self s)]
        _ = fRow v z := by
            conv_rhs => rw [hz z]
            rw [fRow_sum]
            simp only [fRow_smul]
    -- 2. the rows `f(v i)`, reversed, are antisymmetric
    have hanti : ∀ i, IsAntiRow (rowAct D ks.reverse (fRow v (v i))) := by
      intro i
      have e : v i = L *ᵥ (L' *ᵥ v i) := by rw [mulVec_mulVec, h1, one_mulVec]
      rw [e, hrev]
      exact fRow_anti _
    -- 3. the row `rowAct ks x₀` is symmetric
    have hsym : IsSymRow (rowAct D ks (x0G D)) := by
      intro i
      have hadj := adjointG hD ks (fun _ => -1) (Pi.single (i, false) 1 - Pi.single (i, true) 1)
      rw [vecMul_uG hD i, dot_anti_neg_one (hanti i), dotProduct_sub, dotProduct_single,
        dotProduct_single, mul_one, mul_one] at hadj
      have : x0G D = (fun _ => (-1 : ℤ)) ᵥ* D := rfl
      rw [this]
      linarith
    -- 4. every syllable is full
    have hfull := full_of_symG hD (x0_posG hD) (sylStack ks) (sylReduced_sylStack ks)
      (by rw [← rowAct_eq_stackActG hD]; exact hsym)
    set l := (sylStack ks).reverse.map Prod.fst with hl
    have hact : ∀ x, rowAct D ks x = rowAct D (l.flatMap pairOf) x := by
      intro x
      rw [rowAct_eq_stackActG hD, stackActG, flatMap_sylLetters_full _
        (fun q hq => hfull q (List.mem_reverse.1 hq))]
    -- 5. injectivity of `f`
    refine ⟨l.reverse, ?_⟩
    have hcol : ∀ a : V4, (l.reverse.map fun i => refl (v i)).prod *ᵥ Pi.single a 1 =
        L *ᵥ Pi.single a 1 := by
      intro a
      apply fRow_injective hv
      rw [← rowAct_flatMap_pairOf_fRowG hD, ← hact, hks' a]
    ext i j
    have := congrFun (hcol j) i
    simpa [mulVec_single_one] using this
  · rintro ⟨l, hl⟩
    refine ⟨l.reverse.flatMap pairOf, fun a => ?_⟩
    rw [rowAct_flatMap_pairOf_fRowG hD, List.reverse_reverse, hl]

/-- Cross-check: the committed `frame_iff` re-derived from `frame_iffG`. -/
example (hv : FrameHyp m v) (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1) (h2 : L' * L = 1) :
    RowOrbit (Dmat v) (fun a : V4 => fRow v (Pi.single a 1)) (fun a => fRow v (L *ᵥ Pi.single a 1))
      ↔ ∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L :=
  frame_iffG hv (dhyp_Dmat v hv) L L' h1 h2

end Tang

/-
Axiom check (`lean/scratch-BF/AxiomsF1.lean`, 2026-11-30): `dhyp_Dmat`, `frame_iffG`, `rowAct_eq_sylG`,
`adjointG` depend on [propext, Classical.choice, Quot.sound].
-/

import QuiverMutation.ST.Prelim

/-!
# The Hurwitz action on families of vectors (milestone M8, part 1)

The braid group acts on families `β = (β_0, …, β_{m-1})` of vectors by the Hurwitz moves
(BLUEPRINT §5, M8):
* `σ_i` (`g = (true, i)`): `(…, β_i, β_{i+1}, …) ↦ (…, s_{β_i} β_{i+1}, β_i, …)`;
* `σ_i⁻¹` (`g = (false, i)`): `(…, β_i, β_{i+1}, …) ↦ (…, β_{i+1}, s_{β_{i+1}} β_i, …)`;
* the identity if `i + 1 ≥ m`.

Both moves preserve the product `s_{β_0} ⋯ s_{β_{m-1}}` (multiplied left to right, as in
`reflProd`), because `s_{s_x y} = s_x s_y s_x` and `s_x² = 1` for `(x, x) = 2`.

This file defines `hurwitz` and `hurwitzWord` on `Fin m → Vec n`, the same action `hurL`/`hwL` on
lists, and the relation `HR S l l'` ("`l'` is obtained from `l` by Hurwitz moves, up to the signs
of the entries"), with the move sequences used in Igusa–Schiffler's proof (`HR.toFront`,
`HR.pullFront`).
-/

namespace QuiverMutation.ST

open Matrix

variable {n : ℕ}

/-! ### Reflections in vectors of norm `2` -/

section Norm2

variable {S : Mat n}

lemma bil_neg_left (x y : Vec n) : bil S (-x) y = -bil S x y := by simp [bil]

lemma bil_neg_right (x y : Vec n) : bil S x (-y) = -bil S x y := by
  simp [bil, mulVec_neg, dotProduct_neg]

variable (hS : IsCartanLike S)
include hS

/-- A reflection in a vector of norm `2` is an isometry. -/
lemma bil_reflMat {x : Vec n} (hx : bil S x x = 2) (y z : Vec n) :
    bil S (reflMat S x *ᵥ y) (reflMat S x *ᵥ z) = bil S y z := by
  rw [reflMat_mulVec, reflMat_mulVec, bil_sub_smul_left, bil_sub_smul_right,
    bil_sub_smul_right, hx, bil_comm hS y x]
  ring

omit hS in
lemma reflMat_reflMat_mulVec_self {x : Vec n} (hx : bil S x x = 2) (y : Vec n) :
    reflMat S x *ᵥ (reflMat S x *ᵥ y) = y := by
  rw [mulVec_mulVec, reflMat_mul_self hx, one_mulVec]

/-- Conjugation: `s_{s_x y} = s_x s_y s_x` for `(x, x) = 2`. -/
lemma reflMat_reflMat_mulVec {x : Vec n} (hx : bil S x x = 2) (y : Vec n) :
    reflMat S (reflMat S x *ᵥ y) = reflMat S x * reflMat S y * reflMat S x := by
  rw [ext_iff_mulVec]; intro z
  rw [← mulVec_mulVec, ← mulVec_mulVec, reflMat_mulVec S (reflMat S x *ᵥ y),
    reflMat_mulVec S y, mulVec_sub, mulVec_smul, reflMat_reflMat_mulVec_self hx]
  congr 2
  rw [← bil_reflMat hS hx y (reflMat S x *ᵥ z), reflMat_reflMat_mulVec_self hx]

lemma bil_reflMat_self {x y : Vec n} (hx : bil S x x = 2) (hy : bil S y y = 2) :
    bil S (reflMat S x *ᵥ y) (reflMat S x *ᵥ y) = 2 := by
  rw [bil_reflMat hS hx, hy]

omit hS in
/-- A vector of norm `2` is determined up to sign by its reflection. -/
lemma eq_or_eq_neg_of_reflMat_eq {v v' : Vec n} (hv : bil S v v = 2) (hv' : bil S v' v' = 2)
    (h : reflMat S v = reflMat S v') : v = v' ∨ v = -v' := by
  have e1 : reflMat S v *ᵥ v = -v := reflMat_mulVec_self hv
  rw [h, reflMat_mulVec] at e1
  -- `2 v = c v'` with `c = (v', v)`
  set c := bil S v' v with hc
  have h2 : (2 : ℤ) • v = c • v' := by
    have : v - c • v' + v = 0 := by rw [e1]; abel
    rw [two_smul]; linear_combination (exp := 1) this
  have hc2 : c * c = 4 := by
    have := congrArg (fun w => bil S w w) h2
    simp only [bil, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    unfold bil at hv hv'
    rw [hv, hv'] at this
    linarith
  have hc' : c = 2 ∨ c = -2 := by
    have : (c - 2) * (c + 2) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hc' with h' | h'
  · left; ext i
    have := congrFun h2 i
    rw [h'] at this; simp at this; linarith
  · right; ext i
    have := congrFun h2 i
    rw [h'] at this; simp at this; simp; linarith

end Norm2

/-! ### Products of reflections in lists of vectors -/

/-- `s_{l_0} s_{l_1} ⋯ s_{l_{m-1}}`. -/
def lprod (S : Mat n) (l : List (Vec n)) : Mat n := (l.map (reflMat S)).prod

section LProd

variable {S : Mat n}

@[simp] lemma lprod_nil : lprod S [] = 1 := rfl

@[simp] lemma lprod_cons (x : Vec n) (l : List (Vec n)) :
    lprod S (x :: l) = reflMat S x * lprod S l := by simp [lprod]

lemma lprod_append (l l' : List (Vec n)) : lprod S (l ++ l') = lprod S l * lprod S l' := by
  simp [lprod]

lemma reflProd_eq_lprod (S : Mat n) (r : Fin n → Vec n) : reflProd S r = lprod S (List.ofFn r) := by
  simp [reflProd, lprod, List.ofFn_eq_map, List.map_map, Function.comp_def]

/-- All entries have norm `2`. -/
def Norm2 (S : Mat n) (l : List (Vec n)) : Prop := ∀ x ∈ l, bil S x x = 2

lemma lprod_mul_lprod_reverse {l : List (Vec n)} (hl : Norm2 S l) :
    lprod S l * lprod S l.reverse = 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : bil S x x = 2 := hl x (by simp)
    have ih' := ih fun y hy => hl y (by simp [hy])
    rw [List.reverse_cons, lprod_append, lprod_cons, lprod_cons, lprod_nil, Matrix.mul_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc (lprod S l), ih', Matrix.one_mul, reflMat_mul_self hx]

lemma lprod_reverse_mul_lprod {l : List (Vec n)} (hl : Norm2 S l) :
    lprod S l.reverse * lprod S l = 1 := by
  have := lprod_mul_lprod_reverse (S := S) (l := l.reverse) (fun x hx => hl x (by simpa using hx))
  rwa [List.reverse_reverse] at this

lemma lprod_cancel_left {l : List (Vec n)} (hl : Norm2 S l) {A B : Mat n}
    (h : lprod S l * A = lprod S l * B) : A = B := by
  have := congrArg (fun M => lprod S l.reverse * M) h
  simp only [← Matrix.mul_assoc, lprod_reverse_mul_lprod hl, Matrix.one_mul] at this
  exact this

lemma lprod_cancel_right {l : List (Vec n)} (hl : Norm2 S l) {A B : Mat n}
    (h : A * lprod S l = B * lprod S l) : A = B := by
  have := congrArg (fun M => M * lprod S l.reverse) h
  simp only [Matrix.mul_assoc, lprod_mul_lprod_reverse hl, Matrix.mul_one] at this
  exact this

end LProd

/-! ### The Hurwitz action on families -/

/-- One Hurwitz move: `(true, i)` is `σ_i`, `(false, i)` is `σ_i⁻¹`, identity if `i + 1 ≥ m`. -/
def hurwitz (S : Mat n) {m : ℕ} (g : Bool × ℕ) (β : Fin m → Vec n) : Fin m → Vec n :=
  fun a =>
    if h : g.2 + 1 < m then
      if a.val = g.2 then
        (if g.1 then reflMat S (β ⟨g.2, by omega⟩) *ᵥ β ⟨g.2 + 1, h⟩ else β ⟨g.2 + 1, h⟩)
      else if a.val = g.2 + 1 then
        (if g.1 then β ⟨g.2, by omega⟩ else reflMat S (β ⟨g.2 + 1, h⟩) *ᵥ β ⟨g.2, by omega⟩)
      else β a
    else β a

/-- A word in the braid generators acts letter by letter, first letter first. -/
def hurwitzWord (S : Mat n) {m : ℕ} (w : List (Bool × ℕ)) (β : Fin m → Vec n) : Fin m → Vec n :=
  w.foldl (fun β g => hurwitz S g β) β

/-- The Hurwitz move on lists. -/
def hurL (S : Mat n) : Bool × ℕ → List (Vec n) → List (Vec n)
  | (b, 0), x :: y :: l => if b then (reflMat S x *ᵥ y) :: x :: l else y :: (reflMat S y *ᵥ x) :: l
  | (b, i + 1), x :: l => x :: hurL S (b, i) l
  | _, l => l

/-- A braid word acting on lists. -/
def hwL (S : Mat n) (w : List (Bool × ℕ)) (l : List (Vec n)) : List (Vec n) :=
  w.foldl (fun l g => hurL S g l) l

section HurL

variable {S : Mat n}

@[simp] lemma hurL_zero_cons_cons (b : Bool) (x y : Vec n) (l : List (Vec n)) :
    hurL S (b, 0) (x :: y :: l) =
      if b then (reflMat S x *ᵥ y) :: x :: l else y :: (reflMat S y *ᵥ x) :: l := by
  simp [hurL]

@[simp] lemma hurL_succ_cons (b : Bool) (i : ℕ) (x : Vec n) (l : List (Vec n)) :
    hurL S (b, i + 1) (x :: l) = x :: hurL S (b, i) l := by
  simp [hurL]

@[simp] lemma hurL_nil (g : Bool × ℕ) : hurL S g [] = [] := by
  obtain ⟨b, i⟩ := g; cases i <;> simp [hurL]

@[simp] lemma hurL_zero_singleton (b : Bool) (x : Vec n) : hurL S (b, 0) [x] = [x] := by
  simp [hurL]

@[simp] lemma length_hurL : ∀ (g : Bool × ℕ) (l : List (Vec n)), (hurL S g l).length = l.length
  | (b, 0), x :: y :: l => by cases b <;> simp
  | (b, i + 1), x :: l => by simp [length_hurL (b, i) l]
  | (b, 0), [] => by simp
  | (b, 0), [_] => by simp
  | (b, _ + 1), [] => by simp

/-- `hurL` as two `List.set`s. -/
lemma hurL_eq_set : ∀ (b : Bool) (i : ℕ) (l : List (Vec n)),
    hurL S (b, i) l = if h : i + 1 < l.length then
      (l.set i (if b then reflMat S l[i] *ᵥ l[i + 1] else l[i + 1])).set (i + 1)
        (if b then l[i] else reflMat S l[i + 1] *ᵥ l[i])
    else l
  | b, 0, x :: y :: l => by cases b <;> simp
  | b, i + 1, x :: l => by
    rw [hurL_succ_cons, hurL_eq_set b i l]
    by_cases h : i + 1 < l.length
    · rw [dif_pos h, dif_pos (by simp; omega)]
      simp
    · rw [dif_neg h, dif_neg (by simp; omega)]
  | b, 0, [] => by simp
  | b, 0, [_] => by simp
  | b, _ + 1, [] => by simp

@[simp] lemma hwL_nil (l : List (Vec n)) : hwL S [] l = l := rfl

@[simp] lemma hwL_cons (g : Bool × ℕ) (w : List (Bool × ℕ)) (l : List (Vec n)) :
    hwL S (g :: w) l = hwL S w (hurL S g l) := rfl

lemma hwL_append (w w' : List (Bool × ℕ)) (l : List (Vec n)) :
    hwL S (w ++ w') l = hwL S w' (hwL S w l) := by
  simp [hwL, List.foldl_append]

@[simp] lemma hwL_singleton (g : Bool × ℕ) (l : List (Vec n)) : hwL S [g] l = hurL S g l := rfl

@[simp] lemma length_hwL (w : List (Bool × ℕ)) (l : List (Vec n)) :
    (hwL S w l).length = l.length := by
  induction w generalizing l with
  | nil => rfl
  | cons g w ih => simp [ih]

@[simp] lemma hurwitzWord_nil {m : ℕ} (β : Fin m → Vec n) : hurwitzWord S [] β = β := rfl

@[simp] lemma hurwitzWord_cons {m : ℕ} (g : Bool × ℕ) (w : List (Bool × ℕ)) (β : Fin m → Vec n) :
    hurwitzWord S (g :: w) β = hurwitzWord S w (hurwitz S g β) := rfl

lemma hurwitzWord_append {m : ℕ} (w w' : List (Bool × ℕ)) (β : Fin m → Vec n) :
    hurwitzWord S (w ++ w') β = hurwitzWord S w' (hurwitzWord S w β) := by
  simp [hurwitzWord, List.foldl_append]

/-- The Fin-indexed and the list action agree. -/
lemma ofFn_hurwitz {m : ℕ} (g : Bool × ℕ) (β : Fin m → Vec n) :
    List.ofFn (hurwitz S g β) = hurL S g (List.ofFn β) := by
  obtain ⟨b, i⟩ := g
  apply List.ext_getElem (by simp)
  intro a h1 h2
  simp only [List.getElem_ofFn, hurL_eq_set, List.length_ofFn]
  simp only [List.length_ofFn] at h1
  unfold hurwitz
  by_cases hi : i + 1 < m
  · simp only [dif_pos hi, List.getElem_set, List.getElem_ofFn]
    by_cases ha : a = i
    · subst ha; simp
    · by_cases ha' : a = i + 1
      · subst ha'; simp
      · simp [ha, ha', Ne.symm ha, Ne.symm ha']
  · simp [dif_neg hi]

lemma ofFn_hurwitzWord {m : ℕ} (w : List (Bool × ℕ)) (β : Fin m → Vec n) :
    List.ofFn (hurwitzWord S w β) = hwL S w (List.ofFn β) := by
  induction w generalizing β with
  | nil => rfl
  | cons g w ih =>
    simp only [hurwitzWord, List.foldl_cons] at ih ⊢
    rw [ih, ofFn_hurwitz]; rfl

/-- Shift a braid word by one strand. -/
def shiftW (w : List (Bool × ℕ)) : List (Bool × ℕ) := w.map fun g => (g.1, g.2 + 1)

lemma hwL_shiftW_cons (w : List (Bool × ℕ)) (x : Vec n) (l : List (Vec n)) :
    hwL S (shiftW w) (x :: l) = x :: hwL S w l := by
  induction w generalizing l with
  | nil => rfl
  | cons g w ih => simp [shiftW] at ih ⊢; rw [ih]

/-- A property closed under `(a, b) ↦ s_a b` is preserved by Hurwitz moves. -/
lemma forall_mem_hurL {P : Vec n → Prop} (hP : ∀ a b, P a → P b → P (reflMat S a *ᵥ b)) :
    ∀ (g : Bool × ℕ) (l : List (Vec n)), (∀ x ∈ l, P x) → ∀ x ∈ hurL S g l, P x
  | (b, 0), x :: y :: l, h => by
    have hx := h x (by simp); have hy := h y (by simp)
    cases b <;> simp only [hurL_zero_cons_cons, Bool.false_eq_true, if_false, if_true] <;>
      intro z hz <;> simp only [List.mem_cons] at hz
    · rcases hz with rfl | rfl | hz
      · exact hy
      · exact hP _ _ hy hx
      · exact h z (by simp [hz])
    · rcases hz with rfl | rfl | hz
      · exact hP _ _ hx hy
      · exact hx
      · exact h z (by simp [hz])
  | (b, i + 1), x :: l, h => by
    rw [hurL_succ_cons]
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h _ (by simp)
    · exact forall_mem_hurL hP (b, i) l (fun y hy => h y (by simp [hy])) z hz
  | (b, 0), [], _ => by simp
  | (b, 0), [_], h => by simpa using h
  | (b, _ + 1), [], _ => by simp

lemma forall_mem_hwL {P : Vec n → Prop} (hP : ∀ a b, P a → P b → P (reflMat S a *ᵥ b))
    (w : List (Bool × ℕ)) (l : List (Vec n)) (h : ∀ x ∈ l, P x) : ∀ x ∈ hwL S w l, P x := by
  induction w generalizing l with
  | nil => exact h
  | cons g w ih => exact ih _ (forall_mem_hurL hP g l h)

variable (hS : IsCartanLike S)
include hS

lemma norm2_hurL {g : Bool × ℕ} {l : List (Vec n)} (hl : Norm2 S l) : Norm2 S (hurL S g l) :=
  forall_mem_hurL (fun _ _ ha hb => bil_reflMat_self hS ha hb) g l hl

lemma norm2_hwL {w : List (Bool × ℕ)} {l : List (Vec n)} (hl : Norm2 S l) :
    Norm2 S (hwL S w l) :=
  forall_mem_hwL (fun _ _ ha hb => bil_reflMat_self hS ha hb) w l hl

/-- Hurwitz moves preserve the product of the reflections. -/
lemma lprod_hurL : ∀ (g : Bool × ℕ) {l : List (Vec n)}, Norm2 S l →
    lprod S (hurL S g l) = lprod S l
  | (b, 0), x :: y :: l, h => by
    have hx := h x (by simp); have hy := h y (by simp)
    cases b
    · simp only [hurL_zero_cons_cons, Bool.false_eq_true, if_false, lprod_cons]
      rw [reflMat_reflMat_mulVec hS hy, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, reflMat_mul_self hy, Matrix.one_mul, Matrix.mul_assoc]
    · simp only [hurL_zero_cons_cons, if_true, lprod_cons]
      rw [reflMat_reflMat_mulVec hS hx, Matrix.mul_assoc (reflMat S x * reflMat S y),
        ← Matrix.mul_assoc (reflMat S x) (reflMat S x), reflMat_mul_self hx, Matrix.one_mul,
        Matrix.mul_assoc]
  | (b, i + 1), x :: l, h => by
    rw [hurL_succ_cons, lprod_cons, lprod_cons, lprod_hurL (b, i) fun y hy => h y (by simp [hy])]
  | (b, 0), [], _ => by simp
  | (b, 0), [_], _ => by simp
  | (b, _ + 1), [], _ => by simp

lemma lprod_hwL (w : List (Bool × ℕ)) {l : List (Vec n)} (hl : Norm2 S l) :
    lprod S (hwL S w l) = lprod S l := by
  induction w generalizing l with
  | nil => rfl
  | cons g w ih => rw [hwL_cons, ih (norm2_hurL hS hl), lprod_hurL hS g hl]

omit hS in
/-- `(!b, i)` undoes `(b, i)` on lists of norm-`2` vectors. -/
lemma hurL_inv : ∀ (b : Bool) (i : ℕ) {l : List (Vec n)}, Norm2 S l →
    hurL S (!b, i) (hurL S (b, i) l) = l
  | b, 0, x :: y :: l, h => by
    have hx := h x (by simp); have hy := h y (by simp)
    cases b <;> simp [reflMat_reflMat_mulVec_self hx, reflMat_reflMat_mulVec_self hy]
  | b, i + 1, x :: l, h => by
    rw [hurL_succ_cons, hurL_succ_cons, hurL_inv b i fun y hy => h y (by simp [hy])]
  | b, 0, [], _ => by simp
  | b, 0, [_], _ => by simp
  | b, _ + 1, [], _ => by simp

/-- The inverse braid word. -/
def invW (w : List (Bool × ℕ)) : List (Bool × ℕ) := (w.map fun g => (!g.1, g.2)).reverse

omit hS in
@[simp] lemma invW_cons (g : Bool × ℕ) (w : List (Bool × ℕ)) :
    invW (g :: w) = invW w ++ [(!g.1, g.2)] := by simp [invW]

lemma hwL_invW (w : List (Bool × ℕ)) {l : List (Vec n)} (hl : Norm2 S l) :
    hwL S (invW w) (hwL S w l) = l := by
  induction w generalizing l with
  | nil => rfl
  | cons g w ih =>
    rw [invW_cons, hwL_append, hwL_singleton, hwL_cons, ih (norm2_hurL hS hl)]
    exact hurL_inv g.1 g.2 hl

omit hS

/-- `reflProd` is invariant under the Hurwitz action. -/
theorem reflProd_hurwitzWord (S : Mat n) (hS : IsCartanLike S) (w : List (Bool × ℕ))
    (β : Fin n → Vec n) (hβ : ∀ a, bil S (β a) (β a) = 2) :
    reflProd S (hurwitzWord S w β) = reflProd S β := by
  rw [reflProd_eq_lprod, reflProd_eq_lprod, ofFn_hurwitzWord, lprod_hwL hS]
  intro x hx
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
  exact hβ a

end HurL

/-! ### Equality up to signs -/

/-- Entrywise equality up to sign. -/
def SignEq (l l' : List (Vec n)) : Prop := List.Forall₂ (fun x y => y = x ∨ y = -x) l l'

section SignEq

variable {S : Mat n}

lemma SignEq.refl (l : List (Vec n)) : SignEq l l :=
  List.forall₂_same.2 fun _ _ => Or.inl rfl

lemma SignEq.symm {l l' : List (Vec n)} (h : SignEq l l') : SignEq l' l := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hx _ ih =>
    refine List.Forall₂.cons ?_ ih
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · right; simp

lemma SignEq.trans {l l' l'' : List (Vec n)} (h : SignEq l l') (h' : SignEq l' l'') :
    SignEq l l'' := by
  induction h generalizing l'' with
  | nil => cases h'; exact List.Forall₂.nil
  | cons hx _ ih =>
    cases h' with
    | cons hy hl =>
      refine List.Forall₂.cons ?_ (ih hl)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

lemma SignEq.length_eq {l l' : List (Vec n)} (h : SignEq l l') : l.length = l'.length :=
  List.Forall₂.length_eq h

lemma SignEq.append {l₁ l₁' l₂ l₂' : List (Vec n)} (h₁ : SignEq l₁ l₁') (h₂ : SignEq l₂ l₂') :
    SignEq (l₁ ++ l₂) (l₁' ++ l₂') :=
  List.rel_append h₁ h₂

lemma SignEq.cons_neg (x : Vec n) (l : List (Vec n)) : SignEq (x :: l) (-x :: l) :=
  List.Forall₂.cons (Or.inr rfl) (SignEq.refl l)

lemma SignEq.forall_mem {P : Vec n → Prop} (hP : ∀ x, P x → P (-x)) {l l' : List (Vec n)}
    (h : SignEq l l') (hl : ∀ x ∈ l, P x) : ∀ x ∈ l', P x := by
  induction h with
  | nil => simp
  | cons hx _ ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · rcases hx with rfl | rfl
      · exact hl _ (by simp)
      · exact hP _ (hl _ (by simp))
    · exact ih (fun y hy => hl y (by simp [hy])) z hz

lemma SignEq.lprod_eq {l l' : List (Vec n)} (h : SignEq l l') : lprod S l = lprod S l' := by
  induction h with
  | nil => rfl
  | cons hx _ ih => rcases hx with rfl | rfl <;> simp [ih, reflMat_neg]

lemma SignEq.hurL (g : Bool × ℕ) {l l' : List (Vec n)} (h : SignEq l l') :
    SignEq (hurL S g l) (hurL S g l') := by
  unfold SignEq at h ⊢
  induction h generalizing g with
  | nil => rw [hurL_nil]; exact List.Forall₂.nil
  | @cons x x' l l' hx hl ih =>
    obtain ⟨b, i⟩ := g
    cases i with
    | succ i => rw [hurL_succ_cons, hurL_succ_cons]; exact List.Forall₂.cons hx (ih (b, i))
    | zero =>
      cases hl with
      | nil =>
        rw [hurL_zero_singleton, hurL_zero_singleton]
        exact List.Forall₂.cons hx List.Forall₂.nil
      | @cons y y' l l' hy hl =>
        cases b
        · simp only [hurL_zero_cons_cons, Bool.false_eq_true, if_false]
          refine List.Forall₂.cons hy (List.Forall₂.cons ?_ hl)
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [reflMat_neg, mulVec_neg]
        · simp only [hurL_zero_cons_cons, if_true]
          refine List.Forall₂.cons ?_ (List.Forall₂.cons hx hl)
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [reflMat_neg, mulVec_neg]

lemma SignEq.hwL (w : List (Bool × ℕ)) {l l' : List (Vec n)} (h : SignEq l l') :
    SignEq (hwL S w l) (hwL S w l') := by
  induction w generalizing l l' with
  | nil => exact h
  | cons g w ih => exact ih (h.hurL g)

end SignEq

/-! ### The Hurwitz relation (moves and sign changes) -/

/-- `l'` is obtained from `l` by Hurwitz moves and sign changes of entries. -/
def HR (S : Mat n) (l l' : List (Vec n)) : Prop := ∃ w : List (Bool × ℕ), SignEq (hwL S w l) l'

section HRel

variable {S : Mat n}

lemma HR.refl (l : List (Vec n)) : HR S l l := ⟨[], SignEq.refl l⟩

lemma HR.of_signEq {l l' : List (Vec n)} (h : SignEq l l') : HR S l l' := ⟨[], h⟩

lemma HR.move (g : Bool × ℕ) (l : List (Vec n)) : HR S l (hurL S g l) := ⟨[g], SignEq.refl _⟩

lemma HR.trans {l l' l'' : List (Vec n)} (h : HR S l l') (h' : HR S l' l'') : HR S l l'' := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  exact ⟨w ++ w', by rw [hwL_append]; exact (hw.hwL w').trans hw'⟩

lemma HR.length_eq {l l' : List (Vec n)} (h : HR S l l') : l.length = l'.length := by
  obtain ⟨w, hw⟩ := h
  rw [← hw.length_eq, length_hwL]

lemma HR.cons (x : Vec n) {l l' : List (Vec n)} (h : HR S l l') : HR S (x :: l) (x :: l') := by
  obtain ⟨w, hw⟩ := h
  exact ⟨shiftW w, by rw [hwL_shiftW_cons]; exact List.Forall₂.cons (Or.inl rfl) hw⟩

lemma HR.append_left (A : List (Vec n)) {l l' : List (Vec n)} (h : HR S l l') :
    HR S (A ++ l) (A ++ l') := by
  induction A with
  | nil => exact h
  | cons x A ih => exact ih.cons x

lemma HR.forall_mem {P : Vec n → Prop} (hP : ∀ a b, P a → P b → P (reflMat S a *ᵥ b))
    (hN : ∀ x, P x → P (-x)) {l l' : List (Vec n)} (h : HR S l l') (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ l', P x := by
  obtain ⟨w, hw⟩ := h
  exact hw.forall_mem hN (forall_mem_hwL hP w l hl)

variable (hS : IsCartanLike S)
include hS

lemma HR.norm2 {l l' : List (Vec n)} (h : HR S l l') (hl : Norm2 S l) : Norm2 S l' :=
  h.forall_mem (fun _ _ ha hb => bil_reflMat_self hS ha hb)
    (fun x hx => by rw [bil_neg_left, bil_neg_right, neg_neg]; exact hx) hl

lemma HR.lprod_eq {l l' : List (Vec n)} (h : HR S l l') (hl : Norm2 S l) :
    lprod S l = lprod S l' := by
  obtain ⟨w, hw⟩ := h
  rw [← hw.lprod_eq, lprod_hwL hS w hl]

lemma HR.symm {l l' : List (Vec n)} (h : HR S l l') (hl : Norm2 S l) : HR S l' l := by
  obtain ⟨w, hw⟩ := h
  refine ⟨invW w, ?_⟩
  have := hw.hwL (S := S) (invW w)
  rw [hwL_invW hS w hl] at this
  exact this.symm

lemma HR.realRoot {l l' : List (Vec n)} (h : HR S l l') (hl : ∀ x ∈ l, IsRealRoot S x) :
    ∀ x ∈ l', IsRealRoot S x :=
  h.forall_mem (P := fun x => IsRealRoot S x) (fun _ _ ha hb => (ST.IsRealRoot.reflMat_isW hS ha).isRealRoot hb)
    (fun _ hx => hx.neg hS) hl

omit hS

/-- Bring the entry `x` to the front, past `τ`, with `σ⁻¹` moves:
`(τ, x, B) ∼ (x, s_x τ, B)`. -/
lemma HR.toFront (τ : List (Vec n)) (x : Vec n) (B : List (Vec n)) :
    HR S (τ ++ x :: B) (x :: (τ.map (reflMat S x *ᵥ ·) ++ B)) := by
  induction τ with
  | nil => exact HR.refl _
  | cons y τ ih =>
    refine (ih.cons y).trans ?_
    have := HR.move (S := S) (false, 0) (y :: x :: (τ.map (reflMat S x *ᵥ ·) ++ B))
    simpa using this

/-- Bring the entry `x` to the front, past `τ`, with `σ` moves, keeping `τ`:
`(τ, x, B) ∼ (s_τ x, τ, B)` where `s_τ = s_{τ_0} ⋯ s_{τ_{k-1}}`. -/
lemma HR.pullFront (τ : List (Vec n)) (x : Vec n) (B : List (Vec n)) :
    HR S (τ ++ x :: B) ((lprod S τ *ᵥ x) :: (τ ++ B)) := by
  induction τ with
  | nil => simpa using HR.refl (S := S) (x :: B)
  | cons y τ ih =>
    refine (ih.cons y).trans ?_
    have := HR.move (S := S) (true, 0) (y :: (lprod S τ *ᵥ x) :: (τ ++ B))
    simpa [mulVec_mulVec] using this

end HRel

end QuiverMutation.ST

import QuiverMutation.Skew.ST.ReflS

/-!
# The Hurwitz action on families of vectors, with coroot reflections (species port of `ST/HurwitzBasic`)

All reflections are `reflMatS d B` (reflections with coroots for `IsSymz d B`); the invariant `RRt d B l`
(all entries are real roots of `cartan B`) replaces the norm-`2` condition of the quiver version.


The braid group acts on families `β = (β_0, …, β_{m-1})` of vectors by the Hurwitz moves
(BLUEPRINT §5, M8):
* `σ_i` (`g = (true, i)`): `(…, β_i, β_{i+1}, …) ↦ (…, s_{β_i} β_{i+1}, β_i, …)`;
* `σ_i⁻¹` (`g = (false, i)`): `(…, β_i, β_{i+1}, …) ↦ (…, β_{i+1}, s_{β_{i+1}} β_i, …)`;
* the identity if `i + 1 ≥ m`.

Both moves preserve the product `s_{β_0} ⋯ s_{β_{m-1}}` (multiplied left to right, as in
`reflProd`), because `s_{s_x y} = s_x s_y s_x` and `s_x² = 1` for `(x, x) = 2`.

This file defines `hurwitz` and `hurwitzWord` on `Fin m → Vec n`, the same action `hurL`/`hwL` on
lists, and the relation `HR d B l l'` ("`l'` is obtained from `l` by Hurwitz moves, up to the signs
of the entries"), with the move sequences used in Igusa–Schiffler's proof (`HR.toFront`,
`HR.pullFront`).
-/

namespace QuiverMutation.Skew

open Matrix QuiverMutation.SignCohSym

variable {n : ℕ}



/-! ### Products of reflections in lists of vectors -/

/-- `s_{l_0} s_{l_1} ⋯ s_{l_{m-1}}`. -/
def lprod (d : Fin n → ℤ) (B : Mat n) (l : List (Vec n)) : Mat n := (l.map (reflMatS d B)).prod

section LProd

variable {d : Fin n → ℤ} {B : Mat n}

@[simp] lemma lprod_nil : lprod d B [] = 1 := rfl

@[simp] lemma lprod_cons (x : Vec n) (l : List (Vec n)) :
    lprod d B (x :: l) = reflMatS d B x * lprod d B l := by simp [lprod]

lemma lprod_append (l l' : List (Vec n)) : lprod d B (l ++ l') = lprod d B l * lprod d B l' := by
  simp [lprod]

lemma reflProd_eq_lprod (d : Fin n → ℤ) (B : Mat n) (r : Fin n → Vec n) :
    reflProdS d B r = lprod d B (List.ofFn r) := by
  simp [reflProdS, lprod, List.ofFn_eq_map, List.map_map, Function.comp_def]

/-- All entries are real roots. -/
def RRt (d : Fin n → ℤ) (B : Mat n) (l : List (Vec n)) : Prop := ∀ x ∈ l, IsRealRoot (cartan B) x

lemma lprod_mul_lprod_reverse (hSy : IsSymz d B) {l : List (Vec n)} (hl : RRt d B l) :
    lprod d B l * lprod d B l.reverse = 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : IsRealRoot (cartan B) x := hl x (by simp)
    have ih' := ih fun y hy => hl y (by simp [hy])
    rw [List.reverse_cons, lprod_append, lprod_cons, lprod_cons, lprod_nil, Matrix.mul_one,
      Matrix.mul_assoc, ← Matrix.mul_assoc (lprod d B l), ih', Matrix.one_mul, reflMatS_mul_self hSy hx]

lemma lprod_reverse_mul_lprod (hSy : IsSymz d B) {l : List (Vec n)} (hl : RRt d B l) :
    lprod d B l.reverse * lprod d B l = 1 := by
  have := lprod_mul_lprod_reverse hSy (l := l.reverse) (fun x hx => hl x (by simpa using hx))
  rwa [List.reverse_reverse] at this

lemma lprod_cancel_left (hSy : IsSymz d B) {l : List (Vec n)} (hl : RRt d B l) {M N : Mat n}
    (h : lprod d B l * M = lprod d B l * N) : M = N := by
  have := congrArg (fun M => lprod d B l.reverse * M) h
  simp only [← Matrix.mul_assoc, lprod_reverse_mul_lprod hSy hl, Matrix.one_mul] at this
  exact this

lemma lprod_cancel_right (hSy : IsSymz d B) {l : List (Vec n)} (hl : RRt d B l) {M N : Mat n}
    (h : M * lprod d B l = N * lprod d B l) : M = N := by
  have := congrArg (fun M => M * lprod d B l.reverse) h
  simp only [Matrix.mul_assoc, lprod_mul_lprod_reverse hSy hl, Matrix.mul_one] at this
  exact this

end LProd

/-! ### The Hurwitz action on families -/

/-- One Hurwitz move: `(true, i)` is `σ_i`, `(false, i)` is `σ_i⁻¹`, identity if `i + 1 ≥ m`. -/
def hurwitz (d : Fin n → ℤ) (B : Mat n) {m : ℕ} (g : Bool × ℕ) (β : Fin m → Vec n) : Fin m → Vec n :=
  fun a =>
    if h : g.2 + 1 < m then
      if a.val = g.2 then
        (if g.1 then reflMatS d B (β ⟨g.2, by omega⟩) *ᵥ β ⟨g.2 + 1, h⟩ else β ⟨g.2 + 1, h⟩)
      else if a.val = g.2 + 1 then
        (if g.1 then β ⟨g.2, by omega⟩ else reflMatS d B (β ⟨g.2 + 1, h⟩) *ᵥ β ⟨g.2, by omega⟩)
      else β a
    else β a

/-- A word in the braid generators acts letter by letter, first letter first. -/
def hurwitzWord (d : Fin n → ℤ) (B : Mat n) {m : ℕ} (w : List (Bool × ℕ)) (β : Fin m → Vec n) : Fin m → Vec n :=
  w.foldl (fun β g => hurwitz d B g β) β

/-- The Hurwitz move on lists. -/
def hurL (d : Fin n → ℤ) (B : Mat n) : Bool × ℕ → List (Vec n) → List (Vec n)
  | (b, 0), x :: y :: l => if b then (reflMatS d B x *ᵥ y) :: x :: l else y :: (reflMatS d B y *ᵥ x) :: l
  | (b, i + 1), x :: l => x :: hurL d B (b, i) l
  | _, l => l

/-- A braid word acting on lists. -/
def hwL (d : Fin n → ℤ) (B : Mat n) (w : List (Bool × ℕ)) (l : List (Vec n)) : List (Vec n) :=
  w.foldl (fun l g => hurL d B g l) l

section HurL

variable {d : Fin n → ℤ} {B : Mat n}

@[simp] lemma hurL_zero_cons_cons (b : Bool) (x y : Vec n) (l : List (Vec n)) :
    hurL d B (b, 0) (x :: y :: l) =
      if b then (reflMatS d B x *ᵥ y) :: x :: l else y :: (reflMatS d B y *ᵥ x) :: l := by
  simp [hurL]

@[simp] lemma hurL_succ_cons (b : Bool) (i : ℕ) (x : Vec n) (l : List (Vec n)) :
    hurL d B (b, i + 1) (x :: l) = x :: hurL d B (b, i) l := by
  simp [hurL]

@[simp] lemma hurL_nil (g : Bool × ℕ) : hurL d B g [] = [] := by
  obtain ⟨b, i⟩ := g; cases i <;> simp [hurL]

@[simp] lemma hurL_zero_singleton (b : Bool) (x : Vec n) : hurL d B (b, 0) [x] = [x] := by
  simp [hurL]

@[simp] lemma length_hurL : ∀ (g : Bool × ℕ) (l : List (Vec n)), (hurL d B g l).length = l.length
  | (b, 0), x :: y :: l => by cases b <;> simp
  | (b, i + 1), x :: l => by simp [length_hurL (b, i) l]
  | (b, 0), [] => by simp
  | (b, 0), [_] => by simp
  | (b, _ + 1), [] => by simp

/-- `hurL` as two `List.set`s. -/
lemma hurL_eq_set : ∀ (b : Bool) (i : ℕ) (l : List (Vec n)),
    hurL d B (b, i) l = if h : i + 1 < l.length then
      (l.set i (if b then reflMatS d B l[i] *ᵥ l[i + 1] else l[i + 1])).set (i + 1)
        (if b then l[i] else reflMatS d B l[i + 1] *ᵥ l[i])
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

@[simp] lemma hwL_nil (l : List (Vec n)) : hwL d B [] l = l := rfl

@[simp] lemma hwL_cons (g : Bool × ℕ) (w : List (Bool × ℕ)) (l : List (Vec n)) :
    hwL d B (g :: w) l = hwL d B w (hurL d B g l) := rfl

lemma hwL_append (w w' : List (Bool × ℕ)) (l : List (Vec n)) :
    hwL d B (w ++ w') l = hwL d B w' (hwL d B w l) := by
  simp [hwL, List.foldl_append]

@[simp] lemma hwL_singleton (g : Bool × ℕ) (l : List (Vec n)) : hwL d B [g] l = hurL d B g l := rfl

@[simp] lemma length_hwL (w : List (Bool × ℕ)) (l : List (Vec n)) :
    (hwL d B w l).length = l.length := by
  induction w generalizing l with
  | nil => rfl
  | cons g w ih => simp [ih]

@[simp] lemma hurwitzWord_nil {m : ℕ} (β : Fin m → Vec n) : hurwitzWord d B [] β = β := rfl

@[simp] lemma hurwitzWord_cons {m : ℕ} (g : Bool × ℕ) (w : List (Bool × ℕ)) (β : Fin m → Vec n) :
    hurwitzWord d B (g :: w) β = hurwitzWord d B w (hurwitz d B g β) := rfl

lemma hurwitzWord_append {m : ℕ} (w w' : List (Bool × ℕ)) (β : Fin m → Vec n) :
    hurwitzWord d B (w ++ w') β = hurwitzWord d B w' (hurwitzWord d B w β) := by
  simp [hurwitzWord, List.foldl_append]

/-- The Fin-indexed and the list action agree. -/
lemma ofFn_hurwitz {m : ℕ} (g : Bool × ℕ) (β : Fin m → Vec n) :
    List.ofFn (hurwitz d B g β) = hurL d B g (List.ofFn β) := by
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
    List.ofFn (hurwitzWord d B w β) = hwL d B w (List.ofFn β) := by
  induction w generalizing β with
  | nil => rfl
  | cons g w ih =>
    simp only [hurwitzWord, List.foldl_cons] at ih ⊢
    rw [ih, ofFn_hurwitz]; rfl

/-- Shift a braid word by one strand. -/
def shiftW (w : List (Bool × ℕ)) : List (Bool × ℕ) := w.map fun g => (g.1, g.2 + 1)

lemma hwL_shiftW_cons (w : List (Bool × ℕ)) (x : Vec n) (l : List (Vec n)) :
    hwL d B (shiftW w) (x :: l) = x :: hwL d B w l := by
  induction w generalizing l with
  | nil => rfl
  | cons g w ih => simp [shiftW] at ih ⊢; rw [ih]

/-- A property closed under `(a, b) ↦ s_a b` is preserved by Hurwitz moves. -/
lemma forall_mem_hurL {P : Vec n → Prop} (hP : ∀ a b, P a → P b → P (reflMatS d B a *ᵥ b)) :
    ∀ (g : Bool × ℕ) (l : List (Vec n)), (∀ x ∈ l, P x) → ∀ x ∈ hurL d B g l, P x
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

lemma forall_mem_hwL {P : Vec n → Prop} (hP : ∀ a b, P a → P b → P (reflMatS d B a *ᵥ b))
    (w : List (Bool × ℕ)) (l : List (Vec n)) (h : ∀ x ∈ l, P x) : ∀ x ∈ hwL d B w l, P x := by
  induction w generalizing l with
  | nil => exact h
  | cons g w ih => exact ih _ (forall_mem_hurL hP g l h)

variable (hSy : IsSymz d B)
include hSy

lemma norm2_hurL {g : Bool × ℕ} {l : List (Vec n)} (hl : RRt d B l) : RRt d B (hurL d B g l) :=
  forall_mem_hurL (fun _ _ ha hb => realRoot_reflMatS hSy ha hb) g l hl

lemma norm2_hwL {w : List (Bool × ℕ)} {l : List (Vec n)} (hl : RRt d B l) :
    RRt d B (hwL d B w l) :=
  forall_mem_hwL (fun _ _ ha hb => realRoot_reflMatS hSy ha hb) w l hl

/-- Hurwitz moves preserve the product of the reflections. -/
lemma lprod_hurL : ∀ (g : Bool × ℕ) {l : List (Vec n)}, RRt d B l →
    lprod d B (hurL d B g l) = lprod d B l
  | (b, 0), x :: y :: l, h => by
    have hx := h x (by simp); have hy := h y (by simp)
    cases b
    · simp only [hurL_zero_cons_cons, Bool.false_eq_true, if_false, lprod_cons]
      rw [reflMatS_conj hSy hy hx, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, reflMatS_mul_self hSy hy, Matrix.one_mul, Matrix.mul_assoc]
    · simp only [hurL_zero_cons_cons, if_true, lprod_cons]
      rw [reflMatS_conj hSy hx hy, Matrix.mul_assoc (reflMatS d B x * reflMatS d B y),
        ← Matrix.mul_assoc (reflMatS d B x) (reflMatS d B x), reflMatS_mul_self hSy hx, Matrix.one_mul,
        Matrix.mul_assoc]
  | (b, i + 1), x :: l, h => by
    rw [hurL_succ_cons, lprod_cons, lprod_cons, lprod_hurL (b, i) fun y hy => h y (by simp [hy])]
  | (b, 0), [], _ => by simp
  | (b, 0), [_], _ => by simp
  | (b, _ + 1), [], _ => by simp

lemma lprod_hwL (w : List (Bool × ℕ)) {l : List (Vec n)} (hl : RRt d B l) :
    lprod d B (hwL d B w l) = lprod d B l := by
  induction w generalizing l with
  | nil => rfl
  | cons g w ih => rw [hwL_cons, ih (norm2_hurL hSy hl), lprod_hurL hSy g hl]

/-- `(!b, i)` undoes `(b, i)` on lists of real roots. -/
lemma hurL_inv : ∀ (b : Bool) (i : ℕ) {l : List (Vec n)}, RRt d B l →
    hurL d B (!b, i) (hurL d B (b, i) l) = l
  | b, 0, x :: y :: l, h => by
    have hx := h x (by simp); have hy := h y (by simp)
    cases b <;> simp [reflMatS_reflMatS_mulVec_self hSy hx, reflMatS_reflMatS_mulVec_self hSy hy]
  | b, i + 1, x :: l, h => by
    rw [hurL_succ_cons, hurL_succ_cons, hurL_inv b i fun y hy => h y (by simp [hy])]
  | b, 0, [], _ => by simp
  | b, 0, [_], _ => by simp
  | b, _ + 1, [], _ => by simp

/-- The inverse braid word. -/
def invW (w : List (Bool × ℕ)) : List (Bool × ℕ) := (w.map fun g => (!g.1, g.2)).reverse

omit hSy in
@[simp] lemma invW_cons (g : Bool × ℕ) (w : List (Bool × ℕ)) :
    invW (g :: w) = invW w ++ [(!g.1, g.2)] := by simp [invW]

lemma hwL_invW (w : List (Bool × ℕ)) {l : List (Vec n)} (hl : RRt d B l) :
    hwL d B (invW w) (hwL d B w l) = l := by
  induction w generalizing l with
  | nil => rfl
  | cons g w ih =>
    rw [invW_cons, hwL_append, hwL_singleton, hwL_cons, ih (norm2_hurL hSy hl)]
    exact hurL_inv hSy g.1 g.2 hl

omit hSy

/-- `reflProd` is invariant under the Hurwitz action. -/
theorem reflProd_hurwitzWord (d : Fin n → ℤ) (B : Mat n) (hSy : IsSymz d B) (w : List (Bool × ℕ))
    (β : Fin n → Vec n) (hβ : ∀ a, IsRealRoot (cartan B) (β a)) :
    reflProdS d B (hurwitzWord d B w β) = reflProdS d B β := by
  rw [reflProd_eq_lprod, reflProd_eq_lprod, ofFn_hurwitzWord, lprod_hwL hSy]
  intro x hx
  obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
  exact hβ a

end HurL

/-! ### Equality up to signs -/

/-- Entrywise equality up to sign. -/
def SignEq (l l' : List (Vec n)) : Prop := List.Forall₂ (fun x y => y = x ∨ y = -x) l l'

section SignEq

variable {d : Fin n → ℤ} {B : Mat n}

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

lemma SignEq.lprod_eq (hSy : IsSymz d B) {l l' : List (Vec n)} (hl : RRt d B l) (h : SignEq l l') :
    lprod d B l = lprod d B l' := by
  induction h with
  | nil => rfl
  | @cons a a' la la' hx _ ih =>
    have hxr : IsRealRoot (cartan B) a := hl a (by simp)
    rw [lprod_cons, lprod_cons, ih fun y hy => hl y (by simp [hy])]
    rcases hx with hxx | hxx
    · rw [hxx]
    · rw [hxx, reflMatS_neg hSy hxr]

lemma SignEq.hurL (hSy : IsSymz d B) (g : Bool × ℕ) {l l' : List (Vec n)} (hl : RRt d B l)
    (h : SignEq l l') : SignEq (hurL d B g l) (hurL d B g l') := by
  unfold SignEq at h ⊢
  induction h generalizing g with
  | nil => rw [hurL_nil]; exact List.Forall₂.nil
  | @cons x x' l l' hx hl' ih =>
    have hxr : IsRealRoot (cartan B) x := hl x (by simp)
    obtain ⟨b, i⟩ := g
    cases i with
    | succ i =>
      rw [hurL_succ_cons, hurL_succ_cons]
      exact List.Forall₂.cons hx (ih (b, i) (fun y hy => hl y (by simp [hy])))
    | zero =>
      cases hl' with
      | nil =>
        rw [hurL_zero_singleton, hurL_zero_singleton]
        exact List.Forall₂.cons hx List.Forall₂.nil
      | @cons y y' l l' hy hl'' =>
        have hyr : IsRealRoot (cartan B) y := hl y (by simp)
        cases b
        · simp only [hurL_zero_cons_cons, Bool.false_eq_true, if_false]
          refine List.Forall₂.cons hy (List.Forall₂.cons ?_ hl'')
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [reflMatS_neg hSy hyr, mulVec_neg]
        · simp only [hurL_zero_cons_cons, if_true]
          refine List.Forall₂.cons ?_ (List.Forall₂.cons hx hl'')
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            simp [reflMatS_neg hSy hxr, mulVec_neg]

lemma SignEq.hwL (hSy : IsSymz d B) (w : List (Bool × ℕ)) {l l' : List (Vec n)} (hl : RRt d B l)
    (h : SignEq l l') : SignEq (hwL d B w l) (hwL d B w l') := by
  induction w generalizing l l' with
  | nil => exact h
  | cons g w ih =>
    exact ih (forall_mem_hurL (fun _ _ ha hb => realRoot_reflMatS hSy ha hb) g l hl) (h.hurL hSy g hl)

end SignEq

/-! ### The Hurwitz relation (moves and sign changes) -/

/-- `l'` is obtained from the list of real roots `l` by Hurwitz moves and sign changes of entries. -/
def HR (d : Fin n → ℤ) (B : Mat n) (l l' : List (Vec n)) : Prop :=
  RRt d B l ∧ ∃ w : List (Bool × ℕ), SignEq (hwL d B w l) l'

section HRel

variable {d : Fin n → ℤ} {B : Mat n} (hSy : IsSymz d B)
include hSy

omit hSy in
lemma HR.rrt_left {l l' : List (Vec n)} (h : HR d B l l') : RRt d B l := h.1

lemma HR.rrt {l l' : List (Vec n)} (h : HR d B l l') : RRt d B l' := by
  obtain ⟨hl, w, hw⟩ := h
  exact hw.forall_mem (fun _ hx => realRoot_neg hSy hx)
    (forall_mem_hwL (fun _ _ ha hb => realRoot_reflMatS hSy ha hb) w l hl)

omit hSy in
lemma HR.refl {l : List (Vec n)} (hl : RRt d B l) : HR d B l l := ⟨hl, [], SignEq.refl l⟩

omit hSy in
lemma HR.of_signEq {l l' : List (Vec n)} (hl : RRt d B l) (h : SignEq l l') : HR d B l l' := ⟨hl, [], h⟩

omit hSy in
lemma HR.move (g : Bool × ℕ) {l : List (Vec n)} (hl : RRt d B l) : HR d B l (hurL d B g l) :=
  ⟨hl, [g], SignEq.refl _⟩

lemma HR.trans {l l' l'' : List (Vec n)} (h : HR d B l l') (h' : HR d B l' l'') : HR d B l l'' := by
  obtain ⟨hl, w, hw⟩ := h
  obtain ⟨-, w', hw'⟩ := h'
  have hl1 : RRt d B (hwL d B w l) := forall_mem_hwL (fun _ _ ha hb => realRoot_reflMatS hSy ha hb) w l hl
  exact ⟨hl, w ++ w', by rw [hwL_append]; exact (hw.hwL hSy w' hl1).trans hw'⟩

omit hSy in
lemma HR.length_eq {l l' : List (Vec n)} (h : HR d B l l') : l.length = l'.length := by
  obtain ⟨-, w, hw⟩ := h
  rw [← hw.length_eq, length_hwL]

omit hSy in
lemma HR.cons {x : Vec n} (hx : IsRealRoot (cartan B) x) {l l' : List (Vec n)} (h : HR d B l l') :
    HR d B (x :: l) (x :: l') := by
  obtain ⟨hl, w, hw⟩ := h
  refine ⟨fun y hy => ?_, shiftW w, by rw [hwL_shiftW_cons]; exact List.Forall₂.cons (Or.inl rfl) hw⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact hx
  · exact hl y hy

omit hSy in
lemma HR.append_left {A : List (Vec n)} (hA : RRt d B A) {l l' : List (Vec n)} (h : HR d B l l') :
    HR d B (A ++ l) (A ++ l') := by
  induction A with
  | nil => exact h
  | cons x A ih => exact (ih fun y hy => hA y (by simp [hy])).cons (hA x (by simp))

omit hSy in
lemma HR.forall_mem {P : Vec n → Prop} (hP : ∀ a b, P a → P b → P (reflMatS d B a *ᵥ b))
    (hN : ∀ x, P x → P (-x)) {l l' : List (Vec n)} (h : HR d B l l') (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ l', P x := by
  obtain ⟨-, w, hw⟩ := h
  exact hw.forall_mem hN (forall_mem_hwL hP w l hl)

lemma HR.lprod_eq {l l' : List (Vec n)} (h : HR d B l l') : lprod d B l = lprod d B l' := by
  obtain ⟨hl, w, hw⟩ := h
  have hl1 : RRt d B (hwL d B w l) := forall_mem_hwL (fun _ _ ha hb => realRoot_reflMatS hSy ha hb) w l hl
  rw [← hw.lprod_eq hSy hl1, lprod_hwL hSy w hl]

lemma HR.symm {l l' : List (Vec n)} (h : HR d B l l') : HR d B l' l := by
  have hl' := h.rrt hSy
  obtain ⟨hl, w, hw⟩ := h
  have hl1 : RRt d B (hwL d B w l) := forall_mem_hwL (fun _ _ ha hb => realRoot_reflMatS hSy ha hb) w l hl
  refine ⟨hl', invW w, ?_⟩
  have := hw.hwL hSy (invW w) hl1
  rw [hwL_invW hSy w hl] at this
  exact this.symm

lemma HR.realRoot {l l' : List (Vec n)} (h : HR d B l l') : ∀ x ∈ l', IsRealRoot (cartan B) x :=
  h.rrt hSy

/-- Bring the entry `x` to the front, past `τ`, with `σ⁻¹` moves:
`(τ, x, C) ∼ (x, s_x τ, C)`. -/
lemma HR.toFront (τ : List (Vec n)) (x : Vec n) (C : List (Vec n)) (hl : RRt d B (τ ++ x :: C)) :
    HR d B (τ ++ x :: C) (x :: (τ.map (reflMatS d B x *ᵥ ·) ++ C)) := by
  induction τ with
  | nil => exact HR.refl hl
  | cons y τ ih =>
    have hy : IsRealRoot (cartan B) y := hl y (by simp)
    have ih' := ih fun z hz => hl z (by simp [hz])
    refine (ih'.cons hy).trans hSy ?_
    have hl2 : RRt d B (y :: x :: (τ.map (reflMatS d B x *ᵥ ·) ++ C)) := (ih'.cons hy).rrt hSy
    have := HR.move (false, 0) hl2
    simpa using this

/-- Bring the entry `x` to the front, past `τ`, with `σ` moves, keeping `τ`:
`(τ, x, C) ∼ (s_τ x, τ, C)` where `s_τ = s_{τ_0} ⋯ s_{τ_{k-1}}`. -/
lemma HR.pullFront (τ : List (Vec n)) (x : Vec n) (C : List (Vec n)) (hl : RRt d B (τ ++ x :: C)) :
    HR d B (τ ++ x :: C) ((lprod d B τ *ᵥ x) :: (τ ++ C)) := by
  induction τ with
  | nil => simpa using HR.refl (d := d) (B := B) (l := x :: C) (by simpa using hl)
  | cons y τ ih =>
    have hy : IsRealRoot (cartan B) y := hl y (by simp)
    have ih' := ih fun z hz => hl z (by simp [hz])
    refine (ih'.cons hy).trans hSy ?_
    have hl2 : RRt d B (y :: (lprod d B τ *ᵥ x) :: (τ ++ C)) := (ih'.cons hy).rrt hSy
    have := HR.move (true, 0) hl2
    simpa [mulVec_mulVec] using this

end HRel

end QuiverMutation.Skew

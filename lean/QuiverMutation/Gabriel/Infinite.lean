import QuiverMutation.Gabriel.Defect

/-!
# Extension by zero and the Jordan families (GAB, part 2)

* `extZero`: a representation of a full subquiver `B0.submatrix f f` (`f` injective) extended by zero to
  `B0`. It preserves indecomposability and dimension vectors (`extZero_isIndec`, `extZero_dimv`), so
  `HasIndecSeq` passes from full subquivers to the quiver (`HasIndecSeq.of_submatrix`).
* `jordanRep C d N`: on a quiver `C`, the representation with `kᴺ` at every vertex, the nilpotent shift `J` on
  the designated arrow `d` and the identity on all other arrows. If the other arrows connect `C`, it is
  indecomposable (`jordanRep_isIndec`): an idempotent endomorphism is a single idempotent commuting with `J`,
  hence `0` or `1` (`idem_of_comm_shift`, because `ker J` is a line). This gives infinitely many
  indecomposables for loops, multiple edges and cycles of any orientation, over any field
  (`hasIndecSeq_jordan`).
-/

namespace QuiverMutation.Gabriel

open Module ST Matrix

variable {n : ℕ} {k : Type} [Field k]

/-! ### Extension by zero -/

section ExtZero

variable {m : ℕ} {B0 : Mat n} {f : Fin m → Fin n} (hf : Function.Injective f)

/-- The support condition: only coordinates `a` with `f a = j`. -/
def extSub (V : Rep k (B0.submatrix f f)) (j : Fin n) : Submodule k ((a : Fin m) → V.V a) where
  carrier := {x | ∀ a, f a ≠ j → x a = 0}
  add_mem' hx hy a ha := by simp [hx a ha, hy a ha]
  zero_mem' _ _ := rfl
  smul_mem' c x hx a ha := by simp [hx a ha]

lemma castExt {i j : Fin n} {a b : Fin m} (ha : f a = i) (hb : f b = j) :
    (B0 i j).toNat = ((B0.submatrix f f) a b).toNat := by
  subst ha hb; rfl

/-- The ambient arrow maps of the extension by zero. -/
def extAmb (V : Rep k (B0.submatrix f f)) (i j : Fin n) (c : Fin (B0 i j).toNat) :
    ((a : Fin m) → V.V a) →ₗ[k] ((a : Fin m) → V.V a) :=
  LinearMap.pi fun b => if hb : f b = j then
    ∑ a, (if ha : f a = i then V.arr a b (Fin.cast (castExt ha hb) c) ∘ₗ LinearMap.proj a else 0)
    else 0

lemma extAmb_mem (V : Rep k (B0.submatrix f f)) (i j : Fin n) (c : Fin (B0 i j).toNat)
    (x : (a : Fin m) → V.V a) : extAmb V i j c x ∈ extSub V j := fun b hb => by
  simp [extAmb, hb]

/-- **Extension by zero** of a representation of the full subquiver on `f`. -/
abbrev extZero (V : Rep k (B0.submatrix f f)) : Rep k B0 where
  V j := extSub V j
  arr i j c := (extAmb V i j c).restrict fun x _ => extAmb_mem V i j c x

variable (V : Rep k (B0.submatrix f f))

/-- `V_a → (ext V)_{f a}`. -/
def extIn (a : Fin m) : V.V a →ₗ[k] (extZero V).V (f a) :=
  LinearMap.codRestrict _ (LinearMap.single k (fun a => V.V a) a) fun x b hb => by
    have : b ≠ a := fun h => hb (h ▸ rfl)
    simp [Pi.single_eq_of_ne this]

/-- `(ext V)_{f a} → V_a`. -/
def extOut (a : Fin m) : (extZero V).V (f a) →ₗ[k] V.V a :=
  LinearMap.proj (φ := fun a => V.V a) a ∘ₗ (extSub V (f a)).subtype

@[simp] lemma extOut_extIn (a : Fin m) (x : V.V a) : extOut V a (extIn V a x) = x := by
  simp [extOut, extIn]

include hf in
lemma extIn_extOut (a : Fin m) (y : (extZero V).V (f a)) : extIn V a (extOut V a y) = y := by
  apply Subtype.ext
  funext b
  by_cases hb : b = a
  · subst hb; simp [extIn, extOut]
  · have : f b ≠ f a := fun h => hb (hf h)
    simp only [extIn, extOut, LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, LinearMap.coe_single]
    rw [Pi.single_eq_of_ne hb, y.2 b this]

lemma extZero_zero {j : Fin n} (hj : ∀ a, f a ≠ j) (y : (extZero V).V j) : y = 0 :=
  Subtype.ext (funext fun a => y.2 a (hj a))

include hf in
lemma extZero_arr_extIn (a b : Fin m) (c : Fin ((B0.submatrix f f) a b).toNat) (x : V.V a) :
    (extZero V).arr (f a) (f b) c (extIn V a x) = extIn V b (V.arr a b c x) := by
  apply Subtype.ext
  funext b'
  change extAmb V (f a) (f b) c (Pi.single a x) b' = Pi.single b (V.arr a b c x) b'
  simp only [extAmb, LinearMap.pi_apply]
  by_cases hb' : b' = b
  · subst hb'
    rw [dif_pos rfl, Pi.single_eq_same, LinearMap.sum_apply, Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      by_cases h : f a' = f a
      · exact absurd (hf h) ha'
      · simp [h]
    · intro h; exact absurd (Finset.mem_univ a) h
  · have : f b' ≠ f b := fun h => hb' (hf h)
    rw [dif_neg this, Pi.single_eq_of_ne hb']
    rfl

include hf in
lemma extZero_dimv (a : Fin m) : (extZero V).dimv (f a) = V.dimv a := by
  have e : V.V a ≃ₗ[k] (extZero V).V (f a) :=
    { toFun := extIn V a
      invFun := extOut V a
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := extOut_extIn V a
      right_inv := extIn_extOut hf V a }
  simp only [Rep.dimv, e.finrank_eq]

lemma extZero_dimv_out {j : Fin n} (hj : ∀ a, f a ≠ j) : (extZero V).dimv j = 0 := by
  have : Subsingleton ((extZero V).V j) := ⟨fun x y => (extZero_zero V hj x).trans (extZero_zero V hj y).symm⟩
  simp [Rep.dimv]

include hf in
/-- **Extension by zero preserves indecomposability.** -/
theorem extZero_isIndec {V : Rep k (B0.submatrix f f)} (hV : IsIndec V) : IsIndec (extZero V) := by
  refine isIndec_of_idem (fun h0 => hV.1 ?_) fun e he => ?_
  · funext a
    have := congrFun h0 (f a)
    rw [extZero_dimv hf V a] at this
    exact this
  · let e' : HomSp V V := HomSp.mk' (fun a => extOut V a ∘ₗ e.1 (f a) ∘ₗ extIn V a) fun a b c x => by
      simp only [LinearMap.comp_apply]
      rw [← extZero_arr_extIn hf V a b c x, ← HomSp.comm e]
      generalize e.1 (f a) (extIn V a x) = y
      rw [← extIn_extOut hf V a y, extZero_arr_extIn hf V a b c, extOut_extIn, extOut_extIn]
    have he' : HomSp.comp e' e' = e' := HomSp.ext' fun a x => by
      simp only [e', HomSp.comp_apply, LinearMap.comp_apply, HomSp.mk'_apply, extIn_extOut hf V a]
      rw [idem_apply e he]
    have key : ∀ a y, e.1 (f a) y = extIn V a (e'.1 a (extOut V a y)) := fun a y => by
      simp only [e', HomSp.mk'_apply, LinearMap.comp_apply, extIn_extOut hf V a]
    rcases hV.idem e' he' with h' | h'
    · left
      refine HomSp.ext' fun j y => ?_
      by_cases hj : ∃ a, f a = j
      · obtain ⟨a, rfl⟩ := hj
        rw [key, h', HomSp.zero_apply, map_zero]; rfl
      · push Not at hj
        exact extZero_zero V hj _
    · right
      refine HomSp.ext' fun j y => ?_
      by_cases hj : ∃ a, f a = j
      · obtain ⟨a, rfl⟩ := hj
        rw [key, h', HomSp.id_apply, LinearMap.id_apply, extIn_extOut hf V a]; rfl
      · push Not at hj
        exact (extZero_zero V hj _).trans (extZero_zero V hj _).symm

include hf in
/-- Infinitely many indecomposables of a full subquiver give infinitely many of the quiver. -/
theorem HasIndecSeq.of_submatrix (hs : HasIndecSeq k (B0.submatrix f f)) : HasIndecSeq k B0 := by
  obtain ⟨W, hW, hd⟩ := hs
  refine ⟨fun c => extZero (W c), fun c => extZero_isIndec hf (hW c), fun a b hab => hd ?_⟩
  funext x
  have := congrFun hab (f x)
  simp only [extZero_dimv hf] at this
  exact this

end ExtZero

end QuiverMutation.Gabriel

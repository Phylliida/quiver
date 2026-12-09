import QuiverMutation.WordProblem.Defs

/-!
# The group of translations with a free label at each lattice point

The base group is `FreeGroup (ℤ^d) ⋊ ℤ^d`. An injective affine map of lattices induces
an injective homomorphism of these groups, including for different source and target ranks.
-/

namespace WordProblem.AffineReach

open Multiplicative

/-- An integer lattice of the given rank. -/
abbrev Vec (d : ℕ) := Fin d → ℤ

def basis {d : ℕ} (i : Fin d) : Vec d := Pi.single i 1

theorem sum_basis {d : ℕ} (v : Vec d) : ∑ i, v i • basis i = v := by
  ext j
  simp [basis, Finset.sum_apply, Pi.single_apply]

/-- Translation by `v` acts on basis labels by subtracting `v`. -/
def shift {d : ℕ} : Multiplicative (Vec d) →* MulAut (FreeGroup (Vec d)) where
  toFun v := FreeGroup.freeGroupCongr (Equiv.subRight (toAdd v))
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro p
    simp [FreeGroup.freeGroupCongr_apply]
  map_mul' v w := by
    apply MulEquiv.toMonoidHom_injective
    apply FreeGroup.ext_hom
    intro p
    simp [FreeGroup.freeGroupCongr_apply, MulAut.mul_apply, sub_sub, add_comm]

@[simp] theorem shift_of {d : ℕ} (v p : Vec d) :
    shift (ofAdd v) (FreeGroup.of p) = FreeGroup.of (p - v) := by
  simp [shift, FreeGroup.freeGroupCongr_apply]

abbrev Base (d : ℕ) := FreeGroup (Vec d) ⋊[shift] Multiplicative (Vec d)

def label {d : ℕ} (p : Vec d) : Base d := SemidirectProduct.inl (FreeGroup.of p)

def trans {d : ℕ} (v : Vec d) : Base d := SemidirectProduct.inr (ofAdd v)

@[simp] theorem trans_add {d : ℕ} (v w : Vec d) : trans (v + w) = trans v * trans w :=
  map_mul SemidirectProduct.inr (ofAdd v) (ofAdd w)

@[simp] theorem trans_zero {d : ℕ} : trans (0 : Vec d) = 1 := map_one SemidirectProduct.inr

theorem trans_smul {d : ℕ} (n : ℤ) (v : Vec d) : trans (n • v) = trans v ^ n :=
  map_zpow SemidirectProduct.inr (ofAdd v) n

theorem commute_trans {d : ℕ} (v w : Vec d) : Commute (trans v) (trans w) := by
  rw [Commute, SemiconjBy, ← trans_add, ← trans_add, add_comm]

theorem label_eq {d : ℕ} (p : Vec d) : label p = (trans p)⁻¹ * label 0 * trans p := by
  rw [trans, label, label, ← map_inv, ← SemidirectProduct.inl_aut_inv]
  simp [← map_inv, ← ofAdd_neg]

/-- Affine injection with an additive linear part and a translation. -/
structure Embedding (d e : ℕ) where
  linear : Vec d →+ Vec e
  offset : Vec e
  inj : Function.Injective linear

def Embedding.point {d e : ℕ} (f : Embedding d e) (p : Vec d) : Vec e := f.linear p + f.offset

theorem Embedding.point_inj {d e : ℕ} (f : Embedding d e) : Function.Injective f.point :=
  fun _ _ h => f.inj (add_right_cancel h)

@[simp] theorem Embedding.point_zero {d e : ℕ} (f : Embedding d e) : f.point 0 = f.offset := by
  simp [Embedding.point]

/-- The induced homomorphism sends translations by the linear part and labels by the affine map. -/
def Embedding.hom {d e : ℕ} (f : Embedding d e) : Base d →* Base e :=
  SemidirectProduct.map (FreeGroup.map f.point) f.linear.toMultiplicative (by
    intro v
    obtain ⟨v, rfl⟩ := ofAdd.surjective v
    apply FreeGroup.ext_hom
    intro p
    change FreeGroup.map f.point (shift (ofAdd v) (FreeGroup.of p)) =
      shift (ofAdd (f.linear v)) (FreeGroup.map f.point (FreeGroup.of p))
    simp only [shift_of, FreeGroup.map.of, Embedding.point, map_sub]
    congr 1
    abel)

@[simp] theorem Embedding.hom_trans {d e : ℕ} (f : Embedding d e) (v : Vec d) :
    f.hom (trans v) = trans (f.linear v) := by
  simp [Embedding.hom, trans]

@[simp] theorem Embedding.hom_label {d e : ℕ} (f : Embedding d e) (p : Vec d) :
    f.hom (label p) = label (f.point p) := by
  simp [Embedding.hom, label]

theorem Embedding.hom_inj {d e : ℕ} (f : Embedding d e) : Function.Injective f.hom := by
  intro p q h
  apply SemidirectProduct.ext
  · exact FreeGroup.map_injective f.point_inj (congrArg SemidirectProduct.left h)
  · exact toAdd.injective (f.inj (congrArg (toAdd ∘ SemidirectProduct.right) h))

/-! ### Homomorphisms on the base group -/

variable {Q : Type*} [Group Q]

/-- Assembly of the coordinate translations from commuting elements of a group. -/
noncomputable def transLift {d : ℕ} (a : Fin d → Q) (ha : Pairwise fun i j => Commute (a i) (a j)) :
    Multiplicative (Vec d) →* Q :=
  (MonoidHom.noncommPiCoprod (fun i => zpowersHom Q (a i))
    (fun _ _ hij n m => (ha hij).zpow_zpow (toAdd n) (toAdd m))).comp
    { toFun := fun v i => ofAdd (toAdd v i), map_one' := rfl, map_mul' := fun _ _ => rfl }

theorem transLift_basis {d : ℕ} (a : Fin d → Q) (ha : Pairwise fun i j => Commute (a i) (a j))
    (i : Fin d) : transLift a ha (ofAdd (basis i)) = a i := by
  have h : (fun j => ofAdd (basis i j)) = Pi.mulSingle i (ofAdd (1 : ℤ)) := by
    ext j
    by_cases h : j = i <;> simp [basis, Pi.single_apply, Pi.mulSingle_apply, h]
  simp only [transLift, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [h, MonoidHom.noncommPiCoprod_mulSingle]
  simp [zpowersHom]

/-- The universal map takes `label 0` to `b` and the translation lattice via `a`. -/
noncomputable def lift {d : ℕ} (b : Q) (a : Multiplicative (Vec d) →* Q) : Base d →* Q :=
  SemidirectProduct.lift (FreeGroup.lift fun p => (a (ofAdd p))⁻¹ * b * a (ofAdd p)) a (by
    intro v
    obtain ⟨v, rfl⟩ := ofAdd.surjective v
    apply FreeGroup.ext_hom
    intro p
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      shift_of, FreeGroup.lift_apply_of, ofAdd_sub, div_eq_mul_inv, map_mul, map_inv, mul_inv_rev, inv_inv,
      mul_assoc, inv_mul_cancel_left])

@[simp] theorem lift_label {d : ℕ} (b : Q) (a : Multiplicative (Vec d) →* Q) (p : Vec d) :
    lift b a (label p) = (a (ofAdd p))⁻¹ * b * a (ofAdd p) := by
  simp [lift, label]

@[simp] theorem lift_trans {d : ℕ} (b : Q) (a : Multiplicative (Vec d) →* Q) (p : Vec d) :
    lift b a (trans p) = a (ofAdd p) := by
  simp [lift, trans]

/-- A homomorphism from the base group is determined by the zero label and coordinate translations. -/
theorem hom_ext {d : ℕ} {f g : Base d →* Q} (hb : f (label 0) = g (label 0))
    (ha : ∀ i, f (trans (basis i)) = g (trans (basis i))) : f = g := by
  have ht (v : Vec d) : f (trans v) = g (trans v) := by
    rw [← sum_basis v]
    have he (s : Finset (Fin d)) :
        f (trans (∑ i ∈ s, v i • basis i)) = g (trans (∑ i ∈ s, v i • basis i)) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => rw [Finset.sum_insert hi, trans_add, map_mul, map_mul, trans_smul,
          map_zpow, map_zpow, ha, ih]
    exact he Finset.univ
  apply SemidirectProduct.hom_ext
  · apply FreeGroup.ext_hom
    intro p
    change f (label p) = g (label p)
    rw [label_eq p]
    simp only [map_mul, map_inv, ht, hb]
  · ext v
    obtain ⟨v, rfl⟩ := ofAdd.surjective v
    exact ht v

end WordProblem.AffineReach

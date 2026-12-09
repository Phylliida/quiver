import QuiverMutation.Skew.ST.RepS2
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Isomorphisms, simple representations and powers for species (SKEW, M1)

The species version of the third part of `ST/Rep.lean`:

* `RepIsoS`, `homDimS_congr`, `extDimS_congr`;
* the simple representation `simpleRepS i` (`F i` at `i`): `dimv = e_i`, `dim_k Hom(S_i, S_j) = [F i : k] δ_ij`
  (`homDimS_simple`), `dim_k Ext¹(S_i, S_j) = Σ_{p : i → j} [E p : k]` (`extDimS_simple`);
* powers `X^p` and `dim Hom`, `dim Ext¹` of powers (`homDimS_pow_left`, …).
-/

namespace QuiverMutation.Skew

open Module TensorProduct

variable {n : ℕ} {k : Type} [Field k] {S : SpeciesS k n}

/-! ### Isomorphisms -/

/-- An isomorphism of representations. -/
structure RepIsoS (X Y : RepS S) where
  e : ∀ i, X.V i ≃ₗ[S.F i] Y.V i
  comm : ∀ p (x : S.E p ⊗[S.F (S.src p)] X.V (S.src p)),
    Y.arr p (tens1 p (e (S.src p) : X.V (S.src p) →ₗ[S.F (S.src p)] Y.V (S.src p)) x) =
      e (S.tgt p) (X.arr p x)

/-- The identity isomorphism. -/
noncomputable def RepIsoS.refl (X : RepS S) : RepIsoS X X :=
  ⟨fun _ => LinearEquiv.refl _ _, fun p x => by
    change X.arr p (tens1 p LinearMap.id x) = _; rw [tens1_id]; rfl⟩

lemma tens1_symm_comp {p : S.Arr} {M N : Type} [AddCommGroup M] [Module (S.F (S.src p)) M]
    [AddCommGroup N] [Module (S.F (S.src p)) N] (e : M ≃ₗ[S.F (S.src p)] N) (y) :
    tens1 p (e : M →ₗ[S.F (S.src p)] N) (tens1 p (e.symm : N →ₗ[S.F (S.src p)] M) y) = y := by
  rw [← LinearMap.comp_apply, ← tens1_comp]
  simp

/-- The inverse isomorphism. -/
noncomputable def RepIsoS.symm {X Y : RepS S} (e : RepIsoS X Y) : RepIsoS Y X where
  e i := (e.e i).symm
  comm p y := by
    rw [LinearEquiv.eq_symm_apply, ← e.comm, tens1_symm_comp]

lemma RepIsoS.dimv_eq {X Y : RepS S} (e : RepIsoS X Y) : X.dimv = Y.dimv :=
  funext fun i => by simp only [RepS.dimv, (e.e i).finrank_eq]

section Iso

variable {X X' Y Y' : RepS S} (eX : RepIsoS X X') (eY : RepIsoS Y Y')

/-- Transport of `C0S` along isomorphisms. -/
noncomputable def isoE0S : C0S X Y ≃ₗ[k] C0S X' Y' where
  toFun f i := (eY.e i : Y.V i →ₗ[S.F i] Y'.V i) ∘ₗ f i ∘ₗ ((eX.e i).symm : X'.V i →ₗ[S.F i] X.V i)
  invFun g i := ((eY.e i).symm : Y'.V i →ₗ[S.F i] Y.V i) ∘ₗ g i ∘ₗ (eX.e i : X.V i →ₗ[S.F i] X'.V i)
  map_add' f g := by ext i x; simp
  map_smul' c f := by
    ext i x; simp only [LinearMap.comp_apply, Pi.smul_apply, LinearMap.smul_apply, RingHom.id_apply]
    exact (eY.e i).toLinearMap.map_smul_of_tower c _
  left_inv f := by ext i x; simp
  right_inv g := by ext i x; simp

/-- Transport of `C1S` along isomorphisms. -/
noncomputable def isoE1S : C1S X Y ≃ₗ[k] C1S X' Y' where
  toFun f p := (eY.e (S.tgt p) : Y.V (S.tgt p) →ₗ[S.F (S.tgt p)] Y'.V (S.tgt p)) ∘ₗ f p ∘ₗ
    tens1 p ((eX.e (S.src p)).symm : X'.V (S.src p) →ₗ[S.F (S.src p)] X.V (S.src p))
  invFun g p := ((eY.e (S.tgt p)).symm : Y'.V (S.tgt p) →ₗ[S.F (S.tgt p)] Y.V (S.tgt p)) ∘ₗ g p ∘ₗ
    tens1 p (eX.e (S.src p) : X.V (S.src p) →ₗ[S.F (S.src p)] X'.V (S.src p))
  map_add' f g := by ext p x; simp
  map_smul' c f := by
    ext p x; simp only [LinearMap.comp_apply, Pi.smul_apply, LinearMap.smul_apply, RingHom.id_apply]
    exact (eY.e (S.tgt p)).toLinearMap.map_smul_of_tower c _
  left_inv f := by
    funext p; apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [← LinearMap.comp_apply (tens1 p _) (tens1 p _), ← tens1_comp]
    simp
  right_inv g := by
    funext p; apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [tens1_symm_comp]

lemma iso_commS (f : C0S X Y) : isoE1S eX eY (deltaS X Y f) = deltaS X' Y' (isoE0S eX eY f) := by
  funext p
  refine LinearMap.ext fun y => ?_
  set e0 := ((eX.e (S.src p)).symm : X'.V (S.src p) →ₗ[S.F (S.src p)] X.V (S.src p))
  have h1 := eY.comm p (tens1 p (f (S.src p)) (tens1 p e0 y))
  have h2 : (eX.e (S.tgt p)).symm (X'.arr p y) = X.arr p (tens1 p e0 y) := by
    rw [LinearEquiv.symm_apply_eq, ← eX.comm, tens1_symm_comp]
  change (eY.e (S.tgt p)) ((Y.arr p ∘ₗ tens1 p (f (S.src p)) - f (S.tgt p) ∘ₗ X.arr p) (tens1 p e0 y)) =
    (Y'.arr p ∘ₗ tens1 p ((eY.e (S.src p) : Y.V (S.src p) →ₗ[S.F (S.src p)] Y'.V (S.src p)) ∘ₗ
      f (S.src p) ∘ₗ e0) - ((eY.e (S.tgt p) : Y.V (S.tgt p) →ₗ[S.F (S.tgt p)] Y'.V (S.tgt p)) ∘ₗ
      f (S.tgt p) ∘ₗ ((eX.e (S.tgt p)).symm : X'.V (S.tgt p) →ₗ[S.F (S.tgt p)] X.V (S.tgt p))) ∘ₗ
      X'.arr p) y
  rw [tens1_comp, tens1_comp]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, LinearEquiv.coe_coe, h2]
  rw [h1]

include eX eY in
theorem homDimS_congr : homDimS X Y = homDimS X' Y' :=
  ST.finrank_ker_eq_of_comm _ _ (isoE0S eX eY) (isoE1S eX eY) (iso_commS eX eY)

include eX eY in
theorem extDimS_congr : extDimS X Y = extDimS X' Y' :=
  ST.finrank_coker_eq_of_comm _ _ (isoE0S eX eY) (isoE1S eX eY) (iso_commS eX eY)

end Iso

/-! ### Simple representations -/

variable (S) in
/-- The simple representation at `i`: `F i` at `i`, `0` elsewhere. -/
noncomputable def simpleRepS (i : Fin n) : RepS S where
  V j := Fin (if j = i then 1 else 0) → S.F j
  arr _ := 0

lemma finrank_simpleRepS (i j : Fin n) :
    finrank (S.F j) ((simpleRepS S i).V j) = if j = i then 1 else 0 :=
  Module.finrank_fin_fun (S.F j)

theorem dimv_simpleRepS (i : Fin n) : (simpleRepS S i).dimv = simple i := by
  ext j
  simp only [RepS.dimv, finrank_simpleRepS, simple, Pi.single_apply]
  split_ifs <;> simp

lemma deltaS_simpleRep (i j : Fin n) : deltaS (simpleRepS S i) (simpleRepS S j) = 0 := by
  refine LinearMap.ext fun f => funext fun p => LinearMap.ext fun x => ?_
  rw [deltaS_apply]
  erw [LinearMap.zero_comp, LinearMap.comp_zero]
  simp

theorem homDimS_simple (i j : Fin n) :
    homDimS (simpleRepS S i) (simpleRepS S j) = if i = j then finrank k (S.F i) else 0 := by
  have h1 : homDimS (simpleRepS S i) (simpleRepS S j) +
      finrank k (LinearMap.range (deltaS (simpleRepS S i) (simpleRepS S j))) =
        finrank k (C0S (simpleRepS S i) (simpleRepS S j)) := by
    rw [homDimS, add_comm]; exact LinearMap.finrank_range_add_finrank_ker _
  rw [deltaS_simpleRep, LinearMap.range_zero, finrank_bot, add_zero, finrank_C0S] at h1
  rw [h1]
  simp only [finrank_simpleRepS, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro b _ hb; simp [hb]
  · simp

theorem extDimS_simple (i j : Fin n) :
    extDimS (simpleRepS S i) (simpleRepS S j) =
      ∑ p ∈ Finset.univ.filter (fun p => S.src p = i ∧ S.tgt p = j), finrank k (S.E p) := by
  have h2 : extDimS (simpleRepS S i) (simpleRepS S j) +
      finrank k (LinearMap.range (deltaS (simpleRepS S i) (simpleRepS S j))) =
        finrank k (C1S (simpleRepS S i) (simpleRepS S j)) :=
    Submodule.finrank_quotient_add_finrank _
  rw [deltaS_simpleRep, LinearMap.range_zero, finrank_bot, add_zero, finrank_C1S] at h2
  rw [h2, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [finrank_simpleRepS]
  by_cases h1 : S.src p = i <;> by_cases h2 : S.tgt p = j <;> simp [h1, h2]

/-! ### Powers -/

/-- `E ⊗ (Fin q → M) ≃ (Fin q → E ⊗ M)`, linear over the target field. -/
noncomputable def piTens (p : S.Arr) (q : ℕ) (M : Type) [AddCommGroup M] [Module (S.F (S.src p)) M] :
    (S.E p ⊗[S.F (S.src p)] (Fin q → M)) ≃ₗ[S.F (S.tgt p)] (Fin q → S.E p ⊗[S.F (S.src p)] M) :=
  (TensorProduct.piRight (S.F (S.src p)) (S.E p) (S.E p) fun _ : Fin q => M).restrictScalars (S.F (S.tgt p))

@[simp] lemma piTens_tmul (p : S.Arr) (q : ℕ) {M : Type} [AddCommGroup M] [Module (S.F (S.src p)) M]
    (e : S.E p) (f : Fin q → M) (c : Fin q) : piTens p q M (e ⊗ₜ f) c = e ⊗ₜ f c := by
  simp [piTens]

/-- `X^q = X ⊕ ⋯ ⊕ X`. -/
noncomputable def RepS.pow (X : RepS S) (q : ℕ) : RepS S where
  V j := Fin q → X.V j
  arr p := LinearMap.piMap (fun _ => X.arr p) ∘ₗ (piTens p q (X.V (S.src p)) : _ →ₗ[S.F (S.tgt p)] _)

theorem dimv_powS (X : RepS S) (q : ℕ) : (X.pow q).dimv = (q : ℤ) • X.dimv := by
  ext j
  simp only [RepS.dimv, Pi.smul_apply, smul_eq_mul]
  change ((finrank (S.F j) (Fin q → X.V j) : ℕ) : ℤ) = _
  rw [Module.finrank_pi_fintype]
  simp

lemma piTens_tens1_single (p : S.Arr) (q : ℕ) {M : Type} [AddCommGroup M] [Module (S.F (S.src p)) M]
    (c : Fin q) (t : S.E p ⊗[S.F (S.src p)] M) :
    piTens p q M (tens1 p (LinearMap.single (S.F (S.src p)) (fun _ : Fin q => M) c) t) = Pi.single c t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e m =>
    funext c'
    rw [tens1_tmul, piTens_tmul]
    rcases eq_or_ne c' c with rfl | h
    · simp
    · simp [Pi.single_eq_of_ne h]
  | add x y hx hy => rw [map_add, map_add, hx, hy, Pi.single_add]

lemma piTens_symm_single (p : S.Arr) (q : ℕ) {M : Type} [AddCommGroup M] [Module (S.F (S.src p)) M]
    (c : Fin q) (t : S.E p ⊗[S.F (S.src p)] M) :
    (piTens p q M).symm (Pi.single c t) = tens1 p (LinearMap.single (S.F (S.src p)) (fun _ : Fin q => M) c) t := by
  rw [LinearEquiv.symm_apply_eq, piTens_tens1_single]

lemma piTens_tens1_apply (p : S.Arr) (q : ℕ) {M N : Type} [AddCommGroup M] [Module (S.F (S.src p)) M]
    [AddCommGroup N] [Module (S.F (S.src p)) N] (f : M →ₗ[S.F (S.src p)] (Fin q → N)) (c : Fin q)
    (t : S.E p ⊗[S.F (S.src p)] M) :
    piTens p q N (tens1 p f t) c = tens1 p (LinearMap.proj c ∘ₗ f) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e m => rw [tens1_tmul, piTens_tmul, tens1_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add]

section PowLeft

variable (X Y : RepS S) (q : ℕ)

/-- `C0S(X^q, Y) ≃ C0S(X, Y)^q`. -/
noncomputable def powLeftE0S : C0S (X.pow q) Y ≃ₗ[k] (Fin q → C0S X Y) where
  toFun f c i := (LinearMap.lsum (S.F i) (fun _ : Fin q => X.V i) k).symm (f i) c
  invFun g i := LinearMap.lsum (S.F i) (fun _ : Fin q => X.V i) k fun c => g c i
  map_add' f g := by ext c i x; rfl
  map_smul' r f := by ext c i x; rfl
  left_inv f := by
    funext i
    exact (LinearMap.lsum (S.F i) (fun _ : Fin q => X.V i) k).apply_symm_apply (f i)
  right_inv g := by
    funext c i
    exact congrFun ((LinearMap.lsum (S.F i) (fun _ : Fin q => X.V i) k).symm_apply_apply
      fun c => g c i) c

/-- `C1S(X^q, Y) ≃ C1S(X, Y)^q`. -/
noncomputable def powLeftE1S : C1S (X.pow q) Y ≃ₗ[k] (Fin q → C1S X Y) where
  toFun f c p := (LinearMap.lsum (S.F (S.tgt p)) (fun _ : Fin q => S.E p ⊗[S.F (S.src p)] X.V (S.src p)) k).symm
    (f p ∘ₗ (piTens p q (X.V (S.src p))).symm.toLinearMap) c
  invFun g p := (LinearMap.lsum (S.F (S.tgt p)) (fun _ : Fin q => S.E p ⊗[S.F (S.src p)] X.V (S.src p)) k
    fun c => g c p) ∘ₗ (piTens p q (X.V (S.src p))).toLinearMap
  map_add' f g := by ext c p x; rfl
  map_smul' r f := by ext c p x; rfl
  left_inv f := by
    funext p
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply]
    erw [LinearEquiv.apply_symm_apply]
    show f p ((piTens p q (X.V (S.src p))).symm (piTens p q (X.V (S.src p)) x)) = f p x
    rw [LinearEquiv.symm_apply_apply]
  right_inv g := by
    funext c p
    apply LinearMap.ext; intro x
    simp only [LinearMap.lsum_symm_apply, LinearMap.comp_apply, LinearMap.coe_single,
      LinearMap.lsum_apply, LinearMap.coe_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single c]
    · erw [LinearEquiv.apply_symm_apply]; simp
    · intro b _ hb; erw [LinearEquiv.apply_symm_apply]
      rw [LinearMap.proj_apply, Pi.single_eq_of_ne hb, map_zero]
    · simp

lemma powLeft_commS (f : C0S (X.pow q) Y) :
    powLeftE1S X Y q (deltaS (X.pow q) Y f) =
      LinearMap.piMap (fun _ : Fin q => deltaS X Y) (powLeftE0S X Y q f) := by
  funext c p
  ext t
  change (deltaS (X.pow q) Y f p) ((piTens p q (X.V (S.src p))).symm (Pi.single c t)) =
    (Y.arr p ∘ₗ tens1 p (f (S.src p) ∘ₗ LinearMap.single (S.F (S.src p)) (fun _ : Fin q => X.V (S.src p)) c) -
      (f (S.tgt p) ∘ₗ LinearMap.single (S.F (S.tgt p)) (fun _ : Fin q => X.V (S.tgt p)) c) ∘ₗ X.arr p) t
  rw [deltaS_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, piTens_symm_single, tens1_comp, LinearMap.comp_apply]
  congr 1
  change f (S.tgt p) (LinearMap.piMap (fun _ => X.arr p) (piTens p q (X.V (S.src p))
    (tens1 p (LinearMap.single (S.F (S.src p)) (fun _ : Fin q => X.V (S.src p)) c) t))) =
      f (S.tgt p) (Pi.single c (X.arr p t))
  rw [piTens_tens1_single]
  congr 1
  funext c'
  rcases eq_or_ne c' c with rfl | h
  · simp
  · simp [Pi.single_eq_of_ne h]

end PowLeft

section PowRight

variable (X Y : RepS S) (q : ℕ)

/-- `C0S(X, Y^q) ≃ C0S(X, Y)^q`. -/
noncomputable def powRightE0S : C0S X (Y.pow q) ≃ₗ[k] (Fin q → C0S X Y) where
  toFun f c i := LinearMap.proj c ∘ₗ f i
  invFun g i := LinearMap.pi fun c => g c i
  map_add' f g := by ext c i x; simp
  map_smul' r f := by ext c i x; rfl
  left_inv f := rfl
  right_inv g := rfl

/-- `C1S(X, Y^q) ≃ C1S(X, Y)^q`. -/
noncomputable def powRightE1S : C1S X (Y.pow q) ≃ₗ[k] (Fin q → C1S X Y) where
  toFun f c p := LinearMap.proj c ∘ₗ f p
  invFun g p := LinearMap.pi fun c => g c p
  map_add' f g := by ext c p x; simp
  map_smul' r f := by ext c p x; rfl
  left_inv f := rfl
  right_inv g := rfl

lemma powRight_commS (f : C0S X (Y.pow q)) :
    powRightE1S X Y q (deltaS X (Y.pow q) f) =
      LinearMap.piMap (fun _ : Fin q => deltaS X Y) (powRightE0S X Y q f) := by
  funext c p
  ext t
  change (Y.pow q).arr p (tens1 p (f (S.src p)) t) c - (f (S.tgt p) (X.arr p t)) c =
    Y.arr p (tens1 p (LinearMap.proj c ∘ₗ f (S.src p)) t) - (f (S.tgt p) (X.arr p t)) c
  congr 1
  change Y.arr p (piTens p q (Y.V (S.src p)) (tens1 p (f (S.src p)) t) c) = _
  have := piTens_tens1_apply p q (N := Y.V (S.src p)) (f (S.src p)) c t
  erw [this]
  exact rfl

end PowRight

theorem homDimS_pow_left (X Y : RepS S) (q : ℕ) : homDimS (X.pow q) Y = q * homDimS X Y := by
  rw [homDimS, ST.finrank_ker_eq_of_comm _ _ (powLeftE0S X Y q) (powLeftE1S X Y q) (powLeft_commS X Y q),
    ST.finrank_ker_piMap, Fintype.card_fin, homDimS]

theorem homDimS_pow_right (X Y : RepS S) (q : ℕ) : homDimS X (Y.pow q) = q * homDimS X Y := by
  rw [homDimS, ST.finrank_ker_eq_of_comm _ _ (powRightE0S X Y q) (powRightE1S X Y q)
    (powRight_commS X Y q), ST.finrank_ker_piMap, Fintype.card_fin, homDimS]

theorem extDimS_pow_left (X Y : RepS S) (q : ℕ) : extDimS (X.pow q) Y = q * extDimS X Y := by
  rw [extDimS, ST.finrank_coker_eq_of_comm _ _ (powLeftE0S X Y q) (powLeftE1S X Y q)
    (powLeft_commS X Y q), ST.finrank_coker_piMap, Fintype.card_fin, extDimS]

theorem extDimS_pow_right (X Y : RepS S) (q : ℕ) : extDimS X (Y.pow q) = q * extDimS X Y := by
  rw [extDimS, ST.finrank_coker_eq_of_comm _ _ (powRightE0S X Y q) (powRightE1S X Y q)
    (powRight_commS X Y q), ST.finrank_coker_piMap, Fintype.card_fin, extDimS]

/-! ### Exceptional objects, shifted objects, triangles, exceptional sequences -/

/-- Every nonzero endomorphism of `X` is invertible (`End X` is a division ring). -/
def EndDivS (X : RepS S) : Prop :=
  ∀ f : HomSpS X X, f ≠ 0 → ∃ g : HomSpS X X, HomSpS.comp g f = HomSpS.id X ∧ HomSpS.comp f g = HomSpS.id X

/-- An exceptional representation of a species: nonzero, `End X` a division ring, `Ext¹(X, X) = 0`. (For a
quiver, `End X = k`; here `End X` is a division algebra of `k`-dimension `χ(dim X, dim X)`.) -/
def IsExcS (X : RepS S) : Prop := X.dimv ≠ 0 ∧ EndDivS X ∧ extDimS X X = 0

variable (S) in
/-- Shifted representations: the object `X[s]` of `D^b(rep S)`. -/
structure SRepS where
  X : RepS S
  s : ℤ

/-- `dim_k Ext^r(X[a], Y[b])`. -/
noncomputable def SRepS.ext (A B : SRepS S) (r : ℤ) : ℕ :=
  if r - A.s + B.s = 0 then homDimS A.X B.X
  else if r - A.s + B.s = 1 then extDimS A.X B.X else 0

/-- The class `[X[s]] = (-1)^s [X]`. -/
noncomputable def SRepS.cls (A : SRepS S) : Vec n := ((-1 : ℤ) ^ A.s.natAbs) • A.X.dimv

/-- The shift `A[t]`. -/
def SRepS.shift (A : SRepS S) (t : ℤ) : SRepS S := ⟨A.X, A.s + t⟩

@[simp] lemma SRepS.shift_X (A : SRepS S) (t : ℤ) : (A.shift t).X = A.X := rfl
@[simp] lemma SRepS.shift_s (A : SRepS S) (t : ℤ) : (A.shift t).s = A.s + t := rfl

lemma SRepS.ext_shift (A B : SRepS S) (t r : ℤ) : (A.shift t).ext (B.shift t) r = A.ext B r := by
  simp only [SRepS.ext, SRepS.shift_s, SRepS.shift_X]
  have e : r - (A.s + t) + (B.s + t) = r - A.s + B.s := by ring
  rw [e]

lemma SRepS.ext_of_ne (A B : SRepS S) (r : ℤ) (h0 : r - A.s + B.s ≠ 0) (h1 : r - A.s + B.s ≠ 1) :
    A.ext B r = 0 := by
  simp [SRepS.ext, h0, h1]

/-- Distinguished triangles of shifted representations: rotations of short exact sequences. -/
inductive IsTriS : SRepS S → SRepS S → SRepS S → Prop
  | ses {A B C : RepS S} (E : SESS A B C) (s : ℤ) : IsTriS ⟨A, s⟩ ⟨B, s⟩ ⟨C, s⟩
  | rot {X Y Z : SRepS S} : IsTriS X Y Z → IsTriS Y Z ⟨X.X, X.s + 1⟩

/-- Exceptional sequence in `D^b` (positions `0 < … < m-1`). -/
def IsExcSeqS {m : ℕ} (E : Fin m → SRepS S) : Prop :=
  (∀ a, IsExcS (E a).X) ∧ ∀ a b, a < b → homDimS (E b).X (E a).X = 0 ∧ extDimS (E b).X (E a).X = 0

/-- [ST, §1.1] noncrossing complete exceptional sequence, as an unordered family. -/
def IsNoncrossingS (V : Fin n → SRepS S) : Prop :=
  (∀ a, (V a).s = 0 ∨ (V a).s = -1) ∧
  (∃ τ : Equiv.Perm (Fin n), IsExcSeqS (V ∘ τ)) ∧
  ∀ a b, a ≠ b → (V a).ext (V b) 0 = 0 ∧ (V a).ext (V b) (-1) = 0

end QuiverMutation.Skew

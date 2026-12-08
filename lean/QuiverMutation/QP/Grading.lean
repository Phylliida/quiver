import QuiverMutation.QP.Closure

/-!
# Gradings (AO §6.3)

An arrow grading `d : Q.Arr → G` (values in an additive commutative group) makes `CPA Q k` a `G`-graded complete
algebra: a path has degree `Σ d aᵢ`, and `f` is *homogeneous of degree `g`* if it is supported on paths of
degree `g`. A homomorphism is *graded* if it maps homogeneous elements of degree `g` to homogeneous elements of
degree `g` (AO, graded right-equivalence). For the zero grading every element is homogeneous of degree `0`.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G]

namespace Path

variable {Q : Quiv V}

/-- The degree `Σ d aᵢ` of a path. -/
def deg (d : Q.Arr → G) (p : Path Q) : G := (p.w.map d).sum

lemma deg_take_add_drop (d : Q.Arr → G) (p : Path Q) (n : ℕ) : (p.take n).deg d + (p.drop n).deg d = p.deg d := by
  simp only [deg, take_w, drop_w, ← List.sum_append, ← List.map_append, List.take_append_drop]

lemma deg_comp (d : Q.Arr → G) (p q : Path Q) (h : p.tl = q.hd) : (p.comp q h).deg d = p.deg d + q.deg d := by
  simp [deg, comp]

@[simp] lemma deg_vtx (d : Q.Arr → G) (i : V) : (vtx i : Path Q).deg d = 0 := rfl

@[simp] lemma deg_ofArr (d : Q.Arr → G) (a : Q.Arr) : (ofArr a : Path Q).deg d = d a := by simp [deg, ofArr]

end Path

namespace CPA

variable {Q Q' : Quiv V}

/-- `f` is homogeneous of degree `g` for the grading `d`. -/
def IsHomog (d : Q.Arr → G) (g : G) (f : CPA Q k) : Prop := ∀ p, f.coeff p ≠ 0 → p.deg d = g

variable {d : Q.Arr → G}

lemma isHomog_zero (g : G) : IsHomog d g (0 : CPA Q k) := fun p h => absurd rfl h

lemma IsHomog.add {g : G} {f f' : CPA Q k} (h : IsHomog d g f) (h' : IsHomog d g f') : IsHomog d g (f + f') :=
  fun p hp => by
    by_cases h1 : f.coeff p = 0
    · exact h' p (by simpa [h1] using hp)
    · exact h p h1

lemma IsHomog.neg {g : G} {f : CPA Q k} (h : IsHomog d g f) : IsHomog d g (-f) :=
  fun p hp => h p (by simpa using hp)

lemma IsHomog.sub {g : G} {f f' : CPA Q k} (h : IsHomog d g f) (h' : IsHomog d g f') : IsHomog d g (f - f') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

lemma IsHomog.smul {g : G} {f : CPA Q k} (c : k) (h : IsHomog d g f) : IsHomog d g (c • f) :=
  fun p hp => h p (by intro h0; apply hp; simp [h0])

lemma isHomog_sum {ι : Type*} (s : Finset ι) {g : G} (f : ι → CPA Q k) (h : ∀ i ∈ s, IsHomog d g (f i)) :
    IsHomog d g (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomog_zero g
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

lemma IsHomog.mul {g h : G} {f f' : CPA Q k} (hf : IsHomog d g f) (hf' : IsHomog d h f') :
    IsHomog d (g + h) (f * f') := by
  intro p hp
  rw [coeff_mul] at hp
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have h1 : f.coeff (p.take i) ≠ 0 := left_ne_zero_of_mul hi
  have h2 : f'.coeff (p.drop i) ≠ 0 := right_ne_zero_of_mul hi
  rw [← Path.deg_take_add_drop d p i, hf _ h1, hf' _ h2]

lemma isHomog_single (p : Path Q) : IsHomog d (p.deg d) (single p : CPA Q k) := fun q hq => by
  rw [coeff_single] at hq
  split_ifs at hq with h
  · rw [h]
  · exact absurd rfl hq

lemma isHomog_ev (i : V) : IsHomog d 0 (ev i : CPA Q k) := by
  simpa using isHomog_single (d := d) (k := k) (Path.vtx i)

lemma isHomog_arr (a : Q.Arr) : IsHomog d (d a) (arr a : CPA Q k) := by
  simpa using isHomog_single (d := d) (k := k) (Path.ofArr a)

lemma isHomog_list_prod (l : List (CPA Q k × G)) (h : ∀ x ∈ l, IsHomog d x.2 x.1) :
    IsHomog d (l.map Prod.snd).sum (l.map Prod.fst).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.prod_nil]
    rw [one_eq_sum_ev]; exact isHomog_sum _ _ fun i _ => isHomog_ev i
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    exact (h x (by simp)).mul (ih fun y hy => h y (by simp [hy]))

/-- The degree-`g` component of `f`. -/
def homComp (d : Q.Arr → G) [DecidableEq G] (g : G) (f : CPA Q k) : CPA Q k :=
  ⟨fun p => if p.deg d = g then f.coeff p else 0⟩

@[simp] lemma coeff_homComp [DecidableEq G] (g : G) (f : CPA Q k) (p : Path Q) :
    (homComp d g f).coeff p = if p.deg d = g then f.coeff p else 0 := rfl

lemma isHomog_homComp [DecidableEq G] (g : G) (f : CPA Q k) : IsHomog d g (homComp d g f) := fun p hp => by
  rw [coeff_homComp] at hp
  split_ifs at hp with h
  · exact h
  · exact absurd rfl hp

lemma IsHomog.homComp_eq [DecidableEq G] {g : G} {f : CPA Q k} (h : IsHomog d g f) : homComp d g f = f := by
  ext p
  rw [coeff_homComp]
  split_ifs with hp
  · rfl
  · by_contra hc; exact hp (h p (Ne.symm hc))

/-- A graded homomorphism maps homogeneous elements to homogeneous elements of the same degree. -/
def IsGradedMap (d : Q.Arr → G) (d' : Q'.Arr → G) (φ : CPA Q k →ₐ[k] CPA Q' k) : Prop :=
  ∀ g f, IsHomog d g f → IsHomog d' g (φ f)

end CPA

namespace SubstData

variable {Q Q' : Quiv V}

/-- The substitution is graded: `x a` is homogeneous of degree `d a`. -/
def IsGraded (x : SubstData Q Q' k) (d : Q.Arr → G) (d' : Q'.Arr → G) : Prop := ∀ a, IsHomog d' (d a) (x.x a)

variable {x : SubstData Q Q' k}

lemma IsGraded.pathImg {d : Q.Arr → G} {d' : Q'.Arr → G} (hx : x.IsGraded d d') (p : Path Q) :
    IsHomog d' (p.deg d) (x.pathImg p) := by
  unfold SubstData.pathImg
  have := isHomog_list_prod (d := d') (p.w.map fun a => (x.x a, d a)) (by
    simp only [List.mem_map]; rintro y ⟨a, -, rfl⟩; exact hx a)
  simp only [List.map_map] at this
  have h0 := (isHomog_ev (d := d') (k := k) p.hd).mul this
  simpa [Path.deg, Function.comp_def] using h0

lemma IsGraded.hom {d : Q.Arr → G} {d' : Q'.Arr → G} (hx : x.IsGraded d d') : IsGradedMap d d' x.hom := by
  intro g f hf q hq
  rw [hom_apply, lin'_apply_coeff] at hq
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  rw [← hf p (left_ne_zero_of_mul hp)]
  exact hx.pathImg p q (right_ne_zero_of_mul hp)

lemma isGraded_dataOf {d : Q.Arr → G} {d' : Q'.Arr → G} (ψ : CPA Q k →ₐ[k] CPA Q' k)
    (hψ : ∀ i, ψ (ev i) = ev i) (hg : IsGradedMap d d' ψ) : (dataOf ψ hψ).IsGraded d d' :=
  fun a => hg _ _ (isHomog_arr a)

lemma IsGraded.linPart {d : Q.Arr → G} {d' : Q'.Arr → G} (hx : x.IsGraded d d') {a : Q.Arr} {b : Q'.Arr}
    (h : x.linPart a b ≠ 0) : d' b = d a := by
  have := hx a (Path.ofArr b) h
  simpa using this

lemma isGraded_id (d : Q.Arr → G) : (id Q k).IsGraded d d := fun a => isHomog_arr a

lemma IsGraded.comp {Q'' : Quiv V} {d : Q.Arr → G} {d' : Q'.Arr → G} {d'' : Q''.Arr → G}
    {y : SubstData Q' Q'' k} (hy : y.IsGraded d' d'') (hx : x.IsGraded d d') : (comp y x).IsGraded d d'' :=
  fun a => hy.hom _ _ (hx a)


lemma IsGraded.hom_homComp [DecidableEq G] {d : Q.Arr → G} {d' : Q'.Arr → G} (hx : x.IsGraded d d') (g : G)
    (f : CPA Q k) : x.hom (homComp d g f) = homComp d' g (x.hom f) := by
  ext q
  rw [coeff_homComp, hom_apply, hom_apply, lin'_apply_coeff, lin'_apply_coeff]
  split_ifs with hq
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_homComp]
    split_ifs with hp
    · rfl
    · by_cases h0 : (x.pathImg p).coeff q = 0
      · rw [h0, mul_zero, mul_zero]
      · exact absurd ((hx.pathImg p q h0).symm.trans hq) hp
  · refine Finset.sum_eq_zero fun p _ => ?_
    rw [coeff_homComp]
    split_ifs with hp
    · by_cases h0 : (x.pathImg p).coeff q = 0
      · rw [h0, mul_zero]
      · exact absurd ((hx.pathImg p q h0).trans hp) hq
    · rw [zero_mul]

lemma homComp_mem_M [DecidableEq G] {d : Q.Arr → G} (g : G) {n : ℕ} {f : CPA Q k}
    (hf : f ∈ (M n : Submodule k (CPA Q k))) : homComp d g f ∈ (M n : Submodule k (CPA Q k)) := by
  intro p hp; simp [hf p hp]

lemma homComp_corner [DecidableEq G] {d : Q.Arr → G} (g : G) {i j : V} {f : CPA Q k}
    (hl : ev i * f = f) (hr : f * ev j = f) : ev i * homComp d g f = homComp d g f ∧ homComp d g f * ev j = homComp d g f := by
  constructor
  · ext p
    rw [coeff_ev_mul, coeff_homComp]
    have := congrArg (fun h => h.coeff p) hl
    simp only [coeff_ev_mul] at this
    split_ifs with h1 h2 <;> simp_all
  · ext p
    rw [coeff_mul_ev, coeff_homComp]
    have := congrArg (fun h => h.coeff p) hr
    simp only [coeff_mul_ev] at this
    split_ifs with h1 h2 <;> simp_all

/-- The graded part `b ↦ (y b)_{d' b}` of a substitution. -/
noncomputable def gradedPart [DecidableEq G] (y : SubstData Q' Q k) (d' : Q'.Arr → G) (d : Q.Arr → G) :
    SubstData Q' Q k where
  x b := homComp d (d' b) (y.x b)
  mem b := homComp_mem_M _ (y.mem b)
  left b := (homComp_corner _ (y.left b) (y.right b)).1
  right b := (homComp_corner _ (y.left b) (y.right b)).2

lemma isGraded_gradedPart [DecidableEq G] (y : SubstData Q' Q k) (d' : Q'.Arr → G) (d : Q.Arr → G) :
    (gradedPart y d' d).IsGraded d' d := fun b => isHomog_homComp _ _

/-- The inverse of a graded isomorphism fixing the `e_i` is graded. -/
theorem isGradedMap_symm [DecidableEq G] {d : Q.Arr → G} {d' : Q'.Arr → G} (φ : CPA Q k ≃ₐ[k] CPA Q' k)
    (hφ : ∀ i, φ (ev i) = ev i) (hg : IsGradedMap d d' (φ : CPA Q k →ₐ[k] CPA Q' k)) :
    IsGradedMap d' d (φ.symm : CPA Q' k →ₐ[k] CPA Q k) := by
  have hφ' : ∀ i, (φ : CPA Q k →ₐ[k] CPA Q' k) (ev i) = ev i := hφ
  have hψ : ∀ i, (φ.symm : CPA Q' k →ₐ[k] CPA Q k) (ev i) = ev i := by
    intro i; apply φ.injective; show φ (φ.symm (ev i)) = φ (ev i); rw [AlgEquiv.apply_symm_apply, hφ]
  set x := dataOf (φ : CPA Q k →ₐ[k] CPA Q' k) hφ'
  have hx : x.IsGraded d d' := isGraded_dataOf _ hφ' hg
  have hxh : x.hom = (φ : CPA Q k →ₐ[k] CPA Q' k) := (eq_hom _ hφ').symm
  set y := dataOf (φ.symm : CPA Q' k →ₐ[k] CPA Q k) hψ
  set y' := gradedPart y d' d
  have key : y'.hom = (φ.symm : CPA Q' k →ₐ[k] CPA Q k) := by
    have h1 : (comp x y').hom = AlgHom.id k (CPA Q' k) := by
      rw [← id_hom]
      congr 1
      refine SubstData.ext (funext fun b => ?_)
      show x.hom (homComp d (d' b) (y.x b)) = arr b
      rw [hx.hom_homComp, hxh]
      show homComp d' (d' b) (φ (φ.symm (arr b))) = arr b
      rw [AlgEquiv.apply_symm_apply]
      exact (isHomog_arr b).homComp_eq
    refine AlgHom.ext fun f => φ.injective ?_
    have := congrArg (fun L => L f) h1
    simp only [comp_hom, AlgHom.comp_apply, AlgHom.id_apply] at this
    rw [hxh] at this
    show φ (y'.hom f) = φ (φ.symm f)
    rw [AlgEquiv.apply_symm_apply]
    exact this
  rw [← key]
  exact (isGraded_gradedPart y d' d).hom

end SubstData

end QuiverMutation.QP

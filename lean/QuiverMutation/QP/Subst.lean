import QuiverMutation.QP.CPA

/-!
# Substitutions: algebra homomorphisms of complete path algebras (DWZ I, Prop. 2.4)

A `SubstData Q Q' k` is a family `x a ∈ e_{hd a} 𝔪(Q') e_{tl a}` (one element for each arrow `a` of `Q`). It defines
the algebra homomorphism `x.hom : CPA Q k →ₐ[k] CPA Q' k` (`e_i ↦ e_i`, `a ↦ x a`), the evaluation of power series
at `x`. Results:
* `SubstData.eq_hom` (**automatic continuity**, DWZ §2 before Prop. 2.4): every `k`-algebra homomorphism fixing
  the idempotents `e_i` maps `𝔪` into `𝔪`, maps `𝔪ⁿ` into `𝔪ⁿ`, and equals the substitution of its values on arrows.
* `SubstData.comp_hom`: composition of substitutions.
* `SubstData.bijective_iff` (**DWZ Prop. 2.4**): a substitution is an isomorphism iff its linear part
  `lin x : Matrix Q.Arr Q'.Arr k` is invertible.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k]

/-- The data of a continuous `R`-algebra homomorphism `CPA Q k → CPA Q' k` [DWZ, Prop. 2.4]: the images of the
arrows, `x a ∈ e_{hd a} 𝔪 e_{tl a}`. -/
@[ext] structure SubstData (Q Q' : Quiv V) (k : Type) [Field k] where
  /-- The image of an arrow. -/
  x : Q.Arr → CPA Q' k
  mem : ∀ a, x a ∈ (M 1 : Submodule k (CPA Q' k))
  left : ∀ a, ev (Q.hd a) * x a = x a
  right : ∀ a, x a * ev (Q.tl a) = x a

namespace CPA

variable {Q : Quiv V}

lemma pow_mem_M {v : CPA Q k} (hv : v ∈ (M 1 : Submodule k (CPA Q k))) (n : ℕ) : v ^ n ∈ (M n : Submodule k _) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; simpa [Nat.add_comm] using mul_mem_M ih hv

lemma list_prod_mem_M (l : List (CPA Q k)) (hl : ∀ v ∈ l, v ∈ (M 1 : Submodule k (CPA Q k))) :
    l.prod ∈ (M l.length : Submodule k _) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.prod_cons, List.length_cons, Nat.add_comm]
    exact mul_mem_M (hl v (by simp)) (ih fun u hu => hl u (by simp [hu]))

lemma sum_mem_M {ι : Type*} (s : Finset ι) (f : ι → CPA Q k) {n : ℕ} (h : ∀ i ∈ s, f i ∈ (M n : Submodule k _)) :
    ∑ i ∈ s, f i ∈ (M n : Submodule k _) := Submodule.sum_mem _ h

lemma mem_M_one_iff {f : CPA Q k} : f ∈ (M 1 : Submodule k (CPA Q k)) ↔ ∀ l : V, f.coeff (Path.vtx l) = 0 := by
  constructor
  · intro h l; exact h _ (by simp)
  · intro h p hp
    have := Path.len_eq_zero (Nat.lt_one_iff.mp hp)
    rw [this]; exact h _

lemma corner_decomp (f : CPA Q k) : f = ∑ i, ∑ j, ev i * f * ev j := by
  calc f = (∑ i, ev i) * f * (∑ j, ev j) := by rw [← one_eq_sum_ev, one_mul, mul_one]
    _ = ∑ i, ∑ j, ev i * f * ev j := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]

lemma coeff_vtx_corner {i j : V} (hij : i ≠ j) (z : CPA Q k) (l : V) :
    (ev i * z * ev j).coeff (Path.vtx l) = 0 := by
  rw [coeff_mul_ev, coeff_ev_mul]
  simp only [Path.vtx]
  split_ifs with h1 h2 <;> first | rfl | (exfalso; exact hij (h2.symm.trans h1))

/-- Strip the path `p` from the left: `(stripL p f).coeff q = f.coeff (p q)`. -/
def stripL (p : Path Q) (f : CPA Q k) : CPA Q k :=
  ⟨fun q => if h : p.tl = q.hd then f.coeff (p.comp q h) else 0⟩

/-- Paths of length exactly `n`. -/
noncomputable def pathsEq (n : ℕ) : Finset (Path Q) := (Path.pathsLT (n + 1)).filter (fun p => p.len = n)

@[simp] lemma mem_pathsEq {n : ℕ} {p : Path Q} : p ∈ (pathsEq n : Finset (Path Q)) ↔ p.len = n := by
  simp [pathsEq]; omega

/-- Every element of `𝔪ⁿ` is a finite sum `Σ_{len p = n} p · g_p`. -/
lemma eq_sum_single_mul_stripL {n : ℕ} {f : CPA Q k} (hf : f ∈ (M n : Submodule k (CPA Q k))) :
    f = ∑ p ∈ pathsEq n, single p * stripL p f := by
  ext r
  simp only [coeff_sum, coeff_single_mul]
  by_cases hr : r.len < n
  · rw [hf r hr]; symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [mem_pathsEq] at hp
    rw [if_neg]; intro hc
    have := congrArg Path.len hc; rw [Path.len_take] at this; omega
  · push_neg at hr
    rw [Finset.sum_eq_single (r.take n)]
    · have hl : (r.take n).len = n := by rw [Path.len_take]; omega
      rw [hl, if_pos rfl, stripL]
      simp only
      rw [dif_pos (show (r.take n).tl = (r.drop n).hd from rfl), Path.comp_take_drop]
    · intro p hp hpn
      rw [mem_pathsEq] at hp
      rw [if_neg]; intro hc; apply hpn; rw [← hc, hp]
    · intro h; exfalso; apply h; rw [mem_pathsEq, Path.len_take]; omega

end CPA

namespace SubstData

variable {Q Q' Q'' : Quiv V} (x : SubstData Q Q' k)

/-- The image `x a₁ ⋯ x a_d` of a path (`e_i` for the path of length `0` at `i`). -/
def pathImg (p : Path Q) : CPA Q' k := ev p.hd * (p.w.map x.x).prod

lemma prod_mem (w : List Q.Arr) : (w.map x.x).prod ∈ (M w.length : Submodule k (CPA Q' k)) := by
  have := list_prod_mem_M (w.map x.x) (by simp only [List.mem_map]; rintro v ⟨a, -, rfl⟩; exact x.mem a)
  simpa using this

lemma pathImg_mem (p : Path Q) : x.pathImg p ∈ (M p.len : Submodule k (CPA Q' k)) :=
  mul_mem_M_left _ (x.prod_mem p.w)

lemma ev_mul_prod {i j : V} {w : List Q.Arr} (h : Q.IsPath i w j) :
    ev i * (w.map x.x).prod = (w.map x.x).prod * ev j := by
  induction w generalizing i with
  | nil => simp only [isPath_nil] at h; subst h; simp
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := h
    subst ha
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, x.left, mul_assoc, ← ih hw, ← mul_assoc, x.right]

lemma pathImg_mul (p q : Path Q) :
    x.pathImg p * x.pathImg q = if h : p.tl = q.hd then x.pathImg (p.comp q h) else 0 := by
  unfold pathImg
  rw [x.ev_mul_prod p.valid]
  have e : (p.w.map x.x).prod * ev p.tl * (ev q.hd * (q.w.map x.x).prod) =
      (p.w.map x.x).prod * (ev p.tl * ev q.hd) * (q.w.map x.x).prod := by noncomm_ring
  rw [e, ev_mul_ev]
  split_ifs with h
  · simp only [Path.comp_hd, Path.comp_w, List.map_append, List.prod_append]
    rw [← mul_assoc, x.ev_mul_prod p.valid]
  · simp

/-- The substitution as a linear map (coefficientwise a finite sum). -/
noncomputable def substFun (f : CPA Q k) : CPA Q' k :=
  ⟨fun q => ∑ p ∈ Path.pathsLT (q.len + 1), f.coeff p * (x.pathImg p).coeff q⟩

/-- The substitution as a linear map. -/
noncomputable def lin' : CPA Q k →ₗ[k] CPA Q' k where
  toFun := x.substFun
  map_add' f g := by ext q; simp [substFun, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by ext q; simp [substFun, Finset.mul_sum, mul_assoc]

lemma lin'_apply_coeff (f : CPA Q k) (q : Path Q') :
    (x.lin' f).coeff q = ∑ p ∈ Path.pathsLT (q.len + 1), f.coeff p * (x.pathImg p).coeff q := rfl

lemma lin'_single (p : Path Q) : x.lin' (single p) = x.pathImg p := by
  ext q
  rw [lin'_apply_coeff]
  simp only [coeff_single, ite_mul, one_mul, zero_mul]
  by_cases hp : p.len < q.len + 1
  · rw [Finset.sum_eq_single p]
    · simp
    · intro b _ hb; rw [if_neg hb]
    · intro h; exfalso; exact h (by simpa using hp)
  · rw [Finset.sum_eq_zero, x.pathImg_mem p q (by omega)]
    intro b hb; rw [if_neg]; rintro rfl; simp at hb; omega

lemma lin'_mem {n : ℕ} {f : CPA Q k} (hf : f ∈ (M n : Submodule k (CPA Q k))) :
    x.lin' f ∈ (M n : Submodule k (CPA Q' k)) := by
  intro q hq
  rw [lin'_apply_coeff]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Path.mem_pathsLT] at hp
  rw [hf p (by omega), zero_mul]

lemma cont : Cont x.lin' := fun N => ⟨N, fun _ hf => x.lin'_mem hf⟩

lemma lin'_mul (f g : CPA Q k) : x.lin' (f * g) = x.lin' f * x.lin' g := by
  have step1 : ∀ p : Path Q, ∀ g : CPA Q k, x.lin' (single p * g) = x.pathImg p * x.lin' g := by
    intro p
    have := eq_of_cont (L₁ := x.lin' ∘ₗ LinearMap.mulLeft k (single p))
      (L₂ := LinearMap.mulLeft k (x.pathImg p) ∘ₗ x.lin') (x.cont.comp (cont_mulLeft _))
      ((cont_mulLeft _).comp x.cont) (fun q => by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply]
        rw [single_mul_single, x.lin'_single, x.pathImg_mul]
        split_ifs <;> simp [x.lin'_single])
    intro g
    exact congrArg (fun L => L g) this
  have := eq_of_cont (L₁ := x.lin' ∘ₗ LinearMap.mulRight k g)
    (L₂ := LinearMap.mulRight k (x.lin' g) ∘ₗ x.lin') (x.cont.comp (cont_mulRight _))
    ((cont_mulRight _).comp x.cont) (fun p => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply]
      rw [step1, x.lin'_single])
  exact congrArg (fun L => L f) this

lemma lin'_ev (i : V) : x.lin' (ev i) = ev i := by
  rw [ev, x.lin'_single, pathImg]; simp [Path.vtx]

lemma lin'_one : x.lin' 1 = 1 := by
  rw [one_eq_sum_ev, map_sum]; simp only [x.lin'_ev]; exact one_eq_sum_ev.symm

/-- The substitution homomorphism `CPA Q k → CPA Q' k`, `e_i ↦ e_i`, `a ↦ x a` [DWZ, Prop. 2.4]. -/
noncomputable def hom : CPA Q k →ₐ[k] CPA Q' k :=
  AlgHom.ofLinearMap x.lin' x.lin'_one x.lin'_mul

@[simp] lemma hom_apply (f : CPA Q k) : x.hom f = x.lin' f := rfl

lemma hom_ev (i : V) : x.hom (ev i) = ev i := x.lin'_ev i

lemma hom_single (p : Path Q) : x.hom (single p) = x.pathImg p := x.lin'_single p

lemma hom_arr (a : Q.Arr) : x.hom (arr a) = x.x a := by
  rw [arr, hom_single, pathImg]; simp [Path.ofArr, x.left]

lemma hom_mem {n : ℕ} {f : CPA Q k} (hf : f ∈ (M n : Submodule k (CPA Q k))) :
    x.hom f ∈ (M n : Submodule k (CPA Q' k)) := x.lin'_mem hf

lemma cont_hom : Cont x.hom.toLinearMap := x.cont

/-- The identity substitution `a ↦ a`. -/
def id (Q : Quiv V) (k : Type) [Field k] : SubstData Q Q k where
  x := arr
  mem a := arr_mem_M_one a
  left a := ev_mul_arr a
  right a := arr_mul_ev a

lemma id_hom : (id Q k).hom = AlgHom.id k (CPA Q k) := by
  have := eq_of_cont (L₁ := (id Q k).hom.toLinearMap) (L₂ := LinearMap.id) (id Q k).cont_hom cont_id
    (fun p => by
      simp only [AlgHom.toLinearMap_apply, LinearMap.id_apply, hom_single, pathImg]
      exact ev_mul_prod_arr p)
  ext f : 1
  exact congrArg (fun L => L f) this

lemma pathImg_ofArr (a : Q.Arr) : x.pathImg (Path.ofArr a) = x.x a := by
  simp [pathImg, Path.ofArr, x.left]

/-- Two substitutions with the same homomorphism are equal. -/
lemma ext_of_hom {x y : SubstData Q Q' k} (h : x.hom = y.hom) : x = y :=
  SubstData.ext (funext fun a => by rw [← x.hom_arr, ← y.hom_arr, h])

/-! ### Automatic continuity -/

section AutoCont

variable (ψ : CPA Q k →ₐ[k] CPA Q' k) (hψ : ∀ i, ψ (ev i) = ev i)
include hψ

/-- DWZ §2 (before Prop. 2.4): an algebra homomorphism fixing the `e_i` maps `𝔪` into `𝔪`. -/
lemma map_M_one {y : CPA Q k} (hy : y ∈ (M 1 : Submodule k (CPA Q k))) : ψ y ∈ (M 1 : Submodule k (CPA Q' k)) := by
  rw [corner_decomp y, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_mul, map_mul, hψ, hψ, mem_M_one_iff]
  intro l
  by_cases hij : i = j
  swap
  · exact coeff_vtx_corner hij _ l
  subst hij
  by_cases hli : l = i
  swap
  · rw [coeff_mul_ev, coeff_ev_mul]; simp [Path.vtx, hli]
  subst hli
  by_contra hc
  set c := (ev l * ψ y * ev l).coeff (Path.vtx l) with hcdef
  set u : CPA Q k := ev l * y * ev l with hu
  have huM : u ∈ (M 1 : Submodule k (CPA Q k)) := mul_mem_M_right _ (mul_mem_M_left _ hy)
  set v : CPA Q k := c⁻¹ • u with hv
  have hvM : v ∈ (M 1 : Submodule k (CPA Q k)) := Submodule.smul_mem _ _ huM
  have hevu : ev l * v = v := by
    rw [hv, mul_smul_comm, hu, ← mul_assoc, ← mul_assoc, ev_mul_self]
  have htel : ∀ N, (ev l - v) * ∑ n ∈ range (N + 1), v ^ n = ev l - v ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have e1 : ev l * v ^ (N + 1) = v ^ (N + 1) := by rw [pow_succ', ← mul_assoc, hevu]
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, e1, ← pow_succ']
      abel
  have hw : (ev l - v) * sumSeq (fun n => v ^ n) = ev l := by
    refine eq_of_forall_mem_M fun N => ?_
    have h1 := sumSeq_sub_mem (f := fun n => v ^ n) (fun n => pow_mem_M hvM n) (N + 1)
    have e : (ev l - v) * sumSeq (fun n => v ^ n) - ev l =
        (ev l - v) * (sumSeq (fun n => v ^ n) - ∑ n ∈ range (N + 1), v ^ n) - v ^ (N + 1) := by
      rw [mul_sub, htel]; abel
    rw [e]
    exact M_anti (Nat.le_succ N) (Submodule.sub_mem _ (mul_mem_M_left _ h1) (pow_mem_M hvM _))
  have hψw := congrArg (fun f => (ψ f).coeff (Path.vtx l)) hw
  simp only at hψw
  have hev : (ev l : CPA Q' k).coeff (Path.vtx l) = 1 := by simp [ev]
  have hψv : (ψ (ev l - v)).coeff (Path.vtx l) = 0 := by
    rw [map_sub, hψ, hv, map_smul, hu, map_mul, map_mul, hψ, coeff_sub, coeff_smul, hev, ← hcdef,
      inv_mul_cancel₀ hc, sub_self]
  rw [map_mul, coeff_mul_vtx, hψv, zero_mul, hψ, hev] at hψw
  exact zero_ne_one hψw

/-- An algebra homomorphism fixing the `e_i` maps `𝔪ⁿ` into `𝔪ⁿ` (hence is continuous). -/
lemma map_M {n : ℕ} {f : CPA Q k} (hf : f ∈ (M n : Submodule k (CPA Q k))) :
    ψ f ∈ (M n : Submodule k (CPA Q' k)) := by
  rw [eq_sum_single_mul_stripL hf, map_sum]
  refine Submodule.sum_mem _ fun p hp => ?_
  rw [mem_pathsEq] at hp
  rw [map_mul]
  refine mul_mem_M_right _ ?_
  rw [← ev_mul_prod_arr p, map_mul, hψ, map_list_prod, List.map_map]
  refine mul_mem_M_left _ ?_
  have := list_prod_mem_M (p.w.map (ψ ∘ arr)) (by
    simp only [List.mem_map, Function.comp_apply]
    rintro v ⟨a, -, rfl⟩
    exact map_M_one ψ hψ (arr_mem_M_one a))
  have hp' : p.w.length = n := hp
  rw [← hp']
  simpa using this

lemma cont_of_fix : Cont ψ.toLinearMap := fun N => ⟨N, fun _ hf => map_M ψ hψ hf⟩

/-- The arrow data of an algebra homomorphism fixing the `e_i`. -/
noncomputable def dataOf : SubstData Q Q' k where
  x a := ψ (arr a)
  mem a := map_M_one ψ hψ (arr_mem_M_one a)
  left a := by rw [← hψ, ← map_mul, ev_mul_arr]
  right a := by rw [← hψ, ← map_mul, arr_mul_ev]

/-- **Automatic continuity** (DWZ §2, argument preceding Prop. 2.4): every `k`-algebra homomorphism
`CPA Q k → CPA Q' k` fixing the idempotents `e_i` is the substitution of its values on the arrows. -/
theorem eq_hom : ψ = (dataOf ψ hψ).hom := by
  have := eq_of_cont (L₁ := ψ.toLinearMap) (L₂ := (dataOf ψ hψ).hom.toLinearMap) (cont_of_fix ψ hψ)
    (dataOf ψ hψ).cont_hom (fun p => by
      simp only [AlgHom.toLinearMap_apply, hom_single, pathImg]
      rw [← ev_mul_prod_arr p, map_mul, hψ, map_list_prod, List.map_map]; rfl)
  ext f : 1
  exact congrArg (fun L => L f) this

end AutoCont

/-- Algebra homomorphisms fixing the `e_i` are determined by their values on arrows. -/
theorem alg_ext {ψ₁ ψ₂ : CPA Q k →ₐ[k] CPA Q' k} (h₁ : ∀ i, ψ₁ (ev i) = ev i) (h₂ : ∀ i, ψ₂ (ev i) = ev i)
    (h : ∀ a, ψ₁ (arr a) = ψ₂ (arr a)) : ψ₁ = ψ₂ := by
  rw [eq_hom ψ₁ h₁, eq_hom ψ₂ h₂]
  congr 1
  exact SubstData.ext (funext h)

/-! ### Composition -/

/-- The composite substitution `a ↦ y.hom (x a)`. -/
noncomputable def comp (y : SubstData Q' Q'' k) (x : SubstData Q Q' k) : SubstData Q Q'' k where
  x a := y.hom (x.x a)
  mem a := y.hom_mem (x.mem a)
  left a := by rw [← y.hom_ev, ← map_mul, x.left]
  right a := by rw [← y.hom_ev, ← map_mul, x.right]

theorem comp_hom (y : SubstData Q' Q'' k) (x : SubstData Q Q' k) : (comp y x).hom = y.hom.comp x.hom :=
  alg_ext (comp y x).hom_ev (fun i => by simp only [AlgHom.comp_apply]; rw [x.hom_ev, y.hom_ev])
    (fun a => by simp only [AlgHom.comp_apply, hom_arr]; rfl)

/-! ### The linear part and DWZ Prop. 2.4 -/

/-- The linear part `φ⁽¹⁾` of a substitution: `linPart a b` = coefficient of the arrow `b` in `x a`. -/
def linPart : Matrix Q.Arr Q'.Arr k := fun a b => (x.x a).coeff (Path.ofArr b)

lemma sum_pathsLT_two (F : Path Q → k) (hF : ∀ i, F (Path.vtx i) = 0) :
    ∑ p ∈ Path.pathsLT 2, F p = ∑ b, F (Path.ofArr b) := by
  symm
  rw [← Finset.sum_image (f := F) (g := Path.ofArr) (fun a _ b _ h => Path.ofArr_injective h)]
  apply Finset.sum_subset
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨a, rfl⟩ := hp
    simp
  · intro p hp hnot
    rw [Path.mem_pathsLT] at hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h0 | h1
    · rw [Path.len_eq_zero (Nat.lt_one_iff.mp h0)]; exact hF _
    · obtain ⟨a, rfl⟩ := Path.eq_ofArr_of_len_one h1
      exact absurd (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩) hnot

lemma linPart_comp (y : SubstData Q' Q'' k) (x : SubstData Q Q' k) :
    (comp y x).linPart = x.linPart * y.linPart := by
  ext a c
  simp only [linPart, comp, Matrix.mul_apply, hom_apply, lin'_apply_coeff, Path.len_ofArr]
  rw [sum_pathsLT_two]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [y.pathImg_ofArr]
  · intro i; rw [x.mem a _ (by simp), zero_mul]

lemma linPart_id : (id Q k).linPart = 1 := by
  ext a b
  simp only [linPart, id, coeff_arr_ofArr, Matrix.one_apply]

/-- Block structure of the linear part: `linPart a b ≠ 0` only if `a, b` are parallel. -/
lemma linPart_block {a : Q.Arr} {b : Q'.Arr} (h : x.linPart a b ≠ 0) :
    Q'.hd b = Q.hd a ∧ Q'.tl b = Q.tl a := by
  simp only [linPart] at h
  constructor
  · by_contra hc
    apply h
    rw [← x.left a, coeff_ev_mul, if_neg]; exact hc
  · by_contra hc
    apply h
    rw [← x.right a, coeff_mul_ev, if_neg]; exact hc

/-- A substitution is *unitriangular* if `x a - a ∈ 𝔪²` for all arrows (DWZ Def. 2.5). -/
def IsUnitri (x : SubstData Q Q k) : Prop := ∀ a, x.x a - arr a ∈ (M 2 : Submodule k (CPA Q k))

lemma isUnitri_of_linPart {x : SubstData Q Q k} (h : x.linPart = 1) : x.IsUnitri := by
  intro a p hp
  rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h0 | h1
  · rw [Path.len_eq_zero (Nat.lt_one_iff.mp h0), coeff_sub, x.mem a _ (by simp),
      arr_mem_M_one a _ (by simp), sub_zero]
  · obtain ⟨b, rfl⟩ := Path.eq_ofArr_of_len_one h1
    have := congrFun (congrFun h a) b
    simp only [linPart, Matrix.one_apply] at this
    rw [coeff_sub, this, coeff_arr_ofArr, sub_self]

lemma prod_sub_prod_mem (x y : Q.Arr → CPA Q' k) (hx : ∀ a, x a ∈ (M 1 : Submodule k (CPA Q' k)))
    (hy : ∀ a, y a ∈ (M 1 : Submodule k (CPA Q' k))) (hxy : ∀ a, x a - y a ∈ (M 2 : Submodule k (CPA Q' k)))
    (w : List Q.Arr) : (w.map x).prod - (w.map y).prod ∈ (M (w.length + 1) : Submodule k (CPA Q' k)) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have e : x a * (w.map x).prod - y a * (w.map y).prod =
        (x a - y a) * (w.map x).prod + y a * ((w.map x).prod - (w.map y).prod) := by noncomm_ring
    rw [e]
    have hP : (w.map x).prod ∈ (M w.length : Submodule k (CPA Q' k)) := by
      have := list_prod_mem_M (w.map x) (by simp only [List.mem_map]; rintro v ⟨b, -, rfl⟩; exact hx b)
      simpa using this
    refine Submodule.add_mem _ ?_ ?_
    · exact M_anti (by omega) (mul_mem_M (hxy a) hP)
    · exact M_anti (by omega) (mul_mem_M (hy a) ih)

/-- A unitriangular substitution moves `𝔪ⁿ` only by `𝔪ⁿ⁺¹` ([DWZ, (2.5)] for depth 1). -/
lemma unitri_approx {x : SubstData Q Q k} (hx : x.IsUnitri) {n : ℕ} {f : CPA Q k}
    (hf : f ∈ (M n : Submodule k (CPA Q k))) : x.hom f - f ∈ (M (n + 1) : Submodule k (CPA Q k)) := by
  intro q hq
  rw [coeff_sub, hom_apply, lin'_apply_coeff]
  have hD : ∀ p : Path Q, x.pathImg p - single p ∈ (M (p.len + 1) : Submodule k (CPA Q k)) := by
    intro p
    rw [pathImg, ← ev_mul_prod_arr p, ← mul_sub]
    exact mul_mem_M_left _ (prod_sub_prod_mem x.x arr x.mem arr_mem_M_one hx p.w)
  have e : ∀ p ∈ Path.pathsLT (q.len + 1),
      f.coeff p * (x.pathImg p).coeff q = f.coeff p * (single p).coeff q := by
    intro p _
    by_cases hpn : p.len < n
    · rw [hf p hpn, zero_mul, zero_mul]
    · have := hD p q (by omega)
      rw [coeff_sub, sub_eq_zero] at this
      rw [this]
  rw [Finset.sum_congr rfl e]
  simp only [coeff_single, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- Successive approximation: a linear map moving `𝔪ⁿ` only by `𝔪ⁿ⁺¹` is bijective. -/
theorem bijective_of_approx (L : CPA Q k →ₗ[k] CPA Q k)
    (h : ∀ n f, f ∈ (M n : Submodule k (CPA Q k)) → L f - f ∈ (M (n + 1) : Submodule k (CPA Q k))) :
    Function.Bijective L := by
  have hLM : ∀ n f, f ∈ (M n : Submodule k (CPA Q k)) → L f ∈ (M n : Submodule k (CPA Q k)) := by
    intro n f hf
    have := Submodule.add_mem _ (M_anti (Nat.le_succ n) (h n f hf)) hf
    simpa using this
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    have hall : ∀ n, f ∈ (M n : Submodule k (CPA Q k)) := by
      intro n
      induction n with
      | zero => exact mem_M_zero f
      | succ n ih =>
        have := h n f ih
        rw [hf, zero_sub] at this
        simpa using (M (n + 1) : Submodule k (CPA Q k)).neg_mem this
    exact eq_of_forall_mem_M (fun n => by simpa using hall n)
  · intro g
    let F : ℕ → CPA Q k := fun n => Nat.rec 0 (fun _ fn => fn + (g - L fn)) n
    have hF0 : F 0 = 0 := rfl
    have hFs : ∀ n, F (n + 1) = F n + (g - L (F n)) := fun n => rfl
    have hF : ∀ n, g - L (F n) ∈ (M n : Submodule k (CPA Q k)) := by
      intro n
      induction n with
      | zero => exact mem_M_zero _
      | succ n ih =>
        rw [hFs, map_add]
        have e : g - (L (F n) + L (g - L (F n))) = -(L (g - L (F n)) - (g - L (F n))) := by abel
        rw [e]
        exact (M (n + 1) : Submodule k (CPA Q k)).neg_mem (h n _ ih)
    let G : ℕ → CPA Q k := fun n => F (n + 1)
    have hG : ∀ n, G (n + 1) - G n ∈ (M (n + 1) : Submodule k (CPA Q k)) := by
      intro n
      show F (n + 2) - F (n + 1) ∈ _
      rw [hFs (n + 1), add_sub_cancel_left]
      exact hF (n + 1)
    refine ⟨limSeq G, eq_of_forall_mem_M fun n => ?_⟩
    have h1 := limSeq_sub_mem hG n
    have h2 := hF (n + 1)
    have e : L (limSeq G) - g = L (limSeq G - G n) - (g - L (G n)) := by rw [map_sub]; abel
    rw [e]
    exact M_anti (Nat.le_succ n) (Submodule.sub_mem _ (hLM _ _ h1) h2)

theorem bijective_of_unitri {x : SubstData Q Q k} (hx : x.IsUnitri) : Function.Bijective x.hom :=
  bijective_of_approx x.hom.toLinearMap (fun _ _ hf => unitri_approx hx hf)

/-- The change of arrows `b ↦ Σ_a N b a • a` given by a matrix with the block structure. -/
noncomputable def ofMatrix (N : Matrix Q'.Arr Q.Arr k)
    (hN : ∀ b a, N b a ≠ 0 → Q.hd a = Q'.hd b ∧ Q.tl a = Q'.tl b) : SubstData Q' Q k where
  x b := ∑ a, N b a • arr a
  mem b := Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (arr_mem_M_one a)
  left b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_smul_comm]
    by_cases h : N b a = 0
    · simp [h]
    · rw [← (hN b a h).1, ev_mul_arr]
  right b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_mul_assoc]
    by_cases h : N b a = 0
    · simp [h]
    · rw [← (hN b a h).2, arr_mul_ev]

lemma linPart_ofMatrix (N : Matrix Q'.Arr Q.Arr k)
    (hN : ∀ b a, N b a ≠ 0 → Q.hd a = Q'.hd b ∧ Q.tl a = Q'.tl b) : (ofMatrix N hN).linPart = N := by
  ext b c
  simp only [linPart, ofMatrix, coeff_sum, coeff_smul, coeff_arr_ofArr, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']; simp

/-- **DWZ Prop. 2.4** ("if"): a substitution whose linear part is invertible is an isomorphism. -/
theorem bijective_of_linPart {N : Matrix Q'.Arr Q.Arr k} (h1 : x.linPart * N = 1) (h2 : N * x.linPart = 1) :
    Function.Bijective x.hom := by
  -- block structure of the inverse
  have hN : ∀ b a, N b a ≠ 0 → Q.hd a = Q'.hd b ∧ Q.tl a = Q'.tl b := by
    intro b a hba
    let τ : Q.Arr → V × V := fun a => (Q.hd a, Q.tl a)
    let τ' : Q'.Arr → V × V := fun b => (Q'.hd b, Q'.tl b)
    let D : Matrix Q.Arr Q.Arr k := Matrix.diagonal fun a' => if τ a' = τ a then 1 else 0
    let D' : Matrix Q'.Arr Q'.Arr k := Matrix.diagonal fun b' => if τ' b' = τ a then 1 else 0
    have hDL : D * x.linPart = x.linPart * D' := by
      ext a' b'
      simp only [D, D', Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hz : x.linPart a' b' = 0
      · simp [hz]
      · obtain ⟨e1, e2⟩ := x.linPart_block hz
        have : τ' b' = τ a' := by simp [τ, τ', e1, e2]
        rw [this, mul_comm]
    have hND : N * D = D' * N := by
      calc N * D = N * D * (x.linPart * N) := by rw [h1, Matrix.mul_one]
        _ = N * (D * x.linPart) * N := by simp only [Matrix.mul_assoc]
        _ = N * (x.linPart * D') * N := by rw [hDL]
        _ = (N * x.linPart) * D' * N := by simp only [Matrix.mul_assoc]
        _ = D' * N := by rw [h2, Matrix.one_mul]
    by_contra hc
    have hne : τ' b ≠ τ a := by
      intro he; apply hc; simp only [τ, τ', Prod.mk.injEq] at he; exact ⟨he.1.symm, he.2.symm⟩
    have := congrFun (congrFun hND b) a
    simp only [D, D', Matrix.mul_diagonal, Matrix.diagonal_mul, if_neg hne, zero_mul] at this
    simp at this
    exact hba this
  set y := ofMatrix N hN
  have hy : y.linPart = N := linPart_ofMatrix N hN
  have hxy : (comp x y).IsUnitri := isUnitri_of_linPart (by rw [linPart_comp, hy, h2])
  have hyx : (comp y x).IsUnitri := isUnitri_of_linPart (by rw [linPart_comp, hy, h1])
  have b1 := bijective_of_unitri hxy
  have b2 := bijective_of_unitri hyx
  rw [comp_hom] at b1 b2
  exact ⟨fun f g hfg => b2.1 (by simp only [AlgHom.comp_apply, hfg]),
    fun g => by obtain ⟨f, hf⟩ := b1.2 g; exact ⟨y.hom f, hf⟩⟩

/-- **DWZ Prop. 2.4** ("only if"): if a substitution is an isomorphism, its linear part is invertible. -/
theorem linPart_inv_of_bijective (hx : Function.Bijective x.hom) :
    ∃ N : Matrix Q'.Arr Q.Arr k, x.linPart * N = 1 ∧ N * x.linPart = 1 := by
  set e := AlgEquiv.ofBijective x.hom hx
  have he : ∀ i, (e.symm : CPA Q' k →ₐ[k] CPA Q k) (ev i) = ev i := by
    intro i
    apply e.injective
    show e (e.symm (ev i)) = e (ev i)
    rw [AlgEquiv.apply_symm_apply]
    exact (x.hom_ev i).symm
  set y := dataOf (e.symm : CPA Q' k →ₐ[k] CPA Q k) he
  have hyh : y.hom = (e.symm : CPA Q' k →ₐ[k] CPA Q k) := (eq_hom _ he).symm
  refine ⟨y.linPart, ?_, ?_⟩
  · have : comp y x = id Q k := by
      apply ext_of_hom
      rw [comp_hom, hyh, id_hom]
      refine AlgHom.ext fun f => ?_
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      exact e.symm_apply_apply f
    rw [← linPart_comp, this, linPart_id]
  · have : comp x y = id Q' k := by
      apply ext_of_hom
      rw [comp_hom, hyh, id_hom]
      refine AlgHom.ext fun f => ?_
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      exact e.apply_symm_apply f
    rw [← linPart_comp, this, linPart_id]

/-- **DWZ Prop. 2.4.** A substitution is an isomorphism iff its linear part is invertible. -/
theorem bijective_iff : Function.Bijective x.hom ↔
    ∃ N : Matrix Q'.Arr Q.Arr k, x.linPart * N = 1 ∧ N * x.linPart = 1 :=
  ⟨x.linPart_inv_of_bijective, fun ⟨_, h1, h2⟩ => x.bijective_of_linPart h1 h2⟩

end SubstData

end QuiverMutation.QP

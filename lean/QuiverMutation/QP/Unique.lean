import QuiverMutation.QP.Trace

/-!
# Uniqueness of the reduced part (DWZ I, Props 4.10, 4.9; Lemma 4.11)

* `jac_eq_of_sq` (**DWZ Prop. 4.10(1)**): if `S` is reduced and `S' ~ S + y` with `y` in the closure of `J(S)²`, then
  `J(S') = J(S)`.
* `theta_mem_W` (**DWZ Lemma 4.11**, in the form used in the proof of Prop. 4.10): for a unitriangular substitution
  `φ(a) = a + b_a` with `b_a ∈ 𝔪^{n+1} ∩ J(S)`, `φ(S) - S - Σ b_a ∂_a S ∈ (𝔪^{n+2} ∩ J) ∂S + {𝒜, 𝒜}`.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k]

namespace CPA

variable {Q : Quiv V}

lemma isCorner_cder (a : Q.Arr) (S : CPA Q k) : IsCorner (Q.tl a) (Q.hd a) (cder a S) := by
  intro q hq
  rw [coeff_cder] at hq
  split_ifs at hq with h
  · exact ⟨h.1.symm, h.2⟩
  · exact absurd rfl hq

lemma cder_mem_M_of {n : ℕ} {S : CPA Q k} (hS : S ∈ (M (n + 1) : Submodule k (CPA Q k))) (a : Q.Arr) :
    cder a S ∈ (M n : Submodule k (CPA Q k)) := cder_mem_M hS

/-- `J(S) ⊆ 𝔪²` for `S ∈ 𝔪³`. -/
lemma jac_le_M {n : ℕ} {S : CPA Q k} (hS : S ∈ (M (n + 1) : Submodule k (CPA Q k))) {v : CPA Q k}
    (hv : v ∈ jac S) : v ∈ (M n : Submodule k (CPA Q k)) := by
  rw [jac, mem_clIdeal] at hv
  have hsub : (TwoSidedIdeal.span (Set.range fun a => cder a S) : Set (CPA Q k)) ⊆
      ((M n : Submodule k (CPA Q k)) : Set (CPA Q k)) := by
    intro u hu
    induction hu using TwoSidedIdeal.span_induction with
    | mem u hu => obtain ⟨a, rfl⟩ := hu; exact cder_mem_M hS
    | zero => exact Submodule.zero_mem _
    | add u u' _ _ h h' => exact Submodule.add_mem _ h h'
    | neg u _ h => exact Submodule.neg_mem _ h
    | left_absorb c u _ h => exact mul_mem_M_left _ h
    | right_absorb c u _ h => exact mul_mem_M_right _ h
  exact isClosedSet_M n (cl_mono hsub hv)

/-- The products of elements of `J`. -/
def sqSet (J : TwoSidedIdeal (CPA Q k)) : Set (CPA Q k) := {z | ∃ x ∈ J, ∃ y ∈ J, z = x * y}

/-- `K = cl (𝔪 J + J 𝔪)`. -/
def Ksp (J : TwoSidedIdeal (CPA Q k)) : Submodule k (CPA Q k) :=
  clSub (Submodule.span k ({z | ∃ u ∈ (M 1 : Submodule k (CPA Q k)), ∃ v ∈ J, z = u * v} ∪
    {z | ∃ u ∈ (M 1 : Submodule k (CPA Q k)), ∃ v ∈ J, z = v * u}))

lemma boxD_mem_Ksp (J : TwoSidedIdeal (CPA Q k)) (a : Q.Arr) {x z : CPA Q k}
    (hx : x ∈ (M 2 : Submodule k (CPA Q k))) (hz : z ∈ J) : boxD a x z ∈ Ksp J := by
  intro n
  refine ⟨boxD a (trunc (n + 1) x) z, ?_, ?_⟩
  · simp only [boxD, trunc, map_sum, map_smul]
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases hx0 : x.coeff p = 0
    · rw [hx0, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ?_
    have hlen : 2 ≤ p.len := by by_contra h; exact hx0 (hx p (by omega))
    rw [← boxD, boxD_single]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [mem_range] at hi
    split_ifs
    · by_cases hi' : i + 1 < p.len
      · refine Submodule.subset_span (Or.inl ⟨single (p.drop (i + 1)), ?_, z * single (p.take i),
          J.mul_mem_right _ _ hz, by rw [mul_assoc]⟩)
        exact M_anti (by rw [Path.len_drop]; omega) (single_mem_M _)
      · refine Submodule.subset_span (Or.inr ⟨single (p.take i), ?_, single (p.drop (i + 1)) * z,
          J.mul_mem_left _ _ hz, rfl⟩)
        exact M_anti (by rw [Path.len_take]; omega) (single_mem_M _)
    · exact Submodule.zero_mem _
  · rw [boxD, boxD, ← map_sub]
    exact extLin_mem (sub_trunc_mem (n + 1) x)

lemma _root_.TwoSidedIdeal.smul_mem_aux (J : TwoSidedIdeal (CPA Q k)) (c : k) {x : CPA Q k} (hx : x ∈ J) :
    c • x ∈ J := by
  rw [smul_eq_mul_algebraMap']; exact J.mul_mem_left _ _ hx

/-- A two-sided ideal as a `k`-submodule. -/
def idealSub (J : TwoSidedIdeal (CPA Q k)) : Submodule k (CPA Q k) where
  carrier := J
  add_mem' := J.add_mem
  zero_mem' := J.zero_mem
  smul_mem' c x hx := by rw [smul_eq_mul_algebraMap']; exact J.mul_mem_left _ _ hx

lemma Ksp_le (J : TwoSidedIdeal (CPA Q k)) (hJ : IsClosedSet (J : Set (CPA Q k))) {w : CPA Q k}
    (hw : w ∈ Ksp J) : w ∈ J := by
  have hspan : Submodule.span k ({z | ∃ u ∈ (M 1 : Submodule k (CPA Q k)), ∃ v ∈ J, z = u * v} ∪
      {z | ∃ u ∈ (M 1 : Submodule k (CPA Q k)), ∃ v ∈ J, z = v * u}) ≤ idealSub J := by
    rw [Submodule.span_le]
    rintro z (⟨u, -, v, hv, rfl⟩ | ⟨u, -, v, hv, rfl⟩)
    · exact J.mul_mem_left _ _ hv
    · exact J.mul_mem_right _ _ hv
  exact hJ (cl_mono hspan hw)

lemma cder_sq_mem {S : CPA Q k} (hS : S ∈ (M 3 : Submodule k (CPA Q k))) (a : Q.Arr) {y : CPA Q k}
    (hy : y ∈ cl (Submodule.span k (sqSet (jac S)) : Set (CPA Q k))) : cder a y ∈ Ksp (jac S) := by
  have hspan : Submodule.span k (sqSet (jac S)) ≤ (Ksp (jac S)).comap (cderLin a) := by
    rw [Submodule.span_le]
    rintro z ⟨x, hx, w, hw, rfl⟩
    show cder a (x * w) ∈ Ksp (jac S)
    rw [cder_mul]
    exact Submodule.add_mem _ (boxD_mem_Ksp _ a (jac_le_M hS hx) hw) (boxD_mem_Ksp _ a (jac_le_M hS hw) hx)
  have h1 := (cont_cder a).map_cl hy
  have h2 : (cderLin a : CPA Q k →ₗ[k] CPA Q k) '' (Submodule.span k (sqSet (jac S)) : Set (CPA Q k)) ⊆
      ((Ksp (jac S) : Submodule k (CPA Q k)) : Set (CPA Q k)) := by
    rintro _ ⟨u, hu, rfl⟩; exact hspan hu
  have h3 := cl_mono h2 h1
  show cder a y ∈ cl _
  rw [← cl_cl]; exact h3

/-- The two-sided ideal `J' + 𝔪ⁿ` (closed). -/
def addMIdeal (J : TwoSidedIdeal (CPA Q k)) (n : ℕ) : TwoSidedIdeal (CPA Q k) :=
  TwoSidedIdeal.mk' {v | ∃ v' ∈ J, v - v' ∈ (M n : Submodule k (CPA Q k))} ⟨0, J.zero_mem, by simp⟩
    (fun {x y} ⟨x', hx', hx⟩ ⟨y', hy', hy⟩ => ⟨x' + y', J.add_mem hx' hy', by
      have := Submodule.add_mem _ hx hy; rw [← sub_add_sub_comm]; exact this⟩)
    (fun {x} ⟨x', hx', hx⟩ => ⟨-x', J.neg_mem hx', by rw [neg_sub_neg]; have := Submodule.neg_mem _ hx; simpa using this⟩)
    (fun {x y} ⟨y', hy', hy⟩ => ⟨x * y', J.mul_mem_left _ _ hy', by rw [← mul_sub]; exact mul_mem_M_left _ hy⟩)
    (fun {x y} ⟨x', hx', hx⟩ => ⟨x' * y, J.mul_mem_right _ _ hx', by rw [← sub_mul]; exact mul_mem_M_right _ hx⟩)

lemma mem_addMIdeal {J : TwoSidedIdeal (CPA Q k)} {n : ℕ} {v : CPA Q k} :
    v ∈ addMIdeal J n ↔ ∃ v' ∈ J, v - v' ∈ (M n : Submodule k (CPA Q k)) := by
  simp [addMIdeal, TwoSidedIdeal.mem_mk']

lemma isClosedSet_addMIdeal (J : TwoSidedIdeal (CPA Q k)) (n : ℕ) :
    IsClosedSet (addMIdeal J n : Set (CPA Q k)) := by
  intro v hv
  obtain ⟨w, hw, h1⟩ := hv n
  rw [SetLike.mem_coe, mem_addMIdeal] at hw ⊢
  obtain ⟨w', hw', h2⟩ := hw
  exact ⟨w', hw', by have := Submodule.add_mem _ h1 h2; simpa using this⟩

/-- Membership in a closed two-sided ideal containing the generators of `J(S)`. -/
lemma jac_le_of {S : CPA Q k} {I : TwoSidedIdeal (CPA Q k)} (hI : IsClosedSet (I : Set (CPA Q k)))
    (h : ∀ a, cder a S ∈ I) {v : CPA Q k} (hv : v ∈ jac S) : v ∈ I := by
  rw [jac, mem_clIdeal] at hv
  have : TwoSidedIdeal.span (Set.range fun a => cder a S) ≤ I :=
    TwoSidedIdeal.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact h a)
  exact hI (cl_mono this hv)

lemma isClosedSet_jac (S : CPA Q k) : IsClosedSet (jac S : Set (CPA Q k)) := isClosedSet_clIdeal _

/-- **DWZ Prop. 4.10(1)**: if `S ∈ 𝔪³` and `S'` is cyclically equivalent to `S + y` with `y` in the closure of
`J(S)²`, then `J(S') = J(S)`. -/
theorem jac_eq_of_sq {S S' y : CPA Q k} (hS : S ∈ (M 3 : Submodule k (CPA Q k)))
    (hy : y ∈ cl (Submodule.span k (sqSet (jac S)) : Set (CPA Q k))) (h : CycEquiv S' (S + y)) (v : CPA Q k) :
    v ∈ jac S' ↔ v ∈ jac S := by
  have hcd : ∀ a, cder a S' = cder a S + cder a y := fun a => by rw [cder_eq_of_cycEquiv h, cder_add]
  constructor
  · intro hv
    refine jac_le_of (isClosedSet_jac S) (fun a => ?_) hv
    rw [hcd]
    exact (jac S).add_mem (cder_mem_jac S a) (Ksp_le _ (isClosedSet_jac S) (cder_sq_mem hS a hy))
  · intro hv
    have hall : ∀ n, ∀ w ∈ jac S, ∃ w' ∈ jac S', w - w' ∈ (M n : Submodule k (CPA Q k)) := by
      intro n
      induction n with
      | zero => intro w _; exact ⟨0, (jac S').zero_mem, mem_M_zero _⟩
      | succ n ih =>
        intro w hw
        rw [← mem_addMIdeal]
        refine jac_le_of (isClosedSet_addMIdeal _ _) (fun a => ?_) hw
        have hK : cder a y ∈ addMIdeal (jac S') (n + 1) := by
          have hK0 := cder_sq_mem hS a hy
          have hspan : Submodule.span k ({z | ∃ u ∈ (M 1 : Submodule k (CPA Q k)), ∃ v ∈ jac S, z = u * v} ∪
              {z | ∃ u ∈ (M 1 : Submodule k (CPA Q k)), ∃ v ∈ jac S, z = v * u}) ≤ idealSub (addMIdeal (jac S') (n + 1)) := by
            rw [Submodule.span_le]
            rintro z (⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
            · obtain ⟨v', hv', hvv⟩ := ih v hv
              show u * v ∈ addMIdeal (jac S') (n + 1)
              rw [mem_addMIdeal]
              exact ⟨u * v', (jac S').mul_mem_left _ _ hv', by
                rw [← mul_sub]; have := mul_mem_M hu hvv; rwa [Nat.add_comm] at this⟩
            · obtain ⟨v', hv', hvv⟩ := ih v hv
              show v * u ∈ addMIdeal (jac S') (n + 1)
              rw [mem_addMIdeal]
              exact ⟨v' * u, (jac S').mul_mem_right _ _ hv', by rw [← sub_mul]; exact mul_mem_M hvv hu⟩
          exact isClosedSet_addMIdeal _ _ (cl_mono hspan hK0)
        have e : cder a S = cder a S' - cder a y := by rw [hcd]; abel
        rw [e]
        refine (addMIdeal (jac S') (n + 1)).sub_mem ?_ hK
        rw [mem_addMIdeal]; exact ⟨_, cder_mem_jac S' a, by simp⟩
    exact isClosedSet_jac S' fun n => by obtain ⟨w', hw', h⟩ := hall n v hv; exact ⟨w', hw', h⟩

/-! ### Lemma 4.11 -/

lemma single_take_drop_one {p : Path Q} {c : Q.Arr} (hc : p.take 1 = Path.ofArr c) :
    (single p : CPA Q k) = arr c * single (p.drop 1) := by
  have := single_mul_single_eq (k := k) (show (p.take 1).tl = (p.drop 1).hd from rfl)
  rw [Path.comp_take_drop] at this
  rw [← this, hc, arr]

lemma pathImg_sub_single (x : SubstData Q Q k) : ∀ (n : ℕ) (p : Path Q), p.len = n →
    x.pathImg p - single p = ∑ i ∈ range p.len, ∑ c, if (p.drop i).take 1 = Path.ofArr c then
      x.pathImg (p.take i) * (x.x c - arr c) * single (p.drop (i + 1)) else 0 := by
  intro n
  induction n with
  | zero =>
    intro p hp
    rw [hp, Finset.range_zero, Finset.sum_empty, Path.len_eq_zero hp]
    simp [SubstData.pathImg, Path.vtx, ev]
  | succ n ih =>
    intro p hp
    obtain ⟨c, hc⟩ := Path.eq_ofArr_of_len_one (show (p.take 1).len = 1 by rw [Path.len_take]; omega)
    have hp' : (p.drop 1).len = n := by rw [Path.len_drop]; omega
    have e0 : x.pathImg p - single p = (x.x c - arr c) * single (p.drop 1) +
        x.x c * (x.pathImg (p.drop 1) - single (p.drop 1)) := by
      rw [x.pathImg_take_drop_one hc, single_take_drop_one hc]; noncomm_ring
    rw [e0, ih (p.drop 1) hp', hp, Finset.sum_range_succ', add_comm, Finset.mul_sum]
    congr 1
    · rw [hp']
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have e1 : (p.drop 1).drop i = p.drop (i + 1) := by
        have := Path.drop_drop p (by omega : 1 ≤ i + 1); rwa [Nat.add_sub_cancel] at this
      have e2 : (p.drop 1).drop (i + 1) = p.drop (i + 1 + 1) := by
        have := Path.drop_drop p (by omega : 1 ≤ i + 1 + 1); rwa [Nat.add_sub_cancel] at this
      have e3 : x.pathImg (p.take (i + 1)) = x.x c * x.pathImg ((p.drop 1).take i) := by
        have h1 : (p.take (i + 1)).take 1 = Path.ofArr c := by
          rw [Path.take_take p (by omega : 1 ≤ i + 1)]; exact hc
        rw [x.pathImg_take_drop_one h1, Path.drop_take p (by omega : 1 ≤ i + 1)]
        congr 3
      rw [e1, e2, e3]
      split_ifs
      · noncomm_ring
      · rw [mul_zero]
    · rw [Finset.sum_eq_single c]
      · rw [Path.drop_zero, if_pos hc, Path.take_zero]
        rw [show x.pathImg (Path.vtx p.hd) = ev p.hd by simp [SubstData.pathImg, Path.vtx]]
        have hhd : Q.hd c = p.hd := by have := congrArg Path.hd hc; simpa [Path.ofArr] using this.symm
        rw [← hhd, ((x.isCorner_x c).sub (isCorner_arr c)).left]
      · intro e _ he
        rw [Path.drop_zero, if_neg]; intro h'; apply he
        exact Path.ofArr_injective (h'.symm.trans hc)
      · simp

lemma pathImg_sub_single_mem_ideal (x : SubstData Q Q k) (J : TwoSidedIdeal (CPA Q k))
    (hb : ∀ c, x.x c - arr c ∈ J) (p : Path Q) : x.pathImg p - single p ∈ J := by
  rw [pathImg_sub_single x _ p rfl]
  refine sum_mem fun i _ => sum_mem fun c _ => ?_
  split_ifs
  · exact J.mul_mem_right _ _ (J.mul_mem_left _ _ (hb c))
  · exact J.zero_mem

lemma pathImg_sub_single_mem_depth (x : SubstData Q Q k) {dd : ℕ} (hx : x.IsDepth dd) (p : Path Q) :
    x.pathImg p - single p ∈ (M (p.len + dd) : Submodule k (CPA Q k)) := by
  rw [SubstData.pathImg, ← ev_mul_prod_arr p, ← mul_sub]
  exact mul_mem_M_left _ (prod_sub_prod_mem_depth x.x arr arr_mem_M_one x.mem hx p.w)

/-- **DWZ Lemma 4.11** (on one cyclic path). -/
lemma theta_single_mem (x : SubstData Q Q k) (J : TwoSidedIdeal (CPA Q k)) {n : ℕ} (W : Submodule k (CPA Q k))
    (hW1 : (Ccomm : Submodule k (CPA Q k)) ≤ W)
    (hW2 : ∀ u ∈ J, u ∈ (M (n + 2) : Submodule k (CPA Q k)) → ∀ v ∈ J, u * v ∈ W)
    (hbJ : ∀ c, x.x c - arr c ∈ J) (hbM : x.IsDepth n) {p : Path Q} (hp : p.IsCyc) (hp3 : 3 ≤ p.len) :
    x.hom (single p) - single p - ∑ a, (x.x a - arr a) * cder a (single p) ∈ W := by
  have hcomm : ∀ u v : CPA Q k, u * v - v * u ∈ W := fun u v =>
    hW1 (subset_cl _ (Submodule.subset_span ⟨u, v, rfl⟩))
  -- the cyclic derivatives of `p`
  have hcd : ∑ a, (x.x a - arr a) * cder a (single p) = ∑ i ∈ range p.len, ∑ c,
      if (p.drop i).take 1 = Path.ofArr c then
        (x.x c - arr c) * (single (p.drop (i + 1)) * single (p.take i)) else 0 := by
    simp only [cder_single_cyc _ hp, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun c _ => ?_
    rw [mem_range] at hi
    have hrot : rot^[i] p = (p.drop i).comp (p.take i) (by simp [hp.1]) := iterate_eq_comp hp hi.le
    have h1 : 1 ≤ (p.drop i).len := by rw [Path.len_drop]; omega
    rw [hrot, Path.take_one_comp _ _ _ h1, Path.drop_comp_le _ _ _ h1]
    congr 2
    have hd : (p.drop i).drop 1 = p.drop (i + 1) := by
      have := Path.drop_drop p (by omega : i ≤ i + 1); rwa [show i + 1 - i = 1 by omega] at this
    rw [single_mul_single_eq (by simp [hp.1])]
    congr 1
    exact Path.eq_of_w_tl (by simp [Path.comp, hd]) rfl
  rw [hom_single, hcd, pathImg_sub_single x _ p rfl, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [mem_range] at hi
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun c _ => ?_
  split_ifs
  · set A := (single (p.drop (i + 1)) : CPA Q k)
    set s := (single (p.take i) : CPA Q k)
    set D := x.pathImg (p.take i) - s
    set B := x.x c - arr c
    have e : x.pathImg (p.take i) * B * A - B * (A * s) =
        (s * (B * A) - (B * A) * s) + ((D * B) * A - A * (D * B)) + (A * D) * B := by
      have : x.pathImg (p.take i) = s + D := by simp [D]
      rw [this]; noncomm_ring
    rw [e]
    refine Submodule.add_mem _ (Submodule.add_mem _ (hcomm _ _) (hcomm _ _)) (hW2 _ ?_ ?_ _ (hbJ c))
    · exact J.mul_mem_left _ _ (pathImg_sub_single_mem_ideal x J hbJ _)
    · have hA : A ∈ (M (p.len - (i + 1)) : Submodule k (CPA Q k)) := by
        have := single_mem_M (k := k) (p.drop (i + 1)); rwa [Path.len_drop] at this
      have hD : D ∈ (M (i + n) : Submodule k (CPA Q k)) := by
        have := pathImg_sub_single_mem_depth x hbM (p.take i)
        rwa [Path.len_take, min_eq_left hi.le] at this
      by_cases hi0 : i = 0
      · have : D = 0 := by simp [D, s, hi0, SubstData.pathImg, Path.vtx, ev]
        rw [this, mul_zero]; exact Submodule.zero_mem _
      · exact M_anti (by omega) (mul_mem_M hA hD)
  · rw [sub_zero]; exact Submodule.zero_mem _

/-- **DWZ Lemma 4.11** (for potentials in `𝔪³`, in the form used in the proof of Prop. 4.10). -/
theorem theta_mem (x : SubstData Q Q k) (J : TwoSidedIdeal (CPA Q k)) {n : ℕ} (W : Submodule k (CPA Q k))
    (hWcl : IsClosedSet (W : Set (CPA Q k))) (hW1 : (Ccomm : Submodule k (CPA Q k)) ≤ W)
    (hW2 : ∀ u ∈ J, u ∈ (M (n + 2) : Submodule k (CPA Q k)) → ∀ v ∈ J, u * v ∈ W)
    (hbJ : ∀ c, x.x c - arr c ∈ J) (hbM : x.IsDepth n) {S : CPA Q k} (hS : S.IsPot)
    (hS3 : S ∈ (M 3 : Submodule k (CPA Q k))) :
    x.hom S - S - ∑ a, (x.x a - arr a) * cder a S ∈ W := by
  let Θ : CPA Q k →ₗ[k] CPA Q k :=
    x.hom.toLinearMap - LinearMap.id - ∑ a, LinearMap.mulLeft k (x.x a - arr a) ∘ₗ cderLin a
  have hΘ : ∀ f, Θ f = x.hom f - f - ∑ a, (x.x a - arr a) * cder a f := fun f => by
    simp [Θ, LinearMap.coe_sum, Finset.sum_apply]; rfl
  rw [← hΘ]
  refine hWcl fun N => ⟨Θ (trunc (N + 1) S), ?_, ?_⟩
  · simp only [trunc, map_sum, map_smul]
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases h0 : S.coeff p = 0
    · rw [h0, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      rw [hΘ]
      exact theta_single_mem x J W hW1 hW2 hbJ hbM (hS p h0) (by by_contra h; exact h0 (hS3 p (by omega)))
  · rw [← map_sub, hΘ]
    have hM := sub_trunc_mem (N + 1) S
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (M_anti (Nat.le_succ N) (x.hom_mem hM))
      (M_anti (Nat.le_succ N) hM)) (Submodule.sum_mem _ fun a _ => mul_mem_M_left _ (cder_mem_M hM))

/-- A substitution moving arrows only inside a closed ideal moves every element only inside it. -/
lemma hom_sub_mem_ideal (x : SubstData Q Q k) (I : TwoSidedIdeal (CPA Q k)) (hI : IsClosedSet (I : Set (CPA Q k)))
    (hb : ∀ c, x.x c - arr c ∈ I) (u : CPA Q k) : x.hom u - u ∈ I := by
  refine hI fun N => ⟨x.hom (trunc N u) - trunc N u, ?_, ?_⟩
  · simp only [trunc, map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
    refine sum_mem fun p _ => ?_
    rw [smul_eq_mul_algebraMap', hom_single]
    exact I.mul_mem_left _ _ (pathImg_sub_single_mem_ideal x I hb p)
  · have e : x.hom u - u - (x.hom (trunc N u) - trunc N u) = x.hom (u - trunc N u) - (u - trunc N u) := by
      rw [map_sub]; abel
    rw [e]
    have hM := sub_trunc_mem N u
    exact Submodule.sub_mem _ (x.hom_mem hM) hM

/-- The substitution `a ↦ a + b a`. -/
noncomputable def plusData (b : Q.Arr → CPA Q k) (hbM : ∀ a, b a ∈ (M 1 : Submodule k (CPA Q k)))
    (hbc : ∀ a, IsCorner (Q.hd a) (Q.tl a) (b a)) : SubstData Q Q k where
  x a := arr a + b a
  mem a := Submodule.add_mem _ (arr_mem_M_one a) (hbM a)
  left a := ((isCorner_arr a).add (hbc a)).left
  right a := ((isCorner_arr a).add (hbc a)).right

lemma plusData_sub {b : Q.Arr → CPA Q k} {hbM : ∀ a, b a ∈ (M 1 : Submodule k (CPA Q k))}
    {hbc : ∀ a, IsCorner (Q.hd a) (Q.tl a) (b a)} (a : Q.Arr) : (plusData b hbM hbc).x a - arr a = b a := by
  simp [plusData]

/-! ### Graded refinements -/

section Graded

variable {G : Type} [AddCommGroup G] [DecidableEq G] {d : Q.Arr → G}

/-- `homComp` as a linear map. -/
noncomputable def homCompLin (d : Q.Arr → G) (g : G) : CPA Q k →ₗ[k] CPA Q k where
  toFun := homComp d g
  map_add' f f' := by ext p; simp only [coeff_homComp, coeff_add]; split_ifs <;> simp
  map_smul' c f := by ext p; simp only [coeff_homComp, coeff_smul]; split_ifs <;> simp

lemma cont_homComp (g : G) : Cont (homCompLin (k := k) d g) := fun N => ⟨N, fun _ hf => homComp_mem_M g hf⟩

lemma homComp_of_homog {h g : G} {z : CPA Q k} (hz : IsHomog d h z) : homComp d g z = if h = g then z else 0 := by
  ext p
  rw [coeff_homComp]
  by_cases h1 : p.deg d = g <;> by_cases h2 : h = g
  · rw [if_pos h1, if_pos h2]
  · rw [if_pos h1, if_neg h2, coeff_zero]; by_contra hc; exact h2 ((hz p hc).symm.trans h1)
  · rw [if_neg h1, if_pos h2]; by_contra hc; exact h1 ((hz p (Ne.symm hc)).trans h2)
  · rw [if_neg h1, if_neg h2, coeff_zero]

lemma homComp_mul_homog {e g : G} {f : CPA Q k} (hf : IsHomog d e f) (b : CPA Q k) :
    homComp d g (b * f) = homComp d (g - e) b * f := by
  ext q
  rw [coeff_homComp, coeff_mul, coeff_mul]
  split_ifs with hq
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_homComp]
    split_ifs with h
    · rfl
    · by_cases h0 : f.coeff (q.drop i) = 0
      · rw [h0, mul_zero, mul_zero]
      · exfalso; apply h
        rw [← hq, ← Path.deg_take_add_drop d q i, hf _ h0]; abel
  · symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_homComp]
    split_ifs with h
    · by_cases h0 : f.coeff (q.drop i) = 0
      · rw [h0, mul_zero]
      · exfalso; apply hq
        rw [← Path.deg_take_add_drop d q i, hf _ h0, h]; abel
    · rw [zero_mul]

lemma homComp_Ccyc (g : G) {z : CPA Q k} (hz : z ∈ (Ccyc : Submodule k (CPA Q k))) :
    homComp d g z ∈ (Ccyc : Submodule k (CPA Q k)) := by
  have hspan : Submodule.span k (cycGen : Set (CPA Q k)) ≤ (Ccyc : Submodule k (CPA Q k)).comap (homCompLin d g) := by
    rw [Submodule.span_le]
    rintro w ⟨p, hp, rfl⟩
    show homComp d g (single p - single p.rot : CPA Q k) ∈ ((Ccyc : Submodule k (CPA Q k)) : Set (CPA Q k))
    rw [homComp_of_homog ((isHomog_single (k := k) (d := d) p).sub
      (by rw [← deg_rot d p]; exact isHomog_single (k := k) p.rot))]
    split_ifs
    · exact subset_cl _ (Submodule.subset_span ⟨p, hp, rfl⟩)
    · exact Submodule.zero_mem _
  have h1 := (cont_homComp (k := k) (d := d) g).map_cl hz
  have h2 : (homCompLin d g : CPA Q k →ₗ[k] CPA Q k) '' (Submodule.span k (cycGen : Set (CPA Q k)) : Set (CPA Q k)) ⊆
      ((Ccyc : Submodule k (CPA Q k)) : Set (CPA Q k)) := by
    rintro _ ⟨u, hu, rfl⟩; exact hspan hu
  show homComp d g z ∈ cl _
  rw [← cl_cl]; exact cl_mono h2 h1

lemma isHomog_cder {r : G} {S : CPA Q k} (hS : IsHomog d r S) (a : Q.Arr) : IsHomog d (r - d a) (cder a S) := by
  intro q hq
  rw [coeff_cder] at hq
  split_ifs at hq with h
  · obtain ⟨n, hnr, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    have := hS _ hn
    have hdeg : (rot^[n] (q.cons a h.1)).deg d = d a + q.deg d := by
      clear this hn hnr
      induction n with
      | zero => simp [Path.deg, Path.cons]
      | succ n ih => rw [Function.iterate_succ_apply', deg_rot, ih]
    rw [hdeg] at this
    rw [← this]; abel
  · exact absurd rfl hq

/-- The Jacobian ideal of a homogeneous potential is graded. -/
lemma homComp_jac {r : G} {S : CPA Q k} (hS : IsHomog d r S) (g : G) {w : CPA Q k} (hw : w ∈ jac S) :
    homComp d g w ∈ jac S := by
  have hgen : ∀ (a : Q.Arr) (g : G) (u v : CPA Q k), homComp d g (u * cder a S * v) ∈ jac S := by
    intro a g u v
    refine isClosedSet_jac S fun N => ⟨homComp d g (trunc N u * cder a S * trunc N v), ?_, ?_⟩
    · simp only [trunc, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      rw [show homComp d g = homCompLin (k := k) d g from rfl, map_sum]
      refine sum_mem fun q _ => ?_
      rw [map_smul, map_sum]
      refine (jac S).smul_mem_aux _ (sum_mem fun p _ => ?_)
      rw [map_smul]
      refine (jac S).smul_mem_aux _ ?_
      show homComp d g (single p * cder a S * single q) ∈ jac S
      rw [homComp_of_homog (((isHomog_single (k := k) (d := d) p).mul (isHomog_cder hS a)).mul
        (isHomog_single (k := k) q))]
      split_ifs
      · exact (jac S).mul_mem_right _ _ ((jac S).mul_mem_left _ _ (cder_mem_jac S a))
      · exact (jac S).zero_mem
    · rw [show homComp d g = homCompLin (k := k) d g from rfl, ← map_sub]
      refine homComp_mem_M g ?_
      have e : u * cder a S * v - trunc N u * cder a S * trunc N v =
          (u - trunc N u) * cder a S * v + trunc N u * cder a S * (v - trunc N v) := by noncomm_ring
      rw [e]
      exact Submodule.add_mem _ (mul_mem_M_right _ (mul_mem_M_right _ (sub_trunc_mem N u)))
        (mul_mem_M_left _ (sub_trunc_mem N v))
  have hspan : ∀ w ∈ TwoSidedIdeal.span (Set.range fun a => cder a S), ∀ g u v,
      homComp d g (u * w * v) ∈ jac S := by
    intro w hw
    induction hw using TwoSidedIdeal.span_induction with
    | mem w hw => obtain ⟨a, rfl⟩ := hw; exact hgen a
    | zero => intro g u v; simp only [mul_zero, zero_mul]; rw [show homComp d g (0 : CPA Q k) = 0 by ext; simp]
              exact (jac S).zero_mem
    | add w w' _ _ h h' =>
      intro g u v
      rw [mul_add, add_mul, show homComp d g = homCompLin (k := k) d g from rfl, map_add]
      exact (jac S).add_mem (h g u v) (h' g u v)
    | neg w _ h =>
      intro g u v
      rw [mul_neg, neg_mul, show homComp d g = homCompLin (k := k) d g from rfl, map_neg]
      exact (jac S).neg_mem (h g u v)
    | left_absorb c w _ h => intro g u v; rw [← mul_assoc u c w]; exact h g (u * c) v
    | right_absorb c w _ h => intro g u v; rw [← mul_assoc, mul_assoc (u * w) c v]; exact h g u (c * v)
  rw [jac, mem_clIdeal] at hw
  have h1 := (cont_homComp (k := k) (d := d) g).map_cl hw
  have h2 : (homCompLin d g : CPA Q k →ₗ[k] CPA Q k) '' (TwoSidedIdeal.span (Set.range fun a => cder a S) :
      Set (CPA Q k)) ⊆ (jac S : Set (CPA Q k)) := by
    rintro _ ⟨u, hu, rfl⟩
    have := hspan u hu g 1 1
    simpa using this
  exact isClosedSet_jac S (cl_mono h2 h1)

/-- Graded refinement of DWZ Lemma 4.12. -/
lemma graded_refine {r : G} {P : CPA Q k} (hP : IsHomog d r P) {f b : Q.Arr → CPA Q k}
    (hf : ∀ a, IsHomog d (r - d a) (f a)) (h : CycEquiv P (∑ a, b a * f a)) :
    CycEquiv P (∑ a, homComp d (d a) (b a) * f a) := by
  have := homComp_Ccyc (k := k) (d := d) r h
  rw [show homComp d r = homCompLin (k := k) d r from rfl, map_sub, map_sum] at this
  simp only [show ∀ z : CPA Q k, homCompLin (k := k) d r z = homComp d r z from fun _ => rfl] at this
  rw [hP.homComp_eq] at this
  simp only [homComp_mul_homog (hf _), sub_sub_cancel] at this
  exact this

end Graded

/-! ### DWZ Prop. 4.10(2) -/

section Prop410

variable {G : Type} [AddCommGroup G] [DecidableEq G] {d : Q.Arr → G} {r : G}

/-- The ideal `𝔪ⁿ ∩ J`. -/
def interM (J : TwoSidedIdeal (CPA Q k)) (n : ℕ) : TwoSidedIdeal (CPA Q k) :=
  TwoSidedIdeal.mk' {v | v ∈ J ∧ v ∈ (M n : Submodule k (CPA Q k))} ⟨J.zero_mem, Submodule.zero_mem _⟩
    (fun ha hb => ⟨J.add_mem ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩)
    (fun ha => ⟨J.neg_mem ha.1, Submodule.neg_mem _ ha.2⟩)
    (fun ha => ⟨J.mul_mem_left _ _ ha.1, mul_mem_M_left _ ha.2⟩)
    (fun ha => ⟨J.mul_mem_right _ _ ha.1, mul_mem_M_right _ ha.2⟩)

lemma mem_interM {J : TwoSidedIdeal (CPA Q k)} {n : ℕ} {v : CPA Q k} :
    v ∈ interM J n ↔ v ∈ J ∧ v ∈ (M n : Submodule k (CPA Q k)) := by
  simp [interM, TwoSidedIdeal.mem_mk']

lemma isClosedSet_interM {J : TwoSidedIdeal (CPA Q k)} (hJ : IsClosedSet (J : Set (CPA Q k))) (n : ℕ) :
    IsClosedSet (interM J n : Set (CPA Q k)) := by
  intro v hv
  rw [SetLike.mem_coe, mem_interM]
  refine ⟨hJ fun m => ?_, isClosedSet_M n fun m => ?_⟩
  · obtain ⟨w, hw, h⟩ := hv m; exact ⟨w, (mem_interM.mp hw).1, h⟩
  · obtain ⟨w, hw, h⟩ := hv m; exact ⟨w, (mem_interM.mp hw).2, h⟩

/-- The data of one step of the iteration: `b a ∈ J ∩ 𝔪^{n+1}`, in the corner of `a`, homogeneous of degree
`d a`. -/
def Good (S : CPA Q k) (d : Q.Arr → G) (n : ℕ) (b : Q.Arr → CPA Q k) : Prop :=
  ∀ a, b a ∈ jac S ∧ b a ∈ (M (n + 1) : Submodule k (CPA Q k)) ∧ IsCorner (Q.hd a) (Q.tl a) (b a) ∧
    IsHomog d (d a) (b a)

lemma Good.mem_M_one {S : CPA Q k} {n : ℕ} {b : Q.Arr → CPA Q k} (hb : Good S d n b) (a : Q.Arr) :
    b a ∈ (M 1 : Submodule k (CPA Q k)) := M_anti (by omega) (hb a).2.1

/-- Commutators are preserved by algebra homomorphisms; hence so is `{𝒜,𝒜}` (for continuous ones). -/
lemma Ccomm_map (x : SubstData Q Q k) {z : CPA Q k} (hz : z ∈ (Ccomm : Submodule k (CPA Q k))) :
    x.hom z ∈ (Ccomm : Submodule k (CPA Q k)) := by
  have hspan : (commSpan : Submodule k (CPA Q k)) ≤ (Ccomm : Submodule k (CPA Q k)).comap x.hom.toLinearMap := by
    rw [commSpan, Submodule.span_le]
    rintro w ⟨u, v, rfl⟩
    show x.hom (u * v - v * u) ∈ ((Ccomm : Submodule k (CPA Q k)) : Set (CPA Q k))
    rw [map_sub, map_mul, map_mul]
    exact subset_cl _ (Submodule.subset_span ⟨_, _, rfl⟩)
  have h1 := x.cont_hom.map_cl hz
  have h2 : x.hom.toLinearMap '' (commSpan : Submodule k (CPA Q k)) ⊆ ((Ccomm : Submodule k (CPA Q k)) : Set (CPA Q k)) := by
    rintro _ ⟨u, hu, rfl⟩; exact hspan hu
  show x.hom z ∈ cl _
  rw [← cl_cl]; exact cl_mono h2 h1

lemma isPot_mul_cder {b : CPA Q k} {a : Q.Arr} (hb : IsCorner (Q.hd a) (Q.tl a) b)
    (hbM : b ∈ (M 1 : Submodule k (CPA Q k))) (S : CPA Q k) : (b * cder a S).IsPot :=
  isPot_of_corner (hb.mul (isCorner_cder a S)) (mul_mem_M_right _ hbM)

/-- One step of the iteration in the proof of DWZ Prop. 4.10(2). -/
lemma step410 {S : CPA Q k} (hS : S.IsPot) (hSg : IsHomog d r S)
    (hS3 : S ∈ (M 3 : Submodule k (CPA Q k))) {n : ℕ} {b : Q.Arr → CPA Q k} (hb : Good S d (n + 1) b) :
    (plusData b hb.mem_M_one (fun a => (hb a).2.2.1)).IsGraded d d ∧
      (plusData b hb.mem_M_one (fun a => (hb a).2.2.1)).IsDepth (n + 1) ∧
      (∀ u, u ∈ jac S ↔ (plusData b hb.mem_M_one (fun a => (hb a).2.2.1)).hom u ∈ jac S) ∧
      ∃ b', Good S d (n + 2) b' ∧ CycEquiv (S + ∑ a, b a * cder a S)
        ((plusData b hb.mem_M_one (fun a => (hb a).2.2.1)).hom (S + ∑ a, b' a * cder a S)) := by
  set φ := plusData b hb.mem_M_one (fun a => (hb a).2.2.1) with hφ
  set J := jac S
  set f : Q.Arr → CPA Q k := fun a => cder a S
  have hsub : ∀ a, φ.x a - arr a = b a := fun a => plusData_sub a
  have hgr : φ.IsGraded d d := fun a => (isHomog_arr a).add (hb a).2.2.2
  have hdep : φ.IsDepth (n + 1) := fun a => by rw [hsub]; exact (hb a).2.1
  have hbij : Function.Bijective φ.hom := bijective_of_unitri (hdep.isUnitri (by omega))
  refine ⟨hgr, hdep, ?_⟩
  have hfJ : ∀ a, f a ∈ J := fun a => cder_mem_jac S a
  have hfc : ∀ a, IsCorner (Q.tl a) (Q.hd a) (f a) := fun a => isCorner_cder a S
  have hfg : ∀ a, IsHomog d (r - d a) (f a) := fun a => isHomog_cder hSg a
  set I' := interM J (n + 3)
  have hI' : IsClosedSet (I' : Set (CPA Q k)) := isClosedSet_interM (isClosedSet_jac S) _
  set W := Wsp I' f
  have hWcl : IsClosedSet (W : Set (CPA Q k)) := Wsp_closed I' f hI'
  have hW2 : ∀ u ∈ J, u ∈ (M (n + 1 + 2) : Submodule k (CPA Q k)) → ∀ v ∈ J, u * v ∈ W :=
    fun u hu huM v hv => mul_mem_Wsp I' f hI' (mem_interM.mpr ⟨hu, huM⟩) hv
  have hΘ := theta_mem φ J W hWcl (Ccomm_le_Wsp I' f) hW2 (fun c => by rw [hsub]; exact (hb c).1) hdep hS hS3
  simp only [hsub] at hΘ
  set Θ := φ.hom S - S - ∑ a, b a * cder a S with hΘdef
  have hΘp : Θ.IsPot := ((hS.map φ).sub hS).sub
    (isPot_sum _ _ fun a _ => isPot_mul_cder (hb a).2.2.1 (hb.mem_M_one a) S)
  have hΘg : IsHomog d r Θ := ((hgr.hom _ _ hSg).sub hSg).sub
    (isHomog_sum _ _ fun a _ => by have := (hb a).2.2.2.mul (hfg a); rwa [add_sub_cancel] at this)
  -- (ii) `φ` preserves `J`
  obtain ⟨b₀, hb₀I, hb₀c, hb₀⟩ := cycEquiv_of_mem_Wsp I' f (fun a => Q.tl a) (fun a => Q.hd a) hfc hΘp hΘ
  have hJpres : ∀ u, u ∈ J ↔ φ.hom u ∈ J := by
    have hy : (∑ a, (b a + b₀ a) * f a) ∈ cl (Submodule.span k (sqSet J) : Set (CPA Q k)) :=
      subset_cl _ (Submodule.sum_mem _ fun a _ => Submodule.subset_span
        ⟨b a + b₀ a, J.add_mem (hb a).1 (mem_interM.mp (hb₀I a)).1, f a, hfJ a, rfl⟩)
    have hcy : CycEquiv (φ.hom S) (S + ∑ a, (b a + b₀ a) * f a) := by
      rw [CycEquiv]
      have e : φ.hom S - (S + ∑ a, (b a + b₀ a) * f a) = Θ - ∑ a, b₀ a * f a := by
        simp only [hΘdef, add_mul, Finset.sum_add_distrib, f]; abel
      rw [e]; exact hb₀
    have hfix : ∀ i, (AlgEquiv.ofBijective φ.hom hbij) (ev i) = ev i := fun i => φ.hom_ev i
    intro u
    rw [mem_jac_iff_map (AlgEquiv.ofBijective φ.hom hbij) hfix S u]
    exact jac_eq_of_sq hS3 hy hcy (φ.hom u)
  refine ⟨hJpres, ?_⟩
  -- (iii) the inverse `ψ`
  set e := AlgEquiv.ofBijective φ.hom hbij
  have hfix : ∀ i, e (ev i) = ev i := fun i => φ.hom_ev i
  have hψfix : ∀ i, (e.symm : CPA Q k →ₐ[k] CPA Q k) (ev i) = ev i := by
    intro i; apply e.injective; show e (e.symm (ev i)) = e (ev i); rw [AlgEquiv.apply_symm_apply, hfix]
  set ψ := dataOf (e.symm : CPA Q k →ₐ[k] CPA Q k) hψfix
  have hψh : ψ.hom = (e.symm : CPA Q k →ₐ[k] CPA Q k) := (eq_hom _ hψfix).symm
  have hφψ : ∀ v, φ.hom (ψ.hom v) = v := fun v => by rw [hψh]; exact e.apply_symm_apply v
  have hψJ : ∀ v ∈ J, ψ.hom v ∈ J := fun v hv => (hJpres _).mpr (by rw [hφψ]; exact hv)
  have hψgr : IsGradedMap d d ψ.hom := by
    rw [hψh]
    exact isGradedMap_symm e hfix (hgr.hom)
  have hψW : ∀ z ∈ W, ψ.hom z ∈ W := by
    rintro _ ⟨z, hz, rfl⟩
    show ψ.hom (∑ a, z (some a) * f a + z none) ∈ W
    rw [map_add, map_sum]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ => ?_)
      (Ccomm_le_Wsp I' f (Ccomm_map ψ hz.2))
    rw [map_mul]
    have hza := mem_interM.mp (hz.1 a)
    exact mul_mem_Wsp I' f hI' (mem_interM.mpr ⟨hψJ _ hza.1, ψ.hom_mem hza.2⟩) (hψJ _ (hfJ a))
  have hψΘ : ψ.hom Θ ∈ W := hψW Θ hΘ
  obtain ⟨b₁, hb₁I, hb₁c, hb₁⟩ := cycEquiv_of_mem_Wsp I' f (fun a => Q.tl a) (fun a => Q.hd a) hfc
    (hΘp.map ψ) hψΘ
  have hb₁' := graded_refine (hψgr _ _ hΘg) hfg hb₁
  set b₂ : Q.Arr → CPA Q k := fun a => homComp d (d a) (b₁ a)
  have hb₂ : Good S d (n + 2) fun a => -b₂ a := by
    intro a
    have h1 := mem_interM.mp (hb₁I a)
    refine ⟨J.neg_mem (homComp_jac hSg _ h1.1), Submodule.neg_mem _ (homComp_mem_M _ h1.2), ?_,
      (isHomog_homComp _ _).neg⟩
    have hc := homComp_corner (d := d) (d a) (hb₁c a).left (hb₁c a).right
    exact (show IsCorner (Q.hd a) (Q.tl a) (b₂ a) by rw [isCorner_iff, mul_assoc, hc.2, hc.1]).neg
  refine ⟨fun a => -b₂ a, hb₂, ?_⟩
  have hΘφ : CycEquiv Θ (φ.hom (∑ a, b₂ a * f a)) := by
    have := hb₁'.map φ
    rwa [hφψ] at this
  rw [CycEquiv]
  have e2 : S + ∑ a, b a * cder a S - φ.hom (S + ∑ a, -b₂ a * cder a S) = φ.hom (∑ a, b₂ a * f a) - Θ := by
    simp only [hΘdef, map_add, map_sum, neg_mul, map_neg, Finset.sum_neg_distrib, f]; abel
  rw [e2]
  exact hΘφ.symm

/-- **DWZ Prop. 4.10(2)** (graded): let `S` be a reduced potential (`S ∈ 𝔪³`) and `S'` cyclically equivalent to
`S + y` with `y` (a homogeneous potential) in the closure of `J(S)²`. Then there is a graded unitriangular
automorphism `φ` with `φ(S)` cyclically equivalent to `S'` and `φ(u) - u ∈ J(S)` for all `u`. -/
theorem rightEquiv_of_sq {S S' y : CPA Q k} (hS : S.IsPot) (hSg : IsHomog d r S)
    (hS3 : S ∈ (M 3 : Submodule k (CPA Q k))) (hy : y.IsPot) (hyg : IsHomog d r y)
    (hyJ : y ∈ cl (Submodule.span k (sqSet (jac S)) : Set (CPA Q k))) (h : CycEquiv S' (S + y)) :
    ∃ Φ : SubstData Q Q k, Function.Bijective Φ.hom ∧ Φ.IsGraded d d ∧ CycEquiv (Φ.hom S) S' ∧
      ∀ u, Φ.hom u - u ∈ jac S := by
  set J := jac S
  set f : Q.Arr → CPA Q k := fun a => cder a S
  have hfg : ∀ a, IsHomog d (r - d a) (f a) := fun a => isHomog_cder hSg a
  -- the first step
  obtain ⟨b₀, hb₀J, hb₀c, hb₀⟩ := tr_IJ J (isClosedSet_jac S) f (fun a => Q.tl a) (fun a => Q.hd a)
    (fun a => isCorner_cder a S) hy hyJ
  have hb₀' := graded_refine hyg hfg hb₀
  set b₁ : Q.Arr → CPA Q k := fun a => homComp d (d a) (b₀ a)
  have hb₁ : Good S d (0 + 1) b₁ := by
    intro a
    have h1 := homComp_jac hSg (d a) (hb₀J a)
    refine ⟨h1, jac_le_M hS3 h1, ?_, isHomog_homComp _ _⟩
    have hc := homComp_corner (d := d) (d a) (hb₀c a).left (hb₀c a).right
    rw [isCorner_iff, mul_assoc, hc.2, hc.1]
  have hstep : ∀ (n : ℕ) (b : Q.Arr → CPA Q k) (hb : Good S d (n + 1) b), ∃ b', Good S d (n + 2) b' ∧
      CycEquiv (S + ∑ a, b a * cder a S)
        ((plusData b hb.mem_M_one (fun a => (hb a).2.2.1)).hom (S + ∑ a, b' a * cder a S)) :=
    fun n b hb => (step410 hS hSg hS3 hb).2.2.2
  choose nb hnb hnbc using hstep
  let bs : (n : ℕ) → {b // Good S d (n + 1) b} := fun n =>
    Nat.rec ⟨b₁, hb₁⟩ (fun n bn => ⟨nb n bn.1 bn.2, hnb n bn.1 bn.2⟩) n
  have hbs : ∀ n, (bs (n + 1)).1 = nb n (bs n).1 (bs n).2 := fun n => rfl
  let φs : ℕ → SubstData Q Q k := fun n =>
    plusData (bs n).1 (bs n).2.mem_M_one (fun a => ((bs n).2 a).2.2.1)
  let Φ : ℕ → SubstData Q Q k := fun n => Nat.rec (SubstData.id Q k) (fun n Φn => SubstData.comp Φn (φs n)) n
  have hΦs : ∀ n, Φ (n + 1) = SubstData.comp (Φ n) (φs n) := fun n => rfl
  have hφJ : ∀ n u, u ∈ J ↔ (φs n).hom u ∈ J := fun n => (step410 hS hSg hS3 (bs n).2).2.2.1
  have hφg : ∀ n, (φs n).IsGraded d d := fun n => (step410 hS hSg hS3 (bs n).2).1
  have hΦJ : ∀ n, ∀ u ∈ J, (Φ n).hom u ∈ J := by
    intro n
    induction n with
    | zero => intro u hu; show (SubstData.id Q k).hom u ∈ J; rw [id_hom]; exact hu
    | succ n ih =>
      intro u hu
      rw [hΦs, comp_hom, AlgHom.comp_apply]
      exact ih _ ((hφJ n u).mp hu)
  have hΦsub : ∀ n u, (Φ n).hom u - u ∈ J := by
    intro n
    induction n with
    | zero => intro u; show (SubstData.id Q k).hom u - u ∈ J; rw [id_hom]; simp
    | succ n ih =>
      intro u
      rw [hΦs, comp_hom, AlgHom.comp_apply]
      have e : (Φ n).hom ((φs n).hom u) - u = (Φ n).hom ((φs n).hom u - u) + ((Φ n).hom u - u) := by
        rw [map_sub]; abel
      rw [e]
      refine J.add_mem (hΦJ n _ (hom_sub_mem_ideal _ J (isClosedSet_jac S) (fun c => ?_) u)) (ih u)
      rw [plusData_sub]; exact ((bs n).2 c).1
  have hconv2 : ∀ n a, (Φ (n + 1)).x a - (Φ n).x a ∈ (M (n + 2) : Submodule k (CPA Q k)) := by
    intro n a
    rw [hΦs]
    show (Φ n).hom ((φs n).x a) - (Φ n).x a ∈ _
    rw [← hom_arr (Φ n) a, ← map_sub, plusData_sub]
    exact (Φ n).hom_mem ((bs n).2 a).2.1
  have hconv : ∀ n a, (Φ (n + 1)).x a - (Φ n).x a ∈ (M (n + 1) : Submodule k (CPA Q k)) :=
    fun n a => M_anti (Nat.le_succ _) (hconv2 n a)
  have hunit : ∀ n a, (Φ n).x a - arr a ∈ (M 2 : Submodule k (CPA Q k)) := by
    intro n a
    induction n with
    | zero => show arr a - arr a ∈ _; simp
    | succ n ih =>
      have e : (Φ (n + 1)).x a - arr a = ((Φ (n + 1)).x a - (Φ n).x a) + ((Φ n).x a - arr a) := by abel
      rw [e]; exact Submodule.add_mem _ (M_anti (by omega) (hconv2 n a)) ih
  have hgrad : ∀ n, (Φ n).IsGraded d d := by
    intro n
    induction n with
    | zero => exact isGraded_id d
    | succ n ih => rw [hΦs]; exact ih.comp (hφg n)
  have hinv : ∀ n, CycEquiv ((Φ n).hom (S + ∑ a, (bs n).1 a * f a)) S' := by
    intro n
    induction n with
    | zero =>
      show CycEquiv ((SubstData.id Q k).hom (S + ∑ a, b₁ a * f a)) S'
      rw [id_hom]
      exact (((CycEquiv.refl S).add hb₀').symm.trans h.symm)
    | succ n ih =>
      rw [hΦs, comp_hom, AlgHom.comp_apply, hbs]
      exact ((hnbc n (bs n).1 (bs n).2).map (Φ n)).symm.trans ih
  set Φinf := limData Φ hconv
  refine ⟨Φinf, bijective_of_unitri fun a => ?_, isGraded_limData Φ hconv hgrad, ?_, fun u => ?_⟩
  · have e : Φinf.x a - arr a = (Φinf.x a - (Φ 1).x a) + ((Φ 1).x a - arr a) := by abel
    rw [e]; exact Submodule.add_mem _ (limData_close Φ hconv 1 a) (hunit 1 a)
  · have hmem : Φinf.hom S - S' ∈ cl (cl ((Submodule.span k (cycGen : Set (CPA Q k)) : Submodule k _) :
        Set (CPA Q k))) := by
      intro N
      refine ⟨(Φ N).hom (S + ∑ a, (bs N).1 a * f a) - S', hinv N, ?_⟩
      have e : Φinf.hom S - S' - ((Φ N).hom (S + ∑ a, (bs N).1 a * f a) - S') =
          (Φinf.hom S - (Φ N).hom S) - (Φ N).hom (∑ a, (bs N).1 a * f a) := by rw [map_add]; abel
      rw [e]
      refine Submodule.sub_mem _ (M_anti (Nat.le_succ N) (limData_hom_close Φ hconv N S)) ((Φ N).hom_mem ?_)
      exact Submodule.sum_mem _ fun a _ => mul_mem_M_right _ (M_anti (by omega) ((bs N).2 a).2.1)
    rw [cl_cl] at hmem
    exact hmem
  · refine isClosedSet_jac S fun N => ⟨(Φ N).hom u - u, hΦsub N u, ?_⟩
    have e : Φinf.hom u - u - ((Φ N).hom u - u) = Φinf.hom u - (Φ N).hom u := by abel
    rw [e]
    exact M_anti (Nat.le_succ N) (limData_hom_close Φ hconv N u)

end Prop410

end CPA

end QuiverMutation.QP

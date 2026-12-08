import QuiverMutation.QP.Decomp

/-!
# Depth of substitutions and limits of substitutions (DWZ I, Def. 2.5, (2.5), proof of Lemma 4.7)

* `SubstData.IsDepth x dd` (DWZ Def. 2.5: unitriangular of depth `dd`): `x a - a ∈ 𝔪^{dd+1}`;
  `depth_approx`: then `x(f) - f ∈ 𝔪^{n+dd}` for `f ∈ 𝔪ⁿ` (DWZ (2.5)).
* `hom_sub_mem_of_close`: substitutions with arrow images congruent mod `𝔪^N` agree mod `𝔪^N` (uniform continuity in
  the arrow data).
* `limData`: the limit of a sequence of substitutions whose arrow images converge.
* `hom_eq_self_of_avoids`: a substitution fixing all arrows occurring in `f` fixes `f`.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k]

namespace SubstData

variable {Q Q' : Quiv V}

lemma prod_sub_prod_mem_N (x y : Q.Arr → CPA Q' k) (hy : ∀ a, y a ∈ (M 1 : Submodule k (CPA Q' k)))
    {N : ℕ} (hxy : ∀ a, x a - y a ∈ (M N : Submodule k (CPA Q' k))) (w : List Q.Arr) :
    (w.map x).prod - (w.map y).prod ∈ (M N : Submodule k (CPA Q' k)) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons]
    have e : x a * (w.map x).prod - y a * (w.map y).prod =
        (x a - y a) * (w.map x).prod + y a * ((w.map x).prod - (w.map y).prod) := by noncomm_ring
    rw [e]
    exact Submodule.add_mem _ (mul_mem_M_right _ (hxy a)) (mul_mem_M_left _ ih)

/-- Substitutions whose arrow images agree modulo `𝔪^N` agree modulo `𝔪^N`. -/
lemma hom_sub_mem_of_close (x y : SubstData Q Q' k) {N : ℕ}
    (h : ∀ a, x.x a - y.x a ∈ (M N : Submodule k (CPA Q' k))) (f : CPA Q k) :
    x.hom f - y.hom f ∈ (M N : Submodule k (CPA Q' k)) := by
  intro q hq
  rw [coeff_sub, hom_apply, hom_apply, lin'_apply_coeff, lin'_apply_coeff, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← mul_sub, ← coeff_sub]
  have : x.pathImg p - y.pathImg p ∈ (M N : Submodule k (CPA Q' k)) := by
    unfold pathImg
    rw [← mul_sub]
    exact mul_mem_M_left _ (prod_sub_prod_mem_N x.x y.x y.mem h p.w)
  rw [this q hq, mul_zero]

lemma prod_sub_prod_mem_depth (x y : Q.Arr → CPA Q' k) (hy : ∀ a, y a ∈ (M 1 : Submodule k (CPA Q' k)))
    (hx : ∀ a, x a ∈ (M 1 : Submodule k (CPA Q' k))) {dd : ℕ}
    (hxy : ∀ a, x a - y a ∈ (M (dd + 1) : Submodule k (CPA Q' k))) (w : List Q.Arr) :
    (w.map x).prod - (w.map y).prod ∈ (M (w.length + dd) : Submodule k (CPA Q' k)) := by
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

/-- Unitriangular of depth `dd` (DWZ Def. 2.5): `x a - a ∈ 𝔪^{dd+1}` for all arrows. -/
def IsDepth (x : SubstData Q Q k) (dd : ℕ) : Prop := ∀ a, x.x a - arr a ∈ (M (dd + 1) : Submodule k (CPA Q k))

/-- DWZ (2.5): a unitriangular substitution of depth `dd` moves `𝔪ⁿ` only by `𝔪^{n+dd}`. -/
lemma depth_approx {x : SubstData Q Q k} {dd : ℕ} (hx : x.IsDepth dd) {n : ℕ} {f : CPA Q k}
    (hf : f ∈ (M n : Submodule k (CPA Q k))) : x.hom f - f ∈ (M (n + dd) : Submodule k (CPA Q k)) := by
  intro q hq
  rw [coeff_sub, hom_apply, lin'_apply_coeff]
  have hD : ∀ p : Path Q, x.pathImg p - single p ∈ (M (p.len + dd) : Submodule k (CPA Q k)) := by
    intro p
    rw [pathImg, ← ev_mul_prod_arr p, ← mul_sub]
    exact mul_mem_M_left _ (prod_sub_prod_mem_depth x.x arr arr_mem_M_one x.mem hx p.w)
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

lemma IsDepth.mono {x : SubstData Q Q k} {dd dd' : ℕ} (hx : x.IsDepth dd) (h : dd' ≤ dd) : x.IsDepth dd' :=
  fun a => M_anti (by omega) (hx a)

lemma IsDepth.isUnitri {x : SubstData Q Q k} {dd : ℕ} (hx : x.IsDepth dd) (h : 1 ≤ dd) : x.IsUnitri :=
  fun a => M_anti (by omega) (hx a)

/-- A substitution fixing every arrow outside `A` fixes every element avoiding `A`. -/
lemma hom_eq_self_of_avoids (x : SubstData Q Q k) {A : Q.Arr → Prop} (hx : ∀ c, ¬ A c → x.x c = arr c)
    {f : CPA Q k} (hf : Avoids A f) : x.hom f = f := by
  ext q
  rw [hom_apply, lin'_apply_coeff]
  have e : ∀ p ∈ Path.pathsLT (q.len + 1), f.coeff p * (x.pathImg p).coeff q = f.coeff p * (single p).coeff q := by
    intro p _
    by_cases h0 : f.coeff p = 0
    · rw [h0, zero_mul, zero_mul]
    · congr 2
      rw [pathImg, ← ev_mul_prod_arr p]
      congr 1
      congr 1
      exact List.map_congr_left fun c hc => hx c (hf p h0 c hc)
  rw [Finset.sum_congr rfl e]
  simp only [coeff_single, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-! ### Limits -/

lemma limSeq_ev_mul {Q : Quiv V} (i : V) {F : ℕ → CPA Q k} (h : ∀ n, ev i * F n = F n) :
    ev i * limSeq F = limSeq F := by
  ext q
  rw [coeff_ev_mul]
  have := congrArg (fun f => f.coeff q) (h q.len)
  simp only [coeff_ev_mul] at this
  show (if q.hd = i then (F q.len).coeff q else 0) = (F q.len).coeff q
  exact this

lemma limSeq_mul_ev {Q : Quiv V} (i : V) {F : ℕ → CPA Q k} (h : ∀ n, F n * ev i = F n) :
    limSeq F * ev i = limSeq F := by
  ext q
  rw [coeff_mul_ev]
  have := congrArg (fun f => f.coeff q) (h q.len)
  simp only [coeff_mul_ev] at this
  show (if q.tl = i then (F q.len).coeff q else 0) = (F q.len).coeff q
  exact this

lemma isHomog_limSeq {Q : Quiv V} {G : Type} [AddCommGroup G] {d : Q.Arr → G} {g : G} {F : ℕ → CPA Q k}
    (h : ∀ n, IsHomog d g (F n)) : IsHomog d g (limSeq F) := fun q hq => h q.len q hq

lemma isPot_limSeq {Q : Quiv V} {F : ℕ → CPA Q k} (h : ∀ n, (F n).IsPot) : (limSeq F).IsPot :=
  fun q hq => h q.len q hq

lemma avoids_limSeq {Q : Quiv V} {A : Q.Arr → Prop} {F : ℕ → CPA Q k} (h : ∀ n, Avoids A (F n)) :
    Avoids A (limSeq F) := fun q hq => h q.len q hq

/-- The limit of a sequence of substitutions with convergent arrow images. -/
noncomputable def limData (xs : ℕ → SubstData Q Q' k)
    (hx : ∀ n a, (xs (n + 1)).x a - (xs n).x a ∈ (M (n + 1) : Submodule k (CPA Q' k))) : SubstData Q Q' k where
  x a := limSeq fun n => (xs n).x a
  mem a := limSeq_mem (isClosedSet_M 1) (fun n => hx n a) (fun n => (xs n).mem a)
  left a := limSeq_ev_mul _ (fun n => (xs n).left a)
  right a := limSeq_mul_ev _ (fun n => (xs n).right a)

lemma limData_close (xs : ℕ → SubstData Q Q' k)
    (hx : ∀ n a, (xs (n + 1)).x a - (xs n).x a ∈ (M (n + 1) : Submodule k (CPA Q' k))) (n : ℕ) (a : Q.Arr) :
    (limData xs hx).x a - (xs n).x a ∈ (M (n + 1) : Submodule k (CPA Q' k)) :=
  limSeq_sub_mem (f := fun m => (xs m).x a) (fun m => hx m a) n

lemma limData_hom_close (xs : ℕ → SubstData Q Q' k)
    (hx : ∀ n a, (xs (n + 1)).x a - (xs n).x a ∈ (M (n + 1) : Submodule k (CPA Q' k))) (n : ℕ) (f : CPA Q k) :
    (limData xs hx).hom f - (xs n).hom f ∈ (M (n + 1) : Submodule k (CPA Q' k)) :=
  hom_sub_mem_of_close _ _ (limData_close xs hx n) f

lemma isGraded_limData {G : Type} [AddCommGroup G] {d : Q.Arr → G} {d' : Q'.Arr → G} (xs : ℕ → SubstData Q Q' k)
    (hx : ∀ n a, (xs (n + 1)).x a - (xs n).x a ∈ (M (n + 1) : Submodule k (CPA Q' k)))
    (hg : ∀ n, (xs n).IsGraded d d') : (limData xs hx).IsGraded d d' :=
  fun a => isHomog_limSeq fun n => hg n a

end SubstData

end QuiverMutation.QP

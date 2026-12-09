import QuiverMutation.FZCount.Basic

/-!
# FZCOUNT, deleting a vertex: `Q ∖ i`, restricted seeds and the Speyer–Thomas conditions

For `Q : Mat (m+1)` and a vertex `i`:
* `Qdel Q i : Mat m` (the full subquiver on the other vertices), skew, upper labelled, positive definite;
* `ins i : Vec m → Vec (m+1)` (extension by `0` at `i`); forms, reflections and products of reflections
  of `Q` restrict to those of `Q ∖ i` on vectors vanishing at `i` (`bil_ins`, `reflMat_ins`, `prod_ins`);
* `isRealRoot_of_bil`: for positive definite `cartan Q`, a nonzero `β ≥ 0` with `(β, β) = 2` is a real root;
* `refl_injClass_mul_coxeter`: `s_{[I_i]} Φ = ∏_{a ≠ i} s_a` (from `s_0 ⋯ s_{i-1} e_i = [I_i]`);
* `resSeed i l t`: the seed of rank `m` obtained by deleting position `l` (rows/columns of `B`, columns of
  `C`) and row `i` of `C`; it commutes with mutation at positions `≠ l` (`resSeed_mutate`);
* **`exists_res_seed`**: if a seed of `Q` has `c_l = [I_i]` and all other `c`-vectors nonpositive and
  vanishing at `i`, its restriction is a seed of `Q ∖ i` (Speyer–Thomas Thm 1.4 in both directions).
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType

/-! ### Real roots of positive definite forms -/

section Roots

variable {n : ℕ}

/-- For positive definite `cartan Q`, a nonzero `β ≥ 0` with `(β, β) = 2` is a real root (reduce the height
with a simple reflection `s_i`, `(β, α_i) = 1`). -/
theorem isRealRoot_of_bil {Q : Mat n} (hQ : IsSkew Q) (hpd : FiniteType.PosDef (cartan Q)) {β : Vec n}
    (h0 : Nonneg β) (hne : β ≠ 0) (h2 : bil (cartan Q) β β = 2) : IsRealRoot (cartan Q) β := by
  have hS := isCartanLike_cartan hQ
  suffices H : ∀ N : ℕ, ∀ β : Vec n, Nonneg β → β ≠ 0 → bil (cartan Q) β β = 2 →
      (∑ i, β i) ≤ N → IsRealRoot (cartan Q) β from H _ β h0 hne h2 (Int.self_le_toNat _)
  intro N
  induction N with
  | zero =>
    intro β h0 hne _ hs
    exfalso; apply hne; funext i
    have h1 := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
    have := h0 i
    simp only [Pi.zero_apply]; push_cast at hs; omega
  | succ N ih =>
    intro β h0 hne h2 hs
    -- some `i` with `β_i > 0` and `(Sβ)_i > 0`
    obtain ⟨i, hi, hSi⟩ : ∃ i, 0 < β i ∧ 0 < (cartan Q *ᵥ β) i := by
      by_contra hcon
      push Not at hcon
      have : bil (cartan Q) β β ≤ 0 := by
        rw [bil, dotProduct]
        refine Finset.sum_nonpos fun j _ => ?_
        rcases (h0 j).lt_or_eq with h | h
        · exact mul_nonpos_of_nonneg_of_nonpos (h0 j) (hcon j h)
        · rw [← h, zero_mul]
      omega
    by_cases hβ : β = simple i
    · rw [hβ]; exact .simple i
    set γ := β - simple i with hγ
    have hbe : bil (cartan Q) (simple i) β = (cartan Q *ᵥ β) i := bil_simple_left _ _ _
    have hgg : bil (cartan Q) γ γ = 4 - 2 * (cartan Q *ᵥ β) i := by
      have e : γ = β - (1 : ℤ) • simple i := by rw [one_smul]
      rw [e, bil_sub_smul_left, bil_sub_smul_right, bil_sub_smul_right, h2, bil_simple_simple hS,
        bil_comm hS β (simple i), hbe]
      ring
    have hγne : γ ≠ 0 := fun h => hβ (sub_eq_zero.1 h)
    have hpos := hpd γ hγne
    have h1 : (cartan Q *ᵥ β) i = 1 := by omega
    have hrefl : reflMat (cartan Q) (simple i) *ᵥ β = γ := by
      rw [reflMat_mulVec, hbe, h1, one_smul]
    have hγ0 : Nonneg γ := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [hγ, simple]; omega
      · simp [hγ, simple, Pi.single_apply, hj]; exact h0 j
    have hγ2 : bil (cartan Q) γ γ = 2 := by rw [hgg, h1]; norm_num
    have hγs : (∑ j, γ j) ≤ N := by
      have : (∑ j, γ j) = (∑ j, β j) - 1 := by
        simp [hγ, Finset.sum_sub_distrib, simple]
      push_cast at hs; omega
    have hr := ih γ hγ0 hγne hγ2 hγs
    have : β = reflMat (cartan Q) (simple i) *ᵥ γ := by
      rw [← hrefl, reflSimple_reflSimple hS]
    rw [this]; exact .reflect i hr

end Roots

variable {m : ℕ}

/-! ### Extension by zero -/

/-- Extension by `0` at the vertex `i`. -/
def ins (i : Fin (m + 1)) (x : Vec m) : Vec (m + 1) := Fin.insertNth i 0 x

@[simp] lemma ins_same (i : Fin (m + 1)) (x : Vec m) : ins i x i = 0 := Fin.insertNth_apply_same _ _ _

@[simp] lemma ins_succAbove (i : Fin (m + 1)) (x : Vec m) (a : Fin m) : ins i x (i.succAbove a) = x a :=
  Fin.insertNth_apply_succAbove _ _ _ _

lemma ins_injective (i : Fin (m + 1)) : Function.Injective (ins (m := m) i) := fun x y h =>
  funext fun a => by have := congrFun h (i.succAbove a); simpa using this

lemma ins_restrict {i : Fin (m + 1)} {v : Vec (m + 1)} (h : v i = 0) :
    ins i (fun a => v (i.succAbove a)) = v := by
  funext r
  rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨a, rfl⟩ <;> simp [h]

@[simp] lemma ins_zero (i : Fin (m + 1)) : ins i (0 : Vec m) = 0 := by
  funext r; rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨a, rfl⟩ <;> simp

lemma ins_sub (i : Fin (m + 1)) (x y : Vec m) : ins i (x - y) = ins i x - ins i y := by
  funext r; rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨a, rfl⟩ <;> simp

lemma ins_neg (i : Fin (m + 1)) (x : Vec m) : ins i (-x) = -ins i x := by
  funext r; rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨a, rfl⟩ <;> simp

lemma ins_smul (i : Fin (m + 1)) (c : ℤ) (x : Vec m) : ins i (c • x) = c • ins i x := by
  funext r; rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨a, rfl⟩ <;> simp

lemma ins_simple (i : Fin (m + 1)) (a : Fin m) : ins i (simple a) = simple (i.succAbove a) := by
  funext r
  rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨b, rfl⟩
  · simp [simple, Pi.single_apply, (Fin.succAbove_ne r a).symm]
  · simp [simple, Pi.single_apply, Fin.succAbove_right_inj]

/-- A matrix is determined by its action on vectors. -/
lemma mat_ext {k : ℕ} {M N : Mat k} (h : ∀ x, M *ᵥ x = N *ᵥ x) : M = N := by
  ext a b
  have := congrFun (h (simple b)) a
  rwa [mulVec_simple_apply, mulVec_simple_apply] at this

/-! ### `Q ∖ i` -/

/-- The full subquiver on the vertices `≠ i`. -/
def Qdel (Q : Mat (m + 1)) (i : Fin (m + 1)) : Mat m := Q.submatrix i.succAbove i.succAbove

lemma Qdel_isSkew {Q : Mat (m + 1)} (hQ : IsSkew Q) (i : Fin (m + 1)) : IsSkew (Qdel Q i) :=
  isSkew_submatrix hQ _

lemma Qdel_upper {Q : Mat (m + 1)} (hup : UpperLabelled Q) (i : Fin (m + 1)) :
    UpperLabelled (Qdel Q i) := fun a b h => hup _ _ (Fin.strictMono_succAbove i h)

lemma cartan_Qdel (Q : Mat (m + 1)) (i : Fin (m + 1)) (a b : Fin m) :
    cartan (Qdel Q i) a b = cartan Q (i.succAbove a) (i.succAbove b) := by
  simp [cartan, Qdel, Fin.succAbove_right_inj]

/-- Forms restrict: `(ins x, ins y)_M = (x, y)_{M ∖ i}`. -/
lemma bil_ins (M : Mat (m + 1)) (i : Fin (m + 1)) (x y : Vec m) :
    bil M (ins i x) (ins i y) = bil (M.submatrix i.succAbove i.succAbove) x y := by
  simp only [bil, dotProduct, mulVec, Fin.sum_univ_succAbove _ i, ins_same, ins_succAbove, zero_mul,
    mul_zero, zero_add, submatrix_apply]

lemma bil_cartan_ins (Q : Mat (m + 1)) (i : Fin (m + 1)) (x y : Vec m) :
    bil (cartan Q) (ins i x) (ins i y) = bil (cartan (Qdel Q i)) x y := by
  rw [bil_ins]; congr 1; ext a b; rw [cartan_Qdel]; rfl

lemma Qdel_posDef {Q : Mat (m + 1)} (hpd : FiniteType.PosDef (cartan Q)) (i : Fin (m + 1)) :
    FiniteType.PosDef (cartan (Qdel Q i)) := fun x hx => by
  rw [← bil_cartan_ins]
  exact hpd _ fun h => hx (ins_injective i (h.trans (ins_zero i).symm))

lemma reflMat_ins (Q : Mat (m + 1)) (i : Fin (m + 1)) (u x : Vec m) :
    reflMat (cartan Q) (ins i u) *ᵥ ins i x = ins i (reflMat (cartan (Qdel Q i)) u *ᵥ x) := by
  rw [reflMat_mulVec, reflMat_mulVec, bil_cartan_ins, ins_sub, ins_smul]

lemma prod_ins (Q : Mat (m + 1)) (i : Fin (m + 1)) {k : ℕ} (f : Fin k → Vec m) (L : List (Fin k))
    (x : Vec m) :
    (L.map fun a => reflMat (cartan Q) (ins i (f a))).prod *ᵥ ins i x =
      ins i ((L.map fun a => reflMat (cartan (Qdel Q i)) (f a)).prod *ᵥ x) := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih, reflMat_ins]

/-! ### `s_{[I_i]} Φ = ∏_{a ≠ i} s_a` -/

section Coxeter

variable {n : ℕ}

lemma bil_prod_simple {S : Mat n} (hS : IsCartanLike S) (L : List (Fin n)) (x y : Vec n) :
    bil S ((L.map fun a => reflMat S (simple a)).prod *ᵥ x)
      ((L.map fun a => reflMat S (simple a)).prod *ᵥ y) = bil S x y := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.prod_cons, ← mulVec_mulVec, bil_reflSimple hS, ih]

lemma reflMat_conj_mul {S w : Mat n} (hw : ∀ x y, bil S (w *ᵥ x) (w *ᵥ y) = bil S x y) (v : Vec n) :
    reflMat S (w *ᵥ v) * w = w * reflMat S v := by
  apply mat_ext; intro x
  rw [← mulVec_mulVec, ← mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, hw, mulVec_sub, mulVec_smul]

lemma reflMat_mul_self' {S : Mat n} {v : Vec n} (hv : bil S v v = 2) :
    reflMat S v * reflMat S v = 1 := by
  apply mat_ext; intro x
  rw [← mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, bil_sub_smul_right, hv, one_mulVec]
  ext; simp; ring

end Coxeter

lemma finRange_take_append_drop (i : Fin (m + 1)) :
    (List.finRange (m + 1)).take i ++ (List.finRange (m + 1)).drop (i + 1) =
      (List.finRange m).map i.succAbove := by
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp only [List.length_map, List.length_finRange] at h2
    rw [List.getElem_map, List.getElem_finRange]
    by_cases hk : k < i
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_finRange]
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · simp [Fin.lt_def]; exact hk
    · rw [List.getElem_append_right (by simp; omega), List.getElem_drop, List.getElem_finRange]
      rw [Fin.succAbove_of_le_castSucc]
      · ext; simp; omega
      · simp [Fin.le_def]; omega

section CoxIdentity

variable {Q : Mat (m + 1)} (hQ : IsSkew Q) (hup : UpperLabelled Q)
include hQ hup

/-- **`s_{[I_i]} Φ = s_0 ⋯ ŝ_i ⋯ s_m`.** -/
theorem refl_injClass_mul_coxeter (i : Fin (m + 1)) :
    reflMat (cartan Q) (injClass Q i) * coxeter Q =
      ((List.finRange m).map fun a => reflMat (cartan Q) (simple (i.succAbove a))).prod := by
  have hS := isCartanLike_cartan hQ
  set s : Fin (m + 1) → Mat (m + 1) := fun a => reflMat (cartan Q) (simple a) with hs
  set L := List.finRange (m + 1)
  set w := ((L.take i).map s).prod
  set v' := ((L.drop (i + 1)).map s).prod
  have hL : L = L.take i ++ i :: L.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop (i : ℕ) L]
    congr 1
    rw [List.drop_eq_getElem_cons (by have := i.isLt; simp [L]; omega)]
    simp [L]
  have hcox : coxeter Q = w * s i * v' := by
    rw [coxeter, reflProd]
    change (L.map s).prod = _
    rw [hL, List.map_append, List.prod_append, List.map_cons, List.prod_cons, Matrix.mul_assoc]
  have hI : injClass Q i = w *ᵥ simple i := (prefix_refl_simple hQ hup i).symm
  have hw : ∀ x y, bil (cartan Q) (w *ᵥ x) (w *ᵥ y) = bil (cartan Q) x y :=
    bil_prod_simple hS (L.take i)
  have hss : s i * s i = 1 := reflMat_mul_self' (bil_simple_simple hS i)
  calc reflMat (cartan Q) (injClass Q i) * coxeter Q
      = reflMat (cartan Q) (w *ᵥ simple i) * w * s i * v' := by
        rw [hI, hcox, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = w * (s i * s i) * v' := by
        rw [reflMat_conj_mul hw, Matrix.mul_assoc w, Matrix.mul_assoc w]
    _ = w * v' := by rw [hss, Matrix.mul_one]
    _ = _ := by
        rw [← List.prod_append, ← List.map_append, finRange_take_append_drop, List.map_map]
        rfl

end CoxIdentity

/-! ### Restricted seeds -/

/-- Delete position `l` (rows and columns of `B`, columns of `C`) and the row `i` of `C`. -/
def resSeed (i l : Fin (m + 1)) (t : Seed (m + 1)) : Seed m :=
  ⟨t.B.submatrix l.succAbove l.succAbove, fun r c => t.C (i.succAbove r) (l.succAbove c)⟩

/-- Restriction commutes with mutation at positions `≠ l` (entrywise; no hypotheses). -/
lemma resSeed_mutate (i l : Fin (m + 1)) (t : Seed (m + 1)) (k : Fin m) :
    resSeed i l (t.mutate (l.succAbove k)) = (resSeed i l t).mutate k := by
  refine Seed.ext' ?_ ?_
  · exact submatrix_mutate (Fin.succAbove_right_injective) k t.B
  · funext r c
    simp only [resSeed, Seed.mutate, Fin.succAbove_right_inj, submatrix_apply]

lemma resSeed_foldl (i l : Fin (m + 1)) (t : Seed (m + 1)) (ks : List (Fin m)) :
    resSeed i l ((ks.map l.succAbove).foldl (fun t k => t.mutate k) t) =
      ks.foldl (fun t k => t.mutate k) (resSeed i l t) := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih => simp only [List.map_cons, List.foldl_cons, ih, resSeed_mutate]

lemma C_apply_eq_bil {k : ℕ} (M : Mat k) (t : Seed k) (a b : Fin k) :
    (t.Cᵀ * M * t.C) a b = bil M (t.cvec a) (t.cvec b) := by
  have := transpose_colMat_mul_mul_colMat_apply M t.cvec t.cvec a b
  have e : colMat t.cvec = t.C := by ext; rfl
  rwa [e] at this

/-- **The restricted seed is a seed of `Q ∖ i`** (Speyer–Thomas, both directions). -/
theorem exists_res_seed {Q : Mat (m + 1)} (hQ : IsSkew Q) (hup : UpperLabelled Q)
    (hpd : FiniteType.PosDef (cartan Q)) (P : List (Fin (m + 1))) (l i : Fin (m + 1))
    (hcl : (seedOf Q P).cvec l = injClass Q i)
    (hneg : ∀ j, j ≠ l → Nonpos ((seedOf Q P).cvec j))
    (hsupp : ∀ j, j ≠ l → (seedOf Q P).C i j = 0) :
    ∃ (ks : List (Fin m)) (σ : Equiv.Perm (Fin m)),
      resSeed i l (seedOf Q P) = (seedOf (Qdel Q i) ks).perm σ := by
  set t := seedOf Q P with ht
  set v : Fin m → Vec m := fun a r => t.C (i.succAbove r) (l.succAbove a) with hvdef
  have hv : ∀ a, ins i (v a) = t.cvec (l.succAbove a) := fun a =>
    ins_restrict (v := t.cvec (l.succAbove a)) (hsupp _ (Fin.succAbove_ne l a))
  obtain ⟨h1, h2, τ, hτ1, hτ2⟩ := (speyerThomas' Q hQ hup t.cvec).1 ⟨P, 1, fun a => rfl⟩
  have hroot0 : ∀ a, t.cvec a ≠ 0 := fun a h => by
    have := (h1 a).bil_self (isCartanLike_cartan hQ)
    rw [h] at this; simp [bil] at this
  have hτ0 : τ 0 = l := by
    by_contra hne
    have hb : 0 < τ.symm l := by
      rw [Fin.pos_iff_ne_zero]; intro h; apply hne; rw [← h, τ.apply_symm_apply]
    apply hτ1 0 (τ.symm l) hb
    refine ⟨hneg _ hne, ?_⟩
    rw [τ.apply_symm_apply, hcl]
    exact injClass_nonneg (B := Q) hup i
  have hne' : ∀ a : Fin m, τ a.succ ≠ l := fun a h => by
    rw [← hτ0] at h; exact Fin.succ_ne_zero a (τ.injective h)
  choose f hf using fun a => Fin.exists_succAbove_eq (hne' a)
  have finj : Function.Injective f := fun a b h => by
    have := congrArg l.succAbove h; rw [hf, hf] at this
    exact Fin.succ_injective _ (τ.injective this)
  set τ'' := Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj) with hτ''
  have hτ''a : ∀ a, l.succAbove (τ'' a) = τ a.succ := fun a => hf a
  have hvne : ∀ a, v a ≠ 0 := fun a h => by
    apply hroot0 (l.succAbove a); rw [← hv, h, ins_zero]
  have hvneg : ∀ a, Nonpos (v a) := fun a r => hneg _ (Fin.succAbove_ne l a) _
  have hroot : ∀ a, IsRealRoot (cartan (Qdel Q i)) (v a) := fun a => by
    have hb : bil (cartan (Qdel Q i)) (v a) (v a) = 2 := by
      rw [← bil_cartan_ins, hv]; exact (h1 _).bil_self (isCartanLike_cartan hQ)
    have hr := isRealRoot_of_bil (Qdel_isSkew hQ i) (Qdel_posDef hpd i) (β := -v a)
      (fun r => by have := hvneg a r; simp only [Pi.neg_apply]; omega) (neg_ne_zero.2 (hvne a))
      (by rw [bil_neg_left, bil_neg_right, neg_neg, hb])
    simpa using hr.neg (isCartanLike_cartan (Qdel_isSkew hQ i))
  have hpair : ∀ a b, a ≠ b → SameSign (v a) (v b) →
      bil (cartan (Qdel Q i)) (v a) (v b) ≤ 0 := fun a b hab _ => by
    rw [← bil_cartan_ins, hv, hv]
    exact h2 _ _ (fun e => hab (Fin.succAbove_right_injective e))
      (Or.inr ⟨hneg _ (Fin.succAbove_ne _ _), hneg _ (Fin.succAbove_ne _ _)⟩)
  have hpf : ∀ a b, a < b → ¬ (Nonpos (v (τ'' a)) ∧ Nonneg (v (τ'' b))) := by
    rintro a b - ⟨-, hb⟩
    apply hvne (τ'' b); funext r; have := hb r; have := hvneg (τ'' b) r; simp only [Pi.zero_apply]; omega
  have hcox : reflProd (cartan (Qdel Q i)) (v ∘ τ'') = coxeter (Qdel Q i) := by
    apply mat_ext; intro x; apply ins_injective i
    have e1 : ins i (reflProd (cartan (Qdel Q i)) (v ∘ τ'') *ᵥ x) =
        ((List.finRange m).map fun a => reflMat (cartan Q) (t.cvec (τ a.succ))).prod *ᵥ ins i x := by
      rw [reflProd, ← prod_ins]
      congr 3; funext a
      rw [Function.comp_apply, hv, hτ''a]
    have e2 : reflMat (cartan Q) (injClass Q i) *
        ((List.finRange m).map fun a => reflMat (cartan Q) (t.cvec (τ a.succ))).prod = coxeter Q := by
      rw [← hτ2, reflProd, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
      congr 2
      · rw [Function.comp_apply, hτ0, hcl]
    have hII : bil (cartan Q) (injClass Q i) (injClass Q i) = 2 :=
      (injClass_isRealRoot hQ hup i).bil_self (isCartanLike_cartan hQ)
    have e3 : ((List.finRange m).map fun a => reflMat (cartan Q) (t.cvec (τ a.succ))).prod =
        reflMat (cartan Q) (injClass Q i) * coxeter Q := by
      rw [← e2, ← Matrix.mul_assoc, reflMat_mul_self' hII, Matrix.one_mul]
    rw [e1, e3, refl_injClass_mul_coxeter hQ hup i, coxeter, reflProd]
    simp_rw [← ins_simple i]
    exact prod_ins Q i simple _ x
  obtain ⟨ks, ℓ, hks⟩ := (speyerThomas' (Qdel Q i) (Qdel_isSkew hQ i) (Qdel_upper hup i) v).2
    ⟨hroot, hpair, τ'', hpf, hcox⟩
  have hC : ∀ r c, (resSeed i l t).C r c = (seedOf (Qdel Q i) ks).C r (ℓ c) := fun r c => by
    have := congrFun (hks c) r; simp only [Seed.cvec] at this; rw [this]; rfl
  refine ⟨ks, ℓ, Seed.ext' ?_ ?_⟩
  · rw [Seed.perm_B, ST.exchange_eq_cT_mul_mul_c' _ (Qdel_isSkew hQ i) (Qdel_upper hup i) ks]
    ext a b
    simp only [relabel, submatrix_apply, resSeed]
    rw [ht, ST.exchange_eq_cT_mul_mul_c' Q hQ hup P, ← ht, C_apply_eq_bil, C_apply_eq_bil, ← hv, ← hv,
      bil_ins]
    exact congrArg₂ (bil (Qdel Q i)) (hks a).symm (hks b).symm
  · funext r c; rw [hC, Seed.perm_C]

end QuiverMutation.FZCount

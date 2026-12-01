import QuiverMutation.Collatz.Tern.Lambda
import QuiverMutation.Collatz.Tern.Base

/-!
# The `K`-structure of the ternary base group

`docs/collatz/BAND-BLUEPRINT.md`, §8a (III). In the model `B3 = FreeGroup Γ ⋊ Γ ≅ BS(1,3) ∗ ⟨b⟩`:

* `K3 = ker(B3 → Γ) = inl (FreeGroup Γ)`, free on the letters `b_γ` (`mem_K3_iff`, `mem_K3_iff'`);
* reduced forms: the letters of a product come from the factors (`mem_toWord_mul`, `mem_toWord_prod`);
* the associated subgroups `θ3 M c (B3)` act on `K`-letters by the index maps `eaff M c` (which preserve the
  `p`-exponent), and reduced letters descend: **`mem_toWord_θ3`** (via `toWord_map_of_injective`);
* corridor sides are words in the generators `sideGen M c = (a^M, p, b_c)`; **`side_cost_ge`**: a side word that ends
  in `K` and whose reduced `K`-part contains the level-`0` letter `b_{Mk+c}` has length at least `2 λ(k) + 1`
  (the prefix before that letter projects to `a^{Mk}`, the suffix back to `a^{-Mk}`).
-/

namespace Collatz.Tern

open WordProblem Multiplicative Collatz

/-! ### `K = ker(B3 → Γ)` -/

/-- `K = ker(B3 → Γ)`. -/
noncomputable def K3 : Subgroup B3 := (SemidirectProduct.rightHom : B3 →* Γ).ker

theorem mem_K3_iff (x : B3) : x ∈ K3 ↔ x.right = 1 := by
  rw [K3, MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right]

theorem mem_K3_iff' (x : B3) : x ∈ K3 ↔ ∃ f : FreeGroup Γ, x = SemidirectProduct.inl f := by
  rw [mem_K3_iff]
  constructor
  · intro h
    exact ⟨x.left, SemidirectProduct.ext rfl h⟩
  · rintro ⟨f, rfl⟩
    rfl

/-! ### Reduced forms -/

theorem mem_toWord_mul {x y : FreeGroup Γ} {q : Γ × Bool} (h : q ∈ (x * y).toWord) :
    q ∈ x.toWord ∨ q ∈ y.toWord := by
  rw [FreeGroup.toWord_mul] at h
  exact List.mem_append.1 ((FreeGroup.Red.sublist FreeGroup.reduce.red).subset h)

theorem mem_toWord_prod : ∀ (l : List (FreeGroup Γ)) {q : Γ × Bool}, q ∈ l.prod.toWord → ∃ x ∈ l, q ∈ x.toWord
  | [], q, h => by simp at h
  | x :: l, q, h => by
    rw [List.prod_cons] at h
    rcases mem_toWord_mul h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, h⟩ := mem_toWord_prod l h
      exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem toWord_map_of_injective {e : Γ → Γ} (he : Function.Injective e) (f : FreeGroup Γ) :
    (FreeGroup.map e f).toWord = f.toWord.map (fun q => (e q.1, q.2)) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := f)]
  rw [FreeGroup.map.mk, FreeGroup.toWord_mk]
  apply FreeGroup.IsReduced.reduce_eq
  have h := FreeGroup.isReduced_toWord (x := f)
  unfold FreeGroup.IsReduced at h ⊢
  rw [List.isChain_map]
  exact h.imp fun a b hab heq => hab (he heq)

/-- **Reduced-letter descent through `θ3`.** -/
theorem mem_toWord_θ3 {M : ℤ} (c : ℤ) (hM : M ≠ 0) (g : B3) (γ : Γ) (s : Bool) :
    (γ, s) ∈ (θ3 M c g).left.toWord ↔ ∃ δ, eaff M c δ = γ ∧ (δ, s) ∈ g.left.toWord := by
  rw [θ3_left, toWord_map_of_injective (eaff_injective c hM), List.mem_map]
  constructor
  · rintro ⟨⟨δ, s'⟩, hq, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨δ, rfl, hq⟩
  · rintro ⟨δ, rfl, hq⟩
    exact ⟨(δ, s), hq, rfl⟩

/-! ### Corridor sides -/

/-- The generators `(a^M, p, b_c)` of the associated subgroup `θ3 M c (B3)`. -/
noncomputable def sideGen (M c : ℤ) : Fin 3 → B3 := ![A3 ^ M, P3, bb3 (cΓ c)]

theorem sideGen_eq (M c : ℤ) (j : Fin 3) : sideGen M c j = θ3 M c (![A3, P3, b3] j) := by
  fin_cases j
  · simp [sideGen, θ3_A3]
  · simp [sideGen, θ3_P3]
  · simp [sideGen, θ3_b3]

/-- The `a, p`-letters of a side word (the `b`-letters project trivially to `Γ`). -/
def projW (w : List (Fin 3 × Bool)) : Word 2 :=
  w.filterMap fun q => if q.1 = 0 then some (0, q.2) else if q.1 = 1 then some (1, q.2) else none

theorem projW_append (w w' : List (Fin 3 × Bool)) : projW (w ++ w') = projW w ++ projW w' :=
  List.filterMap_append

theorem projW_length (w : List (Fin 3 × Bool)) : (projW w).length ≤ w.length :=
  List.length_filterMap_le _ _

/-- The `Γ`-image of a side generator. -/
noncomputable def sideΓ (M : ℤ) (q : Fin 3 × Bool) : Γ :=
  if q.1 = 0 then (if q.2 then aΓ ^ M else (aΓ ^ M)⁻¹)
  else if q.1 = 1 then (if q.2 then pΓ else pΓ⁻¹) else 1

/-- The `b`-letters of a side word, with their indices. -/
noncomputable def klist (M c : ℤ) : List (Fin 3 × Bool) → List (Γ × Bool)
  | [] => []
  | q :: w => if q.1 = 2 then (cΓ c, q.2) :: klist M c w
      else (klist M c w).map fun r => (sideΓ M q * r.1, r.2)

theorem sideΓ_eq (M : ℤ) (q : Fin 3 × Bool) (hq : q.1 ≠ 2) :
    sideΓ M q = θΓ M (evalW ![aΓ, pΓ] (projW [q])) := by
  obtain ⟨j, b⟩ := q
  fin_cases j
  · cases b <;> simp [sideΓ, projW, θΓ_aΓ]
  · cases b <;> simp [sideΓ, projW, θΓ_pΓ]
  · exact absurd rfl hq

theorem A3_zpow_eq (M : ℤ) : A3 ^ M = SemidirectProduct.inr (aΓ ^ M) := by rw [A3, map_zpow]

theorem left_inr_mul (g : Γ) (x : B3) :
    (SemidirectProduct.inr g * x).left = FreeGroup.map (fun y => g * y) x.left := by
  rw [SemidirectProduct.mul_left, SemidirectProduct.left_inr, one_mul]; rfl

theorem right_inr_mul (g : Γ) (x : B3) : (SemidirectProduct.inr g * x).right = g * x.right := by
  rw [SemidirectProduct.mul_right, SemidirectProduct.right_inr]

/-- One `Γ`-letter in front of a side word. -/
theorem side_cons_inr (M c : ℤ) (q : Fin 3 × Bool) (hq : q.1 ≠ 2) (w : List (Fin 3 × Bool))
    (g : Γ) (hg : (if q.2 then sideGen M c q.1 else (sideGen M c q.1)⁻¹) = SemidirectProduct.inr g)
    (hgΓ : g = sideΓ M q)
    (ih1 : (evalW (sideGen M c) w).left = FreeGroup.mk (klist M c w))
    (ih2 : (evalW (sideGen M c) w).right = θΓ M (evalW ![aΓ, pΓ] (projW w))) :
    (evalW (sideGen M c) (q :: w)).left = FreeGroup.mk (klist M c (q :: w)) ∧
      (evalW (sideGen M c) (q :: w)).right = θΓ M (evalW ![aΓ, pΓ] (projW (q :: w))) := by
  have he : evalW (sideGen M c) (q :: w) = SemidirectProduct.inr g * evalW (sideGen M c) w := by
    rw [evalW_cons, ← hg]
    obtain ⟨j, b⟩ := q
    cases b <;> rfl
  rw [he]
  refine ⟨?_, ?_⟩
  · rw [left_inr_mul, ih1, FreeGroup.map.mk, klist, if_neg hq, hgΓ]
  · rw [right_inr_mul, ih2, hgΓ, sideΓ_eq M q hq, ← map_mul, ← evalW_append, ← projW_append]
    rfl

/-- **The side-word decomposition**: `K`-part and `Γ`-part of a side word. -/
theorem evalW_side (M c : ℤ) : ∀ w : List (Fin 3 × Bool),
    (evalW (sideGen M c) w).left = FreeGroup.mk (klist M c w) ∧
      (evalW (sideGen M c) w).right = θΓ M (evalW ![aΓ, pΓ] (projW w))
  | [] => ⟨rfl, by simp [projW]⟩
  | q :: w => by
    obtain ⟨ih1, ih2⟩ := evalW_side M c w
    obtain ⟨j, b⟩ := q
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl | rfl
    · refine side_cons_inr M c (0, b) (show (0 : Fin 3) ≠ 2 by decide) w (if b then aΓ ^ M else (aΓ ^ M)⁻¹) ?_ ?_ ih1 ih2
      · cases b <;> simp [sideGen, A3_zpow_eq]
      · cases b <;> simp [sideΓ]
    · refine side_cons_inr M c (1, b) (show (1 : Fin 3) ≠ 2 by decide) w (if b then pΓ else pΓ⁻¹) ?_ ?_ ih1 ih2
      · cases b <;> simp [sideGen, P3]
      · cases b <;> simp [sideΓ]
    · have hp : projW ((2, b) :: w) = projW w := by simp [projW]
      have hk : klist M c ((2, b) :: w) = (cΓ c, b) :: klist M c w := by simp [klist]
      rw [hp, hk, evalW_cons]
      cases b
      · have e : cond false (sideGen M c 2) (sideGen M c 2)⁻¹ =
            SemidirectProduct.inl (FreeGroup.of (cΓ c))⁻¹ := by
          simp [sideGen, bb3]
        rw [e, SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
          map_one, MulAut.one_apply, ih1, SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul, ih2]
        exact ⟨rfl, rfl⟩
      · have e : cond true (sideGen M c 2) (sideGen M c 2)⁻¹ = SemidirectProduct.inl (FreeGroup.of (cΓ c)) := by
          simp [sideGen, bb3]
        rw [e, SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
          map_one, MulAut.one_apply, ih1, SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul, ih2]
        exact ⟨rfl, rfl⟩

/-- A letter of `klist` comes from an occurrence of `b_c^{±1}` after a prefix with the right projection. -/
theorem mem_klist (M c : ℤ) : ∀ (w : List (Fin 3 × Bool)) {δ : Γ} {s : Bool}, (δ, s) ∈ klist M c w →
    ∃ w₁ w₂, w = w₁ ++ (2, s) :: w₂ ∧ δ = θΓ M (evalW ![aΓ, pΓ] (projW w₁)) * cΓ c
  | [], δ, s, h => by simp [klist] at h
  | q :: w, δ, s, h => by
    by_cases hq : q.1 = 2
    · simp only [klist, hq, if_true, List.mem_cons] at h
      rcases h with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[], w, ?_, by simp [projW]⟩
        obtain ⟨j, b⟩ := q
        simp only at hq
        subst hq
        rfl
      · obtain ⟨w₁, w₂, rfl, hδ⟩ := mem_klist M c w h
        refine ⟨q :: w₁, w₂, rfl, ?_⟩
        have hp : projW (q :: w₁) = projW w₁ := by
          obtain ⟨j, b⟩ := q
          simp only at hq
          subst hq
          simp [projW]
        rw [hp, hδ]
    · simp only [klist, hq, if_false, List.mem_map] at h
      obtain ⟨⟨δ', s'⟩, hmem, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨w₁, w₂, rfl, hδ⟩ := mem_klist M c w hmem
      refine ⟨q :: w₁, w₂, rfl, ?_⟩
      rw [hδ, sideΓ_eq M q hq, ← mul_assoc, ← map_mul, show q :: w₁ = [q] ++ w₁ from rfl, projW_append,
        evalW_append]

theorem lam3_neg (k : ℤ) : lam3 (-k) = lam3 k := by
  have key : ∀ k : ℤ, lam3 (-k) ≤ lam3 k := by
    intro k
    obtain ⟨w, hl, hw⟩ := lam3_spec k
    have h1 : evalW ![aΓ, pΓ] (invWord w) = aΓ ^ (-k) := by rw [evalW_invWord, hw, zpow_neg]
    have h2 : (invWord w).length = w.length := by simp [invWord]
    exact (lam3_le _ _ h1).trans (h2 ▸ hl)
  exact le_antisymm (key k) (by simpa using key (-k))

/-- **The corridor-side cost bound.** -/
theorem side_cost_ge {M : ℤ} (c : ℤ) (hM : M ≠ 0) (w : List (Fin 3 × Bool)) (k : ℤ) (s : Bool)
    (hK : (evalW (sideGen M c) w).right = 1)
    (hb : (SemidirectProduct.inl (ofAdd (((M * k + c : ℤ)) : Z3)), s) ∈
      (evalW (sideGen M c) w).left.toWord) :
    2 * lam3 k + 1 ≤ w.length := by
  obtain ⟨hl, hr⟩ := evalW_side M c w
  rw [hl, FreeGroup.toWord_mk] at hb
  have hb' := (FreeGroup.Red.sublist FreeGroup.reduce.red).subset hb
  obtain ⟨w₁, w₂, rfl, hδ⟩ := mem_klist M c w hb'
  -- the prefix projects to `a^k`
  have e : θΓ M (aΓ ^ k) * cΓ c = SemidirectProduct.inl (ofAdd (((M * k + c : ℤ)) : Z3)) := by
    rw [map_zpow, θΓ_aΓ, ← zpow_mul, cΓ, ← zpow_add, aΓ_zpow]
  have h1 : θΓ M (evalW ![aΓ, pΓ] (projW w₁)) = θΓ M (aΓ ^ k) :=
    mul_right_cancel (hδ.symm.trans e.symm)
  have hpre : evalW ![aΓ, pΓ] (projW w₁) = aΓ ^ k := θΓ_injective hM h1
  -- the suffix projects back
  rw [hr, projW_append] at hK
  have hK' : evalW ![aΓ, pΓ] (projW w₁ ++ projW ((2, s) :: w₂)) = 1 :=
    θΓ_injective hM (hK.trans (map_one _).symm)
  have hp2 : projW ((2, s) :: w₂) = projW w₂ := by simp [projW]
  rw [hp2, evalW_append, hpre] at hK'
  have hsuf : evalW ![aΓ, pΓ] (projW w₂) = aΓ ^ (-k) := by
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right hK'
  have l1 := (lam3_le k _ hpre).trans (projW_length w₁)
  have l2 := (lam3_le (-k) _ hsuf).trans (projW_length w₂)
  rw [lam3_neg] at l2
  simp only [List.length_append, List.length_cons]
  omega

end Collatz.Tern

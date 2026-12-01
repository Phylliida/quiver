import QuiverMutation.SmallCancel.Band.Seg

/-!
# The band count, part 4: certified indices and the region bound

`docs/collatz/BAND-BLUEPRINT.md`, §8.

* `wtE`: the weight of an extended Collatz edge (`2 λ(⌊m/2⌋) + 1` from an integer `m`, `0` otherwise);
* `Cert R`: level-0 indices with an extended weighted walk to `1` of weight `≤ R`;
* `cert_step`: a side letter transported along a corridor of `|w|` faces is certified at `R + |w|`
  (`side_cost_ge` bounds the edge weight by `|w|`).
-/

namespace SmallCancel.Band

open SmallCancel.Diagram Collatz Collatz.Tern WordProblem Multiplicative

open Classical in
/-- The weight of an extended edge from `y`. -/
noncomputable def wtE (y : Z3) : ℕ :=
  if h : ∃ m : ℤ, y = (m : Z3) then 2 * lam3 (h.choose / 2) + 1 else 0

theorem wtE_coe (m : ℤ) : wtE (m : Z3) = 2 * lam3 (m / 2) + 1 := by
  have h : ∃ m' : ℤ, (m : Z3) = (m' : Z3) := ⟨m, rfl⟩
  rw [wtE, dif_pos h]
  have : h.choose = m := intCast_z3_injective h.choose_spec.symm
  simp only [this]

/-- Certified indices: level `0`, with an extended walk to `1` of weight `≤ R`. -/
def Cert (R : ℕ) : Set Γ :=
  {γ | γ.right = 1 ∧ ∃ w, w ≤ R ∧ EWWithin wtE w (toAdd γ.left)}

theorem Cert_mono {R R' : ℕ} (h : R ≤ R') : Cert R ⊆ Cert R' := fun γ ⟨h1, w, hw, hW⟩ =>
  ⟨h1, w, hw.trans h, hW⟩

theorem one_mem_Cert (R : ℕ) : SemidirectProduct.inl (ofAdd (1 : Z3)) ∈ Cert R :=
  ⟨rfl, 0, Nat.zero_le _, EWWithin.base⟩

theorem Cext_two_mul (y : Z3) : Cext (2 * y) = y :=
  ((eStep_iff (2 * y) y).1 (Or.inl rfl)).symm

theorem Cext_two_mul_add_one (k : Z3) : Cext (2 * k + 1) = 6 * k + 4 :=
  ((eStep_iff (2 * k + 1) (6 * k + 4)).1 (Or.inr ⟨k, rfl, rfl⟩)).symm

theorem int_of_two_mul {x : Z3} {m : ℤ} (h : 2 * x = (m : Z3)) : ∃ k : ℤ, x = (k : Z3) ∧ m = 2 * k := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
  · refine ⟨k, two_mul_cancel (by rw [h, hk]; push_cast; ring), hk⟩
  · exfalso
    exact z3_not_even_odd (x := (m : Z3)) (y := x) (y' := (k : Z3)) h.symm (by rw [hk]; push_cast; ring)

theorem int_of_two_mul_add_one {x : Z3} {m : ℤ} (h : 2 * x + 1 = (m : Z3)) :
    ∃ k : ℤ, x = (k : Z3) ∧ m = 2 * k + 1 := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' m
  · exfalso
    exact z3_not_even_odd (x := (m : Z3)) (y := (k : Z3)) (y' := x) (by rw [hk]; push_cast; ring) h.symm
  · refine ⟨k, two_mul_cancel ?_, hk⟩
    have : 2 * x + 1 = 2 * (k : Z3) + 1 := by rw [h, hk]; push_cast; ring
    linear_combination this

theorem ewW_le {w w' : ℕ} {x : Z3} (h : EWWithin wtE w x) (hle : w ≤ w') : EWWithin wtE w' x := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.mono

theorem evalW_sideGen_θ3 (M c : ℤ) (w : List (Fin 3 × Bool)) :
    evalW (sideGen M c) w = θ3 M c (evalW ![A3, P3, b3] w) := by
  rw [← evalW_hom]
  congr 1
  funext j
  exact sideGen_eq M c j

theorem eq_inl_of_right {δ : Γ} (h : δ.right = 1) : δ = SemidirectProduct.inl δ.left := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right δ, h, map_one, mul_one]

theorem eaff_left_of (M c : ℤ) {δ : Γ} (h : δ.right = 1) :
    (eaff M c δ).left = ofAdd ((M : Z3) * toAdd δ.left + c) := by
  have e := eaff_inl M c (toAdd δ.left)
  rw [ofAdd_toAdd, ← eq_inl_of_right h] at e
  rw [e]
  rfl

/-- **Transfer of certified letters across a corridor** (`θ3 M' c' g` certified ⇒ `θ3 M c g` certified). -/
theorem KC_transfer {M c M' c' : ℤ} (hM : M ≠ 0) (hM' : M' ≠ 0) (c₀ : ℤ) {g : B3} {R L : ℕ}
    (hcost : ∀ δ s, (δ, s) ∈ g.left.toWord → δ.right = 1 → wtE (2 * toAdd δ.left + c₀) ≤ L)
    (hedge : ∀ (y : Z3) (w' : ℕ), EWWithin wtE w' ((M' : Z3) * y + c') →
      EWWithin wtE (w' + wtE (2 * y + c₀)) ((M : Z3) * y + c))
    (h : θ3 M' c' g ∈ KC (Cert R)) : θ3 M c g ∈ KC (Cert (R + L)) := by
  have hg : g.right = 1 := by
    have h1 := h.1
    rw [θ3_right] at h1
    exact θΓ_injective hM' (h1.trans (map_one _).symm)
  refine ⟨by rw [θ3_right, hg, map_one], fun q hq => ?_⟩
  obtain ⟨γ, s⟩ := q
  obtain ⟨δ, rfl, hδ⟩ := (mem_toWord_θ3 c hM g γ s).1 hq
  have hδ' : (eaff M' c' δ, s) ∈ (θ3 M' c' g).left.toWord := (mem_toWord_θ3 c' hM' g _ s).2 ⟨δ, rfl, hδ⟩
  obtain ⟨hr, w', hw', hW⟩ := h.2 _ hδ'
  have hδr : δ.right = 1 := by rwa [eaff_right] at hr
  rw [eaff_left_of M' c' hδr, toAdd_ofAdd] at hW
  refine ⟨by rw [eaff_right]; exact hδr, w' + wtE (2 * toAdd δ.left + c₀), ?_, ?_⟩
  · have := hcost δ s hδ hδr
    show w' + wtE (2 * toAdd δ.left + c₀) ≤ R + L
    omega
  · rw [eaff_left_of M c hδr, toAdd_ofAdd]
    exact hedge _ _ hW

/-- **The edge weight is paid by the corridor length** (`side_cost_ge`). -/
theorem wt_le (w : List (Fin 3 × Bool)) {c₀ : ℤ} (hc0 : 0 ≤ c₀) (hc1 : c₀ < 2) (δ : Γ) (s : Bool)
    (hδ : (δ, s) ∈ (evalW ![A3, P3, b3] w).left.toWord) (hr : (evalW ![A3, P3, b3] w).right = 1)
    (hδr : δ.right = 1) : wtE (2 * toAdd δ.left + c₀) ≤ w.length := by
  classical
  by_cases hm : ∃ m : ℤ, 2 * toAdd δ.left + c₀ = (m : Z3)
  · obtain ⟨m, hm⟩ := hm
    obtain ⟨k, hk, hmk⟩ := int_of_two_mul (x := toAdd δ.left) (m := m - c₀)
      (by rw [Int.cast_sub, ← hm]; ring)
    rw [hm, wtE_coe, show m / 2 = k by omega]
    have hmem : (eaff 2 c₀ δ, s) ∈ (evalW (sideGen 2 c₀) w).left.toWord := by
      rw [evalW_sideGen_θ3]
      exact (mem_toWord_θ3 c₀ (by norm_num) _ _ s).2 ⟨δ, rfl, hδ⟩
    have he : eaff 2 c₀ δ = SemidirectProduct.inl (ofAdd (((2 * k + c₀ : ℤ)) : Z3)) := by
      have e := eaff_inl 2 c₀ (toAdd δ.left)
      rw [ofAdd_toAdd, ← eq_inl_of_right hδr] at e
      rw [e, hk]
      congr 2
      push_cast; ring
    rw [he] at hmem
    refine side_cost_ge c₀ (by norm_num) w k s ?_ hmem
    rw [evalW_sideGen_θ3, θ3_right, hr, map_one]
  · have : wtE (2 * toAdd δ.left + c₀) = 0 := by rw [wtE, dif_neg hm]
    omega

/-- **Certification across a corridor of `t,s`-faces.** -/
theorem cert_side {σ : Fin 6 × Bool} (hσ : stTS σ = true) (w : List (Fin 3 × Bool)) (R : ℕ)
    (h : evalW (sideGen ((dat σ).2.2.1 : ℤ) ((dat σ).2.2.2 : ℤ)) w ∈ KC (Cert R)) :
    evalW (sideGen ((dat σ).1 : ℤ) ((dat σ).2.1 : ℤ)) w ∈ KC (Cert (R + w.length)) := by
  rw [evalW_sideGen_θ3] at h ⊢
  set g := evalW ![A3, P3, b3] w with hgdef
  have hg : g.right = 1 := by
    have h1 := h.1
    rw [θ3_right] at h1
    have hne : (((dat σ).2.2.1 : ℕ) : ℤ) ≠ 0 := by
      rcases σ with ⟨j, b⟩
      have : j = 2 ∨ j = 3 := by simpa [stTS] using hσ
      rcases this with rfl | rfl <;> cases b <;> simp [dat]
    exact θΓ_injective hne (h1.trans (map_one _).symm)
  rcases σ with ⟨j, b⟩
  have hj : j = 2 ∨ j = 3 := by simpa [stTS] using hσ
  rcases hj with rfl | rfl <;> cases b
  · -- `t⁻¹`: (2,0,1,0)
    simp only [dat, if_true, Bool.false_eq_true, if_false] at h ⊢
    refine KC_transfer (by norm_num) (by norm_num) 0
      (fun δ s hδ hδr => wt_le w le_rfl (by norm_num) δ s hδ hg hδr) (fun y w' hW => ?_) h
    have := EWWithin.bwd (wt := wtE) (x := 2 * y + ((0 : ℤ) : Z3))
      (by rw [show 2 * y + ((0 : ℤ) : Z3) = 2 * y by simp, Cext_two_mul]; simpa using hW)
    simpa using this
  · -- `t`: (1,0,2,0)
    simp only [dat, if_true] at h ⊢
    refine KC_transfer (by norm_num) (by norm_num) 0
      (fun δ s hδ hδr => wt_le w le_rfl (by norm_num) δ s hδ hg hδr) (fun y w' hW => ?_) h
    have := EWWithin.fwd (wt := wtE) (x := 2 * y + ((0 : ℤ) : Z3)) (w := w') (by simpa using hW)
    rw [show 2 * y + ((0 : ℤ) : Z3) = 2 * y by simp, Cext_two_mul] at this
    simpa using this
  · -- `s⁻¹`: (2,1,6,4)
    simp only [dat, show ((3 : Fin 6) = 2) = False by decide, if_false, Bool.false_eq_true] at h ⊢
    refine KC_transfer (by norm_num) (by norm_num) 1
      (fun δ s hδ hδr => wt_le w (by norm_num) (by norm_num) δ s hδ hg hδr) (fun y w' hW => ?_) h
    have := EWWithin.bwd (wt := wtE) (x := 2 * y + ((1 : ℤ) : Z3))
      (by rw [show 2 * y + ((1 : ℤ) : Z3) = 2 * y + 1 by simp, Cext_two_mul_add_one]; simpa using hW)
    simpa using this
  · -- `s`: (6,4,2,1)
    simp only [dat, show ((3 : Fin 6) = 2) = False by decide, if_false, if_true] at h ⊢
    refine KC_transfer (by norm_num) (by norm_num) 1
      (fun δ s hδ hδr => wt_le w (by norm_num) (by norm_num) δ s hδ hg hδr) (fun y w' hW => ?_) h
    have := EWWithin.fwd (wt := wtE) (x := 2 * y + ((1 : ℤ) : Z3)) (w := w') (by simpa using hW)
    rw [show 2 * y + ((1 : ℤ) : Z3) = 2 * y + 1 by simp, Cext_two_mul_add_one] at this
    simpa using this

end SmallCancel.Band

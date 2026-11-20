import QuiverMutation.SimpleDecide

/-!
# A computable version of the decision procedure of `writeup/simple-decidability.tex`

The bound `X(Q, U)` of Proposition 5.8 is an algebraic number. Here it is bounded, at the axis
point chosen by `std_chamber`, by the natural number `XN n β` of closed form, using the explicit
estimates already formalized for `decideMA'`: the margin `h ≥ √u δ √(ν |γ|)` (`std_height`), the
adjugate ratios `K_g ≤ |ℓ_a (yᵀU)_b| / |ℓ·y| ≤ K_c` (`K_ge`, `K_le`), and `ρ ≤ n(1+β)^n`:

  `X(Q, U) ≤ 2 ρ K_c / (δ √(ν K_g)) ≤ XN n β`  (`XQU_le`, `closed_le_XN`).

`decideSimpleC` is then an ordinary computable Lean function (a breadth-first search and a
certificate search in boxes of explicit size), and `decideSimpleC_iff` proves it correct.

* `decideSimpleC_iff`: `decideSimpleC B = true ↔ MutationAcyclic B` (axiom: `speyerThomas`).
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

/-! ### Closed form of `X(Q, U)` -/

/-- **`X(Q, U) ≤ 2 R K_c / (δ √(ν K_g))`** at a point `u` of the axis where every
`φ_u(e_k) ≥ √u δ √(ν |γ|)`. -/
theorem XQU_le {Q B'' : Mat n} (sd : SpectralData Q) {β : ℕ} (hβ : ∀ i j, |B'' i j| ≤ β)
    (hEig : EigOK (companion B'') sd.ρ) {R : ℝ} (hR : sd.ρ ≤ R) {u δ ν : ℝ} (hu : 0 < u)
    (hδ : 0 < δ) (hν : 0 < ν) (hE : 0 < |ellP sd ⬝ᵥ sd.yp|)
    (hh : ∀ k, Real.sqrt u * δ * Real.sqrt (ν * |ellP sd ⬝ᵥ sd.yp|) ≤ ev (phiU sd u) (simple k)) :
    XQU sd u (companion B'') ≤ 2 * R * Kc n β / (δ * Real.sqrt (ν * Kg n β)) := by
  have hn := pos_of_spectralData sd
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i0⟩ : Nonempty (Fin n) := inferInstance
  obtain ⟨hsimple, y, ℓ, hy, hℓ, hℓy0, hne⟩ := hEig
  have hy0 : y ≠ 0 := fun h => hℓy0 (by rw [h, dotProduct_zero])
  have hℓ0 : ℓ ≠ 0 := fun h => hℓy0 (by rw [h, zero_dotProduct])
  set U := companion B''
  set E := |ellP sd ⬝ᵥ sd.yp|
  set d := |eval sd.ρ (derivative (coxR U).charpoly)|
  have hd : 0 < d := abs_pos.2 (eval_derivative_ne_zero_of_simple hsimple)
  have hKc : ∀ a b, |ℓ a * (y ᵥ* toReal U) b| / |ℓ ⬝ᵥ y| ≤ Kc n β :=
    K_le hβ hsimple hy hy0 hℓ hℓ0 hℓy0
  have hKg : ∀ a b, Kg n β ≤ |ℓ a * (y ᵥ* toReal U) b| / |ℓ ⬝ᵥ y| := fun a b =>
    K_ge hβ hsimple hy hy0 hℓ hℓ0 hℓy0 a b (hne a b)
  have hKg0 : 0 < Kg n β := Kg_pos n β hn
  have hKc0 : 0 < Kc n β := hKg0.trans_le ((hKg i0 i0).trans (hKc i0 i0))
  have hW : ∀ a b, adjW U sd.ρ a b = d * (|ℓ a * (y ᵥ* toReal U) b| / |ℓ ⬝ᵥ y|) := by
    intro a b
    have := weighted_adj_simple (coxR U) hsimple hy hy0 hℓ hℓ0 hℓy0 (toReal U) a b
    unfold adjW
    rw [this]
    simp only [abs_mul, abs_div]
    ring
  have hup : ∀ a b, adjW U sd.ρ a b ≤ d * Kc n β := fun a b => by
    rw [hW]; exact mul_le_mul_of_nonneg_left (hKc a b) hd.le
  have hlo : ∀ a b, d * Kg n β ≤ adjW U sd.ρ a b := fun a b => by
    rw [hW]; exact mul_le_mul_of_nonneg_left (hKg a b) hd.le
  have hbdd : ∀ f : Fin n → ℝ, BddAbove (Set.range f) := fun f => (Set.finite_range f).bddAbove
  set W := ⨆ a, ⨆ b, adjW U sd.ρ a b
  have hWle : W ≤ d * Kc n β := ciSup_le fun a => ciSup_le fun b => hup a b
  have hW0 : 0 ≤ W := (abs_nonneg _).trans
    ((le_ciSup (hbdd _) i0).trans (le_ciSup (f := fun a => ⨆ b, adjW U sd.ρ a b) (hbdd _) i0))
  have hcol : ∀ a, d * Kg n β ≤ ⨆ b, adjW U sd.ρ b a := fun a =>
    (hlo i0 a).trans (le_ciSup (f := fun b => adjW U sd.ρ b a) (hbdd _) i0)
  have hrow : ∀ a, d * Kg n β ≤ ⨆ b, adjW U sd.ρ a b := fun a =>
    (hlo a i0).trans (le_ciSup (f := fun b => adjW U sd.ρ a b) (hbdd _) i0)
  have hdKg : 0 < d * Kg n β := mul_pos hd hKg0
  have hratio : ∀ D, d * Kg n β ≤ D → W / D ≤ Kc n β / Kg n β := fun D hD => by
    have hD0 : 0 < D := hdKg.trans_le hD
    rw [div_le_div_iff₀ hD0 hKg0]
    calc W * Kg n β ≤ d * Kc n β * Kg n β := mul_le_mul_of_nonneg_right hWle hKg0.le
      _ = Kc n β * (d * Kg n β) := by ring
      _ ≤ Kc n β * D := mul_le_mul_of_nonneg_left hD hKc0.le
  set m := ⨆ a, max (W / ⨆ b, adjW U sd.ρ b a) (W / ⨆ b, adjW U sd.ρ a b)
  have hm : m ≤ Kc n β / Kg n β :=
    ciSup_le fun a => max_le (hratio _ (hcol a)) (hratio _ (hrow a))
  set hmin := ⨅ k, ev (phiU sd u) (simple k)
  set hl := Real.sqrt u * δ * Real.sqrt (ν * E)
  have hl0 : 0 < hl := by positivity
  have hmin_ge : hl ≤ hmin := le_ciInf hh
  have hWd : W / d ≤ Kc n β := by rw [div_le_iff₀ hd]; linarith
  have hX : XQU sd u U = 2 * Real.sqrt (u * E * W / d) * (sd.ρ * Real.sqrt m) / hmin := rfl
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  have h1 : Real.sqrt (u * E * W / d) ≤ Real.sqrt (u * E * Kc n β) := by
    apply Real.sqrt_le_sqrt
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hWd (by positivity)
  have h2 : sd.ρ * Real.sqrt m ≤ R * Real.sqrt (Kc n β / Kg n β) :=
    mul_le_mul hR (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg _) (hρ0.le.trans hR)
  have hstep : XQU sd u U ≤ 2 * Real.sqrt (u * E * Kc n β) * (R * Real.sqrt (Kc n β / Kg n β)) / hl := by
    rw [hX]
    calc 2 * Real.sqrt (u * E * W / d) * (sd.ρ * Real.sqrt m) / hmin
        ≤ 2 * Real.sqrt (u * E * W / d) * (sd.ρ * Real.sqrt m) / hl :=
          div_le_div_of_nonneg_left (by positivity) hl0 hmin_ge
      _ ≤ 2 * Real.sqrt (u * E * Kc n β) * (R * Real.sqrt (Kc n β / Kg n β)) / hl := by
          gcongr
  refine hstep.trans (le_of_eq ?_)
  -- the algebra of square roots
  have su := Real.sqrt_pos.2 hu
  have sE := Real.sqrt_pos.2 hE
  have sν := Real.sqrt_pos.2 hν
  have sKc := Real.sqrt_pos.2 hKc0
  have sKg := Real.sqrt_pos.2 hKg0
  show 2 * Real.sqrt (u * E * Kc n β) * (R * Real.sqrt (Kc n β / Kg n β)) /
      (Real.sqrt u * δ * Real.sqrt (ν * E)) = _
  rw [Real.sqrt_mul (by positivity : 0 ≤ u * E), Real.sqrt_mul hu.le E, Real.sqrt_mul hν.le E,
    Real.sqrt_mul hν.le (Kg n β), Real.sqrt_div hKc0.le]
  have hKc2 : Real.sqrt (Kc n β) * Real.sqrt (Kc n β) = Kc n β := Real.mul_self_sqrt hKc0.le
  conv_rhs => rw [← hKc2]
  field_simp

/-! ### The closed-form natural number bound -/

/-- **The closed-form bound** for the rows of the certificates. -/
def XN (n β : ℕ) : ℕ :=
  2 * (n * (1 + β) ^ n) * KcN n β * (2 * etaInvN n (wT n β) + 2) *
    (KgInvN n (wT n β) * KgInvN n β + 1)

lemma inv_sqrt_le (x : ℝ) (hx : 0 < x) : 1 / Real.sqrt x ≤ 1 / x + 1 := by
  have hs := Real.sqrt_pos.2 hx
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  rw [div_le_iff₀ hs]
  have e : (1 / x + 1) * Real.sqrt x = (Real.sqrt x + x * Real.sqrt x) / x := by field_simp
  rw [e, le_div_iff₀ hx]
  nlinarith [sq_nonneg (Real.sqrt x - 1)]

theorem closed_le_XN (n β : ℕ) (hn : 0 < n) :
    2 * ((n * (1 + β) ^ n : ℕ) : ℝ) * Kc n β /
      (etaW n (wT n β) / (2 * (1 + etaW n (wT n β))) *
        Real.sqrt (nuLow n (wT n β) * Kg n β)) ≤ XN n β := by
  set T := wT n β
  have hη := etaW_pos n T hn
  have hν := nuLow_pos n T hn
  have hKg := Kg_pos n β hn
  have hKc := Kc_nonneg n β
  have hR : (0 : ℝ) ≤ ((n * (1 + β) ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
  have e1 : 1 / (etaW n T / (2 * (1 + etaW n T))) ≤ (2 * etaInvN n T + 2 : ℝ) := by
    have h := inv_etaW_le n T
    rw [one_div_div, show 2 * (1 + etaW n T) / etaW n T = 2 * (1 / etaW n T) + 2 by
      field_simp]
    linarith
  have e2 : 1 / Real.sqrt (nuLow n T * Kg n β) ≤ (KgInvN n T * KgInvN n β + 1 : ℝ) := by
    have h := inv_sqrt_le _ (mul_pos hν hKg)
    have h3 : 1 / (nuLow n T * Kg n β) ≤ (KgInvN n T : ℝ) * KgInvN n β := by
      rw [← one_div_mul_one_div]
      exact mul_le_mul (inv_nuLow_le n T) (inv_Kg_le n β) (by positivity) (Nat.cast_nonneg _)
    linarith
  have e3 := Kc_le n β
  have hδ0 : 0 < etaW n T / (2 * (1 + etaW n T)) := etaW_delta_pos n T hn
  have hs0 : 0 < Real.sqrt (nuLow n T * Kg n β) := Real.sqrt_pos.2 (mul_pos hν hKg)
  calc 2 * ((n * (1 + β) ^ n : ℕ) : ℝ) * Kc n β /
        (etaW n T / (2 * (1 + etaW n T)) * Real.sqrt (nuLow n T * Kg n β))
      = 2 * ((n * (1 + β) ^ n : ℕ) : ℝ) * Kc n β *
          (1 / (etaW n T / (2 * (1 + etaW n T)))) * (1 / Real.sqrt (nuLow n T * Kg n β)) := by
        field_simp
    _ ≤ 2 * ((n * (1 + β) ^ n : ℕ) : ℝ) * (KcN n β : ℝ) * (2 * etaInvN n T + 2 : ℝ) *
          (KgInvN n T * KgInvN n β + 1 : ℝ) := by
        apply mul_le_mul _ e2 (by positivity) (by positivity)
        apply mul_le_mul _ e1 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = XN n β := by simp only [XN]; push_cast; ring

/-! ### Small seed data with the closed bound -/

/-- A wild component: a certificate for `B` with quiver entries `≤ wT n β` and rows `≤ XN n β`. -/
theorem smallData_wild_closed {B Q0 : Mat n} (hB : IsSkew B) (hQskew : IsSkew Q0)
    (hQup : UpperLabelled Q0) (hQconn : IsConnected Q0) (hQwild : IsWild Q0)
    (hmut : MutEquiv Q0 B) {β : ℕ} (hβ : ∀ i j, |B i j| ≤ β) :
    SmallData (max (XN n β) (wT n β)) B := by
  obtain ⟨sd0⟩ := spectralData_nonempty hQskew hQup hQconn hQwild
  obtain ⟨Q1, sd1, hQ1skew, hQ1up, hQ1conn, hQ1wild, -, hmut1, hwin⟩ :=
    slopeRef_exists' hQskew hQup hQconn hQwild sd0
  have hn := pos_of_spectralData sd1
  obtain ⟨u1, hu1, hgen1, hstd⟩ := axis_of_window hQ1skew hQ1up sd1 hwin
  have hmutB : MutEquiv Q1 B := hmut1.trans hmut
  -- the weights of `Q₁`
  obtain ⟨-, -, -, -, hT, -, -⟩ := small_cert_axis hQ1skew hQ1up hQ1conn hQ1wild sd1 hu1
    (fun k => phi_simple_pos hQ1skew hQ1up hQ1conn hQ1wild sd1 hgen1 hstd k) hmutB hB hβ
  set T := wT n β
  -- the axis point of `std_chamber` and the margin of `std_height`
  obtain ⟨u, δ, hu, hδ, hgood, hlev⟩ := std_chamber hQ1skew hQ1up hQ1conn hQ1wild sd1 hT hstd
  set δl := etaW n T / (2 * (1 + etaW n T))
  have hδl0 : 0 < δl := etaW_delta_pos n T hn
  have hδl2 : δl ≤ 2 := etaW_delta_le n T hn
  have hδ0 : 0 < δ := hδl0.trans_le hδ
  set E := |ellP sd1 ⬝ᵥ sd1.yp|
  have hE : 0 < E := abs_pos.2 (ellP_yp_ne_zero hQ1skew hQ1up hQ1conn hQ1wild sd1)
  have hν := nuLow_pos n T hn
  have hh : ∀ k, Real.sqrt u * δl * Real.sqrt (nuLow n T * E) ≤ ev (phiU sd1 u) (simple k) := by
    intro k
    have h1 := std_height hQ1skew hQ1up hQ1conn hQ1wild sd1 hT hu hδ0 hgood hlev k
    have su := Real.sqrt_pos.2 hu
    rw [le_div_iff₀ su] at h1
    have h2 : δl ≤ min δ 2 := le_min hδ hδl2
    have h3 := Real.sqrt_nonneg (nuLow n T * E)
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg h3 su.le)]
  have hpos : ∀ k, 0 < ev (phiU sd1 u) (simple k) := fun k =>
    lt_of_lt_of_le (by positivity) (hh k)
  -- the certificate at this axis point
  obtain ⟨σ, c, hcv, hB0, hT', hEig, hr⟩ :=
    small_cert_axis hQ1skew hQ1up hQ1conn hQ1wild sd1 hu hpos hmutB hB hβ
  set B'' := relabel σ B
  have hβ'' : ∀ i j, |B'' i j| ≤ β := fun i j => hβ _ _
  have hρ : sd1.ρ ≤ ((n * (1 + β) ^ n : ℕ) : ℝ) := by
    obtain ⟨-, y, ℓ, hy, -, hℓy0, -⟩ := hEig
    have hy0 : y ≠ 0 := fun h => hℓy0 (by rw [h, dotProduct_zero])
    have hrow : ∀ i, ∑ j, (|(reflProd (companion B'' + (companion B'')ᵀ) simple) i j| : ℝ) ≤
        ((n * (1 + β) ^ n : ℕ) : ℝ) := by
      intro i; have := cox_rowsum_le hβ'' i; push_cast; exact_mod_cast this
    exact (le_abs_self _).trans (abs_eig_le hrow hy hy0)
  have hX := XQU_le sd1 hβ'' hEig hρ hu hδl0 hν hE hh
  have hXN := closed_le_XN n β hn
  have hbound : ∀ a i, (|c.r a i| : ℝ) ≤ XN n β := fun a i =>
    ((hr a i).trans hX).trans hXN
  obtain ⟨ks', π', hks', hC⟩ := hcv.exists_seed_C
  refine ⟨c.B0, ks', π', hcv.skew, hcv.upper, fun i j => ?_, hks', fun i j => ?_⟩
  · rw [hB0]; exact (hT' i j).trans (by exact_mod_cast le_max_right _ _)
  · obtain ⟨a, ha⟩ := hC i j
    rw [ha]
    have h2 : (|c.r a i| : ℝ) ≤ (max (XN n β) (wT n β) : ℕ) :=
      (hbound a i).trans (by exact_mod_cast le_max_left _ _)
    exact_mod_cast h2

/-- The closed bound, made monotone in `n`. -/
def XNall (n β : ℕ) : ℕ := (Finset.range (n + 1)).sup fun k => max (XN k β) (wT k β)

lemma le_XNall (n β : ℕ) : max (XN n β) (wT n β) ≤ XNall n β :=
  Finset.le_sup (f := fun k => max (XN k β) (wT k β)) (Finset.mem_range.2 (Nat.lt_succ_self n))

lemma XNall_mono {k : ℕ} (h : k ≤ n) (β : ℕ) : XNall k β ≤ XNall n β :=
  Finset.sup_mono (Finset.range_subset_range.2 (by omega))

/-- **Small seeds after mutations inside the box**, with the closed bound. -/
theorem smallSeedC (n : ℕ) (B : Mat n) (hB : IsSkew B) (h : MutationAcyclic B) (β : ℕ)
    (hβ : ∀ i j, |B i j| ≤ β) :
    ∃ M, BoxReach (max β 2) B M ∧ SmallData (max (XNall n β) 2) M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hbox : B ∈ matBox n (max β 2) :=
    mem_matBox.2 fun i j => (hβ i j).trans (by exact_mod_cast le_max_left β 2)
  by_cases hc : IsConnected B
  · obtain ⟨Q0, ks, π, hQskew, hQup, hks, ks0, σ0, hmut⟩ := exists_acyclic_seed hB h
    have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hc hmut
    by_cases hpsd : IsPSD (cartan Q0)
    · have hall : ∀ l : List (Fin n), mutateSeq l B ∈ matBox n (max β 2) := by
        intro l
        have hB' : B = relabel π.symm (mutateSeq ks Q0) := by rw [hks, relabel_symm]
        rw [hB', ← relabel_mutateSeq, ← mutateSeq_append]
        refine relabel_mem_matBox _ (mem_matBox.2 fun i j => ?_)
        exact (weights_le_two_of_psd hQskew hQup hpsd _ i j).trans
          (by exact_mod_cast le_max_right β 2)
      refine ⟨mutateSeq ks0 B, BoxReach.of_all hall ks0, Q0, [], σ0.symm, hQskew, hQup,
        fun i j => ?_, ?_, fun i j => ?_⟩
      · have := weights_le_two_of_psd hQskew hQup hpsd [] i j
        exact this.trans (by exact_mod_cast le_max_right (XNall n β) 2)
      · rw [hmut, relabel_symm]; rfl
      · have h1 : |(1 : Mat n) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
        exact h1.trans (by exact_mod_cast (show 1 ≤ max (XNall n β) 2 by omega))
    · have hw : IsWild Q0 := isWild_of_not_psd Q0 hQskew hQup hQconn hpsd
      exact ⟨B, .refl hbox, smallData_mono
        (smallData_wild_closed hB hQskew hQup hQconn hw ⟨ks, π, hks⟩ hβ)
        ((le_XNall n β).trans (le_max_left _ _))⟩
  · obtain ⟨k, m, hkm, hk, hm, π, hsplit⟩ := disconnected_split hc
    subst hkm
    have hB' : IsSkew (relabel π B) := isSkew_relabel hB π
    have hglue := eq_glue_of_split hB' hsplit
    set B1 : Mat k := fun a b => relabel π B (Fin.castAdd m a) (Fin.castAdd m b)
    set B2 : Mat m := fun a b => relabel π B (Fin.natAdd k a) (Fin.natAdd k b)
    have hB1 : IsSkew B1 := fun a b => hB' _ _
    have hB2 : IsSkew B2 := fun a b => hB' _ _
    have hMA := mutationAcyclic_relabel h π
    rw [hglue] at hMA
    obtain ⟨hMA1, hMA2⟩ := mutationAcyclic_glue hB1 hB2 hMA
    obtain ⟨M1, r1, d1⟩ := ih k (by omega) B1 hB1 hMA1 (fun a b => hβ _ _)
    obtain ⟨M2, r2, d2⟩ := ih m (by omega) B2 hB2 hMA2 (fun a b => hβ _ _)
    have r : BoxReach (max β 2) (relabel π B) (glue M1 M2) := by
      rw [hglue]; exact (r1.glue_left r2.start).trans (r2.glue_right r1.mem)
    refine ⟨relabel π.symm (glue M1 M2), ?_, ?_⟩
    · have := r.relabel_both π.symm
      rwa [relabel_symm] at this
    · exact smallData_relabel _ (smallData_glue
        (smallData_mono d1 (max_le_max (XNall_mono (by omega) β) le_rfl))
        (smallData_mono d2 (max_le_max (XNall_mono (by omega) β) le_rfl)))

/-! ### The computable decision procedure -/

/-- **The decision procedure of the note, computable**: some quiver reached inside the box
`max(β, 2)` has a certificate with entries `≤ max(XNall n β, 2)`. -/
def decideSimpleC (B : Mat n) : Bool :=
  decide (∃ M ∈ reach (max (maxAbs B) 2) B,
    certSearch (max (XNall n (maxAbs B)) 2) M = true)

/-- **Correctness of the computable procedure.** -/
theorem decideSimpleC_iff {B : Mat n} (hB : IsSkew B) :
    decideSimpleC B = true ↔ MutationAcyclic B := by
  simp only [decideSimpleC, decide_eq_true_eq]
  constructor
  · rintro ⟨M, hM, hc⟩
    obtain ⟨l, rfl⟩ := exists_seq_of_mem_reach hM
    obtain ⟨ks, hks⟩ := mutationAcyclic_of_certSearch hc
    exact ⟨l ++ ks, by rwa [mutateSeq_append]⟩
  · intro h
    obtain ⟨M, hr, hd⟩ := smallSeedC n B hB h (maxAbs B) (abs_le_maxAbs B)
    exact ⟨M, mem_reach hr, certSearch_of_smallData hd⟩

end QuiverMutation

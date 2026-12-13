import QuiverMutation.SimpleDesc.Valid

/-!
# SDESC on valid inputs: no rejection, output = simple system (Theorem 0.3, item 3)

`SDESC-PROOF.md` Lemmas 2.5, 2.6. On a valid input every current column is a positive real root; the rejection
tests (zero heights, undefined pair division, failed flip guard) never fire (`step_ne_reject`), and the obtuse output
frame is the simple system up to order (`output_simple`, via `dyer_simple_system`).
-/

namespace QuiverMutation.SimpleDesc

open Matrix

variable {n : ℕ} {κ : Cfg}

/-- **Lemma 2.1 (strings of real roots, `α = 2`).** -/
lemma string_root {S : Mat n} (hS : IsCartanLike S) {f₀ d : Vec n} (h00 : bil S f₀ f₀ = 2)
    (h0d : bil S f₀ d = 0) (hdd : bil S d d = 0) (h0 : IsRealRoot S f₀) (h1 : IsRealRoot S (f₀ + d))
    (m : ℕ) : IsRealRoot S (f₀ + (m : ℤ) • d) := by
  have hff : ∀ a b : ℤ, bil S (f₀ + a • d) (f₀ + b • d) = 2 := fun a b => bil_string hS h00 h0d hdd a b
  have key : ∀ m : ℕ, IsRealRoot S (f₀ + (m : ℤ) • d) ∧ IsRealRoot S (f₀ + ((m : ℤ) + 1) • d) := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ m ih =>
      refine ⟨by push_cast; exact ih.2, ?_⟩
      have e : f₀ + (((m + 1 : ℕ) : ℤ) + 1) • d =
          -(reflMat S (f₀ + ((m : ℤ) + 1) • d) *ᵥ (f₀ + (m : ℤ) • d)) := by
        rw [reflMat_mulVec, hff]; ext c; simp; ring
      rw [e]
      exact ((ih.2.reflMat_isW hS).isRealRoot ih.1).neg hS
  exact (key m).1

/-- Flip-guard arithmetic, case `2b ≤ H` (Lemma 2.5). -/
lemma flip_arith1 {H a b : ℤ} (hb : 1 ≤ b) (h2b : 2 * b ≤ H) (hD : 0 < H ^ 2 + b ^ 2 - a * H * b)
    (hflip : H < 2 * -(H - a * b)) : False := by
  have hH : 0 < H := by omega
  have p1 : H * H < H * (2 * -(H - a * b)) := mul_lt_mul_of_pos_left hflip hH
  have p2 : 0 ≤ b * (H - 2 * b) := mul_nonneg (by omega) (by omega)
  have p3 : 0 ≤ H * (H - 2 * b) := mul_nonneg (by omega) (by omega)
  nlinarith

/-- Flip-guard arithmetic, case `2b > H` (then `β = e_x`, `a = R ≠ 2`). -/
lemma flip_arith2 {H R b : ℤ} (hb : 1 ≤ b) (hbH : b ≤ H) (h2b : H < 2 * b) (hR1 : 1 ≤ R) (hR2 : R ≠ 2)
    (hD : 0 < H ^ 2 + b ^ 2 - R * H * b) (hneg : H - R * b < 0) : False := by
  rcases (show R = 1 ∨ 3 ≤ R by omega) with rfl | hR3
  · omega
  · have p1 : (H - b) * (H - b) ≤ (H - b) * b := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have p2 : (H - b) * b < b * b := mul_lt_mul_of_pos_right (by omega) (by omega)
    have p3 : b * b ≤ H * b := mul_le_mul_of_nonneg_right hbH (by omega)
    have p4 : 0 ≤ (R - 3) * (H * b) := mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
    nlinarith

section Run

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- The search vector is a real root. -/
lemma search_root {E : Mat n} {h : Vec n} {Mt : Mat n} (hF : FInv U h₀ E h Mt) {x y : Fin n} {z : Vec n}
    (hs : search κ E h x y = some z) : IsRealRoot (U + Uᵀ) (Mt *ᵥ z) := by
  have hS := isCartanLike_sym hU
  obtain ⟨j₀, -, rfl⟩ := search_chain hs
  refine searchLoop_induct _ _ _ (fun z => IsRealRoot (U + Uᵀ) (Mt *ᵥ z)) ?_ _ _ ?_
  · intro z z' hz hz'
    obtain ⟨j, -, hj, rfl, -⟩ := stepZ_some hz'
    have hb : bil (U + Uᵀ) (col Mt j) (Mt *ᵥ z) = -1 := by
      rw [← mulVec_ev, ← hF.pr_eq, pr_symm, ← vecMul_symA]; exact hj
    have : Mt *ᵥ (z + ev j) = reflMat (U + Uᵀ) (col Mt j) *ᵥ (Mt *ᵥ z) := by
      rw [reflMat_mulVec, hb, mulVec_add, mulVec_ev]; ext c; simp
    rw [this]
    exact ((hF.mv.root j).reflMat_isW hS).isRealRoot hz
  · beta_reduce; rw [mulVec_ev]; exact hF.mv.root j₀

/-- The pivot root `β̂ = M_tot β` is a real root. -/
lemma beta_root {E : Mat n} {h : Vec n} {Mt : Mat n} (hF : FInv U h₀ E h Mt) {x y : Fin n}
    (hc : choosePair E h = some (x, y)) : IsRealRoot (U + Uᵀ) (Mt *ᵥ betaOf κ E h x y) := by
  have hS := isCartanLike_sym hU
  rcases hs : search κ E h x y with _ | z
  · rw [betaOf_none hs, mulVec_ev]; exact hF.mv.root x
  · rw [betaOf_some hs]
    have hE := hF.unitDiag hU
    obtain ⟨-, ⟨hzz, -, -⟩, hzx, -⟩ := search_spec hE hs
    rw [hF.pr_eq] at hzz hzx
    rw [mulVec_ev] at hzx
    set zh := Mt *ᵥ z
    set gx := col Mt x
    have hxx : bil (U + Uᵀ) gx gx = 2 := (hF.mv.root x).bil_self hS
    have h00 : bil (U + Uᵀ) (-zh) (-zh) = 2 := by rw [bilS_neg_l, bilS_neg_r, neg_neg, hzz]
    have h0d : bil (U + Uᵀ) (-zh) (gx + zh) = 0 := by
      rw [bilS_neg_l, bilS_add_r, hzx, hzz]; norm_num
    have hdd : bil (U + Uᵀ) (gx + zh) (gx + zh) = 0 := by
      rw [bilS_add_l, bilS_add_r, bilS_add_r, hxx, hzz, hzx, bil_comm hS gx zh, hzx]; norm_num
    have h0 : IsRealRoot (U + Uᵀ) (-zh) := (search_root hU hF hs).neg hS
    have h1 : IsRealRoot (U + Uᵀ) (-zh + (gx + zh)) := by
      have e : -zh + (gx + zh) = gx := by abel
      rw [e]; exact hF.mv.root x
    have hk := kOf_nonneg (κ := κ) hE hF.pos hc
    have := string_root hS h00 h0d hdd h0 h1 (kOf κ E h x y + 1).toNat
    rw [Int.toNat_of_nonneg (by omega)] at this
    convert this using 1
    rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_ev]
    ext c; simp [zh, gx]; ring

variable {P : Mat n} (hV : Valid U h₀ P)
include hV

/-- **Lemma 2.5 (no rejection on valid inputs).** -/
lemma step_ne_reject {E : Mat n} {h : Vec n} {Mt : Mat n} (hF : FInv U h₀ E h Mt) : step κ E h ≠ .reject := by
  have hS := isCartanLike_sym hU
  have hE := hF.unitDiag hU
  have hinj := fun {u v : Vec n} (huv : Mt *ᵥ u = Mt *ᵥ v) => mulVec_inj_of_moveInv hF.mv huv
  have hcolh : ∀ j, h₀ ⬝ᵥ col Mt j = h j := fun j => by rw [hF.hh, vecMul_col]
  have hhv : ∀ v, h₀ ⬝ᵥ (Mt *ᵥ v) = h ⬝ᵥ v := fun v => by rw [dotProduct_mulVec, ← hF.hh]
  intro hs
  unfold step at hs
  rcases hc : choosePair E h with _ | ⟨x, y⟩ <;> rw [hc] at hs
  · exact absurd hs (by simp)
  have hxy := choosePair_ne hc
  have hle : h x ≤ h y := by rcases (choosePair_spec hc).2.1 with h1 | h1 <;> omega
  have hpx := hF.pos x
  have hpy := hF.pos y
  have hRx : bil (U + Uᵀ) (col Mt x) (col Mt y) = symA E x y := by
    rw [← mulVec_ev, ← mulVec_ev, ← hF.pr_eq, pr_ev_ev]
  simp only at hs
  unfold stepPair at hs
  split_ifs at hs with h1 h2 h3 h4 h5 h6 <;> try simp only [reduceCtorEq] at hs
  · -- `t = 0`
    have hne : col Mt x ≠ col Mt y := by
      intro he
      rw [← mulVec_ev, ← mulVec_ev] at he
      have := congrFun (hinj he) x
      simp [ev, Pi.single_apply, hxy] at this
    have hD := hV.pair_pos hU (hF.mv.root x) (hF.mv.root y) hne (by rw [hcolh]; exact hpx)
      (by rw [hcolh]; exact hpy)
    rw [hcolh, hcolh, hRx, h1.2] at hD
    have : h y = h x := by omega
    rw [this] at hD; nlinarith
  · -- `h_x − j t = 0`
    have ht : 0 < h y - h x := by omega
    have hj0 : 0 ≤ h x / (h y - h x) := Int.ediv_nonneg hpx.le ht.le
    have hyy := (hF.mv.root y).bil_self hS
    have hxx := (hF.mv.root x).bil_self hS
    have hR2 : bil (U + Uᵀ) (col Mt y) (col Mt x) = 2 := by rw [bil_comm hS, hRx, h1.2]
    have h0d : bil (U + Uᵀ) (col Mt y) (col Mt x - col Mt y) = 0 := by
      rw [bilS_sub_r, hR2, hyy]; norm_num
    have hdd : bil (U + Uᵀ) (col Mt x - col Mt y) (col Mt x - col Mt y) = 0 := by
      rw [bilS_sub_l, bilS_sub_r, bilS_sub_r, hxx, hyy, hR2, bil_comm hS (col Mt x) (col Mt y), hR2]
      norm_num
    have h1' : IsRealRoot (U + Uᵀ) (col Mt y + (col Mt x - col Mt y)) := by
      rw [add_sub_cancel]; exact hF.mv.root x
    have hr := string_root hS hyy h0d hdd (hF.mv.root y) h1' (h x / (h y - h x) + 1).toNat
    rw [Int.toNat_of_nonneg (by omega)] at hr
    apply hV.height_ne hU hr
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub, hcolh, hcolh, smul_eq_mul]
    linarith
  all_goals
    have hbr := beta_root (κ := κ) hU hF hc
    have ha : bil (U + Uᵀ) (col Mt y) (Mt *ᵥ betaOf κ E h x y) = aOf κ E h x y := by
      rw [← mulVec_ev, ← hF.pr_eq, pr_aOf]
    have hnewv : IsRealRoot (U + Uᵀ) (col Mt y - aOf κ E h x y • (Mt *ᵥ betaOf κ E h x y)) := by
      have : col Mt y - aOf κ E h x y • (Mt *ᵥ betaOf κ E h x y) =
          reflMat (U + Uᵀ) (Mt *ᵥ betaOf κ E h x y) *ᵥ col Mt y := by
        rw [reflMat_mulVec, bil_comm hS, ha]
      rw [this]; exact (hbr.reflMat_isW hS).isRealRoot (hF.mv.root y)
    have hnewh : h₀ ⬝ᵥ (col Mt y - aOf κ E h x y • (Mt *ᵥ betaOf κ E h x y)) = hNew κ E h x y := by
      rw [dotProduct_sub, dotProduct_smul, hcolh, hhv, smul_eq_mul, hNew]
  · -- `H' = 0`
    exact hV.height_ne hU hnewv (by rw [hnewh]; exact h4)
  · -- flip guard
    have hb1 : h x ≤ h ⬝ᵥ betaOf κ E h x y := hx_le_hbeta (κ := κ) hE hF.pos hc
    have ha1 := one_le_a (κ := κ) hE hF.pos hc
    have hne : col Mt y ≠ Mt *ᵥ betaOf κ E h x y := by
      intro he
      rw [← mulVec_ev] at he
      have := congrFun (hinj he) y
      rw [betaOf_y (κ := κ) hE hF.pos hc] at this
      simp [ev] at this
    have hD := hV.pair_pos hU (hF.mv.root y) hbr hne (by rw [hcolh]; exact hpy)
      (by rw [hhv]; omega)
    rw [hcolh, hhv, ha] at hD
    unfold hNew at h5 h6
    by_cases h2b : 2 * (h ⬝ᵥ betaOf κ E h x y) ≤ h y
    · exact flip_arith1 (by omega) h2b (by nlinarith) h6
    · have hsn : search κ E h x y = none := by
        rcases hs : search κ E h x y with _ | z
        · rfl
        · exact absurd (two_hbeta_le hE hF.pos hc hs) h2b
      have hb : h ⬝ᵥ betaOf κ E h x y = h x := by rw [betaOf_none hsn, dot_ev]
      have haR : aOf κ E h x y = symA E x y := by
        rw [aOf, betaOf_none hsn, dot_ev, symA_symm]
      have hR2 : symA E x y ≠ 2 := fun h2 => h1 ⟨kOf_none hsn, h2⟩
      rw [hb, haR] at hD h6
      rw [hb] at h2b
      exact flip_arith2 (b := h x) (by omega) hle (by omega) (by rw [← haR]; exact ha1) hR2
        (by nlinarith) (by omega)

/-- The loop never rejects on a valid input. -/
lemma loop_ne_rejected : ∀ (fuel : ℕ) (E : Mat n) (h : Vec n) (Mt : Mat n), FInv U h₀ E h Mt →
    loop κ fuel E h ≠ .rejected
  | 0, E, h, Mt, _ => by simp [loop]
  | f + 1, E, h, Mt, hF => by
    simp only [loop]
    rcases hs : step κ E h with _ | _ | M
    · simp
    · exact absurd hs (step_ne_reject hU hV hF)
    · exact loop_ne_rejected f _ _ _ (frame_step hU hF hs)

/-- **Lemma 2.6 (output on valid inputs).** An obtuse frame state is the simple system up to order. -/
lemma output_simple {E : Mat n} {h : Vec n} {Mt : Mat n} (hF : FInv U h₀ E h Mt)
    (hnone : choosePair E h = none) : ∃ σ : Equiv.Perm (Fin n), ∀ j, col Mt j = col P (σ j) := by
  have hS := isCartanLike_sym hU
  have hd := isUnit_det_of_moveInv hV.mv
  have hdM := isUnit_det_of_moveInv hF.mv
  have hB := gcmQuiver_skew (hV.C_cartanLike hU)
  have hce := hV.cartan_eq hU
  set C := Pᵀ * (U + Uᵀ) * P with hCdef
  have hPP : P * P⁻¹ = 1 := mul_nonsing_inv P hd
  have hback : ∀ w : Vec n, P *ᵥ (P⁻¹ *ᵥ w) = w := fun w => by rw [mulVec_mulVec, hPP, one_mulVec]
  set Γ : Fin n → Vec n := fun j => P⁻¹ *ᵥ col Mt j with hΓ
  have hroot : ∀ j, IsRealRoot (cartan (gcmQuiver C)) (Γ j) := fun j => by
    rw [hce]; exact hV.trRoot hU (hF.mv.root j)
  have hpos : ∀ j, Γ j ∈ WPos (gcmQuiver C) 1 := fun j => by
    refine ⟨Γ j, ⟨hroot j, ?_⟩, by rw [one_mulVec]⟩
    rcases hV.root_sign hU (hF.mv.root j) with h1 | h1
    · exact h1.2
    · exfalso
      have e : h₀ ⬝ᵥ col Mt j = h j := by rw [hF.hh, vecMul_col]
      have := hF.pos j
      linarith [h1.1]
  have hobt : ∀ i j, i ≠ j → bil (cartan (gcmQuiver C)) (Γ i) (Γ j) ≤ 0 := fun i j hij => by
    rw [hce, hCdef, ← bil_transport, hback, hback, ← mulVec_ev, ← mulVec_ev, ← hF.pr_eq, pr_ev_ev]
    exact choosePair_none hnone i j hij
  have hgen : ∀ i, IsWgen (cartan (gcmQuiver C)) Γ (reflMat (cartan (gcmQuiver C)) (simple i)) := by
    intro i
    rw [hce]
    have e1 : reflMat C (simple i) = P⁻¹ * reflMat (U + Uᵀ) (col P i) * P := by
      rw [← mulVec_ev P i, reflMat_transport rfl hPP]; rfl
    rw [e1]
    have hW : IsWgen (U + Uᵀ) (col Mt) (reflMat (U + Uᵀ) (col P i)) :=
      (MoveInv.isWgen_iff hS hF.mv).2 ((hV.mv.root i).reflMat_isW hS)
    refine hW.induction_mem (P := fun N => IsWgen C Γ (P⁻¹ * N * P)) ?_ ?_ ?_
    · show IsWgen C Γ (P⁻¹ * 1 * P); rw [Matrix.mul_one, nonsing_inv_mul P hd]; exact .one
    · intro X Y hX hY
      simp only at hX hY ⊢
      have : P⁻¹ * (X * Y) * P = (P⁻¹ * X * P) * (P⁻¹ * Y * P) := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P P⁻¹, hPP, Matrix.one_mul]
      rw [this]; exact hX.comp hY
    · intro l
      show IsWgen C Γ (P⁻¹ * reflMat (U + Uᵀ) (col Mt l) * P)
      have : col Mt l = P *ᵥ Γ l := (hback _).symm
      rw [this, reflMat_transport rfl hPP]
      exact IsWgen.gen l
  have hdet : IsUnit (colMat Γ).det := by
    have : colMat Γ = P⁻¹ * Mt := by
      ext r a; simp [colMat, Γ, col, mulVec, dotProduct, Matrix.mul_apply]
    rw [this, det_mul]; exact (isUnit_nonsing_inv_det P hd).mul hdM
  obtain ⟨σ, hσ⟩ := dyer_simple_system hB IsW.one Γ hroot hpos hobt hgen hdet
  refine ⟨σ, fun j => ?_⟩
  have := congrArg (P *ᵥ ·) (hσ j)
  simp only [Γ, hback, one_mulVec] at this
  rw [this, ← mulVec_ev]; rfl

end Run

/-- **SDESC on valid inputs (Theorem 0.3, item 3; `SDESC-PROOF.md` Lemmas 2.5–2.6).** If `(U, h₀)` is valid with
simple system the columns of `P` (`Valid`, Definition 2.3), then SDESC never rejects (for any fuel), and a returned
`(E, h)` is `E = M_totᵀ U M_tot`, `h = h₀ M_tot`, where the columns of `M_tot` are the simple roots `π_a` in some
order. -/
theorem descend_valid {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P)
    (fuel : ℕ) :
    descend κ U h₀ fuel ≠ .rejected ∧
      ∀ E h, descend κ U h₀ fuel = .ok E h → ∃ (Mt : Mat n) (σ : Equiv.Perm (Fin n)),
        E = Mtᵀ * U * Mt ∧ h = h₀ ᵥ* Mt ∧ ∀ j, col Mt j = col P (σ j) := by
  have h0 : ∀ j, h₀ j ≠ 0 := by
    intro j
    have := hV.height_ne hU (IsRealRoot.simple (S := U + Uᵀ) j)
    rwa [show h₀ ⬝ᵥ simple j = h₀ j by simp [simple]] at this
  have hz : ¬ ((List.finRange n).any fun j => decide (h₀ j = 0)) = true := by
    simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and, not_exists]
    exact h0
  refine ⟨?_, fun E h hd => ?_⟩
  · unfold descend
    rw [if_neg hz]
    exact loop_ne_rejected hU hV fuel _ _ _ (finv_init hU h0)
  · unfold descend at hd
    rw [if_neg hz] at hd
    obtain ⟨Mt, hF, hnone⟩ := loop_frame hU fuel _ _ _ (finv_init hU h0) hd
    obtain ⟨σ, hσ⟩ := output_simple hU hV hF hnone
    exact ⟨Mt, σ, hF.hE, hF.hh, hσ⟩

end QuiverMutation.SimpleDesc

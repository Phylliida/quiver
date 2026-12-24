import QuiverMutation.SimpleDesc.EvictIncDeficit
import QuiverMutation.SimpleDesc.EvictPay

/-!
# LEVICT §7, Lemma 7.5 along the run: the null-vector deficit does not increase

Copy of the deficit layer of `EvictPay.lean` for a **fold witness** (`FoldW F s τ α C d`: a call at `τ`, a selection
time `α ≤ nadm`, a null witness `NullW` of the call) with `δ = Σ_C d_a x_a(τ)` (`ebN`) and the constant `8m`
(`m = |C|`): `VdefN U h₀ δ K u = h(u)(K − (u, δ))`, `VtN c C d W = h(Y_W)(8m − P(Y_W))`.
* `FoldW.at_call`: while `C` survives, at a later call on `ℓ` the null witness persists with the same `δ`;
* `FoldW.other_step`: writes that are not calls on `ℓ` do not increase `VdefN` of the slot column;
* `etrace_null`, `eend_null`: inside a call, `V` drops by the payments `payN` (Lemma 7.5(c)); the written column;
* `FoldW.deficit`: from the moment `(τ₀, φ₀)` of the witness to a later selection time `(τ₁, φ₁)` of a call on
  `ℓ` within survival: `V(τ₁, φ₁) + Σ payments ≤ V(τ₀, φ₀)`, and `V > 0` at these selection times.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGCharge

variable {n : ℕ}

/-- The null deficit of a ghost vector: `h(u)(K − (u, δ))`. -/
def VdefN (U : Mat n) (h₀ δ : Vec n) (K : ℤ) (u : Vec n) : ℤ := (h₀ ⬝ᵥ u) * (K - bil (U + Uᵀ) u δ)

/-- The null deficit of the target `e_y − W` of a call. -/
def VtN (c : Ctx n) (C : Finset (Fin n)) (d W : Vec n) : ℤ := c.ht W * (8 * C.card - score c C d W)

lemma VdefN_lin (U : Mat n) (h₀ δ : Vec n) (K α β : ℤ) (X Y : Vec n) :
    VdefN U h₀ δ K (α • X + β • Y) =
      (α * (h₀ ⬝ᵥ X) + β * (h₀ ⬝ᵥ Y)) * (K - (α * bil (U + Uᵀ) X δ + β * bil (U + Uᵀ) Y δ)) := by
  unfold VdefN; rw [dot_lin, bil_lin]

/-- Pair division, target slot (general constant). -/
lemma pdiv_y_arithK {hX hY PX PY j Kc : ℤ} (hK : 0 ≤ Kc) (hX0 : 0 < hX) (hXY : hX < hY)
    (hj : j = hX / (hY - hX))
    (hpos : 0 < -(j + 2) * hX + (j + 1) * hY) (hPX : PX ≤ 0) (hPY : PY ≤ Kc) :
    (-(j + 2) * hX + (j + 1) * hY) * (Kc - (-(j + 2) * PX + (j + 1) * PY)) ≤ hY * (Kc - PY) := by
  have ht : 0 < hY - hX := by omega
  have hj0 : 0 ≤ j := by rw [hj]; exact Int.ediv_nonneg hX0.le ht.le
  have hjt : j * (hY - hX) ≤ hX := by rw [hj]; exact Int.ediv_mul_le hX ht.ne'
  set h' := -(j + 2) * hX + (j + 1) * hY with hh'
  have h'0 : 0 < h' := hpos
  have h1 : (j + 1) * h' ≤ hY := by
    have : (j + 1) * h' - hY = (j + 2) * (j * (hY - hX) - hX) := by rw [hh']; ring
    nlinarith
  have h2 : h' * (Kc - (-(j + 2) * PX + (j + 1) * PY)) ≤ h' * (Kc - (j + 1) * PY) :=
    mul_le_mul_of_nonneg_left (by nlinarith) h'0.le
  rcases le_or_gt 0 PY with hP | hP
  · have h3 : h' * (Kc - (j + 1) * PY) ≤ h' * (Kc - PY) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h'0.le
    have h4 : h' * (Kc - PY) ≤ hY * (Kc - PY) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by omega)
    linarith
  · have h3 : h' * (Kc - (j + 1) * PY) ≤ h' * ((j + 1) * (Kc - PY)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h'0.le
    have h4 : h' * ((j + 1) * (Kc - PY)) ≤ hY * (Kc - PY) := by
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ Kc - PY by omega)
      linarith
    linarith

section FoldWSec

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n}

/-- **A fold witness**: a call at `τ`, a selection time `α ≤ nadm`, a null witness `(C, d)` of the call. -/
structure FoldW (F : EvFuel) (s : OSt n) (τ α : ℕ) (C : Finset (Fin n)) (d : Vec n) : Prop where
  call : ECallAt F s τ
  le : α ≤ (ectxAt F s τ).nadm F
  nw : NullW (ectxAt F s τ) C d

/-- The null vector `δ = Σ_C d_a x_a(τ₀)`. -/
def ebN (F : EvFuel) (s : OSt n) (τ₀ : ℕ) (C : Finset (Fin n)) (d : Vec n) : Vec n :=
  Lin28.zK C d (col (etraj F s τ₀).Mt)

variable (hr : ERunOK U h₀ P F s)
include hr

/-- Survival: columns of `C` are those of `τ₀`, and `2 h_a ≤ h_ℓ`. -/
lemma FoldW.transfer {τ₀ φ : ℕ} {C : Finset (Fin n)} {d : Vec n} (hw : FoldW F s τ₀ φ C d) {τ : ℕ}
    (hτ : τ₀ ≤ τ) (hs : ESurv F s (ectxAt F s τ₀).y C τ₀ τ) :
    ∀ a ∈ C, col (etraj F s τ).Mt a = col (etraj F s τ₀).Mt a ∧
      2 * (etraj F s τ).h a ≤ (etraj F s τ).h (ectxAt F s τ₀).y := by
  induction τ, hτ using Nat.le_induction with
  | base => exact fun a ha => ⟨rfl, hw.nw.inS a ha⟩
  | succ τ hτ ih =>
    intro a ha
    obtain ⟨h1, h2⟩ := hs τ hτ (by omega) a ha
    exact ⟨h1.trans (ih (hs.mono (by omega)) a ha).1, h2⟩

/-- The null witness, the inclusion `C ⊆ S` and the deficit transfer to a later call on `ℓ` while it survives. -/
lemma FoldW.at_call {τ₀ φ : ℕ} {C : Finset (Fin n)} {d : Vec n} (hw : FoldW F s τ₀ φ C d) {τ : ℕ}
    (hτ : τ₀ ≤ τ) (hs : ESurv F s (ectxAt F s τ₀).y C τ₀ τ) (hy : (ectxAt F s τ).y = (ectxAt F s τ₀).y) :
    NullW (ectxAt F s τ) C d ∧
      (∀ W, VtN (ectxAt F s τ) C d W =
        VdefN U h₀ (ebN F s τ₀ C d) (8 * C.card) ((etraj F s τ).Mt *ᵥ (ev (ectxAt F s τ₀).y - W))) ∧
      ∀ W, score (ectxAt F s τ) C d W =
          bil (U + Uᵀ) ((etraj F s τ).Mt *ᵥ (ev (ectxAt F s τ₀).y - W)) (ebN F s τ₀ C d) ∧
        (ectxAt F s τ).ht W = h₀ ⬝ᵥ ((etraj F s τ).Mt *ᵥ (ev (ectxAt F s τ₀).y - W)) := by
  have htr := hw.transfer hr hτ hs
  have hCS : ∀ a ∈ C, (ectxAt F s τ).inS a := fun a ha => by
    unfold Ctx.inS Ctx.H; rw [hy]; exact (htr a ha).2
  have hF : FInv U h₀ (ectxAt F s τ).E (ectxAt F s τ).h (etraj F s τ).Mt := hr.finv τ
  have hF₀ : FInv U h₀ (ectxAt F s τ₀).E (ectxAt F s τ₀).h (etraj F s τ₀).Mt := hr.finv τ₀
  have hGeq : ∀ a ∈ C, ∀ b ∈ C, (ectxAt F s τ).G a b = (ectxAt F s τ₀).G a b := fun a ha b hb => by
    rw [G_bil hF, G_bil hF₀, (htr a ha).1, (htr b hb).1]
  have hb : Lin28.zK C d (col (etraj F s τ).Mt) = ebN F s τ₀ C d := by
    unfold ebN Lin28.zK; exact sum_congr rfl fun a ha => by rw [(htr a ha).1]
  refine ⟨⟨hCS, hw.nw.pos, hw.nw.le6, fun b hb' => ?_, hw.nw.ne⟩, fun W => ?_, fun W => ?_⟩
  · rw [sum_congr rfl fun a ha => by rw [hGeq a ha b hb']]; exact hw.nw.null b hb'
  · unfold VtN VdefN
    rw [score_eq hr.hU hF, hb, ht_eq hr.hU hF, ← hy]
  · rw [score_eq hr.hU hF, hb, ht_eq hr.hU hF, ← hy]; exact ⟨rfl, rfl⟩

/-- **Lemma 7.5, writes that are not calls on `ℓ`** do not increase the null deficit of the slot column. -/
lemma FoldW.other_step {τ₀ φ : ℕ} {C : Finset (Fin n)} {d : Vec n} (hw : FoldW F s τ₀ φ C d) {σ : ℕ}
    (hσ : τ₀ ≤ σ) (hs : ESurv F s (ectxAt F s τ₀).y C τ₀ (σ + 1)) (hal : EAlive F s σ)
    (hnc : ¬ (ECallAt F s σ ∧ (ectxAt F s σ).y = (ectxAt F s τ₀).y)) :
    VdefN U h₀ (ebN F s τ₀ C d) (8 * C.card) (col (etraj F s (σ + 1)).Mt (ectxAt F s τ₀).y) ≤
      VdefN U h₀ (ebN F s τ₀ C d) (8 * C.card) (col (etraj F s σ).Mt (ectxAt F s τ₀).y) := by
  set ℓ := (ectxAt F s τ₀).y with hℓ
  set b := ebN F s τ₀ C d with hb
  have hm0 : (0 : ℤ) ≤ 8 * C.card := by positivity
  by_cases hN : EIsNext F (etraj F s σ)
  swap
  · rw [show etraj F s (σ + 1) = etraj F s σ from eostep_of_not hN]
  obtain ⟨M, hM⟩ := hN
  have hMt : (etraj F s (σ + 1)).Mt = (etraj F s σ).Mt * M := by
    show (eostep F (etraj F s σ)).Mt = _; simp [eostep, hM]
  obtain ⟨x, y, hc, hne, hcase⟩ := estep_cases hM
  have hcy : ectxAt F s σ = ⟨(etraj F s σ).E, (etraj F s σ).h, y⟩ := by simp only [ectxAt, hc]; rfl
  have hxy := choosePair_ne hc
  have hlt : (etraj F s σ).h x < (etraj F s σ).h y := by
    rcases (choosePair_spec hc).2.1 with h1 | h1
    · exact h1
    · exact absurd h1.1 hne
  have htr := hw.transfer hr hσ (hs.mono (by omega))
  have hxyp := (choosePair_spec hc).1
  set Mt := (etraj F s σ).Mt with hMtdef
  have hroot : ∀ k, IsRealRoot (U + Uᵀ) (col Mt k) := (hr.finv σ).mv.root
  have hpos := (hr.finv σ).pos
  have hpos1 := (hr.finv (σ + 1)).pos
  have hh := eh_colAt hr σ
  have hh1 := eh_colAt hr (σ + 1)
  have hsym : ∀ a c, symA (etraj F s σ).E a c = symA (etraj F s σ).E c a := fun a c => by simp [symA, add_comm]
  have hF₀ : FInv U h₀ (ectxAt F s τ₀).E (ectxAt F s τ₀).h (etraj F s τ₀).Mt := hr.finv τ₀
  obtain ⟨x₀, hc₀, -, -⟩ := ecallAt_data hr hw.call
  -- tallness of a root at least as tall as `x_ℓ(σ)`
  have hheq : ∀ a ∈ C, (etraj F s τ₀).h a = (etraj F s σ).h a := fun a ha => by
    rw [← eh_colAt hr τ₀, ← eh_colAt hr σ, (htr a ha).1]
  have htallR : ∀ u, IsRealRoot (U + Uᵀ) u → (etraj F s σ).h ℓ ≤ h₀ ⬝ᵥ u → bil (U + Uᵀ) u b < 4 * C.card :=
    fun u hu hle => tall_null hr.hU hF₀ hr.hV hc₀ hw.nw hu fun a ha => by
      have h1 : 2 * (etraj F s σ).h a ≤ (etraj F s σ).h ℓ := (htr a ha).2
      have h2 := hpos a
      show 31 * (etraj F s τ₀).h a < 16 * (h₀ ⬝ᵥ u)
      rw [hheq a ha]; omega
  have htall : bil (U + Uᵀ) (col Mt ℓ) b < 4 * C.card := htallR _ (hroot ℓ) (by rw [hh])
  -- the partner `x` pairs `≤ 0` with `δ` when `ℓ = y` at a close-pair move
  have hPX : (∀ j, (⟨(etraj F s σ).E, (etraj F s σ).h, y⟩ : Ctx n).inS j → symA (etraj F s σ).E y j ≤ 0) →
      ℓ = y → bil (U + Uᵀ) (col Mt x) b ≤ 0 := by
    intro hclose hy
    rw [hb, ebN, bil_zK]
    refine sum_nonpos fun a ha => ?_
    have hv := hw.nw.pos a ha
    rw [← (htr a ha).1, ← eG_colAt hr σ]
    have h2a := (htr a ha).2
    rw [← hy] at hlt
    have hxS : ¬ 2 * (etraj F s σ).h x ≤ (etraj F s σ).h y := fun h2 => by
      have h3 := hclose x h2; have h4 := hsym y x; linarith
    have hxa : x ≠ a := fun e => by
      apply hxS; rw [e, ← hy]; exact h2a
    have hay : (etraj F s σ).h a < (etraj F s σ).h y := by
      have h5 := hpos a; rw [← hy]; linarith
    have := lower_obtuse hc hxa (by rw [← hy]; exact hlt) hay
    nlinarith
  rcases hcase with ⟨hcall, W, ε, hW, rfl⟩ | ⟨hclose, h1, rfl⟩ | ⟨hclose, h2, rfl⟩
  · have hyℓ : y ≠ ℓ := fun e => hnc ⟨⟨hal, x, by rw [hcy]; exact hc, by rw [hcy]; exact hne,
      by rw [hcy]; exact hcall⟩, by rw [hcy]; exact e⟩
    rw [hMt, col_colOp_mul, if_neg (Ne.symm hyℓ)]
  · by_cases hy : ℓ = y
    · have hP := hPX hclose hy
      have e : col (Mt * colOp y (ev y - ev x)) ℓ = (-1 : ℤ) • col Mt x + (1 : ℤ) • col Mt y := by
        rw [col_colOp_mul, if_pos hy, mulVec_sub, mulVec_ev, mulVec_ev, neg_one_smul, one_smul]; abel
      have hp1 := hpos1 ℓ
      rw [← hh1, hMt, e, dot_lin] at hp1
      rw [hMt, e, VdefN_lin, VdefN, hy]
      rw [hh, hh] at hp1 ⊢
      rw [hy] at htall
      apply V_step _ (by linarith) _ (by omega) <;> [linarith [hpos x]; linarith]
    · rw [hMt, col_colOp_mul, if_neg hy]
  · set j := (etraj F s σ).h x / ((etraj F s σ).h y - (etraj F s σ).h x) with hj
    have hj0 : 0 ≤ j := Int.ediv_nonneg (hpos x).le (by omega)
    by_cases hx : ℓ = x
    · have e : col (Mt * pdivMat x y j) ℓ = (1 + j) • col Mt x + (-j) • col Mt y := by
        rw [col_pdiv_mul Mt hxy, if_pos hx, neg_smul, sub_eq_add_neg]
      have hI : bil (U + Uᵀ) (col Mt y) b ≤ bil (U + Uᵀ) (col Mt x) b := by
        have hcO₀ := ctxOK_of_frame hr.hU hF₀ hc₀
        have hG : ∀ a ∈ C, ∀ b' ∈ C, SG (ectxAt F s τ₀) a b' =
            bil (U + Uᵀ) (col (etraj F s τ₀).Mt a) (col (etraj F s τ₀).Mt b') := fun a ha b' hb' => by
          rw [← G_bil hF₀]; simp [SG, gcmOn, hw.nw.inS a ha, hw.nw.inS b' hb']
        have hoff : ∀ a ∈ C, ∀ b' ∈ C, a ≠ b' → SG (ectxAt F s τ₀) a b' ≤ 0 := fun a ha b' hb' hab => by
          simp only [SG, gcmOn, mem_filter, mem_univ, true_and, hw.nw.inS a ha, hw.nw.inS b' hb', and_self,
            if_true]
          exact hcO₀.obt a b' (hw.nw.inS a ha) (hw.nw.inS b' hb') hab
        have hne' : col Mt x ≠ col Mt y := fun e => by
          have h1 := congrArg (fun u => h₀ ⬝ᵥ u) e
          simp only at h1; rw [hh, hh] at h1; omega
        exact (valid_imag_int_anti hr.hU hr.hV (σ := col (etraj F s τ₀).Mt)
          (fun a _ => ⟨hF₀.mv.root a, by rw [h_col hF₀]; exact hcO₀.hpos a⟩) hG hoff
          (anti_null hr.hU hF₀ hr.hV hc₀ hw.nw) (hroot x) (by rw [hh]; exact hpos x) (hroot y)
          (by rw [hh]; exact hpos y) hne' (by rw [← eG_colAt hr σ, hsym]; omega)
          (by rw [hh, hh]; exact hlt)).2.2 (by rw [← eG_colAt hr σ, hsym]; exact h2)
      have hp1 := hpos1 ℓ
      rw [← hh1, hMt, e, dot_lin] at hp1
      rw [hMt, e, VdefN_lin, VdefN, hx]
      rw [hh, hh] at hp1 ⊢
      rw [hx] at htall
      have hjt : j * ((etraj F s σ).h y - (etraj F s σ).h x) ≤ (etraj F s σ).h x := by
        rw [hj]; exact Int.ediv_mul_le _ (by omega)
      apply V_step _ (by linarith) _ (by omega)
      · nlinarith
      · nlinarith
    · by_cases hy : ℓ = y
      · have e : col (Mt * pdivMat x y j) ℓ = (-(j + 2)) • col Mt x + (j + 1) • col Mt y := by
          rw [col_pdiv_mul Mt hxy, if_neg hx, if_pos hy]
        have hP := hPX hclose hy
        have hp1 := hpos1 ℓ
        rw [← hh1, hMt, e, dot_lin] at hp1
        rw [hMt, e, VdefN_lin, VdefN, hy]
        rw [hh, hh] at hp1 ⊢
        rw [hy] at htall
        exact pdiv_y_arithK hm0 (hpos x) hlt hj hp1 hP (by linarith)
      · rw [hMt, col_pdiv_mul Mt hxy, if_neg hx, if_neg hy]

end FoldWSec

/-! ### The null deficit along one call -/

section NCall

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P) {Mt : Mat n}
  {c : Ctx n} (hF : FInv U h₀ c.E c.h Mt) {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y))
  {F : EvFuel} (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j)
include hU hV hF hc hcall

/-- Tallness at every selection time of the call: `P(Y) < 4m`. -/
lemma etrace_tall_null {C : Finset (Fin n)} {d : Vec n} (hN : NullW c C d) :
    ∀ α ≤ c.nadm F, score c C d (c.ewsq F α) < 4 * C.card := by
  have hcO := ctxOK_of_frame hU hF hc
  intro α hα
  rw [score_eq hU hF]
  refine tall_null hU hF hV hc hN (legal_root hU hF hc (ewsq_legal hU hF hc hcall hα)) fun a ha => ?_
  rw [← ht_eq hU hF]
  have h1 := ewsq_big hU hF hc hcall hα
  have h2 := hN.inS a ha
  have h3 := hcO.hpos a
  unfold Ctx.inS at h2
  omega

/-- **The null deficit between selection times of a call** (Lemma 7.5(b,c)). -/
theorem etrace_null {C : Finset (Fin n)} {d : Vec n} (hN : NullW c C d) (α₀ : ℕ) : ∀ α₁, α₀ ≤ α₁ → α₁ ≤ c.nadm F →
    VtN c C d (c.ewsq F α₁) + ∑ α ∈ Ico α₀ α₁, c.ht (c.ewsq F (α + 1)) *
      ∑ l, (c.ewsq F (α + 1) l - c.ewsq F α l) * nb c C d l ≤ VtN c C d (c.ewsq F α₀) := by
  have hcO := ctxOK_of_frame hU hF hc
  intro α₁ h01
  induction α₁, h01 using Nat.le_induction with
  | base => intro _; simp
  | succ α hα ih =>
    intro hαN
    have ih := ih (by omega)
    have hstep := keep_null hcO hN (Wa := c.ewsq F α) (Wb := c.ewsq F (α + 1))
      (ewsq_mono hU hF hc hcall (Nat.le_succ α) hαN)
      (fun l hl => by
        by_cases h0 : c.ewsq F (α + 1) l = 0
        · exact ewsq_supp hU hF hc hcall (by omega : α ≤ c.nadm F) l (by rw [h0] at hl; exact Ne.symm hl)
        · exact ewsq_supp hU hF hc hcall hαN l h0)
      (by have := etrace_tall_null (F := F) hU hV hF hc hcall hN α (by omega); omega)
    rw [Finset.sum_Ico_succ_top hα]
    unfold VtN at ih ⊢
    linarith

/-- **The written column**: its null deficit is at most that of the last selection state. -/
theorem eend_null {C : Finset (Fin n)} {d : Vec n} (hN : NullW c C d)
    {W : Vec n} {ε : ℤ} (hq : EQ U Mt c (c.ewsq F (c.nadm F)) W ε)
    (hz : ε = -1 → IsRealRoot (U + Uᵀ) (Mt *ᵥ (ev c.y - W))) :
    ε * c.ht W * (8 * C.card - ε * score c C d W) ≤ VtN c C d (c.ewsq F (c.nadm F)) := by
  have hcO := ctxOK_of_frame hU hF hc
  obtain ⟨⟨hW0, hWS, hcase⟩, Wp, hNp, hpS0, hbigp, hLp, hpW, hfl, -⟩ := hq
  have htallN := etrace_tall_null (F := F) hU hV hF hc hcall hN (c.nadm F) le_rfl
  have hsuppN := ewsq_supp hU hF hc hcall (le_refl (c.nadm F))
  have hpS : ∀ l, Wp l ≠ c.ewsq F (c.nadm F) l → c.inS l := fun l hl => by
    by_cases h0 : Wp l = 0
    · exact hsuppN l (by rw [h0] at hl; exact Ne.symm hl)
    · exact hpS0 l h0
  have hk1 := keep_null hcO hN hNp hpS (by omega)
  have hg1 := gain_nonneg hcO hN hNp hpS
  rcases hcase with ⟨rfl, hneg, -⟩ | ⟨rfl, hpos, -⟩ | ⟨rfl, hbig, -, -⟩
  · have hf := flip_null hU hF hV hc hN hLp hbigp (hfl rfl) hneg (hz rfl)
    have : 0 ≤ c.ht Wp := by have := hcO.Hpos; omega
    unfold VtN
    nlinarith
  · have hNW : ∀ l, c.ewsq F (c.nadm F) l ≤ W l := fun l => le_trans (hNp l) (hpW l)
    have hWS' : ∀ l, W l ≠ c.ewsq F (c.nadm F) l → c.inS l := fun l hl => by
      by_cases h0 : W l = 0
      · exact hsuppN l (by rw [h0] at hl; exact Ne.symm hl)
      · exact hWS l h0
    have hk := keep_null hcO hN hNW hWS' (by omega)
    have hg := gain_nonneg hcO hN hNW hWS'
    have : 0 ≤ c.ht W * ∑ l, (W l - c.ewsq F (c.nadm F) l) * nb c C d l := mul_nonneg hpos.le hg
    unfold VtN at hk ⊢
    nlinarith
  · have hNW : ∀ l, c.ewsq F (c.nadm F) l ≤ W l := fun l => le_trans (hNp l) (hpW l)
    have hWS' : ∀ l, W l ≠ c.ewsq F (c.nadm F) l → c.inS l := fun l hl => by
      by_cases h0 : W l = 0
      · exact hsuppN l (by rw [h0] at hl; exact Ne.symm hl)
      · exact hWS l h0
    have hk := keep_null hcO hN hNW hWS' (by omega)
    have hg := gain_nonneg hcO hN hNW hWS'
    have : 0 ≤ c.ht W * ∑ l, (W l - c.ewsq F (c.nadm F) l) * nb c C d l :=
      mul_nonneg (by have := hcO.Hpos; omega) hg
    unfold VtN at hk ⊢
    nlinarith

end NCall

/-! ### Along the run -/

section NRun

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n}

/-- The payment of admission `φ` of the call at `τ` to the null witness `(C, d)`. -/
def payN (F : EvFuel) (s : OSt n) (C : Finset (Fin n)) (d : Vec n) (τ φ : ℕ) : ℤ :=
  (ectxAt F s τ).ht ((ectxAt F s τ).ewsq F (φ + 1)) *
    ∑ l, ((ectxAt F s τ).ewsq F (φ + 1) l - (ectxAt F s τ).ewsq F φ l) * nb (ectxAt F s τ) C d l

variable (hr : ERunOK U h₀ P F s)
include hr

/-- **A call on `ℓ` while the fold witness survives**: payments, positivity, start and written column. -/
lemma FoldW.call_facts {τ₀ φ₀ : ℕ} {C : Finset (Fin n)} {d : Vec n} (hw : FoldW F s τ₀ φ₀ C d) {τ : ℕ}
    (hτ : τ₀ ≤ τ) (hs : ESurv F s (ectxAt F s τ₀).y C τ₀ τ) (hC : ECallAt F s τ)
    (hy : (ectxAt F s τ).y = (ectxAt F s τ₀).y) :
    (∀ φ₁ φ₂, φ₁ ≤ φ₂ → φ₂ ≤ (ectxAt F s τ).nadm F →
      VtN (ectxAt F s τ) C d ((ectxAt F s τ).ewsq F φ₂) + ∑ φ ∈ Ico φ₁ φ₂, payN F s C d τ φ ≤
        VtN (ectxAt F s τ) C d ((ectxAt F s τ).ewsq F φ₁)) ∧
    (∀ φ ≤ (ectxAt F s τ).nadm F, 0 < VtN (ectxAt F s τ) C d ((ectxAt F s τ).ewsq F φ)) ∧
    (∀ φ < (ectxAt F s τ).nadm F, 0 ≤ payN F s C d τ φ) ∧
    VtN (ectxAt F s τ) C d ((ectxAt F s τ).ewsq F 0) =
      VdefN U h₀ (ebN F s τ₀ C d) (8 * C.card) (col (etraj F s τ).Mt (ectxAt F s τ₀).y) ∧
    (EIsNext F (etraj F s τ) →
      VdefN U h₀ (ebN F s τ₀ C d) (8 * C.card) (col (etraj F s (τ + 1)).Mt (ectxAt F s τ₀).y) ≤
        VtN (ectxAt F s τ) C d ((ectxAt F s τ).ewsq F ((ectxAt F s τ).nadm F))) := by
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  obtain ⟨hN, hVt, hsc⟩ := hw.at_call hr hτ hs hy
  have hcO := ctxOK_of_frame hr.hU hF hc
  set c := ectxAt F s τ with hcdef
  set N := c.nadm F
  have hbig : ∀ φ ≤ N, 31 * c.H < 32 * c.ht (c.ewsq F φ) := fun φ hφ => ewsq_big hr.hU hF hc hcall hφ
  have hHp := hcO.Hpos
  refine ⟨fun φ₁ φ₂ h12 h2 => etrace_null hr.hU hr.hV hF hc hcall hN φ₁ φ₂ h12 h2,
    fun φ hφ => ?_, fun φ hφ => ?_, ?_, fun hNx => ?_⟩
  · have h1 := etrace_tall_null hr.hU hr.hV hF hc hcall hN φ hφ
    have h2 := hbig φ hφ
    show 0 < c.ht (c.ewsq F φ) * (8 * C.card - score c C d (c.ewsq F φ))
    exact mul_pos (by linarith) (by linarith)
  · have h2 := hbig (φ + 1) hφ
    show 0 ≤ c.ht (c.ewsq F (φ + 1)) * ∑ l, (c.ewsq F (φ + 1) l - c.ewsq F φ l) * nb c C d l
    refine mul_nonneg (by omega) (gain_nonneg hcO hN (ewsq_mono hr.hU hF hc hcall (by omega : φ ≤ φ + 1) hφ)
      fun l hl => ?_)
    by_cases h0 : c.ewsq F (φ + 1) l = 0
    · exact ewsq_supp hr.hU hF hc hcall (by omega : φ ≤ N) l (by rw [h0] at hl; exact Ne.symm hl)
    · exact ewsq_supp hr.hU hF hc hcall hφ l h0
  · rw [hVt, show c.ewsq F 0 = 0 from rfl, sub_zero, mulVec_ev]
  · obtain ⟨M, hM⟩ := hNx
    obtain ⟨W, ε, hW', rfl⟩ := ecallAt_next hC hM
    have hMt : (etraj F s (τ + 1)).Mt = (etraj F s τ).Mt * colOp c.y (ε • (ev c.y - W)) := by
      show (eostep F (etraj F s τ)).Mt = _; unfold eostep; rw [hM]
    have hcol : col (etraj F s (τ + 1)).Mt (ectxAt F s τ₀).y =
        ε • ((etraj F s τ).Mt *ᵥ (ev (ectxAt F s τ₀).y - W)) := by
      rw [hMt, col_colOp_mul, if_pos hy.symm, mulVec_smul, hy]
    have hq := end_spec hr.hU hr.hV hF hc hcall hW'
    have hz : ε = -1 → IsRealRoot (U + Uᵀ) ((etraj F s τ).Mt *ᵥ (ev c.y - W)) := by
      intro he
      have h1 := (hr.finv (τ + 1)).mv.root (ectxAt F s τ₀).y
      rw [hcol, he, neg_one_smul, ← hy] at h1
      have := h1.neg (isCartanLike_sym hr.hU)
      rwa [neg_neg] at this
    have hend := eend_null hr.hU hr.hV hF hc hcall hN hq hz
    rw [hcol]
    have e := VdefN_lin U h₀ (ebN F s τ₀ C d) (8 * C.card) ε 0 ((etraj F s τ).Mt *ᵥ (ev (ectxAt F s τ₀).y - W)) 0
    rw [zero_smul, add_zero] at e
    rw [e, ← (hsc W).1, ← (hsc W).2]
    have : (ε * c.ht W + 0 * (h₀ ⬝ᵥ (0 : Vec n))) *
        (8 * C.card - (ε * score c C d W + 0 * bil (U + Uᵀ) 0 (ebN F s τ₀ C d))) =
        ε * c.ht W * (8 * C.card - ε * score c C d W) := by ring
    rw [this]; exact hend

/-- The slot column after the witness: its null deficit is at most `V(τ₀, φ₀)` while the witness survives. -/
lemma FoldW.col_le {τ₀ φ₀ : ℕ} {C : Finset (Fin n)} {d : Vec n} (hw : FoldW F s τ₀ φ₀ C d) :
    ∀ τ, τ₀ + 1 ≤ τ → EAlive F s τ → ESurv F s (ectxAt F s τ₀).y C τ₀ τ →
      VdefN U h₀ (ebN F s τ₀ C d) (8 * C.card) (col (etraj F s τ).Mt (ectxAt F s τ₀).y) ≤
        VtN (ectxAt F s τ₀) C d ((ectxAt F s τ₀).ewsq F φ₀) := by
  have hs0 : ESurv F s (ectxAt F s τ₀).y C τ₀ τ₀ := fun σ h1 h2 => absurd h2 (by omega)
  have hf0 := hw.call_facts hr le_rfl hs0 hw.call rfl
  intro τ hτ
  induction τ, hτ using Nat.le_induction with
  | base =>
    intro hal _
    have h1 := hf0.2.2.2.2 (hal τ₀ (by omega))
    have h2 := hf0.1 φ₀ _ hw.le le_rfl
    have h3 : 0 ≤ ∑ φ ∈ Ico φ₀ ((ectxAt F s τ₀).nadm F), payN F s C d τ₀ φ :=
      sum_nonneg fun φ hφ => hf0.2.2.1 φ (by simp only [mem_Ico] at hφ; omega)
    linarith
  | succ τ hτ ih =>
    intro hal hs
    have ih := ih (ealive_mono hal (by omega)) (hs.mono (by omega))
    by_cases hcl : ECallAt F s τ ∧ (ectxAt F s τ).y = (ectxAt F s τ₀).y
    · have hf := hw.call_facts hr (by omega) (hs.mono (by omega)) hcl.1 hcl.2
      have h1 := hf.2.2.2.2 (hal τ (by omega))
      have h2 := hf.1 0 _ (Nat.zero_le _) le_rfl
      have h3 : 0 ≤ ∑ φ ∈ Ico 0 ((ectxAt F s τ).nadm F), payN F s C d τ φ :=
        sum_nonneg fun φ hφ => hf.2.2.1 φ (by simp only [mem_Ico] at hφ; omega)
      rw [hf.2.2.2.1] at h2
      linarith
    · have := hw.other_step hr (by omega) hs (ealive_mono hal (by omega)) hcl
      linarith

/-- **Lemma 7.5 along the run**: from the moment `(τ₀, φ₀)` of a fold witness to a later selection time
`(τ₁, φ₁)` of a call on `ℓ` within survival, the null deficit drops at least by the payments of the admissions of
`τ₁` before `φ₁` (from `φ₀` on if `τ₁ = τ₀`). -/
theorem FoldW.deficit {τ₀ φ₀ : ℕ} {C : Finset (Fin n)} {d : Vec n} (hw : FoldW F s τ₀ φ₀ C d) {τ₁ φ₁ : ℕ}
    (hC₁ : ECallAt F s τ₁) (hy₁ : (ectxAt F s τ₁).y = (ectxAt F s τ₀).y) (hφ₁ : φ₁ ≤ (ectxAt F s τ₁).nadm F)
    (hs : ESurv F s (ectxAt F s τ₀).y C τ₀ τ₁) (hlex : τ₀ < τ₁ ∨ (τ₀ = τ₁ ∧ φ₀ ≤ φ₁)) :
    VtN (ectxAt F s τ₁) C d ((ectxAt F s τ₁).ewsq F φ₁) +
        ∑ φ ∈ Ico (if τ₀ = τ₁ then φ₀ else 0) φ₁, payN F s C d τ₁ φ ≤
      VtN (ectxAt F s τ₀) C d ((ectxAt F s τ₀).ewsq F φ₀) ∧
    0 < VtN (ectxAt F s τ₁) C d ((ectxAt F s τ₁).ewsq F φ₁) := by
  rcases hlex with hlt | ⟨rfl, hle⟩
  · have hf := hw.call_facts hr hlt.le hs hC₁ hy₁
    have h1 := hf.1 0 φ₁ (Nat.zero_le _) hφ₁
    rw [hf.2.2.2.1] at h1
    have h2 := hw.col_le hr τ₁ hlt hC₁.1 hs
    rw [if_neg hlt.ne]
    exact ⟨by linarith, hf.2.1 φ₁ hφ₁⟩
  · have hf := hw.call_facts hr le_rfl hs hC₁ rfl
    rw [if_pos rfl]
    exact ⟨hf.1 φ₀ φ₁ hle hφ₁, hf.2.1 φ₁ hφ₁⟩

end NRun

end QuiverMutation.SimpleDesc.Evict

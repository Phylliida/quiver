import QuiverMutation.SimpleDesc.EvictRun
import QuiverMutation.SimpleDesc.PhaseLinPay

/-!
# LEVICT: the deficit along outer time (copy of the outer part of `PhaseLinPay.lean` for `stepEv`)

For an event `(τ₀, α₀)` with witness `(K, v)` (`EventW`) put `b = Σ_K v_a x_a(τ₀)` and `V(u) = h(u)(4620 − (u, b))`.
While the witness survives (`ESurv`), writes that are not calls on `ℓ` do not increase the deficit of the slot
column (`EventW.other_step`, `LEVICT-PROOF.md` §5.1 via LPB Lemma 4.3).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGCharge

variable {n : ℕ}

/-- **The kinds of a frame write of LEVICT**: a call (ending with `W`, `ε`), or a close-pair move. -/
lemma estep_cases {F : EvFuel} {E : Mat n} {h : Vec n} {M : Mat n} (hs : stepEv F E h = .next M) :
    ∃ x y, choosePair E h = some (x, y) ∧ h x ≠ h y ∧
      (((∃ j, (⟨E, h, y⟩ : Ctx n).inS j ∧ 0 < (⟨E, h, y⟩ : Ctx n).p 0 j) ∧
          ∃ W ε, evCall (⟨E, h, y⟩ : Ctx n) F = .ok W ε ∧ M = colOp y (ε • (ev y - W))) ∨
        ((∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0) ∧ symA E x y = 1 ∧ M = colOp y (ev y - ev x)) ∨
        ((∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0) ∧ symA E x y = 2 ∧
          M = pdivMat x y (h x / (h y - h x)))) := by
  unfold stepEv at hs
  rcases hc : choosePair E h with _ | ⟨x, y⟩ <;> rw [hc] at hs
  · simp at hs
  simp only at hs
  refine ⟨x, y, rfl, ?_⟩
  split_ifs at hs with heq hclose h1 h2 h3
  · simp only [SO.next.injEq] at hs; exact ⟨heq, Or.inr (Or.inl ⟨hclose, h1, hs.symm⟩)⟩
  · simp only [SO.next.injEq] at hs; exact ⟨heq, Or.inr (Or.inr ⟨hclose, h2, hs.symm⟩)⟩
  · refine ⟨heq, Or.inl ⟨?_, ?_⟩⟩
    · push Not at hclose
      obtain ⟨j, hj, hp⟩ := hclose
      exact ⟨j, hj, by simpa [Ctx.p, Ctx.G] using hp⟩
    · unfold callSO at hs
      split at hs
      · rename_i W ε hW; simp only [SO.next.injEq] at hs; exact ⟨W, ε, hW, hs.symm⟩
      · simp at hs
      · simp at hs

/-! ### Survival of a witness -/

section ESurv

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n}

/-- The witness `K` of a reset at `τ₀` on slot `ℓ` survives up to `τ`: no write in `[τ₀, τ)` changes a column
of `K` or leaves `h_ℓ < 2 h_a` (`LPB-PROOF.md` Definition 4.1). -/
def ESurv (F : EvFuel) (s : OSt n) (ℓ : Fin n) (K : Finset (Fin n)) (τ₀ τ : ℕ) : Prop :=
  ∀ σ, τ₀ ≤ σ → σ < τ → ∀ a ∈ K,
    col (etraj F s (σ + 1)).Mt a = col (etraj F s σ).Mt a ∧ 2 * (etraj F s (σ + 1)).h a ≤ (etraj F s (σ + 1)).h ℓ

lemma ESurv.mono {ℓ : Fin n} {K : Finset (Fin n)} {τ₀ τ τ' : ℕ} (h : ESurv F s ℓ K τ₀ τ) (hle : τ' ≤ τ) :
    ESurv F s ℓ K τ₀ τ' := fun σ h1 h2 => h σ h1 (by omega)

/-- An event witness: an event of the call at `τ` at selection time `α ≤ nadm`, `K ⊆ S`, `1 ≤ |K| ≤ 10`, a
`231`-witness of `S`. -/
structure EventW (F : EvFuel) (s : OSt n) (τ α : ℕ) (K : Finset (Fin n)) (v : Vec n) : Prop where
  call : ECallAt F s τ
  le : α ≤ (ectxAt F s τ).nadm F
  inS : ∀ a ∈ K, (ectxAt F s τ).inS a
  ne : K.Nonempty
  card : K.card ≤ 10
  wit : Witness (SG (ectxAt F s τ)) K v 231

variable (hr : ERunOK U h₀ P F s)
include hr

/-- **Lemma 4.2 (survival)**: columns of `K` are those of `τ₀`, and `2 h_a ≤ h_ℓ`. -/
lemma EventW.transfer {τ₀ φ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : EventW F s τ₀ φ K v) {τ : ℕ}
    (hτ : τ₀ ≤ τ) (hs : ESurv F s (ectxAt F s τ₀).y K τ₀ τ) :
    ∀ a ∈ K, col (etraj F s τ).Mt a = col (etraj F s τ₀).Mt a ∧
      2 * (etraj F s τ).h a ≤ (etraj F s τ).h (ectxAt F s τ₀).y := by
  induction τ, hτ using Nat.le_induction with
  | base => exact fun a ha => ⟨rfl, hw.inS a ha⟩
  | succ τ hτ ih =>
    intro a ha
    obtain ⟨h1, h2⟩ := hs τ hτ (by omega) a ha
    exact ⟨h1.trans (ih (hs.mono (by omega)) a ha).1, h2⟩

end ESurv
section Deficit

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n}

/-- The witness vector `b_R = Σ_K v_a x_a(τ₀)`. -/
def ebAt (F : EvFuel) (s : OSt n) (τ₀ : ℕ) (K : Finset (Fin n)) (v : Vec n) : Vec n :=
  Lin28.zK K v (col (etraj F s τ₀).Mt)

variable (hr : ERunOK U h₀ P F s)
include hr

lemma eh_colAt (τ : ℕ) (a : Fin n) : h₀ ⬝ᵥ col (etraj F s τ).Mt a = (etraj F s τ).h a := by
  rw [(hr.finv τ).hh, vecMul_col]

lemma eG_colAt (τ : ℕ) (a b : Fin n) :
    symA (etraj F s τ).E a b = bil (U + Uᵀ) (col (etraj F s τ).Mt a) (col (etraj F s τ).Mt b) := by
  rw [← mulVec_ev, ← mulVec_ev, ← (hr.finv τ).pr_eq, pr_ev_left]
  simp [ev, Pi.single_apply]

/-- **Tallness** for a reset witness: a real root at least as tall as the members pairs `< 2310` with `b`. -/
lemma EventW.tall {τ₀ φ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : EventW F s τ₀ φ K v) {u : Vec n}
    (hu : IsRealRoot (U + Uᵀ) u) (hhu : ∀ a ∈ K, (etraj F s τ₀).h a ≤ h₀ ⬝ᵥ u) :
    bil (U + Uᵀ) u (ebAt F s τ₀ K v) < 2310 := by
  obtain ⟨x, hc, hF, -⟩ := ecallAt_data hr hw.call
  exact tall_ghost hr.hU hF hr.hV hc (hw.inS) hw.wit hw.card hw.ne hu hhu

/-- **(R4) for a reset witness** with `(y, x) = 2`, `0 < h(x) < h(y)`: `(y, b) ≤ (x, b)`. -/
lemma EventW.imag {τ₀ φ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : EventW F s τ₀ φ K v) {X Y : Vec n}
    (hX : IsRealRoot (U + Uᵀ) X) (hY : IsRealRoot (U + Uᵀ) Y) (hX0 : 0 < h₀ ⬝ᵥ X) (hXY : h₀ ⬝ᵥ X < h₀ ⬝ᵥ Y)
    (h2 : bil (U + Uᵀ) Y X = 2) : bil (U + Uᵀ) Y (ebAt F s τ₀ K v) ≤ bil (U + Uᵀ) X (ebAt F s τ₀ K v) := by
  obtain ⟨x, hc, hF, -⟩ := ecallAt_data hr hw.call
  have hcO := ctxOK_of_frame hr.hU hF hc
  have hKS := hw.inS
  set c := ectxAt F s τ₀
  have hG : ∀ a ∈ K, ∀ b ∈ K, SG c a b = bil (U + Uᵀ) (col (etraj F s τ₀).Mt a) (col (etraj F s τ₀).Mt b) :=
    fun a ha b hb => by rw [← G_bil hF]; simp [SG, gcmOn, hKS a ha, hKS b hb]
  have hoff : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → SG c a b ≤ 0 := fun a ha b hb hab => by
    simp only [SG, gcmOn, mem_filter, mem_univ, true_and, hKS a ha, hKS b hb, and_self, if_true]
    exact hcO.obt a b (hKS a ha) (hKS b hb) hab
  have hne : X ≠ Y := fun e => by rw [e] at hXY; exact lt_irrefl _ hXY
  exact (valid_imag_int hr.hU hr.hV (σ := col (etraj F s τ₀).Mt)
    (fun a _ => ⟨hF.mv.root a, by rw [h_col hF]; exact hcO.hpos a⟩) hG hoff hw.wit hw.ne hX hX0 hY
    (by omega) hne (by omega) hXY).2.2 h2

/-- The witness, the inclusion `K ⊆ S` and the score transfer to a later call on `ℓ` while it survives. -/
lemma EventW.at_call {τ₀ φ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : EventW F s τ₀ φ K v) {τ : ℕ}
    (hτ : τ₀ ≤ τ) (hs : ESurv F s (ectxAt F s τ₀).y K τ₀ τ) (hy : (ectxAt F s τ).y = (ectxAt F s τ₀).y) :
    (∀ a ∈ K, (ectxAt F s τ).inS a) ∧ Witness (SG (ectxAt F s τ)) K v 231 ∧
      (∀ W, Vt (ectxAt F s τ) K v W = Vdef U h₀ (ebAt F s τ₀ K v) ((etraj F s τ).Mt *ᵥ (ev (ectxAt F s τ₀).y - W))) ∧
      ∀ W, score (ectxAt F s τ) K v W =
          bil (U + Uᵀ) ((etraj F s τ).Mt *ᵥ (ev (ectxAt F s τ₀).y - W)) (ebAt F s τ₀ K v) ∧
        (ectxAt F s τ).ht W = h₀ ⬝ᵥ ((etraj F s τ).Mt *ᵥ (ev (ectxAt F s τ₀).y - W)) := by
  have htr := hw.transfer hr hτ hs
  have hKS : ∀ a ∈ K, (ectxAt F s τ).inS a := fun a ha => by
    unfold Ctx.inS Ctx.H; rw [hy]; exact (htr a ha).2
  have hKS₀ := hw.inS
  have hF : FInv U h₀ (ectxAt F s τ).E (ectxAt F s τ).h (etraj F s τ).Mt := hr.finv τ
  have hF₀ : FInv U h₀ (ectxAt F s τ₀).E (ectxAt F s τ₀).h (etraj F s τ₀).Mt := hr.finv τ₀
  have hb : Lin28.zK K v (col (etraj F s τ).Mt) = ebAt F s τ₀ K v := by
    unfold ebAt Lin28.zK; exact sum_congr rfl fun a ha => by rw [(htr a ha).1]
  refine ⟨hKS, witness_congr hw.wit fun a ha b hb => ?_, fun W => ?_, fun W => ?_⟩
  · simp only [SG, gcmOn, mem_filter, mem_univ, true_and, hKS a ha, hKS b hb, hKS₀ a ha, hKS₀ b hb,
      and_self, if_true]
    rw [G_bil hF, G_bil hF₀, (htr a ha).1, (htr b hb).1]
  · unfold Vt Vdef
    rw [score_eq hr.hU hF, hb, ht_eq hr.hU hF, ← hy]
  · rw [score_eq hr.hU hF, hb, ht_eq hr.hU hF, ← hy]; exact ⟨rfl, rfl⟩

end Deficit
section Other

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n}
variable (hr : ERunOK U h₀ P F s)
include hr

/-- **Lemma 4.3, steps 3–5**: a write at `σ` that is not a call on `ℓ` does not increase the deficit of the slot
column `x_ℓ` while the witness survives. -/
lemma EventW.other_step {τ₀ φ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : EventW F s τ₀ φ K v) {σ : ℕ}
    (hσ : τ₀ ≤ σ) (hs : ESurv F s (ectxAt F s τ₀).y K τ₀ (σ + 1)) (hal : EAlive F s σ)
    (hnc : ¬ (ECallAt F s σ ∧ (ectxAt F s σ).y = (ectxAt F s τ₀).y)) :
    Vdef U h₀ (ebAt F s τ₀ K v) (col (etraj F s (σ + 1)).Mt (ectxAt F s τ₀).y) ≤
      Vdef U h₀ (ebAt F s τ₀ K v) (col (etraj F s σ).Mt (ectxAt F s τ₀).y) := by
  set ℓ := (ectxAt F s τ₀).y with hℓ
  set b := ebAt F s τ₀ K v with hb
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
  have hxyp := (choosePair_spec hc).1
  have htr := hw.transfer hr hσ (hs.mono (by omega))
  set Mt := (etraj F s σ).Mt with hMtdef
  have hroot : ∀ k, IsRealRoot (U + Uᵀ) (col Mt k) := (hr.finv σ).mv.root
  have hpos := (hr.finv σ).pos
  have hpos1 := (hr.finv (σ + 1)).pos
  have hh := eh_colAt hr σ
  have hh1 := eh_colAt hr (σ + 1)
  have hsym : ∀ a c, symA (etraj F s σ).E a c = symA (etraj F s σ).E c a := fun a c => by simp [symA, add_comm]
  -- tallness of `x_ℓ(σ)`
  have hheq : ∀ a ∈ K, (etraj F s τ₀).h a = (etraj F s σ).h a := fun a ha => by
    rw [← eh_colAt hr τ₀, ← eh_colAt hr σ, (htr a ha).1]
  have htall : bil (U + Uᵀ) (col Mt ℓ) b < 2310 := hw.tall hr (hroot ℓ) fun a ha => by
    rw [hh, hheq a ha]
    have h1 := (htr a ha).2; have h2 := hpos a; linarith
  -- the partner `x` pairs `≤ 0` with `b` when `ℓ = y` at a close-pair move
  have hPX : (∀ j, (⟨(etraj F s σ).E, (etraj F s σ).h, y⟩ : Ctx n).inS j → symA (etraj F s σ).E y j ≤ 0) →
      ℓ = y → bil (U + Uᵀ) (col Mt x) b ≤ 0 := by
    intro hclose hy
    rw [hb, ebAt, bil_zK]
    refine sum_nonpos fun a ha => ?_
    have hv := hw.wit.pos a ha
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
  · -- a call on `y ≠ ℓ`
    have hyℓ : y ≠ ℓ := fun e => hnc ⟨⟨hal, x, by rw [hcy]; exact hc, by rw [hcy]; exact hne,
      by rw [hcy]; exact hcall⟩, by rw [hcy]; exact e⟩
    rw [hMt, col_colOp_mul, if_neg (Ne.symm hyℓ)]
  · -- pairing 1
    by_cases hy : ℓ = y
    · have hP := hPX hclose hy
      have e : col (Mt * colOp y (ev y - ev x)) ℓ = (-1 : ℤ) • col Mt x + (1 : ℤ) • col Mt y := by
        rw [col_colOp_mul, if_pos hy, mulVec_sub, mulVec_ev, mulVec_ev, neg_one_smul, one_smul]; abel
      have hp1 := hpos1 ℓ
      rw [← hh1, hMt, e, dot_lin] at hp1
      rw [hMt, e, Vdef_lin, Vdef, hy]
      rw [hh, hh] at hp1 ⊢
      rw [hy] at htall
      apply V_step _ (by linarith) _ (by omega) <;> [linarith [hpos x]; linarith]
    · rw [hMt, col_colOp_mul, if_neg hy]
  · -- pairing 2
    set j := (etraj F s σ).h x / ((etraj F s σ).h y - (etraj F s σ).h x) with hj
    have hj0 : 0 ≤ j := Int.ediv_nonneg (hpos x).le (by omega)
    by_cases hx : ℓ = x
    · have e : col (Mt * pdivMat x y j) ℓ = (1 + j) • col Mt x + (-j) • col Mt y := by
        rw [col_pdiv_mul Mt hxy, if_pos hx, neg_smul, sub_eq_add_neg]
      have hI : bil (U + Uᵀ) (col Mt y) b ≤ bil (U + Uᵀ) (col Mt x) b :=
        hw.imag hr (hroot x) (hroot y) (by rw [hh]; exact hpos x) (by rw [hh, hh]; exact hlt)
          (by rw [← eG_colAt hr σ, hsym]; exact h2)
      have hp1 := hpos1 ℓ
      rw [← hh1, hMt, e, dot_lin] at hp1
      rw [hMt, e, Vdef_lin, Vdef, hx]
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
        rw [hMt, e, Vdef_lin, Vdef, hy]
        rw [hh, hh] at hp1 ⊢
        rw [hy] at htall
        exact pdiv_y_arith (hpos x) hlt hj hp1 hP (by linarith)
      · rw [hMt, col_pdiv_mul Mt hxy, if_neg hx, if_neg hy]

end Other

/-! ### The deficit along one call of LEVICT (copy of `PhaseLinCall.lean` for the selection times) -/

section ECall

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P) {Mt : Mat n}
  {c : Ctx n} (hF : FInv U h₀ c.E c.h Mt) {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y))
  {F : EvFuel} (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j)
include hU hV hF hc hcall

/-- Tallness at every selection time of the call. -/
lemma etrace_tall {K : Finset (Fin n)} {v : Vec n}
    (hKS : ∀ a ∈ K, c.inS a) (hW : Witness (SG c) K v 231) (hK10 : K.card ≤ 10) (hK : K.Nonempty) :
    ∀ α ≤ c.nadm F, score c K v (c.ewsq F α) < 2310 := by
  have hcO := ctxOK_of_frame hU hF hc
  intro α hα
  rw [score_eq hU hF]
  refine tall_ghost hU hF hV hc hKS hW hK10 hK (legal_root hU hF hc (ewsq_legal hU hF hc hcall hα)) fun a ha => ?_
  rw [← ht_eq hU hF]
  have h1 := ewsq_big hU hF hc hcall hα
  have h2 := hKS a ha
  have h3 := hcO.Hpos
  unfold Ctx.inS at h2
  omega

/-- **The deficit between selection times of a call** (the payments of Lemma 5.2). -/
theorem etrace_deficit {K : Finset (Fin n)} {v : Vec n}
    (hKS : ∀ a ∈ K, c.inS a) (hW : Witness (SG c) K v 231) (hK10 : K.card ≤ 10) (hK : K.Nonempty)
    (α₀ : ℕ) : ∀ α₁, α₀ ≤ α₁ → α₁ ≤ c.nadm F →
      Vt c K v (c.ewsq F α₁) + ∑ α ∈ Ico α₀ α₁, c.ht (c.ewsq F (α + 1)) *
        ∑ l ∈ K, (c.ewsq F (α + 1) l - c.ewsq F α l) ≤ Vt c K v (c.ewsq F α₀) := by
  have hcO := ctxOK_of_frame hU hF hc
  intro α₁ h01
  induction α₁, h01 using Nat.le_induction with
  | base => intro _; simp
  | succ α hα ih =>
    intro hαN
    have ih := ih (by omega)
    have hstep := keep_deficit hU hF hV hc hKS hW (Wa := c.ewsq F α) (Wb := c.ewsq F (α + 1))
      (ewsq_mono hU hF hc hcall (Nat.le_succ α) hαN)
      (fun l hl => by
        by_cases h0 : c.ewsq F (α + 1) l = 0
        · exact ewsq_supp hU hF hc hcall (by omega : α ≤ c.nadm F) l (by rw [h0] at hl; exact Ne.symm hl)
        · exact ewsq_supp hU hF hc hcall hαN l h0)
      (by have := ewsq_big hU hF hc hcall hαN; have := hcO.Hpos; omega)
      (by have := etrace_tall (F := F) hU hV hF hc hcall hKS hW hK10 hK α (by omega); omega)
    rw [Finset.sum_Ico_succ_top hα]
    unfold Vt at ih ⊢
    linarith

/-- **The written column**: its deficit is at most that of the last selection state. -/
theorem eend_deficit {K : Finset (Fin n)} {v : Vec n}
    (hKS : ∀ a ∈ K, c.inS a) (hW : Witness (SG c) K v 231) (hK10 : K.card ≤ 10) (hK : K.Nonempty)
    {W : Vec n} {ε : ℤ} (hq : EQ U Mt c (c.ewsq F (c.nadm F)) W ε)
    (hz : ε = -1 → IsRealRoot (U + Uᵀ) (Mt *ᵥ (ev c.y - W))) :
    ε * c.ht W * (4620 - ε * score c K v W) ≤ Vt c K v (c.ewsq F (c.nadm F)) := by
  have hcO := ctxOK_of_frame hU hF hc
  obtain ⟨⟨hW0, hWS, hcase⟩, Wp, hNp, hpS0, hbigp, hLp, hpW, hfl, -⟩ := hq
  have htallN := etrace_tall (F := F) hU hV hF hc hcall hKS hW hK10 hK (c.nadm F) le_rfl
  have hsuppN := ewsq_supp hU hF hc hcall (le_refl (c.nadm F))
  have hpS : ∀ l, Wp l ≠ c.ewsq F (c.nadm F) l → c.inS l := fun l hl => by
    by_cases h0 : Wp l = 0
    · exact hsuppN l (by rw [h0] at hl; exact Ne.symm hl)
    · exact hpS0 l h0
  have hk1 := keep_deficit hU hF hV hc hKS hW hNp hpS (by have := hcO.Hpos; omega) (by omega)
  have hsum0 : 0 ≤ c.ht Wp * ∑ l ∈ K, (Wp l - c.ewsq F (c.nadm F) l) :=
    mul_nonneg (by have := hcO.Hpos; omega) (sum_nonneg fun l _ => by have := hNp l; omega)
  rcases hcase with ⟨rfl, hneg, -⟩ | ⟨rfl, hpos, -⟩ | ⟨rfl, hbig, -, -⟩
  · have hf := flip_deficit hU hF hV hc hKS hW hK10 hK hLp hbigp (hfl rfl) hneg (hz rfl)
    unfold Vt
    nlinarith
  · have hNW : ∀ l, c.ewsq F (c.nadm F) l ≤ W l := fun l => le_trans (hNp l) (hpW l)
    have hk := keep_deficit hU hF hV hc hKS hW hNW (fun l hl => by
      by_cases h0 : W l = 0
      · exact hsuppN l (by rw [h0] at hl; exact Ne.symm hl)
      · exact hWS l h0) hpos.le (by omega)
    have : 0 ≤ c.ht W * ∑ l ∈ K, (W l - c.ewsq F (c.nadm F) l) :=
      mul_nonneg hpos.le (sum_nonneg fun l _ => by have := hNW l; omega)
    unfold Vt
    nlinarith
  · have hNW : ∀ l, c.ewsq F (c.nadm F) l ≤ W l := fun l => le_trans (hNp l) (hpW l)
    have hk := keep_deficit hU hF hV hc hKS hW hNW (fun l hl => by
      by_cases h0 : W l = 0
      · exact hsuppN l (by rw [h0] at hl; exact Ne.symm hl)
      · exact hWS l h0) (by have := hcO.Hpos; omega) (by omega)
    have : 0 ≤ c.ht W * ∑ l ∈ K, (W l - c.ewsq F (c.nadm F) l) :=
      mul_nonneg (by have := hcO.Hpos; omega) (sum_nonneg fun l _ => by have := hNW l; omega)
    unfold Vt
    nlinarith

end ECall

section CallSec

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n}

/-- The payment of admission `α` of the call at `τ` towards the witness `K`: `h(Y_{α+1}) · Σ_K (W_{α+1} − W_α)`. -/
def payA (F : EvFuel) (s : OSt n) (K : Finset (Fin n)) (τ φ : ℕ) : ℤ :=
  (ectxAt F s τ).ht ((ectxAt F s τ).ewsq F (φ + 1)) *
    ∑ l ∈ K, ((ectxAt F s τ).ewsq F (φ + 1) l - (ectxAt F s τ).ewsq F φ l)

/-- A call that writes ends with `ok W ε` and writes `ε (e_y − W)`. -/
lemma ecallAt_next {τ : ℕ} {M : Mat n} (hC : ECallAt F s τ)
    (hM : stepEv F (etraj F s τ).E (etraj F s τ).h = .next M) :
    ∃ W ε, evCall (ectxAt F s τ) F = .ok W ε ∧
      M = colOp (ectxAt F s τ).y (ε • (ev (ectxAt F s τ).y - W)) := by
  obtain ⟨-, x, hc, -, j, hj, hp⟩ := hC
  obtain ⟨x', y', hc', -, hcase⟩ := estep_cases hM
  have hcy : ectxAt F s τ = ⟨(etraj F s τ).E, (etraj F s τ).h, y'⟩ := by simp only [ectxAt, hc']; rfl
  rw [hcy] at hj hp ⊢
  rcases hcase with ⟨-, W, ε, hW, hMe⟩ | ⟨hclose, -⟩ | ⟨hclose, -⟩
  · exact ⟨W, ε, hW, hMe⟩
  · have := hclose j hj; simp [Ctx.p, Ctx.G] at hp; omega
  · have := hclose j hj; simp [Ctx.p, Ctx.G] at hp; omega

variable (hr : ERunOK U h₀ P F s)
include hr

/-- **A call on `ℓ` while the witness survives**: payments, positivity, start and written column
(`LPB-PROOF.md` Lemma 4.3 steps 1–2 and the in-call part of Lemma 4.4). -/
lemma EventW.call_facts {τ₀ φ₀ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : EventW F s τ₀ φ₀ K v) {τ : ℕ}
    (hτ : τ₀ ≤ τ) (hs : ESurv F s (ectxAt F s τ₀).y K τ₀ τ) (hC : ECallAt F s τ)
    (hy : (ectxAt F s τ).y = (ectxAt F s τ₀).y) :
    (∀ φ₁ φ₂, φ₁ ≤ φ₂ → φ₂ ≤ (ectxAt F s τ).nadm F →
      Vt (ectxAt F s τ) K v ((ectxAt F s τ).ewsq F φ₂) + ∑ φ ∈ Ico φ₁ φ₂, payA F s K τ φ ≤
        Vt (ectxAt F s τ) K v ((ectxAt F s τ).ewsq F φ₁)) ∧
    (∀ φ ≤ (ectxAt F s τ).nadm F, 0 < Vt (ectxAt F s τ) K v ((ectxAt F s τ).ewsq F φ)) ∧
    (∀ φ < (ectxAt F s τ).nadm F, 0 ≤ payA F s K τ φ) ∧
    Vt (ectxAt F s τ) K v ((ectxAt F s τ).ewsq F 0) =
      Vdef U h₀ (ebAt F s τ₀ K v) (col (etraj F s τ).Mt (ectxAt F s τ₀).y) ∧
    (EIsNext F (etraj F s τ) → Vdef U h₀ (ebAt F s τ₀ K v) (col (etraj F s (τ + 1)).Mt (ectxAt F s τ₀).y) ≤
      Vt (ectxAt F s τ) K v ((ectxAt F s τ).ewsq F ((ectxAt F s τ).nadm F))) := by
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  obtain ⟨hKS, hW, hVt, hsc⟩ := hw.at_call hr hτ hs hy
  have hcO := ctxOK_of_frame hr.hU hF hc
  set c := ectxAt F s τ with hcdef
  set N := c.nadm F
  have hbig : ∀ φ ≤ N, 31 * c.H < 32 * c.ht (c.ewsq F φ) := fun φ hφ => ewsq_big hr.hU hF hc hcall hφ
  have hHp := hcO.Hpos
  refine ⟨fun φ₁ φ₂ h12 h2 => etrace_deficit hr.hU hr.hV hF hc hcall hKS hW hw.card hw.ne φ₁ φ₂ h12 h2,
    fun φ hφ => ?_, fun φ hφ => ?_, ?_, fun hN => ?_⟩
  · have h1 := etrace_tall hr.hU hr.hV hF hc hcall hKS hW hw.card hw.ne φ hφ
    have h2 := hbig φ hφ
    show 0 < c.ht (c.ewsq F φ) * (4620 - score c K v (c.ewsq F φ))
    exact mul_pos (by linarith) (by linarith)
  · have h2 := hbig (φ + 1) hφ
    show 0 ≤ c.ht (c.ewsq F (φ + 1)) * ∑ l ∈ K, (c.ewsq F (φ + 1) l - c.ewsq F φ l)
    exact mul_nonneg (by omega) (sum_nonneg fun l _ => by
      have := ewsq_mono hr.hU hF hc hcall (by omega : φ ≤ φ + 1) hφ l; omega)
  · rw [hVt, show c.ewsq F 0 = 0 from rfl, sub_zero, mulVec_ev]
  · obtain ⟨M, hM⟩ := hN
    obtain ⟨W, ε, hW', rfl⟩ := ecallAt_next hC hM
    have hMt : (etraj F s (τ + 1)).Mt = (etraj F s τ).Mt * colOp c.y (ε • (ev c.y - W)) := by
      show (eostep F (etraj F s τ)).Mt = _; unfold eostep; rw [hM]
    have hcol : col (etraj F s (τ + 1)).Mt (ectxAt F s τ₀).y = ε • ((etraj F s τ).Mt *ᵥ (ev (ectxAt F s τ₀).y - W)) := by
      rw [hMt, col_colOp_mul, if_pos hy.symm, mulVec_smul, hy]
    have hq := end_spec hr.hU hr.hV hF hc hcall hW'
    have hz : ε = -1 → IsRealRoot (U + Uᵀ) ((etraj F s τ).Mt *ᵥ (ev c.y - W)) := by
      intro he
      have h1 := (hr.finv (τ + 1)).mv.root (ectxAt F s τ₀).y
      rw [hcol, he, neg_one_smul, ← hy] at h1
      have := h1.neg (isCartanLike_sym hr.hU)
      rwa [neg_neg] at this
    have hend := eend_deficit hr.hU hr.hV hF hc hcall hKS hW hw.card hw.ne hq hz
    rw [hcol]
    have e := Vdef_lin U h₀ (ebAt F s τ₀ K v) ε 0 ((etraj F s τ).Mt *ᵥ (ev (ectxAt F s τ₀).y - W)) 0
    rw [zero_smul, add_zero] at e
    rw [e, ← (hsc W).1, ← (hsc W).2]
    have : (ε * c.ht W + 0 * (h₀ ⬝ᵥ (0 : Vec n))) * (4620 - (ε * score c K v W + 0 * bil (U + Uᵀ) 0 (ebAt F s τ₀ K v))) =
        ε * c.ht W * (4620 - ε * score c K v W) := by ring
    rw [this]; exact hend

end CallSec
section PaySec

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n}
variable (hr : ERunOK U h₀ P F s)
include hr

/-- **Payment** (`LEVICT-PROOF.md` Lemma 5.2, admission form): the admissions of calls on `ℓ` from the moment of the
event on, before the failure of its witness, pay in total less than its deficit `V(Y)`. -/
theorem EventW.payment {τ₀ φ₀ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : EventW F s τ₀ φ₀ K v)
    (𝓡 : Finset (ℕ × ℕ))
    (h𝓡 : ∀ R ∈ 𝓡, ECallAt F s R.1 ∧ R.2 < (ectxAt F s R.1).nadm F ∧ (ectxAt F s R.1).y = (ectxAt F s τ₀).y ∧
      (τ₀ < R.1 ∨ (τ₀ = R.1 ∧ φ₀ ≤ R.2)) ∧ ESurv F s (ectxAt F s τ₀).y K τ₀ R.1) :
    ∑ R ∈ 𝓡, payA F s K R.1 R.2 < Vt (ectxAt F s τ₀) K v ((ectxAt F s τ₀).ewsq F φ₀) := by
  set ℓ := (ectxAt F s τ₀).y with hℓ
  set V₀ := Vt (ectxAt F s τ₀) K v ((ectxAt F s τ₀).ewsq F φ₀) with hV₀
  set b := ebAt F s τ₀ K v
  have hs0 : ESurv F s ℓ K τ₀ τ₀ := fun σ h1 h2 => absurd h2 (by omega)
  have hf0 := hw.call_facts hr le_rfl hs0 hw.call rfl
  have hge : ∀ R ∈ 𝓡, τ₀ ≤ R.1 := fun R hR => by have := (h𝓡 R hR).2.2.2.1; omega
  -- the call `τ₀` (from the end of `R`'s phase)
  have hpart0 : ∀ 𝓢 ⊆ 𝓡, (∀ R ∈ 𝓢, R.1 = τ₀) →
      ∑ R ∈ 𝓢, payA F s K R.1 R.2 +
        Vt (ectxAt F s τ₀) K v ((ectxAt F s τ₀).ewsq F ((ectxAt F s τ₀).nadm F)) ≤ V₀ := by
    intro 𝓢 hsub h1
    have hlt := hw.le
    have h2 := sum_call_le (f := payA F s K) (τ := τ₀) (φs := φ₀) (N := (ectxAt F s τ₀).nadm F)
      (fun R hR => by
        have e := h1 R hR
        obtain ⟨-, h3, -, h4, -⟩ := h𝓡 R (hsub hR)
        refine ⟨e, ?_, h3.trans_eq (by rw [e])⟩
        omega)
      (fun φ hφ => hf0.2.2.1 φ (by simp only [mem_Ico] at hφ; omega))
    have h3 := hf0.1 φ₀ _ hlt le_rfl
    linarith
  -- a later call on `ℓ`
  have hpart : ∀ τ, τ₀ < τ → ESurv F s ℓ K τ₀ τ → ECallAt F s τ → (ectxAt F s τ).y = ℓ → ∀ 𝓢 ⊆ 𝓡,
      (∀ R ∈ 𝓢, R.1 = τ) → ∑ R ∈ 𝓢, payA F s K R.1 R.2 +
        Vt (ectxAt F s τ) K v ((ectxAt F s τ).ewsq F ((ectxAt F s τ).nadm F)) ≤ Vdef U h₀ b (col (etraj F s τ).Mt ℓ) := by
    intro τ hτ hs hC hy 𝓢 hsub h1
    have hf := hw.call_facts hr hτ.le hs hC hy
    have h2 := sum_call_le (f := payA F s K) (τ := τ) (φs := 0) (N := (ectxAt F s τ).nadm F)
      (fun R hR => by
        have e := h1 R hR
        obtain ⟨-, h3, -, -, -⟩ := h𝓡 R (hsub hR)
        exact ⟨e, Nat.zero_le _, h3.trans_eq (by rw [e])⟩)
      (fun φ hφ => hf.2.2.1 φ (by simp only [mem_Ico] at hφ; omega))
    have h3 := hf.1 0 _ (Nat.zero_le _) le_rfl
    rw [hf.2.2.2.1] at h3
    linarith
  -- telescoping over outer time
  have htele : ∀ τ, τ₀ + 1 ≤ τ → EAlive F s τ → ESurv F s ℓ K τ₀ τ →
      ∑ R ∈ 𝓡.filter (fun R => R.1 < τ), payA F s K R.1 R.2 + Vdef U h₀ b (col (etraj F s τ).Mt ℓ) ≤ V₀ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro hal _
      have hN : EIsNext F (etraj F s τ₀) := hal τ₀ (by omega)
      have hend := hf0.2.2.2.2 hN
      have := hpart0 (𝓡.filter (fun R => R.1 < τ₀ + 1)) (filter_subset _ _) (fun R hR => by
        have h1 := mem_filter.1 hR; have h2 := hge R h1.1; omega)
      linarith
    | succ τ hτ ih =>
      intro hal hs
      have ih := ih (ealive_mono hal (by omega)) (hs.mono (by omega))
      have hsplit : ∑ R ∈ 𝓡.filter (fun R => R.1 < τ + 1), payA F s K R.1 R.2 =
          ∑ R ∈ 𝓡.filter (fun R => R.1 < τ), payA F s K R.1 R.2 +
            ∑ R ∈ 𝓡.filter (fun R => R.1 = τ), payA F s K R.1 R.2 := by
        rw [← sum_union]
        · congr 1; ext R; simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨h1, h2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨h1, h⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
        · exact disjoint_filter.2 fun R _ h1 h2 => by omega
      rw [hsplit]
      by_cases hcl : ECallAt F s τ ∧ (ectxAt F s τ).y = ℓ
      · have hf := hw.call_facts hr (by omega) (hs.mono (by omega)) hcl.1 hcl.2
        have h1 := hf.2.2.2.2 (hal τ (by omega))
        have h2 := hpart τ (by omega) (hs.mono (by omega)) hcl.1 hcl.2 (𝓡.filter (fun R => R.1 = τ))
          (filter_subset _ _) (fun R hR => (mem_filter.1 hR).2)
        linarith
      · have hempty : 𝓡.filter (fun R => R.1 = τ) = ∅ := by
          rw [filter_eq_empty_iff]; intro R hR he
          apply hcl; obtain ⟨h1, -, h3, -⟩ := h𝓡 R hR; rw [he] at h1 h3; exact ⟨h1, h3⟩
        rw [hempty, sum_empty, add_zero]
        have := hw.other_step hr (by omega) hs (ealive_mono hal (by omega)) hcl
        linarith
  -- the last call with resets in `𝓡`
  rcases 𝓡.eq_empty_or_nonempty with hne | hne
  · rw [hne, sum_empty]; exact hf0.2.1 φ₀ hw.le
  set τm := (𝓡.image Prod.fst).max' (image_nonempty.2 hne) with hτm
  have hmax : ∀ R ∈ 𝓡, R.1 ≤ τm := fun R hR => le_max' _ _ (mem_image_of_mem _ hR)
  obtain ⟨Rm, hRm, hRm1⟩ : ∃ R ∈ 𝓡, R.1 = τm := by
    obtain ⟨R, hR, e⟩ := mem_image.1 (max'_mem (𝓡.image Prod.fst) (image_nonempty.2 hne)); exact ⟨R, hR, e⟩
  have hsplit : ∑ R ∈ 𝓡, payA F s K R.1 R.2 =
      ∑ R ∈ 𝓡.filter (fun R => R.1 < τm), payA F s K R.1 R.2 +
        ∑ R ∈ 𝓡.filter (fun R => R.1 = τm), payA F s K R.1 R.2 := by
    rw [← sum_union (disjoint_filter.2 fun R _ h1 h2 => by omega)]
    congr 1; ext R; simp only [mem_filter, mem_union]
    constructor
    · intro hR
      rcases lt_or_eq_of_le (hmax R hR) with h | h
      · exact Or.inl ⟨hR, h⟩
      · exact Or.inr ⟨hR, h⟩
    · rintro (h | h) <;> exact h.1
  obtain ⟨hCm, -, hym, -, hsm⟩ := h𝓡 Rm hRm
  rw [hRm1] at hCm hym hsm
  rw [hsplit]
  rcases (show τ₀ = τm ∨ τ₀ < τm by have := hge Rm hRm; omega) with he | hlt
  · have hlow : 𝓡.filter (fun R => R.1 < τm) = ∅ := by
      rw [filter_eq_empty_iff]; intro R hR h; have := hge R hR; omega
    rw [hlow, sum_empty, zero_add]
    have h1 := hpart0 (𝓡.filter (fun R => R.1 = τm)) (filter_subset _ _) (fun R hR => by
      rw [(mem_filter.1 hR).2]; exact he.symm)
    have h2 := hf0.2.1 _ le_rfl
    linarith
  · have h1 := htele τm (by omega) hCm.1 hsm
    have h2 := hpart τm hlt hsm hCm hym (𝓡.filter (fun R => R.1 = τm)) (filter_subset _ _)
      (fun R hR => (mem_filter.1 hR).2)
    have h3 := (hw.call_facts hr hlt.le hsm hCm hym).2.1 _ le_rfl
    have h4 : ∑ R ∈ 𝓡.filter (fun R => R.1 < τm), payA F s K R.1 R.2 ≤
        ∑ R ∈ 𝓡.filter (fun R => R.1 < τm), payA F s K R.1 R.2 := le_rfl
    linarith

end PaySec

end QuiverMutation.SimpleDesc.Evict

import QuiverMutation.SimpleDesc.PhaseLinRun

/-!
# LPB: the deficit along outer time and the payment lemma (`LPB-PROOF.md` Lemmas 4.2–4.4)

For a reset `R = (τ₀, φ₀)` (call on slot `ℓ`) with witness `(K, v)` put `b = Σ_K v_a x_a(τ₀)` and
`V(u) = h(u)·(4620 − (u, b))`. While the witness survives (`Surv`: no write changes a column of `K` or leaves
`h_ℓ < 2h_a`), the deficit of the slot column `D(τ) = V(x_ℓ(τ))` is nonincreasing over writes, and every later
reset of a call on `ℓ` pays its decrement.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGCharge

variable {n : ℕ}

/-- **The kinds of a frame write**: a call (ending with `W`, `ε`), or a close-pair move of pairing 1 or 2. -/
lemma step_cases {F : Fuel} {E : Mat n} {h : Vec n} {M : Mat n} (hs : stepPh F E h = .next M) :
    ∃ x y, choosePair E h = some (x, y) ∧ h x ≠ h y ∧
      (((∃ j, (⟨E, h, y⟩ : Ctx n).inS j ∧ 0 < (⟨E, h, y⟩ : Ctx n).p 0 j) ∧
          ∃ W ε, (⟨E, h, y⟩ : Ctx n).callLoop F F.phases 0 = .ok W ε ∧ M = colOp y (ε • (ev y - W))) ∨
        ((∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0) ∧ symA E x y = 1 ∧ M = colOp y (ev y - ev x)) ∨
        ((∀ j, (⟨E, h, y⟩ : Ctx n).inS j → symA E y j ≤ 0) ∧ symA E x y = 2 ∧
          M = pdivMat x y (h x / (h y - h x)))) := by
  unfold stepPh at hs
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
    · split at hs
      · rename_i W ε hW; simp only [SO.next.injEq] at hs; exact ⟨W, ε, hW, hs.symm⟩
      · simp at hs
      · simp at hs

lemma col_colOp_mul (Mt : Mat n) (y : Fin n) (w : Vec n) (k : Fin n) :
    col (Mt * colOp y w) k = if k = y then Mt *ᵥ w else col Mt k := by
  rw [col_mul, col_colOp]; split_ifs <;> simp [mulVec_ev]

lemma col_pdiv_mul (Mt : Mat n) {x y : Fin n} (hxy : x ≠ y) (j : ℤ) (k : Fin n) :
    col (Mt * pdivMat x y j) k =
      if k = x then (1 + j) • col Mt x - j • col Mt y
      else if k = y then (-(j + 2)) • col Mt x + (j + 1) • col Mt y else col Mt k := by
  rw [col_mul, col_pdiv x y hxy]
  split_ifs <;> simp only [mulVec_sub, mulVec_add, mulVec_smul, mulVec_ev]

lemma bil_lin (S : Mat n) (a b : ℤ) (u w z : Vec n) : bil S (a • u + b • w) z = a * bil S u z + b * bil S w z := by
  rw [bil, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; rfl

lemma dot_lin (h : Vec n) (a b : ℤ) (u w : Vec n) : h ⬝ᵥ (a • u + b • w) = a * (h ⬝ᵥ u) + b * (h ⬝ᵥ w) := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-! ### Survival of a witness -/

section Surv

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n}

/-- The witness `K` of a reset at `τ₀` on slot `ℓ` survives up to `τ`: no write in `[τ₀, τ)` changes a column
of `K` or leaves `h_ℓ < 2 h_a` (`LPB-PROOF.md` Definition 4.1). -/
def Surv (F : Fuel) (s : OSt n) (ℓ : Fin n) (K : Finset (Fin n)) (τ₀ τ : ℕ) : Prop :=
  ∀ σ, τ₀ ≤ σ → σ < τ → ∀ a ∈ K,
    col (traj F s (σ + 1)).Mt a = col (traj F s σ).Mt a ∧ 2 * (traj F s (σ + 1)).h a ≤ (traj F s (σ + 1)).h ℓ

lemma Surv.mono {ℓ : Fin n} {K : Finset (Fin n)} {τ₀ τ τ' : ℕ} (h : Surv F s ℓ K τ₀ τ) (hle : τ' ≤ τ) :
    Surv F s ℓ K τ₀ τ' := fun σ h1 h2 => h σ h1 (by omega)

/-- A reset witness: reset `φ` of the call at `τ`, `K ⊆ A`, `1 ≤ |K| ≤ 10`, a `231`-witness of `S`. -/
structure ResetW (F : Fuel) (s : OSt n) (τ φ : ℕ) (K : Finset (Fin n)) (v : Vec n) : Prop where
  call : CallAt F s τ
  lt : φ < (ctxAt F s τ).nres F
  sub : K ⊆ (ctxAt F s τ).asq F φ
  ne : K.Nonempty
  card : K.card ≤ 10
  wit : Witness (SG (ctxAt F s τ)) K v 231

variable (hr : RunOK U h₀ P F s)
include hr

lemma callAt_data {τ : ℕ} (hC : CallAt F s τ) :
    ∃ x, choosePair (ctxAt F s τ).E (ctxAt F s τ).h = some (x, (ctxAt F s τ).y) ∧
      FInv U h₀ (ctxAt F s τ).E (ctxAt F s τ).h (traj F s τ).Mt ∧
      CallTrace U (traj F s τ).Mt (ctxAt F s τ) F 0 ((ctxAt F s τ).nres F) ((ctxAt F s τ).wsq F)
        ((ctxAt F s τ).asq F) ∧
      ∀ W ε, (ctxAt F s τ).callLoop F F.phases 0 = .ok W ε →
        (ctxAt F s τ).phase F ((ctxAt F s τ).wsq F ((ctxAt F s τ).nres F)) = .stop W ε ∧
          LQ U (traj F s τ).Mt (ctxAt F s τ) ((ctxAt F s τ).wsq F ((ctxAt F s τ).nres F)) W ε := by
  obtain ⟨-, x, hc, -, hcall⟩ := hC
  have hF : FInv U h₀ (ctxAt F s τ).E (ctxAt F s τ).h (traj F s τ).Mt := hr.finv τ
  obtain ⟨ct, -, hok⟩ := call_spec hr.hU hr.hV hF hc hr.corr hr.fu hcall
  exact ⟨x, hc, hF, ct, hok⟩

lemma ResetW.inS {τ φ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : ResetW F s τ φ K v) :
    ∀ a ∈ K, (ctxAt F s τ).inS a := by
  obtain ⟨x, hc, hF, ct, -⟩ := callAt_data hr hw.call
  exact fun a ha => (ct.tr φ hw.lt).1.inS a (hw.sub ha)

/-- **Lemma 4.2 (survival)**: columns of `K` are those of `τ₀`, and `2 h_a ≤ h_ℓ`. -/
lemma ResetW.transfer {τ₀ φ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : ResetW F s τ₀ φ K v) {τ : ℕ}
    (hτ : τ₀ ≤ τ) (hs : Surv F s (ctxAt F s τ₀).y K τ₀ τ) :
    ∀ a ∈ K, col (traj F s τ).Mt a = col (traj F s τ₀).Mt a ∧
      2 * (traj F s τ).h a ≤ (traj F s τ).h (ctxAt F s τ₀).y := by
  induction τ, hτ using Nat.le_induction with
  | base => exact fun a ha => ⟨rfl, hw.inS hr a ha⟩
  | succ τ hτ ih =>
    intro a ha
    obtain ⟨h1, h2⟩ := hs τ hτ (by omega) a ha
    exact ⟨h1.trans (ih (hs.mono (by omega)) a ha).1, h2⟩

end Surv

/-! ### The deficit and its local steps -/

/-- The deficit `V(u) = h(u)·(4620 − (u, b))`. -/
def Vdef (U : Mat n) (h₀ b u : Vec n) : ℤ := (h₀ ⬝ᵥ u) * (4620 - bil (U + Uᵀ) u b)

lemma bil_zK (S : Mat n) (u : Vec n) (K : Finset (Fin n)) (v : Vec n) (σ : Fin n → Vec n) :
    bil S u (Lin28.zK K v σ) = ∑ a ∈ K, v a * bil S u (σ a) := by
  simp only [Lin28.zK, bil, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]

lemma witness_congr {G G' : Mat n} {K : Finset (Fin n)} {v : Vec n} {M : ℤ} (hW : Witness G K v M)
    (h : ∀ i ∈ K, ∀ j ∈ K, G' i j = G i j) : Witness G' K v M :=
  ⟨hW.pos, hW.le, fun j hj => by rw [sum_congr rfl fun i hi => by rw [h i hi j hj]]; exact hW.col j hj⟩

/-- Pair division, target slot: the deficit does not increase. -/
lemma pdiv_y_arith {hX hY PX PY j : ℤ} (hX0 : 0 < hX) (hXY : hX < hY) (hj : j = hX / (hY - hX))
    (hpos : 0 < -(j + 2) * hX + (j + 1) * hY) (hPX : PX ≤ 0) (hPY : PY ≤ 4620) :
    (-(j + 2) * hX + (j + 1) * hY) * (4620 - (-(j + 2) * PX + (j + 1) * PY)) ≤ hY * (4620 - PY) := by
  have ht : 0 < hY - hX := by omega
  have hj0 : 0 ≤ j := by rw [hj]; exact Int.ediv_nonneg hX0.le ht.le
  have hjt : j * (hY - hX) ≤ hX := by rw [hj]; exact Int.ediv_mul_le hX ht.ne'
  set h' := -(j + 2) * hX + (j + 1) * hY with hh'
  have h'0 : 0 < h' := hpos
  have h1 : (j + 1) * h' ≤ hY := by
    have : (j + 1) * h' - hY = (j + 2) * (j * (hY - hX) - hX) := by rw [hh']; ring
    nlinarith
  have h2 : h' * (4620 - (-(j + 2) * PX + (j + 1) * PY)) ≤ h' * (4620 - (j + 1) * PY) :=
    mul_le_mul_of_nonneg_left (by nlinarith) h'0.le
  rcases le_or_gt 0 PY with hP | hP
  · have h3 : h' * (4620 - (j + 1) * PY) ≤ h' * (4620 - PY) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h'0.le
    have h4 : h' * (4620 - PY) ≤ hY * (4620 - PY) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by omega)
    linarith
  · have h3 : h' * (4620 - (j + 1) * PY) ≤ h' * ((j + 1) * (4620 - PY)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h'0.le
    have h4 : h' * ((j + 1) * (4620 - PY)) ≤ hY * (4620 - PY) := by
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℤ) ≤ 4620 - PY by omega)
      linarith
    linarith

section Deficit

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n}

/-- The witness vector `b_R = Σ_K v_a x_a(τ₀)`. -/
def bAt (F : Fuel) (s : OSt n) (τ₀ : ℕ) (K : Finset (Fin n)) (v : Vec n) : Vec n :=
  Lin28.zK K v (col (traj F s τ₀).Mt)

variable (hr : RunOK U h₀ P F s)
include hr

lemma h_colAt (τ : ℕ) (a : Fin n) : h₀ ⬝ᵥ col (traj F s τ).Mt a = (traj F s τ).h a := by
  rw [(hr.finv τ).hh, vecMul_col]

lemma G_colAt (τ : ℕ) (a b : Fin n) :
    symA (traj F s τ).E a b = bil (U + Uᵀ) (col (traj F s τ).Mt a) (col (traj F s τ).Mt b) := by
  rw [← mulVec_ev, ← mulVec_ev, ← (hr.finv τ).pr_eq, pr_ev_left]
  simp [ev, Pi.single_apply]

/-- **Tallness** for a reset witness: a real root at least as tall as the members pairs `< 2310` with `b`. -/
lemma ResetW.tall {τ₀ φ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : ResetW F s τ₀ φ K v) {u : Vec n}
    (hu : IsRealRoot (U + Uᵀ) u) (hhu : ∀ a ∈ K, (traj F s τ₀).h a ≤ h₀ ⬝ᵥ u) :
    bil (U + Uᵀ) u (bAt F s τ₀ K v) < 2310 := by
  obtain ⟨x, hc, hF, -, -⟩ := callAt_data hr hw.call
  exact tall_ghost hr.hU hF hr.hV hc (hw.inS hr) hw.wit hw.card hw.ne hu hhu

/-- **(R4) for a reset witness** with `(y, x) = 2`, `0 < h(x) < h(y)`: `(y, b) ≤ (x, b)`. -/
lemma ResetW.imag {τ₀ φ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : ResetW F s τ₀ φ K v) {X Y : Vec n}
    (hX : IsRealRoot (U + Uᵀ) X) (hY : IsRealRoot (U + Uᵀ) Y) (hX0 : 0 < h₀ ⬝ᵥ X) (hXY : h₀ ⬝ᵥ X < h₀ ⬝ᵥ Y)
    (h2 : bil (U + Uᵀ) Y X = 2) : bil (U + Uᵀ) Y (bAt F s τ₀ K v) ≤ bil (U + Uᵀ) X (bAt F s τ₀ K v) := by
  obtain ⟨x, hc, hF, -, -⟩ := callAt_data hr hw.call
  have hcO := ctxOK_of_frame hr.hU hF hc
  have hKS := hw.inS hr
  set c := ctxAt F s τ₀
  have hG : ∀ a ∈ K, ∀ b ∈ K, SG c a b = bil (U + Uᵀ) (col (traj F s τ₀).Mt a) (col (traj F s τ₀).Mt b) :=
    fun a ha b hb => by rw [← G_bil hF]; simp [SG, gcmOn, hKS a ha, hKS b hb]
  have hoff : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → SG c a b ≤ 0 := fun a ha b hb hab => by
    simp only [SG, gcmOn, mem_filter, mem_univ, true_and, hKS a ha, hKS b hb, and_self, if_true]
    exact hcO.obt a b (hKS a ha) (hKS b hb) hab
  have hne : X ≠ Y := fun e => by rw [e] at hXY; exact lt_irrefl _ hXY
  exact (valid_imag_int hr.hU hr.hV (σ := col (traj F s τ₀).Mt)
    (fun a _ => ⟨hF.mv.root a, by rw [h_col hF]; exact hcO.hpos a⟩) hG hoff hw.wit hw.ne hX hX0 hY
    (by omega) hne (by omega) hXY).2.2 h2

/-- The witness, the inclusion `K ⊆ S` and the score transfer to a later call on `ℓ` while it survives. -/
lemma ResetW.at_call {τ₀ φ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : ResetW F s τ₀ φ K v) {τ : ℕ}
    (hτ : τ₀ ≤ τ) (hs : Surv F s (ctxAt F s τ₀).y K τ₀ τ) (hy : (ctxAt F s τ).y = (ctxAt F s τ₀).y) :
    (∀ a ∈ K, (ctxAt F s τ).inS a) ∧ Witness (SG (ctxAt F s τ)) K v 231 ∧
      (∀ W, Vt (ctxAt F s τ) K v W = Vdef U h₀ (bAt F s τ₀ K v) ((traj F s τ).Mt *ᵥ (ev (ctxAt F s τ₀).y - W))) ∧
      ∀ W, score (ctxAt F s τ) K v W =
          bil (U + Uᵀ) ((traj F s τ).Mt *ᵥ (ev (ctxAt F s τ₀).y - W)) (bAt F s τ₀ K v) ∧
        (ctxAt F s τ).ht W = h₀ ⬝ᵥ ((traj F s τ).Mt *ᵥ (ev (ctxAt F s τ₀).y - W)) := by
  have htr := hw.transfer hr hτ hs
  have hKS : ∀ a ∈ K, (ctxAt F s τ).inS a := fun a ha => by
    unfold Ctx.inS Ctx.H; rw [hy]; exact (htr a ha).2
  have hKS₀ := hw.inS hr
  have hF : FInv U h₀ (ctxAt F s τ).E (ctxAt F s τ).h (traj F s τ).Mt := hr.finv τ
  have hF₀ : FInv U h₀ (ctxAt F s τ₀).E (ctxAt F s τ₀).h (traj F s τ₀).Mt := hr.finv τ₀
  have hb : Lin28.zK K v (col (traj F s τ).Mt) = bAt F s τ₀ K v := by
    unfold bAt Lin28.zK; exact sum_congr rfl fun a ha => by rw [(htr a ha).1]
  refine ⟨hKS, witness_congr hw.wit fun a ha b hb => ?_, fun W => ?_, fun W => ?_⟩
  · simp only [SG, gcmOn, mem_filter, mem_univ, true_and, hKS a ha, hKS b hb, hKS₀ a ha, hKS₀ b hb,
      and_self, if_true]
    rw [G_bil hF, G_bil hF₀, (htr a ha).1, (htr b hb).1]
  · unfold Vt Vdef
    rw [score_eq hr.hU hF, hb, ht_eq hr.hU hF, ← hy]
  · rw [score_eq hr.hU hF, hb, ht_eq hr.hU hF, ← hy]; exact ⟨rfl, rfl⟩

end Deficit

lemma Vdef_lin (U : Mat n) (h₀ b : Vec n) (α β : ℤ) (X Y : Vec n) :
    Vdef U h₀ b (α • X + β • Y) =
      (α * (h₀ ⬝ᵥ X) + β * (h₀ ⬝ᵥ Y)) * (4620 - (α * bil (U + Uᵀ) X b + β * bil (U + Uᵀ) Y b)) := by
  unfold Vdef; rw [dot_lin, bil_lin]

section Other

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n}
variable (hr : RunOK U h₀ P F s)
include hr

/-- **Lemma 4.3, steps 3–5**: a write at `σ` that is not a call on `ℓ` does not increase the deficit of the slot
column `x_ℓ` while the witness survives. -/
lemma ResetW.other_step {τ₀ φ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : ResetW F s τ₀ φ K v) {σ : ℕ}
    (hσ : τ₀ ≤ σ) (hs : Surv F s (ctxAt F s τ₀).y K τ₀ (σ + 1)) (hal : Alive F s σ)
    (hnc : ¬ (CallAt F s σ ∧ (ctxAt F s σ).y = (ctxAt F s τ₀).y)) :
    Vdef U h₀ (bAt F s τ₀ K v) (col (traj F s (σ + 1)).Mt (ctxAt F s τ₀).y) ≤
      Vdef U h₀ (bAt F s τ₀ K v) (col (traj F s σ).Mt (ctxAt F s τ₀).y) := by
  set ℓ := (ctxAt F s τ₀).y with hℓ
  set b := bAt F s τ₀ K v with hb
  by_cases hN : IsNext F (traj F s σ)
  swap
  · rw [show traj F s (σ + 1) = traj F s σ from ostep_of_not hN]
  obtain ⟨M, hM⟩ := hN
  have hMt : (traj F s (σ + 1)).Mt = (traj F s σ).Mt * M := by
    show (ostep F (traj F s σ)).Mt = _; simp [ostep, hM]
  obtain ⟨x, y, hc, hne, hcase⟩ := step_cases hM
  have hcy : ctxAt F s σ = ⟨(traj F s σ).E, (traj F s σ).h, y⟩ := by simp only [ctxAt, hc]; rfl
  have hxy := choosePair_ne hc
  have hlt : (traj F s σ).h x < (traj F s σ).h y := by
    rcases (choosePair_spec hc).2.1 with h1 | h1
    · exact h1
    · exact absurd h1.1 hne
  have hxyp := (choosePair_spec hc).1
  have htr := hw.transfer hr hσ (hs.mono (by omega))
  set Mt := (traj F s σ).Mt with hMtdef
  have hroot : ∀ k, IsRealRoot (U + Uᵀ) (col Mt k) := (hr.finv σ).mv.root
  have hpos := (hr.finv σ).pos
  have hpos1 := (hr.finv (σ + 1)).pos
  have hh := h_colAt hr σ
  have hh1 := h_colAt hr (σ + 1)
  have hsym : ∀ a c, symA (traj F s σ).E a c = symA (traj F s σ).E c a := fun a c => by simp [symA, add_comm]
  -- tallness of `x_ℓ(σ)`
  have hheq : ∀ a ∈ K, (traj F s τ₀).h a = (traj F s σ).h a := fun a ha => by
    rw [← h_colAt hr τ₀, ← h_colAt hr σ, (htr a ha).1]
  have htall : bil (U + Uᵀ) (col Mt ℓ) b < 2310 := hw.tall hr (hroot ℓ) fun a ha => by
    rw [hh, hheq a ha]
    have h1 := (htr a ha).2; have h2 := hpos a; linarith
  -- the partner `x` pairs `≤ 0` with `b` when `ℓ = y` at a close-pair move
  have hPX : (∀ j, (⟨(traj F s σ).E, (traj F s σ).h, y⟩ : Ctx n).inS j → symA (traj F s σ).E y j ≤ 0) →
      ℓ = y → bil (U + Uᵀ) (col Mt x) b ≤ 0 := by
    intro hclose hy
    rw [hb, bAt, bil_zK]
    refine sum_nonpos fun a ha => ?_
    have hv := hw.wit.pos a ha
    rw [← (htr a ha).1, ← G_colAt hr σ]
    have h2a := (htr a ha).2
    rw [← hy] at hlt
    have hxS : ¬ 2 * (traj F s σ).h x ≤ (traj F s σ).h y := fun h2 => by
      have h3 := hclose x h2; have h4 := hsym y x; linarith
    have hxa : x ≠ a := fun e => by
      apply hxS; rw [e, ← hy]; exact h2a
    have hay : (traj F s σ).h a < (traj F s σ).h y := by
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
    set j := (traj F s σ).h x / ((traj F s σ).h y - (traj F s σ).h x) with hj
    have hj0 : 0 ≤ j := Int.ediv_nonneg (hpos x).le (by omega)
    by_cases hx : ℓ = x
    · have e : col (Mt * pdivMat x y j) ℓ = (1 + j) • col Mt x + (-j) • col Mt y := by
        rw [col_pdiv_mul Mt hxy, if_pos hx, neg_smul, sub_eq_add_neg]
      have hI : bil (U + Uᵀ) (col Mt y) b ≤ bil (U + Uᵀ) (col Mt x) b :=
        hw.imag hr (hroot x) (hroot y) (by rw [hh]; exact hpos x) (by rw [hh, hh]; exact hlt)
          (by rw [← G_colAt hr σ, hsym]; exact h2)
      have hp1 := hpos1 ℓ
      rw [← hh1, hMt, e, dot_lin] at hp1
      rw [hMt, e, Vdef_lin, Vdef, hx]
      rw [hh, hh] at hp1 ⊢
      rw [hx] at htall
      have hjt : j * ((traj F s σ).h y - (traj F s σ).h x) ≤ (traj F s σ).h x := by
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

section CallSec

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n}

/-- The payment of reset `φ` of the call at `τ` towards the witness `K`: `h(Y_{φ+1}) · Σ_K (W_{φ+1} − W_φ)`. -/
def payAt (F : Fuel) (s : OSt n) (K : Finset (Fin n)) (τ φ : ℕ) : ℤ :=
  (ctxAt F s τ).ht ((ctxAt F s τ).wsq F (φ + 1)) *
    ∑ l ∈ K, ((ctxAt F s τ).wsq F (φ + 1) l - (ctxAt F s τ).wsq F φ l)

/-- A call that writes ends with `ok W ε` and writes `ε (e_y − W)`. -/
lemma callAt_next {τ : ℕ} {M : Mat n} (hC : CallAt F s τ)
    (hM : stepPh F (traj F s τ).E (traj F s τ).h = .next M) :
    ∃ W ε, (ctxAt F s τ).callLoop F F.phases 0 = .ok W ε ∧
      M = colOp (ctxAt F s τ).y (ε • (ev (ctxAt F s τ).y - W)) := by
  obtain ⟨-, x, hc, -, j, hj, hp⟩ := hC
  obtain ⟨x', y', hc', -, hcase⟩ := step_cases hM
  have hcy : ctxAt F s τ = ⟨(traj F s τ).E, (traj F s τ).h, y'⟩ := by simp only [ctxAt, hc']; rfl
  rw [hcy] at hj hp ⊢
  rcases hcase with ⟨-, W, ε, hW, hMe⟩ | ⟨hclose, -⟩ | ⟨hclose, -⟩
  · exact ⟨W, ε, hW, hMe⟩
  · have := hclose j hj; simp [Ctx.p, Ctx.G] at hp; omega
  · have := hclose j hj; simp [Ctx.p, Ctx.G] at hp; omega

variable (hr : RunOK U h₀ P F s)
include hr

/-- **A call on `ℓ` while the witness survives**: payments, positivity, start and written column
(`LPB-PROOF.md` Lemma 4.3 steps 1–2 and the in-call part of Lemma 4.4). -/
lemma ResetW.call_facts {τ₀ φ₀ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : ResetW F s τ₀ φ₀ K v) {τ : ℕ}
    (hτ : τ₀ ≤ τ) (hs : Surv F s (ctxAt F s τ₀).y K τ₀ τ) (hC : CallAt F s τ)
    (hy : (ctxAt F s τ).y = (ctxAt F s τ₀).y) :
    (∀ φ₁ φ₂, φ₁ ≤ φ₂ → φ₂ ≤ (ctxAt F s τ).nres F →
      Vt (ctxAt F s τ) K v ((ctxAt F s τ).wsq F φ₂) + ∑ φ ∈ Ico φ₁ φ₂, payAt F s K τ φ ≤
        Vt (ctxAt F s τ) K v ((ctxAt F s τ).wsq F φ₁)) ∧
    (∀ φ ≤ (ctxAt F s τ).nres F, 0 < Vt (ctxAt F s τ) K v ((ctxAt F s τ).wsq F φ)) ∧
    (∀ φ < (ctxAt F s τ).nres F, 0 ≤ payAt F s K τ φ) ∧
    Vt (ctxAt F s τ) K v ((ctxAt F s τ).wsq F 0) =
      Vdef U h₀ (bAt F s τ₀ K v) (col (traj F s τ).Mt (ctxAt F s τ₀).y) ∧
    (IsNext F (traj F s τ) → Vdef U h₀ (bAt F s τ₀ K v) (col (traj F s (τ + 1)).Mt (ctxAt F s τ₀).y) ≤
      Vt (ctxAt F s τ) K v ((ctxAt F s τ).wsq F ((ctxAt F s τ).nres F))) := by
  obtain ⟨x, hc, hF, ct, hok⟩ := callAt_data hr hC
  obtain ⟨hKS, hW, hVt, hsc⟩ := hw.at_call hr hτ hs hy
  have hcO := ctxOK_of_frame hr.hU hF hc
  set c := ctxAt F s τ with hcdef
  set N := c.nres F
  have hbig := trace_big hcO ct
  have hHp := hcO.Hpos
  refine ⟨fun φ₁ φ₂ h12 h2 => trace_deficit hr.hU hr.hV hF hc ct hKS hW hw.card hw.ne φ₁ φ₂ h12 h2,
    fun φ hφ => ?_, fun φ hφ => ?_, ?_, fun hN => ?_⟩
  · have h1 := trace_tall hr.hU hr.hV hF hc ct hKS hW hw.card hw.ne φ hφ
    have h2 := hbig φ hφ
    show 0 < c.ht (c.wsq F φ) * (4620 - score c K v (c.wsq F φ))
    exact mul_pos (by linarith) (by linarith)
  · have h2 := hbig (φ + 1) hφ
    show 0 ≤ c.ht (c.wsq F (φ + 1)) * ∑ l ∈ K, (c.wsq F (φ + 1) l - c.wsq F φ l)
    exact mul_nonneg (by omega) (sum_nonneg fun l _ => by have := (ct.tr φ hφ).1.mono l; omega)
  · rw [hVt, show c.wsq F 0 = 0 from rfl, sub_zero, mulVec_ev]
  · obtain ⟨M, hM⟩ := hN
    obtain ⟨W, ε, hW', rfl⟩ := callAt_next hC hM
    have hMt : (traj F s (τ + 1)).Mt = (traj F s τ).Mt * colOp c.y (ε • (ev c.y - W)) := by
      show (ostep F (traj F s τ)).Mt = _; unfold ostep; rw [hM]
    have hcol : col (traj F s (τ + 1)).Mt (ctxAt F s τ₀).y = ε • ((traj F s τ).Mt *ᵥ (ev (ctxAt F s τ₀).y - W)) := by
      rw [hMt, col_colOp_mul, if_pos hy.symm, mulVec_smul, hy]
    have hq := (hok W ε hW').2
    have hz : ε = -1 → IsRealRoot (U + Uᵀ) ((traj F s τ).Mt *ᵥ (ev c.y - W)) := by
      intro he
      have h1 := (hr.finv (τ + 1)).mv.root (ctxAt F s τ₀).y
      rw [hcol, he, neg_one_smul, ← hy] at h1
      have := h1.neg (isCartanLike_sym hr.hU)
      rwa [neg_neg] at this
    have hend := end_deficit hr.hU hr.hV hF hc ct hKS hW hw.card hw.ne hq hz
    rw [hcol]
    have e := Vdef_lin U h₀ (bAt F s τ₀ K v) ε 0 ((traj F s τ).Mt *ᵥ (ev (ctxAt F s τ₀).y - W)) 0
    rw [zero_smul, add_zero] at e
    rw [e, ← (hsc W).1, ← (hsc W).2]
    have : (ε * c.ht W + 0 * (h₀ ⬝ᵥ (0 : Vec n))) * (4620 - (ε * score c K v W + 0 * bil (U + Uᵀ) 0 (bAt F s τ₀ K v))) =
        ε * c.ht W * (4620 - ε * score c K v W) := by ring
    rw [this]; exact hend

end CallSec

lemma sum_call_le {f : ℕ → ℕ → ℤ} {𝓢 : Finset (ℕ × ℕ)} {τ φs N : ℕ}
    (h𝓢 : ∀ R ∈ 𝓢, R.1 = τ ∧ φs ≤ R.2 ∧ R.2 < N) (hf : ∀ φ ∈ Ico φs N, 0 ≤ f τ φ) :
    ∑ R ∈ 𝓢, f R.1 R.2 ≤ ∑ φ ∈ Ico φs N, f τ φ := by
  have hinj : Set.InjOn Prod.snd (𝓢 : Set (ℕ × ℕ)) := fun R hR R' hR' e =>
    Prod.ext ((h𝓢 R hR).1.trans (h𝓢 R' hR').1.symm) e
  calc ∑ R ∈ 𝓢, f R.1 R.2 = ∑ R ∈ 𝓢, f τ R.2 := sum_congr rfl fun R hR => by rw [(h𝓢 R hR).1]
    _ = ∑ φ ∈ 𝓢.image Prod.snd, f τ φ := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun φ hφ => by
        obtain ⟨R, hR, rfl⟩ := mem_image.1 hφ
        have := h𝓢 R hR; simp only [mem_Ico]; omega) (fun φ hφ _ => hf φ hφ)

section PaySec

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n}
variable (hr : RunOK U h₀ P F s)
include hr

/-- **Lemma 4.4 (payment)**: later resets of calls on `ℓ` before the failure of the witness `K` of `R` pay in
total less than the deficit `V_R(Y_R)` of `R`. -/
theorem ResetW.payment {τ₀ φ₀ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : ResetW F s τ₀ φ₀ K v)
    (𝓡 : Finset (ℕ × ℕ))
    (h𝓡 : ∀ R ∈ 𝓡, CallAt F s R.1 ∧ R.2 < (ctxAt F s R.1).nres F ∧ (ctxAt F s R.1).y = (ctxAt F s τ₀).y ∧
      (τ₀ < R.1 ∨ (τ₀ = R.1 ∧ φ₀ < R.2)) ∧ Surv F s (ctxAt F s τ₀).y K τ₀ R.1) :
    ∑ R ∈ 𝓡, payAt F s K R.1 R.2 < Vt (ctxAt F s τ₀) K v ((ctxAt F s τ₀).wsq F (φ₀ + 1)) := by
  set ℓ := (ctxAt F s τ₀).y with hℓ
  set V₀ := Vt (ctxAt F s τ₀) K v ((ctxAt F s τ₀).wsq F (φ₀ + 1)) with hV₀
  set b := bAt F s τ₀ K v
  have hs0 : Surv F s ℓ K τ₀ τ₀ := fun σ h1 h2 => absurd h2 (by omega)
  have hf0 := hw.call_facts hr le_rfl hs0 hw.call rfl
  have hge : ∀ R ∈ 𝓡, τ₀ ≤ R.1 := fun R hR => by have := (h𝓡 R hR).2.2.2.1; omega
  -- the call `τ₀` (from the end of `R`'s phase)
  have hpart0 : ∀ 𝓢 ⊆ 𝓡, (∀ R ∈ 𝓢, R.1 = τ₀) →
      ∑ R ∈ 𝓢, payAt F s K R.1 R.2 +
        Vt (ctxAt F s τ₀) K v ((ctxAt F s τ₀).wsq F ((ctxAt F s τ₀).nres F)) ≤ V₀ := by
    intro 𝓢 hsub h1
    have hlt := hw.lt
    have h2 := sum_call_le (f := payAt F s K) (τ := τ₀) (φs := φ₀ + 1) (N := (ctxAt F s τ₀).nres F)
      (fun R hR => by
        have e := h1 R hR
        obtain ⟨-, h3, -, h4, -⟩ := h𝓡 R (hsub hR)
        refine ⟨e, ?_, h3.trans_eq (by rw [e])⟩
        omega)
      (fun φ hφ => hf0.2.2.1 φ (by simp only [mem_Ico] at hφ; omega))
    have h3 := hf0.1 (φ₀ + 1) _ (by omega) le_rfl
    linarith
  -- a later call on `ℓ`
  have hpart : ∀ τ, τ₀ < τ → Surv F s ℓ K τ₀ τ → CallAt F s τ → (ctxAt F s τ).y = ℓ → ∀ 𝓢 ⊆ 𝓡,
      (∀ R ∈ 𝓢, R.1 = τ) → ∑ R ∈ 𝓢, payAt F s K R.1 R.2 +
        Vt (ctxAt F s τ) K v ((ctxAt F s τ).wsq F ((ctxAt F s τ).nres F)) ≤ Vdef U h₀ b (col (traj F s τ).Mt ℓ) := by
    intro τ hτ hs hC hy 𝓢 hsub h1
    have hf := hw.call_facts hr hτ.le hs hC hy
    have h2 := sum_call_le (f := payAt F s K) (τ := τ) (φs := 0) (N := (ctxAt F s τ).nres F)
      (fun R hR => by
        have e := h1 R hR
        obtain ⟨-, h3, -, -, -⟩ := h𝓡 R (hsub hR)
        exact ⟨e, Nat.zero_le _, h3.trans_eq (by rw [e])⟩)
      (fun φ hφ => hf.2.2.1 φ (by simp only [mem_Ico] at hφ; omega))
    have h3 := hf.1 0 _ (Nat.zero_le _) le_rfl
    rw [hf.2.2.2.1] at h3
    linarith
  -- telescoping over outer time
  have htele : ∀ τ, τ₀ + 1 ≤ τ → Alive F s τ → Surv F s ℓ K τ₀ τ →
      ∑ R ∈ 𝓡.filter (fun R => R.1 < τ), payAt F s K R.1 R.2 + Vdef U h₀ b (col (traj F s τ).Mt ℓ) ≤ V₀ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base =>
      intro hal _
      have hN : IsNext F (traj F s τ₀) := hal τ₀ (by omega)
      have hend := hf0.2.2.2.2 hN
      have := hpart0 (𝓡.filter (fun R => R.1 < τ₀ + 1)) (filter_subset _ _) (fun R hR => by
        have h1 := mem_filter.1 hR; have h2 := hge R h1.1; omega)
      linarith
    | succ τ hτ ih =>
      intro hal hs
      have ih := ih (alive_mono hal (by omega)) (hs.mono (by omega))
      have hsplit : ∑ R ∈ 𝓡.filter (fun R => R.1 < τ + 1), payAt F s K R.1 R.2 =
          ∑ R ∈ 𝓡.filter (fun R => R.1 < τ), payAt F s K R.1 R.2 +
            ∑ R ∈ 𝓡.filter (fun R => R.1 = τ), payAt F s K R.1 R.2 := by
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
      by_cases hcl : CallAt F s τ ∧ (ctxAt F s τ).y = ℓ
      · have hf := hw.call_facts hr (by omega) (hs.mono (by omega)) hcl.1 hcl.2
        have h1 := hf.2.2.2.2 (hal τ (by omega))
        have h2 := hpart τ (by omega) (hs.mono (by omega)) hcl.1 hcl.2 (𝓡.filter (fun R => R.1 = τ))
          (filter_subset _ _) (fun R hR => (mem_filter.1 hR).2)
        linarith
      · have hempty : 𝓡.filter (fun R => R.1 = τ) = ∅ := by
          rw [filter_eq_empty_iff]; intro R hR he
          apply hcl; obtain ⟨h1, -, h3, -⟩ := h𝓡 R hR; rw [he] at h1 h3; exact ⟨h1, h3⟩
        rw [hempty, sum_empty, add_zero]
        have := hw.other_step hr (by omega) hs (alive_mono hal (by omega)) hcl
        linarith
  -- the last call with resets in `𝓡`
  rcases 𝓡.eq_empty_or_nonempty with hne | hne
  · rw [hne, sum_empty]; exact hf0.2.1 (φ₀ + 1) (by have := hw.lt; omega)
  set τm := (𝓡.image Prod.fst).max' (image_nonempty.2 hne) with hτm
  have hmax : ∀ R ∈ 𝓡, R.1 ≤ τm := fun R hR => le_max' _ _ (mem_image_of_mem _ hR)
  obtain ⟨Rm, hRm, hRm1⟩ : ∃ R ∈ 𝓡, R.1 = τm := by
    obtain ⟨R, hR, e⟩ := mem_image.1 (max'_mem (𝓡.image Prod.fst) (image_nonempty.2 hne)); exact ⟨R, hR, e⟩
  have hsplit : ∑ R ∈ 𝓡, payAt F s K R.1 R.2 =
      ∑ R ∈ 𝓡.filter (fun R => R.1 < τm), payAt F s K R.1 R.2 +
        ∑ R ∈ 𝓡.filter (fun R => R.1 = τm), payAt F s K R.1 R.2 := by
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
    have h4 : ∑ R ∈ 𝓡.filter (fun R => R.1 < τm), payAt F s K R.1 R.2 ≤
        ∑ R ∈ 𝓡.filter (fun R => R.1 < τm), payAt F s K R.1 R.2 := le_rfl
    linarith

end PaySec

section Label

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n}

/-- The amount `u = h(Y_{φ+1}) · T_j` of reset `φ` of the call at `τ` for the label `j`. -/
def amt (F : Fuel) (s : OSt n) (τ φ : ℕ) (j : Fin n) : ℤ :=
  (ctxAt F s τ).ht ((ctxAt F s τ).wsq F (φ + 1)) * ((ctxAt F s τ).wsq F (φ + 1) j - (ctxAt F s τ).wsq F φ j)

variable (hr : RunOK U h₀ P F s)
include hr

/-- The phase increments of a reset are nonnegative, and its target is tall (`32 h(Y) > 31 H`). -/
lemma reset_basic {τ φ : ℕ} (hC : CallAt F s τ) (hφ : φ < (ctxAt F s τ).nres F) :
    (∀ l, (ctxAt F s τ).wsq F φ l ≤ (ctxAt F s τ).wsq F (φ + 1) l) ∧
      31 * (ctxAt F s τ).H < 32 * (ctxAt F s τ).ht ((ctxAt F s τ).wsq F (φ + 1)) ∧ 0 < (ctxAt F s τ).H := by
  obtain ⟨x, hc, hF, ct, -⟩ := callAt_data hr hC
  have hcO := ctxOK_of_frame hr.hU hF hc
  exact ⟨(ct.tr φ hφ).1.mono, (ct.tr φ hφ).1.big, hcO.Hpos⟩

/-- **Lemma 3.1 + Lemma 4.4 with labels**: later resets on `ℓ` with label `j ∈ K` in the survival range of `R`
have total amount `< 9240 u_R` (`j` maximizes `T^R` on `K`). -/
theorem ResetW.payment_label {τ₀ φ₀ : ℕ} {K : Finset (Fin n)} {v : Vec n} (hw : ResetW F s τ₀ φ₀ K v)
    {j : Fin n} (hj : j ∈ K) (hmax : ∀ a ∈ K, (ctxAt F s τ₀).wsq F (φ₀ + 1) a - (ctxAt F s τ₀).wsq F φ₀ a ≤
      (ctxAt F s τ₀).wsq F (φ₀ + 1) j - (ctxAt F s τ₀).wsq F φ₀ j)
    (𝓡 : Finset (ℕ × ℕ))
    (h𝓡 : ∀ R ∈ 𝓡, CallAt F s R.1 ∧ R.2 < (ctxAt F s R.1).nres F ∧ (ctxAt F s R.1).y = (ctxAt F s τ₀).y ∧
      (τ₀ < R.1 ∨ (τ₀ = R.1 ∧ φ₀ < R.2)) ∧ Surv F s (ctxAt F s τ₀).y K τ₀ R.1) :
    ∑ R ∈ 𝓡, amt F s R.1 R.2 j < 9240 * amt F s τ₀ φ₀ j := by
  have hpay := hw.payment hr 𝓡 h𝓡
  have hle : ∑ R ∈ 𝓡, amt F s R.1 R.2 j ≤ ∑ R ∈ 𝓡, payAt F s K R.1 R.2 := sum_le_sum fun R hR => by
    obtain ⟨hC, hφ, -⟩ := h𝓡 R hR
    obtain ⟨hmono, hbig, hH⟩ := reset_basic hr hC hφ
    unfold amt payAt
    refine mul_le_mul_of_nonneg_left ?_ (by omega)
    exact single_le_sum (f := fun l => (ctxAt F s R.1).wsq F (R.2 + 1) l - (ctxAt F s R.1).wsq F R.2 l)
      (fun l _ => by have := hmono l; simp only; omega) hj
  obtain ⟨x, hc, hF, ct, -⟩ := callAt_data hr hw.call
  have hrd := reset_deficit hr.hU hF hr.hV hc (ct.tr φ₀ hw.lt) (ct.legal (φ₀ + 1) hw.lt) hw.sub hw.wit
    hw.card hw.ne hj hmax
  obtain ⟨-, hbig, hH⟩ := reset_basic hr hw.call hw.lt
  have hV : Vt (ctxAt F s τ₀) K v ((ctxAt F s τ₀).wsq F (φ₀ + 1)) ≤ 9240 * amt F s τ₀ φ₀ j := by
    unfold Vt amt
    have := mul_le_mul_of_nonneg_left hrd.2 (show (0 : ℤ) ≤ (ctxAt F s τ₀).ht ((ctxAt F s τ₀).wsq F (φ₀ + 1)) by
      omega)
    linarith
  linarith

end Label

end QuiverMutation.SimpleDesc.Phase

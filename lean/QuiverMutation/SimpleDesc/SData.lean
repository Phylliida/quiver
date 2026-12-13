import QuiverMutation.SimpleDesc.Path
import QuiverMutation.SimpleDesc.Mono

/-!
# SDESC: the fixed-column form of a stretch (§5) and the interval estimates (§7)

An abstract stretch (`SD`, facts `SF`): a fixed block `S` with Gram matrix `G` (a symmetric GCM) and heights `w`;
the pairings `p ρ` of the target with the fixed columns and its height `H ρ` evolve by `p' = p − G t`,
`H' = H − w·t` with `t = a (e_i + k δ)` (`SDESC-PROOF.md` (S1)–(S4)). Proved here:

* `SD.qmono` (**(E0)**): `p + G T'` is nondecreasing on any `J ⊆ S` (`T'` = the pivot part inside `J`);
* `SD.lemma72` (**Lemma 7.2**): `F + 2P ≤ 2 qᵀT`;
* `SD.loss_ge`: the target loses at least `wᵀT`;
* `SD.shift_quad`: `3R² ≤ 16 a (R − a)` at shifts.
-/

namespace QuiverMutation.SimpleDesc

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Data of a stretch in fixed-column form. -/
structure SD (ι : Type*) where
  S : Finset ι
  G : Matrix ι ι ℤ
  w : ι → ℤ
  K : ℤ
  p : ℕ → ι → ℤ
  H : ℕ → ℤ
  piv : ℕ → ι
  δ : ℕ → ι → ℤ
  k : ℕ → ℤ
  a : ℕ → ℤ

namespace SD

variable (D : SD ι)

/-- The pairing `R` of the chosen pair. -/
def R (ρ : ℕ) : ℤ := D.p ρ (D.piv ρ)

/-- Eligible labels. -/
def V (ρ : ℕ) : Finset ι := D.S.filter fun j => 2 * D.w j ≤ D.H ρ ∧ -D.K * D.R ρ ≤ D.p ρ j

/-- The component of the pivot in the eligible labels. -/
noncomputable def C (ρ : ℕ) : Finset ι := comp D.G (D.V ρ) (D.piv ρ)

/-- The subtracted vector `t = a (e_i + k δ)`. -/
def t (ρ : ℕ) : ι → ℤ := D.a ρ • (Pi.single (D.piv ρ) 1 + D.k ρ • D.δ ρ)

/-- `h(δ)`. -/
def gδ (ρ : ℕ) : ℤ := ∑ c, D.δ ρ c * D.w c

/-- `L = −(e_y, δ)`. -/
def L (ρ : ℕ) : ℤ := -∑ c, D.p ρ c * D.δ ρ c

/-- The pivot part of the steps in `[s₀, s)` with pivot in `J`. -/
def Tv (J : Finset ι) (s₀ s : ℕ) : ι → ℤ := fun c =>
  ∑ τ ∈ Ico s₀ s, if D.piv τ ∈ J ∧ D.piv τ = c then D.a τ else 0

/-- `P = Σ a (R − a)` over the steps in `[s₀, s)` with pivot in `J`. -/
def Pv (J : Finset ι) (s₀ s : ℕ) : ℤ := ∑ τ ∈ Ico s₀ s, if D.piv τ ∈ J then D.a τ * (D.R τ - D.a τ) else 0

end SD

/-- The facts of a stretch of length `ℓ` (`μ` bounds the entries of null vectors). -/
structure SF (D : SD ι) (μ : ℤ) (ℓ : ℕ) : Prop where
  gcm : GCM D.G
  wpos : ∀ c ∈ D.S, 1 ≤ D.w c
  piv_mem : ∀ ρ < ℓ, D.piv ρ ∈ D.S
  Rpos : ∀ ρ < ℓ, 0 < D.R ρ
  Rmax : ∀ ρ < ℓ, ∀ c ∈ D.S, D.p ρ c ≤ D.R ρ
  k0 : ∀ ρ < ℓ, 0 ≤ D.k ρ
  ord : ∀ ρ < ℓ, D.k ρ = 0 → D.a ρ = D.R ρ
  aR : ∀ ρ < ℓ, D.R ρ ≤ 2 * D.a ρ
  shift : ∀ ρ < ℓ, 1 ≤ D.k ρ → D.a ρ = D.R ρ - D.k ρ * D.L ρ ∧ 0 < D.L ρ ∧
    D.R ρ < 2 * (D.k ρ + 1) * D.L ρ ∧ (∀ c, 0 ≤ D.δ ρ c) ∧ (∀ c, D.δ ρ c ≠ 0 → c ∈ D.C ρ) ∧
    1 ≤ D.δ ρ (D.piv ρ) ∧ ∀ c ∈ D.S, gv D.G (D.δ ρ) c ≤ 0
  small : ∀ ρ < ℓ, 4 * (D.a ρ * (D.w (D.piv ρ) + D.k ρ * D.gδ ρ)) < D.H ρ
  pstep : ∀ ρ < ℓ, ∀ c ∈ D.S, D.p (ρ + 1) c = D.p ρ c - gv D.G (D.t ρ) c
  Hstep : ∀ ρ < ℓ, D.H (ρ + 1) = D.H ρ - ∑ c, D.t ρ c * D.w c
  Hpos : ∀ ρ ≤ ℓ, 1 ≤ D.H ρ
  Hbin : ∀ ρ ≤ ℓ, bin (D.H ρ) = bin (D.H 0)
  srch : ∀ ρ < ℓ, ∀ d, D.piv ρ ∈ D.V ρ → AffB D.G (D.C ρ) d →
    (2 * (D.w (D.piv ρ) + ∑ c, d c * D.w c) ≤ D.H ρ →
      (-∑ c, D.p ρ c * d c ≤ 0 ∨ 2 * (-∑ c, D.p ρ c * d c) ≤ D.R ρ) → 1 ≤ D.k ρ) ∧
    (1 ≤ D.k ρ → D.δ ρ = d)
  affb : ∀ J d, AffB D.G J d → J ⊆ D.S → J.Nonempty → ∑ c, d c ≤ D.K ∧ ∀ c, d c ≤ μ

/-! ### Linear algebra of `gv` -/

section Gv
variable {G : Matrix ι ι ℤ}

lemma gv_add (x y : ι → ℤ) (c : ι) : gv G (x + y) c = gv G x c + gv G y c := by
  simp [gv, mul_add, Finset.sum_add_distrib]

lemma gv_smul (m : ℤ) (x : ι → ℤ) (c : ι) : gv G (m • x) c = m * gv G x c := by
  simp only [gv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma gv_single (j c : ι) : gv G (Pi.single j 1) c = G c j := by
  simp [gv, Pi.single_apply]

end Gv

namespace SF

variable {D : SD ι} {μ : ℤ} {ℓ : ℕ} (hF : SF D μ ℓ)
include hF

lemma a_pos {ρ : ℕ} (hρ : ρ < ℓ) : 1 ≤ D.a ρ := by
  have := hF.aR ρ hρ; have := hF.Rpos ρ hρ; omega

lemma δ_supp {ρ : ℕ} (hρ : ρ < ℓ) (hk : 1 ≤ D.k ρ) {c : ι} (hc : D.δ ρ c ≠ 0) : c ∈ D.S := by
  have := (hF.shift ρ hρ hk).2.2.2.2.1 c hc
  exact (mem_filter.1 (comp_subset _ _ _ this)).1

omit hF in
lemma t_apply {ρ : ℕ} (c : ι) : D.t ρ c = D.a ρ * ((Pi.single (D.piv ρ) 1 : ι → ℤ) c + D.k ρ * D.δ ρ c) := by
  simp [SD.t]

lemma t_nonneg {ρ : ℕ} (hρ : ρ < ℓ) (c : ι) : 0 ≤ D.t ρ c := by
  rw [t_apply]
  have ha := hF.a_pos hρ
  have hs : (0 : ℤ) ≤ (Pi.single (D.piv ρ) 1 : ι → ℤ) c := by
    by_cases h : c = D.piv ρ <;> simp [Pi.single_apply, h]
  rcases (show D.k ρ = 0 ∨ 1 ≤ D.k ρ by have := hF.k0 ρ hρ; omega) with hk | hk
  · rw [hk]; simp; positivity
  · have := (hF.shift ρ hρ hk).2.2.2.1 c
    exact mul_nonneg (by omega) (add_nonneg hs (mul_nonneg (by omega) this))

lemma t_supp {ρ : ℕ} (hρ : ρ < ℓ) {c : ι} (hc : c ∉ D.S) : D.t ρ c = 0 := by
  rw [t_apply]
  have hcp : c ≠ D.piv ρ := fun e => hc (e ▸ hF.piv_mem ρ hρ)
  rcases (show D.k ρ = 0 ∨ 1 ≤ D.k ρ by have := hF.k0 ρ hρ; omega) with hk | hk
  · simp [hk, Pi.single_apply, hcp]
  · have : D.δ ρ c = 0 := by
      by_contra h; exact hc (hF.δ_supp hρ hk h)
    simp [this, Pi.single_apply, hcp]

lemma gδ_nonneg {ρ : ℕ} (hρ : ρ < ℓ) (hk : 1 ≤ D.k ρ) : 0 ≤ D.gδ ρ := by
  unfold SD.gδ
  refine Finset.sum_nonneg fun c _ => ?_
  by_cases hc : D.δ ρ c = 0
  · rw [hc, zero_mul]
  · exact mul_nonneg ((hF.shift ρ hρ hk).2.2.2.1 c) (by have := hF.wpos c (hF.δ_supp hρ hk hc); omega)

lemma kg_nonneg {ρ : ℕ} (hρ : ρ < ℓ) : 0 ≤ D.k ρ * D.gδ ρ := by
  rcases (show D.k ρ = 0 ∨ 1 ≤ D.k ρ by have := hF.k0 ρ hρ; omega) with hk | hk
  · rw [hk, zero_mul]
  · exact mul_nonneg (by omega) (hF.gδ_nonneg hρ hk)

/-- `w·t = a (w_i + k g)`. -/
lemma wt_eq {ρ : ℕ} (hρ : ρ < ℓ) : ∑ c, D.t ρ c * D.w c = D.a ρ * (D.w (D.piv ρ) + D.k ρ * D.gδ ρ) := by
  have e : ∀ c, D.t ρ c * D.w c = D.a ρ * ((Pi.single (D.piv ρ) 1 : ι → ℤ) c * D.w c) +
      D.a ρ * D.k ρ * (D.δ ρ c * D.w c) := fun c => by rw [t_apply]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, SD.gδ]
  simp [Pi.single_apply]; ring

lemma H_succ {ρ : ℕ} (hρ : ρ < ℓ) : D.H (ρ + 1) = D.H ρ - D.a ρ * (D.w (D.piv ρ) + D.k ρ * D.gδ ρ) := by
  rw [hF.Hstep ρ hρ, hF.wt_eq hρ]

lemma H_lt {ρ : ℕ} (hρ : ρ < ℓ) : D.H (ρ + 1) < D.H ρ := by
  rw [hF.H_succ hρ]
  have := hF.a_pos hρ; have := hF.wpos _ (hF.piv_mem ρ hρ); have := hF.kg_nonneg hρ
  nlinarith

lemma H_anti {ρ ρ' : ℕ} (h : ρ ≤ ρ') (h' : ρ' ≤ ℓ) : D.H ρ' ≤ D.H ρ := by
  induction ρ', h using Nat.le_induction with
  | base => exact le_rfl
  | succ ρ' _ ih => exact (hF.H_lt (by omega)).le.trans (ih (by omega))

/-- `2R < H` and `4 w_i < H`. -/
lemma R_lt_H {ρ : ℕ} (hρ : ρ < ℓ) : 2 * D.R ρ < D.H ρ ∧ 4 * D.w (D.piv ρ) < D.H ρ := by
  have hs := hF.small ρ hρ
  have := hF.a_pos hρ; have hw := hF.wpos _ (hF.piv_mem ρ hρ); have hkg := hF.kg_nonneg hρ
  have := hF.aR ρ hρ
  constructor <;> nlinarith

/-- **(S4)** At a shift, `3R² ≤ 16 a (R − a)`. -/
lemma shift_quad {ρ : ℕ} (hρ : ρ < ℓ) (hk : 1 ≤ D.k ρ) : 3 * D.R ρ ^ 2 ≤ 16 * (D.a ρ * (D.R ρ - D.a ρ)) := by
  obtain ⟨ha, hL, hR, -⟩ := hF.shift ρ hρ hk
  have haR := hF.aR ρ hρ
  set x := D.k ρ * D.L ρ with hx
  have hxL : D.L ρ ≤ x := by nlinarith
  have h1 : D.R ρ ≤ 4 * x := by nlinarith
  have h2 : 2 * x ≤ D.R ρ := by rw [ha] at haR; linarith
  rw [ha]
  nlinarith

/-! ### The pivot part `T` and (E0) -/

lemma Tv_nonneg {J : Finset ι} {s₀ s : ℕ} (hs : s ≤ ℓ) (c : ι) : 0 ≤ D.Tv J s₀ s c :=
  Finset.sum_nonneg fun τ hτ => by
    split_ifs
    · have := hF.a_pos (ρ := τ) (by have := (mem_Ico.1 hτ).2; omega); omega
    · exact le_rfl

omit hF in
lemma Tv_supp {J : Finset ι} {s₀ s : ℕ} {c : ι} (hc : c ∉ J) : D.Tv J s₀ s c = 0 :=
  Finset.sum_eq_zero fun τ _ => by
    rw [if_neg]; rintro ⟨h1, rfl⟩; exact hc h1

omit hF in
lemma Tv_succ (J : Finset ι) {s₀ s : ℕ} (hs : s₀ ≤ s) :
    D.Tv J s₀ (s + 1) = D.Tv J s₀ s + if D.piv s ∈ J then D.a s • Pi.single (D.piv s) 1 else 0 := by
  funext c
  simp only [SD.Tv, Pi.add_apply]
  rw [Finset.sum_Ico_succ_top hs]
  congr 1
  by_cases h1 : D.piv s ∈ J
  · by_cases h2 : D.piv s = c
    · subst h2; simp [h1]
    · simp [h1, h2, Pi.single_apply, Ne.symm h2]
  · simp [h1]

omit hF in
lemma Tv_self (J : Finset ι) (s₀ : ℕ) : D.Tv J s₀ s₀ = 0 := by
  funext c; simp [SD.Tv]

omit hF in
lemma Pv_succ (J : Finset ι) {s₀ s : ℕ} (hs : s₀ ≤ s) :
    D.Pv J s₀ (s + 1) = D.Pv J s₀ s + if D.piv s ∈ J then D.a s * (D.R s - D.a s) else 0 := by
  simp only [SD.Pv]; rw [Finset.sum_Ico_succ_top hs]

/-- **(E0)** `p + G T'` is nondecreasing on `J ⊆ S`. -/
lemma qmono {J : Finset ι} (hJ : J ⊆ D.S) {s₀ s s' : ℕ} (h0 : s₀ ≤ s) (h1 : s ≤ s') (h2 : s' ≤ ℓ) :
    ∀ c ∈ J, D.p s c + gv D.G (D.Tv J s₀ s) c ≤ D.p s' c + gv D.G (D.Tv J s₀ s') c := by
  intro c hc
  induction s', h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ s' hss ih =>
    refine (ih (by omega)).trans ?_
    have hρ : s' < ℓ := by omega
    rw [hF.pstep s' hρ c (hJ hc), Tv_succ (D := D) J (by omega), gv_add]
    have hG := hF.gcm
    have ht : gv D.G (D.t s') c = D.a s' * D.G c (D.piv s') + D.a s' * (D.k s' * gv D.G (D.δ s') c) := by
      simp only [SD.t, gv_smul, gv_add, gv_single]; ring
    rw [ht]
    have hδ : 0 ≤ -(D.a s' * (D.k s' * gv D.G (D.δ s') c)) := by
      rcases (show D.k s' = 0 ∨ 1 ≤ D.k s' by have := hF.k0 s' hρ; omega) with hk | hk
      · simp [hk]
      · have hg := (hF.shift s' hρ hk).2.2.2.2.2.2 c (hJ hc)
        have ha := hF.a_pos hρ
        have h1 : D.k s' * gv D.G (D.δ s') c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hg
        have h2 : D.a s' * (D.k s' * gv D.G (D.δ s') c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) h1
        linarith
    split_ifs with hj
    · rw [gv_smul, gv_single]; linarith
    · have hjc : D.piv s' ≠ c := fun e => hj (e ▸ hc)
      have hoff := hG.off c (D.piv s') (Ne.symm hjc)
      have ha := hF.a_pos hρ
      have hz : gv D.G (0 : ι → ℤ) c = 0 := by simp [gv]
      rw [hz]
      have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ D.a s' by omega) hoff
      linarith

/-- **Lemma 7.2.** `F + 2P ≤ 2 qᵀT` with `q = p(s₁) + G T`. -/
lemma lemma72 {J : Finset ι} (hJ : J ⊆ D.S) {s₀ s₁ : ℕ} (h01 : s₀ ≤ s₁) (h1 : s₁ ≤ ℓ) :
    Q D.G (D.Tv J s₀ s₁) (D.Tv J s₀ s₁) + 2 * D.Pv J s₀ s₁ ≤
      2 * ∑ c, (D.p s₁ c + gv D.G (D.Tv J s₀ s₁) c) * D.Tv J s₀ s₁ c := by
  have hG := hF.gcm
  set qf : ι → ℤ := fun c => D.p s₁ c + gv D.G (D.Tv J s₀ s₁) c
  have key : ∀ s, s₀ ≤ s → s ≤ s₁ → Q D.G (D.Tv J s₀ s) (D.Tv J s₀ s) + 2 * D.Pv J s₀ s ≤
      2 * ∑ c, qf c * D.Tv J s₀ s c := by
    intro s hs0 hs1
    induction s, hs0 using Nat.le_induction with
    | base => simp [Tv_self, SD.Pv, Q]
    | succ s hss ih =>
      have ih := ih (by omega)
      have hρ : s < ℓ := by omega
      rw [Tv_succ (D := D) J hss, Pv_succ (D := D) J hss]
      split_ifs with hj
      · set j := D.piv s
        set T := D.Tv J s₀ s
        have hq := hF.qmono hJ hss (show s ≤ s₁ by omega) h1 j hj
        have hRj : D.p s j = D.R s := rfl
        have e1 : Q D.G T (Pi.single j 1) = gv D.G T j := by rw [Q_symm hG, Q_ev_left hG]
        have e2 : Q D.G (Pi.single j 1) (Pi.single j 1) = 2 := by rw [Q_ev_left hG, gv_single, hG.diag]
        have hQ : Q D.G (T + D.a s • Pi.single j 1) (T + D.a s • Pi.single j 1) =
            Q D.G T T + 2 * D.a s * gv D.G T j + 2 * D.a s ^ 2 := by
          rw [Q_add_self hG, Q_smul_right, Q_smul_left, Q_smul_right, e1, e2]
          ring
        have hsum : ∑ c, qf c * ((T + D.a s • Pi.single j 1 : ι → ℤ) c) =
            ∑ c, qf c * T c + D.a s * qf j := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
          congr 1
          simp [Pi.single_apply]; ring
        rw [hQ, hsum]
        have ha := hF.a_pos hρ
        have : gv D.G T j ≤ qf j - D.R s := by simp only [qf]; rw [← hRj]; linarith
        nlinarith
      · simpa using ih
  exact key s₁ h01 le_rfl

/-- The target loses at least `wᵀT` over `[s₀, s₁)`. -/
lemma loss_ge {J : Finset ι} (hJ : J ⊆ D.S) {s₀ s₁ : ℕ} (h01 : s₀ ≤ s₁) (h1 : s₁ ≤ ℓ) :
    ∑ c, D.Tv J s₀ s₁ c * D.w c ≤ D.H s₀ - D.H s₁ := by
  induction s₁, h01 using Nat.le_induction with
  | base => simp [Tv_self]
  | succ s hss ih =>
    have ih := ih (by omega)
    have hρ : s < ℓ := by omega
    rw [Tv_succ (D := D) J hss, hF.H_succ hρ]
    have hkg := hF.kg_nonneg hρ
    have ha := hF.a_pos hρ
    have hw := hF.wpos _ (hF.piv_mem s hρ)
    split_ifs with hj
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      have : ∑ c, D.a s * (Pi.single (D.piv s) 1 : ι → ℤ) c * D.w c = D.a s * D.w (D.piv s) := by
        simp [Pi.single_apply]
      rw [this]; nlinarith
    · simp only [add_zero]; nlinarith

end SF

end QuiverMutation.SimpleDesc

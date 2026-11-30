import QuiverMutation.UserImpl.ZEmptyEquiv

/-!
# One-sided germs of runs along the beacon pencil (WP7, Theorem C⁺ step 4)

`docs/adjacent-descent/fable/REPORT.md` §3.2, step 4. The pencil `pen v w σ = σ v + σ⁻¹ w`. Every sign test of
the first-found move at a fixed family is `0 < σ a + σ⁻¹ b` for reals `a, b`; such a test is eventually constant
as `σ → x₀ ≠ 0` from one side (`evConst_pos`). Hence the first-found move and its iterates at a fixed family are
eventually constant along such a one-sided filter (`adjStep_evEq`, `adjIter_evEq`).
-/

namespace QuiverMutation.UserImpl

open Matrix Filter Topology QuiverMutation.AdjDescent

variable {n : ℕ}

/-! ### The pencil -/

/-- The pencil `σ v + σ⁻¹ w`. -/
noncomputable def pen (v w : Fin n → ℝ) (σ : ℝ) : Fin n → ℝ := σ • v + σ⁻¹ • w

lemma ev_add_left (φ φ' : Fin n → ℝ) (x : Vec n) : ev (φ + φ') x = ev φ x + ev φ' x := by
  simp only [ev, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma ev_smul_left (c : ℝ) (φ : Fin n → ℝ) (x : Vec n) : ev (c • φ) x = c * ev φ x := by
  simp only [ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma ev_pen (v w : Fin n → ℝ) (σ : ℝ) (x : Vec n) : ev (pen v w σ) x = σ * ev v x + σ⁻¹ * ev w x := by
  rw [pen, ev_add_left, ev_smul_left, ev_smul_left]

lemma ev_sub' (φ : Fin n → ℝ) (x y : Vec n) : ev φ (x - y) = ev φ x - ev φ y := by
  rw [sub_eq_add_neg, ev_add, ev_neg]; ring

/-! ### One-sided filters and eventually constant predicates -/

/-- A filter converging to `x₀ ≠ 0` from one side. -/
structure OneSided (l : Filter ℝ) (x₀ : ℝ) : Prop where
  le_nhds : l ≤ 𝓝 x₀
  ne : x₀ ≠ 0
  side : ∃ e : ℝ, e * e = 1 ∧ ∀ᶠ σ in l, 0 < e * (σ - x₀)

lemma oneSided_left {x₀ : ℝ} (h : x₀ ≠ 0) : OneSided (𝓝[<] x₀) x₀ :=
  ⟨nhdsWithin_le_nhds, h, -1, by norm_num, by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    simp only [Set.mem_Iio] at hσ; linarith⟩

lemma oneSided_right {x₀ : ℝ} (h : x₀ ≠ 0) : OneSided (𝓝[>] x₀) x₀ :=
  ⟨nhdsWithin_le_nhds, h, 1, by norm_num, by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    simp only [Set.mem_Ioi] at hσ; linarith⟩

/-- `P` is eventually true or eventually false along `l`. -/
def EvConst (l : Filter ℝ) (P : ℝ → Prop) : Prop := (∀ᶠ σ in l, P σ) ∨ ∀ᶠ σ in l, ¬ P σ

/-- `F` is eventually equal to a constant along `l`. -/
def EvEq {α : Type*} (l : Filter ℝ) (F : ℝ → α) : Prop := ∃ r, ∀ᶠ σ in l, F σ = r

lemma evConst_const (l : Filter ℝ) (p : Prop) : EvConst l fun _ => p := by
  by_cases hp : p
  · exact Or.inl (Eventually.of_forall fun _ => hp)
  · exact Or.inr (Eventually.of_forall fun _ => hp)

lemma EvConst.and {l : Filter ℝ} {P Q : ℝ → Prop} (hP : EvConst l P) (hQ : EvConst l Q) :
    EvConst l fun σ => P σ ∧ Q σ := by
  rcases hP with hP | hP
  · rcases hQ with hQ | hQ
    · exact Or.inl (hP.and hQ)
    · exact Or.inr (hQ.mono fun σ h h' => h h'.2)
  · exact Or.inr (hP.mono fun σ h h' => h h'.1)

lemma EvConst.congr {l : Filter ℝ} {P Q : ℝ → Prop} (hP : EvConst l P) (h : ∀ᶠ σ in l, P σ ↔ Q σ) :
    EvConst l Q := by
  rcases hP with hP | hP
  · exact Or.inl ((hP.and h).mono fun σ h' => h'.2.1 h'.1)
  · exact Or.inr ((hP.and h).mono fun σ h' hq => h'.1 (h'.2.2 hq))

/-- **The sign lemma.** `0 < σ a + σ⁻¹ b` is eventually constant as `σ → x₀ ≠ 0` from one side. -/
theorem evConst_pos {l : Filter ℝ} {x₀ : ℝ} (hl : OneSided l x₀) (a b : ℝ) :
    EvConst l fun σ => 0 < σ * a + σ⁻¹ * b := by
  obtain ⟨hle, hx₀, e, he, hside⟩ := hl
  have hcont : ∀ f : ℝ → ℝ, Continuous f → ∀ c, c < f x₀ → ∀ᶠ σ in l, c < f σ := fun f hf c hc =>
    hle (hf.continuousAt.eventually (lt_mem_nhds hc))
  have hcont' : ∀ f : ℝ → ℝ, Continuous f → ∀ c, f x₀ < c → ∀ᶠ σ in l, f σ < c := fun f hf c hc =>
    hle (hf.continuousAt.eventually (gt_mem_nhds hc))
  have h1 : ∀ᶠ σ in l, 0 < σ * x₀ :=
    hcont (fun σ => σ * x₀) (by fun_prop) 0 (mul_self_pos.2 hx₀)
  have h2 : ∀ᶠ σ in l, 0 < x₀ * (σ + x₀) :=
    hcont (fun σ => x₀ * (σ + x₀)) (by fun_prop) 0 (by nlinarith [sq_pos_of_ne_zero hx₀])
  -- `σ g(σ) x₀ = x₀ (σ² a + b)`
  have hkey : ∀ σ, 0 < σ * x₀ → (σ * a + σ⁻¹ * b) * (σ * x₀) = x₀ * (σ ^ 2 * a + b) := by
    intro σ hσ
    have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
    field_simp
  rcases lt_trichotomy 0 (x₀ * (x₀ ^ 2 * a + b)) with hF | hF | hF
  · left
    filter_upwards [h1, hcont (fun σ => x₀ * (σ ^ 2 * a + b)) (by fun_prop) 0 hF] with σ hσ hσ'
    have := hkey σ hσ
    by_contra hneg; push Not at hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hσ.le]
  · -- a root: `x₀² a + b = 0`
    have hb : b = -(x₀ ^ 2 * a) := by
      rcases mul_eq_zero.1 hF.symm with h | h
      · exact absurd h hx₀
      · linarith
    have hfac : ∀ σ, 0 < σ * x₀ →
        (σ * a + σ⁻¹ * b) * (σ * x₀) = (a * e) * (e * (σ - x₀) * (x₀ * (σ + x₀))) := by
      intro σ hσ
      rw [hkey σ hσ, hb]
      linear_combination (-(a * (σ ^ 2 - x₀ ^ 2) * x₀)) * he
    by_cases hae : 0 < a * e
    · left
      filter_upwards [h1, h2, hside] with σ hσ1 hσ2 hσ3
      have := hfac σ hσ1
      have hp : 0 < (a * e) * (e * (σ - x₀) * (x₀ * (σ + x₀))) := by positivity
      rw [← this] at hp
      exact pos_of_mul_pos_left hp hσ1.le
    · right
      push Not at hae
      filter_upwards [h1, h2, hside] with σ hσ1 hσ2 hσ3 hpos
      have := hfac σ hσ1
      have hn : (a * e) * (e * (σ - x₀) * (x₀ * (σ + x₀))) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hae (by positivity)
      rw [← this] at hn
      have : 0 < (σ * a + σ⁻¹ * b) * (σ * x₀) := mul_pos hpos hσ1
      linarith
  · right
    filter_upwards [h1, hcont' (fun σ => x₀ * (σ ^ 2 * a + b)) (by fun_prop) 0 hF] with σ hσ hσ' hpos
    have := hkey σ hσ
    have : 0 < (σ * a + σ⁻¹ * b) * (σ * x₀) := mul_pos hpos hσ
    linarith

/-- Sign tests along the pencil. -/
lemma evConst_ev_pos {l : Filter ℝ} {x₀ : ℝ} (hl : OneSided l x₀) (v w : Fin n → ℝ) (x : Vec n) :
    EvConst l fun σ => 0 < ev (pen v w σ) x := by
  simp only [ev_pen]; exact evConst_pos hl _ _

lemma evConst_ev_neg {l : Filter ℝ} {x₀ : ℝ} (hl : OneSided l x₀) (v w : Fin n → ℝ) (x : Vec n) :
    EvConst l fun σ => ev (pen v w σ) x < 0 := by
  refine (evConst_pos hl (-ev v x) (-ev w x)).congr (Eventually.of_forall fun σ => ?_)
  rw [ev_pen]; constructor <;> intro h <;> linarith

/-! ### The first-found move along the pencil -/

lemma find?_evEq {β : Type*} {l : Filter ℝ} (P : ℝ → β → Prop) [∀ σ m, Decidable (P σ m)] :
    ∀ ms : List β, (∀ m ∈ ms, EvConst l fun σ => P σ m) →
      EvEq l fun σ => ms.find? fun m => decide (P σ m)
  | [], _ => ⟨none, Eventually.of_forall fun σ => rfl⟩
  | m :: ms, h => by
    rcases h m List.mem_cons_self with hm | hm
    · exact ⟨some m, hm.mono fun σ hσ => by simp [hσ]⟩
    · obtain ⟨r, hr⟩ := find?_evEq P ms fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
      exact ⟨r, (hm.and hr).mono fun σ hσ => by simp [hσ.1, hσ.2]⟩

lemma adjTest_evConst {l : Filter ℝ} {x₀ : ℝ} (hl : OneSided l x₀) (U : Mat n) (v w : Fin n → ℝ)
    (C : Fin n → Vec n) (m : Fin n × Fin n × Bool) : EvConst l fun σ => AdjTest U (pen v w σ) C m := by
  have h := (evConst_const l (0 < adjGram U C m.1 m.2.1 ∧ WiggleAdj (adjRel U C) m.1 m.2.1)).and
    ((evConst_ev_pos hl v w (C (movedOf m) - hurVec U C m)).and
      (evConst_ev_pos hl v w (C (movedOf m) + hurVec U C m)))
  refine h.congr (Eventually.of_forall fun σ => ?_)
  unfold AdjTest
  rw [ev_sub', ev_add, abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, by linarith, by linarith⟩

lemma normalize_evEq {l : Filter ℝ} {x₀ : ℝ} (hl : OneSided l x₀) (v w : Fin n → ℝ) (x : Vec n) :
    EvEq l fun σ => normalize (pen v w σ) x := by
  rcases evConst_ev_neg hl v w x with h | h
  · exact ⟨-x, h.mono fun σ hσ => by simp [normalize, hσ]⟩
  · exact ⟨x, h.mono fun σ hσ => by simp [normalize, hσ]⟩

/-- `adjResult` with the normalized new vector replaced by `y`. -/
noncomputable def adjResultV (U : Mat n) (C : Fin n → Vec n) (m : Fin n × Fin n × Bool) (y : Vec n) :
    Fin n → Vec n := fun k =>
  if (k : ℕ) = wigPos U C m.1 m.2.1 then (if m.2.2 then y else C m.2.1)
  else if (k : ℕ) = wigPos U C m.1 m.2.1 + 1 then (if m.2.2 then C m.1 else y)
  else C ((wigOrd U C m.1 m.2.1).getD k m.1)

lemma adjResult_eq_V (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) (m : Fin n × Fin n × Bool) :
    adjResult U ψ C m = adjResultV U C m (normalize ψ (hurVec U C m)) := rfl

/-- **The first-found move is eventually constant along a one-sided filter.** -/
theorem adjStep_evEq {l : Filter ℝ} {x₀ : ℝ} (hl : OneSided l x₀) (U : Mat n) (v w : Fin n → ℝ)
    (C : Fin n → Vec n) : EvEq l fun σ => adjStep U (pen v w σ) C := by
  obtain ⟨r, hr⟩ := find?_evEq (l := l) (fun σ m => AdjTest U (pen v w σ) C m) (adjMoves n)
    fun m _ => adjTest_evConst hl U v w C m
  unfold adjStep
  cases r with
  | none => exact ⟨none, hr.mono fun σ hσ => by dsimp only at hσ ⊢; rw [hσ]; rfl⟩
  | some m =>
    obtain ⟨y, hy⟩ := normalize_evEq hl v w (hurVec U C m)
    refine ⟨some ((m.1, m.2.1), adjResultV U C m y), (hr.and hy).mono fun σ hσ => ?_⟩
    obtain ⟨h1, h2⟩ := hσ
    dsimp only at h1 h2 ⊢
    rw [h1, Option.map_some, adjResult_eq_V, h2]

/-- **Iterates are eventually constant along a one-sided filter.** -/
theorem adjIter_evEq {l : Filter ℝ} {x₀ : ℝ} (hl : OneSided l x₀) (U : Mat n) (v w : Fin n → ℝ) :
    ∀ (k : ℕ) (C : Fin n → Vec n), EvEq l fun σ => adjIter U (pen v w σ) k C
  | 0, C => ⟨some C, Eventually.of_forall fun σ => rfl⟩
  | k + 1, C => by
    obtain ⟨r, hr⟩ := adjStep_evEq hl U v w C
    cases r with
    | none => exact ⟨none, hr.mono fun σ hσ => by simp only [adjIter, hσ, Option.bind_none]⟩
    | some r =>
      obtain ⟨y, hy⟩ := adjIter_evEq hl U v w k r.2
      exact ⟨y, (hr.and hy).mono fun σ hσ => by simp only [adjIter, hσ.1, Option.bind_some, hσ.2]⟩

end QuiverMutation.UserImpl

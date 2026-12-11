import QuiverMutation.SkewUG.Rank2S
import QuiverMutation.AccelUG

/-!
# ACCEL-R for skew-symmetrizable `B`: Lemma `consecutive` and the count (SKEWAFF3)

Symmetrizable version of `AccelConcrete.lean`. States are descent states (`DInvS`). For a positive pair
`(γ_i, γ_j)` (`(γ_i, γ_j) > 0`) the **thick macro** is a rank-2 descent of the pair ending at an obtuse pair and
halving the product of the two heights (`ThickMove`); a *firing* of `y` at `σ` is `y ↦ s_σ(y) = y - ⟨σ^∨, y⟩σ`
when `⟨σ^∨, y⟩ > 0` and the height stays positive; a reduction is a sequence of macro-firings ending at a
T-position. The abstract count `Accel.accel_count` (`AccelCount.lean`, generic) applies:

* `consecutiveS` (Lemma `consecutive`): an episode directly followed by another one halves the height of its top
  vector; proved with `f2S`/`f3S` (`Rank2S.lean`) in place of (F2)/(F3);
* `accelrS`: every run from heights `≤ H₀` has at most `nX + Σ_{r<|I|} U_r (nX + 1)` macro-steps,
  `X = log₂(H₀/h_min)`.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

section Defs

variable (d : Fin n → ℤ) (B : Mat n) (φ : Fin n → ℝ)

/-- The states: descent states. -/
abbrev StS := {Γ : Fin n → Vec n // DInvS d B φ Γ}

/-- The thick macro of the pair `(i, j)`: a rank-2 descent to an obtuse pair halving the product of the heights. -/
def ThickMove (i j : Fin n) (Γ Γ' : Fin n → Vec n) : Prop :=
  i ≠ j ∧ 0 < bil (symz d B) (Γ i) (Γ j) ∧ R2 d B φ i j Γ Γ' ∧ bil (symz d B) (Γ' i) (Γ' j) ≤ 0 ∧
    ev φ (Γ' i) * ev φ (Γ' j) ≤ ev φ (Γ i) * ev φ (Γ j) / 2

/-- One firing of `y` at some `σ ∈ S`: `y ↦ s_σ(y)`. -/
def FireS (S : Finset (Fin n)) (y : Fin n) (Γ Γ' : StS d B φ) : Prop :=
  ∃ σ ∈ S, 0 < cpS d B (Γ.1 σ) (Γ.1 y) ∧ (cpS d B (Γ.1 σ) (Γ.1 y) : ℝ) * ev φ (Γ.1 σ) < ev φ (Γ.1 y) ∧
    Γ'.1 = Function.update Γ.1 y (Γ.1 y - cpS d B (Γ.1 σ) (Γ.1 y) • Γ.1 σ)

/-- T-positions. -/
def TPosS (S : Finset (Fin n)) (y : Fin n) (Γ : StS d B φ) : Prop :=
  (∀ σ ∈ S, cpS d B (Γ.1 σ) (Γ.1 y) ≤ 0) ∨
    ∃ σ ∈ S, 0 < cpS d B (Γ.1 σ) (Γ.1 y) ∧ ev φ (Γ.1 y) ≤ (cpS d B (Γ.1 σ) (Γ.1 y) : ℝ) * ev φ (Γ.1 σ)

/-- ACCEL-R on symmetrizable descent states. -/
noncomputable def sysS : Accel.Sys (StS d B φ) (Fin n) where
  pos I Γ := ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ 0 < bil (symz d B) (Γ.1 i) (Γ.1 j)
  hasThick I Γ := ∃ i ∈ I, ∃ j ∈ I, ∃ Γ' : StS d B φ, ThickMove d B φ i j Γ.1 Γ'.1
  thick I Γ Γ' := ∃ i ∈ I, ∃ j ∈ I, ThickMove d B φ i j Γ.1 Γ'.1
  top I Γ y := ∀ j ∈ I, ev φ (Γ.1 j) ≤ ev φ (Γ.1 y)
  red S y Γ Γ' k := Accel.Steps (Relation.TransGen (FireS d B φ S y)) k Γ Γ' ∧ TPosS d B φ S y Γ'

/-- The potential `Ψ = Σ_i log₂ (h(γ_i)/h_min)`. -/
noncomputable def PsiS (hmin : ℝ) (Γ : StS d B φ) : ℝ := ∑ i, Accel.L hmin (ev φ (Γ.1 i))

end Defs

/-! ### Frames -/

section Frames

variable {φ : Fin n → ℝ} {hmin : ℝ}

lemma psiS_sub_single {Γ Γ' : StS d B φ} {y : Fin n} (hfr : ∀ k, k ≠ y → Γ'.1 k = Γ.1 k) :
    PsiS d B φ hmin Γ' - PsiS d B φ hmin Γ =
      Accel.L hmin (ev φ (Γ'.1 y)) - Accel.L hmin (ev φ (Γ.1 y)) := by
  unfold PsiS
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single y]
  · intro k _ hk; rw [hfr k hk, sub_self]
  · intro h; exact absurd (Finset.mem_univ y) h

lemma psiS_sub_pair {Γ Γ' : StS d B φ} {i j : Fin n} (hij : i ≠ j)
    (hfr : ∀ k, k ≠ i → k ≠ j → Γ'.1 k = Γ.1 k) :
    PsiS d B φ hmin Γ' - PsiS d B φ hmin Γ = (Accel.L hmin (ev φ (Γ'.1 i)) - Accel.L hmin (ev φ (Γ.1 i))) +
      (Accel.L hmin (ev φ (Γ'.1 j)) - Accel.L hmin (ev φ (Γ.1 j))) := by
  unfold PsiS
  rw [← Finset.sum_sub_distrib]
  have hsub : ∑ k, (Accel.L hmin (ev φ (Γ'.1 k)) - Accel.L hmin (ev φ (Γ.1 k))) =
      ∑ k ∈ ({i, j} : Finset (Fin n)), (Accel.L hmin (ev φ (Γ'.1 k)) - Accel.L hmin (ev φ (Γ.1 k))) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [hfr k hk.1 hk.2, sub_self]
  rw [hsub, Finset.sum_pair hij]

lemma fireS_frame {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : StS d B φ} (h : FireS d B φ S y Γ Γ') :
    (∀ k, k ≠ y → Γ'.1 k = Γ.1 k) ∧ ev φ (Γ'.1 y) < ev φ (Γ.1 y) := by
  obtain ⟨σ, -, hp, -, he⟩ := h
  refine ⟨fun k hk => by rw [he, Function.update_of_ne hk], ?_⟩
  rw [he, Function.update_self, ev_sub_smul']
  have h1 := (Γ.2.pos σ).2
  have h2 : (0 : ℝ) < cpS d B (Γ.1 σ) (Γ.1 y) := by exact_mod_cast hp
  nlinarith

lemma tgS_frame {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : StS d B φ}
    (h : Relation.TransGen (FireS d B φ S y) Γ Γ') :
    (∀ k, k ≠ y → Γ'.1 k = Γ.1 k) ∧ ev φ (Γ'.1 y) < ev φ (Γ.1 y) := by
  induction h with
  | single h => exact fireS_frame h
  | tail _ hbc ih =>
    obtain ⟨h1, h2⟩ := fireS_frame hbc
    exact ⟨fun k hk => (h1 k hk).trans (ih.1 k hk), h2.trans ih.2⟩

lemma stepsS_frame {S : Finset (Fin n)} {y : Fin n} {k : ℕ} {Γ Γ' : StS d B φ}
    (h : Accel.Steps (Relation.TransGen (FireS d B φ S y)) k Γ Γ') :
    (∀ k, k ≠ y → Γ'.1 k = Γ.1 k) ∧ ev φ (Γ'.1 y) ≤ ev φ (Γ.1 y) := by
  induction h with
  | zero => exact ⟨fun _ _ => rfl, le_rfl⟩
  | succ hab _ ih =>
    obtain ⟨h1, h2⟩ := tgS_frame hab
    exact ⟨fun k hk => (ih.1 k hk).trans (h1 k hk), ih.2.trans h2.le⟩

lemma thick_frame (h : IsSymz d B) (hgen : Generic B φ) {I : Finset (Fin n)} {Γ Γ' : StS d B φ}
    (hth : (sysS d B φ).thick I Γ Γ') :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ (∀ k, k ≠ i → k ≠ j → Γ'.1 k = Γ.1 k) ∧
      (∀ k, ev φ (Γ'.1 k) ≤ ev φ (Γ.1 k)) ∧
      ev φ (Γ'.1 i) * ev φ (Γ'.1 j) ≤ ev φ (Γ.1 i) * ev φ (Γ.1 j) / 2 := by
  obtain ⟨i, hi, j, hj, hij, -, hR, -, hprod⟩ := hth
  obtain ⟨-, hfr, hle⟩ := R2.props h hgen hij hR Γ.2
  exact ⟨i, hi, j, hj, hij, hfr, hle, hprod⟩

/-- Runs change only the indices of their call and never raise heights. -/
lemma callS_frame (h : IsSymz d B) (hgen : Generic B φ) {U : ℕ → ℕ} {I : Finset (Fin n)}
    {Γ Γ' : StS d B φ} {c t e : ℕ} {s : Bool} (hc : Accel.Call (sysS d B φ) U I Γ Γ' c t e s) :
    (∀ k, k ∉ I → Γ'.1 k = Γ.1 k) ∧ ∀ k, ev φ (Γ'.1 k) ≤ ev φ (Γ.1 k) := by
  induction hc with
  | done _ => exact ⟨fun _ _ => rfl, fun _ => le_rfl⟩
  | @thick I Γ Γ1 Γ2 c t e s hth _ ih =>
    obtain ⟨i, hi, j, hj, -, hfr, hle, -⟩ := thick_frame h hgen hth
    refine ⟨fun k hk => ?_, fun k => (ih.2 k).trans (hle k)⟩
    rw [ih.1 k hk, hfr k (fun e => hk (e ▸ hi)) (fun e => hk (e ▸ hj))]
  | @episode I Γ Γ1 Γ2 Γ3 y c1 t1 d1 k c2 t2 d2 s1 s2 _ _ _ hy _ _ hr _ _ ih1 ih2 =>
    obtain ⟨hs, -⟩ := hr
    obtain ⟨f2, m2⟩ := stepsS_frame hs
    refine ⟨fun k hk => ?_, fun k => ?_⟩
    · have hky : k ≠ y := fun e => hk (by rw [e]; exact hy)
      rw [ih2.1 k hk, f2 k hky, ih1.1 k (fun h => hk (Finset.mem_of_mem_erase h))]
    · refine (ih2.2 k).trans ?_
      by_cases hky : k = y
      · subst hky; exact m2.trans (ih1.2 k)
      · rw [f2 k hky]; exact ih1.2 k

/-- Thick steps lower the potential by `1`. -/
lemma psiS_thick (h : IsSymz d B) (hgen : Generic B φ) (hm : 0 < hmin) {I : Finset (Fin n)}
    {Γ Γ' : StS d B φ} (hth : (sysS d B φ).thick I Γ Γ') :
    PsiS d B φ hmin Γ' ≤ PsiS d B φ hmin Γ - 1 := by
  obtain ⟨i, -, j, -, hij, hfr, -, hprod⟩ := thick_frame h hgen hth
  have hd := psiS_sub_pair (hmin := hmin) hij hfr
  have hp := Accel.L_pair hm (Γ.2.pos i).2 (Γ.2.pos j).2 (Γ'.2.pos i).2 (Γ'.2.pos j).2 hprod
  linarith

/-- Reductions do not raise the potential. -/
lemma psiS_red (hm : 0 < hmin) {S : Finset (Fin n)} {y : Fin n} {Γ Γ' : StS d B φ} {k : ℕ}
    (hr : (sysS d B φ).red S y Γ Γ' k) : PsiS d B φ hmin Γ' ≤ PsiS d B φ hmin Γ := by
  obtain ⟨f, m⟩ := stepsS_frame hr.1
  have hd := psiS_sub_single (hmin := hmin) f
  have := Accel.L_mono hm (Γ'.2.pos y).2 m
  linarith

end Frames

/-! ### Lemma `consecutive` and the count -/

section Count

variable (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {w0 : Mat n}
  (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0) {hmin : ℝ}
include h hgen hw0 hP

/-- A positive pair with `h(σ) ≤ h(y)` at a T-position of `y` modulo `σ` with a sign-changing firing has a thick
macro (F2'), and a positive pair `h(y) < h(z)` without thick macro has `2h(y) < h(z)` (F3'). -/
lemma no_thick_pair {Γ : StS d B φ} {a b : Fin n} (hab : a ≠ b) (hp : 0 < bil (symz d B) (Γ.1 a) (Γ.1 b))
    (hnt : ¬ ∃ Γ' : StS d B φ, ThickMove d B φ a b Γ.1 Γ'.1) (hle : ev φ (Γ.1 a) ≤ ev φ (Γ.1 b)) :
    2 * ev φ (Γ.1 a) < ev φ (Γ.1 b) ∧ (cpS d B (Γ.1 a) (Γ.1 b) : ℝ) * ev φ (Γ.1 a) < ev φ (Γ.1 b) := by
  obtain ⟨Γ', hR, hob⟩ := exists_r2 h hgen hw0 hP hab Γ.1 Γ.2
  have hv := (R2.props h hgen hab hR Γ.2).1
  have hnt' : ev φ (Γ.1 a) * ev φ (Γ.1 b) / 2 < ev φ (Γ' a) * ev φ (Γ' b) := by
    by_contra hc; push Not at hc
    exact hnt ⟨⟨Γ', hv⟩, hab, hp, hR, hob, hc⟩
  exact ⟨f3S h hgen hab hR Γ.2 hob hp hnt' hle, f2S h hgen hab hR Γ.2 hob hp hnt' hle⟩

/-- **Lemma `consecutive`** (symmetrizable). -/
theorem consecutiveS (hm : 0 < hmin) {U : ℕ → ℕ} {I : Finset (Fin n)} {Γ Γ1 Γ2 : StS d B φ}
    {y : Fin n} {k c1 t1 d1 : ℕ} {s1 : Bool} (htop : (sysS d B φ).top I Γ y) (hy : y ∈ I)
    (hsub : Accel.Call (sysS d B φ) U (I.erase y) Γ Γ1 c1 t1 d1 s1)
    (hr : (sysS d B φ).red (I.erase y) y Γ1 Γ2 k)
    (hpos : (sysS d B φ).pos I Γ2) (hnt : ¬ (sysS d B φ).hasThick I Γ2) :
    PsiS d B φ hmin Γ2 ≤ PsiS d B φ hmin Γ1 - 1 := by
  obtain ⟨hfr1, hmono1⟩ := callS_frame h hgen hsub
  have hdone := hsub.end_done
  obtain ⟨hsteps, hT⟩ := hr
  have hfr2 := (stepsS_frame hsteps).1
  -- a positive pair at `Γ₂` involves `y`
  obtain ⟨σ, hσ, hpσ⟩ : ∃ σ ∈ I.erase y, 0 < bil (symz d B) (Γ2.1 y) (Γ2.1 σ) := by
    obtain ⟨i, hi, j, hj, hij, hp⟩ := hpos
    by_cases hiy : i = y
    · subst hiy; exact ⟨j, Finset.mem_erase.2 ⟨Ne.symm hij, hj⟩, hp⟩
    by_cases hjy : j = y
    · subst hjy; exact ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, by rw [bil_symz_comm h]; exact hp⟩
    exfalso; apply hdone
    refine ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, j, Finset.mem_erase.2 ⟨hjy, hj⟩, hij, ?_⟩
    rw [← hfr2 i hiy, ← hfr2 j hjy]; exact hp
  rcases hT with hall | ⟨σ', hσ', hp, hle⟩
  · have := hall σ hσ
    rw [cpS_nonpos_iff h (Γ2.2.pos σ).1, bil_symz_comm h] at this
    exact absurd hpσ (not_lt.2 this)
  have hσy : σ' ≠ y := (Finset.mem_erase.1 hσ').1
  have hσI : σ' ∈ I := (Finset.mem_erase.1 hσ').2
  have hpb : 0 < bil (symz d B) (Γ2.1 σ') (Γ2.1 y) := (cpS_pos_iff h (Γ2.2.pos σ').1 _).1 hp
  have hx0 := (Γ2.2.pos y).2
  rcases le_or_gt (ev φ (Γ2.1 σ')) (ev φ (Γ2.1 y)) with hzx | hxz
  · -- `h(σ') ≤ h(y)`: the firing changes sign, so the pair has a thick macro
    exfalso
    have hnt' : ¬ ∃ Γ' : StS d B φ, ThickMove d B φ σ' y Γ2.1 Γ'.1 := fun hc => hnt ⟨σ', hσI, y, hy, hc⟩
    have := (no_thick_pair h hgen hw0 hP hσy hpb hnt' hzx).2
    linarith
  · -- `h(y) < h(σ')`: (F3')
    have hpb' : 0 < bil (symz d B) (Γ2.1 y) (Γ2.1 σ') := by rw [bil_symz_comm h]; exact hpb
    have hnt' : ¬ ∃ Γ' : StS d B φ, ThickMove d B φ y σ' Γ2.1 Γ'.1 := fun hc => hnt ⟨y, hy, σ', hσI, hc⟩
    have h3 := (no_thick_pair h hgen hw0 hP (Ne.symm hσy) hpb' hnt' hxz.le).1
    have hz1 : ev φ (Γ2.1 σ') ≤ ev φ (Γ.1 y) := by
      rw [show Γ2.1 σ' = Γ1.1 σ' from hfr2 σ' hσy]
      exact (hmono1 σ').trans (htop σ' hσI)
    have hy1 : Γ1.1 y = Γ.1 y := hfr1 y (Finset.notMem_erase y I)
    have hd := psiS_sub_single (hmin := hmin) hfr2
    have hL := Accel.L_half hm hx0 (show ev φ (Γ2.1 y) ≤ ev φ (Γ1.1 y) / 2 by rw [hy1]; linarith)
    linarith

/-- **Theorem `accelr`** (symmetrizable count). -/
theorem accelrS (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) {U : ℕ → ℕ}
    {I : Finset (Fin n)} {Γ Γ' : StS d B φ} {c t e : ℕ} {s : Bool}
    (hc : Accel.Call (sysS d B φ) U I Γ Γ' c t e s) {H0 : ℝ} (hH0 : ∀ i, ev φ (Γ.1 i) ≤ H0) :
    (c : ℝ) ≤ n * Accel.L hmin H0 + Accel.usum U I.card * (n * Accel.L hmin H0 + 1) := by
  refine Accel.accel_count (PsiS d B φ hmin) (fun I Γ Γ1 hth => psiS_thick h hgen hm hth)
    (fun S y Γ Γ1 k hr => psiS_red hm hr)
    (fun I Γ y Γ1 Γ2 k c1 t1 d1 s1 htop hy hsub hr hp hnt =>
      consecutiveS h hgen hw0 hP hm htop hy hsub hr hp hnt)
    (fun Γ => Finset.sum_nonneg fun i _ => Accel.L_nonneg hm (hmle _ (Γ.2.pos i))) ?_ hc
  unfold PsiS
  calc ∑ i, Accel.L hmin (ev φ (Γ.1 i)) ≤ ∑ _i : Fin n, Accel.L hmin H0 :=
        Finset.sum_le_sum fun i _ => Accel.L_mono hm (Γ.2.pos i).2 (hH0 i)
    _ = n * Accel.L hmin H0 := by simp

end Count

end QuiverMutation.SkewUG.AccS

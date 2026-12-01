import QuiverMutation.LinN.StrategyN
import QuiverMutation.LinN.CausalN

/-!
# Theorem N, assembly step D: the causal chain along runs of the batched strategy

`docs/lean-ug/LINN-BLUEPRINT.md`, "Assembly", step D. The hypotheses `LinN.CausalHypN` of Lemma 3.1 hold on every
window of a run (`causalHypN_of_run`), with `Pos x y := 0 < ⟨x, y⟩` and `Comp t` = step `t` is a **compression**
(`CompN`: the Euclidean macro-move with `α = 2`, `h(y) < 2h(x)`):

* `partner`: a fired root has its pivot as partner, which is shorter (`p·h(σ) < h(y)`, `p ≥ 1`); a sign reversal or
  `p = 1` move changes only the taller root, whose partner is the shorter one; a compression changes both roots, the
  shorter one with the taller partner, of height `< 2h`; rounds change nothing;
* `comp_drop`: a compression divides the product of the two heights by more than `4`
  (`Lin28.compression_height`), and no other position moves.

`causal_chain_stateN` is Lemma 3.1 at the state level: `log₂(H/h_i(t₀)) ≤ 1 + 2(L(t₀) − L(t₁))`.
-/

namespace QuiverMutation.LinN

open Matrix Kac Accel Finset
open Lin28 (pr lg bin Bad WBad Clean FoldRoot Blocked low PSDsel fireV moveV Setting FireStep MoveStep binsum)

set_option linter.unusedSectionVars false

variable {n : ℕ} {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

/-- Step `t` is a **compression**: a Euclidean macro-move on a pair `(i, j)` with `⟨γ_j, γ_i⟩ = 2` and
`h(γ_j) < 2h(γ_i)` (the dihedral branch of `macroNew`). -/
def CompN (g : ℕ → CfgN B φ) (t : ℕ) : Prop :=
  ∃ i j, MoveStep (g t).base (g (t + 1)).base i j ∧ bil (cartan B) ((g t).st.1 j) ((g t).st.1 i) = 2 ∧
    ev φ ((g t).st.1 j) < 2 * ev φ ((g t).st.1 i)

/-- The roots of a run, as a family of vectors. -/
def rootsN (g : ℕ → CfgN B φ) (t : ℕ) : Fin n → Vec n := (g t).st.1

lemma prod_pair {f : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j) :
    ∏ k, f k = f i * f j * ∏ k ∈ (univ.erase i).erase j, f k := by
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩)]
  ring

variable (hs : Setting B φ w0 hmin)
include hs

/-- **The partner property** of Lemma 3.1 for one step. -/
lemma step_partnerN {c c' : CfgN B φ} (h : LStepN hmin c c') (k : Fin n) (hk : c'.st.1 k ≠ c.st.1 k) :
    ∃ j, j ≠ k ∧ 0 < bil (cartan B) (c.st.1 k) (c.st.1 j) ∧
      (ev φ (c.st.1 j) ≤ ev φ (c.st.1 k) ∨
        ((∃ i j', MoveStep c.base c'.base i j' ∧ bil (cartan B) (c.st.1 j') (c.st.1 i) = 2 ∧
          ev φ (c.st.1 j') < 2 * ev φ (c.st.1 i)) ∧ ev φ (c.st.1 j) ≤ 2 * ev φ (c.st.1 k))) := by
  have hS := isCartanLike_cartan hs.skew
  rcases step_shapeN hs h with he | ⟨y, σ, -, -, hf⟩ | ⟨i, j, hmv⟩
  · rw [he] at hk; exact absurd rfl hk
  · obtain ⟨hσy, hp, hall, hst⟩ := hf
    have hky : k = y := by
      by_contra hne
      exact hk ((congrFun hst k).trans (Lin28.fireV_of_ne _ hne))
    subst hky
    refine ⟨σ, hσy, hp, Or.inl ?_⟩
    have h1 : (1 : ℝ) ≤ pr c.st k σ := by exact_mod_cast hp
    have hσ := Lin28.ev_pos c.st σ
    show ev φ (c.st.1 σ) ≤ ev φ (c.st.1 k)
    have : (pr c.st k σ : ℝ) * ev φ (c.st.1 σ) < ev φ (c.st.1 k) := hall
    nlinarith
  · have hmv' := hmv
    obtain ⟨⟨hij, hp, hlt⟩, hth, hst⟩ := hmv
    simp only [CfgN.base] at hp hlt hth hst
    by_cases hkj : k = j
    · subst hkj
      refine ⟨i, hij, ?_, Or.inl hlt.le⟩
      rw [bil_comm hS]; exact hp
    · by_cases hki : k = i
      · subst hki
        have hk' : (macroNew B φ (c.st.1 k) (c.st.1 j)).1 ≠ c.st.1 k := by
          have := congrFun hst k
          rw [Lin28.moveV_fst _ hij] at this
          rw [← this]; exact hk
        unfold macroNew at hk'
        split_ifs at hk' with hd
        · exact ⟨j, Ne.symm hkj, hp, Or.inr ⟨⟨k, j, hmv', hd.1, hd.2⟩, hd.2.le⟩⟩
        · exact absurd rfl hk'
      · exact absurd ((congrFun hst k).trans (Lin28.moveV_of_ne _ hki hkj)) hk

/-- **A compression divides the product of all heights by more than `4`.** -/
lemma comp_dropN {c c' : CfgN B φ} {i j : Fin n} (hmv : MoveStep c.base c'.base i j)
    (hd : bil (cartan B) (c.st.1 j) (c.st.1 i) = 2 ∧ ev φ (c.st.1 j) < 2 * ev φ (c.st.1 i)) :
    4 * ∏ k, ev φ (c'.st.1 k) ≤ ∏ k, ev φ (c.st.1 k) := by
  obtain ⟨⟨hij, hp, hlt⟩, hth, hst⟩ := hmv
  simp only [CfgN.base] at hp hlt hth hst
  have hi' : c'.st.1 i = (macroNew B φ (c.st.1 i) (c.st.1 j)).1 := by
    rw [congrFun hst i, Lin28.moveV_fst _ hij]
  have hj' : c'.st.1 j = (macroNew B φ (c.st.1 i) (c.st.1 j)).2 := by
    rw [congrFun hst j, Lin28.moveV_snd]
  have hoth : ∀ k ∈ (univ.erase i).erase j, ev φ (c'.st.1 k) = ev φ (c.st.1 k) := by
    intro k hk
    obtain ⟨hkj, hk'⟩ := mem_erase.1 hk
    obtain ⟨hki, -⟩ := mem_erase.1 hk'
    rw [congrFun hst k, Lin28.moveV_of_ne _ hki hkj]
  have e := ev_macro_div (φ := φ) (x := c.st.1 i) (y := c.st.1 j)
  have hm : macroNew B φ (c.st.1 i) (c.st.1 j) =
      (c.st.1 i - divK φ (c.st.1 i) (c.st.1 j) • (c.st.1 j - c.st.1 i),
        (c.st.1 j - c.st.1 i) - (c.st.1 i - divK φ (c.st.1 i) (c.st.1 j) • (c.st.1 j - c.st.1 i))) := by
    unfold macroNew; rw [if_pos hd]
  have hc := Lin28.compression_height (Lin28.ev_pos c.st i) hlt hd.2
  simp only at hc
  obtain ⟨-, -, h4, -, -⟩ := hc
  have key : 4 * ev φ (c'.st.1 i) * ev φ (c'.st.1 j) < ev φ (c.st.1 i) * ev φ (c.st.1 j) := by
    rw [hi', hj', hm, e.1, e.2]
    unfold divK
    rw [ev_sub']
    linarith
  rw [prod_pair hij, prod_pair (f := fun k => ev φ (c.st.1 k)) hij, prod_congr rfl hoth]
  have hR : 0 ≤ ∏ k ∈ (univ.erase i).erase j, ev φ (c.st.1 k) :=
    prod_nonneg fun k _ => (Lin28.ev_pos _ k).le
  nlinarith

/-- **The hypotheses of Lemma 3.1 hold on every window of a run.** -/
theorem causalHypN_of_run {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) {t₀ t₁ : ℕ} (h1T : t₁ ≤ T) :
    CausalHypN (rootsN g) (ev φ) (fun x y => 0 < bil (cartan B) x y) (CompN g) t₀ t₁ where
  pos := fun t _ _ k => Lin28.ev_pos (g t).st k
  mono := fun t _ h1 k => step_ht_leN hs (hrun t (by omega)) k
  partner := fun t _ h1 i hi => by
    obtain ⟨j, hji, hp, hle⟩ := step_partnerN hs (hrun t (by omega)) i hi
    exact ⟨j, hji, hp, hle⟩
  comp_drop := fun t _ _ hC => by
    obtain ⟨i, j, hmv, hd1, hd2⟩ := hC
    exact comp_dropN hs hmv ⟨hd1, hd2⟩

/-- **Lemma 3.1 along a run of the batched strategy.** If the positions of `S` pairwise pair non-positively at
`t₀`, every position outside `S` has height `≥ H/2` at `t₀`, and `i ∈ S` changes in `[t₀, t₁)`, then
`log₂(H / h_i(t₀)) ≤ 1 + 2(L(t₀) − L(t₁))`, `L(t) = Σ_k log₂(h_k(t)/h_min)`. -/
theorem causal_chain_stateN {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) {t₀ t₁ : ℕ} (h1T : t₁ ≤ T)
    (S : Finset (Fin n)) (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → pr (g t₀).st a b ≤ 0) (H : ℝ) (hH : 0 < H)
    (hout : ∀ k ∉ S, H / 2 ≤ ev φ ((g t₀).st.1 k)) (i : Fin n) (hiS : i ∈ S)
    (hch : ∃ t, t₀ ≤ t ∧ t < t₁ ∧ (g (t + 1)).st.1 i ≠ (g t).st.1 i) :
    Real.logb 2 (H / ev φ ((g t₀).st.1 i)) ≤
      1 + 2 * (Lin28.heightPot (rootsN g) (ev φ) hmin t₀ - Lin28.heightPot (rootsN g) (ev φ) hmin t₁) :=
  causal_chain_N (causalHypN_of_run hs hrun h1T) S (fun a ha b hb hab hp => by
      have := hS a ha b hb hab; unfold pr at this; exact absurd hp (not_lt.2 this))
    H hH hout i hiS hch hmin hs.hm

end QuiverMutation.LinN

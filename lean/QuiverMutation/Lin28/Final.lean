import QuiverMutation.Lin28.Strategy
import QuiverMutation.Lin28.Count
import QuiverMutation.Lin28.LocalWired

/-!
# Lin28 §5–§10: the pattern potential along a run, and the final count

Prover log 28 §5–§10 on runs of the strategy of `Lin28/Strategy.lean`, with the local layer
(`Lin28/Local*.lean`, the wired versions in `LocalWired.lean`).

**The potential of a pair** `(ℓ, K)` at a state `Γ`: `F = F_K(P_K(γ_ℓ))` (`Fpot`), with the witness weights
`v` chosen from the Gram matrix of the roots at `K` (`vK`), so that `F` is a function of the state.

* `pivot_unique`: a firing determines its pivot.
* `step_obtuse`: the pivot of a Euclidean step is obtuse to every position of a lower bin.
* `pot_step` (§5.1, §5.3, §5.4): if the roots at `K` do not move, `K` lies in lower bins than `ℓ`, and `ℓ ∉ K`,
  then one step raises `F` by at most `incE`: `0` for a firing, and `12 + log₂(h_old/h_new)` for a Euclidean
  step.
-/

namespace QuiverMutation.Lin28

open Matrix Kac Accel Finset

set_option linter.unusedSectionVars false

variable {n : ℕ} {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

/-! ### The potential of a pair -/

section Pot

/-- The full Gram matrix of a state. -/
def gramF (Γ : St B φ) : Matrix (Fin n) (Fin n) ℤ := fun i j => pr Γ i j

/-- The Gram matrix of the roots at `K` (zero outside `K × K`). -/
def gK (Γ : St B φ) (K : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i ∈ K ∧ j ∈ K then pr Γ i j else 0

open Classical in
/-- The witness weights of the pattern `K` at `Γ` (a function of the roots at `K` only). -/
noncomputable def vK (Γ : St B φ) (K : Finset (Fin n)) : Fin n → ℤ :=
  if h : ∃ v, PatOK (gK Γ K) K v then Classical.choose h else 0

/-- **The potential** `F_K(P_K(γ_ℓ))` of the pair `(ℓ, K)` at `Γ`. -/
noncomputable def Fpot (Γ : St B φ) (K : Finset (Fin n)) (ℓ : Fin n) : ℝ :=
  FK (PK K (vK Γ K) (pairs B Γ.1 (Γ.1 ℓ)))

open Classical in
/-- The allowed increase of the potential at a step: `12 + log₂(h_old/h_new)` at a Euclidean step. -/
noncomputable def incE (c c' : Cfg B φ) (ℓ : Fin n) : ℝ :=
  if ∃ i j, MoveStep c c' i j then 12 + Real.logb 2 (ev φ (c.st.1 ℓ) / ev φ (c'.st.1 ℓ)) else 0

lemma patOK_congr {G G' : Matrix (Fin n) (Fin n) ℤ} {K : Finset (Fin n)} {v : Fin n → ℤ}
    (h : ∀ i ∈ K, ∀ j ∈ K, G i j = G' i j) (hp : PatOK G K v) : PatOK G' K v := by
  refine ⟨fun i hi => (h i hi i hi) ▸ hp.diag i hi, fun i hi j hj hij => (h i hi j hj) ▸ hp.off i hi j hj hij,
    ⟨hp.wit.pos, hp.wit.le, fun j hj => ?_⟩, hp.card⟩
  have := hp.wit.col j hj
  rwa [sum_congr rfl fun i hi => by rw [h i hi j hj]] at this

lemma PK_congr {K : Finset (Fin n)} {v p q : Fin n → ℤ} (h : ∀ i ∈ K, p i = q i) : PK K v p = PK K v q :=
  sum_congr rfl fun i hi => by rw [h i hi]

lemma gK_congr {Γ Γ' : St B φ} {K : Finset (Fin n)} (h : ∀ k ∈ K, Γ'.1 k = Γ.1 k) : gK Γ' K = gK Γ K := by
  funext i j
  unfold gK pr
  split_ifs with hij
  · rw [h i hij.1, h j hij.2]
  · rfl

lemma vK_congr {Γ Γ' : St B φ} {K : Finset (Fin n)} (h : ∀ k ∈ K, Γ'.1 k = Γ.1 k) : vK Γ' K = vK Γ K := by
  unfold vK; rw [gK_congr h]

lemma PK_pairs_congr {σ σ' : Fin n → Vec n} {K : Finset (Fin n)} (v : Fin n → ℤ) (h : ∀ k ∈ K, σ' k = σ k)
    (y : Vec n) : PK K v (pairs B σ' y) = PK K v (pairs B σ y) :=
  PK_congr fun i hi => by simp only [pairs, h i hi]

lemma Fpot_eq {Γ Γ' : St B φ} {K : Finset (Fin n)} {ℓ : Fin n} (h : ∀ k ∈ K, Γ'.1 k = Γ.1 k) :
    Fpot Γ' K ℓ = FK (PK K (vK Γ K) (pairs B Γ.1 (Γ'.1 ℓ))) := by
  unfold Fpot; rw [vK_congr h, PK_pairs_congr _ h]

lemma incE_nonneg (hs : Setting B φ w0 hmin) {c c' : Cfg B φ} (h : LStep hmin c c') (ℓ : Fin n) :
    0 ≤ incE c c' ℓ := by
  unfold incE
  split_ifs
  · have h1 := step_ht_le hs h ℓ
    have h2 : 1 ≤ ev φ (c.st.1 ℓ) / ev φ (c'.st.1 ℓ) := by rw [one_le_div (ev_pos _ ℓ)]; exact h1
    have := Real.logb_nonneg one_lt_two h2
    linarith
  · exact le_rfl

end Pot

/-! ### Single steps -/

section Steps

variable (hs : Setting B φ w0 hmin)
include hs

lemma bil_self_two (Γ : St B φ) (k : Fin n) : bil (cartan B) (Γ.1 k) (Γ.1 k) = 2 :=
  (Γ.2.pos k).1.bil_self (isCartanLike_cartan hs.skew)

/-- **A firing determines its pivot.** -/
lemma pivot_unique {c c' : Cfg B φ} {y τ τ' : Fin n} (h1 : FireStep c c' y τ) (h2 : FireStep c c' y τ') :
    τ = τ' := by
  by_contra hne
  obtain ⟨-, hp1, -, hst1⟩ := h1
  obtain ⟨-, hp2, -, hst2⟩ := h2
  have e : pr c.st y τ • c.st.1 τ = pr c.st y τ' • c.st.1 τ' := by
    have := congrFun (hst1.symm.trans hst2) y
    rw [fireV_self, fireV_self] at this
    exact sub_right_injective this
  have hb : ∀ (a : ℤ) (x : Vec n), bil (cartan B) (a • x) (a • x) = a * a * bil (cartan B) x x := by
    intro a x; simp only [bil, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  have hsq := congrArg (fun z => bil (cartan B) z z) e
  simp only [hb, bil_self_two hs] at hsq
  have hpp : pr c.st y τ = pr c.st y τ' := by nlinarith
  rw [hpp] at e
  have := smul_right_injective (Vec n) (show pr c.st y τ' ≠ 0 by omega) e
  exact ne_of_unimod c.st.2.unimod hne this

/-- **Every step**, with the obtuseness of the pivot of a Euclidean step to the lower bins. -/
lemma step_cases {c c' : Cfg B φ} (h : LStep hmin c c') :
    (∃ y σ, FoldRoot hmin c.st y ∧ bin hmin c.st σ < bin hmin c.st y ∧ FireStep c c' y σ) ∨
      ∃ i j, MoveStep c c' i j ∧ ∀ k, bin hmin c.st k < bin hmin c.st j → k ≠ i → pr c.st i k ≤ 0 := by
  rcases h with ⟨hfr, hb, hth, hst, -, -⟩ | ⟨hfr, hnb, -, -, hbin, hp, hst, -⟩ |
    ⟨hfr, hnb, -, hbin, hp, -, hst, -⟩ | ⟨hcl, hnoBad, hij, hbij, hp, hlt, hth, hst, -, -⟩
  · refine Or.inr ⟨_, _, blocked_move hs hb hth hst, fun k hk hki => ?_⟩
    exact clean_obtuse hs c.st hfr.2.1 hb.1 hk (Ne.symm hki)
  · exact Or.inl ⟨_, _, hfr, hbin, fire_of_noblock hs hnb hbin hp hst⟩
  · exact Or.inl ⟨_, _, hfr, hbin, fire_of_noblock hs hnb hbin hp hst⟩
  · refine Or.inr ⟨_, _, ⟨⟨hij, hp, hlt⟩, hth, hst⟩, fun k hk hki => ?_⟩
    by_contra hpos; push Not at hpos
    exact hnoBad _ hbij ⟨k, hbij ▸ hk, hpos⟩

/-- `P_K` of a pivot obtuse to `K`, or in `K`, is negative or zero. -/
lemma PK_pivot_nonpos {Γ : St B φ} {K : Finset (Fin n)} {v : Fin n → ℤ} (hv : PatOK (gK Γ K) K v) {i : Fin n}
    (hob : i ∉ K → ∀ k ∈ K, pr Γ i k ≤ 0) : PK K v (pairs B Γ.1 (Γ.1 i)) ≤ 0 := by
  by_cases hi : i ∈ K
  · have hcol := hv.wit.col i hi
    have e : PK K v (pairs B Γ.1 (Γ.1 i)) = ∑ k ∈ K, v k * gK Γ K k i := by
      refine sum_congr rfl fun k hk => ?_
      simp only [pairs, gK, if_pos (And.intro hk hi), pr]
      rw [bil_comm (isCartanLike_cartan hs.skew)]
    rw [e]; omega
  · refine sum_nonpos fun k hk => ?_
    have h1 := hob hi k hk
    have h2 := hv.wit.pos k hk
    simp only [pairs]
    unfold pr at h1
    nlinarith

omit hs in
lemma PK_sub_smul_pairs (σ : Fin n → Vec n) (K : Finset (Fin n)) (v : Fin n → ℤ) (y x : Vec n) (a : ℤ) :
    PK K v (pairs B σ (y - a • x)) = PK K v (pairs B σ y) - a * PK K v (pairs B σ x) := by
  rw [PK_pairs, PK_pairs, PK_pairs, bil_sub_smul_left]

/-- **One step of the potential** (log 28 §5.1, §5.3, §5.4). -/
theorem pot_step {c c' : Cfg B φ} (h : LStep hmin c c') {ℓ : Fin n} {K : Finset (Fin n)} (hK : K.Nonempty)
    (hℓK : ℓ ∉ K) (hfix : ∀ k ∈ K, c'.st.1 k = c.st.1 k)
    (hlow : ∀ k ∈ K, bin hmin c.st k < bin hmin c.st ℓ) (hv : PatOK (gK c.st K) K (vK c.st K)) :
    Fpot c'.st K ℓ ≤ Fpot c.st K ℓ + incE c c' ℓ := by
  have hS := isCartanLike_cartan hs.skew
  set Γ := c.st with hΓ
  set v := vK Γ K with hvdef
  have hinc := incE_nonneg hs h ℓ
  have hF' := Fpot_eq (K := K) (ℓ := ℓ) hfix
  rw [← hvdef] at hF'
  have hF : Fpot Γ K ℓ = FK (PK K v (pairs B Γ.1 (Γ.1 ℓ))) := rfl
  have hR : PatRoots B φ Γ.1 (gramF Γ) K := ⟨fun i _ => Γ.2.pos i, fun i _ j _ => rfl⟩
  have hvF : PatOK (gramF Γ) K v := patOK_congr (fun i hi j hj => by simp [gK, gramF, hi, hj]) hv
  rcases step_cases hs h with ⟨y, σ, hfr, hbin, hf⟩ | ⟨i, j, hmv, hob⟩
  · -- a firing
    rw [← hΓ] at hfr hbin
    by_cases hy : y = ℓ
    · subst hy
      have hst := hf.2.2.2
      have e : c'.st.1 y = Γ.1 y - pr Γ y σ • Γ.1 σ := by rw [hst, fireV_self]
      have hσ : PK K v (pairs B Γ.1 (Γ.1 σ)) ≤ 0 := by
        refine PK_pivot_nonpos hs hv fun _ k hk => ?_
        have hσk : σ ≠ k := fun h' => by subst h'; contradiction
        exact clean_obtuse hs Γ hfr.2.1 hbin (hlow k hk) hσk
      have hmono : PK K v (pairs B Γ.1 (Γ.1 y)) ≤ PK K v (pairs B Γ.1 (c'.st.1 y)) := by
        rw [e, PK_sub_smul_pairs]
        have := hf.2.1
        nlinarith
      rw [hF', hF]
      linarith [FK_anti hmono]
    · have e : c'.st.1 ℓ = Γ.1 ℓ := by rw [hf.2.2.2, fireV_of_ne _ (Ne.symm hy)]
      rw [hF', hF, e]; linarith
  · -- a Euclidean step
    obtain ⟨⟨hij, hp, hlt⟩, hth, hst⟩ := hmv
    rw [← hΓ] at hp hlt hth hst hob
    have hincE : incE c c' ℓ = 12 + Real.logb 2 (ev φ (Γ.1 ℓ) / ev φ (c'.st.1 ℓ)) := by
      unfold incE; rw [if_pos ⟨i, j, ⟨hij, hp, hlt⟩, hth, hst⟩]
    have hlog : 0 ≤ Real.logb 2 (ev φ (Γ.1 ℓ) / ev φ (c'.st.1 ℓ)) := by
      have h1 := step_ht_le hs h ℓ
      exact Real.logb_nonneg one_lt_two (by rw [one_le_div (ev_pos _ ℓ)]; exact h1)
    have hxP := Γ.2.pos i
    have hyP := Γ.2.pos j
    have hne : Γ.1 i ≠ Γ.1 j := ne_of_unimod Γ.2.unimod hij
    have hα : 0 < bil (cartan B) (Γ.1 j) (Γ.1 i) := by rw [bil_comm hS]; exact hp
    -- `P_K` of the pivot
    have hPx : j = ℓ → PK K v (pairs B Γ.1 (Γ.1 i)) ≤ 0 := by
      intro hjℓ
      refine PK_pivot_nonpos hs hv fun hiK k hk => ?_
      exact hob k (hjℓ ▸ hlow k hk) (fun h' => hiK (h' ▸ hk))
    rw [hF', hF, hincE]
    by_cases hℓj : ℓ = j
    · have hc' : c'.st.1 ℓ = (macroNew B φ (Γ.1 i) (Γ.1 j)).2 := by rw [hst, hℓj, moveV_snd]
      have hPx' := hPx hℓj.symm
      rw [hℓj] at hc' hlog ⊢
      by_cases hd : bil (cartan B) (Γ.1 j) (Γ.1 i) = 2 ∧ ev φ (Γ.1 j) < 2 * ev φ (Γ.1 i)
      · -- compression, the tall position
        have hm : macroNew B φ (Γ.1 i) (Γ.1 j) = (Γ.1 i - divK φ (Γ.1 i) (Γ.1 j) • (Γ.1 j - Γ.1 i),
            (Γ.1 j - Γ.1 i) - (Γ.1 i - divK φ (Γ.1 i) (Γ.1 j) • (Γ.1 j - Γ.1 i))) := by
          unfold macroNew; rw [if_pos hd]
        rw [hm] at hc'
        have hc := compression_height hxP.2 hlt hd.2
        simp only at hc
        obtain ⟨-, -, -, hk1, hratio⟩ := hc
        have hk1' : (1 : ℤ) ≤ divK φ (Γ.1 i) (Γ.1 j) := by unfold divK; rw [ev_sub']; exact hk1
        have hk0 : (0 : ℤ) ≤ divK φ (Γ.1 i) (Γ.1 j) := by omega
        have hevb : ev φ (c'.st.1 j) = (divK φ (Γ.1 i) (Γ.1 j) + 1) * (ev φ (Γ.1 j) - ev φ (Γ.1 i)) -
            ev φ (Γ.1 i) := by
          rw [hc']; simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]; ring
        have hkδ : ((divK φ (Γ.1 i) (Γ.1 j) : ℝ) + 1) * ((divK φ (Γ.1 i) (Γ.1 j) + 1) *
            (ev φ (Γ.1 j) - ev φ (Γ.1 i)) - ev φ (Γ.1 i)) ≤ ev φ (Γ.1 j) := by
          unfold divK; rw [ev_sub']; exact hratio
        have hr : (divK φ (Γ.1 i) (Γ.1 j) : ℝ) + 1 ≤ ev φ (Γ.1 j) / ev φ (c'.st.1 j) := by
          rw [le_div_iff₀ (ev_pos _ j), hevb]; exact hkδ
        have hlin : PK K v (pairs B Γ.1 (c'.st.1 j)) =
            (divK φ (Γ.1 i) (Γ.1 j) + 1) * PK K v (pairs B Γ.1 (Γ.1 j)) -
              (divK φ (Γ.1 i) (Γ.1 j) + 2) * PK K v (pairs B Γ.1 (Γ.1 i)) := by
          rw [hc', PK_pairs, PK_pairs, PK_pairs]
          simp only [bil, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
        have key := FK_compression_tall (Py := PK K v (pairs B Γ.1 (Γ.1 j))) hk0 hPx' hr
        rw [hlin]
        linarith
      · have hm : macroNew B φ (Γ.1 i) (Γ.1 j) =
            (Γ.1 i, normPos φ (Γ.1 j - bil (cartan B) (Γ.1 j) (Γ.1 i) • Γ.1 i)) := by
          unfold macroNew; rw [if_neg hd]
        rw [hm] at hc'
        have hev : ev φ (Γ.1 j - bil (cartan B) (Γ.1 j) (Γ.1 i) • Γ.1 i) =
            ev φ (Γ.1 j) - bil (cartan B) (Γ.1 j) (Γ.1 i) * ev φ (Γ.1 i) := by
          simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
        by_cases hneg : ev φ (Γ.1 j - bil (cartan B) (Γ.1 j) (Γ.1 i) • Γ.1 i) < 0
        · -- sign reversal
          have hc'' : c'.st.1 j = bil (cartan B) (Γ.1 j) (Γ.1 i) • Γ.1 i - Γ.1 j := by
            rw [hc']; unfold normPos; rw [if_pos hneg, neg_sub]
          have hα3 : 3 ≤ bil (cartan B) (Γ.1 j) (Γ.1 i) := by
            by_contra h3
            have : bil (cartan B) (Γ.1 j) (Γ.1 i) = 1 ∨ bil (cartan B) (Γ.1 j) (Γ.1 i) = 2 := by omega
            rcases this with h1 | h2
            · rw [hev, h1] at hneg; push_cast at hneg; linarith
            · rw [hev, h2] at hneg; push_cast at hneg; exact hd ⟨h2, by linarith⟩
          have hpos' : 0 < ev φ (bil (cartan B) (Γ.1 j) (Γ.1 i) • Γ.1 i - Γ.1 j) := by
            rw [← hc'']; exact ev_pos _ j
          have key := FK_sign_reversal_wired hs.skew hs.w hs.pos hvF hR hK hxP hyP hne hα3 hlt hpos'
          rw [← hc''] at key
          linarith
        · -- a plain move: `P_K` does not decrease
          have hc'' : c'.st.1 j = Γ.1 j - bil (cartan B) (Γ.1 j) (Γ.1 i) • Γ.1 i := by
            rw [hc']; unfold normPos; rw [if_neg hneg]
          have hmono : PK K v (pairs B Γ.1 (Γ.1 j)) ≤ PK K v (pairs B Γ.1 (c'.st.1 j)) := by
            rw [hc'', PK_sub_smul_pairs]; nlinarith
          linarith [FK_anti hmono]
    · by_cases hℓi : ℓ = i
      · have hc' : c'.st.1 ℓ = (macroNew B φ (Γ.1 i) (Γ.1 j)).1 := by rw [hst, hℓi, moveV_fst _ hij]
        rw [hℓi] at hc' hlog ⊢
        by_cases hd : bil (cartan B) (Γ.1 j) (Γ.1 i) = 2 ∧ ev φ (Γ.1 j) < 2 * ev φ (Γ.1 i)
        · -- compression, the short position
          have hm : (macroNew B φ (Γ.1 i) (Γ.1 j)).1 = Γ.1 i - divK φ (Γ.1 i) (Γ.1 j) • (Γ.1 j - Γ.1 i) := by
            unfold macroNew; rw [if_pos hd]
          rw [hm] at hc'
          have hk0 : (0 : ℤ) ≤ divK φ (Γ.1 i) (Γ.1 j) := by
            unfold divK
            exact Int.floor_nonneg.2 (div_nonneg hxP.2.le (by rw [ev_sub']; linarith))
          have key := FK_compression_short_wired hs.skew hs.w hs.pos hvF hR hK hxP hyP hne hd.1 hlt hk0
          rw [← hc'] at key
          linarith
        · have hm : (macroNew B φ (Γ.1 i) (Γ.1 j)).1 = Γ.1 i := by unfold macroNew; rw [if_neg hd]
          rw [hm] at hc'
          rw [hc'] at hlog ⊢; linarith
      · have e : c'.st.1 ℓ = Γ.1 ℓ := by rw [hst, moveV_of_ne _ hℓi hℓj]
        rw [e] at hlog ⊢; linarith

end Steps

end QuiverMutation.Lin28

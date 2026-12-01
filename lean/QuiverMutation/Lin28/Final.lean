import QuiverMutation.Lin28.Strategy
import QuiverMutation.Lin28.Count
import QuiverMutation.Lin28.LocalWired

/-!
# Lin28 §5–§10: the pattern potential along a run, and the final count

Prover log 28 §5–§10 on runs of the strategy of `Lin28/Strategy.lean`, using the local layer (`Lin28/Local*.lean`,
in its wired form `LocalWired.lean`, which needs no inputs beyond the descent setting).

**The potential of a pair** `(ℓ, K)` at a state `Γ`: `F = F_K(P_K(γ_ℓ))` (`Fpot`), with the witness weights `v`
chosen from the Gram matrix of the roots at `K` (`vK`), so that `F` is a function of the state.

* `pot_step` (§5.1, §5.3, §5.4): if the roots at `K` do not move, `K` lies in lower bins than `ℓ ∉ K`, one step
  raises `F` by at most `incE`: `0` for a firing, `12 + log₂(h_old/h_new)` for a Euclidean step.
* `reset_pattern`, `pattAt`, `Charged`, `charged_props` (§2): the connected pattern charged with a reset.
* `krun_of_firings`: a stretch of firings, seen from a fixed pattern, is a `KRun` of the local layer.
* `phase_contract` (§3): along the phase of a reset, `F` drops by `1/7200`.
* `window_amp` (§4): after the central phase of `2|K|−1` consecutive resets without breaks or Euclidean steps,
  `F ≤ 21 + log₂ R`.
* `episode_start_ratio` (§6–§7): the causal chain bounds the episode ratio at every episode start.
* `pair_bound` (§7–§8): at most `10⁶(n+1)²(X+1)` resets are charged to one pair.
* `resets_bound`, `macro_count` (§9): at most `10⁷(n+1)¹³(X+1)` completed resets, and at most
  `10¹³ n¹⁷ (X+1)` macro-steps (PSD-macro selections and Euclidean macro-moves) in every run.
* `lin28_main`, `lin28_main_simple` (§10): from every state the strategy halts at `Π_φ` within that many
  macro-steps.

A *macro-step* here is a selection step (which with the following `macroFire` steps forms one PSD macro,
`Accel.MacroUG`) or a Euclidean macro-move: the currency of `Accel.accel_run_poly`. Executing a PSD macro with the
four primitive macro-step types is the PSD folding tool (F) of the prompt, not formalized here.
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

/-! ### The pattern charged with a reset -/

section Pattern

/-- The properties of the pattern charged with a reset of `y` with tested set `P`. -/
def PattProps (Γ : St B φ) (hmin : ℝ) (y : Fin n) (P K : Finset (Fin n)) : Prop :=
  K ⊆ P ∧ K ⊆ low hmin Γ y ∧ K.Nonempty ∧ K.card ≤ 10 ∧ (∃ v, UGCharge.Witness (gramF Γ) K v 231) ∧
    ∀ istar ∈ K, ∃ d nb, ConnData (gramF Γ) K istar d nb

open Classical in
/-- **The pattern charged with a reset** (log 28 §2): a connected witness `K ⊆ I₀ ∪ {σ}` given by the pattern
lemma. -/
noncomputable def pattAt (Γ : St B φ) (hmin : ℝ) (y : Fin n) (P : Finset (Fin n)) : Finset (Fin n) :=
  if h : ∃ K, PattProps Γ hmin y P K then Classical.choose h else ∅

/-- A completed reset at `t` is charged to the pair `(ℓ, K)`. -/
def Charged (hmin : ℝ) (g : ℕ → Cfg B φ) (t : ℕ) (ℓ : Fin n) (K : Finset (Fin n)) : Prop :=
  ∃ σ, ResetAt hmin g t ℓ σ ∧ pattAt (g t).st hmin ℓ (insert σ (I0 (g t) ℓ)) = K

variable (hs : Setting B φ w0 hmin)
include hs

/-- **The pattern lemma at a reset**, with a connected witness. -/
theorem reset_pattern (Γ : St B φ) (y : Fin n) (hcl : Clean hmin Γ (bin hmin Γ y)) (P : Finset (Fin n))
    (hP : ¬ PSDsel hmin Γ y P) : ∃ K, PattProps Γ hmin y P K := by
  classical
  set S := low hmin Γ y with hSdef
  have hSob : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → bil (cartan B) (Γ.1 a) (Γ.1 b) ≤ 0 := fun a ha b hb hab =>
    clean_obtuse hs Γ hcl (mem_filter.1 ha).2 (mem_filter.1 hb).2 hab
  obtain ⟨K₀, hK₀P, hK₀ne, hK₀card, v₀, hv₀⟩ := pat_gram hs.skew Γ S hSob (P.subtype (· ∈ S)) hP
  set K₁ : Finset (Fin n) := K₀.map (Function.Embedding.subtype _) with hK₁
  let v₁ : Fin n → ℤ := fun i => if h : i ∈ S then v₀ ⟨i, h⟩ else 0
  have hK₁S : K₁ ⊆ S := by
    intro i hi; obtain ⟨k, -, rfl⟩ := mem_map.1 hi; exact k.2
  have hK₁P : K₁ ⊆ P := by
    intro i hi; obtain ⟨k, hk, rfl⟩ := mem_map.1 hi
    exact (mem_subtype.1 (hK₀P hk))
  have hv₁ : ∀ k : S, v₁ k = v₀ k := fun k => by simp [v₁, k.2]
  have hw₁ : UGCharge.Witness (gramF Γ) K₁ v₁ 231 := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := mem_map.1 hi; rw [Function.Embedding.coe_subtype, hv₁]; exact hv₀.pos k hk
    · obtain ⟨k, hk, rfl⟩ := mem_map.1 hi; rw [Function.Embedding.coe_subtype, hv₁]; exact hv₀.le k hk
    · obtain ⟨k', hk', rfl⟩ := mem_map.1 hj
      rw [hK₁, sum_map]
      have := hv₀.col k' hk'
      convert this using 2 with k hk
      rw [Function.Embedding.coe_subtype, hv₁]; rfl
  obtain ⟨K, hKK₁, hKne, hKw, hKconn⟩ := exists_conn_witness (gramF Γ) (K := K₁)
    (fun i _ j _ => pr_comm hs Γ i j)
    (fun i hi j hj hij => clean_obtuse hs Γ hcl (mem_filter.1 (hK₁S hi)).2 (mem_filter.1 (hK₁S hj)).2 hij)
    hw₁ (hK₀ne.map)
  refine ⟨K, hKK₁.trans hK₁P, hKK₁.trans hK₁S, hKne, ?_, ⟨v₁, hKw⟩, hKconn⟩
  calc K.card ≤ K₁.card := card_le_card hKK₁
    _ = K₀.card := card_map _
    _ ≤ 10 := hK₀card

lemma pattAt_props {Γ : St B φ} {y : Fin n} (hcl : Clean hmin Γ (bin hmin Γ y)) {P : Finset (Fin n)}
    (hP : ¬ PSDsel hmin Γ y P) : PattProps Γ hmin y P (pattAt Γ hmin y P) := by
  have h := reset_pattern hs Γ y hcl P hP
  unfold pattAt; rw [dif_pos h]; exact Classical.choose_spec h

/-- `PatOK` for the chosen weights, from any witness of an obtuse pattern of state roots. -/
lemma patOK_vK {Γ : St B φ} {K : Finset (Fin n)} (hK10 : K.card ≤ 10)
    (hw : ∃ v, UGCharge.Witness (gramF Γ) K v 231) (hob : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → pr Γ i j ≤ 0) :
    PatOK (gK Γ K) K (vK Γ K) := by
  have hex : ∃ v, PatOK (gK Γ K) K v := by
    obtain ⟨v, hv⟩ := hw
    refine ⟨v, patOK_congr (G := gramF Γ) (fun i hi j hj => by simp [gK, gramF, hi, hj])
      ⟨fun i _ => bil_self_two hs Γ i, hob, hv, hK10⟩⟩
  unfold vK; rw [dif_pos hex]; exact Classical.choose_spec hex

/-- **The facts at a charged reset.** -/
theorem charged_props {g : ℕ → Cfg B φ} {t : ℕ} {ℓ : Fin n} {K : Finset (Fin n)}
    (hc : Charged hmin g t ℓ K) :
    ∃ σ, ResetAt hmin g t ℓ σ ∧ K ⊆ insert σ (I0 (g t) ℓ) ∧ (∀ k ∈ K, bin hmin (g t).st k < bin hmin (g t).st ℓ) ∧
      K.Nonempty ∧ K.card ≤ 10 ∧ ℓ ∉ K ∧ PatOK (gK (g t).st K) K (vK (g t).st K) ∧
      ∀ istar ∈ K, ∃ d nb, ConnData (gramF (g t).st) K istar d nb := by
  obtain ⟨σ, hr, hK⟩ := hc
  have hcl := hr.1.1.2.1
  have hpp := pattAt_props hs hcl hr.2.2.1
  rw [hK] at hpp
  obtain ⟨hKP, hKlow, hKne, hK10, hw, hconn⟩ := hpp
  have hlow : ∀ k ∈ K, bin hmin (g t).st k < bin hmin (g t).st ℓ := fun k hk => (mem_filter.1 (hKlow hk)).2
  refine ⟨σ, hr, hKP, hlow, hKne, hK10, fun h => lt_irrefl _ (hlow ℓ h), ?_, hconn⟩
  exact patOK_vK hs hK10 hw fun i hi j hj hij => clean_obtuse hs _ hcl (hlow i hi) (hlow j hj) hij

end Pattern

/-! ### Runs of firings seen from a pattern -/

section KRunSec

open Classical

/-- The pairings of the tracked root with a fixed family `σ₀`. -/
noncomputable def ppair (g : ℕ → Cfg B φ) (σ₀ : Fin n → Vec n) (ℓ : Fin n) (u : ℕ) : Fin n → ℤ :=
  pairs B σ₀ ((g u).st.1 ℓ)

/-- The pattern node fired at step `u`, if any. -/
noncomputable def jjK (hmin : ℝ) (g : ℕ → Cfg B φ) (ℓ : Fin n) (K : Finset (Fin n)) (u : ℕ) : Option (Fin n) :=
  if h : ∃ σ ∈ K, FireAt hmin g u ℓ σ then some (Classical.choose h) else none

/-- The amplitude of step `u` (`1` if `ℓ` does not fire). -/
noncomputable def aaK (hmin : ℝ) (g : ℕ → Cfg B φ) (ℓ : Fin n) (u : ℕ) : ℤ :=
  if h : ∃ σ, FireAt hmin g u ℓ σ then pr (g u).st ℓ (Classical.choose h) else 1

variable (hs : Setting B φ w0 hmin)
include hs

lemma jjK_of_fire {g : ℕ → Cfg B φ} {u : ℕ} {ℓ : Fin n} {K : Finset (Fin n)} {τ : Fin n} (hτK : τ ∈ K)
    (hf : FireAt hmin g u ℓ τ) : jjK hmin g ℓ K u = some τ := by
  have h : ∃ σ ∈ K, FireAt hmin g u ℓ σ := ⟨τ, hτK, hf⟩
  unfold jjK; rw [dif_pos h]
  congr 1
  exact pivot_unique hs (Classical.choose_spec h).2.2.2 hf.2.2

lemma aaK_of_fire {g : ℕ → Cfg B φ} {u : ℕ} {ℓ : Fin n} {τ : Fin n} (hf : FireAt hmin g u ℓ τ) :
    aaK hmin g ℓ u = pr (g u).st ℓ τ := by
  have h : ∃ σ, FireAt hmin g u ℓ σ := ⟨τ, hf⟩
  unfold aaK; rw [dif_pos h]
  rw [pivot_unique hs (Classical.choose_spec h).2.2 hf.2.2]

/-- **A stretch of firings, seen from a fixed pattern, is a `KRun`.** Every step of `[s, e)` fires some fold
root; the roots at `K` equal `σ₀` throughout; `K` lies in lower bins than `ℓ ∉ K`. -/
theorem krun_of_firings {g : ℕ → Cfg B φ} {s e : ℕ} {ℓ : Fin n} {K : Finset (Fin n)} {σ₀ : Fin n → Vec n}
    (hfix : ∀ u, s ≤ u → u ≤ e → ∀ k ∈ K, (g u).st.1 k = σ₀ k)
    (hfire : ∀ u, s ≤ u → u < e → ∃ y σ, FoldRoot hmin (g u).st y ∧ bin hmin (g u).st σ < bin hmin (g u).st y ∧
      FireStep (g u) (g (u + 1)) y σ)
    (hlow : ∀ u, s ≤ u → u < e → ∀ k ∈ K, bin hmin (g u).st k < bin hmin (g u).st ℓ) (hℓK : ℓ ∉ K) :
    KRun (fun i j => bil (cartan B) (σ₀ i) (σ₀ j)) K (ppair g σ₀ ℓ) (jjK hmin g ℓ K) (aaK hmin g ℓ) s e := by
  have hS := isCartanLike_cartan hs.skew
  refine ⟨fun u h1 h2 => ?_, fun u h1 h2 j hj => ?_, fun u h1 h2 hj => ?_⟩
  · by_cases hex : ∃ σ, FireAt hmin g u ℓ σ
    · obtain ⟨τ, hτ⟩ := hex
      rw [aaK_of_fire hs hτ]; exact hτ.2.2.2.1
    · unfold aaK; rw [dif_neg hex]; exact one_pos
  · unfold jjK at hj
    split_ifs at hj with hex
    obtain ⟨hjK, hfj⟩ : j ∈ K ∧ FireAt hmin g u ℓ j := by
      cases hj; exact Classical.choose_spec hex
    refine ⟨hjK, ?_, ?_⟩
    · rw [aaK_of_fire hs hfj]; unfold ppair pairs pr; rw [hfix u h1 h2.le j hjK]
    · funext i
      have hst := hfj.2.2.2.2.2
      unfold ppair pairs UGCharge.fire
      rw [hst, fireV_self, bil_sub_smul_left, hfix u h1 h2.le j hjK]
      unfold pr; rw [hfix u h1 h2.le j hjK, bil_comm hS (σ₀ j) (σ₀ i)]; ring
  · by_cases hex : ∃ σ, FireAt hmin g u ℓ σ
    · obtain ⟨τ, hτ⟩ := hex
      have hτK : τ ∉ K := fun h => by rw [jjK_of_fire hs h hτ] at hj; exact absurd hj (by simp)
      refine ⟨fun i => bil (cartan B) ((g u).st.1 τ) (σ₀ i), fun i hi => ?_, ?_⟩
      · show bil (cartan B) ((g u).st.1 τ) (σ₀ i) ≤ 0
        rw [← hfix u h1 h2.le i hi]
        exact clean_obtuse hs _ hτ.1.2.1 hτ.2.1 (hlow u h1 h2 i hi) (fun h => hτK (h ▸ hi))
      · funext i
        rw [aaK_of_fire hs hτ]
        unfold ppair pairs
        rw [hτ.2.2.2.2.2, fireV_self, bil_sub_smul_left]
        simp [pr]
    · refine ⟨0, fun i _ => le_rfl, ?_⟩
      obtain ⟨y, σ, hfr, hbin, hf⟩ := hfire u h1 h2
      have hyℓ : y ≠ ℓ := fun h => hex ⟨σ, h ▸ hfr, h ▸ hbin, h ▸ hf⟩
      funext i
      unfold ppair
      rw [hf.2.2.2, fireV_of_ne _ (Ne.symm hyℓ)]
      simp

end KRunSec

/-! ### Phases and windows of resets -/

section Windows

variable (hs : Setting B φ w0 hmin)
include hs

/-- Firings of `ℓ` move only `ℓ`. -/
lemma fix_of_fires {g : ℕ → Cfg B φ} {s e : ℕ} {ℓ : Fin n}
    (hf : ∀ u, s ≤ u → u < e → ∃ τ, FireAt hmin g u ℓ τ) :
    ∀ u, s ≤ u → u ≤ e → ∀ k, k ≠ ℓ → (g u).st.1 k = (g s).st.1 k := by
  intro u hu1 hu2 k hk
  induction u, hu1 using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    obtain ⟨τ, hτ⟩ := hf u hu (by omega)
    rw [hτ.2.2.2.2.2, fireV_of_ne _ hk, ih (by omega)]

/-- Bins are constant along calm steps. -/
lemma bins_const {g : ℕ → Cfg B φ} {s e : ℕ} (hc : ∀ u, s ≤ u → u < e → Calm hmin g u) :
    ∀ u, s ≤ u → u ≤ e → ∀ k, bin hmin (g u).st k = bin hmin (g s).st k := by
  intro u hu1 hu2 k
  induction u, hu1 using Nat.le_induction with
  | base => rfl
  | succ u hu ih => rw [hc u hu (by omega) k, ih (by omega)]

/-- The potential written with a fixed pattern family. -/
lemma Fpot_ppair {g : ℕ → Cfg B φ} {u : ℕ} {ℓ : Fin n} {K : Finset (Fin n)} {σ₀ : Fin n → Vec n} {t : ℕ}
    (hu : ∀ k ∈ K, (g u).st.1 k = σ₀ k) (ht : ∀ k ∈ K, (g t).st.1 k = σ₀ k) :
    Fpot (g u).st K ℓ = FK (PK K (vK (g t).st K) (ppair g σ₀ ℓ u)) := by
  unfold Fpot ppair
  rw [vK_congr (Γ := (g t).st) (Γ' := (g u).st) (fun k hk => (hu k hk).trans (ht k hk).symm),
    PK_pairs_congr _ hu]

omit hs in
lemma patOK_σ₀ {Γ : St B φ} {K : Finset (Fin n)} {σ₀ : Fin n → Vec n} {v : Fin n → ℤ}
    (h : ∀ k ∈ K, Γ.1 k = σ₀ k) (hv : PatOK (gK Γ K) K v) :
    PatOK (fun i j => bil (cartan B) (σ₀ i) (σ₀ j)) K v :=
  patOK_congr (fun i hi j hj => by simp [gK, hi, hj, pr, h i hi, h j hj]) hv

/-- **The deficit contraction at a completed reset** (log 28 §3): along the phase `[s, t+1)` of a reset at `t`
charged to `(ℓ, K)`, the potential drops by at least `1/7200`. -/
theorem phase_contract {g : ℕ → Cfg B φ} {t s : ℕ} {ℓ σ : Fin n} {K : Finset (Fin n)}
    (hKP : K ⊆ insert σ (I0 (g t) ℓ)) (hlow : ∀ k ∈ K, bin hmin (g t).st k < bin hmin (g t).st ℓ)
    (hKne : K.Nonempty) (hℓK : ℓ ∉ K) (hv : PatOK (gK (g t).st K) K (vK (g t).st K)) (hst : s ≤ t)
    (hph : ∀ u, s ≤ u → u < t + 1 → (∃ τ, FireAt hmin g u ℓ τ) ∧ Calm hmin g u)
    (hfired : ∀ τ ∈ insert σ (I0 (g t) ℓ), ∃ u, s ≤ u ∧ u < t + 1 ∧ FireAt hmin g u ℓ τ) :
    Fpot (g (t + 1)).st K ℓ + 1 / 7200 ≤ Fpot (g s).st K ℓ := by
  set σ₀ := (g t).st.1 with hσ₀
  have hfixs := fix_of_fires hs (fun u h1 h2 => (hph u h1 h2).1)
  have hfix : ∀ u, s ≤ u → u ≤ t + 1 → ∀ k ∈ K, (g u).st.1 k = σ₀ k := by
    intro u h1 h2 k hk
    have hkℓ : k ≠ ℓ := fun h => hℓK (h ▸ hk)
    rw [hfixs u h1 h2 k hkℓ, hσ₀, hfixs t hst (by omega) k hkℓ]
  have hbins := bins_const hs (fun u h1 h2 => (hph u h1 h2).2)
  have hlow' : ∀ u, s ≤ u → u < t + 1 → ∀ k ∈ K, bin hmin (g u).st k < bin hmin (g u).st ℓ := by
    intro u h1 h2 k hk
    rw [hbins u h1 h2.le, hbins u h1 h2.le]
    have := hlow k hk
    rwa [hbins t hst (by omega), hbins t hst (by omega)] at this
  have hkr := krun_of_firings hs (σ₀ := σ₀) hfix
    (fun u h1 h2 => by obtain ⟨τ, hτ⟩ := (hph u h1 h2).1; exact ⟨ℓ, τ, hτ⟩) hlow' hℓK
  have hPat := patOK_σ₀ (fun k _ => rfl) hv
  have hR : PatRoots B φ σ₀ (fun i j => bil (cartan B) (σ₀ i) (σ₀ j)) K :=
    ⟨fun i _ => (g t).st.2.pos i, fun i _ j _ => rfl⟩
  have hfireK : ∀ i ∈ K, ∃ u, s ≤ u ∧ u < t + 1 ∧ jjK hmin g ℓ K u = some i := by
    intro i hi
    obtain ⟨u, h1, h2, hu⟩ := hfired i (hKP hi)
    exact ⟨u, h1, h2, jjK_of_fire hs hi hu⟩
  have htall : ∀ i ∈ K, ev φ (σ₀ i) ≤ ev φ ((g (t + 1)).st.1 ℓ) := by
    intro i hi
    rw [← hfix (t + 1) (by omega) le_rfl i hi]
    apply le_of_lt (bin_lt_ht hs _ _)
    rw [hbins (t + 1) (by omega) le_rfl, hbins (t + 1) (by omega) le_rfl]
    have := hlow i hi
    rwa [hbins t hst (by omega), hbins t hst (by omega)] at this
  have h := phase_reset_contraction_wired hs.skew hs.w hs.pos hPat hR hkr hfireK hKne
    ((g (t + 1)).st.2.pos ℓ) htall (fun i _ => rfl)
  rw [Fpot_ppair hs (fun k hk => hfix s le_rfl (by omega) k hk) (fun k _ => rfl),
    Fpot_ppair hs (fun k hk => hfix (t + 1) (by omega) le_rfl k hk) (fun k _ => rfl)]
  linarith

/-- **Amplitude propagation over a window of resets** (log 28 §4): `2R+1` consecutive phases
`[a m, b m)` (`m₀ ≤ m ≤ m₀ + 2R`, `R = |K| − 1`) charged to `(ℓ, K)`, with the roots at `K` fixed and no
Euclidean step in between: at the end of the central phase, `F ≤ 21 + log₂(h(γ_ℓ)/max_K h)`, heights taken at
the start of the window. -/
theorem window_amp {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) {ℓ : Fin n} {K : Finset (Fin n)}
    (hKne : K.Nonempty) (hK10 : K.card ≤ 10) (hℓK : ℓ ∉ K) {a b : ℕ → ℕ} {m₀ : ℕ}
    (hab : ∀ m, m₀ ≤ m → m ≤ m₀ + 2 * (K.card - 1) → a m < b m)
    (hba : ∀ m, m₀ ≤ m → m < m₀ + 2 * (K.card - 1) → b m ≤ a (m + 1))
    (hbT : b (m₀ + 2 * (K.card - 1)) ≤ T)
    (hfiredK : ∀ m, m₀ ≤ m → m ≤ m₀ + 2 * (K.card - 1) → ∀ i ∈ K, ∃ u, a m ≤ u ∧ u < b m ∧ FireAt hmin g u ℓ i)
    (hfix : ∀ u, a m₀ ≤ u → u ≤ b (m₀ + 2 * (K.card - 1)) → ∀ k ∈ K, (g u).st.1 k = (g (a m₀)).st.1 k)
    (hnomove : ∀ u, a m₀ ≤ u → u < b (m₀ + 2 * (K.card - 1)) → ∀ i j, ¬ MoveStep (g u) (g (u + 1)) i j)
    (hlow : ∀ u, a m₀ ≤ u → u < b (m₀ + 2 * (K.card - 1)) → ∀ k ∈ K, bin hmin (g u).st k < bin hmin (g u).st ℓ)
    (hv : PatOK (gK (g (a m₀)).st K) K (vK (g (a m₀)).st K))
    (hconn : ∀ istar ∈ K, ∃ d nb, ConnData (gramF (g (a m₀)).st) K istar d nb) :
    Fpot (g (b (m₀ + (K.card - 1)))).st K ℓ ≤
      21 + Real.logb 2 (ev φ ((g (a m₀)).st.1 ℓ) / K.sup' hKne fun k => ev φ ((g (a m₀)).st.1 k)) := by
  classical
  set R := K.card - 1 with hRdef
  have hR9 : R ≤ 9 := by omega
  set σ₀ := (g (a m₀)).st.1 with hσ₀
  set s := a m₀
  set e := b (m₀ + 2 * R)
  -- the phase boundaries of the amplitude lemma
  let bb : ℕ → ℕ := fun k => if k ≤ R then a (m₀ + k) else b (m₀ + min k (2 * R + 1) - 1)
  have ha_mono : ∀ m m', m₀ ≤ m → m ≤ m' → m' ≤ m₀ + 2 * R → a m ≤ a m' := by
    intro m m' h1 h2 h3
    induction m', h2 using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (ih (by omega)).trans ((hab k (by omega) (by omega)).le.trans (hba k (by omega) (by omega)))
  have hb_mono : ∀ m m', m₀ ≤ m → m ≤ m' → m' ≤ m₀ + 2 * R → b m ≤ b m' := by
    intro m m' h1 h2 h3
    induction m', h2 using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (ih (by omega)).trans ((hba k (by omega) (by omega)).trans (hab (k + 1) (by omega) (by omega)).le)
  have hbb_hi : ∀ k, R < k → k ≤ 2 * R + 1 → bb k = b (m₀ + k - 1) := by
    intro k h1 h2; simp only [bb, if_neg (show ¬ k ≤ R by omega), min_eq_left h2]
  have hbb_lo : ∀ k, k ≤ R → bb k = a (m₀ + k) := by
    intro k h1; simp only [bb, if_pos h1]
  have hbb_mono : Monotone bb := by
    intro k k' hkk
    simp only [bb]
    split_ifs with h1 h2 h2
    · exact ha_mono _ _ (by omega) (by omega) (by omega)
    · exact (ha_mono _ _ (by omega) (show m₀ + k ≤ m₀ + R by omega) (by omega)).trans
        ((hab (m₀ + R) (by omega) (by omega)).le.trans (hb_mono _ _ (by omega) (by omega) (by omega)))
    · omega
    · exact hb_mono _ _ (by omega) (by omega) (by omega)
  -- every step of the window is a firing
  have hfire : ∀ u, s ≤ u → u < e → ∃ y σ, FoldRoot hmin (g u).st y ∧ bin hmin (g u).st σ < bin hmin (g u).st y ∧
      FireStep (g u) (g (u + 1)) y σ := by
    intro u h1 h2
    rcases step_shape hs (hrun u (by omega)) with h | ⟨i, j, hmv⟩
    · exact h
    · exact absurd hmv (hnomove u h1 h2 i j)
  have hkr := krun_of_firings hs (σ₀ := σ₀) hfix hfire hlow hℓK
  have hPat := patOK_σ₀ (fun k _ => rfl) hv
  -- the highest node of `K`
  obtain ⟨istar, histK, hist⟩ := K.exists_max_image (fun k => ev φ (σ₀ k)) hKne
  have hsup : (K.sup' hKne fun k => ev φ (σ₀ k)) = ev φ (σ₀ istar) :=
    le_antisymm (sup'_le _ _ fun k hk => hist k hk) (le_sup' (fun k => ev φ (σ₀ k)) histK)
  obtain ⟨d, nb, hcd⟩ := hconn istar histK
  set C := ev φ (σ₀ ℓ) / ev φ (σ₀ istar) with hC
  have hσpos : 0 < ev φ (σ₀ istar) := ev_pos _ istar
  have hC1 : 1 ≤ C := by
    rw [hC, one_le_div hσpos]
    exact (bin_lt_ht hs _ (hlow s le_rfl (by
      have := hab m₀ le_rfl (by omega); have := hb_mono m₀ (m₀ + 2 * R) le_rfl (by omega) le_rfl
      simp only [s, e]; omega) istar histK)).le
  have hD : PropData (fun i j => bil (cartan B) (σ₀ i) (σ₀ j)) K (jjK hmin g ℓ K) (aaK hmin g ℓ) s e R bb istar
      d nb C := by
    refine ⟨?_, ?_, hbb_mono, ?_, histK, hcd.d0, fun i hi => hcd.dR i hi, ?_, ?_⟩
    · rw [hbb_lo 0 (Nat.zero_le _), add_zero]
    · rw [hbb_hi (2 * R + 1) (by omega) le_rfl, show m₀ + (2 * R + 1) - 1 = m₀ + 2 * R by omega]
    · intro k hk i hi
      by_cases hkR : k ≤ R
      · obtain ⟨u, h1, h2, hu⟩ := hfiredK (m₀ + k) (by omega) (by omega) i hi
        refine ⟨u, by rw [hbb_lo k hkR]; exact h1, ?_, jjK_of_fire hs hi hu⟩
        by_cases hk1 : k + 1 ≤ R
        · rw [hbb_lo (k + 1) hk1]
          exact lt_of_lt_of_le h2 (by rw [show m₀ + (k + 1) = m₀ + k + 1 by ring]; exact hba _ (by omega) (by omega))
        · rw [hbb_hi (k + 1) (by omega) (by omega), show m₀ + (k + 1) - 1 = m₀ + k by omega]; exact h2
      · obtain ⟨u, h1, h2, hu⟩ := hfiredK (m₀ + k) (by omega) (by omega) i hi
        refine ⟨u, ?_, ?_, jjK_of_fire hs hi hu⟩
        · rw [hbb_hi k (by omega) (by omega)]
          exact (hba (m₀ + k - 1) (by omega) (by omega)).trans (by rw [show m₀ + k - 1 + 1 = m₀ + k by omega]; exact h1)
        · rw [hbb_hi (k + 1) (by omega) (by omega), show m₀ + (k + 1) - 1 = m₀ + k by omega]; exact h2
    · intro i hi hdi
      obtain ⟨h1, h2, h3, h4⟩ := hcd.nbr i hi hdi
      refine ⟨h1, h2, h3, ?_⟩
      have := h4; simp only [gramF, pr] at this; exact this
    · intro u h1 h2 hj
      have hu1 : s ≤ u := by rw [hbb_lo 0 (Nat.zero_le _)] at h1; simpa using h1
      have hu2 : u < e := by
        have : bb (2 * R + 1) = e := by
          rw [hbb_hi (2 * R + 1) (by omega) le_rfl, show m₀ + (2 * R + 1) - 1 = m₀ + 2 * R by omega]
        omega
      unfold jjK at hj
      split_ifs at hj with hex
      have hspec := Classical.choose_spec hex
      have heq : Classical.choose hex = istar := Option.some.inj hj
      rw [heq] at hspec
      obtain ⟨-, hfa⟩ := hspec
      rw [aaK_of_fire hs hfa, hC, le_div_iff₀ hσpos]
      have hall := hfa.2.2.2.2.1
      have hfi : (g u).st.1 istar = σ₀ istar := hfix u hu1 hu2.le istar histK
      rw [hfi] at hall
      have hmono := run_ht_anti hs hrun hu1 (by omega) ℓ
      linarith
  have key := FK_after_central hPat hkr hD hR9 hC1
  have hbbR : bb (R + 1) = b (m₀ + R) := by
    rw [hbb_hi (R + 1) (by omega) (by omega), show m₀ + (R + 1) - 1 = m₀ + R by omega]
  rw [hbbR] at key
  rw [Fpot_ppair hs (fun k hk => hfix _ (by
      have := hab m₀ le_rfl (by omega); have := hb_mono m₀ (m₀ + R) le_rfl (by omega) (by omega); omega)
      (hb_mono _ _ (by omega) (by omega) le_rfl) k hk) (fun k _ => rfl), hsup]
  exact key

end Windows

/-! ### Helpers for one pair -/

section PairHelpers

lemma FK_nonneg (P : ℤ) : 0 ≤ FK P := by
  unfold FK
  apply Real.logb_nonneg one_lt_two
  have : (1 : ℝ) ≤ defK P := by exact_mod_cast le_max_left 1 (2310 - P)
  linarith

lemma connData_congr {G G' : Matrix (Fin n) (Fin n) ℤ} {K : Finset (Fin n)} {istar : Fin n} {d : Fin n → ℕ}
    {nb : Fin n → Fin n} (h : ∀ i ∈ K, ∀ j ∈ K, G i j = G' i j) (hc : ConnData G K istar d nb) :
    ConnData G' K istar d nb := by
  refine ⟨hc.d0, hc.dR, fun i hi hdi => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hc.nbr i hi hdi
  exact ⟨h1, h2, h3, h (nb i) h1 i hi ▸ h4⟩

/-- A step that does not move the roots at `K`. -/
def NoMove (g : ℕ → Cfg B φ) (K : Finset (Fin n)) (t : ℕ) : Prop := ∀ k ∈ K, (g (t + 1)).st.1 k = (g t).st.1 k

lemma fixed_of_nomove {g : ℕ → Cfg B φ} {K : Finset (Fin n)} {u w : ℕ}
    (h : ∀ t, u ≤ t → t < w → NoMove g K t) : ∀ t, u ≤ t → t ≤ w → ∀ k ∈ K, (g t).st.1 k = (g u).st.1 k := by
  intro t h1 h2 k hk
  induction t, h1 using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [h t ht (by omega) k hk, ih (by omega)]

variable (hs : Setting B φ w0 hmin)
include hs

lemma nomove_of_fire {g : ℕ → Cfg B φ} {K : Finset (Fin n)} {ℓ τ : Fin n} {t : ℕ} (hℓK : ℓ ∉ K)
    (hf : FireAt hmin g t ℓ τ) : NoMove g K t := fun k hk => by
  have hkℓ : k ≠ ℓ := fun h => hℓK (h ▸ hk)
  rw [hf.2.2.2.2.2, fireV_of_ne _ hkℓ]

/-- `K` lies below `ℓ` at `t` if it does at a later `t'` and the roots at `K` do not move in between. -/
lemma low_of_fixed {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) {K : Finset (Fin n)} {ℓ : Fin n} {t t' : ℕ}
    (htt : t ≤ t') (ht' : t' ≤ T) (hfix : ∀ k ∈ K, (g t').st.1 k = (g t).st.1 k)
    (hlow : ∀ k ∈ K, bin hmin (g t').st k < bin hmin (g t').st ℓ) :
    ∀ k ∈ K, bin hmin (g t).st k < bin hmin (g t).st ℓ := by
  intro k hk
  have h1 : bin hmin (g t).st k = bin hmin (g t').st k := by unfold bin; rw [hfix k hk]
  rw [h1]
  exact lt_of_lt_of_le (hlow k hk) (run_bin_anti hs hrun htt ht' ℓ)

/-- **The causal-chain bound at the start of an episode** (log 28 §7). -/
theorem episode_start_ratio {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) {ℓ : Fin n} {K : Finset (Fin n)}
    (hKne : K.Nonempty) {t₀ t₁ : ℕ} (h01 : t₀ ≤ t₁) (h1T : t₁ ≤ T)
    (hcl : Clean hmin (g t₀).st (bin hmin (g t₀).st ℓ))
    (hKlow : ∀ k ∈ K, bin hmin (g t₀).st k < bin hmin (g t₀).st ℓ)
    (hch : ∃ t, t₀ ≤ t ∧ t < t₁ ∧ ∃ k ∈ K, (g (t + 1)).st.1 k ≠ (g t).st.1 k) :
    Real.logb 2 (ev φ ((g t₁).st.1 ℓ) / K.sup' hKne fun k => ev φ ((g t₁).st.1 k)) ≤
      n + 1 + heightPot (fun t => (g (min t T)).st.1) (ev φ) hmin t₀ -
        heightPot (fun t => (g (min t T)).st.1) (ev φ) hmin t₁ := by
  classical
  set g' : ℕ → Fin n → Vec n := fun t => (g (min t T)).st.1 with hg'
  have hg't : ∀ t, t ≤ T → g' t = (g t).st.1 := fun t ht => by simp only [hg', min_eq_left ht]
  have hc : CausalHyp g' (ev φ) (fun a b => 0 < bil (cartan B) a b) t₀ t₁ := by
    refine ⟨fun t _ _ k => ev_pos _ k, fun t h1 h2 k => ?_, fun t h1 h2 i hi => ?_⟩
    · rw [hg't t (by omega), hg't (t + 1) (by omega)]; exact step_ht_le hs (hrun t (by omega)) k
    · rw [hg't t (by omega), hg't (t + 1) (by omega)] at hi
      rw [hg't t (by omega)]
      exact step_partner hs (hrun t (by omega)) i hi
  set S := low hmin (g t₀).st ℓ with hS
  have hSob : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ (0 < bil (cartan B) (g' t₀ a) (g' t₀ b)) := by
    intro a ha b hb hab
    rw [hg't t₀ (by omega)]; push Not
    exact clean_obtuse hs _ hcl (mem_filter.1 ha).2 (mem_filter.1 hb).2 hab
  set H := ev φ ((g t₀).st.1 ℓ) with hH
  have hHpos : 0 < H := ev_pos _ ℓ
  have hout : ∀ k ∉ S, H / 2 ≤ ev φ (g' t₀ k) := by
    intro k hk
    rw [hg't t₀ (by omega)]
    have hb : bin hmin (g t₀).st ℓ ≤ bin hmin (g t₀).st k := by
      by_contra hc'; push Not at hc'; exact hk (mem_filter.2 ⟨mem_univ _, hc'⟩)
    exact (bin_ge_half hs _ hb).le
  obtain ⟨t, ht0, ht1, i, hiK, hich⟩ := hch
  have hiS : i ∈ S := mem_filter.2 ⟨mem_univ _, hKlow i hiK⟩
  have hich' : ∃ t, t₀ ≤ t ∧ t < t₁ ∧ g' (t + 1) i ≠ g' t i :=
    ⟨t, ht0, ht1, by rw [hg't t (by omega), hg't (t + 1) (by omega)]; exact hich⟩
  have key := causal_chain_L' hc S hSob H hHpos hout i hiS hich' hmin hs.hm
  rw [Fintype.card_fin, hg't t₁ h1T] at key
  -- compare with the episode ratio
  have hiPos : 0 < ev φ ((g t₁).st.1 i) := ev_pos _ i
  have hsup : ev φ ((g t₁).st.1 i) ≤ K.sup' hKne fun k => ev φ ((g t₁).st.1 k) :=
    le_sup' (fun k => ev φ ((g t₁).st.1 k)) hiK
  have hℓle : ev φ ((g t₁).st.1 ℓ) ≤ H := run_ht_anti hs hrun h01 h1T ℓ
  have hmono : ev φ ((g t₁).st.1 ℓ) / (K.sup' hKne fun k => ev φ ((g t₁).st.1 k)) ≤
      H / ev φ ((g t₁).st.1 i) :=
    div_le_div₀ hHpos.le hℓle hiPos hsup
  have := Real.logb_le_logb_of_le one_lt_two (div_pos (ev_pos _ ℓ) (hiPos.trans_le hsup)) hmono
  linarith

/-- Every break of an episode contains a step that changes a bin. -/
lemma break_noncalm {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) {ℓ : Fin n} {K : Finset (Fin n)}
    {r r' : ℕ} (hrr : r ≤ r') (hr'T : r' ≤ T) (hcl : Clean hmin (g r).st (bin hmin (g r).st ℓ))
    (hKlow : ∀ k ∈ K, bin hmin (g r).st k < bin hmin (g r).st ℓ)
    (hbrk : ∃ t, r ≤ t ∧ t < r' ∧ ∃ k ∈ K, (g (t + 1)).st.1 k ≠ (g t).st.1 k) :
    ∃ t, r ≤ t ∧ t < r' ∧ ¬ Calm hmin g t := by
  by_contra hno
  push Not at hno
  obtain ⟨t, h1, h2, k, hk, hne⟩ := hbrk
  have hfz := frozen hs hrun hrr hr'T hcl hno
  have e1 := (hfz (t + 1) (by omega) (by omega)).2.1 k (hKlow k hk)
  have e2 := (hfz t h1 (by omega)).2.1 k (hKlow k hk)
  exact hne (e1.trans e2.symm)

end PairHelpers

/-! ### The reset count of one pair -/

section PairBound

lemma sum_range_telescope (f : ℕ → ℝ) (T : ℕ) : ∑ t ∈ range T, (f t - f (t + 1)) = f 0 - f T := by
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ, ih]; ring

variable (hs : Setting B φ w0 hmin)
include hs

open Classical in
/-- At most `n·X` steps change a bin. -/
lemma noncalm_le {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) {H0 : ℝ}
    (hH0 : ∀ k, ev φ ((g 0).st.1 k) ≤ H0) :
    ((((range T).filter fun t => ¬ Calm hmin g t).card : ℕ) : ℝ) ≤ n * Real.logb 2 (H0 / hmin) := by
  have h1 := noncalm_card hs hrun
  have h2 := binsum_nonneg hs (g T).st
  have h3 := binsum_le hs (g 0).st hH0
  have h4 : (((range T).filter fun t => ¬ Calm hmin g t).card : ℤ) ≤ binsum hmin (g 0).st := by linarith
  have h5 : ((((range T).filter fun t => ¬ Calm hmin g t).card : ℤ) : ℝ) ≤ (binsum hmin (g 0).st : ℝ) := by
    exact_mod_cast h4
  push_cast at h5
  linarith

omit hs in
lemma logb_ratio_mono {x x' S : ℝ} (hx' : 0 < x') (hxx : x' ≤ x) (hS : 0 < S) :
    Real.logb 2 (x' / S) ≤ Real.logb 2 (x / S) :=
  Real.logb_le_logb_of_le one_lt_two (div_pos hx' hS) (div_le_div_of_nonneg_right hxx hS.le)

open Classical in
/-- **The reset count of one pair** (log 28 §7–§8): at most `10⁶(n+1)²(X+1)` completed resets are charged to
any pair `(ℓ, K)`. -/
theorem pair_bound {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) (h0 : (g 0).cur = none) {H0 : ℝ}
    (hH0 : ∀ k, ev φ ((g 0).st.1 k) ≤ H0) (hn : 1 ≤ n) (ℓ : Fin n) (K : Finset (Fin n)) :
    (((range T).filter fun t => Charged hmin g t ℓ K).card : ℝ) ≤
      10 ^ 6 * ((n : ℝ) + 1) ^ 2 * (Real.logb 2 (H0 / hmin) + 1) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set X := Real.logb 2 (H0 / hmin) with hXdef
  have hmH : hmin ≤ H0 := (hmin_le hs (g 0).st ⟨0, hn⟩).trans (hH0 _)
  have hX : 0 ≤ X := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hs.hm]; linarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set RS := (range T).filter fun t => Charged hmin g t ℓ K with hRS
  set Ntot := RS.card with hNtot
  rcases Nat.eq_zero_or_pos Ntot with hN0 | hNpos
  · rw [hN0, Nat.cast_zero]; positivity
  -- the resets in time order
  obtain ⟨rr, hrr_mem, hrr_lt⟩ : ∃ rr : ℕ → ℕ, (∀ m < Ntot, rr m ∈ RS) ∧
      ∀ m m', m < m' → m' < Ntot → rr m < rr m' := by
    let emb := RS.orderEmbOfFin rfl
    refine ⟨fun m => if h : m < Ntot then emb ⟨m, h⟩ else 0, fun m hm => ?_, fun m m' h h' => ?_⟩
    · simp only [dif_pos hm]; exact RS.orderEmbOfFin_mem rfl _
    · simp only [dif_pos h', dif_pos (h.trans h')]
      exact emb.strictMono (show (⟨m, h.trans h'⟩ : Fin Ntot) < ⟨m', h'⟩ from h)
  have hrr_le : ∀ m m', m ≤ m' → m' < Ntot → rr m ≤ rr m' := fun m m' h h' => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (hrr_lt m m' hlt h').le
  have hrrT : ∀ m < Ntot, rr m < T := fun m hm => mem_range.1 (mem_filter.1 (hrr_mem m hm)).1
  have hrrC : ∀ m < Ntot, Charged hmin g (rr m) ℓ K := fun m hm => (mem_filter.1 (hrr_mem m hm)).2
  obtain ⟨-, -, -, -, hKne, hK10, hℓK, -, -⟩ := charged_props hs (hrrC 0 hNpos)
  have hr1 : 1 ≤ K.card := card_pos.2 hKne
  -- pivots and phase starts
  have H1 : ∀ m, m < Ntot → ∃ σ, ResetAt hmin g (rr m) ℓ σ ∧ K ⊆ insert σ (I0 (g (rr m)) ℓ) ∧
      (∀ k ∈ K, bin hmin (g (rr m)).st k < bin hmin (g (rr m)).st ℓ) ∧
      PatOK (gK (g (rr m)).st K) K (vK (g (rr m)).st K) ∧
      ∀ istar ∈ K, ∃ d nb, ConnData (gramF (g (rr m)).st) K istar d nb := by
    intro m hm
    obtain ⟨σ, hr, hKP, hlow, -, -, -, hv, hconn⟩ := charged_props hs (hrrC m hm)
    exact ⟨σ, hr, hKP, hlow, hv, hconn⟩
  choose! σf hσf using H1
  have H2 : ∀ m, m < Ntot → ∃ s ≤ rr m,
      (∀ u, s ≤ u → u < rr m + 1 → (∃ τ, FireAt hmin g u ℓ τ) ∧ Calm hmin g u) ∧
      (∀ u, s ≤ u → u < rr m → (g (u + 1)).I.Nonempty) ∧
      ∀ τ ∈ insert (σf m) (I0 (g (rr m)) ℓ), ∃ u, s ≤ u ∧ u < rr m + 1 ∧ FireAt hmin g u ℓ τ :=
    fun m hm => reset_phase hs hrun h0 (hrrT m hm) (hσf m hm).1
  choose! a ha using H2
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, ∀ m, b m = rr m + 1 := ⟨fun m => rr m + 1, fun _ => rfl⟩
  have hab : ∀ m < Ntot, a m < b m := fun m hm => by rw [hb]; have := (ha m hm).1; omega
  have hba : ∀ m, m + 1 < Ntot → b m ≤ a (m + 1) := by
    intro m hm
    rw [hb]
    by_contra hc; push Not at hc
    have hlt := hrr_lt m (m + 1) (by omega) hm
    have hne := (ha (m + 1) hm).2.2.1 (rr m) (by omega) hlt
    rw [(hσf m (by omega)).1.2.2.2.2] at hne
    exact absurd hne (by simp)
  have haT : ∀ m < Ntot, a m ≤ T := fun m hm => ((ha m hm).1.trans (hrrT m hm).le)
  have hfiredK : ∀ m < Ntot, ∀ i ∈ K, ∃ u, a m ≤ u ∧ u < b m ∧ FireAt hmin g u ℓ i := fun m hm i hi => by
    rw [hb]; exact (ha m hm).2.2.2 i ((hσf m hm).2.1 hi)
  have hphNM : ∀ m < Ntot, ∀ t, a m ≤ t → t < b m → NoMove g K t := by
    intro m hm t h1 h2
    rw [hb] at h2
    obtain ⟨τ, hτ⟩ := ((ha m hm).2.1 t h1 h2).1
    exact nomove_of_fire hs hℓK hτ
  -- breaks
  let brk : ℕ → Prop := fun m => ∃ t, rr m ≤ t ∧ t < rr (m + 1) ∧ ∃ k ∈ K, (g (t + 1)).st.1 k ≠ (g t).st.1 k
  have hgapNM : ∀ m, ¬ brk m → ∀ t, rr m ≤ t → t < rr (m + 1) → NoMove g K t := by
    intro m hm t h1 h2 k hk
    by_contra hc
    exact hm ⟨t, h1, h2, k, hk, hc⟩
  -- the roots at `K` do not move across phases and gaps without breaks
  have hcover : ∀ m₀ m₁, m₀ ≤ m₁ → m₁ < Ntot → (∀ m, m₀ ≤ m → m < m₁ → ¬ brk m) →
      ∀ t, a m₀ ≤ t → t < b m₁ → NoMove g K t := by
    intro m₀ m₁ h01 h1N hnb t ht1 ht2
    rw [hb] at ht2
    by_cases hlt : t < rr m₀
    · exact hphNM m₀ (by omega) t ht1 (by rw [hb]; omega)
    · push Not at hlt
      have hm1 : rr (Nat.findGreatest (fun m => rr m ≤ t) m₁) ≤ t :=
        Nat.findGreatest_spec (P := fun m => rr m ≤ t) h01 hlt
      have hmN : Nat.findGreatest (fun m => rr m ≤ t) m₁ ≤ m₁ := Nat.findGreatest_le _
      have hm0 : m₀ ≤ Nat.findGreatest (fun m => rr m ≤ t) m₁ := Nat.le_findGreatest (P := fun m => rr m ≤ t) h01 hlt
      by_cases hmm : Nat.findGreatest (fun m => rr m ≤ t) m₁ = m₁
      · rw [hmm] at hm1
        have : t = rr m₁ := by omega
        exact hphNM m₁ h1N t (by rw [this]; exact (ha m₁ h1N).1) (by rw [hb]; omega)
      · have hnext : t < rr (Nat.findGreatest (fun m => rr m ≤ t) m₁ + 1) := by
          by_contra hc; push Not at hc
          have := Nat.le_findGreatest (P := fun m => rr m ≤ t)
            (show Nat.findGreatest (fun m => rr m ≤ t) m₁ + 1 ≤ m₁ by omega) hc
          omega
        exact hgapNM _ (hnb _ hm0 (by omega)) t hm1 hnext
  -- the potential and its increments
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, ∀ t, F t = Fpot (g t).st K ℓ := ⟨_, fun _ => rfl⟩
  obtain ⟨inc, hinc⟩ : ∃ inc : ℕ → ℝ, ∀ t, inc t = if t < T then incE (g t) (g (t + 1)) ℓ else 0 :=
    ⟨_, fun _ => rfl⟩
  have hinc0 : ∀ t, 0 ≤ inc t := by
    intro t; rw [hinc]; split_ifs with h
    · exact incE_nonneg hs (hrun t h) ℓ
    · exact le_rfl
  -- one step inside an episode
  have hstep_ok : ∀ t m', m' < Ntot → t ≤ rr m' → NoMove g K t →
      (∀ k ∈ K, (g (rr m')).st.1 k = (g t).st.1 k) → F (t + 1) ≤ F t + inc t := by
    intro t m' hm' ht hNM hfix
    have htT : t < T := lt_of_le_of_lt ht (hrrT m' hm')
    have hlow := low_of_fixed hs hrun ht (hrrT m' hm').le hfix (hσf m' hm').2.2.1
    have hv : PatOK (gK (g t).st K) K (vK (g t).st K) := by
      rw [gK_congr (Γ := (g (rr m')).st) (Γ' := (g t).st) (fun k hk => (hfix k hk).symm),
        vK_congr (Γ := (g (rr m')).st) (Γ' := (g t).st) (fun k hk => (hfix k hk).symm)]
      exact (hσf m' hm').2.2.2.1
    have := pot_step hs (hrun t htT) hKne hℓK hNM hlow hv
    rw [hF, hF, hinc, if_pos htT]
    exact this
  have hph : ∀ m < Ntot, ∀ t, a m ≤ t → t < b m → F (t + 1) ≤ F t + inc t := by
    intro m hm t h1 h2
    have h2' : t ≤ rr m := by rw [hb] at h2; omega
    refine hstep_ok t m hm h2' (hphNM m hm t h1 h2) fun k hk => ?_
    exact fixed_of_nomove (fun u hu1 hu2 => hphNM m hm u (le_trans h1 hu1) (by rw [hb]; omega))
      (rr m) h2' le_rfl k hk
  have hgap : ∀ m, m + 1 < Ntot → ¬ brk m → ∀ t, b m ≤ t → t < a (m + 1) → F (t + 1) ≤ F t + inc t := by
    intro m hm hnb t h1 h2
    rw [hb] at h1
    have ha1 := (ha (m + 1) hm).1
    refine hstep_ok t (m + 1) hm (by omega) (hgapNM m hnb t (by omega) (by omega)) fun k hk => ?_
    exact fixed_of_nomove (fun u hu1 hu2 => hgapNM m hnb u (by omega) hu2) (rr (m + 1)) (by omega) le_rfl k hk
  have hcontr : ∀ m < Ntot, F (b m) + 1 / 7200 ≤ F (a m) := by
    intro m hm
    rw [hF, hF, hb]
    exact phase_contract hs (hσf m hm).2.1 (hσf m hm).2.2.1 hKne hℓK (hσf m hm).2.2.2.1 (ha m hm).1
      (ha m hm).2.1 (ha m hm).2.2.2
  have hF0 : ∀ m < Ntot, 0 ≤ F (b m) := fun m _ => by rw [hF]; exact FK_nonneg _
  -- the episode ratios
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ∀ m, ρ m =
      Real.logb 2 (ev φ ((g (a m)).st.1 ℓ) / K.sup' hKne fun k => ev φ ((g (a m)).st.1 k)) := ⟨_, fun _ => rfl⟩
  -- the Euclidean steps
  set Ex := (range T).filter fun t => ∃ i j, MoveStep (g t) (g (t + 1)) i j with hEx
  -- facts at the start of a phase
  have hfix_ph : ∀ m < Ntot, ∀ k ∈ K, (g (rr m)).st.1 k = (g (a m)).st.1 k := fun m hm k hk =>
    fixed_of_nomove (fun u hu1 hu2 => hphNM m hm u hu1 (by rw [hb]; omega)) (rr m) (ha m hm).1 le_rfl k hk
  have hlow_a : ∀ m < Ntot, ∀ k ∈ K, bin hmin (g (a m)).st k < bin hmin (g (a m)).st ℓ := fun m hm =>
    low_of_fixed hs hrun (ha m hm).1 (hrrT m hm).le (hfix_ph m hm) (hσf m hm).2.2.1
  have hsup_pos : ∀ t, 0 < K.sup' hKne fun k => ev φ ((g t).st.1 k) := fun t => by
    obtain ⟨k, hk⟩ := hKne
    exact lt_of_lt_of_le (ev_pos _ k) (le_sup' (fun k => ev φ ((g t).st.1 k)) hk)
  have hamp : ∀ m₀, m₀ + 2 * K.card - 1 ≤ Ntot → (∀ m, m₀ ≤ m → m < m₀ + 2 * K.card - 2 → ¬ brk m) →
      ¬ Dirty K.card a b Ex m₀ → F (b (m₀ + K.card - 1)) ≤ 21 + ρ m₀ := by
    intro m₀ hm₀ hnb hcl
    have hm₁ : m₀ + 2 * (K.card - 1) < Ntot := by omega
    have hcov := hcover m₀ (m₀ + 2 * (K.card - 1)) (by omega) hm₁ (fun m h1 h2 => hnb m h1 (by omega))
    have hfixw := fixed_of_nomove hcov
    have hw := window_amp hs hrun hKne hK10 hℓK (a := a) (b := b) (m₀ := m₀)
      (fun m h1 h2 => hab m (by omega)) (fun m h1 h2 => hba m (by omega))
      (by rw [hb]; exact hrrT _ hm₁) (fun m h1 h2 => hfiredK m (by omega)) hfixw
      (fun u h1 h2 i j hmv => hcl ⟨u, mem_filter.2 ⟨mem_range.2 (by
          have := hrrT _ hm₁; rw [hb] at h2; omega), i, j, hmv⟩, h1,
          by rwa [show m₀ + 2 * K.card - 2 = m₀ + 2 * (K.card - 1) by omega]⟩)
      (fun u h1 h2 => by
        have hu : u ≤ rr (m₀ + 2 * (K.card - 1)) := by rw [hb] at h2; omega
        have hrr1 : a m₀ ≤ rr (m₀ + 2 * (K.card - 1)) :=
          (ha m₀ (by omega)).1.trans (hrr_le m₀ _ (by omega) hm₁)
        refine low_of_fixed hs hrun hu (hrrT _ hm₁).le (fun k hk => ?_) (hσf _ hm₁).2.2.1
        rw [hfixw (rr (m₀ + 2 * (K.card - 1))) hrr1 (by rw [hb]; omega) k hk, hfixw u h1 h2.le k hk])
      (by
        rw [gK_congr (Γ := (g (rr m₀)).st) (Γ' := (g (a m₀)).st) (fun k hk => (hfix_ph m₀ (by omega) k hk).symm),
          vK_congr (Γ := (g (rr m₀)).st) (Γ' := (g (a m₀)).st) (fun k hk => (hfix_ph m₀ (by omega) k hk).symm)]
        exact (hσf m₀ (by omega)).2.2.2.1)
      (fun istar hist => by
        obtain ⟨d, nb, hc⟩ := (hσf m₀ (by omega)).2.2.2.2 istar hist
        exact ⟨d, nb, connData_congr (fun i hi j hj => by
          simp only [gramF, pr, hfix_ph m₀ (by omega) i hi, hfix_ph m₀ (by omega) j hj]) hc⟩)
    rw [hF, hρ, show m₀ + K.card - 1 = m₀ + (K.card - 1) by omega]
    exact hw
  have hρm : ∀ m, m + 1 < Ntot → ¬ brk m → ρ (m + 1) ≤ ρ m := by
    intro m hm hnb
    have hcov := hcover m (m + 1) (by omega) hm (fun m' h1 h2 => by rw [show m' = m by omega]; exact hnb)
    have hfx := fixed_of_nomove hcov
    have ham : a m ≤ a (m + 1) := (hab m (by omega)).le.trans (hba m hm)
    have hfix : ∀ k ∈ K, (g (a (m + 1))).st.1 k = (g (a m)).st.1 k := fun k hk =>
      hfx (a (m + 1)) ham ((hab (m + 1) hm).le) k hk
    have hsup : (K.sup' hKne fun k => ev φ ((g (a (m + 1))).st.1 k)) =
        K.sup' hKne fun k => ev φ ((g (a m)).st.1 k) := sup'_congr hKne rfl fun k hk => by rw [hfix k hk]
    rw [hρ, hρ, hsup]
    exact logb_ratio_mono (ev_pos _ ℓ) (run_ht_anti hs hrun ham (haT _ hm) ℓ) (hsup_pos _)
  have hρ0 : ∀ m < Ntot, 0 ≤ ρ m := by
    intro m hm
    rw [hρ]
    apply Real.logb_nonneg one_lt_two
    rw [one_le_div (hsup_pos _)]
    exact sup'_le _ _ fun k hk => (bin_lt_ht hs _ (hlow_a m hm k hk)).le
  have hmain := pair_total hr1 hK10 F inc Ex hinc0 Ntot a b ρ brk hab hba hcontr hph hgap hF0 hamp hρm hρ0
  -- the global height potential (frozen after `T`)
  set L := heightPot (fun t => (g (min t T)).st.1) (ev φ) hmin with hL
  have hLmono : ∀ t t', t ≤ t' → L t' ≤ L t := by
    intro t t' htt
    simp only [hL, heightPot]
    refine sum_le_sum fun k _ => ?_
    exact lg_le_lg hs.hm (ev_pos _ k) (run_ht_anti hs hrun (min_le_min_right T htt) (min_le_right _ _) k)
  have hLnn : ∀ t, 0 ≤ L t := fun t => sum_nonneg fun k _ => lg_nonneg hs.hm (hmin_le hs _ k)
  have hL0 : L 0 ≤ n * X := by
    simp only [hL, heightPot, Nat.zero_min]
    calc ∑ k, Real.logb 2 (ev φ ((g 0).st.1 k) / hmin) ≤ ∑ _k : Fin n, X :=
          sum_le_sum fun k _ => lg_le_lg hs.hm (ev_pos _ k) (hH0 k)
      _ = n * X := by simp
  -- the episode ratio at the first reset
  have hρfirst : 0 < Ntot → ρ 0 ≤ X := by
    intro _
    rw [hρ]
    obtain ⟨k, hk⟩ := hKne
    have h1 : ev φ ((g (a 0)).st.1 ℓ) ≤ H0 := (run_ht_anti hs hrun (Nat.zero_le _) (haT 0 hNpos) ℓ).trans (hH0 ℓ)
    have h2 : hmin ≤ K.sup' ⟨k, hk⟩ fun k => ev φ ((g (a 0)).st.1 k) :=
      (hmin_le hs _ k).trans (le_sup' (fun k => ev φ ((g (a 0)).st.1 k)) hk)
    apply Real.logb_le_logb_of_le one_lt_two (div_pos (ev_pos _ ℓ) (hsup_pos _))
    exact div_le_div₀ (by linarith [hs.hm]) h1 hs.hm h2
  -- the episode ratio at later episode starts: the causal chain
  have hρstart : ∀ m, 0 < m → m < Ntot → brk (m - 1) → ρ m ≤ n + 1 + L (b (m - 1)) - L (a m) := by
    intro m hm0 hmN hbk
    have hm1 : m - 1 + 1 = m := by omega
    have hr := (hσf (m - 1) (by omega)).1
    have hclr : Clean hmin (g (rr (m - 1))).st (bin hmin (g (rr (m - 1))).st ℓ) := hr.1.1.2.1
    have hfz := frozen hs hrun (Nat.le_succ (rr (m - 1))) (hrrT (m - 1) (by omega)) hclr
      (fun u h1 h2 => by rw [show u = rr (m - 1) by omega]; exact hr.2.1)
    obtain ⟨hbins, -, hcl1⟩ := hfz (rr (m - 1) + 1) (Nat.le_succ _) le_rfl
    have hba' := hba (m - 1) (by omega)
    rw [hm1] at hba'
    rw [hρ]
    refine episode_start_ratio hs hrun hKne hba' (haT m hmN) ?_ ?_ ?_
    · rw [hb, hbins ℓ]; exact hcl1
    · intro k hk; rw [hb, hbins k, hbins ℓ]; exact (hσf (m - 1) (by omega)).2.2.1 k hk
    · obtain ⟨t, ht1, ht2, k, hk, hne⟩ := hbk
      rw [hm1] at ht2
      refine ⟨t, ?_, ?_, k, hk, hne⟩
      · rw [hb]
        by_contra hc; push Not at hc
        have : t = rr (m - 1) := by omega
        subst this
        exact hne (hphNM (m - 1) (by omega) _ (ha (m - 1) (by omega)).1 (by rw [hb]; omega) k hk)
      · by_contra hc; push Not at hc
        exact hne (hphNM m hmN t hc (by rw [hb]; omega) k hk)
  -- the number of episodes
  have hnc := noncalm_le hs hrun hH0
  set NC := (range T).filter fun t => ¬ Calm hmin g t with hNC
  have hB : ((starts Ntot brk).card : ℝ) ≤ n * X + 1 := by
    set BR := (range Ntot).filter fun m => m + 1 < Ntot ∧ brk m with hBR
    have hsub : starts Ntot brk ⊆ insert 0 (BR.image (· + 1)) := by
      intro m hm
      obtain ⟨hmN, h0 | hbk⟩ := mem_filter.1 hm
      · exact mem_insert.2 (Or.inl h0)
      · by_cases hm0 : m = 0
        · exact mem_insert.2 (Or.inl hm0)
        · refine mem_insert.2 (Or.inr (mem_image.2 ⟨m - 1, mem_filter.2 ⟨mem_range.2 (by
            have := mem_range.1 hmN; omega), by have := mem_range.1 hmN; omega, hbk⟩, by omega⟩))
    have hBRnc : BR.card ≤ NC.card := by
      let f : ℕ → ℕ := fun m => if h : ∃ t, rr m ≤ t ∧ t < rr (m + 1) ∧ ¬ Calm hmin g t then Nat.find h else 0
      have hf : ∀ m ∈ BR, rr m ≤ f m ∧ f m < rr (m + 1) ∧ ¬ Calm hmin g (f m) := by
        intro m hm
        obtain ⟨hmN, hm1, hbk⟩ := mem_filter.1 hm
        have hex : ∃ t, rr m ≤ t ∧ t < rr (m + 1) ∧ ¬ Calm hmin g t :=
          break_noncalm hs hrun (hrr_le m (m + 1) (by omega) hm1) (hrrT (m + 1) hm1).le
            (hσf m (mem_range.1 hmN)).1.1.1.2.1 (hσf m (mem_range.1 hmN)).2.2.1 hbk
        simp only [f, dif_pos hex]
        exact Nat.find_spec hex
      refine card_le_card_of_injOn f (fun m hm => ?_) (fun m₁ hm₁ m₂ hm₂ heq => ?_)
      · obtain ⟨-, h2, h3⟩ := hf m hm
        have hm1 := (mem_filter.1 hm).2.1
        exact mem_filter.2 ⟨mem_range.2 (lt_trans h2 (hrrT _ hm1)), h3⟩
      · by_contra hne
        obtain ⟨a1, b1, -⟩ := hf m₁ hm₁
        obtain ⟨a2, b2, -⟩ := hf m₂ hm₂
        have h1 := (mem_filter.1 hm₁).2.1
        have h2 := (mem_filter.1 hm₂).2.1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hrr_le (m₁ + 1) m₂ (by omega) (by omega); simp only at heq; omega
        · have := hrr_le (m₂ + 1) m₁ (by omega) (by omega); simp only at heq; omega
    have h1 := card_le_card hsub
    have h2 := card_insert_le 0 (BR.image (· + 1))
    have h3 := card_image_le (s := BR) (f := (· + 1))
    have h4 : ((starts Ntot brk).card : ℝ) ≤ NC.card + 1 := by exact_mod_cast (by omega)
    linarith
  -- the Euclidean steps of the span
  set span := Ico (a 0) (b (Ntot - 1)) with hspan
  have hspanT : ∀ t ∈ span, t < T := fun t ht => by
    have := (mem_Ico.1 ht).2; rw [hb] at this; have := hrrT (Ntot - 1) (by omega); omega
  set E := ((Ex.filter (· ∈ span)).card : ℝ) with hE
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  have hExNC : (Ex.filter (· ∈ span)).card ≤ NC.card := by
    refine card_le_card fun t ht => ?_
    obtain ⟨ht1, -⟩ := mem_filter.1 ht
    obtain ⟨htr, i, j, hmv⟩ := mem_filter.1 ht1
    exact mem_filter.2 ⟨htr, move_not_calm hs hmv⟩
  have hEle : E ≤ n * X + 1 := by
    have : E ≤ NC.card := by rw [hE]; exact_mod_cast hExNC
    linarith
  -- the increments
  set C := ∑ t ∈ range T, Real.logb 2 (ev φ ((g t).st.1 ℓ) / ev φ ((g (t + 1)).st.1 ℓ)) with hC
  have hlr : ∀ t < T, 0 ≤ Real.logb 2 (ev φ ((g t).st.1 ℓ) / ev φ ((g (t + 1)).st.1 ℓ)) := fun t ht =>
    Real.logb_nonneg one_lt_two (by rw [one_le_div (ev_pos _ ℓ)]; exact step_ht_le hs (hrun t ht) ℓ)
  have hI : ∑ t ∈ span, inc t ≤ 12 * E + C := by
    have e1 : ∑ t ∈ span, inc t = ∑ t ∈ span.filter (fun t => ∃ i j, MoveStep (g t) (g (t + 1)) i j),
        (12 + Real.logb 2 (ev φ ((g t).st.1 ℓ) / ev φ ((g (t + 1)).st.1 ℓ))) := by
      rw [sum_filter]
      refine sum_congr rfl fun t ht => ?_
      rw [hinc, if_pos (hspanT t ht)]
      unfold incE
      rfl
    have e2 : span.filter (fun t => ∃ i j, MoveStep (g t) (g (t + 1)) i j) = Ex.filter (· ∈ span) := by
      ext t
      simp only [mem_filter, hEx, mem_range]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨hspanT t h1, h2⟩, h1⟩
      · rintro ⟨⟨-, h2⟩, h1⟩; exact ⟨h1, h2⟩
    rw [e1, sum_add_distrib, sum_const, nsmul_eq_mul, e2]
    have h3 : ∑ t ∈ Ex.filter (· ∈ span), Real.logb 2 (ev φ ((g t).st.1 ℓ) / ev φ ((g (t + 1)).st.1 ℓ)) ≤ C := by
      refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t ht _ => hlr t (mem_range.1 ht))
      exact (mem_filter.1 (mem_filter.1 ht).1).1
    rw [hE]
    linarith
  have hCX : C ≤ X := by
    have e : C = ∑ t ∈ range T, (Real.logb 2 (ev φ ((g t).st.1 ℓ)) - Real.logb 2 (ev φ ((g (t + 1)).st.1 ℓ))) :=
      sum_congr rfl fun t _ => Real.logb_div (ev_pos _ ℓ).ne' (ev_pos _ ℓ).ne'
    rw [e, sum_range_telescope (fun t => Real.logb 2 (ev φ ((g t).st.1 ℓ))) T, ← Real.logb_div (ev_pos _ ℓ).ne'
      (ev_pos _ ℓ).ne']
    apply Real.logb_le_logb_of_le one_lt_two (div_pos (ev_pos _ ℓ) (ev_pos _ ℓ))
    exact div_le_div₀ (by linarith [hs.hm]) (hH0 ℓ) hs.hm (hmin_le hs _ ℓ)
  exact pair_final (n := (n : ℝ)) hn' hX hab hba hmain hρfirst hρstart hLmono hL0 hLnn hB hEle hE0 hI hCX
end PairBound


/-! ### The global count (log 28 §9) and the main theorem (§10) -/

section Global

variable (hs : Setting B φ w0 hmin)
include hs

/-- The size of the PSD set never grows by more than one per step, and it only shrinks at a bin change, a
completed reset, or a fresh selection. -/
lemma psi_step {g : ℕ → Cfg B φ} {t : ℕ} (h : LStep hmin (g t) (g (t + 1))) :
    (g (t + 1)).I.card ≤ (g t).I.card + 1 ∧
      ((g (t + 1)).I.card < (g t).I.card →
        ¬ Calm hmin g t ∨ (∃ y σ, ResetAt hmin g t y σ) ∨ ∃ y, FreshSel hmin g t y) := by
  rcases h with ⟨-, hb, hth, hst, -, hI⟩ | ⟨hfr, hnb, hcur, hσI, hbin, hp, hst, hctl⟩ |
    ⟨hfr, hnb, hsel, hbin, hp, hmin', hst, hctl⟩ | ⟨-, -, hij, -, hp, hlt, hth, hst, -, hI⟩
  · rw [hI]; simp only [card_empty]
    exact ⟨by omega, fun _ => Or.inl (move_not_calm hs (blocked_move hs hb hth hst))⟩
  · rename_i y σ
    have hf := fire_of_noblock hs hnb hbin hp hst
    unfold macNext at hctl
    by_cases hb : bin hmin (g (t + 1)).st y = bin hmin (g t).st y
    · rw [if_pos hb] at hctl
      rw [(Prod.mk.inj hctl).2]
      exact ⟨by omega, fun h => absurd h (lt_irrefl _)⟩
    · rw [if_neg hb] at hctl
      rw [(Prod.mk.inj hctl).2]; simp only [card_empty]
      exact ⟨by omega, fun _ => Or.inl fun hc => hb (hc y)⟩
  · rename_i y σ
    have hf := fire_of_noblock hs hnb hbin hp hst
    unfold selNext at hctl
    by_cases hb : bin hmin (g (t + 1)).st y = bin hmin (g t).st y
    · rw [if_neg (not_not.mpr hb)] at hctl
      have hcalm := calm_of_fire hs hf hb
      by_cases hpsd : PSDsel hmin (g t).st y (insert σ (if (g t).cur = some y then (g t).I else ∅))
      · rw [if_pos hpsd] at hctl
        obtain ⟨hc1, hc2⟩ := Prod.mk.inj hctl
        rw [hc2]
        refine ⟨?_, fun hlt => ?_⟩
        · refine (card_insert_le _ _).trans ?_
          split_ifs <;> simp
        · right; right
          refine ⟨y, hfr, fun hcy => ?_, fun _ => hc1⟩
          rw [if_pos hcy] at hlt
          have hσ : σ ∉ (g t).I := fun hσ => hsel ⟨hcy, σ, hσ, hbin, hp⟩
          rw [card_insert_of_notMem hσ] at hlt; omega
      · rw [if_neg hpsd] at hctl
        rw [(Prod.mk.inj hctl).2]; simp only [card_empty]
        exact ⟨by omega, fun _ => Or.inr (Or.inl ⟨y, σ, select_reset hs hfr hnb hbin hp hst (by
          unfold selNext; rw [if_neg (not_not.mpr hb), if_neg hpsd]; exact hctl) hb (by unfold I0; exact hpsd)⟩)⟩
    · rw [if_pos hb] at hctl
      rw [(Prod.mk.inj hctl).2]; simp only [card_empty]
      exact ⟨by omega, fun _ => Or.inl fun hc => hb (hc y)⟩
  · rw [hI]; simp only [card_empty]
    exact ⟨by omega, fun _ => Or.inl (move_not_calm hs ⟨⟨hij, hp, hlt⟩, hth, hst⟩)⟩

/-- Every macro-step is a bin change, a completed reset, a growth of the PSD set, or a fresh selection. -/
lemma macro_class {g : ℕ → Cfg B φ} {t : ℕ} (h : IsMacro hmin (g t) (g (t + 1))) :
    ¬ Calm hmin g t ∨ (∃ y σ, ResetAt hmin g t y σ) ∨ (g (t + 1)).I.card = (g t).I.card + 1 ∨
      ∃ y, FreshSel hmin g t y := by
  rcases h with ⟨-, hb, hth, hst, -, -⟩ | ⟨hfr, hnb, hsel, hbin, hp, hmin', hst, hctl⟩ |
    ⟨-, -, hij, -, hp, hlt, hth, hst, -, -⟩
  · exact Or.inl (move_not_calm hs (blocked_move hs hb hth hst))
  · rename_i y σ
    have hf := fire_of_noblock hs hnb hbin hp hst
    by_cases hb : bin hmin (g (t + 1)).st y = bin hmin (g t).st y
    · have hcalm := calm_of_fire hs hf hb
      by_cases hpsd : PSDsel hmin (g t).st y (insert σ (if (g t).cur = some y then (g t).I else ∅))
      · have hctl' := hctl
        unfold selNext at hctl'
        rw [if_neg (not_not.mpr hb), if_pos hpsd] at hctl'
        obtain ⟨hc1, hc2⟩ := Prod.mk.inj hctl'
        by_cases hcy : (g t).cur = some y
        · right; right; left
          rw [hc2, if_pos hcy]
          have hσ : σ ∉ (g t).I := fun hσ => hsel ⟨hcy, σ, hσ, hbin, hp⟩
          exact card_insert_of_notMem hσ
        · right; right; right
          exact ⟨y, hfr, hcy, fun _ => hc1⟩
      · exact Or.inr (Or.inl ⟨y, σ, select_reset hs hfr hnb hbin hp hst hctl hb (by unfold I0; exact hpsd)⟩)
    · exact Or.inl fun hc => hb (hc y)
  · exact Or.inl (move_not_calm hs ⟨⟨hij, hp, hlt⟩, hth, hst⟩)


open Classical in
/-- **The completed resets of a run**: at most `10⁷(n+1)¹³(X+1)` (log 28 §9). -/
theorem resets_bound {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) (h0 : (g 0).cur = none) {H0 : ℝ}
    (hH0 : ∀ k, ev φ ((g 0).st.1 k) ≤ H0) (hn : 1 ≤ n) :
    ((((range T).filter fun t => ∃ y σ, ResetAt hmin g t y σ).card : ℕ) : ℝ) ≤
      10 ^ 7 * ((n : ℝ) + 1) ^ 13 * (Real.logb 2 (H0 / hmin) + 1) := by
  set X := Real.logb 2 (H0 / hmin)
  have hmH : hmin ≤ H0 := (hmin_le hs (g 0).st ⟨0, hn⟩).trans (hH0 _)
  have hX : 0 ≤ X := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hs.hm]; linarith)
  set Pat := (univ : Finset (Finset (Fin n))).filter fun K => 1 ≤ K.card ∧ K.card ≤ 10 with hPat
  have hsub : ((range T).filter fun t => ∃ y σ, ResetAt hmin g t y σ) ⊆
      ((univ : Finset (Fin n)) ×ˢ Pat).biUnion fun p => (range T).filter fun t => Charged hmin g t p.1 p.2 := by
    intro t ht
    obtain ⟨htT, y, σ, hr⟩ := mem_filter.1 ht
    set P := insert σ (I0 (g t) y)
    have hpp := pattAt_props hs hr.1.1.2.1 hr.2.2.1
    obtain ⟨-, -, hne, h10, -, -⟩ := hpp
    refine mem_biUnion.2 ⟨(y, pattAt (g t).st hmin y P), mem_product.2 ⟨mem_univ _, ?_⟩, ?_⟩
    · exact mem_filter.2 ⟨mem_univ _, card_pos.2 hne, h10⟩
    · exact mem_filter.2 ⟨htT, σ, hr, rfl⟩
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := (univ : Finset (Fin n)) ×ˢ Pat)
    (t := fun p => (range T).filter fun t => Charged hmin g t p.1 p.2)
  have h3 : ((((univ : Finset (Fin n)) ×ˢ Pat).biUnion fun p =>
      (range T).filter fun t => Charged hmin g t p.1 p.2).card : ℝ) ≤
      ∑ p ∈ (univ : Finset (Fin n)) ×ˢ Pat, (10 ^ 6 * ((n : ℝ) + 1) ^ 2 * (X + 1)) := by
    calc _ ≤ (∑ p ∈ (univ : Finset (Fin n)) ×ˢ Pat,
          ((range T).filter fun t => Charged hmin g t p.1 p.2).card : ℝ) := by
          exact_mod_cast h2
      _ ≤ _ := sum_le_sum fun p _ => pair_bound hs hrun h0 hH0 hn p.1 p.2
  rw [sum_const, card_product, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have hPc : (Pat.card : ℝ) ≤ 10 * (n : ℝ) ^ 10 := by
    have := card_patterns_le (ι := Fin n)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hM : 0 ≤ 10 ^ 6 * ((n : ℝ) + 1) ^ 2 * (X + 1) := by positivity
  have h4 : ((n * Pat.card : ℕ) : ℝ) * (10 ^ 6 * ((n : ℝ) + 1) ^ 2 * (X + 1)) ≤
      (n : ℝ) * (10 * (n : ℝ) ^ 10) * (10 ^ 6 * ((n : ℝ) + 1) ^ 2 * (X + 1)) := by
    push_cast
    apply mul_le_mul_of_nonneg_right _ hM
    exact mul_le_mul_of_nonneg_left hPc (Nat.cast_nonneg n)
  have h5 := reset_total_bound (n := n) hX
  have h1' : ((((range T).filter fun t => ∃ y σ, ResetAt hmin g t y σ).card : ℕ) : ℝ) ≤
      ((((univ : Finset (Fin n)) ×ˢ Pat).biUnion fun p =>
        (range T).filter fun t => Charged hmin g t p.1 p.2).card : ℝ) := by
    exact_mod_cast h1
  linarith

open Classical in
/-- **The macro-step count of every run** (log 28 §9): every run of the strategy from a configuration without
PSD set, with initial heights `≤ H₀`, makes at most `10¹³ n¹⁷ (X+1)` macro-steps (PSD-macro selections and
Euclidean macro-moves), `X = log₂(H₀/h_min)`. -/
theorem macro_count {g : ℕ → Cfg B φ} {T : ℕ} (hrun : Run hmin g T) (h0 : (g 0).cur = none) {H0 : ℝ}
    (hH0 : ∀ k, ev φ ((g 0).st.1 k) ≤ H0) (hn : 1 ≤ n) :
    ((((range T).filter fun t => IsMacro hmin (g t) (g (t + 1))).card : ℕ) : ℝ) ≤
      10 ^ 13 * (n : ℝ) ^ 17 * (Real.logb 2 (H0 / hmin) + 1) := by
  set X := Real.logb 2 (H0 / hmin) with hXdef
  have hmH : hmin ≤ H0 := (hmin_le hs (g 0).st ⟨0, hn⟩).trans (hH0 _)
  have hX : 0 ≤ X := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hs.hm]; linarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set NC := (range T).filter fun t => ¬ Calm hmin g t
  set Rs := (range T).filter fun t => ∃ y σ, ResetAt hmin g t y σ
  set Us := (range T).filter fun t => (g (t + 1)).I.card = (g t).I.card + 1
  set Fs := (range T).filter fun t => ∃ y, FreshSel hmin g t y
  set Ds := (range T).filter fun t => (g (t + 1)).I.card < (g t).I.card
  set Ms := (range T).filter fun t => IsMacro hmin (g t) (g (t + 1))
  have hNC : (NC.card : ℝ) ≤ n * X := noncalm_le hs hrun hH0
  have hRs : (Rs.card : ℝ) ≤ 10 ^ 7 * ((n : ℝ) + 1) ^ 13 * (X + 1) := resets_bound hs hrun h0 hH0 hn
  -- the macro-steps
  have hMs : Ms.card ≤ NC.card + Rs.card + Us.card + Fs.card := by
    have hsub : Ms ⊆ NC ∪ Rs ∪ Us ∪ Fs := by
      intro t ht
      obtain ⟨htT, hm⟩ := mem_filter.1 ht
      rcases macro_class hs hm with h | h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨htT, h⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨htT, h⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨htT, h⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨htT, h⟩)
    calc Ms.card ≤ (NC ∪ Rs ∪ Us ∪ Fs).card := card_le_card hsub
      _ ≤ (NC ∪ Rs ∪ Us).card + Fs.card := card_union_le _ _
      _ ≤ (NC ∪ Rs).card + Us.card + Fs.card := by have := card_union_le (NC ∪ Rs) Us; omega
      _ ≤ NC.card + Rs.card + Us.card + Fs.card := by have := card_union_le NC Rs; omega
  -- the growth steps of the PSD set
  have hDs : Ds.card ≤ NC.card + Rs.card + Fs.card := by
    have hsub : Ds ⊆ NC ∪ Rs ∪ Fs := by
      intro t ht
      obtain ⟨htT, hlt⟩ := mem_filter.1 ht
      rcases (psi_step hs (hrun t (mem_range.1 htT))).2 hlt with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨htT, h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨htT, h⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨htT, h⟩)
    calc Ds.card ≤ (NC ∪ Rs ∪ Fs).card := card_le_card hsub
      _ ≤ (NC ∪ Rs).card + Fs.card := card_union_le _ _
      _ ≤ NC.card + Rs.card + Fs.card := by have := card_union_le NC Rs; omega
  have hUs : (Us.card : ℝ) ≤ n + n * Ds.card := by
    have hpt : ∀ t ∈ range T, ((if t ∈ Us then 1 else 0 : ℝ) - if t ∈ Ds then (n : ℝ) else 0) ≤
        ((g (t + 1)).I.card : ℝ) - (g t).I.card := by
      intro t ht
      have hle := (psi_step hs (hrun t (mem_range.1 ht))).1
      have hcard : (g t).I.card ≤ n := by
        have := card_le_univ (g t).I; rwa [Fintype.card_fin] at this
      have hle' : ((g (t + 1)).I.card : ℝ) ≤ (g t).I.card + 1 := by exact_mod_cast hle
      have hcard' : ((g t).I.card : ℝ) ≤ n := by exact_mod_cast hcard
      by_cases hU : t ∈ Us
      · have hU' : ((g (t + 1)).I.card : ℝ) = (g t).I.card + 1 := by exact_mod_cast (mem_filter.1 hU).2
        have hD : t ∉ Ds := fun hD => by have := (mem_filter.1 hD).2; have := (mem_filter.1 hU).2; omega
        rw [if_pos hU, if_neg hD]; linarith
      · by_cases hD : t ∈ Ds
        · rw [if_neg hU, if_pos hD]
          have : (0 : ℝ) ≤ (g (t + 1)).I.card := Nat.cast_nonneg _
          linarith
        · rw [if_neg hU, if_neg hD]
          have h1 : ¬ (g (t + 1)).I.card = (g t).I.card + 1 := fun h => hU (mem_filter.2 ⟨ht, h⟩)
          have h2 : ¬ (g (t + 1)).I.card < (g t).I.card := fun h => hD (mem_filter.2 ⟨ht, h⟩)
          have : (g (t + 1)).I.card = (g t).I.card := by omega
          rw [this]; simp
    have hsum := sum_le_sum hpt
    have htel : ∑ t ∈ range T, (((g (t + 1)).I.card : ℝ) - (g t).I.card) = (g T).I.card - (g 0).I.card := by
      have := sum_range_telescope (fun t => -(((g t).I.card : ℝ))) T
      simp only [neg_sub_neg] at this
      linarith
    rw [htel, sum_sub_distrib, sum_ite_mem, sum_ite_mem, sum_const, sum_const,
      inter_eq_right.2 (filter_subset _ _), inter_eq_right.2 (filter_subset _ _)] at hsum
    simp only [nsmul_eq_mul, mul_one] at hsum
    have hT : ((g T).I.card : ℝ) ≤ n := by
      have := card_le_univ (g T).I; rw [Fintype.card_fin] at this; exact_mod_cast this
    have h0' : (0 : ℝ) ≤ (g 0).I.card := Nat.cast_nonneg _
    linarith
  -- fresh selections
  have hFs : (Fs.card : ℝ) ≤ n * (NC.card + 1) := by
    have hsub : Fs ⊆ univ.biUnion fun y => (range T).filter fun t => FreshSel hmin g t y := by
      intro t ht
      obtain ⟨htT, y, hy⟩ := mem_filter.1 ht
      exact mem_biUnion.2 ⟨y, mem_univ _, mem_filter.2 ⟨htT, hy⟩⟩
    have hy : ∀ y, ((range T).filter fun t => FreshSel hmin g t y).card ≤ NC.card + 1 := by
      intro y
      set A := (range T).filter fun t => FreshSel hmin g t y
      by_cases hA : A.Nonempty
      · have h := sep_card A NC (fun t ht t' ht' hlt => by
          obtain ⟨u, h1, h2, h3⟩ := fresh_sep hs hrun hlt (mem_range.1 (mem_filter.1 ht').1)
            (mem_filter.1 ht).2 (mem_filter.1 ht').2
          exact ⟨u, mem_filter.2 ⟨mem_range.2 (lt_trans h2 (mem_range.1 (mem_filter.1 ht').1)), h3⟩, h1, h2⟩) hA
        have := card_le_card (filter_subset (· < A.max' hA) NC)
        omega
      · rw [not_nonempty_iff_eq_empty.1 hA]; simp
    have h1 := card_le_card hsub
    have h2 := card_biUnion_le (s := univ) (t := fun y => (range T).filter fun t => FreshSel hmin g t y)
    have h3 : ∑ y ∈ (univ : Finset (Fin n)), ((range T).filter fun t => FreshSel hmin g t y).card ≤
        ∑ _y ∈ (univ : Finset (Fin n)), (NC.card + 1) := sum_le_sum fun y _ => hy y
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h3
    have : Fs.card ≤ n * (NC.card + 1) := by omega
    exact_mod_cast this
  -- the final arithmetic
  have hMs' : (Ms.card : ℝ) ≤ NC.card + Rs.card + Us.card + Fs.card := by exact_mod_cast hMs
  have hDs' : (Ds.card : ℝ) ≤ NC.card + Rs.card + Fs.card := by exact_mod_cast hDs
  set E0 : ℝ := NC.card + 1 with hE0
  have hE0le : E0 ≤ n * X + 1 := by linarith
  have hE0nn : 0 ≤ E0 := by positivity
  have hR0 : (0 : ℝ) ≤ Rs.card := Nat.cast_nonneg _
  have hNC0 : (0 : ℝ) ≤ NC.card := Nat.cast_nonneg _
  have hNm : (Ms.card : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ 4 * (Rs.card + n * E0) + E0 := by
    have hA : (Ms.card : ℝ) ≤ ((n : ℝ) + 1) * Rs.card + ((n : ℝ) + 1) ^ 2 * E0 := by
      have h1 : (Fs.card : ℝ) ≤ n * E0 := by rw [hE0]; exact hFs
      have e1 : (n : ℝ) * Ds.card ≤ n * (NC.card + Rs.card + Fs.card) :=
        mul_le_mul_of_nonneg_left hDs' (by positivity)
      have e2 : ((n : ℝ) + 1) * Fs.card ≤ ((n : ℝ) + 1) * (n * E0) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have e3 : (NC.card : ℝ) = E0 - 1 := by rw [hE0]; ring
      rw [e3] at e1 hMs'
      nlinarith
    have hp24 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hp14 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hB1 : ((n : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) ^ 4 := by nlinarith
    have hB2 : ((n : ℝ) + 1) ^ 2 ≤ 2 * ((n : ℝ) + 1) ^ 4 * n := by nlinarith
    have f1 := mul_le_mul_of_nonneg_right hB1 hR0
    have f2 := mul_le_mul_of_nonneg_right hB2 hE0nn
    nlinarith
  exact macro_bound hn hX hRs hE0le hE0nn hNm


open Classical in
/-- **The linear accelerated descent theorem** (prover log 28). In the descent setting (`B` skew, `φ` generic with
positive system `P_φ = w₀Δ⁺`, `0 < h_min ≤ h` on `P_φ`), from every state `Γ₀` with heights `≤ H₀` the
bin-ordered witnessed descent strategy runs to a halt; the halted state is `Π_φ` up to order; and the run makes
at most `10¹³ n¹⁷ (X + 1)` macro-steps, `X = log₂(H₀/h_min)`. -/
theorem lin28_main (hn : 1 ≤ n) (Γ₀ : St B φ) {H0 : ℝ} (hH0 : ∀ k, ev φ (Γ₀.1 k) ≤ H0) :
    ∃ (T : ℕ) (g : ℕ → Cfg B φ), g 0 = ⟨Γ₀, none, ∅⟩ ∧ Run hmin g T ∧ (∀ c', ¬ LStep hmin (g T) c') ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, (g T).st.1 i = w0 *ᵥ simple (π i)) ∧
      ((((range T).filter fun t => IsMacro hmin (g t) (g (t + 1))).card : ℕ) : ℝ) ≤
        10 ^ 13 * (n : ℝ) ^ 17 * (Real.logb 2 (H0 / hmin) + 1) := by
  obtain ⟨T, g, hg0, hrun, hstop⟩ := exists_halt hs H0 _ ⟨Γ₀, none, ∅⟩ hH0 rfl
  have h0 : (g 0).cur = none := by rw [hg0]
  have hH0' : ∀ k, ev φ ((g 0).st.1 k) ≤ H0 := by rw [hg0]; exact hH0
  exact ⟨T, g, hg0, hrun, hstop, halt_pi hs (g T) hstop, macro_count hs hrun h0 hH0' hn⟩

end Global

open Classical in
/-- **The linear accelerated descent theorem**, with `h_min` given by the target simple roots: for `B` skew, a
target chamber `w₀` (`P_φ = w₀Δ⁺`) and `0 < h ≤ φ(w₀ e_i)` for all `i`, from every state `Γ₀` with heights `≤ H₀`
the strategy halts at `Π_φ` after at most `10¹³ n¹⁷ (log₂(H₀/h) + 1)` macro-steps. -/
theorem lin28_main_simple {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} (hB : IsSkew B) (hw0 : IsW (cartan B) w0)
    (hP : PosSys B φ = WPos B w0) {h : ℝ} (hh : 0 < h) (hsimple : ∀ i, h ≤ ev φ (w0 *ᵥ simple i))
    (hn : 1 ≤ n) (Γ₀ : St B φ) {H0 : ℝ} (hH0 : ∀ k, ev φ (Γ₀.1 k) ≤ H0) :
    ∃ (T : ℕ) (g : ℕ → Cfg B φ), g 0 = ⟨Γ₀, none, ∅⟩ ∧ Run h g T ∧ (∀ c', ¬ LStep h (g T) c') ∧
      (∃ π : Equiv.Perm (Fin n), ∀ i, (g T).st.1 i = w0 *ᵥ simple (π i)) ∧
      ((((range T).filter fun t => IsMacro h (g t) (g (t + 1))).card : ℕ) : ℝ) ≤
        10 ^ 13 * (n : ℝ) ^ 17 * (Real.logb 2 (H0 / h) + 1) := by
  have hs : Setting B φ w0 h := ⟨hB, hw0, hP, hh, by rw [hP]; exact height_ge_of_simple hB hh.le hsimple⟩
  exact lin28_main hs hn Γ₀ hH0


end QuiverMutation.Lin28

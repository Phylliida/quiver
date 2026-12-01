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

end QuiverMutation.Lin28

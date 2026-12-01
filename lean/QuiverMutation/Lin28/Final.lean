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

end QuiverMutation.Lin28

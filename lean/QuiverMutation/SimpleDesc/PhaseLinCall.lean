import QuiverMutation.SimpleDesc.PhaseLinDeficit

/-!
# LPB: the deficit along one call (`LPB-PROOF.md` Lemma 4.3 steps 1–2, the in-call part of Lemma 4.4)

For a call (target `y`, context `c`) with reset trace `Ws 0 = 0, …, Ws N` (`CallTrace`) and a witness `(K, v)` of
`S`, put `Vt W = ht W · (4620 − score W)` (the deficit `V(Y) = h(Y)(4620 − P(Y))` of the target `Y = e_y − W`).

* `trace_deficit`: between phase boundaries `φ₀ ≤ φ₁`, `Vt` drops by at least
  `Σ_{φ₀ ≤ φ < φ₁} h(Y_{φ+1}) · Σ_K (Ws(φ+1) − Ws φ)` (the payments of Lemma 4.4);
* `end_deficit`: the written column `ε (e_y − W)` has deficit `≤ Vt (Ws N)` (unflipped: monotone; flipped:
  `flip_deficit` with the pre-flip state of `LQ`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGCharge

variable {n : ℕ}

/-- The deficit of the target `e_y − W`. -/
def Vt (c : Ctx n) (K : Finset (Fin n)) (v W : Vec n) : ℤ := c.ht W * (4620 - score c K v W)

section Call

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P) {Mt : Mat n}
  {c : Ctx n} (hF : FInv U h₀ c.E c.h Mt) {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y))
  {F : Fuel} {N : ℕ} {Ws : ℕ → Vec n} {As : ℕ → Finset (Fin n)}

lemma trace_big (hcO : CtxOK c) (ct : CallTrace U Mt c F 0 N Ws As) :
    ∀ φ ≤ N, 31 * c.H < 32 * c.ht (Ws φ) := by
  intro φ hφ
  rcases φ with _ | φ
  · rw [ct.start]; have := hcO.Hpos; simp [Ctx.ht, Ctx.H] at *; omega
  · exact (ct.tr φ (by omega)).1.big

lemma trace_supp (ct : CallTrace U Mt c F 0 N Ws As) : ∀ φ ≤ N, ∀ l, Ws φ l ≠ 0 → c.inS l := by
  intro φ hφ l hl
  rcases φ with _ | φ
  · rw [ct.start] at hl; simp at hl
  · exact (ct.tr φ (by omega)).1.WS l hl

include hU hV hF hc

/-- Tallness of every phase boundary of the call. -/
lemma trace_tall (ct : CallTrace U Mt c F 0 N Ws As) {K : Finset (Fin n)} {v : Vec n}
    (hKS : ∀ a ∈ K, c.inS a) (hW : Witness (SG c) K v 231) (hK10 : K.card ≤ 10) (hK : K.Nonempty) :
    ∀ φ ≤ N, score c K v (Ws φ) < 2310 := by
  have hcO := ctxOK_of_frame hU hF hc
  intro φ hφ
  rw [score_eq hU hF]
  refine tall_ghost hU hF hV hc hKS hW hK10 hK (legal_root hU hF hc (ct.legal φ hφ)) fun a ha => ?_
  rw [← ht_eq hU hF]
  have h1 := trace_big hcO ct φ hφ
  have h2 := hKS a ha
  have h3 := hcO.Hpos
  unfold Ctx.inS at h2
  omega

/-- **The deficit between phase boundaries of a call** (payments of Lemma 4.4). -/
theorem trace_deficit (ct : CallTrace U Mt c F 0 N Ws As) {K : Finset (Fin n)} {v : Vec n}
    (hKS : ∀ a ∈ K, c.inS a) (hW : Witness (SG c) K v 231) (hK10 : K.card ≤ 10) (hK : K.Nonempty)
    (φ₀ : ℕ) : ∀ φ₁, φ₀ ≤ φ₁ → φ₁ ≤ N →
      Vt c K v (Ws φ₁) + ∑ φ ∈ Ico φ₀ φ₁, c.ht (Ws (φ + 1)) * ∑ l ∈ K, (Ws (φ + 1) l - Ws φ l) ≤
        Vt c K v (Ws φ₀) := by
  have hcO := ctxOK_of_frame hU hF hc
  intro φ₁ h01
  induction φ₁, h01 using Nat.le_induction with
  | base => intro _; simp
  | succ φ hφ ih =>
    intro hφN
    have ih := ih (by omega)
    have htr := (ct.tr φ (by omega)).1
    have hstep := keep_deficit hU hF hV hc hKS hW (Wa := Ws φ) (Wb := Ws (φ + 1)) htr.mono
      (fun l hl => htr.inS l (htr.supp l hl)) (by have := htr.big; have := hcO.Hpos; omega)
      (by have := trace_tall hU hV hF hc ct hKS hW hK10 hK φ (by omega); omega)
    rw [Finset.sum_Ico_succ_top hφ]
    unfold Vt at ih ⊢
    linarith

/-- **The written column**: its deficit is at most that of the last phase start. -/
theorem end_deficit (ct : CallTrace U Mt c F 0 N Ws As) {K : Finset (Fin n)} {v : Vec n}
    (hKS : ∀ a ∈ K, c.inS a) (hW : Witness (SG c) K v 231) (hK10 : K.card ≤ 10) (hK : K.Nonempty)
    {W : Vec n} {ε : ℤ} (hq : LQ U Mt c (Ws N) W ε)
    (hz : ε = -1 → IsRealRoot (U + Uᵀ) (Mt *ᵥ (ev c.y - W))) :
    ε * c.ht W * (4620 - ε * score c K v W) ≤ Vt c K v (Ws N) := by
  have hcO := ctxOK_of_frame hU hF hc
  obtain ⟨⟨hW0, hWS, hcase⟩, W₀, A, Wp, hNW₀, hTp, hLp, hpW, hfl⟩ := hq
  have htallN := trace_tall hU hV hF hc ct hKS hW hK10 hK N le_rfl
  have hsuppN := trace_supp ct N le_rfl
  -- from `Ws N` to the pre-flip state `Wp`
  have hNp : ∀ l, Ws N l ≤ Wp l := fun l => le_trans (hNW₀ l) (hTp.mono l)
  have hpS : ∀ l, Wp l ≠ Ws N l → c.inS l := fun l hl => by
    by_cases h0 : Wp l = 0
    · exact hsuppN l (by rw [h0] at hl; exact Ne.symm hl)
    · exact hTp.WS l h0
  have hk1 := keep_deficit hU hF hV hc hKS hW hNp hpS (by have := hTp.big; have := hcO.Hpos; omega)
    (by omega)
  have hsum0 : 0 ≤ c.ht Wp * ∑ l ∈ K, (Wp l - Ws N l) :=
    mul_nonneg (by have := hTp.big; have := hcO.Hpos; omega) (sum_nonneg fun l _ => by have := hNp l; omega)
  rcases hcase with ⟨rfl, hneg, -⟩ | ⟨rfl, hpos, -⟩ | ⟨rfl, hbig, -, -⟩
  · -- flipped
    have hf := flip_deficit hU hF hV hc hKS hW hK10 hK hLp hTp.big (hfl rfl) hneg (hz rfl)
    unfold Vt
    nlinarith
  · -- dropped, unflipped: monotone from `Ws N` to `W`
    have hNW : ∀ l, Ws N l ≤ W l := fun l => le_trans (hNp l) (hpW l)
    have hk := keep_deficit hU hF hV hc hKS hW hNW (fun l hl => by
      by_cases h0 : W l = 0
      · exact hsuppN l (by rw [h0] at hl; exact Ne.symm hl)
      · exact hWS l h0) hpos.le (by omega)
    have : 0 ≤ c.ht W * ∑ l ∈ K, (W l - Ws N l) :=
      mul_nonneg hpos.le (sum_nonneg fun l _ => by have := hNW l; omega)
    unfold Vt
    nlinarith
  · -- exhausted
    have hNW : ∀ l, Ws N l ≤ W l := fun l => le_trans (hNp l) (hpW l)
    have hk := keep_deficit hU hF hV hc hKS hW hNW (fun l hl => by
      by_cases h0 : W l = 0
      · exact hsuppN l (by rw [h0] at hl; exact Ne.symm hl)
      · exact hWS l h0) (by have := hcO.Hpos; omega) (by omega)
    have : 0 ≤ c.ht W * ∑ l ∈ K, (W l - Ws N l) :=
      mul_nonneg (by have := hcO.Hpos; omega) (sum_nonneg fun l _ => by have := hNW l; omega)
    unfold Vt
    nlinarith

end Call

/-- A part `K'` of a witness `K` with no edges from `K ∖ K'` into `K'` is again a witness. -/
lemma witness_sub {G : Mat n} {K K' : Finset (Fin n)} {v : Vec n} {M : ℤ} (hW : Witness G K v M)
    (hK' : K' ⊆ K) (hcut : ∀ i ∈ K, i ∉ K' → ∀ j ∈ K', G i j = 0) : Witness G K' v M := by
  refine ⟨fun i hi => hW.pos i (hK' hi), fun i hi => hW.le i (hK' hi), fun j hj => ?_⟩
  have := hW.col j (hK' hj)
  rw [← Finset.sum_subset hK' (fun i hi hni => by rw [hcut i hi hni j hj, mul_zero])] at this
  exact this

/-- **Connected witnesses** (`LPB-PROOF.md` (C5)): the component of any member in a witness (graph of nonzero
entries of `G`) is a witness. -/
lemma witness_comp {G : Mat n} {K : Finset (Fin n)} {v : Vec n} {M : ℤ}
    (hW : Witness G K v M) {j : Fin n} (hj : j ∈ K) : Witness G (comp G K j) v M :=
  witness_sub hW (comp_subset _ _ hj) fun i hi hni m hm => by
    by_contra h
    exact hni (comp_closed _ _ hm hi h)

end QuiverMutation.SimpleDesc.Phase

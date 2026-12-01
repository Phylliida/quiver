import QuiverMutation.LinN.WireCoreEG

/-!
# Theorem N, n⁵ form: the firing data of a run (the `SegHyp` inputs)

`docs/lean-ug/LINN-BLUEPRINT.md`, assembly step E (wiring). `segN ℓ : SegData (coreN …) ℓ (resetsN … ℓ)`:
the firing record of `ℓ` (`FiresAt`, amplitude `pr ℓ u`), the pairing `bil`, the exceptional steps `ExN ℓ`, with
every field proved from `firesAt_data`, `clean_obtuse` (pivots of a fold are obtuse to the lower roots), and the
reset data (`ResetData.fired`, `.fair`, `.patt`, `.fix`).
-/

namespace QuiverMutation.LinN

open Finset Lin28 Matrix Kac Accel

set_option linter.unusedSectionVars false

variable {n : ℕ} {B : Mat n} {φ : Fin n → ℝ} {w0 : Mat n} {hmin : ℝ}

section Fired

open Classical in
/-- The node at which `ℓ` fires at step `x`, if any. -/
noncomputable def firedN (hmin : ℝ) (g : ℕ → CfgN B φ) (ℓ : Fin n) (x : ℕ) : Option (Fin n) :=
  if h : ∃ u, FiresAt hmin g ℓ u x then some (Classical.choose h) else none

open Classical in
/-- The amplitude of the firing of `ℓ` at step `x` (`0` if none). -/
noncomputable def ampN (hmin : ℝ) (g : ℕ → CfgN B φ) (ℓ : Fin n) (x : ℕ) : ℤ :=
  if h : ∃ u, FiresAt hmin g ℓ u x then pr (g x).st ℓ (Classical.choose h) else 0

variable (hs : Setting B φ w0 hmin) {g : ℕ → CfgN B φ}

include hs in
lemma firedN_eq {ℓ v : Fin n} {x : ℕ} : firedN hmin g ℓ x = some v ↔ FiresAt hmin g ℓ v x := by
  classical
  unfold firedN
  constructor
  · intro h
    split_ifs at h with hex
    cases h; exact Classical.choose_spec hex
  · intro hv
    have hex : ∃ u, FiresAt hmin g ℓ u x := ⟨v, hv⟩
    rw [dif_pos hex, firesAt_unique hs (Classical.choose_spec hex) hv]

include hs in
lemma ampN_eq {ℓ v : Fin n} {x : ℕ} (hv : FiresAt hmin g ℓ v x) : ampN hmin g ℓ x = pr (g x).st ℓ v := by
  classical
  have hex : ∃ u, FiresAt hmin g ℓ u x := ⟨v, hv⟩
  unfold ampN; rw [dif_pos hex, firesAt_unique hs (Classical.choose_spec hex) hv]

include hs in
/-- A step changing `ℓ` that is not exceptional is a firing of `ℓ`. -/
lemma fires_of_change {T : ℕ} {ℓ : Fin n} {x : ℕ} (hxT : x < T) (hx : x ∉ ExN hmin g T ℓ)
    (hch : (g (x + 1)).st.1 ℓ ≠ (g x).st.1 ℓ) : ∃ σ, FiresAt hmin g ℓ σ x := by
  classical
  have : ∃ k σ, FoldStep hmin (g x) (g (x + 1)) ℓ k σ := by
    by_contra hno
    exact hx (mem_filter.2 ⟨mem_range.2 hxT, hch, hno⟩)
  obtain ⟨k, σ, hf⟩ := this
  by_cases hk : k = .round
  · subst hk; exact absurd (by rw [fold_round hf]) hch
  · exact ⟨σ, k, hk, hf⟩

end Fired

section Seg

variable (hs : Setting B φ w0 hmin) {g : ℕ → CfgN B φ} {T : ℕ} (hrun : RunN hmin g T) (h0 : (g 0).cur = none)
  {H0 : ℝ} (hH0 : ∀ k, ev φ ((g 0).st.1 k) ≤ H0) (hn : 1 ≤ n)

include hs hrun h0 in
/-- The roots of a reset pattern at the reset end are those at its reset round. -/
lemma patt_roots {ℓ : Fin n} {R : ℕ} (hR : R ∈ RsN hmin g T ℓ) {k : Fin n} (hk : k ∈ resetPat hmin g ℓ (R - 1)) :
    (g R).st.1 k = (g (lastRound hmin g ℓ (R - 1))).st.1 k := by
  have hd := rdN hs hrun h0 hR
  have hR1 := (mem_RsN.1 hR).1
  have hr := hd.rt; have hsr := hd.sr
  have hkl : k ∈ low hmin (g (phStart hmin g ℓ (R - 1))).st ℓ := by
    rw [mem_low]; exact patt_low hs hrun h0 hR hk
  rw [hd.fix R (by omega) (by omega) k hkl, hd.fix _ hsr (by omega) k hkl]

open Classical in
/-- **The firing data of `ℓ`.** -/
noncomputable def segN (ℓ : Fin n) : SegData (coreN hs hrun hH0 hn) ℓ (resetsN hs hrun h0 hH0 hn ℓ) where
  pr := bil (cartan B)
  fired := firedN hmin g ℓ
  amp := ampN hmin g ℓ
  Ex := ExN hmin g T ℓ
  Ex_lt := fun x hx => mem_range.1 (mem_filter.1 hx).1
  Ex_phase := fun R hR x hx hxR => by
    have hd := rdN hs hrun h0 hR
    obtain ⟨⟨k, σ, hf⟩, -⟩ := hd.calm x hxR.1 (by have := (mem_RsN.1 hR).1; have := hxR.2; omega)
    exact (mem_filter.1 hx).2.2 ⟨k, σ, hf⟩
  amp_pos := fun x _ v hv => by
    have hf := (firedN_eq hs).1 hv
    rw [ampN_eq hs hf]; exact (firesAt_data hs hf).2.2.1
  fire_self := fun x _ v hv => by
    have hf := (firedN_eq hs).1 hv
    obtain ⟨-, hvl, -, -, hupd, hoth⟩ := firesAt_data hs hf
    have hvℓ : v ≠ ℓ := fun e => not_mem_low_self _ _ (e ▸ hvl)
    refine ⟨by rw [ampN_eq hs hf]; rfl, ?_⟩
    show bil (cartan B) ((g (x + 1)).st.1 ℓ) ((g (x + 1)).st.1 v) =
      bil (cartan B) ((g x).st.1 ℓ) ((g x).st.1 v) - 2 * ampN hmin g ℓ x
    rw [hupd, hoth v hvℓ, bil_sub_smul_left, bil_self_two hs, ampN_eq hs hf]; unfold pr; ring
  other := fun x hxT hxE u huℓ hu hlow hne => by
    show bil (cartan B) ((g x).st.1 ℓ) ((g x).st.1 u) ≤ bil (cartan B) ((g (x + 1)).st.1 ℓ) ((g (x + 1)).st.1 u)
    change (g (x + 1)).st.1 u = (g x).st.1 u at hu
    rw [hu]
    by_cases hch : (g (x + 1)).st.1 ℓ = (g x).st.1 ℓ
    · rw [hch]
    · obtain ⟨σ, hf⟩ := fires_of_change hs hxT hxE hch
      have hσu : σ ≠ u := fun e => hne ((firedN_eq hs).2 (e ▸ hf))
      obtain ⟨hfr, hσl, hp, -, hupd, -⟩ := firesAt_data hs hf
      have hob := clean_obtuse hs _ hfr.2.1 (mem_low.1 hσl) hlow hσu
      rw [hupd, bil_sub_smul_left]
      unfold pr at hob hp ⊢
      nlinarith
  nbr := fun x _ u v hv huℓ hu hpr => by
    show bil (cartan B) ((g x).st.1 ℓ) ((g x).st.1 u) + ampN hmin g ℓ x ≤
      bil (cartan B) ((g (x + 1)).st.1 ℓ) ((g (x + 1)).st.1 u)
    change (g (x + 1)).st.1 u = (g x).st.1 u at hu
    change bil (cartan B) ((g x).st.1 u) ((g x).st.1 v) ≤ -1 at hpr
    have hf := (firedN_eq hs).1 hv
    obtain ⟨-, -, hp, -, hupd, -⟩ := firesAt_data hs hf
    rw [hu, hupd, bil_sub_smul_left, ampN_eq hs hf, bil_comm (isCartanLike_cartan hs.skew) ((g x).st.1 v)]
    unfold pr at hp ⊢
    nlinarith
  fire_ht := fun x _ v hv => by
    have hf := (firedN_eq hs).1 hv
    obtain ⟨-, -, -, -, hupd, -⟩ := firesAt_data hs hf
    show ev φ ((g (x + 1)).st.1 ℓ) + (ampN hmin g ℓ x : ℝ) * ev φ ((g x).st.1 v) ≤ ev φ ((g x).st.1 ℓ)
    rw [hupd, ampN_eq hs hf]
    simp only [sub_eq_add_neg, ev_add, ev_neg, ev_smul]
    linarith
  pat_fired := fun R hR u hu => by
    have hd := rdN hs hrun h0 hR
    obtain ⟨x, h1, h2, hf⟩ := hd.fired u (hd.patt.1 hu)
    exact ⟨x, h1, by have := (mem_RsN.1 hR).1; omega, (firedN_eq hs).2 hf⟩
  fair := fun R hR u huℓ hlow hpos => by
    have hd := rdN hs hrun h0 hR
    have hul : u ∈ low hmin (g (phStart hmin g ℓ (R - 1))).st ℓ := mem_low.2 hlow
    have hpS : pS hmin (g (phStart hmin g ℓ (R - 1))).st ℓ u =
        bil (cartan B) ((g (phStart hmin g ℓ (R - 1))).st.1 ℓ) ((g (phStart hmin g ℓ (R - 1))).st.1 u) := by
      rw [pS_of_mem hul]; rfl
    change 0 < bil (cartan B) ((g (phStart hmin g ℓ (R - 1))).st.1 ℓ)
      ((g (phStart hmin g ℓ (R - 1))).st.1 u) at hpos
    obtain ⟨x, h1, h2, hf, hle⟩ := hd.fair u (by rw [hpS]; exact hpos)
    refine ⟨x, h1, by have := (mem_RsN.1 hR).1; omega, (firedN_eq hs).2 hf, ?_⟩
    rw [ampN_eq hs hf]
    show bil (cartan B) ((g (phStart hmin g ℓ (R - 1))).st.1 ℓ) ((g (phStart hmin g ℓ (R - 1))).st.1 u) ≤ _
    rw [← hpS]; exact hle
  K_card := fun R hR => (rdN hs hrun h0 hR).patt.2.2.2.1
  K_conn := fun R hR i hi => by
    obtain ⟨d, nb, hc⟩ := (rdN hs hrun h0 hR).patt.2.2.2.2.2 i hi
    refine ⟨d, nb, connData_congr (fun a ha b hb => ?_) hc⟩
    show pr (g (lastRound hmin g ℓ (R - 1))).st a b = bil (cartan B) ((g R).st.1 a) ((g R).st.1 b)
    unfold pr
    rw [patt_roots hs hrun h0 hR ha, patt_roots hs hrun h0 hR hb]

lemma segN_Ex (ℓ : Fin n) : (segN hs hrun h0 hH0 hn ℓ).Ex = ExN hmin g T ℓ := rfl
lemma segN_fired (ℓ : Fin n) : (segN hs hrun h0 hH0 hn ℓ).fired = firedN hmin g ℓ := rfl
lemma segN_amp (ℓ : Fin n) : (segN hs hrun h0 hH0 hn ℓ).amp = ampN hmin g ℓ := rfl

end Seg

end QuiverMutation.LinN

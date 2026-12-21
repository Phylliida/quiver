import QuiverMutation.TLPRank4.TwoIndexStable

/-!
# Two-index words in arbitrary rank, VI: the window for central weight at least two (TLP5, M1)

For `r ≥ 2` every exterior row becomes stable within `max (x_0) 0 + 4` steps in both directions
(`RecSeq.stab_bound`), so all positions `t` with `|t| ≥ stabT` are positive (`IsLine.posPos_far`)
and the pair conditions reduce to the window `[-(stabT + 2), stabT + 2]`
(**`IsLine.cond_of_condW_ge_two`**).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- The stable time: `4 + ∑_u [B_t(u, c 0)]₊` at `t = 0`. -/
def stabT (Bt : ℤ → Mat n) (c : ℤ → Fin n) : ℤ :=
  4 + ∑ u : Fin n, ((Bt 0 u (c 0)).toNat : ℤ)

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
  {r : ℤ} (hR : ∀ t, Bt t (c t) (c (t + 1)) = r) (hr2 : 2 ≤ r)
include L hR hr2

lemma stabT_ge (u : Fin n) : max (xs Bt c u 0) 0 + 4 ≤ stabT Bt c := by
  unfold stabT
  have h1 : ((Bt 0 u (c 0)).toNat : ℤ) ≤ ∑ v : Fin n, ((Bt 0 v (c 0)).toNat : ℤ) :=
    Finset.single_le_sum (f := fun v => ((Bt 0 v (c 0)).toNat : ℤ)) (fun _ _ => by positivity)
      (Finset.mem_univ u)
  have : max (xs Bt c u 0) 0 ≤ ((Bt 0 u (c 0)).toNat : ℤ) := by
    unfold xs; rw [max_le_iff]; constructor <;> omega
  linarith

/-- **Far positions are positive.** -/
theorem posPos_far {t : ℤ} (ht : stabT Bt c ≤ |t|) : PosPos Bt c t := by
  intro u h1 h2
  have hu := L.ext_all h1 h2
  have rs := L.recSeq hR hu (by omega)
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht
    have hs := rs.stab_ge hr2 (rs.stab_bound hr2) t (by have := L.stabT_ge hR hr2 u; omega)
    rcases rs.posAt_of_stab hr2 hs with hz | hp
    · exact Or.inl ⟨hz _, hz _, hz _⟩
    · exact Or.inr hp
  · rw [abs_of_neg h0] at ht
    have rs' := rs.reflect
    have hs := rs'.stab_ge hr2 (rs'.stab_bound hr2) (-t)
      (by have := L.stabT_ge hR hr2 u; simp only [neg_zero]; omega)
    rcases rs'.posAt_of_stab hr2 hs with hz | ⟨p1, p2, p3⟩
    · exact Or.inl ⟨by simpa using hz (-(t - 1)), by simpa using hz (-t),
        by simpa using hz (-(t + 1))⟩
    · simp only [show -(-t - 1) = t + 1 by ring, show -(-t + 1) = t - 1 by ring, neg_neg] at p1 p2 p3
      exact Or.inr ⟨p3, p2, p1⟩

variable (hG0 : ∀ t, Gt t (c t) (c (t + 1)) = 0) (a₀ b₀ : ℤ)
include hG0

/-- One step at a positive position translates the sources by one slot. -/
lemma translate_step {t : ℤ} (hp : PosPos Bt c t) (σ : Src) (hσ : σ ≠ .pin) (hpos : σ.pos = t) :
    Translate (lowS Bt Gt c a₀ b₀ σ) (lowS Bt Gt c a₀ b₀ (σ.sh 1)) 1 0 ∧
      Translate (upS Bt Gt c a₀ b₀ σ) (upS Bt Gt c a₀ b₀ (σ.sh 1)) 1 0 := by
  have hS := L.shape_step hR (by omega) hG0 hp
  have hcen := L.cen_swap hR (by omega) t
  have hsl := L.slot_swap hR (by omega) t
  cases σ with
  | pin => exact absurd rfl hσ
  | edge s =>
    simp only [Src.pos] at hpos; subst hpos
    exact ⟨translate_lowsOf c _ (sameShape_mem_edgeCons hS) hcen hsl,
      translate_upsOf c _ (sameShape_mem_edgeCons hS) hcen hsl⟩
  | fin s =>
    simp only [Src.pos] at hpos; subst hpos
    exact ⟨translate_lowsOf c _ (sameShape_mem_endCons hS) hcen hsl,
      translate_upsOf c _ (sameShape_mem_endCons hS) hcen hsl⟩

lemma kok_step {t : ℤ} (hp : PosPos Bt c t) : KOK Bt Gt c (t + 1) ↔ KOK Bt Gt c t := by
  have hS := L.shape_step hR (by omega) hG0 hp
  have hcen := L.cen_swap hR (by omega) t
  have hsl := L.slot_swap hR (by omega) t
  unfold KOK
  rw [constOK_relabel c _ (sameShape_mem_edgeCons hS) hcen hsl,
    constOK_relabel c _ (sameShape_mem_endCons hS) hcen hsl]

/-- **The window decides the pair conditions for `r ≥ 2`.** -/
theorem cond_of_condW_ge_two (hW : CondW Bt Gt c a₀ b₀ (stabT Bt c + 2)) :
    Cond Bt Gt c a₀ b₀ := by
  have hT0 : 0 ≤ stabT Bt c := by
    unfold stabT; have := Finset.sum_nonneg (s := Finset.univ)
      (f := fun v : Fin n => ((Bt 0 v (c 0)).toNat : ℤ)) (fun _ _ => by positivity)
    linarith
  have far : ∀ t, stabT Bt c ≤ t → PosPos Bt c t := fun t ht =>
    L.posPos_far hR hr2 (by rw [abs_of_nonneg (by omega)]; exact ht)
  have far' : ∀ t, t ≤ -stabT Bt c → PosPos Bt c t := fun t ht =>
    L.posPos_far hR hr2 (by rw [abs_of_nonpos (by omega)]; omega)
  have := cond_of_window (lowS Bt Gt c a₀ b₀) (upS Bt Gt c a₀ b₀) (KOK Bt Gt c)
    (ρ := 1) (v := 0) (T := stabT Bt c) (N := stabT Bt c + 2) le_rfl le_rfl (by norm_num) hT0
    (by omega) (fun σ x hx => slot_range Bt Gt c a₀ b₀ hx)
    (fun σ hσ hT => L.translate_step hR hr2 hG0 a₀ b₀ (far _ hT) σ hσ rfl)
    (fun σ hσ hT => by
      have h1 := L.translate_step hR hr2 hG0 a₀ b₀ (far' (σ.pos + -1) (by omega)) (σ.sh (-1))
        (Src.sh_ne_pin hσ _) (Src.sh_pos hσ _)
      rw [Src.sh_sh, neg_add_cancel, Src.sh_zero] at h1
      exact ⟨h1.1.symm, h1.2.symm⟩)
    (fun t ht => L.kok_step hR hr2 hG0 (far t ht))
    (fun t ht => by
      have := L.kok_step hR hr2 hG0 (far' (t - 1) (by omega))
      rw [sub_add_cancel] at this; exact this.symm)
    hW.1 hW.2
  exact this

end IsLine

end QuiverMutation.TLP

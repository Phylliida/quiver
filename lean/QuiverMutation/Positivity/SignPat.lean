import QuiverMutation.Positivity.Lex

/-!
# Decompositions depend only on low-degree sign patterns (`docs/formalization-survey/pos/CSDPOS.md` A1)

If `z` and `z'` (possibly valued in different ordered groups) have the same sign on every `a ∈ S` with
`tdeg a ≤ d`, then the middle factors `g_0^z`, `g_0^{z'}` agree modulo `G^{≥ d+1}` (`zeroPart_signPat`).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ} {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) (hS0 : (0 : Fin n →₀ ℕ) ∉ S) {B : Mat n}
  (hB : IsSkew B)

/-- The truncation `Σ_{tdeg a ≤ d} h_a y^a`. -/
noncomputable def lowPart (d : ℕ) (h : PS n) : PS n := restr {a | tdeg a ≤ d} h

include hB in
/-- **Truncation**: an element of `G_T` agrees modulo degree `d+1` with an element of `G_{T'}` whenever `T'`
contains the elements of `T` of degree `≤ d`. -/
lemma exists_trunc {d : ℕ} {T T' : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hT' : AddClosed T') (hTS : T ⊆ S)
    (hT'S : T' ⊆ S) (hlow : ∀ a ∈ T, tdeg a ≤ d → a ∈ T') {x : (OpFam n)ˣ} (hx : x ∈ G B T hT) :
    ∃ x' ∈ G B T' hT', x⁻¹ * x' ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
  classical
  obtain ⟨h0, hs, he⟩ := log_exists hB hT hx
  set h := logG B x.val
  have hl0 : coeff 0 (lowPart d h) = 0 := by rw [lowPart, coeff_restr]; split_ifs <;> simp [h0]
  have hls : SuppIn T' (lowPart d h) := by
    intro a ha hc
    rw [lowPart, coeff_restr] at hc
    split_ifs at hc with hd
    · exact hlow a (hs a ha hc) hd
    · exact absurd rfl hc
  refine ⟨expU hB hT' hl0 hls, expU_mem _ _ _ _, ?_⟩
  refine inv_mul_mem_geS hS (G_mono _ _ hTS hx) (G_mono _ _ hT'S (expU_mem _ _ _ _)) fun m => ?_
  rw [expU_val, ← he]
  refine (expG_eqUpTo_of B (degGe_one_of_coeff_zero hl0) ?_ m 1)
  intro a ha
  rw [map_sub, lowPart, coeff_restr] at ha
  split_ifs at ha with hd
  · exact absurd (sub_self _) ha
  · simp only [Set.mem_setOf_eq, not_le] at hd; omega

variable {Γ Γ' : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']

include hS0 hB in
/-- **A1**: same low-degree sign pattern ⇒ same middle factor modulo `G^{≥ d+1}`. -/
theorem zeroPart_signPat {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) (z : Fin n → Γ) (z' : Fin n → Γ') (d : ℕ)
    (hpos : ∀ a ∈ S, tdeg a ≤ d → (0 < zval z a ↔ 0 < zval z' a))
    (hzero : ∀ a ∈ S, tdeg a ≤ d → (zval z a = 0 ↔ zval z' a = 0)) :
    (zeroPart B S hS z g)⁻¹ * zeroPart B S hS z' g ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
  have hneg : ∀ a ∈ S, tdeg a ≤ d → (zval z a < 0 → zval z' a < 0) := by
    intro a ha hd h
    rcases lt_trichotomy (zval z' a) 0 with h1 | h1 | h1
    · exact h1
    · exact absurd ((hzero a ha hd).2 h1) h.ne
    · exact absurd ((hpos a ha hd).2 h1) (not_lt.2 h.le)
  set D := geS S tdeg (d + 1)
  have hD : AddClosed D := hS.geS _ _
  obtain ⟨hx0, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart hS hS0 hB z hg
  obtain ⟨hy0, hp, hhp, hm, hhm, e'⟩ := isZeroPart_zeroPart hS hS0 hB z' hg
  set x0 := zeroPart B S hS z g
  set y0 := zeroPart B S hS z' g
  obtain ⟨gp', hgp', ep⟩ := exists_trunc hS hB (hS.pos z) (hS.pos z') (fun _ h => h.1) (fun _ h => h.1)
    (fun a ha hd => ⟨ha.1, (hpos a ha.1 hd).1 ha.2⟩) hgp
  obtain ⟨x0', hx0', e0⟩ := exists_trunc hS hB (hS.zero z) (hS.zero z') (fun _ h => h.1) (fun _ h => h.1)
    (fun a ha hd => ⟨ha.1, (hzero a ha.1 hd).1 ha.2⟩) hx0
  obtain ⟨gm', hgm', em⟩ := exists_trunc hS hB (hS.neg z) (hS.neg z') (fun _ h => h.1) (fun _ h => h.1)
    (fun a ha hd => ⟨ha.1, hneg a ha.1 hd ha.2⟩) hgm
  have mS : ∀ {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T), T ⊆ S → ∀ {u}, u ∈ G B T hT → u ∈ G B S hS :=
    fun hT h _ hu => G_mono hT hS h hu
  have hgpS := mS _ (fun _ h => h.1) hgp
  have hx0S := mS _ (fun _ h => h.1) hx0
  have hgmS := mS _ (fun _ h => h.1) hgm
  -- `(gp' x0' gm')⁻¹ g ∈ G_D`
  have key : (gp' * x0' * gm')⁻¹ * (hp * y0 * hm) ∈ G B D hD := by
    rw [← e', e]
    set δp := gp⁻¹ * gp'
    set δ0 := x0⁻¹ * x0'
    set δm := gm⁻¹ * gm'
    have h1 : gp' = gp * δp := by simp [δp]
    have h2 : x0' = x0 * δ0 := by simp [δ0]
    have h3 : gm' = gm * δm := by simp [δm]
    rw [h1, h2, h3]
    have : (gp * δp * (x0 * δ0) * (gm * δm))⁻¹ * (gp * x0 * gm) =
        δm⁻¹ * (gm⁻¹ * (δ0⁻¹ * (x0⁻¹ * δp⁻¹ * x0)) * gm) := by group
    rw [this]
    refine (G B D hD).mul_mem ((G B D hD).inv_mem em) (conj_mem_geS hS hgmS ?_)
    exact (G B D hD).mul_mem ((G B D hD).inv_mem e0) (conj_mem_geS hS hx0S ((G B D hD).inv_mem ep))
  have hu := (decomp_unique_mod hS hS0 z' hgp' hx0' hgm' hhp hy0 hhm (d + 1) key).2.1
  have hu' : x0'⁻¹ * y0 ∈ G B D hD := G_mono _ hD (fun a ha => ⟨ha.1.1, ha.2⟩) hu
  have : x0⁻¹ * y0 = (x0⁻¹ * x0') * (x0'⁻¹ * y0) := by group
  rw [this]
  exact (G B D hD).mul_mem e0 hu'

end QuiverMutation.Positivity

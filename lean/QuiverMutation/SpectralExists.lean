import QuiverMutation.Arbor

/-!
# The spectral data exist (formerly the axiom `spectralData_nonempty`)

For a connected wild acyclic quiver `B`, Ringel's argument (*The spectral radius of the Coxeter
transformations for a generalized Cartan matrix*, Math. Ann. 300 (1994)) with A'Campo's bipartite
argument for the remaining case gives the spectral radius `ρ > 1` of `Φ`, a simple root of the
Coxeter polynomial strictly dominating all other roots, with a positive eigenvector for `ρ⁻¹`:

* a vertex of degree `≥ 3` exists (`wild_deg3`); make it the unique source (`makeSource`);
* either every other vertex has a unique in-neighbour (bipartite case after moves,
  `specOut_of_arbor`), or a minimal partial grip is a grip (`exists_grip`) and Perron–Frobenius
  applies to `Ψ` in Ringel's basis (`specOut_of_pgrip`).

The positive eigenvector for `ρ` comes from the opposite quiver (`eigEq_neg`): its spectral
radius is again `ρ`. Strict dominance (`spectral_dominant`, formerly derived from the axiom
`preinj_limit`) is part of the same output.
-/

namespace QuiverMutation

open Matrix Polynomial

variable {n : ℕ}

lemma specOut_le {B : Mat n} {r : ℝ} (hs : SpecOut B r) (μ : ℂ) (hμ : (coxPoly ℂ B).IsRoot μ) :
    ‖μ‖ ≤ r := by
  by_cases h : μ = r
  · rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.pos]
  · exact (hs.dom μ hμ h).le

lemma isRoot_complex_of_real {B : Mat n} {l : ℝ} (h : (coxPoly ℝ B).IsRoot l) :
    (coxPoly ℂ B).IsRoot l := by
  rw [← coxPoly_real_map]; exact h.map

lemma isRoot_of_posEig {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (hn : 0 < n)
    {l : ℝ} (h : PosEig B l) : (coxPoly ℂ B).IsRoot l := by
  obtain ⟨z, hz, hE⟩ := h
  have hΦ := (eigEq_iff_coxeter hskew hup l z).1 hE
  have hz0 : z ≠ 0 := fun h0 => by have := hz ⟨0, hn⟩; rw [h0] at this; simp at this
  exact isRoot_complex_of_real (by
    have := isRoot_of_realEig hz0 hΦ
    rwa [show (toReal (coxeter B)).charpoly = coxPoly ℝ B from Matrix.charpoly_map _ _] at this)

lemma pos_of_wild {B : Mat n} (hwild : IsWild B) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    obtain ⟨μ, hμ, -⟩ := hwild
    have : (coxeter B).charpoly = 1 := Matrix.charpoly_isEmpty
    simp [coxPoly, this] at hμ
  · exact h

/-- **The spectral radius** (Ringel; A'Campo for the bipartite case). -/
theorem specOut_exists {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) : ∃ r, SpecOut B r := by
  obtain ⟨z, hz⟩ := wild_deg3 hskew hup hwild
  obtain ⟨A1, h1, hsrc, hcase⟩ := orient_cases hskew hup.isAcyclic hconn hz
  have hσ : UpperLabelled (relabel 1 B) := hup
  rcases hcase with harb | ⟨t, hpg⟩
  · simpa using specOut_of_arbor hskew hup.isAcyclic hconn hσ (by simpa using hwild) h1 hsrc harb
  · simpa using specOut_of_pgrip hskew hup.isAcyclic hconn hσ ⟨t, A1, h1, hpg⟩

lemma upper_rev {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) :
    UpperLabelled (relabel Fin.revPerm (-B)) := by
  intro a b hab
  simp only [relabel_apply, Fin.revPerm_apply, Matrix.neg_apply]
  rw [← hskew]; exact hup _ _ (Fin.rev_lt_rev.2 hab)

/-- **Spectral data**: the spectral radius has positive eigenvectors for `ρ` and `ρ⁻¹`. -/
theorem spectral_exists {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) : ∃ r : ℝ, 1 < r ∧ SpecOut B r ∧ PosEig B r := by
  have hn := pos_of_wild hwild
  obtain ⟨r, hr⟩ := specOut_exists hskew hup hconn hwild
  have hr1 : 1 < r := by
    obtain ⟨μ, hμ, h1⟩ := hwild; linarith [specOut_le hr μ hμ]
  set B' := relabel Fin.revPerm (-B) with hB'
  have hnskew : IsSkew (-B) := fun i j => by simp only [Matrix.neg_apply]; rw [hskew]
  have hskew' : IsSkew B' := fun i j => hnskew _ _
  have hup' : UpperLabelled B' := upper_rev hskew hup
  have hconn' : IsConnected B' := by
    refine isConnected_relabel (fun i j => ?_) _
    have e : Adj (-B) = Adj B := by funext a b; simp [Adj]
    rw [e]; exact hconn i j
  -- `r` is an eigenvalue of the opposite quiver
  have hnegP : PosEig (-B) r := by
    have := posEig_neg hnskew (inv_pos.2 hr.pos) (by simpa using hr.ym)
    simpa using this
  have hP' : PosEig B' r := posEig_relabel hnegP _
  have hroot' := isRoot_of_posEig hskew' hup' hn hP'
  have hwild' : IsWild B' :=
    ⟨r, hroot', by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.pos]; exact hr1⟩
  obtain ⟨r', hr'⟩ := specOut_exists hskew' hup' hconn' hwild'
  have hPB : PosEig B r' := by
    have h2 : PosEig (-B) r'⁻¹ := (posEig_relabel_iff _).1 hr'.ym
    have := posEig_neg hskew (inv_pos.2 hr'.pos) h2
    simpa using this
  have hle1 : r' ≤ r := by
    have := specOut_le hr r' (isRoot_of_posEig hskew hup hn hPB)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'.pos] at this
  have hle2 : r ≤ r' := by
    have := specOut_le hr' r hroot'
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.pos] at this
  have hrr : r' = r := le_antisymm hle1 hle2
  exact ⟨r, hr1, hr, hrr ▸ hPB⟩

/-- **(H5)** (formerly an axiom): the spectral data of a connected wild acyclic quiver. -/
theorem spectralData_nonempty {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) : Nonempty (SpectralData B) := by
  obtain ⟨r, hr1, hr, ⟨yp, hyp, hEp⟩⟩ := spectral_exists hskew hup hconn hwild
  obtain ⟨ym, hym, hEm⟩ := hr.ym
  exact ⟨⟨r, hr1, hr.root, hr.simple, specOut_le hr, yp, ym, hyp, hym,
    (eigEq_iff_coxeter hskew hup r yp).1 hEp, (eigEq_iff_coxeter hskew hup r⁻¹ ym).1 hEm⟩⟩

/-- **(H5), strict dominance**: every other root of the Coxeter polynomial has modulus `< ρ`. -/
theorem spectral_dominant {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B) (μ : ℂ)
    (hμ : (coxPoly ℂ B).IsRoot μ) (hne : μ ≠ (sd.ρ : ℂ)) : ‖μ‖ < sd.ρ := by
  obtain ⟨r, hr⟩ := specOut_exists hskew hup hconn hwild
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  have h1 : sd.ρ ≤ r := by
    have := specOut_le hr sd.ρ (isRoot_complex_of_real sd.isRoot)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0] at this
  have h2 : r ≤ sd.ρ := by
    have := sd.maximal r (isRoot_complex_of_real hr.root)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.pos] at this
  have heq : sd.ρ = r := le_antisymm h1 h2
  rw [heq] at hne ⊢
  exact hr.dom μ hμ hne

end QuiverMutation

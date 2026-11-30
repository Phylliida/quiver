import QuiverMutation.SlopeRef
import QuiverMutation.SecRefl

/-!
# Slopes of section quivers (blueprint `CANON-COMPANION-BLUEPRINT.md`, L2a)

For a section `k` of an upper labelled acyclic `R`, list the section quiver `secQ R k` in its topological order
`σ = Tuple.sort (secKey k)`. The frame `P = (w e_{σ a})_a` of `SecFrame` satisfies `Pᵀ U_R P = U_{B₁}` and sends
the projectives of `B₁ = relabel σ (secQ R k)` to the section objects `τ^{k(σ a)} P_{σ a}`, so by
`ratY_transport` the slopes of `B₁` are `c · ρ^{2 k(σ a)} · ratY(σ a)` for one `c > 0`.

* `secQ_upper`: `relabel σ (secQ R k)` is upper labelled.
* `secFrame_gram_companion`, `secFrame_projClass`: the frame identities.
* `secQ_ratY`: the slope transport.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {R : Mat n}

/-- In the topological order `σ = sort (secKey k)`, the section quiver is upper labelled. -/
lemma secQ_upper (hskew : IsSkew R) (hup : UpperLabelled R) {k : Fin n → ℤ} (hk : IsSection R k) :
    UpperLabelled (relabel (Tuple.sort (secKey k)) (secQ R k)) := by
  set σ := Tuple.sort (secKey k)
  have hmono : StrictMono (secKey k ∘ σ) :=
    (Tuple.monotone_sort _).strictMono_of_injective ((secKey_injective k).comp σ.injective)
  intro a b hab
  rw [relabel_apply]
  by_contra hc; push Not at hc
  have h' : 0 < secQ R k (σ b) (σ a) := by rw [secQ_skew hskew k]; omega
  have := secKey_lt_of_secQ hskew hup hk h'
  exact absurd (hmono hab) (not_lt.2 this.le)

/-- The frame of a section, listed topologically, conjugates `U_R` to the companion of the section
quiver. -/
lemma secFrame_gram_companion (hskew : IsSkew R) (hup : UpperLabelled R) {k : Fin n → ℤ}
    (hk : IsSection R k) {w : Mat n} (hw : SecFrame R k w) :
    (colMat fun a => w *ᵥ simple (Tuple.sort (secKey k) a))ᵀ * companion R *
        (colMat fun a => w *ᵥ simple (Tuple.sort (secKey k) a)) =
      companion (relabel (Tuple.sort (secKey k)) (secQ R k)) := by
  set σ := Tuple.sort (secKey k)
  have hupσ := secQ_upper hskew hup hk
  ext a b
  rw [transpose_colMat_mul_mul_apply, hw.2.2]
  simp only [secE, companion, relabel_apply, σ.injective.eq_iff]
  by_cases hab : a = b
  · simp [hab]
  · rw [if_neg hab, if_neg hab]
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have h0 : 0 ≤ secQ R k (σ a) (σ b) := hupσ a b hlt
      rw [if_pos hlt, pos, max_eq_left h0]
    · have h0 : 0 ≤ secQ R k (σ b) (σ a) := hupσ b a hgt
      have h1 : secQ R k (σ a) (σ b) ≤ 0 := by rw [secQ_skew hskew k]; omega
      rw [if_neg (not_lt.2 hgt.le), pos, max_eq_right h1]; ring

/-- The frame sends the projectives of the section quiver to the section objects. -/
lemma secFrame_projClass (hskew : IsSkew R) (hup : UpperLabelled R) {k : Fin n → ℤ}
    (hk : IsSection R k) {w : Mat n} (hw : SecFrame R k w) (a : Fin n) :
    (colMat fun a => w *ᵥ simple (Tuple.sort (secKey k) a)) *ᵥ
        projClass (relabel (Tuple.sort (secKey k)) (secQ R k)) a =
      tclass R (k (Tuple.sort (secKey k) a)) (Tuple.sort (secKey k) a) := by
  set σ := Tuple.sort (secKey k)
  set P := colMat fun a => w *ᵥ simple (σ a)
  have hgram := secFrame_gram_companion hskew hup hk hw
  rw [← sub_eq_zero]
  apply eq_zero_of_bil_frame_left hw.1 hskew
  intro c
  obtain ⟨b, rfl⟩ := σ.surjective c
  have hPb : P *ᵥ simple b = w *ᵥ simple (σ b) := QuiverMutation.colMat_mulVec_simple _ b
  have h1 : bil (companion R) (P *ᵥ projClass (relabel σ (secQ R k)) a) (w *ᵥ simple (σ b)) =
      if a = b then 1 else 0 := by
    rw [← hPb, bil_mulVec_mulVec, hgram, bil_projClass]
    simp [simple, Pi.single_apply, eq_comm]
  have h2 : bil (companion R) (tclass R (k (σ a)) (σ a)) (w *ᵥ simple (σ b)) =
      if a = b then 1 else 0 := by
    rw [hw.2.1]; simp only [σ.injective.eq_iff]
  simp only [bil, sub_dotProduct] at h1 h2 ⊢
  rw [h1, h2, sub_self]

/-- **Slopes of a section quiver** (L2a): `ratY₁(a) = c · ρ^{2 k(σ a)} · ratY(σ a)`. -/
theorem secQ_ratY (hskew : IsSkew R) (hup : UpperLabelled R) {k : Fin n → ℤ} (hk : IsSection R k)
    (sd : SpectralData R) (sd1 : SpectralData (relabel (Tuple.sort (secKey k)) (secQ R k))) :
    sd1.ρ = sd.ρ ∧ ∃ c : ℝ, 0 < c ∧ ∀ a, ratY sd1 a =
      c * (sd.ρ ^ (2 * k (Tuple.sort (secKey k) a)) * ratY sd (Tuple.sort (secKey k) a)) := by
  obtain ⟨w, hw⟩ := secFrame_exists hskew hup hk
  have hskew1 : IsSkew (relabel (Tuple.sort (secKey k)) (secQ R k)) :=
    isSkew_relabel (fun i j => secQ_skew hskew k i j) _
  exact ratY_transport hskew hup hskew1 (secQ_upper hskew hup hk) sd sd1
    (secFrame_gram_companion hskew hup hk hw) (fun a => k (Tuple.sort (secKey k) a))
    (Tuple.sort (secKey k)) (secFrame_projClass hskew hup hk hw)

end QuiverMutation

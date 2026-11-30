import QuiverMutation.Frames.Finite
import QuiverMutation.Readable.Box

/-!
# Decidability via frames modulo Coxeter shift (v4): the decision for connected quivers

`docs/lean-ug/FRAMES-DECIDE-BLUEPRINT.md`. For a connected skew-symmetric `B`:

* **Box search** (`BoxYes`, `Readable/Box.lean`): some quiver reached from `B` inside `|b_ij| ≤ 2` is acyclic.
* **Certified frames**: for some order `σ`, some target `Q` (`Target B σ Q`: skew, upper labelled, connected, wild,
  with the Coxeter polynomial of `c_U` and entries bounded by the trace bound `n + tr c_U`), and some normalized
  frame `L` of `(U(B, σ), Q)` (`Normalized`: `ρ⁻¹ < Σ_k |ℓ⁺(L e_k)| ≤ 1` for the fixed Perron data of `Q`), the
  orbit of `L` certifies (`OrbitCertifies`).
* `FramesYes B`: one of the two succeeds.

## Map from the blueprint's steps to the Lean statements

| step | Lean |
|---|---|
| frames, rows `L c_U^m e_k = Φ^m L e_k`, Theorem A's test | `IsFrame`, `frameRow`, `frameRow_eq`, `RowsOK`, `OrbitCertifies` (`Defs.lean`) |
| (S) a certifying frame proves mutation-acyclicity | `orbitCertifies_sound` (`theoremA_core`, `Certificate.Valid.exists_seed`) |
| (C) the seed's `c`-vector frame certifies at `m = 0`, `g = 1` | `seed_frame` (`seedOrder`) |
| the shift `Φ^j L` is a frame; certification is shift invariant | `isFrame_shift`, `orbitCertifies_shift` |
| (W) the window: the orbit test is finitely many checks | `window`, `orbitCertifies_iff_window` (`Window.lean`; `window_plus`, `window_minus`) |
| (F1) a height covector: roots of bounded `\|φ_u\|` are finite | `roots_bounded_finite` (`Finite.lean`; `axis_chamber`) |
| (F2) `ℓ^± ≠ 0` on real roots | `pq_ne_zero`, `lamP_ne_zero`, `lamM_ne_zero` |
| (F3) frames compare by `a`, `a⁻¹` on `ℓ⁺`, `ℓ⁻` | `frame_compare` |
| normalization; (F) normalized frames are finite | `exists_normalized_shift`, `normalized_frames_finite` |
| the targets are finite (trace bound) | `target_of_frame`, `targets_finite` |
| finite/affine branch: entries `≤ 2`, the box search succeeds | `entries_le_two`, `boxYes_of_le_two`, `boxYes_sound` |
| indefinite Cartan form ⟹ wild | `isWild_of_not_psd` |
| (D) decision, connected case | `framesYes_iff` |
| (H) halting | `frames_halts` |

The general (disconnected) case is `Frames/DecideAll.lean`. The statements are relational: the checks themselves
(real-root membership, the Perron data) are finite computations not implemented here.
-/

namespace QuiverMutation.Frames

open Matrix QuiverMutation.Readable

variable {n : ℕ}

/-! ### Targets and normalization -/

/-- **The targets at the order `σ`**: connected wild upper labelled quivers with the Coxeter polynomial of `c_U` and
entries bounded by the trace bound. -/
def Target (B : Mat n) (σ : Equiv.Perm (Fin n)) (Q : Mat n) : Prop :=
  IsSkew Q ∧ UpperLabelled Q ∧ IsConnected Q ∧ IsWild Q ∧
    (coxeter Q).charpoly = (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple).charpoly ∧
    ∀ i j, |Q i j| ≤ n + trace (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple)

/-- `L` is normalized for the (fixed) Perron data of `Q`. -/
def Normalized (Q L : Mat n) : Prop := ∃ h : Nonempty (SpectralData Q), NormalizedBy h.some L

/-- **The answer YES** of the frames procedure (connected case). -/
def FramesYes (B : Mat n) : Prop :=
  BoxYes B ∨ ∃ (σ : Equiv.Perm (Fin n)) (Q L : Mat n), Target B σ Q ∧ IsFrame (companionAt B σ) Q L ∧
    Normalized Q L ∧ OrbitCertifies B σ Q L

/-- Entries of an upper labelled quiver are bounded by `n + tr Φ` (`sum_sq_le_trace`). -/
lemma abs_le_trace {Q : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) (i j : Fin n) :
    |Q i j| ≤ n + trace (coxeter Q) := by
  have hsum := sum_sq_le_trace hskew hup
  have hnn : (0 : ℤ) ≤ ∑ a, ∑ b, (if a < b then Q a b ^ 2 else 0) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ite_nonneg (sq_nonneg _) le_rfl
  have hle : ∀ a b, a < b → Q a b ^ 2 ≤ ∑ a, ∑ b, (if a < b then Q a b ^ 2 else 0) := by
    intro a b hab
    have h1 : (if a < b then Q a b ^ 2 else 0) ≤ ∑ b, (if a < b then Q a b ^ 2 else 0) :=
      Finset.single_le_sum (f := fun b => if a < b then Q a b ^ 2 else 0)
        (fun b _ => ite_nonneg (sq_nonneg _) le_rfl) (Finset.mem_univ b)
    have h2 : ∑ b, (if a < b then Q a b ^ 2 else 0) ≤ ∑ a, ∑ b, (if a < b then Q a b ^ 2 else 0) :=
      Finset.single_le_sum (f := fun a => ∑ b, if a < b then Q a b ^ 2 else 0)
        (fun a _ => Finset.sum_nonneg fun b _ => ite_nonneg (sq_nonneg _) le_rfl) (Finset.mem_univ a)
    rw [if_pos hab] at h1
    linarith
  rcases lt_trichotomy i j with hij | rfl | hij
  · have := hle i j hij; have h0 := hup i j hij
    rw [abs_of_nonneg h0]; nlinarith
  · have : Q i i = 0 := by have := hskew i i; omega
    rw [this, abs_zero]; linarith
  · have := hle j i hij; have h0 := hup j i hij
    rw [hskew, abs_neg, abs_of_nonneg h0]; nlinarith

/-- A frame forces the target conditions on `Q` (equal Coxeter polynomials, trace bound). -/
theorem target_of_frame {B Q L : Mat n} {σ : Equiv.Perm (Fin n)} (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hL : IsFrame (companionAt B σ) Q L) :
    (coxeter Q).charpoly = (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple).charpoly ∧
      ∀ i j, |Q i j| ≤ n + trace (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) := by
  have hconj : coxeter Q * L = L * reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple := by
    have := coxeter_conj_of_gram (companion_isUnitri Q) (companion_isUnitri _) hL.1
    show reflProd (cartan Q) simple * _ = _
    rwa [cartan_eq_companion_add hskew hup]
  have htr : trace (coxeter Q) = trace (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) := by
    have e : L⁻¹ * (coxeter Q * L) = reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple := by
      rw [hconj, ← Matrix.mul_assoc, nonsing_inv_mul L hL.det, Matrix.one_mul]
    rw [← e, trace_mul_comm, Matrix.mul_assoc, mul_nonsing_inv L hL.det, Matrix.mul_one]
  exact ⟨charpoly_eq_of_conj hL.det hconj, fun i j => htr ▸ abs_le_trace hskew hup i j⟩

/-- **The targets are finitely many** (trace bound). -/
theorem targets_finite (B : Mat n) (σ : Equiv.Perm (Fin n)) : {Q : Mat n | Target B σ Q}.Finite := by
  set T := (n : ℤ) + trace (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple)
  refine (matBox n T.toNat).finite_toSet.subset fun Q hQ => ?_
  rw [Finset.mem_coe, mem_matBox]
  exact fun i j => (hQ.2.2.2.2.2 i j).trans (Int.self_le_toNat T)

/-! ### (D) The decision, connected case -/

/-- **(D) The frames procedure decides mutation-acyclicity of a connected skew-symmetric quiver.** -/
theorem framesYes_iff {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) :
    FramesYes B ↔ MutationAcyclic B := by
  constructor
  · rintro (h | ⟨σ, Q, L, hT, hL, -, hc⟩)
    · exact boxYes_sound h
    · exact orbitCertifies_sound hB hT.1 hT.2.1 hL hc
  · intro h
    obtain ⟨Q0, ks, π, ks', π', hQs, hQu, hks, hks'⟩ := acyclic_seed hB h
    have hQc : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn hks'
    by_cases hpsd : IsPSD (cartan Q0)
    · exact Or.inl (boxYes_of_le_two (entries_le_two hQs hQu hpsd hks) h)
    · have hw : IsWild Q0 := isWild_of_not_psd Q0 hQs hQu hQc hpsd
      obtain ⟨σ, L, hL, hrows⟩ := seed_frame hQs hQu hks
      have hne : Nonempty (SpectralData Q0) := spectralData_nonempty hQs hQu hQc hw
      obtain ⟨j, hj⟩ := exists_normalized_shift hQs hQu hQc hw hne.some hL
      exact Or.inr ⟨σ, Q0, phiPow Q0 j * L, ⟨hQs, hQu, hQc, hw, target_of_frame hQs hQu hL⟩,
        isFrame_shift hQs hQu hL j, ⟨hne, hj⟩, (orbitCertifies_shift hL j).2 ⟨0, 1, hrows⟩⟩

/-! ### (H) Halting -/

/-- **(H) Halting.** At every order: the targets are finitely many; for each target the normalized frames are
finitely many; and for each frame the orbit test reduces to the finitely many times `|m| ≤ M`. With the `n!` orders
and the finite box search, the procedure is a finite disjunction of finite checks. -/
theorem frames_halts (B : Mat n) (σ : Equiv.Perm (Fin n)) :
    {Q : Mat n | Target B σ Q}.Finite ∧
      (∀ Q, Target B σ Q → {L : Mat n | IsFrame (companionAt B σ) Q L ∧ Normalized Q L}.Finite) ∧
      ∀ Q L, Target B σ Q → IsFrame (companionAt B σ) Q L →
        ∃ M : ℕ, (OrbitCertifies B σ Q L ↔ ∃ m : ℤ, |m| ≤ M ∧ ∃ g : ℤ, RowsOK B σ Q L m g) := by
  refine ⟨targets_finite B σ, fun Q hT => ?_, fun Q L hT hL => ?_⟩
  · obtain ⟨hs, hu, hc, hw, -⟩ := hT
    have hne : Nonempty (SpectralData Q) := spectralData_nonempty hs hu hc hw
    refine (normalized_frames_finite hs hu hc hw hne.some B σ).subset ?_
    rintro L ⟨hL, h, hN⟩
    exact ⟨hL, hN⟩
  · obtain ⟨hs, hu, hc, hw, -⟩ := hT
    obtain ⟨sd⟩ := spectralData_nonempty hs hu hc hw
    exact orbitCertifies_iff_window hs hu hc hw sd hL

end QuiverMutation.Frames

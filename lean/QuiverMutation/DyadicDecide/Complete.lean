import QuiverMutation.DyadicDecide.SelectComplete
import QuiverMutation.DyadicDecide.Decide
import QuiverMutation.UnitAlgoComplete
import QuiverMutation.SmallSeed
import QuiverMutation.Axioms.FiniteType
import QuiverMutation.UnitCompSys
import QuiverMutation.ConnMut

/-!
# Completeness of `decideDyadic`, staged on the remaining ingredients (DYAD2)

The assembly of the completeness direction, with the two remaining ingredients as explicit `Prop`s that are proved
in separate files (internal staging; the headline uses the proofs):
* `WindingOK`: `winding_order(B)` returns an order of `Λ(B)` whenever `Λ(B) ≠ ∅` (writeup page 3);
* `HeightsOK`: at the selected order of a positive wild instance, `_heights(order, bits)` returns a row `w` within
  `err = [bits < limit]` of real heights `φ` of a chamber of the descent (writeup page 4), with `φ` vanishing on
  `ker(U + Uᵀ)` when `err ≠ 0`.

`precLoop_complete`: then the precision loop accepts (DYAD1's `CompleteStmt`: no `obstruct`, no `more` at the
guaranteed scale, connected endpoints); `connectedD_complete` / `decideDyadic_iff_of`: the full equivalence.
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

/-- `winding_order` finds an order of `Λ(B)` when one exists. -/
def WindingOK : Prop := ∀ {m : ℕ} (B : Mat (m + 1)), IsSkew B → IsConnected B → (∃ o, InLambda B o) →
  ∃ o0, Wind.windingOrder B = some o0 ∧ InLambda B o0

/-- `_heights` returns, at every precision, a row within the error of a chamber's real heights. -/
def HeightsOK : Prop := ∀ {n : ℕ} (B B0 : Mat n), IsSkew B → IsSkew B0 → UpperLabelled B0 → IsConnected B0 →
  IsWild B0 → ∀ (_sd : SpectralData B0) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), mutateSeq ks B0 = relabel π B →
  ∀ (σ : Equiv.Perm (Fin n)) (e : EO n), selectD B = some (σ, e) → exactOrder B σ = some e → InLambda B σ →
  ∀ L, IsTransport B0 (companionAt B σ) L →
  ∀ bits, 1 ≤ bits → bits ≤ limitD B → ∃ w, heightsD e bits = some w ∧ ∃ φ : Fin n → ℝ,
    Nonempty (DyadicDescent.Chamber e.U φ) ∧
    (∀ k, |(w k : ℝ) - φ k| ≤ ((if bits < limitD B then 1 else 0 : ℕ) : ℝ)) ∧
    (bits < limitD B → ∀ x : Vec n, (e.U + e.Uᵀ) *ᵥ x = 0 → ev φ x = 0)

/-- The connectedness test of the endpoint, from DYAD1's conclusion `IsConnected (Vᵀ − V)`. -/
lemma isConnectedB_sym {V : Mat n} (hV : IsUnitri V) (h : IsConnected (Vᵀ - V)) : isConnectedB (V + Vᵀ) = true := by
  have hsym : ∀ i j, (V + Vᵀ) i j ≠ 0 → (V + Vᵀ) j i ≠ 0 := fun i j h => by
    simpa [add_apply, transpose_apply, add_comm] using h
  refine (isConnectedB_iff hsym).2 (isConnected_congr (fun i j hij => ?_) h)
  simp only [sub_apply, transpose_apply, add_apply]
  rcases lt_or_gt_of_ne hij with h' | h'
  · rw [hV.lower j i h', zero_sub, add_zero, neg_ne_zero]
  · rw [hV.lower i j h', sub_zero, zero_add]

section Loop

variable (hS : DyadicDescent.SoundStmt) (hC : DyadicDescent.CompleteStmt)
include hS hC

/-- **The precision loop accepts** when every trial has a chamber. -/
theorem precLoop_complete {e : EO n} (hU : IsUnitri e.U) {limit : ℕ}
    (hH : ∀ bits, 1 ≤ bits → bits ≤ limit → ∃ w, heightsD e bits = some w ∧ ∃ φ : Fin n → ℝ,
      Nonempty (DyadicDescent.Chamber e.U φ) ∧
      (∀ k, |(w k : ℝ) - φ k| ≤ ((if bits < limit then 1 else 0 : ℕ) : ℝ)) ∧
      (bits < limit → ∀ x : Vec n, (e.U + e.Uᵀ) *ᵥ x = 0 → ev φ x = 0)) :
    ∀ (f bits : ℕ), 1 ≤ bits → bits ≤ limit → limit - bits < f → precLoop e limit f bits = true := by
  intro f
  induction f with
  | zero => intro bits _ _ h; omega
  | succ f ih =>
    intro bits h1 hle hf
    obtain ⟨w, hw, φ, ⟨ch⟩, herr, hrad⟩ := hH bits h1 hle
    set err : ℕ := if bits < limit then 1 else 0 with herrdef
    have hrad' : err ≠ 0 → ∀ x : Vec n, (e.U + e.Uᵀ) *ᵥ x = 0 → ev φ x = 0 := by
      intro h0; apply hrad; by_contra hb; exact h0 (by rw [herrdef, if_neg hb])
    obtain ⟨hno, hnm, hconn⟩ := hC e.U φ w err hU ch herr hrad'
    simp only [precLoop, hw]
    rw [show (if bits < limit then 1 else 0) = err from rfl]
    split
    · rename_i V hV
      obtain ⟨hVu, -, -⟩ := hS e.U w err V hU hV
      exact isConnectedB_sym hVu (hconn V hV)
    · rename_i h; exact absurd h hno
    · rename_i h
      have hlt : bits < limit := by
        by_contra hb
        exact hnm (by rw [herrdef, if_neg hb]) h
      rw [if_neg (by omega)]
      exact ih _ (by omega) (min_le_right _ _) (by omega)

/-- **The wild branch accepts** a connected input mutation equivalent to a connected wild acyclic quiver. -/
theorem wildD_complete (hW : WindingOK) (hH : HeightsOK) {m : ℕ} {B : Mat (m + 1)} (hB : IsSkew B)
    (hconn : IsConnected B) {B0 : Mat (m + 1)} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn0 : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) {ks : List (Fin (m + 1))}
    {π : Equiv.Perm (Fin (m + 1))} (hks : mutateSeq ks B0 = relabel π B) : wildD B = true := by
  have hΛ : ∃ o, InLambda B o := by
    obtain ⟨o1, L1, hΛ1, -⟩ := select_exists_lambda_cls hskew hup hconn0 hwild sd 0 hks
    exact ⟨o1, hΛ1⟩
  obtain ⟨σ, e, hsel, hex, hΛσ, L, hL⟩ := selectD_complete hB hskew hup hconn0 hwild sd hks (hW B hB hconn hΛ)
  have hU : IsUnitri e.U := by rw [(selectD_sound hsel).1]; exact companion_isUnitri _
  have hlim : 1 ≤ limitD B := by
    unfold limitD
    have : 0 < Nat.size (2 * (m + 1)) := Nat.size_pos.2 (by omega)
    omega
  unfold wildD
  rw [hsel]
  exact precLoop_complete hS hC hU (hH B B0 hB hskew hup hconn0 hwild sd ks π hks σ e hsel hex hΛσ L hL) _ _
    (le_min (by norm_num) hlim) (min_le_right _ _) (by omega)

/-- **`_connected` accepts every connected mutation-acyclic input.** -/
theorem connectedD_complete (hW : WindingOK) (hH : HeightsOK) {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B)
    (h : MutationAcyclic B) : connectedD B = true := by
  simp only [connectedD, Bool.or_eq_true]
  by_cases ha : isAcyclicB B = true
  · exact Or.inl (Or.inl ha)
  obtain ⟨Q0, ks, π, hQs, hQup, hks, hmut⟩ := exists_acyclic_seed hB h
  obtain ⟨ks', π', heq⟩ := hmut
  have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn heq
  cases n with
  | zero => exact absurd (by simp [isAcyclicB, peel]) ha
  | succ m =>
    by_cases hpsd : IsPSD (cartan Q0)
    · obtain ⟨C⟩ := compSys_of hQs hQup hQconn hpsd (Nat.succ_pos m) hks
      exact Or.inl (Or.inr (decideUnitC_complete B hB C))
    · have hwild := isWild_of_not_psd Q0 hQs hQup hQconn hpsd
      obtain ⟨sd⟩ := spectralData_nonempty hQs hQup hQconn hwild
      exact Or.inr (wildD_complete hS hC hW hH hB hconn hQs hQup hQconn hwild sd hks)

/-- **The dyadic decision procedure decides mutation-acyclicity**, given the two staged ingredients. -/
theorem decideDyadic_iff_of (hW : WindingOK) (hH : HeightsOK) {B : Mat n} (hB : IsSkew B) :
    decideDyadic B = true ↔ MutationAcyclic B :=
  decideCompD_iff (fun B => connectedD B)
    (fun B hB hc => ⟨connectedD_sound hS hB, connectedD_complete hS hC hW hH hB hc⟩) n B hB

end Loop

end QuiverMutation.Dyadic

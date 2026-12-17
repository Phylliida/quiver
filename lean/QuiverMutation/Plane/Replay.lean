import QuiverMutation.Plane.Exchange
import QuiverMutation.DyadicDecide.Exact

/-!
# A computable, order-specific YES verifier for the on-wall algorithm

The log consists of an initial orientation and signed, compressed moves on
permanent labels. `check` recomputes the endpoint and checks a spectral sign
row, using the project's existing polynomial tests. It never queries a hidden
basis or presumes that a trace came from a valid height function.

`check_sound` is only the accepting direction. Generating a log, proving that
one is found on every positive instance, and bounding its cost are separate.
-/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ} {U : Mat n} {b : Basis n}

structure Move (n : ℕ) where
  x : Fin n
  y : Fin n
  act : Act

instance (c : ℤ) (m : Act) : Decidable (m.Legal c) := by
  cases m <;> unfold Act.Legal <;> infer_instance

/-- The adjacency test uses slot positions, not the label numbers. -/
def adjacent (b : Basis n) (x y : Fin n) : Bool :=
  let i := b.order.symm x
  let j := b.order.symm y
  decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)

theorem adjacent_spec {x y : Fin n} (h : adjacent b x y = true) : Adj b x y := by
  simp only [adjacent, decide_eq_true_eq] at h
  rcases h with h|h
  · exact ⟨_, _, h.symm, Or.inl ⟨(b.order.apply_symm_apply x).symm,
        (b.order.apply_symm_apply y).symm⟩⟩
  · exact ⟨_, _, h.symm, Or.inr ⟨(b.order.apply_symm_apply x).symm,
        (b.order.apply_symm_apply y).symm⟩⟩

def step (U : Mat n) (b : Basis n) (m : Move n) : Option (Basis n) :=
  if adjacent b m.x m.y ∧ m.act.Legal (b.contact U m.x m.y) then
    some (b.perform U m.x m.y m.act)
  else none

theorem step_inv {m : Move n} {b' : Basis n} (hi : b.Inv U) (he : step U b m = some b') :
    b'.Inv U := by
  unfold step at he
  split at he
  · rename_i h
    cases he
    exact hi.perform (adjacent_spec h.1) h.2
  · cases he

def replay (U : Mat n) : List (Move n) → Basis n → Option (Basis n)
  | [], s => some s
  | a :: t, s => (step U s a).bind (replay U t)

theorem replay_inv {ms : List (Move n)} {b' : Basis n} (hi : b.Inv U)
    (he : replay U ms b = some b') : b'.Inv U := by
  induction ms generalizing b with
  | nil => cases he; exact hi
  | cons m t ih =>
    simp only [replay, Option.bind_eq_some_iff] at he
    obtain ⟨s, hh, ht⟩ := he
    exact ih (step_inv hi hh) ht

/-- Recompute the real-root certificate instead of trusting the endpoint. -/
def endpoint (U : Mat n) (neg : Fin n → Bool) (ms : List (Move n)) : Option (Mat n) :=
  match replay U ms (orient neg) with
  | none => none
  | some out =>
    if ∀ i j, i ≠ j → out.contact U i j ≤ 0 then some (gramM U out.slots) else none

theorem endpoint_sound {neg : Fin n → Bool} {ms : List (Move n)} {V : Mat n}
    (hU : IsUnitri U) (h : endpoint U neg ms = some V) : Cert U V := by
  unfold endpoint at h
  split at h
  · cases h
  · rename_i out he
    split at h
    · rename_i hob
      cases h
      exact (replay_inv (inv_orient hU neg) he).finish hob
    · cases h

/-- `r` selects a row of the Coxeter adjugate, not the anchor of the descent. -/
def check (B : Mat n) (σ : Equiv.Perm (Fin n)) (r : Fin n) (neg : Fin n → Bool)
    (ms : List (Move n)) : Bool :=
  let U := companionAt B σ
  match endpoint U neg ms with
  | none => false
  | some V => Dyadic.isConnectedB (V + Vᵀ) && Dyadic.rootCert U &&
              E2E.A.lamTest U (Dyadic.rowSigns U r)

/-- Arbitrary supplied order, orientation, sign row and log. -/
theorem check_sound {B : Mat n} (hB : IsSkew B) {σ : Equiv.Perm (Fin n)} {r : Fin n}
    {neg : Fin n → Bool} {ms : List (Move n)} (h : check B σ r neg ms = true) :
    MutationAcyclic B := by
  unfold check at h
  dsimp only at h
  split at h
  · cases h
  · rename_i V he
    simp only [Bool.and_eq_true] at h
    obtain ⟨ht, ho, L, hg, hr⟩ := endpoint_sound (companion_isUnitri _) he
    exact Dyadic.wild_yes hB σ ht ho hg hr h.1.1 (Dyadic.rootCert_sound h.1.2) r h.2

end QuiverMutation.Plane

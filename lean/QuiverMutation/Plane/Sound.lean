import QuiverMutation.Plane.Search

/-! # Soundness of search, for any choice of height oracle and resource bounds -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ} {U : Mat n} {sg : Query n} {J : ℕ}
  {ref b out : Basis n} {t : Fin n} {d r : Bool}

theorem walk_inv {k : ℕ} (hi : b.Inv U) (h : walk U sg J ref t d k b = some (r,out)) :
    out.Inv U := by
  induction k generalizing b with
  | zero => cases h; exact hi
  | succ k ih =>
    simp only [walk, bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, b', hs, he⟩ := h
    have hi' : b'.Inv U := step_inv hi hs
    split at he
    · cases he
    · split at he
      · cases he; exact hi'
      · exact ih hi' he

theorem sweep_inv {x y : Fin n} (hi : b.Inv U) (h : sweep U sg J ref b x y = some (r,out)) :
    out.Inv U := by
  simp only [sweep, bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_,_⟩,_,he⟩ := h
  exact walk_inv hi he

def Result.basis : Result n → Basis n
  | .done b | .restart b => b

theorem epoch_inv {k : ℕ} {res : Result n} (hi : b.Inv U)
    (h : epoch U sg J ref k b = some res) : res.basis.Inv U := by
  induction k generalizing b with
  | zero => cases h
  | succ k ih =>
    simp only [epoch] at h
    split at h
    · cases h; exact hi
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨reset, b'⟩, hs, he⟩ := h
      have hi' := sweep_inv hi hs
      cases reset
      · exact ih hi' he
      · cases he; exact hi'

theorem run_inv {k : ℕ} (hi : b.Inv U) (h : run U sg J k b = some out) : out.Inv U := by
  induction k generalizing b with
  | zero => cases h
  | succ k ih =>
    simp only [run] at h
    split at h
    · cases h
    · rename_i _ he; cases h; exact epoch_inv hi he
    · rename_i _ he; exact ih (epoch_inv hi he) h

/-- Sound for every height oracle, even one with inconsistent answers to
comparison queries. The independent sign test is still necessary. -/
theorem reduce_sound {levels : ℕ} {V : Mat n} (hU : IsUnitri U)
    (h : reduce U sg J levels = some V) : Cert U V := by
  simp only [reduce, bind, Option.bind_eq_some_iff] at h
  obtain ⟨b,hr,hf⟩ := h
  have inv := run_inv (inv_orient hU _) hr
  split at hf
  · rename_i hob; cases hf; exact inv.finish hob
  · cases hf

/-- An order-specific indefinite trial with a separate sign-test row and
anchor. This uses the previously verified `rootCert` and sign-row test.
The outer order selector and the semidefinite branch are separate. -/
def trial (B : Mat n) (σ : Equiv.Perm (Fin n)) (r a : Fin n) (J levels : ℕ) : Bool :=
  let U := companionAt B σ
  Dyadic.rootCert U && E2E.A.lamTest U (Dyadic.rowSigns U r) &&
    match reduce U (oracle U a) J levels with
    | none => false
    | some V => Dyadic.isConnectedB (V + Vᵀ)

theorem trial_sound {B : Mat n} (hB : IsSkew B) {σ : Equiv.Perm (Fin n)} {r a : Fin n}
    {levels : ℕ} (h : trial B σ r a J levels = true) : MutationAcyclic B := by
  simp only [trial, Bool.and_eq_true] at h
  obtain ⟨⟨hr,hl⟩,h⟩ := h
  split at h
  · cases h
  · rename_i V he
    obtain ⟨ht, ho, L, hg, hx⟩ := reduce_sound (companion_isUnitri _) he
    exact Dyadic.wild_yes hB σ ht ho hg hx h (Dyadic.rootCert_sound hr) r hl

end QuiverMutation.Plane

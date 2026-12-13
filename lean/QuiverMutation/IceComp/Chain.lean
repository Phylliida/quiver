import QuiverMutation.IceComp.First

/-!
# Escape sequences and Corollary 5.2 (`ICEC-PROOF.md` §5)

`Ev E`: `E` (latest move first) is a valid escape sequence from the base: the first move fires a proper
nonempty subset of a block, every later move fires a nonempty set of residents of one packet which is not
the previous apex. `ev_inv`: the invariant holds after every escape sequence. `ev_offblock`
(Corollary 5.2, the part used by the lower bound): after a nonempty escape sequence some entry inside a
block is nonzero, so the principal part is not that of a base matrix (`ev_ne_P0`).
-/

namespace IceComp

open Tang Matrix QuiverMutation

variable {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} {L : ℤ} {o : Fin m → Fin m → ℤ}

/-- A packet move: a representative of the packet and the fired residents. -/
abbrev Mov (m : ℕ) := Vx m × List (Vx m)

variable (A L o)

/-- The configuration after a list of moves (latest first), starting from the base. -/
def cfgE : List (Mov m) → Cfg m
  | [] => c0
  | (_, S) :: E => run A L o (cfgE E) S

/-- Valid escape sequences (latest move first). -/
def Ev : List (Mov m) → Prop
  | [] => False
  | [(q, S)] => FirstHyp q S
  | (q, S) :: (q', S') :: E => Ev ((q', S') :: E) ∧ ¬ SL (cfgE A L o ((q', S') :: E)) q' q ∧
      S ≠ [] ∧ S.Nodup ∧ ∀ a ∈ S, SL (cfgE A L o ((q', S') :: E)) q a

variable {A L o}

section
variable (hA : PairHyp A L) (ho : IsOrient o) {V : ℤ} (hB : Big A L V)
include hA ho hB

/-- Locations never merge under a move. -/
lemma MoveHyp.sep {c : Cfg m} {ap : Vx m} {ρ₀ : ℤ} {q : Vx m} {S : List (Vx m)}
    (H : MoveHyp A L o c ap ρ₀ q S) {v w : Vx m} (hvw : ¬ SL c v w) : ¬ SL (run A L o c S) v w := by
  have R1 := H.rig1 hA ho hB
  have R2 := H.rig2 hA ho hB
  have T := tri hA ho hB H.inv.sgn H.inv.i1 q
  rcases T v with hv | hv | hv <;> rcases T w with hw | hw | hw
  · exact fun e => hvw ((R1.SL_iff (Or.inr hv) (Or.inr hw)).1 e)
  · exact fun e => hvw ((R1.SL_iff (Or.inr hv) (Or.inl hw)).1 e)
  · exact fun e => hvw ((R2.SL_iff (Or.inr hv) (Or.inl hw)).1 e)
  · exact fun e => hvw ((R1.SL_iff (Or.inl hv) (Or.inr hw)).1 e)
  · exact fun e => hvw ((R1.SL_iff (Or.inl hv) (Or.inl hw)).1 e)
  · obtain ⟨n, x, h, vw, -⟩ := (H.cross hA ho hB hv hw).1; exact View.not_SL vw
  · exact fun e => hvw ((R2.SL_iff (Or.inl hv) (Or.inr hw)).1 e)
  · obtain ⟨n, x, h, vw, -⟩ := (H.cross hA ho hB hw hv).2; exact View.not_SL vw
  · exact fun e => hvw ((R2.SL_iff (Or.inl hv) (Or.inl hw)).1 e)

/-- **Theorem 5.1** (invariant part): the invariant holds after every escape sequence, with apex the
packet of the last move. -/
theorem ev_inv : ∀ (E : List (Mov m)) (q : Vx m) (S : List (Vx m)), Ev A L o ((q, S) :: E) →
    ∃ ρ₀, EInv A L o (cfgE A L o ((q, S) :: E)) q ρ₀
  | [], q, S, h => ⟨_, einv_first hA ho hB h⟩
  | (q', S') :: E, q, S, h => by
    obtain ⟨hE, hq, hne, hnd, hres⟩ := h
    obtain ⟨ρ₀, hI⟩ := ev_inv E q' S' hE
    exact ⟨_, einv_move hA ho hB ⟨hI, hq, hne, hnd, hres⟩⟩

/-- Separation after an escape sequence (needs a second block). -/
theorem ev_sep (hm : 1 < m) : ∀ (E : List (Mov m)) (q : Vx m) (S : List (Vx m)), Ev A L o ((q, S) :: E) →
    ∃ v w : Vx m, v.1 = w.1 ∧ ¬ SL (cfgE A L o ((q, S) :: E)) v w
  | [], q, S, h => by
    obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ q.1 := by
      by_cases h0 : q.1 = ⟨0, by omega⟩
      · exact ⟨⟨1, hm⟩, by rw [h0]; simp⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    exact ⟨(j, 0), (j, 4), rfl, first_sep hA ho hB h hj⟩
  | (q', S') :: E, q, S, h => by
    obtain ⟨hE, hq, hne, hnd, hres⟩ := h
    obtain ⟨ρ₀, hI⟩ := ev_inv hA ho hB E q' S' hE
    obtain ⟨v, w, e, hvw⟩ := ev_sep hm E q' S' hE
    exact ⟨v, w, e, MoveHyp.sep hA ho hB ⟨hI, hq, hne, hnd, hres⟩ hvw⟩

/-- **Corollary 5.2** (the part used by the lower bound): after a nonempty escape sequence some entry
inside a block of the principal part is nonzero. -/
theorem ev_offblock (hm : 1 < m) {E : List (Mov m)} (h : Ev A L o E) :
    ∃ v w : Vx m, v.1 = w.1 ∧ mat A L o (cfgE A L o E) v w ≠ 0 := by
  match E, h with
  | (q, S) :: E, h =>
    obtain ⟨ρ₀, hI⟩ := ev_inv hA ho hB E q S h
    obtain ⟨v, w, e, hvw⟩ := ev_sep hA ho hB hm E q S h
    exact ⟨v, w, e, mat_ne_zero hA ho hB hI.sgn hI.i1 hvw⟩

/-- After a nonempty escape sequence the principal part is not the principal part of any base matrix. -/
theorem ev_ne_P0 (hm : 1 < m) {E : List (Mov m)} (h : Ev A L o E) (o' : Fin m → Fin m → ℤ) :
    mat A L o (cfgE A L o E) ≠ P0 A L o' := by
  obtain ⟨v, w, e, hne⟩ := ev_offblock hA ho hB hm h
  intro hP
  apply hne
  rw [hP, show v = (v.1, v.2) from rfl, show w = (w.1, w.2) from rfl, P0_apply, if_pos e]

end

end IceComp

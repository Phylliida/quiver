import QuiverMutation.PAIndepStair.StairLoops

/-!
# Stair26: one iteration of the copy loop

Agent MIRA2S2 (skeleton: Mira-Cult/math `PROOF.md` §2, "Common two-way copy and exact cutoff"; own proofs).

`Sx A (g :: L)`: row 5 [14] at the value bit of the source glyph `g`; `A` = the older glyphs (chronological,
to the right), `L` = the newer glyphs (window, frontier, coupons; to the left), blank beyond both.
`S2 A L`: row 2 [10] at the tag of a source `U` (one step after `Sx A (U :: L)`).

Iterations (`Q` true glyphs): positive frontier `O` (`copyX`, `copyU2`, `copyU`); terminal frontier `G` with
coupons (`termX`, `termU2`, `termU1`); exterior, no coupon (`extX`, `extU2`); the end `finish`.
-/

namespace PAIndepStair

open Turing

/-- Row 5 at the value bit of the source glyph. -/
def Sx (A : List Gl) : List Gl → Turing.TM0.Cfg ℕ ℕ
  | [] => C 5 bl bl
  | g :: L => C 5 ((app (encL L) bl).cons g.t) ((app (encR A.reverse) bl).cons g.v)

/-- Row 2 at the tag of a source `U`. -/
def S2 (A L : List Gl) : Turing.TM0.Cfg ℕ ℕ := C 2 (app (encL L) bl) (((app (encR A.reverse) bl).cons 1).cons 1)

theorem Sx_cons (A : List Gl) (g : Gl) (L : List Gl) :
    Sx A (g :: L) = C 5 ((app (encL L) bl).cons g.t) ((app (encR A.reverse) bl).cons g.v) := rfl

theorem tru_rev {Q : List Gl} (hQ : ∀ g ∈ Q, Tru g) : ∀ g ∈ Q.reverse, Tru g :=
  fun g hg => hQ g (List.mem_reverse.1 hg)

/-- Finish an iteration: the forward scan has reached the borrowed tag. -/
macro "fin_iter" Q:ident : tactic => `(tactic| (rcases $Q:ident with _ | ⟨q, Q'⟩ <;>
  (tnorm; stp; simp only [Sx_cons, List.nil_append, List.cons_append]; tnorm; (try simp only [bl_cons]);
   exact Go.refl _)))

/-- Positive iteration, source `X`: the frontier coupon `O` becomes `X`. -/
theorem copyX (A Q Os : List Gl) (hQ : ∀ g ∈ Q, Tru g) :
    Go (Sx A (.X :: (Q ++ .O :: Os))) (Sx (A ++ [.X]) (Q ++ .X :: Os)) 0 := by
  rw [Sx_cons]; tnorm
  stp
  refine (xpath Q hQ 0 0 (Or.inl ⟨rfl, rfl⟩) _ _ _ _).trans0 ?_
  stp; stp; stp
  refine (fwd Q.reverse (tru_rev hQ) _ _).trans0 ?_
  tnorm
  fin_iter Q


/-- Positive iteration, source `U` (from row 2): the frontier coupon `O` becomes `U`. -/
theorem copyU2 (A Q Os : List Gl) (hQ : ∀ g ∈ Q, Tru g) :
    Go (S2 A (Q ++ .O :: Os)) (Sx (A ++ [.U]) (Q ++ .U :: Os)) 0 := by
  unfold S2; tnorm
  refine (upath Q hQ 2 0 (Or.inl ⟨rfl, rfl⟩) _ _ _ _).trans0 ?_
  stp; stp; stp
  refine (fwd Q.reverse (tru_rev hQ) _ _).trans0 ?_
  fin_iter Q

/-- Row 5 on a source `U` selects it (one step to `S2`). -/
theorem toS2 (A L : List Gl) {c : Turing.TM0.Cfg ℕ ℕ} {m : ℕ} (h : Go (S2 A L) c m) :
    Go (Sx A (.U :: L)) c m := by
  rw [Sx_cons]; unfold S2 at h; tnorm; stp; exact h

theorem copyU (A Q Os : List Gl) (hQ : ∀ g ∈ Q, Tru g) :
    Go (Sx A (.U :: (Q ++ .O :: Os))) (Sx (A ++ [.U]) (Q ++ .U :: Os)) 0 :=
  toS2 _ _ (copyU2 A Q Os hQ)

/-- Terminal iteration, source `X`, frontier `G` with a coupon: publish `X`. -/
theorem termX (A Q Os : List Gl) (hQ : ∀ g ∈ Q, Tru g) :
    Go (Sx A (.X :: (Q ++ .G :: .O :: Os))) (Sx (A ++ [.X]) (Q ++ .X :: .G :: Os)) 0 := by
  rw [Sx_cons]; tnorm
  stp
  refine (xpath Q hQ 0 0 (Or.inl ⟨rfl, rfl⟩) _ _ _ _).trans0 ?_
  stp; stp; stp; stp; stp
  refine (fwd Q.reverse (tru_rev hQ) _ _).trans0 ?_
  fin_iter Q

/-- Terminal iteration, source `U`, frontier `G` with two coupons: publish `U X`. -/
theorem termU2 (A Q Os : List Gl) (hQ : ∀ g ∈ Q, Tru g) :
    Go (S2 A (Q ++ .G :: .O :: .O :: Os)) (Sx (A ++ [.U]) (Q ++ .U :: .X :: .G :: Os)) 0 := by
  unfold S2; tnorm
  refine (upath Q hQ 2 0 (Or.inl ⟨rfl, rfl⟩) _ _ _ _).trans0 ?_
  stp; stp; stp; stp; stp; stp; stp; stp; stp; stp; stp; stp; stp
  refine (fwd Q.reverse (tru_rev hQ) _ _).trans0 ?_
  fin_iter Q

/-- Terminal iteration, source `U`, frontier `G` with one coupon: publish `U` only. -/
theorem termU1 (A Q : List Gl) (hQ : ∀ g ∈ Q, Tru g) :
    Go (S2 A (Q ++ [.G, .O])) (Sx (A ++ [.U]) (Q ++ [.U, .G])) 0 := by
  unfold S2; tnorm
  refine (upath Q hQ 2 0 (Or.inl ⟨rfl, rfl⟩) _ _ _ _).trans0 ?_
  stp; stp; stp; stp; stp; stp; stp; stp; stp; stp; stp; stp; stp
  refine (fwd Q.reverse (tru_rev hQ) _ _).trans0 ?_
  fin_iter Q

/-- Exterior iteration, source `X`, no coupon: nothing is published. -/
theorem extX (A Q : List Gl) (hQ : ∀ g ∈ Q, Tru g) :
    Go (Sx A (.X :: (Q ++ [.G]))) (Sx (A ++ [.X]) (Q ++ [.G])) 0 := by
  rw [Sx_cons]; tnorm
  stp
  refine (xpath Q hQ 0 0 (Or.inl ⟨rfl, rfl⟩) _ _ _ _).trans0 ?_
  stp; stp; stp; stp; stp
  refine (fwd Q.reverse (tru_rev hQ) _ _).trans0 ?_
  fin_iter Q

/-- Exterior iteration, source `U` (from row 2), no coupon. -/
theorem extU2 (A Q : List Gl) (hQ : ∀ g ∈ Q, Tru g) :
    Go (S2 A (Q ++ [.G])) (Sx (A ++ [.U]) (Q ++ [.G])) 0 := by
  unfold S2; tnorm
  refine (upath Q hQ 2 0 (Or.inl ⟨rfl, rfl⟩) _ _ _ _).trans0 ?_
  stp; stp; stp; stp; stp
  refine (fwd Q.reverse (tru_rev hQ) _ _).trans0 ?_
  fin_iter Q

/-- The end: row 5 on the guard `G` settles (row 0 [38] on the guard). -/
theorem finish (A : List Gl) : Go (Sx A [.G]) (C 0 bl (((app (encR A.reverse) bl).cons 0).cons 0)) 0 := by
  rw [Sx_cons]; tnorm; stp; exact Go.refl _

end PAIndepStair

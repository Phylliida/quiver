import QuiverMutation.PAIndepStair.StairFifo

/-!
# Stair26: opening, collector and the comparator of a positive cut

Agent MIRA2S2 (skeleton: Mira-Cult/math `PROOF.md` §2, "Opening and collector", "Positive comparator and
delayed delimiter"; own proofs).

`Cmp V N`: row 13 [28] at the tag of the newest glyph of `gsw V` (the digit under test is the last digit of
`V`); the newer glyphs `N` start with the separator `U` of the tested digit, followed by the *loan digit*
`X^a G^(c-1) X^m`, its boundary `bd ∈ {U, O}` (a value bit `1`) and the rest.
* `restoreIter`, `restoreLoop`: each candidate `X` spends one loan `G` (turning it back into `X`);
* `lowFinish`: the tested digit is `c-1`: its closing separator is reached, all tested `G`'s are restored and
  row 2 [10] stands on the accepted separator;
* `highFinish`: the tested digit is `≥ c`: the promotion keeps `c-1` of its `G`'s as the new loan;
* `comparator`: by smoothness every tested digit is `≥ c-1`, so this runs the high branch over the maximal
  suffix of digits `≥ c` and accepts the digit `c-1` before it;
* `opening`: settled word `Y' c 0^z` to the first comparator state.
-/

namespace PAIndepStair

open Turing

/-- The comparator state. -/
def Cmp (V : Word) (N : List Gl) : Turing.TM0.Cfg ℕ ℕ :=
  C 13 (app (encL N) bl) (app (encR (gsw V).reverse) bl)

/-- One loan is spent by the next candidate `X`. -/
theorem restoreIter (p k j x : ℕ) (T O' : List Gl) :
    Go (C 13 (app (encL (.U :: List.replicate p .X ++ List.replicate (k + 1) .G ++ T)) bl)
        (app (encR (List.replicate j .G ++ List.replicate (x + 1) .X ++ O')) bl))
      (C 13 (app (encL (.U :: List.replicate (p + 1) .X ++ List.replicate k .G ++ T)) bl)
        (app (encR (List.replicate (j + 1) .G ++ List.replicate x .X ++ O')) bl)) 0 := by
  tnorm
  rw [encL_rep_cons k Gl.G, encR_rep_cons x Gl.X, encL_rep_snoc p Gl.X]
  tnorm
  refine (scanG j _ _).trans0 ?_
  stp
  refine (backG j _ _).trans0 ?_
  stp
  refine (skipX p 1 (Or.inl rfl) _ _ _ _).trans0 ?_
  stp; stp; stp
  refine (walkV0 (List.replicate p .X) (fun g hg => Or.inl (List.eq_of_mem_replicate hg)) _ _).trans0 ?_
  tnorm
  stp; stp
  exact Go.refl _

/-- `n` candidates spend `n` loans. -/
theorem restoreLoop (n : ℕ) : ∀ (p k j x : ℕ) (T O' : List Gl),
    Go (C 13 (app (encL (.U :: List.replicate p .X ++ List.replicate (n + k) .G ++ T)) bl)
        (app (encR (List.replicate j .G ++ List.replicate (n + x) .X ++ O')) bl))
      (C 13 (app (encL (.U :: List.replicate (p + n) .X ++ List.replicate k .G ++ T)) bl)
        (app (encR (List.replicate (j + n) .G ++ List.replicate x .X ++ O')) bl)) 0 := by
  induction n with
  | zero => intro p k j x T O'; simpa using Go.refl _
  | succ n ih =>
    intro p k j x T O'
    have h1 := restoreIter p (n + k) j (n + x) T O'
    have h2 := ih (p + 1) k (j + 1) x T O'
    rw [show n + 1 + k = n + k + 1 by omega, show n + 1 + x = n + x + 1 by omega]
    rw [show p + (n + 1) = p + 1 + n by omega, show j + (n + 1) = j + 1 + n by omega]
    exact h1.trans0 h2

/-- The low branch: the tested digit is `c - 1 = e`; all `e` loans have been spent. -/
theorem lowFinish (e P : ℕ) (T : List Gl) (V : Word) :
    Go (C 13 (app (encL (.U :: List.replicate P .X ++ T)) bl)
        (app (encR (List.replicate e .G ++ .U :: (gsw V).reverse)) bl))
      (S2 (gsw (V ++ [e])) (List.replicate P .X ++ T)) 0 := by
  unfold S2
  simp only [gsw_append, gsw_blk, blk, List.reverse_append, List.reverse_cons, List.reverse_replicate]
  tnorm
  refine (scanG e _ _).trans0 ?_
  stp; stp
  refine (restoreG e _ _ _ _).trans0 ?_
  stp
  exact Go.refl _

/-- The high branch: the tested digit `u ≥ c = e + 1`; the old loan digit is fully restored, the candidate
keeps `e` of its tested `G`'s as the new loan. -/
theorem highFinish (e P x : ℕ) (bd : Gl) (hbd : bd = .U ∨ bd = .O) (T O' : List Gl) :
    Go (C 13 (app (encL (.U :: List.replicate P .X ++ bd :: T)) bl)
        (app (encR (List.replicate e .G ++ List.replicate (x + 1) .X ++ .U :: O')) bl))
      (C 13 (app (encL (.U :: List.replicate x .X ++ List.replicate e .G ++ .X :: .U ::
          List.replicate P .X ++ bd :: T)) bl) (app (encR O') bl)) 0 := by
  rcases hbd with rfl | rfl <;>
  · tnorm
    rw [encR_rep_cons x Gl.X]
    tnorm
    refine (scanG e _ _).trans0 ?_
    stp
    refine (backG e _ _).trans0 ?_
    stp
    refine (skipX P 1 (Or.inl rfl) _ _ _ _).trans0 ?_
    stp
    refine (sweep' P 20 (Or.inr rfl) _ _).trans0 ?_
    rw [encR_rep_cons e Gl.G]
    tnorm
    stp; stp; stp; stp
    refine (walkV0 (List.replicate e .G) (fun g hg => Or.inr (List.eq_of_mem_replicate hg)) _ _).trans0 ?_
    refine (walkV0 (List.replicate x .X) (fun g hg => Or.inl (List.eq_of_mem_replicate hg)) _ _).trans0 ?_
    tnorm
    stp; stp
    exact Go.refl _

theorem C_congr {q : ℕ} {L L' R R' : LB} (hL : L = L') (hR : R = R') : C q L R = C q L' R' := by
  rw [hL, hR]

/-- **The comparator** (`e = c - 1` loans). The prefix before the head digit is `P ++ [e] ++ H` with every
digit of `H` at least `e + 1`; the loan digit restores to the start of `gsw D`. The comparator runs the high
branch over `H` and accepts the digit `e`: row 2 [10] stands on the accepted separator, and the newer glyphs
are `gsw (H ++ D)` (minus that separator) followed by the coupons. -/
theorem comparator (e z : ℕ) (P : Word) (H : Word) (hH : ∀ u ∈ H, e + 1 ≤ u) :
    ∀ (a m : ℕ) (bd : Gl), (bd = .U ∨ bd = .O) → ∀ (T' : List Gl) (D : Word),
    Gl.U :: List.replicate (a + e + m) .X ++ bd :: T' = gsw D ++ List.replicate (z + 2) .O →
    ∃ L, Gl.U :: L = gsw (H ++ D) ++ List.replicate (z + 2) .O ∧
      Go (Cmp (P ++ [e] ++ H) (.U :: List.replicate a .X ++ List.replicate e .G ++ List.replicate m .X ++
        bd :: T')) (S2 (gsw (P ++ [e])) L) 0 := by
  induction H using List.reverseRecOn with
  | nil =>
    intro a m bd hbd T' D hD
    refine ⟨List.replicate (a + e) .X ++ List.replicate m .X ++ bd :: T', ?_, ?_⟩
    · rw [List.nil_append, ← hD, List.replicate_add]; simp
    · have h1 := restoreLoop e a 0 0 0 (List.replicate m .X ++ bd :: T') (.U :: (gsw P).reverse)
      have h2 := lowFinish e (a + e) (List.replicate m .X ++ bd :: T') P
      refine Go.mono (C_congr ?_ ?_) ?_ (h1.trans0 (Go.mono (C_congr ?_ ?_) rfl h2))
      · simp
      · simp [blk]
      · simp only [List.replicate_add, List.append_assoc]
      · simp
      · simp
  | append_singleton H u ih =>
    intro a m bd hbd T' D hD
    have hu : e + 1 ≤ u := hH u (by simp)
    obtain ⟨x, rfl⟩ : ∃ x, u = e + (x + 1) := ⟨u - e - 1, by omega⟩
    have hH' : ∀ v ∈ H, e + 1 ≤ v := fun v hv => hH v (by simp [hv])
    obtain ⟨L, hL, hgo⟩ := ih hH' x 1 .U (Or.inl rfl) (List.replicate (a + e + m) .X ++ bd :: T')
      ((e + (x + 1)) :: D) (by
        rw [gsw_cons, List.append_assoc, ← hD, show x + e + 1 = e + (x + 1) by omega]
        simp [blk])
    refine ⟨L, by rw [hL]; simp, ?_⟩
    have h1 := restoreLoop e a 0 0 (x + 1) (List.replicate m .X ++ bd :: T')
      (.U :: (gsw (P ++ [e] ++ H)).reverse)
    have h2 := highFinish e (a + e + m) x bd hbd T' (gsw (P ++ [e] ++ H)).reverse
    refine Go.mono (C_congr ?_ ?_) rfl (h1.trans0 (Go.mono ?_ rfl (h2.trans0 (Go.mono ?_ rfl hgo))))
    · simp
    · simp [blk]
    · apply C_congr
      · simp only [List.replicate_add, List.replicate_zero, List.nil_append, List.append_assoc,
          List.cons_append, Nat.add_zero, Nat.zero_add]
      · simp
    · simp [Cmp]

theorem gsw_rep_zero (z : ℕ) : gsw (List.replicate z 0) = List.replicate z .U := by
  induction z with
  | zero => rfl
  | succ z ih => rw [List.replicate_succ, gsw_cons, ih]; simp [blk, List.replicate_succ]

/-- **Opening and collector** of a positive cut: from the settled word `Y' (e+1) 0^z` to the first comparator
state (the first `X` of the head digit owed as `O`, its other `e` glyphs `X` lent as `G`). -/
theorem opening (Y' : Word) (e z : ℕ) :
    Go (settled (Y' ++ [e + 1] ++ List.replicate z 0))
      (Cmp (0 :: Y') (.U :: List.replicate e .G ++ .O :: List.replicate (z + 1) .O)) 0 := by
  unfold settled Cmp
  have hg : (gsw (0 :: (Y' ++ [e + 1] ++ List.replicate z 0))).reverse =
      List.replicate z .U ++ List.replicate (e + 1) .X ++ .U :: (gsw (0 :: Y')).reverse := by
    rw [← List.cons_append, ← List.cons_append, gsw_append, gsw_append, gsw_rep_zero, gsw_blk]
    simp [blk]
  rw [hg]
  tnorm
  stp; stp; stp; stp; stp; stp; stp; stp; stp; stp
  refine (collect z _ _).trans0 ?_
  rw [encR_rep_cons e Gl.X]
  tnorm
  stp; stp
  refine (loans e _ _).trans0 ?_
  stp; stp; stp; stp
  rw [encL_rep_snoc z Gl.O]
  tnorm
  simp only [bl_cons]
  exact Go.refl _

end PAIndepStair

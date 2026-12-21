import QuiverMutation.TLPSurf.AnnNec8

/-!
# Necessity of condition (3): equal peripheral heights on a boundary (TLPSURF5, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Necessary bounds within a boundary". On a
boundary with `s ≥ 4` marked points, two peripheral labels are disjoint or nested (they do not
cross). Disjoint: `relD1`, `relD2`. Nested `A ⊋ B`:

* `relN1` (`H A ≤ H B`): if `A` does not reach the last vertex, the local cases `n1a`–`n1e`;
  if it does, translate it (`AlignL`); for the whole boundary, `n1a`, `n1b`, `n1d` or the right
  side `(b1, lo + s)` of a face of `A`;
* `relN2` (`H B ≤ H A`): the mirror (`n2a`–`n2e`, `AlignR`, the left side `(lo, b2)`).

`relBd` combines them; **`nec_outer`**, **`nec_inner`**: condition (3) of the test is necessary.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon QuiverMutation.COQ
open scoped Classical

variable {m p q : ℕ}

namespace ASt

/-- `H A ≤ H B` for `A ⊋ B`, `A` not reaching the last vertex. -/
theorem relN1_ne {lo s : ℕ} (hb : IsBd p q lo s) (hc : D2Core p q m lo s) (y : ASt p q m)
    {A B : Fin (m + 1)} {a1 a2 b1 b2 : ℕ} (hA : y.T A = (a1, a2)) (hB : y.T B = (b1, b2))
    (h1 : lo ≤ a1) (h2 : a1 ≤ b1) (h3 : b1 + 2 ≤ b2) (h4 : b2 ≤ a2) (h5 : a2 < lo + s)
    (hne : a1 < b1 ∨ b2 < a2) : y.Rel A B 0 := by
  rcases Nat.lt_or_ge (a2 + 1) (lo + s) with h6 | h6
  · exact n1c hb hc y hA hB h1 h2 h3 h4 (by omega)
  rcases Nat.lt_or_ge b2 a2 with h7 | h7
  · rcases Nat.lt_or_ge (b2 + 1) a2 with h8 | h8
    · exact n1b hb hc y hA hB h1 h2 h3 (by omega) (by omega)
    rcases Nat.lt_or_ge (b1 + 2) b2 with h9 | h9
    · exact n1d hb hc y hA hB h1 h2 (by omega) (by omega) (by omega)
    · exact n1e hb hc y hA hB h1 h2 (by omega) (by omega) (by omega)
  · exact n1a hb hc y hA hB h1 (by omega) h3 (by omega) (by omega)

/-- `H A ≤ H B` for `A ⊋ B`, `A` ending at the last vertex but not starting at the first. -/
theorem relN1_end {lo s : ℕ} (hb : IsBd p q lo s) (hc : D2Core p q m lo s)
    (hL : AlignL p q m lo s) (y : ASt p q m)
    {A B : Fin (m + 1)} {a1 a2 b1 b2 : ℕ} (hA : y.T A = (a1, a2)) (hB : y.T B = (b1, b2))
    (h1 : lo < a1) (h2 : a1 ≤ b1) (h3 : b1 + 2 ≤ b2) (h4 : b2 ≤ a2) (h5 : a2 = lo + s)
    (hne : a1 < b1 ∨ b2 < a2) : y.Rel A B 0 :=
  hL y A B a1 a2 a1 a2 b1 b2 0 h1 le_rfl (by omega) le_rfl h2 h3 h4 (by omega) hA hB
    (fun y' hA' hB' => relN1_ne hb hc y' hA' hB' (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega))

/-- **Nested arcs, `H A ≤ H B`** for `A ⊋ B` on a boundary with at least four marked points. -/
theorem relN1 {lo s : ℕ} (hb : IsBd p q lo s) (hs : 4 ≤ s) (hc : D2Core p q m lo s)
    (hL : AlignL p q m lo s) (y : ASt p q m)
    {A B : Fin (m + 1)} {a1 a2 b1 b2 : ℕ} (hA : y.T A = (a1, a2)) (hB : y.T B = (b1, b2))
    (h1 : lo ≤ a1) (h2 : a1 ≤ b1) (h3 : b1 + 2 ≤ b2) (h4 : b2 ≤ a2) (h5 : a2 ≤ lo + s)
    (hne : a1 < b1 ∨ b2 < a2) : y.Rel A B 0 := by
  rcases Nat.lt_or_ge a2 (lo + s) with h6 | h6
  · exact relN1_ne hb hc y hA hB h1 h2 h3 h4 h6 hne
  rcases Nat.lt_or_ge lo a1 with h7 | h7
  · exact relN1_end hb hc hL y hA hB h7 h2 h3 h4 (by omega) hne
  rcases Nat.lt_or_ge b2 a2 with h8 | h8
  · rcases Nat.lt_or_ge (b2 + 1) a2 with h9 | h9
    · exact n1b hb hc y hA hB h1 h2 h3 (by omega) h5
    rcases Nat.lt_or_ge (b1 + 2) b2 with h10 | h10
    · exact n1d hb hc y hA hB h1 h2 (by omega) (by omega) h5
    -- `A` is the whole boundary, `B = (b1, b1 + 2)` with `b1 + 3 = lo + s`
    have hb' := hb; unfold IsBd at hb'
    have hp := y.h.hp; have hq := y.h.hq
    refine Rel.ins y [(a1, b1), (b1, a2)] (by lst_tac) (by lst_tac) hA hB (by lst_tac)
      (by lst_tac) (fun y' _ hE hA' hB' => ?_)
    obtain ⟨C, hC, -⟩ := y'.label_at (hE (b1, a2) (by simp)) (by simp only; omega)
      (by simp only; omega)
    exact Rel.faceL (g := C) (fun H hd => y'.le_ae_be hd (show a1 < b1 by omega)
      (hE (a1, b1) (by simp)) hA' hC (hb.nb (by omega) (by omega)) (hb.nb (by omega) (by omega)))
      (relN1_end hb hc hL y' hC hB' (by omega) le_rfl h3 (by omega) (by omega) (by omega))
  · exact n1a hb hc y hA hB h1 (by omega) h3 (by omega) h5

/-- `H B ≤ H A` for `A ⊋ B`, `A` not starting at the first vertex. -/
theorem relN2_ns {lo s : ℕ} (hb : IsBd p q lo s) (hc : D2Core p q m lo s) (y : ASt p q m)
    {A B : Fin (m + 1)} {a1 a2 b1 b2 : ℕ} (hA : y.T A = (a1, a2)) (hB : y.T B = (b1, b2))
    (h1 : lo < a1) (h2 : a1 ≤ b1) (h3 : b1 + 2 ≤ b2) (h4 : b2 ≤ a2) (h5 : a2 ≤ lo + s)
    (hne : a1 < b1 ∨ b2 < a2) : y.Rel B A 0 := by
  rcases Nat.lt_or_ge (lo + 1) a1 with h6 | h6
  · exact n2c hb hc y hA hB (by omega) h2 h3 h4 h5
  rcases Nat.lt_or_ge a1 b1 with h7 | h7
  · rcases Nat.lt_or_ge (a1 + 1) b1 with h8 | h8
    · exact n2b hb hc y hA hB (by omega) (by omega) h3 h4 h5
    rcases Nat.lt_or_ge (b1 + 2) b2 with h9 | h9
    · exact n2d hb hc y hA hB (by omega) (by omega) (by omega) h4 h5
    · exact n2e hb hc y hA hB (by omega) (by omega) (by omega) h4 h5
  · exact n2a hb hc y hA hB (by omega) (by omega) h3 (by omega) h5

/-- `H B ≤ H A` for `A ⊋ B`, `A` starting at the first vertex but not ending at the last. -/
theorem relN2_start {lo s : ℕ} (hb : IsBd p q lo s) (hc : D2Core p q m lo s)
    (hR : AlignR p q m lo s) (y : ASt p q m)
    {A B : Fin (m + 1)} {a1 a2 b1 b2 : ℕ} (hA : y.T A = (a1, a2)) (hB : y.T B = (b1, b2))
    (h1 : lo = a1) (h2 : a1 ≤ b1) (h3 : b1 + 2 ≤ b2) (h4 : b2 ≤ a2) (h5 : a2 < lo + s)
    (hne : a1 < b1 ∨ b2 < a2) : y.Rel B A 0 :=
  hR y B A a1 a2 b1 b2 a1 a2 0 (by omega) h2 h3 h4 le_rfl (by omega) le_rfl h5 hB hA
    (fun y' hB' hA' => relN2_ns hb hc y' hA' hB' (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega))

/-- **Nested arcs, `H B ≤ H A`** for `A ⊋ B` on a boundary with at least four marked points. -/
theorem relN2 {lo s : ℕ} (hb : IsBd p q lo s) (hs : 4 ≤ s) (hc : D2Core p q m lo s)
    (hR : AlignR p q m lo s) (y : ASt p q m)
    {A B : Fin (m + 1)} {a1 a2 b1 b2 : ℕ} (hA : y.T A = (a1, a2)) (hB : y.T B = (b1, b2))
    (h1 : lo ≤ a1) (h2 : a1 ≤ b1) (h3 : b1 + 2 ≤ b2) (h4 : b2 ≤ a2) (h5 : a2 ≤ lo + s)
    (hne : a1 < b1 ∨ b2 < a2) : y.Rel B A 0 := by
  rcases Nat.lt_or_ge lo a1 with h6 | h6
  · exact relN2_ns hb hc y hA hB h6 h2 h3 h4 h5 hne
  rcases Nat.lt_or_ge a2 (lo + s) with h7 | h7
  · exact relN2_start hb hc hR y hA hB (by omega) h2 h3 h4 h7 hne
  rcases Nat.lt_or_ge a1 b1 with h8 | h8
  · rcases Nat.lt_or_ge (a1 + 1) b1 with h9 | h9
    · exact n2b hb hc y hA hB h1 (by omega) h3 h4 h5
    rcases Nat.lt_or_ge (b1 + 2) b2 with h10 | h10
    · exact n2d hb hc y hA hB h1 (by omega) (by omega) h4 h5
    -- `A` is the whole boundary, `B = (lo + 1, lo + 3)`
    have hb' := hb; unfold IsBd at hb'
    have hp := y.h.hp; have hq := y.h.hq
    refine Rel.ins y [(a1, b2), (b2, a2)] (by lst_tac) (by lst_tac) hB hA (by lst_tac)
      (by lst_tac) (fun y' _ hE hB' hA' => ?_)
    obtain ⟨C, hC, -⟩ := y'.label_at (hE (a1, b2) (by simp)) (by simp only; omega)
      (by simp only; omega)
    exact Rel.faceR (g := C)
      (relN2_start hb hc hR y' hC hB' (by omega) (by omega) h3 le_rfl (by omega) (by omega))
      (fun H hd => y'.le_ab_ae hd (show b2 < a2 by omega) (hE (b2, a2) (by simp)) hC hA'
        (hb.nb (by omega) (by omega)) (hb.nb (by omega) (by omega)))
  · exact n2a hb hc y hA hB h1 (by omega) h3 (by omega) h5

/-- **Two peripheral labels of one boundary** (at least four marked points): `H A ≤ H B`. -/
theorem relBd {lo s : ℕ} (hb : IsBd p q lo s) (hs : 4 ≤ s) (hc : D2Core p q m lo s)
    (hL : AlignL p q m lo s) (hR : AlignR p q m lo s) (y : ASt p q m)
    {A B : Fin (m + 1)} {a1 a2 b1 b2 : ℕ} (hA : y.T A = (a1, a2)) (hB : y.T B = (b1, b2))
    (h1 : lo ≤ a1) (h2 : a1 + 2 ≤ a2) (h3 : a2 ≤ lo + s) (h4 : lo ≤ b1) (h5 : b1 + 2 ≤ b2)
    (h6 : b2 ≤ lo + s) (hx : ¬ Cross (a1, a2) (b1, b2)) : y.Rel A B 0 := by
  by_cases heq : a1 = b1 ∧ a2 = b2
  · have : A = B := y.h.inj' (by rw [hA, hB, heq.1, heq.2])
    subst this; exact Rel.final fun H _ _ => by simp
  unfold Cross at hx; simp only at hx
  rcases (by omega : a2 ≤ b1 ∨ b2 ≤ a1 ∨ (a1 ≤ b1 ∧ b2 ≤ a2) ∨ (b1 ≤ a1 ∧ a2 ≤ b2)) with
    h | h | h | h
  · exact relD1 hb y hA hB h1 h2 h h5 h6
  · exact relD2 hb hc y hB hA h4 h5 h h2 h3
  · exact relN1 hb hs hc hL y hA hB h1 h.1 h5 h.2 h3 (by omega)
  · exact relN2 hb hs hc hR y hB hA h4 h.1 h2 h.2 h6 (by omega)

/-- **Equal peripheral heights on a boundary with at least four marked points.** -/
theorem nec_bd {lo s : ℕ} (hb : IsBd p q lo s) (hs : 4 ≤ s) (hc : D2Core p q m lo s)
    (hL : AlignL p q m lo s) (hR : AlignR p q m lo s) (x : ASt p q m)
    {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o) {H : Fin (m + 1) → ℤ}
    (hd : HasCut x.B o (x.D H)) {i j : Fin (m + 1)} (hi : lo ≤ (x.T i).1 ∧ (x.T i).2 ≤ lo + s)
    (hj : lo ≤ (x.T j).1 ∧ (x.T j).2 ≤ lo + s) : H i = H j := by
  have hb' := hb; unfold IsBd at hb'
  have hp := x.h.hp; have hq := x.h.hq
  have hic : i ≠ x.c := fun e => by have := x.h.cut; rw [← e] at this; rw [this] at hi; omega
  have hjc : j ≠ x.c := fun e => by have := x.h.cut; rw [← e] at this; rw [this] at hj; omega
  have li := x.h.lt hic; have lj := x.h.lt hjc
  have hx := x.h.noncross (x.h.edge hic) (x.h.edge hjc)
  rcases hTi : x.T i with ⟨a1, a2⟩
  rcases hTj : x.T j with ⟨b1, b2⟩
  rw [hTi] at hi li hx; rw [hTj] at hj lj hx
  simp only at hi hj li lj
  have e1 := Rel.apply htlp hd (relBd hb hs hc hL hR x hTi hTj hi.1 li.1 hi.2 hj.1 lj.1 hj.2 hx)
  have hx' : ¬ Cross (b1, b2) (a1, a2) := by unfold Cross at hx ⊢; simp only at hx ⊢; omega
  have e2 := Rel.apply htlp hd (relBd hb hs hc hL hR x hTj hTi hj.1 lj.1 hj.2 hi.1 li.1 hi.2 hx')
  omega

/-- **Condition (3), outer boundary.** -/
theorem nec_outer (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o)
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) (hp4 : 4 ≤ p) {i j : Fin (m + 1)}
    (hi : IsOut p (x.T i)) (hj : IsOut p (x.T j)) : H i = H j := by
  unfold IsOut at hi hj
  exact nec_bd (lo := 0) (s := p) (Or.inl ⟨rfl, rfl⟩) hp4 d2core_out alignL_out alignR_out x
    htlp hd ⟨Nat.zero_le _, by omega⟩ ⟨Nat.zero_le _, by omega⟩

/-- **Condition (3), inner boundary.** -/
theorem nec_inner (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o)
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) (hq4 : 4 ≤ q) {i j : Fin (m + 1)}
    (hi : IsIn p (x.T i)) (hj : IsIn p (x.T j)) : H i = H j := by
  unfold IsIn at hi hj
  have li := x.h.lt' i; have lj := x.h.lt' j
  exact nec_bd (lo := p + 1) (s := q) (Or.inr ⟨rfl, rfl⟩) hq4 d2core_in alignL_in alignR_in x
    htlp hd ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

end ASt

end QuiverMutation.TLP.Annulus

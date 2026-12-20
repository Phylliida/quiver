import QuiverMutation.TLPRank4.Extend

/-!
# Recognition of totally linearly proper orders on at most four vertices (TLP3, milestone M3)

[P10-PROOF, "Full recognition on at most four vertices", Theorem]: *On at most four vertices of a
mutation-acyclic quiver, TLP is equivalent to the prescribed cyclic windings together with the
universal test on all two-index alphabets.* [P10-RESULTS, item 7.]

* `tlp_rank4_iff`: for skew-symmetric mutation-acyclic `B` with `n ≤ 4`, an order `o` is TLP iff it
  lies in `Λ(B)` (prescribed windings, `InLambda`) and every word on at most two letters has a run
  ending in a linearly proper order.
* `tlp_rank4_iff_fpok`: equivalently, `o ∈ Λ(B)` and all frozen-pair tests pass in the order's own
  gauge (`FPOK B (cutDeg o)`).
* `tlpOnline_iff_tlp_rank4`: online TLP (signs chosen without lookahead) equals TLP for `n ≤ 4`.

Proof: the set of orders of the totally proper class passing all frozen-pair tests is a strategy
(`isStrategy_fpStrat`): such an order is linearly proper (`linProper_of_fpok`), and `extend`
performs every mutation inside the set.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- Passing the frozen-pair tests at the starting position gives linear properness. -/
theorem linProper_of_fpok {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (hT : TotallyProper B o) (hF : FPOK B (cutDeg o)) : LinProper B o := by
  rw [linProper_iff_not_cut_cut hB (fn_cor_14_10 hB hT)]
  rintro x y z hxy hyz ⟨c1, c2⟩
  by_cases hxz : x = z
  · subst hxz; have := hB x y; omega
  have := ((hF x z hxz).ptest.2.2 y (ne_of_pos hB hxy).symm (ne_of_pos hB hyz)).1 hxy hyz
  omega

/-- The strategy: orders of the totally proper class passing all frozen-pair tests. -/
def FPStrat (B : Mat n) (o : Equiv.Perm (Fin n)) : Prop :=
  IsSkew B ∧ MutationAcyclic B ∧ TotallyProper B o ∧ FPOK B (cutDeg o)

/-- **The frozen-pair orders form an online strategy** (`n ≤ 4`). -/
theorem isStrategy_fpStrat (hn : n ≤ 4) : IsStrategy (FPStrat (n := n)) := by
  rintro B o ⟨hB, hMA, hT, hF⟩
  refine ⟨linProper_of_fpok hB hT hF, fun k => ?_⟩
  obtain ⟨o', hr, hT', hF'⟩ := extend hB hMA hn hT hF (k := k)
  obtain ⟨hB', hMA', -⟩ := ext_basic hB hMA hT (k := k)
  exact ⟨o', hr, hB', hMA', hT', hF'⟩

/-- Passing all frozen-pair tests gives online TLP (`n ≤ 4`). -/
theorem tlpOnline_of_fpok {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) (hn : n ≤ 4)
    {o : Equiv.Perm (Fin n)} (hT : TotallyProper B o) (hF : FPOK B (cutDeg o)) :
    TLPOnline B o :=
  ⟨FPStrat, isStrategy_fpStrat hn, hB, hMA, hT, hF⟩

/-- **Rank at most four, frozen-pair form** [P10-PROOF, "Full recognition on at most four
vertices", Theorem; P10-RESULTS item 7: "equivalently all frozen-pair bounds C_ij ≥ 0 in the
order's own gauge"]. -/
theorem tlp_rank4_iff_fpok {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) (hn : n ≤ 4)
    (o : Equiv.Perm (Fin n)) : TLP B o ↔ InLambda B o ∧ FPOK B (cutDeg o) := by
  constructor
  · intro h
    exact ⟨tlp_inLambda hB h, fun i j _ => allowed_of_tlp hB h i j⟩
  · rintro ⟨hΛ, hF⟩
    exact (tlpOnline_of_fpok hB hMA hn (totallyProper_of_inLambda hB hMA hΛ) hF).tlp

/-- **Rank at most four** [P10-PROOF, "Full recognition on at most four vertices", Theorem]: for a
skew-symmetric mutation-acyclic `B` on at most four vertices, an order is totally linearly proper
iff it has the prescribed windings on chordless cycles (`o ∈ Λ(B)`) and every word on at most two
letters has a run ending in a linearly proper order. -/
theorem tlp_rank4_iff {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) (hn : n ≤ 4)
    (o : Equiv.Perm (Fin n)) :
    TLP B o ↔ InLambda B o ∧ ∀ f s : Fin n, ∀ w : List (Fin n), (∀ c ∈ w, c = f ∨ c = s) →
      ∃ o', LRun B o w o' ∧ LinProper (mutateSeq w B) o' := by
  constructor
  · intro h
    exact ⟨tlp_inLambda hB h, fun _ _ w _ => h.2 w⟩
  · rintro ⟨hΛ, h2⟩
    have hT := totallyProper_of_inLambda hB hMA hΛ
    exact (tlpOnline_of_fpok hB hMA hn hT (fpok_of_twoIndex hB hT hn h2)).tlp

/-- **Online TLP equals TLP on at most four vertices** (mutation-acyclic `B`). -/
theorem tlpOnline_iff_tlp_rank4 {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B)
    (hn : n ≤ 4) (o : Equiv.Perm (Fin n)) : TLPOnline B o ↔ TLP B o := by
  refine ⟨TLPOnline.tlp, fun h => ?_⟩
  obtain ⟨hΛ, hF⟩ := (tlp_rank4_iff_fpok hB hMA hn o).1 h
  exact tlpOnline_of_fpok hB hMA hn (totallyProper_of_inLambda hB hMA hΛ) hF

end QuiverMutation.TLP

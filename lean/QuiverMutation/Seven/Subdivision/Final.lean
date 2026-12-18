import QuiverMutation.Seven.Subdivision.Count

/-! # A finite cutoff for the single-diagram theorem

This theorem is a reduction. Neither this file nor its dependencies
assert that the residual finite family has been exhausted. -/
namespace QuiverMutation.Seven
open Subdivision Patterns FiniteType
variable {n : ℕ} {B S : Mat n} {k : Fin n}

lemma Exit.full (e : Exit B k) : FullPattern (mutate k B) k := by
  apply e.covers_pattern
  by_contra h;exact e.out ⟨e.pass.thin_step e.skew _,h⟩

lemma Exit.stage (e : Exit B k) (lo : ∀ m, m < n → ¬ Fails m) {m} {Q : Mat m}
    {H : Finset (Fin m)} {L : Layout m n} (fit : Fits (mutate k B) Q H L)
    (full : ∀ i, i ≠ k → i ∈ L.used H) (pack : ∀ {r} {T : Mat r}, Stretch T Q H → Forbidden T) :
    Stage (mutate k B) k Q H L :=
  ⟨mutate_isSkew e.skew,by simpa using e.pass,lo,fit,full,pack⟩

theorem Exit.bound (e : Exit B k) (lo : ∀ m, m < n → ¬Fails m) : n ≤ 25 := by
  rcases e.full with ⟨h,s,t,L,g,q⟩|⟨L,g,q⟩
  · exact (e.stage lo g q (fun a => .inl ⟨h,s,t,a⟩)).rank (ports h s t)
  exact (e.stage lo g q (fun a => .inr a)).rank (by decide +kernel)

lemma Thin.weights (t : Thin B S) (sk : IsSkew B) (i j : Fin n) : |B i j| ≤ 2 := by
  by_cases h : i = j
  · subst j;have := sk i i;rw [abs_le];omega
  rw [←t.adm.2.1 i j h];exact abs_le_two_of_psd t.sym t.adm.1 t.psd _ _ h

/-- In the input and in the pattern-bearing mutant, *all* multiplicities
are ≤ 2. No higher-rank recognition assumption is needed. -/
theorem cutoff_witness (hn : 0 < n) (bad : ¬ SingleDiagram n) :
    ∃ m, 5 ≤ m ∧ m ≤ 25 ∧ m ≤ n ∧ ∃ (Q A : Mat m) (x : Fin m),
      Base Q A ∧ FullPattern (mutate x Q) x ∧ (∀ i j, |Q i j| ≤ 2) ∧
      (∀ i j, |mutate x Q i j| ≤ 2) ∧ ¬ MutationAcyclic Q := by
  classical
  have h : ∃ r, Fails r := ⟨n,fails_of_single hn bad⟩
  have lo : ∀ m, m < Nat.find h → ¬ Fails m := fun _ u => Nat.find_min h u
  obtain ⟨Q,x,e⟩ := exit_of_minimal (Nat.find_spec h) lo
  obtain ⟨A,t⟩ := e.pass.1
  obtain ⟨_,u⟩ := e.pass.thin_step e.skew x
  exact ⟨_,e.large,e.bound lo,Nat.find_min' h (fails_of_single hn bad),Q,A,x,
    ⟨e.large,e.skew,e.connected,t,e.corank t,e.pass.2,e.proper⟩,e.full,t.weights e.skew,
    u.weights (mutate_isSkew e.skew),e.not_ma⟩

/-- It suffices to check the ranks 5–25, inclusive. -/
theorem cutoff_25 : (∀ n, 0 < n → SingleDiagram n) ↔
    (∀ n, 5 ≤ n → n ≤ 25 → SingleDiagram n) := by
  refine ⟨fun a n h _ => a n (by omega),?_⟩
  intro small n pos;by_contra bad
  obtain ⟨m,lo,hi,_,Q,A,x,b,p,_⟩ := cutoff_witness pos bad
  exact counterexample b ((b.defect_iff x).mpr p) (small _ lo hi)

/-- A finite local formulation. Instead of checking the conclusion about
mutation classes one can just rule out these labelled exits at a pivot. -/
theorem cutoff_local : (∀ n, 0 < n → SingleDiagram n) ↔
    ∀ n, 5 ≤ n → n ≤ 25 → ∀ (Q : Mat n) (k : Fin n), IsSkew Q → IsConnected Q →
      (∀ i j, |Q i j| ≤ 2) → (∀ i j, |mutate k Q i j| ≤ 2) →
      LocalAffine Q → ¬ FullPattern (mutate k Q) k := by
  constructor
  · intro yes n l _ Q k s c _ _ input f
    exact (single_iff_avoid (by omega : 0 < n)).mp (yes n (by omega)) Q s c input k f.forbidden
  intro small n pos; by_contra bad
  obtain ⟨m,lo,hi,_,Q,A,x,b,p,s,t,_⟩ := cutoff_witness pos bad
  exact small m lo hi Q x b.sk b.conn s t ⟨⟨A,b.thin.adm,b.thin.sym,b.thin.psd,b.one⟩,b.free⟩ p
end QuiverMutation.Seven

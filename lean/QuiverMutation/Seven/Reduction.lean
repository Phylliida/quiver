import QuiverMutation.Seven.Spanning

/-! # Full reduction to the two types of spanning defect

No implication in this file assumes Seven 3.1. In particular the final
equivalence does not assert that either family of defects is empty. -/
namespace QuiverMutation.Seven
open Patterns FiniteType
variable {n : ℕ} {B S : Mat n} {k : Fin n}

lemma Exit.not_ma (e : Exit B k) : ¬MutationAcyclic B := by
  intro ma
  obtain ⟨S,t⟩ := e.pass.1
  have good := everywhere_of_ma_thin e.skew ma t
  exact e.out ⟨good _ (mutEquiv_mutateSeq _ [k]),good.avoid e.skew (mutEquiv_mutateSeq _ [k])⟩

lemma Exit.connected (e : Exit B k) : IsConnected B := by
  by_contra h
  obtain ⟨r,m,eq,pr,pm,π,sep⟩ := disconnected_split h
  subst n
  have L := π.injective.comp (Fin.castAdd_injective r m)
  have R := π.injective.comp (Fin.natAdd_injective m r)
  obtain ⟨xs,σ,l⟩ := acyclic_of_orbit (isSkew_submatrix e.skew _)
    (e.proper pr (by omega) _ L)
  obtain ⟨ys,θ,g⟩ := acyclic_of_orbit (isSkew_submatrix e.skew _)
    (e.proper pm (by omega) _ R)
  have ma : MutationAcyclic (relabel π B) := by
    rw [eq_glue_of_split (isSkew_relabel e.skew π) sep]
    refine ⟨xs.map (Fin.castAdd m) ++ ys.map (Fin.natAdd r),glueπ σ θ,?_⟩
    rw [mutateSeq_glue_maps',relabel_glue]; exact upper_glue l g
  have := mutationAcyclic_relabel ma π.symm
  rw [relabel_symm] at this; exact e.not_ma this

lemma Exit.corank (e : Exit B k) (t : Thin B S) : Seven.corank S = 1 := by
  apply (corank_one_iff t.sym t.psd).mpr;refine ⟨t.regular,?_⟩
  intro pd
  have fin := (positive_iff_twoFinite e.skew t.adm t.sym).mp pd
  exact e.not_ma (acyclic_of_orbit e.skew (everywhere_of_finite e.skew (by have := k.isLt;omega) fin))

lemma Exit.input (e : Exit B k) : LocalAffine B := by
  obtain ⟨S,t⟩ := e.pass.1
  exact ⟨⟨S,t.adm,t.sym,t.psd,e.corank t⟩,e.pass.2⟩

lemma Exit.large (e : Exit B k) : 5 ≤ n := by
  by_contra! l
  have aff := (theorem_3_1_small e.skew e.connected (by have := k.isLt;omega) (by omega)).mpr e.input
  exact e.not_ma aff.ma

/-- Data for the two residual problems. `proper` is available for *every*
nonempty proper full subquiver before the mutation, not just single deletions. -/
structure Base (B S : Mat n) : Prop where
  rank : 5 ≤ n
  sk : IsSkew B
  conn : IsConnected B
  thin : Thin B S
  one : corank S = 1
  free : ¬ Forbidden B
  proper : ∀ {m}, 0 < m → m < n → ∀ u : Fin m → Fin n, Function.Injective u → Everywhere (B.submatrix u u)

/-- The two cases are disjoint by the parity condition on the rim. -/
def Defect (B S : Mat n) (k : Fin n) := FullWheel B S k ∨
  (Admissible (compMut S B k) (mutate k B) ∧ FullPattern (mutate k B) k)

lemma FullPattern.forbidden (h : FullPattern B k) : Forbidden B := by
  rcases h with ⟨a,b,c,L,g,_⟩|⟨L,g,_⟩
  · exact .inl ⟨_,_,_,L,g⟩
  exact .inr ⟨L,g⟩

/-- Any defect at a base defeats the single-input criterion at that rank. -/
theorem counterexample (b : Base B S) (d : Defect B S k) : ¬ SingleDiagram n := by
  intro all
  have hn : 0 < n := by have := b.rank;omega
  have aff := (all _ b.sk b.conn).mpr ⟨⟨_,b.thin.adm,b.thin.sym,b.thin.psd,b.one⟩,b.free⟩
  rcases d with ⟨d,w,_,_,c,_,_,bad⟩|⟨_,p⟩
  · exact bad ((ma_transport b.sk aff.ma b.thin.adm b.thin.sym k).2.2 _ _ c)
  exact ((affine_iff_everywhere b.sk b.conn hn).mp aff).1.avoid b.sk (mutEquiv_mutateSeq _ [k]) p.forbidden

/-- From any failure, pass to a (possibly smaller) rank with a spanning
witness. No additional vertices are needed. -/
theorem spanning_defect (hn : 0 < n) (bad : ¬SingleDiagram n) :
    ∃ m, m ≤ n ∧ ∃ (Q A : Mat m) (x : Fin m), Base Q A ∧ Defect Q A x := by
  classical
  have h : ∃ r, Fails r := ⟨n,fails_of_single hn bad⟩
  obtain ⟨Q,x,e⟩ := exit_of_minimal (Nat.find_spec h) (fun _ l => Nat.find_min h l)
  obtain ⟨A,t⟩ := e.pass.1
  exact ⟨_,Nat.find_min' h (fails_of_single hn bad),Q,A,x,
    ⟨e.large,e.skew,e.connected,t,e.corank t,e.pass.2,e.proper⟩,e.alternatives t⟩

/-- Exact reduction, also valid with an arbitrary rank limit. -/
theorem reduction (N : ℕ) :
    (∀ r, 0 < r → r ≤ N → SingleDiagram r) ↔
    (∀ r, r ≤ N → ∀ (Q A : Mat r) (x : Fin r), Base Q A → ¬Defect Q A x) := by
  constructor
  · intro yes r le Q A x b h
    exact counterexample b h (yes _ (by have := b.rank;omega) le)
  intro exclude r pos le;by_contra bad
  obtain ⟨m,lt,Q,A,x,b,h⟩ := spanning_defect pos bad
  exact exclude _ (lt.trans le) _ _ x b h
end QuiverMutation.Seven

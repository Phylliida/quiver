import QuiverMutation.Seven.Footprint

/-! # First exit at minimal rank

Allow disconnected quivers and positive definite companions in the
induction invariant. The statements here do not assume that a failure
exists. They locate a local witness if the universal criterion fails. -/
namespace QuiverMutation.Seven
open Patterns FiniteType
open scoped Matrix
variable {n m : ℕ} {B S : Mat n}

/-- A hereditary input condition for all nonempty induced vertex sets. -/
def Pass (B : Mat n) : Prop := (∃ S, Thin B S) ∧ ¬Forbidden B

lemma Pass.restrict (p : Pass B) {u : Fin m → Fin n} (hu : Function.Injective u) (hm : 0 < m) :
    Pass (B.submatrix u u) := by
  obtain ⟨⟨S,t⟩,free⟩ := p
  exact ⟨⟨_,t.submatrix hu hm⟩,fun g => free (g.push hu)⟩

lemma ma_mutate (ma : MutationAcyclic B) (k : Fin n) : MutationAcyclic (mutate k B) := by
  obtain ⟨q,h⟩ := ma; exact ⟨k::q,by simpa using h⟩

/-- The target has a thin companion whenever the initial one is thin
and the transported signing is admissible, with or without singularity. -/
theorem Thin.move (sk : IsSkew B) (t : Thin B S) {k : Fin n}
    (ad : Admissible (compMut S B k) (mutate k B)) : Thin (mutate k B) (compMut S B k) := by
  refine ⟨ad,compMut_symm t.sym k,compMut_psd t.psd _ _,?_⟩
  by_cases pd : PosDef S
  · refine ⟨k,fun x ne q => ?_⟩
    rw [bil_compMut] at q
    have inj : jF S B k *ᵥ x ≠ 0 := fun h => ne (jF_mulVec_eq_zero (by have := sk k k;omega) h)
    exact absurd q (pd _ inj).ne'
  have one := (corank_one_iff t.sym t.psd).mpr ⟨t.regular,pd⟩
  obtain ⟨v,ne,h⟩ := other_support t.sym t.adm.1 t.psd one k
  exact ⟨v,(radAt_compMut_iff sk ne).mpr h⟩

lemma everywhere_of_words (h : ∀ ks : List (Fin n), ∃ S, Thin (mutateSeq ks B) S) : Everywhere B := by
  rintro M ⟨ks,π,q⟩
  obtain ⟨S,t⟩ := h ks
  have g := t.submatrix π.symm.injective (show 0 < n from by obtain ⟨i,_⟩ := t.regular;have := i.isLt;omega)
  change Thin (relabel π.symm (mutateSeq ks B)) _ at g
  rw [q,relabel_symm] at g
  exact ⟨_,g⟩

/-- This characterization works disconnectedly too; it does not require
irreducibility or a choice of common labelling. -/
theorem everywhere_of_ma_thin (sk : IsSkew B) (ma : MutationAcyclic B) (t : Thin B S) : Everywhere B := by
  apply everywhere_of_words; intro ks
  induction ks generalizing B S with
  | nil => exact ⟨S,t⟩
  | cons k ks ih =>
    exact ih (mutate_isSkew sk) (ma_mutate ma k) (t.move sk (ma_transport sk ma t.adm t.sym k))

def Fails (n : ℕ) : Prop := ∃ B : Mat n, IsSkew B ∧ Pass B ∧ Outside B

/-- Every positive rank in which the theorem fails has a failure of the
hereditary version. -/
theorem fails_of_single (hn : 0 < n) (bad : ¬ SingleDiagram n) : Fails n := by
  unfold SingleDiagram at bad;push Not at bad
  obtain ⟨Q,sk,co,h⟩ := bad
  rcases h with h|⟨no,l⟩
  · exact (h.2 (theorem_3_1_forward sk co hn h.1)).elim
  obtain ⟨S,t,np⟩ := l.thin
  refine ⟨Q,sk,⟨⟨S,t⟩,l.2⟩,?_⟩
  intro good
  have a := (affine_iff_everywhere sk co hn).mpr ⟨good,fun f => np
    ((positive_iff_twoFinite sk t.adm t.sym).mpr f)⟩
  exact no a

/-- Bad input at one end of a mutation, with all proper nonempty induced
subquivers already in the good class. -/
structure Exit (B : Mat n) (k : Fin n) : Prop where
  skew : IsSkew B
  pass : Pass B
  out : ¬Pass (mutate k B)
  proper : ∀ {m}, 0 < m → m < n → ∀ u : Fin m → Fin n, Function.Injective u → Everywhere (B.submatrix u u)

theorem exit_of_minimal (fail : Fails n) (lo : ∀ m, m < n → ¬Fails m) :
    ∃ (Q : Mat n) (k : Fin n), Exit Q k := by
  obtain ⟨B,sk,p,bad⟩ := fail
  suffices ∃ (Q : Mat n) (k : Fin n), IsSkew Q ∧ Pass Q ∧ ¬Pass (mutate k Q) by
    obtain ⟨Q,k,s,g,h⟩ := this
    refine ⟨Q,k,s,g,h,?_⟩
    intro m hm lt u hu;by_contra z
    exact lo m lt ⟨_,isSkew_submatrix s u,g.restrict hu hm,z⟩
  by_contra! step
  apply bad;apply everywhere_of_words;intro ks
  suffices Pass (mutateSeq ks B) from this.1
  induction ks using List.reverseRecOn with
  | nil => exact p
  | append_singleton ks k ih =>
    rw [mutateSeq_append];exact step _ k (mutateSeq_isSkew _ sk) ih
end QuiverMutation.Seven

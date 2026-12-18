import QuiverMutation.Seven.Necessity
import QuiverMutation.Seven.ThinMove

/-! # Localization of any first failure

Finite deletions survive arbitrary words missing the deleted coordinate,
so neither mixed cycles nor forbidden patterns can occur on any such
deletion. The transported companion is positive on these same deletions. -/
namespace QuiverMutation.Seven
open FiniteType Patterns
variable {n : ℕ} {B M S : Mat n} {v k : Fin n}

/-- There is no connectivity assumption here. -/
lemma everywhere_of_finite (sk : IsSkew B) (hn : 0 < n) (fin : TwoFinite B) : Everywhere B := by
  intro M eq
  have sm := skew_of_class sk eq
  obtain ⟨ori,S,cp,pd⟩ := (bgz_criterion_twoFinite sm).mp (fin.of_mutEquiv eq)
  refine ⟨S,admissible_of_positive sm ori ⟨cp,pd⟩,cp.1,?_,⟨⟨0,hn⟩,?_⟩⟩
  · intro x;by_cases z : x = 0
    · simp [z,bil]
    · exact (pd _ z).le
  · intro x h q;exact absurd q (pd x h).ne'

def omitVertex (B : Mat n) (v : Fin n) := restrictM B (Finset.univ.erase v)

theorem Thin.deletion_finite (t : Thin B S) (sk : IsSkew B) (r : RadAt S v)
    {ks : List (Fin n)} (avoid : v ∉ ks) : TwoFinite (omitVertex (mutateSeq ks B) v) := by
  unfold omitVertex
  have f := (radAt_iff sk t.adm t.sym t.psd v).mp r
  rw [restrictM_mutateSeq ks (fun i g => Finset.mem_erase.mpr
    ⟨by intro e;subst i;exact avoid g,Finset.mem_univ _⟩)]
  exact f.mutateSeq _

theorem Thin.no_forbidden_deletion (t : Thin B S) (sk : IsSkew B) (r : RadAt S v)
    {ks : List (Fin n)} (avoid : v ∉ ks) : ¬ Forbidden (omitVertex (mutateSeq ks B) v) := by
  have sm : IsSkew (omitVertex (mutateSeq ks B) v) := restrictM_skew (mutateSeq_isSkew _ sk) _
  exact fun g => g.outside sm (everywhere_of_finite sm (by have := v.isLt;omega)
    (t.deletion_finite sk r avoid))

theorem Thin.oriented_away (t : Thin B S) (sk : IsSkew B) (r : RadAt S v)
    {ks : List (Fin n)} (avoid : v ∉ ks) {d} {w : Fin d → Fin n}
    (hw : IsChordlessCycle (mutateSeq ks B) w) (miss : ∀ i, w i ≠ v) :
    IsFwd (mutateSeq ks B) w ∨ IsBwd (mutateSeq ks B) w := by
  have ori := ((bgz_criterion_twoFinite (restrictM_skew (mutateSeq_isSkew _ sk) _)).mp
    (t.deletion_finite sk r avoid)).1
  have p (i j) : omitVertex (mutateSeq ks B) v (w i) (w j) = mutateSeq ks B (w i) (w j) := by
    simp [omitVertex,restrictM,miss]
  have c : IsChordlessCycle (omitVertex (mutateSeq ks B) v) w :=
    ⟨hw.three,hw.inj,fun i => by rw [p];exact hw.adj _,
      fun i j h u a => by rw [p];exact hw.chordless _ _ h u a⟩
  rcases ori d w c with f|b
  · left;intro i; rw [←p];exact f i
  · right;intro i; rw [←p];exact b i

/-- `Critical` means covering *all* old radical coordinates other than
the pivot, not merely meeting the radical support. -/
def Critical (S : Mat n) (k : Fin n) {d} (w : Fin d → Fin n) :=
  ∀ v, v ≠ k → RadAt S v → ∃ i, w i = v

lemma Thin.parity_away (t : Thin B S) (sk : IsSkew B) {d} {w : Fin d → Fin n}
    (hw : IsChordlessCycle (mutate k B) w) (miss : ¬ Critical S k w) :
    Odd (count (compMut S B k) w) ∧ (IsFwd (mutate k B) w ∨ IsBwd (mutate k B) w) := by
  unfold Critical at miss;push Not at miss
  obtain ⟨v,ne,r,away⟩ := miss
  refine ⟨?_,t.oriented_away (ks := [k]) sk r (by simpa using ne) hw away⟩
  by_contra no
  have cp := compMut_quasi sk t.adm t.sym k
  obtain ⟨x,hx,q,s⟩ := blocking_vector' cp.2.1 cp.2.2 cp.1 (mutate_isSkew sk) hw
    (Nat.not_odd_iff_even.mp no)
  have rv := (radAt_compMut_iff sk ne).mpr r
  obtain ⟨i,e⟩ := (s v).mp (rv _ hx (le_antisymm q (compMut_psd t.psd B k x)))
  exact away i e

/-- Exact residual condition for the *given* transported matrix. -/
theorem Thin.admissible_step_iff (t : Thin B S) (sk : IsSkew B) (k : Fin n) :
    Admissible (compMut S B k) (mutate k B) ↔ ∀ d (w : Fin d → Fin n),
      IsChordlessCycle (mutate k B) w → Critical S k w →
      (Odd (count (compMut S B k) w) ↔ (IsFwd (mutate k B) w ∨ IsBwd (mutate k B) w)) := by
  refine ⟨fun a d w h _ => a.2.2 d w h,fun f => ?_⟩
  have cp := compMut_quasi sk t.adm t.sym k
  refine ⟨cp.2.1,cp.2.2,fun d w h => ?_⟩
  by_cases bad : Critical S k w
  · exact f d w h bad
  obtain ⟨o,b⟩ := t.parity_away sk h bad
  exact iff_of_true o b
end QuiverMutation.Seven

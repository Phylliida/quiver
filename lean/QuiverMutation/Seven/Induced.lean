import QuiverMutation.Seven.FiniteMutation

/-! The all-mutants condition is hereditary. In particular, obstructions
can be certified in arbitrary **induced** subquivers of arbitrary mutants.
No connectivity assumption on the subquiver or the parent is required. -/
namespace QuiverMutation.Seven
open AffClass FiniteType
open scoped Matrix
variable {m n : ℕ} {B S : Mat n} {Q : Mat m} {f : Fin m → Fin n}

theorem adm_submatrix (a : Admissible S B) (hf : Function.Injective f) :
    Admissible (S.submatrix f f) (B.submatrix f f) := by
  refine ⟨fun i => a.1 _,fun i j ne => a.2.1 _ _ (hf.ne ne),fun l w h => ?_⟩
  have hc : IsChordlessCycle B (f ∘ w) :=
    ⟨h.three,hf.comp h.inj,h.adj,h.chordless⟩
  exact a.2.2 _ _ hc

theorem Thin.submatrix (t : Thin B S) (hf : Function.Injective f) (hm : 0 < m) :
    Thin (B.submatrix f f) (S.submatrix f f) := by
  refine ⟨adm_submatrix t.adm hf,fun i j => t.sym _ _,fun x => ?_,?_⟩
  · rw [←bil_push]; exact t.psd _
  obtain ⟨r,h⟩ := t.regular
  by_cases hit : ∃ i, f i = r
  · obtain ⟨i,rfl⟩ := hit
    refine ⟨i,fun x hx z => ?_⟩
    rw [←bil_push] at z
    simpa only [push_apply_of_inj hf] using h _ (push_ne_zero hf hx) z
  · push Not at hit
    refine ⟨⟨0,hm⟩,fun x hx z => ?_⟩
    rw [←bil_push] at z
    exact absurd (push_apply_of_notMem x hit) (h _ (push_ne_zero hf hx) z)

theorem Everywhere.of_equiv (h : Everywhere B) {B' : Mat n} (e : MutEquiv B B') :
    Everywhere B' := fun M g => h M (e.trans g)

theorem Everywhere.mutations (h : Everywhere B) (ks : List (Fin n)) :
    Everywhere (mutateSeq ks B) := h.of_equiv ⟨ks,1,rfl⟩

theorem Everywhere.submatrix (h : Everywhere B) (hf : Function.Injective f) (hm : 0 < m) :
    Everywhere (B.submatrix f f) := by
  intro M g
  obtain ⟨B',eq,e,sub⟩ := FeST.fest_lemma_6_4 B ⟨f,hf⟩ M g
  obtain ⟨S,t⟩ := h B' eq
  subst M;exact ⟨_,t.submatrix e.injective hm⟩

/-- Any explicit word witnessing failure yields an obstruction in every
mutation class containing the configuration as a full subquiver. -/
theorem no_induced (h : Everywhere B) (hf : Function.Injective f) (hm : 0 < m)
    (bad : ¬Everywhere Q) : B.submatrix f f ≠ Q := fun e => bad (e ▸ h.submatrix hf hm)

/-- An affine member has only finite-type or affine connected subdiagrams.
This does not assert that every orientation of an affine polygon is acyclic. -/
theorem affine_hereditary (sk : IsSkew B) (co : IsConnected B) (hn : 0 < n)
    (aff : AffineClass B) (hf : Function.Injective f) (hm : 0 < m) (sub : IsConnected (B.submatrix f f)) :
    TwoFinite (B.submatrix f f) ∨ AffineClass (B.submatrix f f) := by
  by_cases fin : TwoFinite (B.submatrix f f)
  · exact .inl fin
  · have h := ((affine_iff_everywhere sk co hn).mp aff).1
    exact .inr ((affine_iff_everywhere (isSkew_submatrix sk f) sub hm).mpr ⟨h.submatrix hf hm,fin⟩)
end QuiverMutation.Seven

import QuiverMutation.Seven.Corank

/-! # Minimal infinite type and radical support

Here 'infinite' refers to cluster type (failure of 2-finiteness), not
infinitely many quivers. This proof works on a single input. No assumption
that its mutation class is affine is needed. -/
namespace QuiverMutation.Seven
open FiniteType
open scoped Matrix
variable {n : ℕ} {B S : Mat n}

/-- Every proper full subquiver is 2-finite, but the quiver is not. -/
def MinimalInfinite (B : Mat n) : Prop :=
  ¬ TwoFinite B ∧ ∀ I : Finset (Fin n), I ≠ Finset.univ → TwoFinite (restrictM B I)

def Sincere (x : Vec n) := ∀ i, x i ≠ 0

def support (x : Vec n) : Finset (Fin n) := Finset.univ.filter fun i => x i ≠ 0

lemma supported_iff {I : Finset (Fin n)} {x : Vec n} : Supported I x ↔ support x ⊆ I := by
  constructor
  · intro h i hx; by_contra no; exact (Finset.mem_filter.mp hx).2 (h i no)
  · intro h i hi; by_contra ne; exact hi (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))

lemma Thin.exists_null (t : Thin B S) (sing : ¬ PosDef S) :
    ∃ x : Vec n, x ≠ 0 ∧ bil S x x = 0 := AffClass.exists_isotropic t.psd sing

/-- The support of any nonzero radical vector is the **least**, not
just a minimal, non-2-finite induced subquiver. -/
theorem Thin.infinite_iff (t : Thin B S) (sk : IsSkew B) {x : Vec n}
    (ne : x ≠ 0) (q : bil S x x = 0) (I : Finset (Fin n)) :
    ¬ TwoFinite (restrictM B I) ↔ support x ⊆ I := by
  obtain ⟨v,r⟩ := t.regular
  rw [finite_restriction_iff sk t.adm t.sym]
  constructor
  · intro neg
    push Not at neg
    obtain ⟨y,ny,sy,z⟩ := neg
    have hy := le_antisymm z (t.psd y)
    apply supported_iff.mp
    intro i out
    by_contra n
    exact r.supp t.sym t.psd ny hy q n (sy i out)
  · intro sub h; exact (h x ne (supported_iff.mpr sub)).ne' q

/-- The least non-2-finite restriction is intrinsic to the quiver. -/
theorem Thin.deletion_support (t : Thin B S) (sk : IsSkew B) {x : Vec n}
    (ne : x ≠ 0) (q : bil S x x = 0) (i : Fin n) :
    TwoFinite (restrictM B (Finset.univ.erase i)) ↔ x i ≠ 0 := by
  obtain ⟨v,r⟩ := t.regular
  rw [←radAt_iff sk t.adm t.sym t.psd]
  exact ⟨fun h => h _ ne q,fun hi => r.transfer t.sym t.psd q hi⟩

lemma ker_of_isotropic (sy : ∀ i j, S i j = S j i) (ps : IsPSD S) {x : Vec n}
    (q : bil S x x = 0) : S *ᵥ x = 0 := by
  funext i
  have h := isotropic_bil_zero sy ps q (simple i)
  rw [bil_symm_of sy] at h
  simpa [bil,simple] using h

/-- Characterization under the sole additional assumption that this
quiver has an admissible PSD companion. Corank one is a conclusion. -/
theorem minimal_iff (sk : IsSkew B) (hn : 0 < n) (adm : Admissible S B)
    (sy : ∀ i j, S i j = S j i) (ps : IsPSD S) :
    MinimalInfinite B ↔ corank S = 1 ∧ ∃ x : Vec n, S *ᵥ x = 0 ∧ Sincere x := by
  constructor
  · rintro ⟨inf,del⟩
    have nd : ¬ PosDef S := fun pd => inf ((positive_iff_twoFinite sk adm sy).mp pd)
    have ra (v : Fin n) : RadAt S v := (radAt_iff sk adm sy ps v).mpr
      (del _ (fun eq => Finset.notMem_erase v _ (eq.symm ▸ Finset.mem_univ v)))
    obtain ⟨x,nz,q⟩ := AffClass.exists_isotropic ps nd
    exact ⟨(corank_one_iff sy ps).mpr ⟨⟨⟨0,hn⟩,ra _⟩,nd⟩,
      x,ker_of_isotropic sy ps q,fun i => ra i x nz q⟩
  · rintro ⟨rank,x,hx,sinc⟩
    obtain ⟨reg,sing⟩ := (corank_one_iff sy ps).mp rank
    have t : Thin B S := ⟨adm,sy,ps,reg⟩
    have ne : x ≠ 0 := fun e => sinc ⟨0,hn⟩ (congrFun e _)
    refine ⟨fun h => sing ((positive_iff_twoFinite sk adm sy).mpr h),fun I proper => ?_⟩
    by_contra inf
    have sub := (t.infinite_iff sk ne (by simp [bil,hx]) I).mp inf
    exact proper (Finset.eq_univ_of_forall fun i => sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,sinc i⟩))

/-- The sufficient direction of Seven's 3.4, without a rank cutoff. -/
theorem minimal_of_sincere (sk : IsSkew B) (hn : 0 < n) (adm : Admissible S B)
    (sy : ∀ i j, S i j = S j i) (ps : IsPSD S) (one : corank S = 1)
    {x : Vec n} (hx : S *ᵥ x = 0) (hs : Sincere x) : MinimalInfinite B :=
  (minimal_iff sk hn adm sy ps).mpr ⟨one,x,hx,hs⟩

/-- The equivalence in particular holds throughout all affine classes. -/
theorem minimal_in_affine (sk : IsSkew B) (co : IsConnected B) (hn : 0 < n)
    (aff : AffineClass B) : MinimalInfinite B ↔ ∃ S, Thin B S ∧ corank S = 1 ∧
      ∃ x : Vec n, S *ᵥ x = 0 ∧ Sincere x := by
  constructor
  · intro mi
    obtain ⟨S,t,_⟩ := (affine_iff_thin_singular sk co hn).mp aff B ⟨[],1,rfl⟩
    exact ⟨S,t,(minimal_iff sk hn t.adm t.sym t.psd).mp mi⟩
  · rintro ⟨S,t,h⟩;exact (minimal_iff sk hn t.adm t.sym t.psd).mpr h
end QuiverMutation.Seven

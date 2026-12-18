import QuiverMutation.Seven.FiniteMutation
import QuiverMutation.Seven.Minimal
import QuiverMutation.Seven.Directed

/-! The generalized Cartan description of affine classes, and minimal
infinite type for acyclic quivers. We work with skew exchange matrices,
so a generalized Cartan companion has no free entries. -/
namespace QuiverMutation.Seven
open AffClass FiniteType
open scoped Matrix
variable {n : ℕ} {B Q S : Mat n}

lemma gcm_eq_cartan (a : Admissible S B) (off : ∀ i j, i ≠ j → S i j ≤ 0) : S = cartan B := by
  funext i j
  by_cases e : i = j
  · subst j;simp [a.1,cartan]
  rw [cartan,if_neg e,←a.2.1 i j e,abs_of_nonpos (off i j e),neg_neg]

lemma nonpd_of_corank (sy : ∀ i j, S i j = S j i) (ps : IsPSD S) (hr : corank S = 1) :
    ¬PosDef S := ((corank_one_iff sy ps).mp hr).2

lemma affine_cartan (sk : IsSkew B) (co : IsConnected B) (aff : IsAffOrient B) :
    IsPSD (cartan B) ∧ corank (cartan B) = 1 ∧ ∃ x : Vec n, cartan B *ᵥ x = 0 ∧ Sincere x := by
  obtain ⟨ps,np⟩ := (psd_not_posDef_iff sk co).mpr aff
  obtain ⟨x,hx,q⟩ := exists_isotropic ps np
  have hr (i) := isotropic_full_support sk co ps hx q i
  obtain ⟨v,hv⟩ : ∃ v, x v ≠ 0 := by by_contra! h; exact hx (funext h)
  exact ⟨ps,(corank_one_iff (cartan_symm sk) ps).mpr
    ⟨⟨v,fun _ ne z => isotropic_full_support sk co ps ne z v⟩,np⟩,
    x,ker_of_isotropic (cartan_symm sk) ps q,hr⟩

/-- The equivalence of conditions in Seven 3.2 in the skew-symmetric case.
Does not assert conjugacy or uniqueness of the diagram. -/
theorem theorem_3_2_iff (sk : IsSkew B) (co : IsConnected B) :
    AffineClass B ↔ ∃ M : Mat n, MutEquiv B M ∧ ∃ S, Admissible S M ∧
      (∀ i j, i ≠ j → S i j ≤ 0) ∧ (∀ i j, S i j = S j i) ∧ IsPSD S ∧ corank S = 1 := by
  constructor
  · rintro ⟨M,sm,up,aff,h⟩
    obtain ⟨ps,hr,_⟩ := affine_cartan sm (conn_of_class co h) aff
    exact ⟨M,h,cartan M,adm_cartan sm up,(gcm sm).off,cartan_symm sm,ps,hr⟩
  · rintro ⟨M,h,S,adm,off,sy,ps,hr⟩
    obtain rfl := (gcm_eq_cartan adm off).symm
    have sm := skew_of_class sk h
    obtain ⟨π,up⟩ := (cartan_admissible_iff sm).mp adm
    have aff := (psd_not_posDef_iff sm (conn_of_class co h)).mp ⟨ps,nonpd_of_corank sy ps hr⟩
    have aff' : IsAffOrient (relabel π M) := by
      apply IsAffOrient.of_relabel π.symm;rw [relabel_symm];exact aff
    exact ⟨_,isSkew_relabel sm π,up,aff',h.trans (show MutEquiv (relabel π M) M from ⟨[],π,rfl⟩).symm⟩

lemma MinimalInfinite.simple (mi : MinimalInfinite B) (hn : 3 ≤ n) (i j : Fin n) : |B i j| ≤ 1 := by
  have ne : ({i,j} : Finset (Fin n)) ≠ Finset.univ := by
    intro e
    have h := Finset.card_insert_le i ({j} : Finset (Fin n))
    rw [e,Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at h; omega
  simpa [restrictM] using (mi.2 _ ne).abs_le i j

lemma MinimalInfinite.boundary (mi : MinimalInfinite B) (sk : IsSkew B) (ac : IsAcyclic B) :
    Boundary B := by
  intro m lt f hf x ne
  let I := Finset.univ.image f
  have ni : I ≠ Finset.univ := by
    intro eq
    have e := congrArg Finset.card eq
    simp only [I,Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin] at e
    omega
  rw [←cartan_submatrix hf,←bil_push]
  apply (finite_restriction_iff sk ((cartan_admissible_iff sk).mpr ac) (cartan_symm sk) I).mp
    (mi.2 I ni) _ (push_ne_zero hf ne)
  exact fun a out => push_apply_of_notMem x fun i e => out (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)

/-- For acyclic quivers the minimal infinite examples are exactly affine
orientations. Here and in 3.5 rank two would permit arbitrary parallel arrows. -/
theorem minimal_acyclic_iff (sk : IsSkew B) (ac : IsAcyclic B) (co : IsConnected B) (hn : 3 ≤ n) :
    MinimalInfinite B ↔ IsAffOrient B := by
  have a := (cartan_admissible_iff sk).mpr ac
  constructor
  · intro mi
    have ps := Boundary.psd (mi.boundary sk ac) sk co (fun i j => (mi.simple hn i j).trans (by decide))
    exact (psd_not_posDef_iff sk co).mp ⟨ps,fun h => mi.1 ((positive_iff_twoFinite sk a (cartan_symm sk)).mp h)⟩
  · intro aff
    obtain ⟨ps,one,x,hx,hs⟩ := affine_cartan sk co aff
    exact minimal_of_sincere sk (by omega) a (cartan_symm sk) ps one hx hs
end QuiverMutation.Seven

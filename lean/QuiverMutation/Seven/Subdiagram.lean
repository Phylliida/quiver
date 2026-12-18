import QuiverMutation.Seven.Boundary

/-! # Every non-Dynkin Cartan graph of multiplicities at most two contains
an induced affine subdiagram. This is a statement about absolute values,
not about mutation classes. -/
namespace QuiverMutation.Seven
open AffClass FiniteType
variable {n : ℕ} {B : Mat n}

lemma Boundary.sparse {B : Mat (n+2)} (b : Boundary B) (sk : IsSkew B)
    (co : IsConnected B) (hn : 3 ≤ n+2) (sparse : (∑ i, ∑ j, |B i j|) < 2 * ((n:ℤ)+1+1)) :
    IsPSD (cartan B) := by
  obtain ⟨π,hπ⟩ := exists_relabel_connected_restrict sk co (by omega)
  let M := relabel π B
  have sm : IsSkew M := isSkew_relabel sk π
  have cm : IsConnected M := isConnected_relabel co π
  have bm : Boundary M := b.perm π
  have pd : PosDef (cartan (dropLast M)) := bm (Nat.lt_succ_self _) _ (Fin.castSucc_injective _)
  obtain ⟨X,vx,σ,e⟩ := isDynOrient_of_posDef n _ (isSkew_submatrix sm _) hπ pd
  apply (psd_relabel_iff π).mp
  change IsPSD (cartan M)
  rcases last_cases sm cm hπ with ⟨i,hi⟩|le|⟨u,hu,other⟩
  · have ne := (Fin.castSucc_ne_last i).symm
    have a := bm (m := 2) (by omega) _ (inj_pair ne)
    have bound := abs_le_one_of_posDef (cartan_symm (isSkew_submatrix sm _))
      (fun i => by simp [cartan]) a 0 1 (by decide)
    simp [cartan] at bound
    exact absurd hi (by omega)
  · have eq : ∑ i, ∑ j, |M i j| = ∑ i, ∑ j, |B i j| := by
      exact sum_abs_relabel π B
    rw [eq] at le; exact (sparse.not_ge le).elim
  have leaf := leaf_abs sm e hu other
  rcases leaf_dich_aff X _ vx (σ.symm u) with ⟨Y,hy,ρ,hρ⟩|⟨Y,m,hy,f,hf,abs⟩
  · have dyn : Gabriel.IsDynOrient M := ⟨Y,hy,ρ.trans (Gabriel.extLast σ),fun i j => by
      rw [Equiv.trans_apply,Equiv.trans_apply,leaf]; exact hρ i j⟩
    intro x;by_cases z : x = 0
    · simp [z,bil]
    exact (posDef_of_isDynOrient dyn x z).le
  · let g := Gabriel.extLast σ ∘ f
    have inj : Function.Injective g := (Gabriel.extLast σ).injective.comp hf
    have ag (i j) : |M (g i) (g j)| = |Y.quiver m i j| := by
      dsimp [g];rw [leaf];exact (abs _ _).symm
    have le : m ≤ n+2 := by simpa using Fintype.card_le_of_injective g inj
    rcases le.lt_or_eq with lt|eq
    · have aff : IsAffOrient (M.submatrix g g) := ⟨Y,hy,1,ag⟩
      exact absurd (bm lt g inj) (not_posDef_of_isAffOrient aff)
    · subst m
      let σ' : Equiv.Perm (Fin (n+2)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj)
      exact psd_of_isAffOrient ⟨Y,hy,σ',ag⟩

/-- The boundary case cannot be indefinite. The multiplicity assumption is
needed in rank two only; larger ranks can use the two-point submatrices. -/
theorem Boundary.psd (b : Boundary B) (sk : IsSkew B) (co : IsConnected B)
    (bound : ∀ i j, |B i j| ≤ 2) : IsPSD (cartan B) := by
  match n with
  | 0 => intro x; simp [bil,dotProduct]
  | 1 => exact psd_of_rows sk (by intro i;fin_cases i;simp [Matrix.mulVec,dotProduct,cartan])
  | 2 => exact psd_two B sk bound
  | k+3 =>
    by_cases h : 2 * (↑(k+3 : ℕ) : ℤ) ≤ ∑ i, ∑ j, |B i j|
    · exact b.dense sk (by omega) h
    · apply b.sparse sk co (by omega); exact lt_of_not_ge (by intro e; apply h; push_cast; convert e using 1)

lemma connected_of_minimal (sk : IsSkew B) (bad : ¬ PosDef (cartan B)) (b : Boundary B) :
    IsConnected B := by
  by_contra h
  obtain ⟨k,m,eq,pk,pm,π,sep⟩ := disconnected_split h
  subst n
  apply bad;apply (posDef_relabel_iff π).mp
  have bd : Boundary (relabel π B) := b.perm π
  have X := bd (m := k) (by omega) (Fin.castAdd m) (Fin.castAdd_injective k m)
  have Y := bd (m := m) (by omega) (Fin.natAdd k) (Fin.natAdd_injective m k)
  rw [eq_glue_of_split (isSkew_relabel sk π) sep,cartan_glue']
  exact posDef_glue X Y

theorem affine_subdiagram (sk : IsSkew B) (bound : ∀ i j, |B i j| ≤ 2) (bad : ¬ PosDef (cartan B)) :
    ∃ m, 0 < m ∧ ∃ f : Fin m → Fin n, Function.Injective f ∧
      IsConnected (B.submatrix f f) ∧ IsAffOrient (B.submatrix f f) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases b : Boundary B
    · have hn : 0 < n := by
        by_contra! e; obtain rfl : n = 0 := by omega
        exact bad (fun x hx => (hx (funext fun i => i.elim0)).elim)
      have co := connected_of_minimal sk bad b
      exact ⟨n,hn,id,Function.injective_id,co,(psd_not_posDef_iff sk co).mp ⟨b.psd sk co bound,bad⟩⟩
    · unfold Boundary at b; push Not at b
      obtain ⟨m,lt,f,hf,nb⟩ := b
      obtain ⟨l,hl,g,hg,c,a⟩ := ih m lt (isSkew_submatrix sk f) (fun i j => bound _ _) nb
      exact ⟨l,hl,f ∘ g,hf.comp hg,c,a⟩
end QuiverMutation.Seven

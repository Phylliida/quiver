import QuiverMutation.Seven.Round
import QuiverMutation.FeST.Less3

/-! An affine quiver with a nonzero one-sided attachment has an infinite
mutation class. Apply this to attachments made one-sided by an ambient
source prefix. -/
namespace QuiverMutation.Seven
open AffClass FeST Matrix
variable {n m : ℕ} {B : Mat n} {A : Mat m} {v : Fin n} {f : Fin m → Fin n}

/-- A word on a finite mutation class has a positive power fixing the input. -/
lemma returns (fin : MutFinite B) (ks : List (Fin n)) :
    ∃ t : ℕ, 0 < t ∧ (mutateSeq ks)^[t] B = B := by
  let O := {M : Mat n | ∃ ls, M = mutateSeq ls B}
  have hf : O.Finite := fin
  letI := hf.fintype
  have mem : ∀ t, (mutateSeq ks)^[t] B ∈ O := by
    intro t; induction t with
    | zero => exact ⟨[],rfl⟩
    | succ i ih =>
      obtain ⟨w,e⟩ := ih
      exact ⟨w ++ ks,by rw [Function.iterate_succ_apply',e,mutateSeq_append]⟩
  let g (t : ℕ) : O := ⟨_,mem t⟩
  have ni : ¬Function.Injective g := fun h => not_finite_iff_infinite.mpr
    (inferInstance : Infinite ℕ) (Finite.of_injective g h)
  have inj : Function.Injective (mutateSeq ks) := by
    intro C D e;simpa only [mutateSeq_reverse] using congrArg (mutateSeq ks.reverse) e
  have go (i j) (lt : i < j) (e : g i = g j) : ∃ t : ℕ, 0 < t ∧ (mutateSeq ks)^[t] B = B := by
    refine ⟨j-i,by omega,inj.iterate i ?_⟩
    rw [←Function.iterate_add_apply,Nat.add_sub_of_le lt.le]
    exact congrArg Subtype.val e.symm
  obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp ni
  rcases lt_or_gt_of_ne ne with l|l
  · exact go i j l e
  · exact go j i l e.symm

/-- Every outside row is orthogonal to the null root of an acyclic affine
full subquiver of a mutation-finite quiver. -/
theorem outside_orthogonal (fin : MutFinite B) (sk : IsSkew A) (up : UpperLabelled A)
    (hf : Function.Injective f) (eq : B.submatrix f f = A) (out : ∀ i, v ≠ f i)
    {δ} (line : NullLine (companion A) δ) : δ ⬝ᵥ (fun i => B v (f i)) = 0 := by
  let ks := (srcRound m).map f
  obtain ⟨t,ht,et⟩ := returns fin ks
  let Y (j : ℕ) := (mutateSeq ks)^[j] B
  have same (j : ℕ) : (Y j).submatrix f f = A := by
    induction j with
    | zero => exact eq
    | succ i ih =>
      rw [show Y (i+1) = mutateSeq ks (Y i) from Function.iterate_succ_apply' _ _ _]
      exact round_sub sk up hf ih
  let x (j : ℕ) : Vec m := fun i => Y j v (f i)
  apply periodic_orthogonal line x ht
  · intro j _
    rw [show x (j+1) = fun i => mutateSeq ks (Y j) v (f i) by
      unfold x Y;rw [Function.iterate_succ_apply']]
    exact source_sweep sk up hf (same j) out
  · unfold x Y;rw [et];rfl

/-- Extend an affine diagram by a vertex connected by at least one arrow,
all contacts pointing away from that vertex. The rest is unrestricted. -/
theorem extension_infinite (sk : IsSkew A) (up : UpperLabelled A)
    (conn : QuiverMutation.IsConnected A) (aff : IsAffOrient A)
    (hf : Function.Injective f) (eq : B.submatrix f f = A) (out : ∀ i, v ≠ f i)
    (nn : ∀ i, 0 ≤ B v (f i)) (link : ∃ i, B v (f i) ≠ 0) : ¬ MutFinite B := by
  intro fin
  obtain ⟨δ,line⟩ := nullLine_affine sk up conn aff
  obtain ⟨i,hi⟩ := link
  apply (ne_of_gt _ : δ ⬝ᵥ (fun j => B v (f j)) ≠ 0) (outside_orthogonal fin sk up hf eq out line)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (line.pos j).le (nn j))
    ⟨i,Finset.mem_univ _,mul_pos (line.pos i) (lt_of_le_of_ne (nn i) (Ne.symm hi))⟩

lemma restrict_order (sk : IsSkew B) (ac : IsAcyclic B) (f : Fin m → Fin n) :
    ∃ σ : Equiv.Perm (Fin m), UpperLabelled (B.submatrix (f ∘ σ) (f ∘ σ)) := by
  obtain ⟨r,rank⟩ := exists_rank sk ac
  refine ⟨Tuple.sort (r ∘ f),?_⟩
  intro i j lt
  by_contra! neg
  have l := (Tuple.monotone_sort (r ∘ f)) lt.le
  exact (not_lt_of_ge l) (rank _ _ (by rw [sk];exact neg_pos.mpr neg))

lemma prefix_acyclic (sk : IsSkew B) (up : UpperLabelled B) (v : Fin n) :
    IsAcyclic (mutateSeq (srcPrefix n v.val) B) ∧
    ∀ i, 0 ≤ mutateSeq (srcPrefix n v.val) B v i := by
  rw [flip_prefix sk up _ v.isLt.le]
  refine ⟨?_,flip_row_nonneg sk up v.isLt⟩
  let F (i : Fin n) := decide (i < v)
  have pc : PredClosed B F := by
    intro i j pos
    simp only [F,decide_eq_true_eq]
    intro l
    by_contra! e
    have h := up j i (lt_of_lt_of_le l e)
    rw [sk] at pos;omega
  have eq : (fun i j => flipSign v.val i * flipSign v.val j * B i j) = cutFlip F B := by
    funext i j
    simp only [cutFlip,F,flipSign,Fin.lt_def]
    by_cases a : i.val < v.val <;> by_cases b : j.val < v.val <;> simp [a,b]
  rw [eq]; exact isAcyclic_cutFlip sk pc up.isAcyclic

/-- A connected acyclic mutation-finite quiver has no proper connected
induced affine subdiagram. No classification of mutation-finite quivers. -/
theorem no_affine_sub (sk : IsSkew B) (up : UpperLabelled B) (conn : QuiverMutation.IsConnected B)
    (fin : MutFinite B) (hm : 0 < m) (lt : m < n) (hf : Function.Injective f)
    (co : QuiverMutation.IsConnected (B.submatrix f f)) (aff : IsAffOrient (B.submatrix f f)) : False := by
  obtain ⟨w,hw⟩ : ∃ w, ¬ ∃ i, f i = w := by
    by_contra! h
    have := Fintype.card_le_of_surjective f h
    simp at this;omega
  obtain ⟨_,v,⟨i,rfl⟩,hv,hlink⟩ := exists_cross_edge conn (fun a => ∃ j, f j = a)
    (show ∃ j, f j = f ⟨0,hm⟩ from ⟨_,rfl⟩) hw
  let M := mutateSeq (srcPrefix n v.val) B
  have sm : IsSkew M := mutateSeq_isSkew _ sk
  have fm : MutFinite M := MutFinite.of_gmutateSeq_eq (srcPrefix n v.val).reverse 1
    (show mutateSeq (srcPrefix n v.val).reverse M = B from mutateSeq_reverse _ _) fin
  obtain ⟨ac,nn⟩ := prefix_acyclic sk up v
  obtain ⟨σ,ord⟩ := restrict_order sm ac f
  have mag (a b) : |M a b| = |B a b| := by
    unfold M;rw [flip_prefix sk up _ v.isLt.le]
    dsimp only [flipSign];split_ifs <;> simp
  have cM : QuiverMutation.IsConnected (M.submatrix f f) := by
    intro a b
    have r := co a b
    induction r with
    | refl => exact .refl
    | tail _ h ih =>
      refine .tail ih ?_
      intro e
      exact h (abs_eq_zero.mp (by rw [submatrix_apply,←mag,show M _ _ = 0 from e,abs_zero]))
  have affM : IsAffOrient (M.submatrix (f ∘ σ) (f ∘ σ)) := by
    obtain ⟨Y,hy,τ,hτ⟩ := aff
    refine ⟨Y,hy,τ.trans σ.symm,fun i j => ?_⟩
    simp only [Matrix.submatrix_apply,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply,mag]
    exact hτ i j
  have co' := isConnected_relabel cM σ
  apply extension_infinite (FiniteType.isSkew_submatrix sm _) ord co' affM
    (hf.comp σ.injective) (B := M) rfl (v := v)
    (fun j e => hv ⟨_,e.symm⟩) (fun j => nn _) _ fm
  refine ⟨σ.symm i,?_⟩
  simp only [Function.comp_apply,Equiv.apply_symm_apply]
  intro z
  apply hlink
  have := mag v (f i)
  rw [z,abs_zero,sk,abs_neg] at this;exact abs_eq_zero.mp this.symm
end QuiverMutation.Seven

import QuiverMutation.Plane.Cuts

/-! Coordinates in a wall section are Euler pairings against the corresponding
projective translates. This also controls the size of *all* completions from
one strict cut by a single application of the mesh relation. -/
namespace QuiverMutation.Plane
open Matrix ST
variable {n : ℕ} {Q U : Mat n} {φ : Fin n → ℝ} {sd : SpectralData Q}
    {k : Fin n → ℤ} {W : ℤ × Fin n → Prop} {w : Mat n}

lemma frame_dual (hw : SecFrame Q k w) (v : Vec n) (i : Fin n) :
    Row Q k (w *ᵥ v) i = v i := by
  unfold Row; rw [mulVec_eq_sum_simple w,bil_sum_r]
  simp only [bil_smul_r,hw.2.1,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]

lemma sorted_action (w : Mat n) (τ : Equiv.Perm (Fin n)) (v : Vec n) :
    ST.colMat (fun a => w *ᵥ simple (τ a)) *ᵥ (v ∘ τ) = w *ᵥ v := by
  ext i
  simp only [ST.colMat,mulVec,dotProduct,of_apply,Function.comp_apply]
  rw [←Equiv.sum_comp τ (fun j => w i j * v j)]
  simp [simple,Pi.single_apply]

structure Slice (A : Axis U φ Q sd) (k : Fin n → ℤ) (w : Mat n) where
  chart : Chart U φ
  τ : Equiv.Perm (Fin n)
  rel : chart.Q = relabel τ (secQ Q k)
  glue : ST.colMat (fun a => w *ᵥ simple (τ a)) * chart.L = A.L
  root : ∀ v, IsRealRoot (cartan chart.Q) (chart.L *ᵥ v) → IsRealRoot (cartan Q) (A.L *ᵥ v)
  pos : ∀ v, A.L *ᵥ v ∈ WPos Q w → Nonneg (chart.L *ᵥ v)
  coord : ∀ j i, chart.L i j = Row Q k (A.L *ᵥ simple j) (τ i)

lemma make_slice (hq : Base Q) (A : Axis U φ Q sd) (cut : Cut sd A.u W k) (hw : SecFrame Q k w) :
    Nonempty (Slice A k w) := by
  let τ := Tuple.sort (secKey k)
  let P := ST.colMat fun i => w *ᵥ simple (τ i)
  let B := relabel τ (secQ Q k)
  have hk := cut_section hq cut
  obtain ⟨⟨hw',ht,ho,_⟩,er⟩ := SecFrame.sliceChamber hq.sk hq.up hk hw
  have es : IsSkew B := by unfold B;rw [←er];exact quiverOfGram_isSkew _
  have eu : UpperLabelled B := by unfold B;rw [←er];exact quiverOfGram_upper ho
  have pe : companion B = Pᵀ * companion Q * P := by
    unfold B; rw [←er];exact companion_quiverOfGram ht
  have pd := det_isUnit_of_gram (companion_isUnitri Q) (companion_isUnitri B) pe.symm
  let M := P⁻¹ * A.L
  have pm : P * M = A.L := by rw [show M = P⁻¹ * A.L from rfl,←Matrix.mul_assoc,mul_nonsing_inv _ pd,one_mul]
  have mg : Mᵀ * companion B * M = U := by
    calc _ = (P * M)ᵀ * companion Q * (P * M) := by rw [pe,transpose_mul P M];simp only [Matrix.mul_assoc]
         _ = U := by rw [pm,A.gram]
  have md : IsUnit M.det := by
    rw [show M = P⁻¹ * A.L from rfl,det_mul];exact (IsUnit.of_mul_eq_one _ (by
      rw [←det_mul,nonsing_inv_mul _ pd,det_one])).mul A.unit
  obtain ⟨N,hn,hnw,hwn⟩ := hw'.exists_inv (isCartanLike_cartan hq.sk)
  have tr (v : Vec n) : M *ᵥ v = (N *ᵥ (A.L *ᵥ v)) ∘ τ := by
    have e : P *ᵥ (M *ᵥ v) = P *ᵥ ((N *ᵥ (A.L *ᵥ v)) ∘ τ) := by
      rw [mulVec_mulVec,pm,show P = _ from rfl,sorted_action,mulVec_mulVec,hwn,one_mulVec]
    have u := congrArg (P⁻¹ *ᵥ ·) e
    dsimp only at u;rw [mulVec_mulVec,nonsing_inv_mul _ pd,one_mulVec,mulVec_mulVec (M := P⁻¹),nonsing_inv_mul _ pd,one_mulVec] at u;exact u
  have cr : cartan B = (cartan Q).submatrix τ τ := AdjDescent.cartan_relabel_secQ _ _ _
  have input (i) : IsRealRoot (cartan B) (M *ᵥ simple i) := by
    rw [tr,cr];exact Dyadic.isRealRoot_submatrix τ (hn.isRealRoot (A.roots i))
  let ψ := fun i => A.scale * ev (phiU sd A.u) (P *ᵥ simple i)
  have nn (i) : 0 ≤ ψ i := by
    apply mul_nonneg A.positive.le
    rw [show P = ST.colMat _ from rfl,ST.colMat_mulVec_simple]
    apply cut_pos hq A.hu cut hw
    exact ⟨simple _,⟨.simple _,fun j => by simp [simple,Pi.single_apply];split <;> norm_num⟩,rfl⟩
  have et (v) : ev φ v = ev ψ (M *ᵥ v) := by
    rw [A.row,←pm,←mulVec_mulVec,mulVec_eq_sum_simple P,ev_sum_smul,ev_eq_sum_simple ψ,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by unfold ψ;ring
  refine ⟨⟨⟨B,es,eu,M,md,mg,input,ψ,nn,et⟩,τ,rfl,pm,?_,?_,?_⟩⟩
  · intro v h
    change IsRealRoot (cartan B) (M *ᵥ v) at h
    rw [cr,tr] at h
    have hr := Dyadic.isRealRoot_submatrix τ.symm h
    simp only [submatrix_submatrix,Equiv.self_comp_symm,submatrix_id_id,Function.comp_assoc,
      Function.comp_id] at hr
    have t := hw'.isRealRoot hr
    rw [mulVec_mulVec,hwn,one_mulVec] at t;exact t
  · rintro v ⟨u,hu,e⟩
    change Nonneg (M *ᵥ v)
    rw [tr,e,mulVec_mulVec,hnw,one_mulVec];exact fun i => hu.2 _
  · intro j i
    change M i j = _
    have e : M i j = (M *ᵥ simple j) i := by rw [←col_eq_mulVec_simple]
    rw [e,tr,Function.comp_apply,←frame_dual hw (N *ᵥ (A.L *ᵥ simple j)) (τ i),
      mulVec_mulVec,hwn,one_mulVec]

end QuiverMutation.Plane

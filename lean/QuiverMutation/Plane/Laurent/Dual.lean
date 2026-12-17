import QuiverMutation.Plane.Laurent.Data

/-! At a transported order both Euler-dual lists consist of real roots.
This is true without sign coherence of the ordered input columns. -/
namespace QuiverMutation.Plane.Laurent
open Matrix
variable {n : ℕ} {Q U L R : Mat n}

lemma dual_root (sk : IsSkew Q) (up : UpperLabelled Q) (ht : IsUnitri U)
    (tr : IsTransport Q U L) (hr : R * U = 1) (j : Fin n) :
    IsRealRoot (cartan Q) (L *ᵥ (Rᵀ *ᵥ simple j)) := by
  let V := fun i => L *ᵥ simple i
  have gram (i l) : bil (companion Q) (V i) (V l) = U i l := by
    unfold V;rw [bil_mulVec_mulVec,tr.1];simp [bil,simple,mulVec,dotProduct,Pi.single_apply]
  let w := reflSeq (cartan Q) V j n
  have hw : IsRealRoot (cartan Q) w := reflSeq_isRealRoot (isCartanLike_cartan sk) tr.2.1 j n
  have eq (i) : bil (companion Q) w (V i) = if j = i then 1 else 0 := by
    unfold w;rw [cartan_eq_companion_add sk up]
    exact bil_reflSeq _ _ (fun i => by rw [gram,ht.diag])
      (fun i l e => by rw [gram,ht.lower _ _ e]) _ _
  have e (i) : bil (companion Q) (L *ᵥ (Rᵀ *ᵥ simple j)) (V i) = if j = i then 1 else 0 := by
    unfold V; rw [bil_mulVec_mulVec,tr.1,bil,dotProduct_mulVec,←mulVec_transpose,
      mulVec_mulVec,←transpose_mul,hr,transpose_one,one_mulVec]
    simp [simple,dotProduct,Pi.single_apply,eq_comm]
  let P := companion Q * L
  have det : IsUnit P.det := by
    rw [show P = _ from rfl,det_mul,ST.det_of_isUnitri (companion_isUnitri Q),one_mul]
    exact det_isUnit_of_gram (companion_isUnitri Q) ht tr.1
  have val (v : Vec n) (i) : bil (companion Q) v (V i) = (Pᵀ *ᵥ v) i := by
    unfold V P; rw [bil,mulVec_mulVec,dotProduct_mulVec,mulVec_transpose]
    simp [simple,Pi.single_apply,dotProduct]
  have key : Pᵀ *ᵥ (L *ᵥ (Rᵀ *ᵥ simple j)) = Pᵀ *ᵥ w := by
    funext i;rw [←val,←val,e,eq]
  have h := congrArg ((P⁻¹)ᵀ *ᵥ ·) key
  dsimp only at h; rw [mulVec_mulVec,←transpose_mul,mul_nonsing_inv _ det,transpose_one,one_mulVec, mulVec_mulVec (M := P⁻¹ᵀ),←transpose_mul,mul_nonsing_inv _ det,transpose_one,one_mulVec] at h
  rw [h];exact hw

lemma other_root (sk : IsSkew Q) (up : UpperLabelled Q) (ht : IsUnitri U)
    (tr : IsTransport Q U L) (hr : R * U = 1) (j : Fin n) :
    IsRealRoot (cartan Q) (L *ᵥ (R *ᵥ simple j)) := by
  have h := ((isW_reflProd (cartan Q)).isRealRoot (dual_root sk up ht tr hr j)).neg (isCartanLike_cartan sk)
  change IsRealRoot _ (-(coxeter Q *ᵥ _)) at h
  have id : Dyadic.phiU U = -(R * Uᵀ) := by
    have e := congrArg (R * ·) (mul_reflProd_simple ht)
    dsimp only at e;rw [←Matrix.mul_assoc,hr,one_mul,Matrix.mul_neg] at e;exact e
  rw [mulVec_mulVec, Dyadic.coxP sk up tr.1 ht,id,←mulVec_mulVec,neg_mulVec,mulVec_mulVec,
    Matrix.mul_assoc R,←transpose_mul,hr,transpose_one,mul_one,mulVec_neg,neg_neg] at h
  exact h

lemma factor_adj (ht : IsUnitri U) (hr : R * U = 1) (t : ℝ) :
    adjugate (tri U t) = -((toReal R)ᵀ * kernelAt U t * toReal R) := by
  have e : toReal U * toReal R = 1 := by rw [←toReal_mul,mul_eq_one_comm.mp hr,toReal_one]
  have v : (toReal U).adjugate = toReal R := by
    calc _ = (toReal U).adjugate * (toReal U * toReal R) := by rw [e,mul_one]
         _ = _ := by rw [←Matrix.mul_assoc,adjugate_mul,unit_det ht,one_smul,one_mul]
  rw [tri_factor ht,←adjugate_transpose,adjugate_mul_distrib,v,transpose_mul,kernelAt]
  simp only [Matrix.mul_assoc,e,mul_one,Matrix.mul_neg,neg_neg]

lemma tri_adj (sk : IsSkew Q) (up : UpperLabelled Q) (co : IsConnected Q)
    (wi : IsWild Q) (sd : SpectralData Q) (ht : IsUnitri U) (tr : IsTransport Q U L)
    (hr : R * U = 1) (i j : Fin n) :
    adjugate (tri U sd.ρ) i j = residue sd * ev (pF sd) (L *ᵥ (R *ᵥ simple i)) *
      ev (qF sd) (L *ᵥ (R *ᵥ simple j)) := by
  rw [factor_adj ht hr,neg_apply]
  have form := conj_rank_one_apply (Q := (toReal R)ᵀ) (P := toReal R)
    (kernel_transport sk up co wi sd tr.1 ht) i j
  rw [form,mulVec_transpose,mulVec_transpose,neg_mul,neg_mul,neg_neg]
  simp only [mulVec_mulVec,Dyadic.ev_col,toReal_mul,vecMul_vecMul]


lemma tri_nonzero (sk : IsSkew Q) (up : UpperLabelled Q) (co : IsConnected Q)
    (wi : IsWild Q) (sd : SpectralData Q) (ht : IsUnitri U) (tr : IsTransport Q U L)
    (hr : R * U = 1) (i j : Fin n) : adjugate (tri U sd.ρ) i j ≠ 0 := by
  rw [tri_adj sk up co wi sd ht tr hr]
  have nz k := pq_ne_zero sk up co wi sd (other_root sk up ht tr hr k)
  exact mul_ne_zero (mul_ne_zero (residue_pos sk up co wi sd).ne' (nz i).1) (nz j).2

/-- The preferred transported order has a strictly positive dual Perron vector. -/
lemma dual_positive {B : Mat n} {o : Equiv.Perm (Fin n)} (sk : IsSkew Q) (up : UpperLabelled Q)
    (co : IsConnected Q) (wi : IsWild Q) (sd : SpectralData Q) (tr : IsTransport Q (companionAt B o) L)
    (hr : R * companionAt B o = 1)
    (st : StOk (companionAt B o) (fun i => if 0 < ev (ellP sd) (L *ᵥ simple i) then 1 else -1)) (i : Fin n) :
    0 < ev (ellP sd) (L *ᵥ (R *ᵥ simple i)) := by
  let lp := ellP sd ᵥ* toReal L
  let z := lp ᵥ* toReal R
  have el (a) : lp a = ev (ellP sd) (L *ᵥ simple a) := (Dyadic.ev_col _ _ _).symm
  have elp (v : Fin n → ℝ) : lp ⬝ᵥ v = 1 * (ellP sd ⬝ᵥ (toReal L *ᵥ v)) := by
    rw [one_mul,dotProduct_mulVec]
  have hz (v : Fin n → ℝ) : chiR (companionAt B o) z v = lp ⬝ᵥ v := by
    rw [chiR,dotProduct_mulVec,show z = lp ᵥ* toReal R from rfl,vecMul_vecMul,←toReal_mul,hr,toReal_one,vecMul_one]
  have ne (a) : lp a ≠ 0 := by
    rw [el];exact ellP_ne_zero_of_realRoot_cls sk up co wi sd (tr.2.1 a)
  have hp := select_pass_cls sk up co wi sd (axisFacts sk up co wi sd) i tr one_ne_zero elp ne (Or.inl rfl)
    (by simp only [one_mul,el];exact st) hz i
  rw [Int.cast_one,one_mul] at hp
  rw [mulVec_mulVec,Dyadic.ev_col,toReal_mul,←vecMul_vecMul];exact hp

lemma tri_agree {B : Mat n} {o : Equiv.Perm (Fin n)} (sk : IsSkew Q) (up : UpperLabelled Q)
    (co : IsConnected Q) (wi : IsWild Q) (sd : SpectralData Q) (tr : IsTransport Q (companionAt B o) L)
    (st : StOk (companionAt B o) (fun i => if 0 < ev (ellP sd) (L *ᵥ simple i) then 1 else -1))
    (j : Fin n) : ∃ c : ℝ, c ≠ 0 ∧ ∀ i,
      SignType.sign (adjugate (tri (companionAt B o) sd.ρ) i j) = SignType.sign c := by
  let R := companionInv (relabel o B)
  have hr : R * companionAt B o = 1 := companionInv_mul _
  have ht : IsUnitri (companionAt B o) := companion_isUnitri _
  have hc := (pq_ne_zero sk up co wi sd (other_root sk up ht tr hr j)).2
  refine ⟨-ev (qF sd) (L *ᵥ (R *ᵥ simple j)),neg_ne_zero.mpr hc,fun i => ?_⟩
  rw [tri_adj sk up co wi sd ht tr hr,pF,ev_neg_fun,mul_neg,neg_mul,←mul_neg (residue sd * _) _,
    sign_mul,sign_pos (mul_pos (residue_pos sk up co wi sd) (dual_positive sk up co wi sd tr hr st i)),one_mul]


theorem column_support {m : ℕ} {B Q L : Mat (m+1)} {o : Equiv.Perm (Fin (m+1))}
    (hb : IsSkew B) (conn : IsConnected B) (ho : InLambda B o)
    (sk : IsSkew Q) (up : UpperLabelled Q) (co : IsConnected Q) (wi : IsWild Q)
    (sd : SpectralData Q) (tr : IsTransport Q (companionAt B o) L) (r i : Fin (m+1)) :
    switches B r i ≠ 0 := by
  have hp : 0 < sd.ρ := by linarith [sd.one_lt]
  rw [switches_spec hb conn ho sk up sd tr.1,sign_ne_zero,adj_gauge hb conn ho hp.ne']
  have ht : IsUnitri (companionAt B o) := companion_isUnitri _
  exact mul_ne_zero (mul_ne_zero (dn hp.ne' _) (tri_nonzero sk up co wi sd ht tr (companionInv_mul _) _ _))
    (inv_ne_zero (dn hp.ne' _))
end QuiverMutation.Plane.Laurent

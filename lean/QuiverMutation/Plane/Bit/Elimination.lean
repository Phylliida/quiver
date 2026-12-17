import QuiverMutation.Plane.Bit.LaurentSize
/-! The rational pivot recursion does not square the stored bit bound
at every step. The surviving columns solve systems in *original entries*.
This applies on indefinite as well as semidefinite runs. -/
namespace QuiverMutation.Plane.Bit
open Laurent Matrix
variable {n : ℕ} {A : Mat n} {P : Finset (Fin n)} {T : RatMat n} {p : Fin n}

structure Residual (A : Mat n) (T : RatMat n) (P : Finset (Fin n)) : Prop where
  null : ∀ v : RatVec n, (∀ i ∈ P, v i = 0) → (∀ i ∉ P, (ratM A *ᵥ v) i = 0) → v = 0
  repr : ∀ j ∈ P, ∃ v : RatVec n, (∀ i ∈ P, v i = if i = j then 1 else 0) ∧
    ∀ i, (ratM A *ᵥ v) i = T i j
  zero : ∀ i j, i ∉ P ∨ j ∉ P → T i j = 0

lemma initial (A : Mat n) : Residual A (ratM A) Finset.univ := by
  refine ⟨fun v h _ => funext (fun i => h i (Finset.mem_univ _)),fun j _ => ⟨e j, fun i _ => e_val _ _,?_⟩,by simp⟩
  intro i; rw [e,mulVec_single_one];rfl

lemma Residual.pivot (r : Residual A T P) (mem : p ∈ P) (hp : 0 < T p p) :
    Residual A (schur T p) (P.erase p) := by
  obtain ⟨w,atw,evalw⟩ := r.repr p mem
  refine ⟨?_,?_,?_⟩
  · intro v hv av
    have z : v - v p • w = 0 := by
      apply r.null
      · intro i hi
        rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,atw _ hi]
        split
        · subst i;ring
        · rename_i ne;rw [hv _ (Finset.mem_erase.mpr ⟨ne,hi⟩)];ring
      · intro i hi
        rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,evalw,
          r.zero _ _ (Or.inl hi),av i (fun he => hi (Finset.mem_of_mem_erase he))];ring
    have h := av p (Finset.notMem_erase _ _)
    have avp : (ratM A *ᵥ v) p = v p * T p p := by
      conv_lhs => rw [sub_eq_zero.mp z]
      rw [mulVec_smul,Pi.smul_apply,smul_eq_mul,evalw]
    have vp := (mul_eq_zero.mp (avp.symm.trans h)).resolve_right hp.ne'
    simpa [vp] using z
  · intro j hj
    obtain ⟨v,atv,evalv⟩ := r.repr j (Finset.mem_of_mem_erase hj)
    refine ⟨v - (T p j / T p p) • w,?_,?_⟩
    · intro i hi
      obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hi
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,atv _ hi,atw _ hi,if_neg ne,mul_zero,sub_zero]
    · intro i
      rw [mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,evalw,evalv,schur,cache_eq]
      ring
  · intro i j bad;unfold schur;rw [cache_eq]
    simp only [Finset.mem_erase,not_and_or,not_not] at bad
    rcases bad with (rfl|h)|(rfl|h)
    · field_simp;ring
    · rw [r.zero i j (Or.inl h),r.zero i p (Or.inl h)];simp
    · field_simp;ring
    · rw [r.zero i j (Or.inr h),r.zero p j (Or.inr h)];simp

/-- Eliminated rows use the original matrix, active rows are unit rows. -/
def pad (A : Mat n) (P : Finset (Fin n)) : Mat n :=
  fun i j => if i ∈ P then (if i = j then 1 else 0) else A i j
lemma pad_mul (A : Mat n) (P) (v : RatVec n) (i) :
    (ratM (pad A P) *ᵥ v) i = if i ∈ P then v i else (ratM A *ᵥ v) i := by
  by_cases hi : i ∈ P <;> simp [mulVec,dotProduct,ratM,pad,hi]

lemma Residual.nonsingular (r : Residual A T P) : (pad A P).det ≠ 0 := by
  intro h
  have eq : (ratM (pad A P)).det = 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (pad A P)).det = 0
    rw [←RingHom.map_det,h,map_zero]
  obtain ⟨v,ne,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr eq
  apply ne;apply r.null
  · intro i hi;have := congrFun hv i;rwa [pad_mul,if_pos hi] at this
  · intro i hi;have := congrFun hv i;rwa [pad_mul,if_neg hi] at this

lemma Residual.fraction (r : Residual A T P) (i : Fin n) {j : Fin n} (hj : j ∈ P) :
    T i j = ((A * (pad A P).adjugate) i j : ℚ) / ((pad A P).det:ℚ) := by
  obtain ⟨v,hv,ev⟩ := r.repr j hj
  let D := pad A P
  have b : ratM D *ᵥ v = e j := by
    funext l;rw [e_val,show D = pad A P from rfl,pad_mul];split
    · exact hv l ‹_›
    · rename_i hl;rw [ev,r.zero l j (Or.inl hl),if_neg (show l ≠ j by rintro rfl;contradiction)]
  have t : (ratM D).adjugate *ᵥ e j = ((D.det:ℚ) • v) := by
    rw [←b,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
    change ((Int.castRingHom ℚ).mapMatrix D).det • v = _
    rw [←RingHom.map_det];rfl
  have z := congrFun (congrArg ((ratM A) *ᵥ ·) t) i
  dsimp only at z
  rw [mulVec_mulVec,e,mulVec_single_one,col_apply,mulVec_smul,Pi.smul_apply,smul_eq_mul,ev] at z
  have e' : ratM A * (ratM D).adjugate = ratM (A * D.adjugate) := by
    change (Int.castRingHom ℚ).mapMatrix A * ((Int.castRingHom ℚ).mapMatrix D).adjugate = _
    rw [←RingHom.map_adjugate,←map_mul];rfl
  rw [e',mul_comm] at z
  exact (eq_div_iff (by exact_mod_cast r.nonsingular : ((pad A P).det:ℚ) ≠ 0)).mpr z.symm
end QuiverMutation.Plane.Bit

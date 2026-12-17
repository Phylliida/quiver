import QuiverMutation.Plane.Size

/-! Evaluate the adjugate via the linear Euler pencil. Using a power bound
on the entries of the new Coxeter matrix here would lose a factor n in the
exponent. -/
namespace QuiverMutation.Plane
open Matrix Polynomial
variable {n : ℕ} {U : Mat n}

noncomputable def pencil {R : Type} [CommRing R] (V : Matrix (Fin n) (Fin n) R) (z : R) :=
  -(Vᵀ * adjugate (V + z • Vᵀ) * V)

lemma pencil_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (V : Matrix (Fin n) (Fin n) R) (z : R) :
    (pencil V z).map f = pencil (V.map f) (f z) := by
  have e := f.map_adjugate (V + z • Vᵀ)
  have le : (V + z • Vᵀ).map f = V.map f + (f z) • (V.map f)ᵀ := by
    ext; simp only [Matrix.map_apply,add_apply,Matrix.smul_apply,smul_eq_mul,transpose_apply,map_add,map_mul]
  rw [RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,le] at e
  unfold pencil
  rw [show ∀ M : Matrix (Fin n) (Fin n) R, (-M).map f = -(M.map f) from
    fun M => by ext; simp, Matrix.map_mul, Matrix.map_mul, e,transpose_map]

lemma pencil_real (ht : IsUnitri U) (z : ℝ) : pencil (toReal U) z = kernelAt U z := by
  let A := scalar (Fin n) z - toReal (Dyadic.phiU U)
  have d : (toReal U).det = 1 := by
    rw [show (toReal U).det = (U.det : ℝ) from (RingHom.map_det (Int.castRingHom ℝ) U).symm,
      ST.det_of_isUnitri ht,Int.cast_one]
  have e : toReal U + z • (toReal U)ᵀ = (toReal U * A)ᵀ := by
    have eq : toReal U * toReal (Dyadic.phiU U) = -(toReal U)ᵀ := by
      rw [←toReal_mul, Dyadic.phiU, mul_reflProd_simple ht,toReal_neg,toReal_transpose]
    rw [show A = _ from rfl,mul_sub,eq,scalar_eq_smul_one,Matrix.mul_smul,mul_one,
      sub_neg_eq_add,transpose_add,transpose_smul,transpose_transpose,add_comm]
  have v : (toReal U)ᵀ * (toReal U).adjugateᵀ = 1 := by
    rw [←transpose_mul,adjugate_mul,d,one_smul,transpose_one]
  rw [pencil,e,←adjugate_transpose,adjugate_mul_distrib,transpose_mul,
    ←Matrix.mul_assoc,v,one_mul,kernelAt,Matrix.neg_mul]

noncomputable def kp (U : Mat n) := pencil (U.map (C : ℤ →+* ℤ[X])) X

lemma eval_kp (U : Mat n) (z : ℂ) (i j : Fin n) :
    eval z ((kp U i j).map (algebraMap ℤ ℂ)) = pencil (U.map (algebraMap ℤ ℂ)) z i j := by
  rw [eval_map,←coe_eval₂RingHom]
  have e := pencil_map (eval₂RingHom (algebraMap ℤ ℂ) z) (U.map (C : ℤ →+* ℤ[X])) X
  have ec : (U.map (C : ℤ →+* ℤ[X])).map (eval₂RingHom (algebraMap ℤ ℂ) z) = U.map (algebraMap ℤ ℂ) := by
    ext;rw [Matrix.map_apply,Matrix.map_apply,Matrix.map_apply,coe_eval₂RingHom,eval₂_C]
  rw [ec,coe_eval₂RingHom,eval₂_X] at e
  exact congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) e

lemma eval_kp_real (ht : IsUnitri U) (ρ : ℝ) (i j : Fin n) :
    eval (ρ:ℂ) ((kp U i j).map (algebraMap ℤ ℂ)) = (kernelAt U ρ i j:ℂ) := by
  have e := pencil_map Complex.ofRealHom (toReal U) ρ
  have eq : (toReal U).map Complex.ofRealHom = U.map (algebraMap ℤ ℂ) := by ext;simp [toReal]
  rw [eq,pencil_real ht] at e
  rw [eval_kp];exact congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j) e.symm

lemma factor_bound {D : ℝ} (hn : 0 < n) (h : 2*n ≤ D) :
    (n:ℝ)*((n:ℝ)*(D*(n.factorial*(2*D^2)^n))*D) ≤ D^(5*n) := by
  have pn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd : 1 ≤ D := by linarith
  have hh : 0 ≤ D := by linarith
  have nf : (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have h1 : (n:ℝ)*D ≤ D^n := by
    by_cases e : n = 1
    · simp [e]
    have h2 : 2 ≤ n := by omega
    exact (show (n:ℝ)*D ≤ D^2 by nlinarith).trans (pow_le_pow_right₀ hd h2)
  calc _ = ((n:ℝ)*D)^2 * (n.factorial*(2*D^2)^n) := by ring
       _ ≤ (D^n)^2 * ((n:ℝ)^n*(2*D^2)^n) := by gcongr
       _ = (D^n)^2 * ((2*n)*D^2)^n := by rw [←mul_pow];ring
       _ ≤ (D^n)^2 * (D*D^2)^n := by gcongr
       _ = _ := by ring

lemma pencil_bound (U : Mat n) {D : ℝ} (hn : 0 < n) (hd : 2*n ≤ D)
    (hU : ∀ i j, (|U i j| : ℝ) ≤ D) {z : ℂ} (hz : ‖z‖ ≤ D) (i j : Fin n) :
    ‖eval z ((kp U i j).map (algebraMap ℤ ℂ))‖ ≤ D^(5*n) := by
  let V := U.map (algebraMap ℤ ℂ)
  have h1 : 1 ≤ D := by have : (1:ℝ) ≤ n := by exact_mod_cast hn
                        linarith
  have d : 0 ≤ D := by linarith
  have hb (i j) : ‖V i j‖ ≤ D := by
    simpa [V,Complex.norm_intCast] using hU i j
  have ha (i j) : ‖(V + z • Vᵀ) i j‖ ≤ 2*D^2 := by
    rw [add_apply,Matrix.smul_apply,smul_eq_mul,transpose_apply]
    apply (norm_add_le _ _).trans; rw [norm_mul]
    have := mul_le_mul hz (hb j i) (norm_nonneg _) d
    nlinarith [hb i j]
  have ht := norm_adjugate_le (by nlinarith : 1 ≤ 2*D^2) ha
  have hmul {A B : Matrix (Fin n) (Fin n) ℂ} {a b : ℝ}
      (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b) (i j) : ‖(A*B) i j‖ ≤ n*(a*b) := by
    rw [mul_apply]; apply (norm_sum_le _ _).trans
    calc _ ≤ ∑ _k : Fin n, a*b := Finset.sum_le_sum fun k _ => by
            rw [norm_mul]; exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) ((norm_nonneg _).trans (ha i k))
         _ = _ := by simp
  rw [eval_kp,pencil,neg_apply,norm_neg]
  exact (hmul (hmul (A := Vᵀ) (fun i j => hb j i) ht) hb i j).trans (factor_bound hn hd)


section
variable {D ρ : ℝ} {M : Mat n}

def Entry (V : Mat n) (D : ℝ) := ∀ i j, (|V i j| : ℝ) ≤ D

structure Envelope (n : ℕ) (H : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) : Prop where
  upper : ∀ i j, |K i j| ≤ H
  lower : ∀ i j, K i j ≠ 0 → 1 ≤ |K i j| * H^(n-1)
  area : ∀ i j k, let a := K k i - K i k + (K j k - K k j)
                  0 < a → 1 ≤ a * (4*H)^(n-1)

lemma envelope (h : Control M ρ D) (hu : Entry U D) (ht : IsUnitri U) (hn : 0 < n) :
    Envelope n (D^(5*n)) (kernelAt U ρ) := by
  let H := D^(5*n)
  have h1 : 1 ≤ H := one_le_pow₀ h.one
  have hb (i j : Fin n) (z : ℂ) (hz : (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot z) :
      ‖eval z ((kp U i j).map (algebraMap ℤ ℂ))‖ ≤ H := pencil_bound U hn h.large hu (h.spectrum z hz) i j
  constructor
  · intro i j
    have hp := hb i j _ h.root
    rw [eval_kp_real ht,Complex.norm_real,Real.norm_eq_abs] at hp; exact hp
  · intro i j nz
    have h0 : eval (ρ:ℂ) ((kp U i j).map (algebraMap ℤ ℂ)) ≠ 0 := by rw [eval_kp_real ht];exact_mod_cast nz
    have l := liouville_poly M (kp U i j) h.root h0 h1 (hb i j)
    rw [eval_kp_real ht,Complex.norm_real,Real.norm_eq_abs] at l;exact l
  · intro i j k a ha
    let p := kp U k i - kp U i k + (kp U j k - kp U k j)
    have eq : eval (ρ:ℂ) (p.map (algebraMap ℤ ℂ)) = (a:ℂ) := by
      simp only [p,Polynomial.map_add,Polynomial.map_sub,eval_add,eval_sub,eval_kp_real ht,a,
        Complex.ofReal_add,Complex.ofReal_sub]
    have h0 : eval (ρ:ℂ) (p.map (algebraMap ℤ ℂ)) ≠ 0 := by rw [eq];exact_mod_cast ha.ne'
    have hb' (z : ℂ) (hz : (M.charpoly.map (algebraMap ℤ ℂ)).IsRoot z) :
        ‖eval z (p.map (algebraMap ℤ ℂ))‖ ≤ 4*H := by
      simp only [p,Polynomial.map_add,Polynomial.map_sub,eval_add,eval_sub]
      apply (norm_add_le _ _).trans
      rw [show 4*H = (H+H)+(H+H) by ring]
      exact add_le_add ((norm_sub_le _ _).trans (add_le_add (hb k i z hz) (hb i k z hz)))
        ((norm_sub_le _ _).trans (add_le_add (hb j k z hz) (hb k j z hz)))
    have l := liouville_poly M p h.root h0 (show 1 ≤ 4*H by linarith) hb'
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at l;exact l
end
end QuiverMutation.Plane

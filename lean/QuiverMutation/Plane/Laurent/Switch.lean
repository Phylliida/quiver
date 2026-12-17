import QuiverMutation.Plane.Laurent.Dual
import QuiverMutation.Plane.Cuts
/-! Switch signs of the normalized companion and read off the support of
`(J S J − B)/2`. No enumeration of linear orders, even on negative trials. -/
namespace QuiverMutation.Plane.Laurent
open Matrix Dyadic
variable {n m : ℕ} {B Q L : Mat (m+1)} {o : Equiv.Perm (Fin (m+1))}

def phase (B : Mat (m+1)) (o : Equiv.Perm (Fin (m+1))) (i : Fin (m+1)) := parity (gauge B o i)

lemma phase_pm (B : Mat (m+1)) (o : Equiv.Perm (Fin (m+1))) (i) :
    phase B o i = 1 ∨ phase B o i = -1 := by
  have h : phase B o i ^ 2 = 1 := by
    unfold phase parity;rw [←pow_mul,mul_comm, pow_mul];norm_num
  exact sq_eq_one_iff.mp h

lemma phase_sq (B : Mat (m+1)) (o : Equiv.Perm (Fin (m+1))) (i) : phase B o i * phase B o i = 1 := by
  rcases phase_pm B o i with e|e <;> rw [e] <;> norm_num

lemma d_sign {t : ℝ} (ht : 0 < t) (i : Fin (m+1)) : sgnZ (d B o t i) = phase B o i := by
  have e : d B o t i = (phase B o i:ℝ)* t^gauge B o i := by
    rw [phase,parity_cast,←mul_zpow,neg_one_mul]; rfl
  have h : 0 < t^gauge B o i := by positivity
  rw [e,sgnZ];rcases phase_pm B o i with p|p <;> simp [p,h,not_lt.mpr h.le]

lemma sym_gauge (hb : IsSkew B) (co : IsConnected B) (ho : InLambda B o) (i j) :
    sym B i j = phase B o i * (compV B o i j + compV B o j i) * phase B o j := by
  have h1 (k) : d B o 1 k = (phase B o k : ℝ) := by rw [phase,parity_cast];rfl
  have h2 : (d B o 1 j)⁻¹ = (phase B o j : ℝ) := by
    rw [h1];rcases phase_pm B o j with e|e <;> simp [e]
  have h := gauge_eq hb co ho (one_ne_zero : (1:ℝ) ≠ 0)
  rw [at_one] at h
  have e := congrFun (congrFun h i) j
  rw [mul_diagonal, diagonal_mul, submatrix_apply,h2,h1,tri,one_smul,add_apply,transpose_apply,
    ←show (compV B o i j:ℝ) = toReal (companionAt B o) (o.symm i) (o.symm j) by rw [compV_eq_companionAt];rfl,
    ←show (compV B o j i:ℝ) = toReal (companionAt B o) (o.symm j) (o.symm i) by rw [compV_eq_companionAt];rfl] at e
  change (sym B i j:ℝ) = _ at e
  exact_mod_cast e

structure Passing {n : ℕ} (B Q : Mat n) (sd : SpectralData Q) (o : Equiv.Perm (Fin n))
    (L : Mat n) : Prop where
  compat : InLambda B o
  tr : IsTransport Q (companionAt B o) L
  st : StOk (companionAt B o) (fun i => if 0 < ev (ellP sd) (L *ᵥ simple i) then 1 else -1)

lemma phase_rule (hb : IsSkew B) (conn : IsConnected B) (hq : Base Q) {sd : SpectralData Q}
    (pass : Passing B Q sd o L) (r : Fin (m+1)) :
    ∃ c : ℤ, c*c = 1 ∧ ∀ i, E2E.A.sgnOf (switches B r i) = phase B o i * c := by
  have hp : 0 < sd.ρ := by linarith [sd.one_lt]
  obtain ⟨a,ha,ea⟩ := tri_agree hq.sk hq.up hq.co hq.wi sd pass.tr pass.st (o.symm r)
  let c := a * (d B o sd.ρ r)⁻¹
  have nz : c ≠ 0 := mul_ne_zero ha (inv_ne_zero (dn hp.ne' _))
  refine ⟨sgnZ c,by rcases sgnZ_pm c with h|h <;> rw [h] <;> norm_num, fun i => ?_⟩
  have he : switches B r i = SignType.sign (d B o sd.ρ i * c) := by
    rw [switches_spec hb conn pass.compat hq.sk hq.up sd pass.tr.1,adj_gauge hb conn pass.compat hp.ne',
      sign_mul,sign_mul,ea,←sign_mul,←sign_mul,mul_assoc]
  rw [E2E.A.sgnOf_eq he (by rw [he,sign_ne_zero];exact mul_ne_zero (dn hp.ne' _) nz),
    sgnZ_mul (dn hp.ne' _) nz, d_sign hp]

def switchS (B : Mat (m+1)) (s : Fin (m+1) → SignType) (i j : Fin (m+1)) : ℤ :=
  E2E.A.sgnOf (s i) * sym B i j * E2E.A.sgnOf (s j)

theorem switchS_eq (hb : IsSkew B) (conn : IsConnected B) (hq : Base Q) {sd : SpectralData Q}
    (pass : Passing B Q sd o L) (r i j) :
    switchS B (switches B r) i j = compV B o i j + compV B o j i := by
  obtain ⟨c,hc,hs⟩ := phase_rule hb conn hq pass r
  rw [switchS,hs,hs,sym_gauge hb conn pass.compat]
  generalize compV B o i j + compV B o j i = v
  calc _ = phase B o i * phase B o i * (phase B o j * phase B o j) * (c*c) * v := by ring
       _ = v := by rw [phase_sq,phase_sq,hc];ring

def precedes (B : Mat (m+1)) (s : Fin (m+1) → SignType) (i j : Fin (m+1)) : Prop :=
  i ≠ j ∧ switchS B s i j ≠ B i j
instance (B : Mat (m+1)) (s : Fin (m+1) → SignType) : DecidableRel (precedes B s) :=
  fun i j => by unfold precedes;infer_instance

lemma precedes_iff (hb : IsSkew B) (conn : IsConnected B) (hq : Base Q) {sd : SpectralData Q}
    (pass : Passing B Q sd o L) (r i j) :
    precedes B (switches B r) i j ↔ B i j ≠ 0 ∧ opos o i < opos o j := by
  rw [precedes,switchS_eq hb conn hq pass]
  by_cases ne : i = j
  · subst j;simp
  have e : opos o i ≠ opos o j := fun h => ne (o.symm.injective (Fin.ext h))
  rw [compV,compV,if_neg ne,if_neg (Ne.symm ne),hb i j]
  split_ifs <;> omega
end QuiverMutation.Plane.Laurent

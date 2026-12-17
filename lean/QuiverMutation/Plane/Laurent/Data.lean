import QuiverMutation.Plane.Laurent.Gauge

/-! Computable characteristic list and column signs from the Laurent pencil.
Only integer input data enter these functions. The auxiliary order in the
proof is not an argument to any computation. -/
namespace QuiverMutation.Plane.Laurent
open Matrix Polynomial Dyadic
variable {m : ℕ} {B Q L : Mat (m+1)} {o : Equiv.Perm (Fin (m+1))}

/-- Remove the known determinant shift. The list is allowed trailing zeroes. -/
def char (B : Mat (m+1)) : Poly := (detP (cleared B)).drop ((m+1)*(m+1))

lemma drop_real (p : Poly) (k i : ℕ) :
    (Exact.realPoly (p.drop k)).coeff i = (Exact.realPoly p).coeff (i+k) := by
  simp [Exact.realPoly,coeff_map,LP.coeff_toPoly,List.getD_eq_getElem?_getD,add_comm]

lemma characteristic (hb : IsSkew B) (co : IsConnected B) (ho : InLambda B o) :
    Exact.realPoly (char B) = (toReal (Dyadic.phiU (companionAt B o))).charpoly := by
  let n := m+1
  have e : Exact.realPoly (detP (cleared B)) =
      X^(n*n) * (toReal (Dyadic.phiU (companionAt B o))).charpoly := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ioi_infinite (0:ℝ)).mono ?_
    intro t ht
    have ht' : 0 < t := ht
    simp only [Set.mem_setOf_eq,eval_realPoly,detP_eval,clear_eq hb co ho ht'.ne',Matrix.det_smul,
      Fintype.card_fin,det_gauge hb co ho ht'.ne',eval_mul,eval_pow,eval_X,n,pow_mul]
  ext i
  rw [char,drop_real,e];exact coeff_X_pow_mul _ _ _

def bound (n β : ℕ) : ℕ := n*(1+β)^n+1

def signAt (B : Mat (m+1)) (f p : Poly) : SignType :=
  let S := (bound (m+1) (maxAbs B) : ℚ)
  Exact.signOf f (m+1) 1 S 0 S (1*(m+1)-1) p

def switches (B : Mat (m+1)) (r : Fin (m+1)) : Fin (m+1) → SignType :=
  let M := cleared B
  let f := char B
  collectSigns (fun i => signAt B f (adjP M i r))
where
  collectSigns (s : Fin (m+1) → SignType) :=
    let l := List.ofFn s
    fun i : Fin (m+1) => l.getD i.val 0

lemma sign_spec (hb : IsSkew B) (co : IsConnected B) (ho : InLambda B o)
    (sk : IsSkew Q) (up : UpperLabelled Q) (sd : SpectralData Q)
    (hg : Lᵀ * companion Q * L = companionAt B o) (p : Poly) :
    signAt B (char B) p = SignType.sign (LP.eval sd.ρ p) := by
  let U := companionAt B o
  let A := Dyadic.phiU U
  have ht : IsUnitri U := companion_isUnitri _
  obtain ⟨hmon,hdeg,hρ,hdom,⟨v,hv0,hv⟩,hS,hc,hr⟩ := seed_oracle_inputs sd hg ht
    (Dyadic.coxP sk up hg ht) (q := 1) one_pos (t := sd.ρ) (pow_one _)
  have hch : Exact.realPoly (LinAlg.berk (m+1) A) = Exact.realPoly (char B) := by
    rw [characteristic hb co ho,realPoly_berk]
  change (Exact.realPoly (LinAlg.berk (m+1) A)).Monic at hmon
  unfold A U at hch
  simp only [A,U] at hmon
  rw [hch] at hmon hdeg hρ hdom
  let S := bound (m+1) (maxAbs B)
  have hs : rowS A ≤ S := by
    have hβ (i j) : |relabel o B i j| ≤ (maxAbs B:ℤ) := abs_le_maxAbs B _ _
    unfold rowS S bound;apply Nat.add_le_add_right;apply Finset.sup_le;intro i _
    have h := cox_rowsum_le hβ i
    have eq : (∑ j, (A i j).natAbs : ℕ) = (∑ j, |A i j| : ℤ) := by simp
    apply Int.ofNat_le.mp;rw [eq];push_cast; exact h
  have hle : (rowS A:ℚ) ≤ S := by exact_mod_cast hs
  have hpos : 0 < sd.ρ := by linarith [sd.one_lt]
  exact Exact.signOf_spec one_pos hmon hdeg hρ hdom hpos (pow_one _) _ hv0 hv (hS.trans hle)
    (fun i => (hc i).trans (by exact_mod_cast hle)) le_rfl (by push_cast; exact hpos.le)
    (hr.trans_le (by exact_mod_cast hle)) le_rfl p (M := 0) (by rw [pow_zero,one_mul])

theorem switches_spec (hb : IsSkew B) (co : IsConnected B) (ho : InLambda B o)
    (sk : IsSkew Q) (up : UpperLabelled Q) (sd : SpectralData Q)
    (hg : Lᵀ * companion Q * L = companionAt B o) (i r : Fin (m+1)) :
    switches B r i = SignType.sign (adjugate (mat B sd.ρ) i r) := by
  have hp : 0 < sd.ρ := by linarith [sd.one_lt]
  have e : switches B r i = signAt B (char B) (adjP (cleared B) i r) := by
    simp only [switches,switches.collectSigns,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
    simp [i.isLt]
  rw [e,sign_spec hb co ho sk up sd hg,adjP_eval,clear_eq hb co ho hp.ne',adjugate_smul,
    Matrix.smul_apply,smul_eq_mul,sign_mul,sign_pos (by positivity : 0 < (sd.ρ ^ (m+1)) ^ _),one_mul]
end QuiverMutation.Plane.Laurent

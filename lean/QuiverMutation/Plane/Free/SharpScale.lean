import QuiverMutation.Plane.Free.Scale
/-! A quadratic, rather than high-degree, bound on reference levels.
Apply the algebraic lower bound only to r-1. At the anchor the initial
column check already supplies q ≥ τ². No acyclic realization is assumed. -/
namespace QuiverMutation.Plane.Free
open Matrix Dyadic Bit Projected
variable {n : ℕ} {r : ℝ} {B : Mat n} {o : Equiv.Perm (Fin n)}

def lengthD (n s : ℕ) := n*(s+1)+2
def sharpK (n s : ℕ) := lengthD n s * (27*n)

lemma row_tight (B : Mat n) (o : Equiv.Perm (Fin n)) :
    rowS (Dyadic.phiU (companionAt B o)) ≤ 2^lengthD n (maxAbs B).size := by
  let β := maxAbs B
  have hb (i j) : |relabel o B i j| ≤ (β:ℤ) := abs_le_maxAbs B _ _
  have le : (Finset.univ.sup fun i => ∑ j, (Dyadic.phiU (companionAt B o) i j).natAbs) ≤
      n * (1+β)^n := by
    apply Finset.sup_le;intro i _
    have s := cox_rowsum_le hb i
    apply Int.ofNat_le.mp;push_cast;simpa only [Int.natCast_natAbs] using s
  have p : 1+β ≤ 2^β.size := by have := Nat.lt_size_self β;omega
  have z := le.trans (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=n)).le (Nat.pow_le_pow_left p n))
  rw [←pow_mul,←pow_add,show n+β.size*n=n*(β.size+1) by ring] at z
  unfold rowS lengthD
  change _ ≤ 2^(n*(β.size+1)+2)
  rw [pow_add];have := Nat.one_le_pow (n*(β.size+1)) 2 (by decide);omega

lemma tight_scale {q D : ℝ} (hn : 0 < n) (hr : 1 < r) (_hq : 0 < q)
    (p : 1+r ≤ D) (gap : 1 ≤ (r-1)*D^(4*n)) (qa : tau n r ^2 ≤ q) :
    D^(6*n) ≤ D^(27*n) * scale r (mu n r q) := by
  have one : 1 ≤ D := by linarith
  have dp : 0 < D := by linarith
  have rp : 0 < r := by linarith
  have hp : 0 < r-1 := by linarith
  have lo : 1 ≤ tau n r * D^(8*n) := by
    rw [tau,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    calc (1+r)^(2*n+2) ≤ D^(4*n) := by exact (pow_le_pow_left₀ (by positivity) p _).trans (pow_le_pow_right₀ one (by omega))
         _ ≤ D^(4*n) * ((r-1)*D^(4*n)) := le_mul_of_one_le_right (by positivity) gap
         _ = _ := by ring
  have sq := Real.le_sqrt_of_sq_le qa
  have mid : 1 ≤ mu n r q * D^(16*n) := by
    have a := one_le_mul_of_one_le_of_one_le lo (lo.trans (mul_le_mul_of_nonneg_right sq (pow_pos dp _).le))
    unfold mu;convert a using 1;ring
  have b := one_le_mul_of_one_le_of_one_le gap mid
  rw [scale,←mul_div_assoc,le_div_iff₀ rp]
  calc _ ≤ D^(6*n)*D^n := by gcongr;exact (by linarith : r ≤ D).trans (le_self_pow₀ one hn.ne')
       _ ≤ D^(6*n)*D^n * ((r-1)*D^(4*n)*(mu n r q * D^(16*n))) := le_mul_of_one_le_right (by positivity) b
       _ = _ := by ring

variable {U : Mat n} {j : Fin n} {m : Meter}
lemma anchor_test (z : Start U j m) (hr : Root U r) (ok : (initial z.device).val.2 = true) :
    tau n r ^2 ≤ LP.eval r z.d.q := by
  have f := z.d.correct (s:=plain z.s) (by rw [z.eq];exact hr.exact) hr.one_lt (z.nz hr)
  have good := (initial_ok _).mp ok j
  have g := ((f _).column.mp good).1
  have pos := z.nz hr
  have eq : |LP.eval r (z.d.A j)| = LP.eval r z.d.q := by
    rw [z.frm,hr.anchor];simp only [actual,forms,eval_kernelPoly]
  have fq : z.d.F j = z.d.q := by rw [z.frm];rfl
  unfold Point.checked at g
  simp only [Forms.pt,eval_atVec,start,orient,ev_smul,ev_simple,abs_mul,fq,eq,abs_of_pos pos,mu,mul_pow,Real.sq_sqrt pos.le] at g
  apply (mul_le_mul_iff_left₀ pos).mp
  split at g <;> simpa using g

lemma sharp_start (z : Start (companionAt B o) j m) (hr : Root (companionAt B o) r)
    (ok : (initial z.device).val.2 = true) (i : Fin n) :
    heights (z.d.row r) (start z.device.sg) i ≤ 2^sharpK n (maxAbs B).size * scale r (mu n r (LP.eval r z.d.q)) := by
  let l := lengthD n (maxAbs B).size
  let D : ℝ := 2^l
  have hn : 0 < n := Fin.pos j
  have ln : n+1 ≤ l := by unfold l lengthD;rw [Nat.mul_add,Nat.mul_one];omega
  have hd : 2*(n:ℝ) ≤ D := by
    have h : 2*n ≤ 2^l := (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le).trans (by
      rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) ln)
    unfold D;exact_mod_cast h
  have p : 1+r ≤ D := by
    obtain ⟨v,h,e⟩ := hr.eig
    have b := eig_le_rowS h e
    have w : (rowS (Dyadic.phiU (companionAt B o)):ℝ) ≤ D := by unfold D l;exact_mod_cast row_tight B o
    linarith
  have gap : 1 ≤ (r-1)*D^(4*n) := by
    have g := (hr.range (p:=[-1,1]) (show Span 2 _ from ⟨by decide,by decide⟩) (row_tight B o)).2
    rw [show LP.eval r [-1,1] = r-1 by simp [LP.eval];ring] at g
    have a := hr.one_lt
    refine (g (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    unfold D;rw [←pow_mul];apply pow_le_pow_right₀ (by norm_num)
    change n*xBits 2 l ≤ l*(4*n)
    unfold xBits;nlinarith
  rw [sharpK,pow_mul]
  apply le_trans _ (tight_scale hn hr.one_lt (z.nz hr) p gap (anchor_test z hr ok))
  have ui : Entry (companionAt B o) D := by
    intro a b
    have s : (maxAbs B).size ≤ l := by unfold l lengthD;nlinarith
    have h := (DecideW.abs_companionAt_le B o a b).trans (Int.ofNat_le.mpr
      ((SelC.betaW_le_two_pow B).trans (Nat.pow_le_pow_right (by decide) s)))
    unfold D;exact_mod_cast h
  have u (a b : Fin n) : |kernelAt (companionAt B o) r a b| ≤ D^(5*n) := by
    have e := pencil_bound _ hn hd ui (z:=(r:ℂ)) (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hr.one_lt]: 0 < r)];linarith) a b
    rwa [eval_kp_real (U:=companionAt B o) (companion_isUnitri _),Complex.norm_real,Real.norm_eq_abs] at e
  have h : 2*D^(5*n) ≤ D^(6*n) := by
    rw [show 6*n=n+5*n by omega,pow_add]
    have a : 2 ≤ D := by have h : (1:ℝ) ≤ n := by exact_mod_cast hn
                         linarith
    exact mul_le_mul_of_nonneg_right (a.trans (le_self_pow₀ (by linarith) hn.ne')) (by positivity)
  apply le_trans _ h
  rw [z.frm,hr.row]
  have a := abs_le.mp (u i j);have f := abs_le.mp (u j i)
  simp only [heights,start,orient,ev_smul,ev_simple,heightRow]
  split_ifs <;> push_cast <;> linarith only [a,f]
end QuiverMutation.Plane.Free

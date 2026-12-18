import QuiverMutation.Plane.Free.SampleChecks
/-! One-point certification for all probes of one run. The cost used in the
proof is the number of disagreements, not a running-time claim. -/
namespace QuiverMutation.Plane.Free.Sample
open Matrix Bit Exact Dyadic Projected Costed Ledger Laurent
variable {n : ℕ} {B : Mat n} {o : Equiv.Perm (Fin n)} {j : Fin n} {m : Meter} {r : ℝ}

lemma sharp_ceiling (z : Start (companionAt B o) j m) (hr : Root (companionAt B o) r)
    (ok : (initial z.device).val.2 = true) :
    LP.eval r z.d.q * (1+r)^(n-1) ≤ (2^sharpK n (maxAbs B).size * scale r (mu n r (LP.eval r z.d.q)))^2 := by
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
  have cover := tight_scale hn hr.one_lt (z.nz hr) p gap (anchor_test z hr ok)
  have ui : Entry (companionAt B o) D := by
    intro a b
    have s : (maxAbs B).size ≤ l := by unfold l lengthD;nlinarith
    have h := (DecideW.abs_companionAt_le B o a b).trans (Int.ofNat_le.mpr
      ((SelC.betaW_le_two_pow B).trans (Nat.pow_le_pow_right (by decide) s)))
    unfold D;exact_mod_cast h
  have u (a b : Fin n) : |kernelAt (companionAt B o) r a b| ≤ D^(5*n) := by
    have e := pencil_bound _ hn hd ui (z:=(r:ℂ)) (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hr.one_lt]: 0 < r)];linarith) a b
    rwa [eval_kp_real (U:=companionAt B o) (companion_isUnitri _),Complex.norm_real,Real.norm_eq_abs] at e
  rw [sharpK,pow_mul]
  have one : 1 ≤ D := by linarith [hr.one_lt]
  have aq : LP.eval r z.d.q ≤ D^(5*n) := by rw [z.frm,hr.anchor];exact u j j
  apply le_trans (mul_le_mul aq (pow_le_pow_left₀ (by linarith [hr.one_lt]) p (n-1))
    (by have := hr.one_lt;positivity) (by positivity))
  rw [←pow_add]
  have q := (pow_le_pow_right₀ one (by omega : 5*n+(n-1) ≤ 6*n)).trans cover
  exact q.trans (le_self_pow₀ ((one_le_pow₀ one).trans cover) (by decide))

/-- One pair of rationals, computed before any descent steps. -/
def pair (B : Mat n) (o : Equiv.Perm (Fin n)) :=
  let s := (maxAbs B).size
  atRoot (companionAt B o) (lengthD n s) (size n s) (len n)

def discrepancy (U : Mat n) (p : Sample.Point) : Signer := fun g =>
  let v := signU U g
  ⟨v,if p.sgn g = v then 0 else 1⟩

/-- Proof instrument: charge each sign according to its argument, but
always return the original sign. The solver never constructs this device. -/
def monitor {U : Mat n} {j : Fin n} (z : Start U j m) (fee : Poly → ℕ) : Device n :=
  let s : Signer := fun g => ⟨signU U g, fee g⟩
  ⟨askC z.d s,verifyC z.d s,by
    obtain ⟨r,h⟩ := root_exists z.pass
    exact ⟨_,z.d.ask_spec h.exact⟩⟩

def audit {U : Mat n} {j : Fin n} (z : Start U j m) (p : Sample.Point) :=
  monitor z fun g => (discrepancy U p g).cost

variable (z : Start (companionAt B o) j m)
lemma monitor_agrees (fee : Poly → ℕ) : (initial (monitor z fee)).val = (initial z.device).val := by
  have h : (monitor z fee).sg = z.device.sg := by
    change z.d.ask (signU _) = z.d.ask (plain z.s);rw [z.eq]
  have v : (monitor z fee).verdict = z.device.verdict := by
    funext i;change z.d.verdict (signU _) i = z.d.verdict (plain z.s) i;rw [z.eq]
  simp only [initial,val_bind,batch_val,start_val,val_pure]
  change (start (monitor z fee).sg, (List.finRange n).all fun i => ((monitor z fee).verdict ((start (monitor z fee).sg).X i)).column) =
    (start z.device.sg, (List.finRange n).all fun i => (z.device.verdict ((start z.device.sg).X i)).column)
  rw [v,h]

lemma monitor_model {U : Mat n} {j : Fin n} (st : Start U j m) (fee : Poly → ℕ) (hr : Root U r) :
    Model (monitor st fee) (st.d.row r) (scale r (mu n r (LP.eval r st.d.q))) :=
  projection_model hr.one_lt (st.nz hr) st.d (st.d.ask_spec hr.exact) (st.d.correct hr.exact hr.one_lt (st.nz hr))

lemma monitor_limit (fee : Poly → ℕ) (hr : Root (companionAt B o) r) (ok : (initial (monitor z fee)).val.2 = true) :
    Limit (monitor z fee) (z.d.row r) (scale r (mu n r (LP.eval r z.d.q))) (sharpK n (maxAbs B).size) := by
  rw [monitor_agrees] at ok
  apply projection_limit hr.one_lt (z.nz hr) z.d (monitor_model z fee hr)
    (z.d.correct hr.exact hr.one_lt (z.nz hr)) _ (sharp_ceiling z hr ok)
  have e : (monitor z fee).sg = z.device.sg := by
    change z.d.ask (signU _) = z.d.ask (plain z.s);rw [z.eq]
  rw [e];exact sharp_start z hr ok

lemma monitor_fees (fee : Poly → ℕ)
    (hfee : ∀ g, Span (size n (maxAbs B).size) g → g.length ≤ support n → fee g = 0) :
    let k := sharpK n (maxAbs B).size
    Fees (companionAt B o) (monitor z fee) k (Ledger.width n k) 0 := by
  intro k
  let W := Ledger.width n k
  have hl : n ≤ W ∧ (maxAbs B).size ≤ W ∧ k ≤ W := by
    have hn := Fin.pos j
    have l : (maxAbs B).size ≤ k := by
      unfold k sharpK;apply le_trans _ (Nat.le_mul_of_pos_right _ (show 0 < 27*n by positivity));unfold lengthD;nlinarith
    unfold W Ledger.width logWeight logUnit logTime;omega
  have q : Small z.d (n*n+normExp n (maxAbs B).size) := by rw [z.frm];exact small_actual _ _ _
  have th : Thin z.d := by rw [z.frm];exact thin ..
  have cost (v : Vec n) (h : fits (probeW (6*W+4)) v) :=
    bills (sg:=fun g => ⟨signU (companionAt B o) g, fee g⟩) th q h hfee
  refine ⟨⟨hl.1,Nat.one_le_pow _ _ (by decide),le_rfl,?_⟩,hl.2.2,fun v h => (cost v h).1.le,
    fun v h => (cost v (h.mono (by unfold probeW W;omega))).2.le⟩
  intro i j
  exact near.mono (u := (maxAbs B).size) (by unfold near;exact_mod_cast
    (DecideW.abs_companionAt_le B o i j).trans (Int.ofNat_le.mpr (SelC.betaW_le_two_pow B))) hl.2.1

lemma monitor_ok {U : Mat n} {j : Fin n} (st : Start U j m) (fee : Poly → ℕ) :
    ∃ φ δ, Model (monitor st fee) φ δ := by
  obtain ⟨r,h⟩ := root_exists st.pass
  exact ⟨_,_,monitor_model st fee h⟩

lemma admissible {U : Mat n} {j : Fin n} (st : Start U j m) (p : Sample.Point) :
    ∃ φ δ, Model (audit st p) φ δ := monitor_ok st _

/-- Any tariff vanishing on the stated box vanishes along the complete
trial, regardless of whether the trial returns a matrix. -/
theorem trace_zero (fee : Poly → ℕ)
    (hfee : ∀ g, Span (size n (maxAbs B).size) g → g.length ≤ support n → fee g = 0) :
    (reduceC (monitor z fee) 0 (companionAt B o) (companion_isUnitri _) (monitor_ok z fee)).cost = 0 := by
  obtain ⟨r,h⟩ := root_exists z.pass
  have fees := monitor_fees z fee hfee
  have init := fees.init_cost
  simp at init
  rw [reduceC];dsimp only;split
  · rename_i ok;rw [init];simp only [Nat.zero_add,Nat.add_zero]
    exact loop_zero fees (monitor_limit z _ h ok) (companion_isUnitri _) ok _
  · simp [init]

/-- The discrepancy meter counts every atomic sign, even in failed proposals,
absolute values and final doubling probes. Its sum is zero. -/
theorem one_sample :
    (reduceC (audit z (pair B o)) 0 (companionAt B o) (companion_isUnitri _) (admissible z _)).cost = 0 := by
  obtain ⟨r,h⟩ := root_exists z.pass
  apply trace_zero z (fun g => (discrepancy (companionAt B o) (pair B o) g).cost)
  intro g hg deg
  have eq := exact_sign (Fin.pos j) h (row_tight B o) hg.mag (deg.trans (support_le n))
  rw [←h.exact] at eq
  exact if_pos eq
end QuiverMutation.Plane.Free.Sample

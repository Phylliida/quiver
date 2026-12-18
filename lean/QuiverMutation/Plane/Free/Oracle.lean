import QuiverMutation.Plane.Free.Bracket

/-! # One algebraic sign oracle even on NO inputs

Adapt the error analysis of `Exact.signOf_spec` to a certified, signed
subinterval of `[0,S]`. The sign precision depends on the actual query;
no upper bound on future query size enters the executable code. -/
namespace QuiverMutation.Plane.Free
open Matrix Polynomial Exact Dyadic Costed Bit
variable {n : ℕ}

/-- `p` is the signed interval, passed by value once per order. -/
def signC (n s a S depth : ℕ) (p : ℚ × ℚ) (f G : List ℤ) : Costed SignType := do
  let k := rounds n S G
  let D := exactBlock n s a (depth+2+k)
  tick D
  if G.all (· == 0) then pure 0 else
    let b ← bisC D (positive f) p.1 p.2 k
    tick D
    let y : ℚ := LP.eval b.1 G
    let L : ℚ := 1 / (((lnorm G:ℚ)*(S:ℚ)^G.length)^(1*n-1))
    pure (if |y| < L/2 then 0 else if 0 < y then 1 else -1)

def signBill (n s a depth : ℕ) :=
  (loopW n s a + 2) * exactBlock n s a (depth+2+loopW n s a)

theorem sign_cost {s a S : ℕ} {f G : List ℤ} (dep : ℕ) (p : ℚ × ℚ) (_hf : Span s f)
    (h : Span s G) (hi : S ≤ 2^a) :
    (signC n s a S dep p f G).cost ≤ signBill n s a dep := by
  have e := rounds_le n h hi
  have b := block_mono (n:=n) (s:=s) (a:=a) (Nat.add_le_add_left e (dep+2))
  have c := Nat.mul_le_mul e b
  simp only [signC,cost_bind,cost_tick,signBill,Nat.add_mul,two_mul]
  split <;> simp only [cost_pure,cost_bind,cost_tick,bis_cost] <;> omega

def bySigns (fch : List ℤ) (S lo hi : ℚ) (m : ℕ) (G : List ℤ) : SignType :=
  if G.all (· == 0) then 0
  else
    let X : ℚ := (lnorm G : ℚ) * S ^ G.length
    let L : ℚ := 1 / X ^ m
    let k := Nat.size ((⌈(S - 0) * 4 * G.length * X / L⌉).toNat) + 1
    let a := (bisect (positive fch) lo hi k).1
    let y : ℚ := LP.eval a G
    if |y| < L / 2 then 0 else if 0 < y then 1 else -1


@[simp] lemma signC_val (s a S depth : ℕ) (p : ℚ × ℚ) (f G : List ℤ) :
    (signC n s a S depth p f G).val = bySigns f S p.1 p.2 (1*n-1) G := by
  simp only [signC,val_bind,bySigns,rounds_eq]
  split <;> simp only [val_bind,val_pure,bis_val]

theorem bySigns_spec {fch : List ℤ} {t : ℝ} (ht : 0 < t) {q : ℕ} (hq : 0 < q)
    {ρ : ℝ} (htq : t ^ q = ρ)
    (c : Matrix (Fin n) (Fin n) ℤ) {w : Fin n → ℝ} (hw0 : w ≠ 0)
    (hw : (c.map (algebraMap ℤ ℝ)) *ᵥ w = ρ • w) {S lo hi : ℚ} (hS : 1 ≤ S)
    (hc : ∀ k, ∑ l, (|c k l| : ℝ) ≤ S) (hlo0 : 0 ≤ lo) (hlo : (lo : ℝ) ≤ t) (hhi : t < hi) (hhiS : hi ≤ S)
    (track : Tracks fch lo hi t) (G : List ℤ) {M : ℕ} {V : ℝ} (hGt : LP.eval t G = t ^ M * V) :
    bySigns fch S lo hi (q * n - 1) G = SignType.sign V := by
  unfold bySigns
  have htN : 0 < t ^ M := pow_pos ht _
  by_cases hall : G.all (· == 0) = true
  · rw [if_pos hall]
    have h0 := eval_eq_zero_of_all t G hall
    rw [h0] at hGt
    have : V = 0 := by
      rcases mul_eq_zero.1 hGt.symm with h | h
      · exact absurd h htN.ne'
      · exact h
    rw [this, sign_zero]
  rw [if_neg hall]
  have hGne := toPoly_ne_zero_of_not_all G (by simpa using hall)
  -- the bounds and the precision
  set X : ℚ := (lnorm G : ℚ) * S ^ G.length with hX
  set L : ℚ := 1 / X ^ (q * n - 1) with hL
  set k := Nat.size ((⌈(S - 0) * 4 * G.length * X / L⌉).toNat) + 1 with hk
  have hSR : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hXR : norm1 (LP.toPoly G) * (S : ℝ) ^ (LP.toPoly G).natDegree ≤ (X : ℝ) := by
    rw [hX]; push_cast
    exact mul_le_mul (norm1_toPoly_le G) (pow_le_pow_right₀ hSR (natDegree_toPoly_le G))
      (by positivity) (by have : (0 : ℤ) ≤ lnorm G := List.sum_nonneg (by simp); exact_mod_cast this)
  have hX1 : (1 : ℝ) ≤ X := by
    have := one_le_mul_of_one_le_of_one_le (norm1_ge_one hGne) (one_le_pow₀ hSR (n := (LP.toPoly G).natDegree))
    linarith
  have hXq : (0 : ℚ) < X := by exact_mod_cast (lt_of_lt_of_le one_pos hX1)
  have hLq : (0 : ℚ) < L := by rw [hL]; positivity
  obtain ⟨h1,h2⟩ := track k
  have h3 := bis_length (positive fch) lo hi k
  set a := (bisect (positive fch) lo hi k).1
  set b := (bisect (positive fch) lo hi k).2
  have hat : |(a : ℝ) - t| ≤ (S - 0) / 2 ^ k := by
    have : ((b : ℝ) - a) ≤ ((S - 0) / 2 ^ k : ℚ) := by
      have hb : ((b : ℝ) - a) = ((hi - lo) / 2 ^ k : ℚ) := by rw [← h3]; push_cast; ring
      rw [hb];exact_mod_cast div_le_div_of_nonneg_right (show hi-lo ≤ S-0 by linarith) (by positivity : (0:ℚ) ≤ 2^k)
    rw [abs_le]; push_cast at this; constructor <;> linarith
  have hprec : (G.length : ℝ) * X * |(a : ℝ) - t| < (1 / (X : ℝ) ^ (q * n - 1)) / 4 := by
    have hpow : ((⌈(S - 0) * 4 * G.length * X / L⌉).toNat : ℝ) < 2 ^ k := by
      have := Nat.lt_size_self ((⌈(S - 0) * 4 * G.length * X / L⌉).toNat)
      have h2k : 2 ^ Nat.size ((⌈(S - 0) * 4 * G.length * X / L⌉).toNat) < 2 ^ k := by
        rw [hk]; exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
      exact_mod_cast this.trans h2k
    have hceil : ((S - 0) * 4 * G.length * X / L : ℚ) ≤ (⌈(S - 0) * 4 * G.length * X / L⌉).toNat := by
      have := Int.le_ceil ((S - 0) * 4 * G.length * X / L)
      exact_mod_cast (this.trans (by exact_mod_cast (Int.self_le_toNat _)))
    have hq' : ((S - 0) * 4 * G.length * X / L : ℝ) < 2 ^ k := by
      have := (show (((S - 0) * 4 * G.length * X / L : ℚ) : ℝ) ≤
        ((⌈(S - 0) * 4 * G.length * X / L⌉).toNat : ℝ) by exact_mod_cast hceil).trans_lt hpow
      push_cast at this ⊢; exact this
    have hL' : ((L : ℚ) : ℝ) = 1 / (X : ℝ) ^ (q * n - 1) := by rw [hL]; push_cast; ring
    have hLR : (0 : ℝ) < L := by exact_mod_cast hLq
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have hlen : (0 : ℝ) ≤ G.length := Nat.cast_nonneg _
    have hXR0 : (0 : ℝ) ≤ X := by linarith
    calc (G.length : ℝ) * X * |(a : ℝ) - t| ≤ G.length * X * ((S - 0) / 2 ^ k) :=
          mul_le_mul_of_nonneg_left hat (by positivity)
      _ < L / 4 := by
          rw [div_lt_iff₀ hLR] at hq'
          rw [mul_div_assoc', div_lt_iff₀ h2k]
          nlinarith
      _ = (1 / (X : ℝ) ^ (q * n - 1)) / 4 := by rw [hL']
  have haS : |(a : ℝ)| ≤ S := by
    have hlohi : lo ≤ hi := by exact_mod_cast (hlo.trans hhi.le)
    have ha0 : (0 : ℝ) ≤ a := by
      have := (bisect_bounds (positive fch) k lo hi hlohi).1
      exact_mod_cast hlo0.trans this
    rw [abs_of_nonneg ha0]
    have : (hi : ℝ) ≤ S := by exact_mod_cast hhiS
    linarith
  have htS : |t| ≤ S := by
    rw [abs_of_pos ht]; have : (hi : ℝ) ≤ S := by exact_mod_cast hhiS
    linarith
  obtain ⟨hz, hs⟩ := sign_oracle_bd q hq c htq hw0 hw hSR hc (LP.toPoly G) hGne hXR
    (show ((LP.toPoly G).natDegree : ℝ) ≤ G.length by exact_mod_cast natDegree_toPoly_le G) haS htS hprec
  have hya : ((LP.eval a G : ℚ) : ℝ) = aeval (a : ℝ) (LP.toPoly G) := by
    rw [eval_cast, LP.eval_eq]
  have hyt : aeval t (LP.toPoly G) = t ^ M * V := by
    rw [← LP.eval_eq]; exact hGt
  have hLR' : (((L / 2 : ℚ)) : ℝ) = (1 / (X : ℝ) ^ (q * n - 1)) / 2 := by rw [hL]; push_cast; ring
  by_cases hsmall : |LP.eval a G| < L / 2
  · rw [if_pos hsmall]
    have hsR : |aeval (a : ℝ) (LP.toPoly G)| < (1 / (X : ℝ) ^ (q * n - 1)) / 2 := by
      rw [← hya, ← hLR']; exact_mod_cast hsmall
    have h0 := hz.2 hsR
    rw [hyt] at h0
    have : V = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h htN.ne'
      · exact h
    rw [this, sign_zero]
  · rw [if_neg hsmall]
    have hnz : aeval t (LP.toPoly G) ≠ 0 := by
      intro h0
      apply hsmall
      have := hz.1 h0
      rw [← hya, ← hLR'] at this
      exact_mod_cast this
    have hsgn := hs hnz
    rw [hyt] at hnz hsgn
    have hpsi0 : V ≠ 0 := fun h => hnz (by rw [h, mul_zero])
    have hpos_iff : 0 < V ↔ 0 < t ^ M * V :=
      ⟨fun h => mul_pos htN h, fun h => pos_of_mul_pos_right h htN.le⟩
    by_cases hy : 0 < LP.eval a G
    · rw [if_pos hy]
      have hyR : 0 < aeval (a : ℝ) (LP.toPoly G) := by rw [← hya]; exact_mod_cast hy
      have : 0 < V := hpos_iff.2 (hsgn.1 hyR)
      rw [sign_pos this]
    · rw [if_neg hy]
      have hyR : ¬ 0 < aeval (a : ℝ) (LP.toPoly G) := by rw [← hya]; exact_mod_cast hy
      have : ¬ 0 < V := fun h => hyR (hsgn.2 (hpos_iff.1 h))
      have hneg : V < 0 := lt_of_le_of_ne (not_lt.1 this) hpsi0
      rw [sign_neg hneg]



structure Root (U : Mat n) (r : ℝ) : Prop where
  pass : rootCert U = true
  root : (realPoly (charL U)).IsRoot r
  left : ((ends U).1:ℝ) < r
  right : r < ((ends U).2:ℝ)
  track : Tracks (charL U) (ends U).1 (ends U).2 r

variable {U : Mat n} {r : ℝ}
lemma root_exists (h : rootCert U = true) : ∃ r, Root U r := by
  obtain ⟨r,h1,h2,h3,h4⟩ := (cert h).1.common
  exact ⟨r,h,h1,h2,h3,h4⟩

lemma Root.one_lt (h : Root U r) : 1 < r :=
  lt_of_le_of_lt (by exact_mod_cast (cert h.pass).2.1) h.left

lemma Root.eig (h : Root U r) : ∃ v : Fin n → ℝ, v ≠ 0 ∧
    ((Dyadic.phiU U).map (algebraMap ℤ ℝ)) *ᵥ v = r • v := by
  have z : (Matrix.toLin' (toReal (Dyadic.phiU U))).charpoly.IsRoot r := by
    rw [Matrix.charpoly_toLin', ← realPoly_berk]; exact h.root
  obtain ⟨v,hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr z).exists_hasEigenvector
  exact ⟨v,hv.2,hv.apply_eq_smul⟩

def signU (U : Mat n) (G : List ℤ) := bySigns (charL U) (rhoS U) (ends U).1 (ends U).2 (1*n-1) G

theorem Root.exact (h : Root U r) (G : List ℤ) : signU U G = SignType.sign (LP.eval r G) := by
  obtain ⟨v,hv,he⟩ := h.eig
  obtain ⟨_,ha,hb⟩ := cert h.pass
  refine bySigns_spec (zero_lt_one.trans h.one_lt) one_pos (pow_one r) _ hv he ?_ ?_
    (zero_le_one.trans ha) h.left.le h.right hb h.track G (M:=0) (by simp)
  · change 1 ≤ (rowS _:ℚ);exact_mod_cast (show 1 ≤ rowS (Dyadic.phiU U) by unfold rowS;omega)
  · intro i;rw [rhoS,Rat.cast_natCast];exact (rowsum_le_rowS _ i).trans (by linarith)

end QuiverMutation.Plane.Free

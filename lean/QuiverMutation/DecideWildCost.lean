import QuiverMutation.DecideWild
import QuiverMutation.AdjEval

/-!
# The cost of `decidePW`

* `Affine.CFPS`: the polynomial cost bound of the fueled affine macro (`Affine.CFP`) with the entry bound `a`
  replaced by its bit length `Nat.size a` (`CF_le_CFPS`; `Affine.CFP` is linear in `a`, i.e. exponential in
  the bit size of the input). `cost_accelC_affFS`: the loop's cost with it.
* `cost_decidePW_le`: `(decidePW B').cost ≤ costW n β`, `β = max 1 (maxAbs B')`, an explicit expression.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel

/-- The bit length bound of the rounding exponents. -/
def ePS (n sa s X : ℕ) : ℕ := (19 * n + 12) * (n + sa + s + X + 1)
/-- The bisection length bound. -/
def nbPS (n sa s X : ℕ) : ℕ := 62 * (n + sa + s + X + 1) + 2
/-- One random access. -/
def RPS (n sa s X : ℕ) : ℕ :=
  n * (LwB n + 1) * 5 * n ^ 3 + n * (2 * ePS n sa s X + 3) * 5 * n ^ 3 + 5 * n ^ 3 +
    fuelBnd n * (5 * n ^ 3 + 5 * n)
/-- The fast path. -/
def fastPS (n sa s X Co : ℕ) : ℕ :=
  preCostF n n + cFl n Co + RPS n sa s X + cXBnd n Co + nbPS n sa s X * (RPS n sa s X + 4 + cXBnd n Co) +
    blkBnd n Co
/-- One component. -/
def compPS (n sa s X Co : ℕ) : ℕ :=
  ((n + 1) ^ 3 + 1) * (cTp n Co + 4 * n * n * n + 4) + fastPS n sa s X Co
/-- **The explicit polynomial cost bound** (in `n`, `sa = Nat.size a`, `s = Nat.size E`, `X`, `Co`). -/
def CFPS (n sa s X Co : ℕ) : ℕ := n * (4 * n ^ 5 + n * n + compPS n sa s X Co)


/-- **The bit lengths are polynomial.** -/
lemma bits_leS (n a E X : ℕ) :
    eBnd n a E X ≤ ePS n (Nat.size a) (Nat.size E) X ∧ nbBnd n a E X ≤ nbPS n (Nat.size a) (Nat.size E) X := by
  set W := n + Nat.size a + Nat.size E + X + 1 with hW
  set Z := 2 ^ W with hZ
  have hWpos : 1 ≤ W := by omega
  have h2 : 2 ≤ Z ^ 1 := by
    rw [pow_one, hZ]; calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hWpos
  have h2' : 2 ≤ Z := by simpa using h2
  have hle : ∀ k, k ≤ W → 2 ^ k ≤ Z ^ 1 := fun k hk => by
    rw [pow_one]; exact Nat.pow_le_pow_right (by norm_num) hk
  have h1 : 1 ≤ Z ^ 1 := by omega
  have hn : n ≤ Z ^ 1 := (Nat.lt_two_pow_self).le.trans (hle n (by omega))
  have hn1 : n + 1 ≤ Z ^ 1 := (Nat.lt_two_pow_self).trans_le (hle n (by omega))
  have ha : a ≤ Z ^ 1 := (Nat.lt_size_self a).le.trans (hle _ (by omega))
  have hE : E ≤ Z ^ 1 := (Nat.lt_size_self E).le.trans (hle _ (by omega))
  have hX1 : 2 ^ X + 1 ≤ Z ^ 1 := by
    have : 2 ^ X + 1 ≤ 2 ^ (X + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := X); omega
    exact this.trans (hle _ (by omega))
  -- the parameters
  have hcb : classBound n ≤ Z ^ 4 := by
    unfold classBound
    have : (n + 1) ^ 3 ≤ Z ^ 3 := by
      calc (n + 1) ^ 3 ≤ (Z ^ 1) ^ 3 := Nat.pow_le_pow_left hn1 3
        _ = Z ^ 3 := by ring
    exact pm h2 this
  have hEs : EsB E X ≤ Z ^ 2 := pm hE hX1
  have hp : pBnd n a E X ≤ Z ^ 7 := by
    unfold pBnd; exact pm (pm (pm (pm hn hn) ha) hEs) hEs
  have hcb1 : 1 + 2 * classBound n ≤ Z ^ 6 := pa h2' (pw h2' (by omega) h1) (pm h2 hcb)
  have hδ : δBnd n ≤ Z ^ 7 := by unfold δBnd; exact pm h2 hcb1
  have hbd : bdBnd n ≤ Z ^ 9 := by unfold bdBnd; exact pm (pm h2 hn) hδ
  have hl : lBnd n a E X ≤ Z ^ 15 := by unfold lBnd; exact pm (pm hn hδ) hp
  have hU : UBnd n X ≤ Z ^ 11 := by
    unfold UBnd
    have : 2 ^ X + 3 ≤ Z ^ 2 := by
      have := pa h2' hX1 h2; simpa [show 2 ^ X + 1 + 2 = 2 ^ X + 3 by ring] using this
    exact pm this hbd
  have hH : HBnd n a E X ≤ Z ^ 25 := by
    unfold HBnd
    have e1 : bdBnd n * (n * pBnd n a E X) ≤ Z ^ 17 := pm hbd (pm hn hp)
    have e2 : 2 * n * lBnd n a E X ≤ Z ^ 17 := pm (pm h2 hn) hl
    have hs : bdBnd n * (n * pBnd n a E X) + 2 * n * lBnd n a E X ≤ Z ^ 18 := pa h2' e1 e2
    exact pa h2' (pm hs hcb1) (pw h2' (by omega) h1)
  have hBv : BvBnd n a E X ≤ Z ^ 18 := by
    unfold BvBnd
    have e1 : bdBnd n * pBnd n a E X ≤ Z ^ 16 := pm hbd hp
    have e2 : 2 * lBnd n a E X ≤ Z ^ 16 := pm h2 hl
    exact pm hn (pa h2' e1 e2)
  have hcv : cvBnd n a E X ≤ Z ^ (19 * n) := by
    unfold cvBnd
    have hf : n.factorial ≤ Z ^ n := (Nat.factorial_le_pow n).trans (by
      calc n ^ n ≤ (Z ^ 1) ^ n := Nat.pow_le_pow_left hn n
        _ = Z ^ n := by rw [pow_one])
    have hm : max 2 (BvBnd n a E X) ≤ Z ^ 18 := max_le (pw h2' (by omega) h2) hBv
    have hmn : (max 2 (BvBnd n a E X)) ^ n ≤ Z ^ (18 * n) := by
      calc (max 2 (BvBnd n a E X)) ^ n ≤ (Z ^ 18) ^ n := Nat.pow_le_pow_left hm n
        _ = Z ^ (18 * n) := by rw [← pow_mul]
    have := pm hf hmn
    rwa [show n + 18 * n = 19 * n by ring] at this
  constructor
  · unfold eBnd ePS
    apply log2_le_of_le_two_pow
    have h3 : UBnd n X * cvBnd n a E X + 2 ≤ Z ^ (11 + 19 * n + 1) :=
      pa h2' (pm hU hcv) (pw h2' (by omega) h2)
    calc UBnd n X * cvBnd n a E X + 2 ≤ Z ^ (11 + 19 * n + 1) := h3
      _ = 2 ^ ((19 * n + 12) * (n + Nat.size a + Nat.size E + X + 1)) := by
        rw [hZ, ← pow_mul]; congr 1; rw [hW]; ring
  · unfold nbBnd nbPS
    have h3 : (UBnd n X + 1) * HBnd n a E X ^ 2 ≤ Z ^ 62 := by
      have hU1 : UBnd n X + 1 ≤ Z ^ 12 := pa h2' hU (pw h2' (by omega) h1)
      have hH2 : HBnd n a E X ^ 2 ≤ Z ^ 50 := by
        calc HBnd n a E X ^ 2 ≤ (Z ^ 25) ^ 2 := Nat.pow_le_pow_left hH 2
          _ = Z ^ 50 := by ring
      exact pm hU1 hH2
    have := log2_le_of_le_two_pow (h3.trans (by rw [hZ, ← pow_mul, mul_comm]))
    omega

lemma CF_le_CFPS (n a E X Co : ℕ) : CF n a E X Co ≤ CFPS n (Nat.size a) (Nat.size E) X Co := by
  obtain ⟨he, hnb⟩ := bits_leS n a E X
  have hR : RBnd n a E X ≤ RPS n (Nat.size a) (Nat.size E) X := by
    unfold RBnd RPS; gcongr
  unfold CF CFPS compBnd compPS fastBnd fastPS
  gcongr


end Affine

namespace Accel

variable {n : ℕ}

/-- **The cost of ACCEL-R with the fueled affine macro, on every input**, with the macro bound `CFPS` (bit
length of `a`). -/
theorem cost_accelC_affFS (O : RawO n) {A : Mat n} {a Co V E X : ℕ}
    (hA : ∀ i j, |A i j| ≤ (a : ℤ)) (hlin : ∀ v : Vec n, Small V v → (O.lin v).cost ≤ Co)
    (hquad : ∀ x y p q : Vec n, Small V x → Small V y → Small V p → Small V q → (O.quad x y p q).cost ≤ Co)
    (hV1 : qV n a E ≤ V) (hV2 : Affine.Vq n a E X ≤ V) (Ub budget : ℕ) (I : Finset (Fin n))
    (Γ : Fin n → Vec n) :
    (accelC O A (fun S y => Affine.affMacroF A O S y X) (capOK E) E Ub budget I Γ).cost ≤
      cIter n Co E (Affine.CFPS n (Nat.size a) (Nat.size E) X Co) Ub *
        ((budget + 1) * (I.card + 1) + I.card) :=
  (cost_accelC_le O hlin hquad hA (fun _ hc i => capOK_small hc i)
    (fun S y _ P hc => (Affine.cost_affMacroF_le A O S y (fun v hv => hlin v hv) hA hV2
      (fun i => capOK_small hc i) P).trans (Affine.CF_le_CFPS _ _ _ _ _)) hV1 Ub budget I Γ).1

end Accel

namespace DecideW

open Matrix

variable {n : ℕ}

/-! ### The oracle's charge -/

/-- The entry bound of the oracle queries (`qV` of the loop and `Vq` of the macro). -/
def VW (n β : ℕ) : ℕ := Accel.qV n (aW β) (eW n β) + Affine.Vq n (aW β) (eW n β) (xW n β)

/-- The length bound of the query polynomials (`j ≤ 2n`). -/
def ellW (n : ℕ) : ℕ := 4 * Exact.Nsh n (qW n) (2 * n) + 2

/-- The norm bound of the query polynomials. -/
def lamW (n β : ℕ) : ℕ := 3 * Exact.gW n n (VW n β) (betaB n β) ^ 2

/-- **The charge of one oracle query.** -/
def CoW (n β : ℕ) : ℕ :=
  Exact.signCostB n (qW n) (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1) (ellW n) (lamW n β)

lemma Nsh_le {len q j j' : ℕ} (h : j ≤ j') : Exact.Nsh len q j ≤ Exact.Nsh len q j' := by
  unfold Exact.Nsh; omega

lemma Sb_one (n β : ℕ) : (1 : ℚ) ≤ (Sb n β : ℚ) := by
  have : 1 ≤ Sb n β := by unfold Sb; omega
  exact_mod_cast this

section Oracle

variable {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ)) {rp rm : Fin n} {sg ε : ℤ} {j : ℕ}
  (hε : |ε| ≤ 1) (hj : j ≤ 2 * n)

include hU hε hj in
lemma cost_rawO_lin (v : Vec n) (hv : Accel.Small (VW n β) v) :
    ((rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      rp rm sg ε j).lin v).cost ≤ CoW n β := by
  have key : Exact.signCost n (qW n) (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1)
      (Exact.Gv (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j v) ≤ CoW n β := by
    refine Exact.signCost_le _ _ _ _ (Sb_one n β) (by positivity) ?_ ?_
    · refine (Exact.Gv_length _ _ _ _ _ _ _).trans ?_
      rw [length_adjC]
      have := Nsh_le (len := n) (q := qW n) hj
      unfold ellW; omega
    · have h := Exact.Gv_lnorm (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j hv
        (fun k r a => abs_adjC_le hU k r a) hε
      rw [length_adjC] at h
      refine h.trans ?_
      unfold lamW
      rcases Nat.eq_zero_or_pos (Exact.gW n n (VW n β) (betaB n β)) with h0 | h0
      · simp [h0]
      · have : (1 : ℤ) ≤ Exact.gW n n (VW n β) (betaB n β) := by exact_mod_cast h0
        push_cast; nlinarith
  unfold rawO
  split_ifs
  · exact key
  · exact key

include hU hε hj in
lemma cost_rawO_quad (x y a b : Vec n) (hx : Accel.Small (VW n β) x) (hy : Accel.Small (VW n β) y)
    (ha : Accel.Small (VW n β) a) (hb : Accel.Small (VW n β) b) :
    ((rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
      rp rm sg ε j).quad x y a b).cost ≤ CoW n β := by
  have key : Exact.signCost n (qW n) (Sb n β : ℚ) 0 (Sb n β : ℚ) (qW n * n - 1)
      (Exact.Gquad (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j x y a b) ≤ CoW n β := by
    refine Exact.signCost_le _ _ _ _ (Sb_one n β) (by positivity) ?_ ?_
    · refine (Exact.Gquad_length _ _ _ _ _ _ _ _ _ _).trans ?_
      rw [length_adjC]
      have := Nsh_le (len := n) (q := qW n) hj
      unfold ellW; omega
    · have h := Exact.Gquad_lnorm (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val rp rm ε (qW n) j hx hy ha hb
        (fun k r a => abs_adjC_le hU k r a) hε
      rw [length_adjC] at h
      unfold lamW; push_cast; exact h
  unfold rawO
  split_ifs
  · exact key
  · exact key

end Oracle

/-! ### The cost of each layer -/

/-- One sign: the rows and `τ` (`2n²`) and the checker on rows in the box `Xc`. -/
def cTry (n Xc : ℕ) : ℕ := 2 * n * n + (checkBase n + n * (5 * n + n * Xc * (3 * n * n + 3 * n)))

lemma cost_tryG_le {U B0 R : Mat n} {Xc : ℕ} (hR : ∀ i j, |R i j| ≤ (Xc : ℤ)) {g : ℤ}
    (hg : g = 1 ∨ g = -1) : (tryG U B0 R g).cost ≤ cTry n Xc := by
  simp only [tryG, Costed.cost_bind, cost_tick]
  have hr : ((fun k => g • fun i => R i k) ∘ partPerm (fun k => Nonneg (g • fun i => R i k))) ∈
      matBox n Xc := by
    rw [mem_matBox]; intro a i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rcases hg with rfl | rfl
    · simpa using hR _ _
    · simpa using hR _ _
  have := cost_checkC_le (⟨B0, (fun k => g • fun i => R i k) ∘ partPerm (fun k => Nonneg (g • fun i => R i k)),
    partPerm fun k => Nonneg (g • fun i => R i k)⟩ : Certificate n) (Uᵀ - U) hr
  unfold cTry; omega

/-- The doubling search with `f` doublings. -/
def cSearch (n Xc f : ℕ) : ℕ := (f + 1) * (2 * n * n * n + n * n + 2 * cTry n Xc + 2 * n * n * n)

lemma cost_searchC_le {U B0 Pinv : Mat n} {Xc : ℕ} :
    ∀ (f : ℕ) (M : Mat n), (searchC U B0 Pinv Xc f M).cost ≤ cSearch n Xc f := by
  intro f
  induction f with
  | zero =>
    intro M
    simp only [searchC, Costed.cost_bind, cost_tick]
    split_ifs with h1
    · simp only [Costed.cost_bind]
      have e1 := cost_tryG_le (U := U) (B0 := B0) h1 (Or.inl rfl)
      have e2 := cost_tryG_le (U := U) (B0 := B0) h1 (Or.inr rfl)
      split_ifs <;> simp only [Costed.cost_pure] <;> unfold cSearch <;> omega
    · simp only [Costed.cost_pure]; unfold cSearch; omega
  | succ f ih =>
    intro M
    simp only [searchC, Costed.cost_bind, cost_tick]
    split_ifs with h1
    · simp only [Costed.cost_bind]
      have e1 := cost_tryG_le (U := U) (B0 := B0) h1 (Or.inl rfl)
      have e2 := cost_tryG_le (U := U) (B0 := B0) h1 (Or.inr rfl)
      have e3 := ih (M * M)
      split_ifs
      · simp only [Costed.cost_pure]; unfold cSearch at *; nlinarith
      · simp only [Costed.cost_bind, cost_tick]; unfold cSearch at *; nlinarith
    · simp only [Costed.cost_pure]; unfold cSearch
      have h2 := Nat.le_mul_of_pos_left (2 * n * n * n + n * n + 2 * cTry n Xc + 2 * n * n * n)
        (show 0 < f + 1 + 1 by omega)
      omega

/-- The certificate stage. -/
def cCert (n Xc f : ℕ) : ℕ :=
  cTri n + 4 * n * n * n + (n * (2 * n * n * n + 2 * n * n) + n * n) + (4 * n * n * n + n * n) +
    cSearch n Xc f

lemma cost_certStageC_le (U Φ : Mat n) (Xc f : ℕ) (Γ : Fin n → Vec n) :
    (certStageC U Φ Xc f Γ).cost ≤ cCert n Xc f := by
  simp only [certStageC, Costed.cost_bind, cost_tick]
  split
  · simp only [Costed.cost_pure]; unfold cCert; omega
  · simp only [Costed.cost_bind, cost_tick, neumannC, Costed.cost_pure, Costed.val_bind, Costed.val_pure]
    rename_i l _
    have := cost_searchC_le (U := U)
      (B0 := quiverOfGram ((colMat fun a => Γ (l.getD a.val a))ᵀ * U * colMat fun a => Γ (l.getD a.val a)))
      (Pinv := geomS (1 - (colMat fun a => Γ (l.getD a.val a))ᵀ * U * colMat fun a => Γ (l.getD a.val a)) n *
        ((colMat fun a => Γ (l.getD a.val a))ᵀ * U)) (Xc := Xc) f Φ
    unfold cCert; omega

/-- One run: the start (`n` oracle calls), ACCEL-R (`cost_accelC_affFS`) and the certificate stage. -/
def cRun (n β : ℕ) : ℕ :=
  n * (CoW n β + n) +
    Accel.cIter n (CoW n β) (eW n β) (Affine.CFPS n (Nat.size (aW β)) (Nat.size (eW n β)) (xW n β) (CoW n β))
      (ubW n β) * ((budW n β + 1) * (n + 1) + n) +
    cCert n (capW n β) (fuelW n β)

lemma one_le_VW (n β : ℕ) : 1 ≤ VW n β := by
  unfold VW Accel.qV
  have : 1 ≤ (eW n β + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h8 : 8 ≤ (n * n * aW β + 8) * (eW n β + 1) ^ 3 := by
    calc 8 ≤ n * n * aW β + 8 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma mem_choices_inv {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (h : ch ∈ choices n) :
    (ch.2.2.1 = 1 ∨ ch.2.2.1 = -1) ∧ (ch.2.2.2.1 = 1 ∨ ch.2.2.2.1 = -1) ∧ ch.2.2.2.2 ≤ 2 * n := by
  simp only [choices, List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_range, true_and,
    List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨rp, rm, sg, hsg, ε, hε, j, hj, rfl⟩ := h
  exact ⟨hsg, hε, by simp; omega⟩

lemma cost_runOne_le {U : Mat n} {β : ℕ} (hU : ∀ i k, |U i k| ≤ (β : ℤ))
    {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (hch : ch ∈ choices n) :
    (runOne U (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val β ch).cost ≤
      cRun n β := by
  obtain ⟨-, hε, hj⟩ := mem_choices_inv hch
  have hε' : |ch.2.2.2.1| ≤ 1 := by rcases hε with h | h <;> rw [h] <;> simp
  set O := rawO (LinAlg.berk n (reflProd (U + Uᵀ) simple)) (Sb n β) (LinAlg.adjC n (reflProd (U + Uᵀ) simple)).val
    ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 with hO
  have hlin : ∀ v : Vec n, Accel.Small (VW n β) v → (O.lin v).cost ≤ CoW n β :=
    fun v hv => cost_rawO_lin hU hε' hj v hv
  have hquad : ∀ x y a b : Vec n, Accel.Small (VW n β) x → Accel.Small (VW n β) y → Accel.Small (VW n β) a →
      Accel.Small (VW n β) b → (O.quad x y a b).cost ≤ CoW n β :=
    fun x y a b hx hy ha hb => cost_rawO_quad hU hε' hj x y a b hx hy ha hb
  have hstart : (tupC fun a => Accel.normPosC O (simple a)).cost ≤ n * (CoW n β + n) := by
    simp only [tupC]
    calc ∑ a, (Accel.normPosC O (simple a)).cost ≤ ∑ _a : Fin n, (CoW n β + n) :=
          Finset.sum_le_sum fun a _ => Accel.cost_normPosC O hlin (fun i => by
            have := one_le_VW n β
            simp only [simple, Pi.single_apply]; split_ifs <;> (simp; try omega))
      _ = n * (CoW n β + n) := by simp
  have hacc := Accel.cost_accelC_affFS O (A := U + Uᵀ) (a := aW β) (E := eW n β) (X := xW n β)
    (abs_add_transpose_le hU) hlin hquad (by unfold VW; omega) (by unfold VW; omega) (ubW n β) (budW n β)
    Finset.univ (tupC fun a => Accel.normPosC O (simple a)).val
  rw [Finset.card_univ, Fintype.card_fin] at hacc
  have hcert := fun Γ => cost_certStageC_le U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β) Γ
  simp only [runOne, Costed.cost_bind, ← hO]
  split
  · simp only [Costed.cost_pure]; unfold cRun; omega
  · rename_i p _
    have := hcert p.1.1
    unfold cRun; omega

lemma length_choices (n : ℕ) : (choices n).length = n * (n * (2 * (2 * (2 * n + 1)))) := by
  simp [choices, List.length_flatMap, List.sum_replicate]
  left; ring

/-- At the candidate order: `U`, `Φ`, Berkowitz, the adjugate data, and all runs. -/
def cSeed (n β : ℕ) : ℕ :=
  cPre n + cParam n β + 384 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 + 576 * (n + 1) ^ 8 * ((ePhi n β).size + 1) ^ 2 +
    n * (n * (2 * (2 * (2 * n + 1)))) * cRun n β

lemma cost_runSeed_le (B' : Mat n) (σ : Equiv.Perm (Fin n)) : (runSeed B' σ).cost ≤ cSeed n (betaW B') := by
  have hU := abs_companionAt_le B' σ
  simp only [runSeed, Costed.cost_bind, cost_tick, LinAlg.val_berkC]
  have h1 := LinAlg.cost_berkC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h2 := LinAlg.cost_adjC_poly (reflProd ((companionAt B' σ) + (companionAt B' σ)ᵀ) simple)
    (E := ePhi n (betaW B')) (fun i j => abs_Phi_le hU i j)
  have h3 := cost_anyL_le (choices n) (runOne (companionAt B' σ)
    (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
    (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B'))
    (cRun n (betaW B')) (fun ch hch => cost_runOne_le hU hch)
  rw [length_choices] at h3
  unfold cSeed; omega

/-- **The cost bound, structured form.** `(decidePW B').cost ≤ costW n β` for `β = max 1 (maxAbs B')`, on every
input. (SELECT, `candidates B'`, is computed by an uncosted function and not charged.) -/
def costW (n β : ℕ) : ℕ := cSeed n β

theorem cost_decidePW_le (B' : Mat n) : (decidePW B').cost ≤ costW n (betaW B') := by
  unfold decidePW costW
  have h := cost_anyL_le (candidates B') (runSeed B') (cSeed n (betaW B')) (fun σ _ => cost_runSeed_le B' σ)
  have hl := candidates_length_le B'
  calc _ ≤ (candidates B').length * cSeed n (betaW B') := h
    _ ≤ 1 * cSeed n (betaW B') := Nat.mul_le_mul_right _ hl
    _ = _ := one_mul _

end DecideW

end QuiverMutation

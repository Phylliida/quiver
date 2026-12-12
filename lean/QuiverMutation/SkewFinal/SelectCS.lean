import QuiverMutation.SkewFinal.OracleS
import QuiverMutation.SelectCost
import QuiverMutation.DecideWildPoly

/-!
# The costed species SELECT stage (M5)

`candidatesCS B' : Costed (List (Equiv.Perm (Fin n)))` computes `SkewSel.candidatesS B'` (`val_candidatesCS`) with a
step counter in the tick convention of the library `SelC.candidatesC`: the sign matrix of `B'` (`2n²`), the
library `SelC.lambdaOrderC` and `SelC.perronExtC` on it (the species orders are the library orders of
`signMatrixS B'`), and `perronSignCS`, the library `perronSignC` with `Φ = coxeterAtS B' o` (computed from
`companionInv`, `cPreS`) in place of the skew-symmetric Coxeter matrix.

* `cost_candidatesCS_le`: cost `≤ 10¹⁶ · Z³²` for every `Z ≥ n + size (maxAbs B') + 3`.
-/

namespace QuiverMutation.SkewFinal

open Matrix Costed QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewSel

variable {n : ℕ}

/-- Steps of `Φ = coxeterAtS B' o = −(companionInv B · (companion V)ᵀ)`: `companionInv` (`SelC.ciTick`), the
companion of `V = −Bᵀ` and its transpose (`2n²`), the product (`2n³`) and the sign (`n²`). -/
def cPreS (n : ℕ) : ℕ := SelC.ciTick n + 2 * n * n + 2 * n * n * n + n * n

/-- The exact sign of `G(ρ)` from the characteristic polynomial `fch` of `A` (`Sel.sgnAt` with `fch` precomputed). -/
def sgnCS (A : Mat n) (fch : List ℤ) (G : List ℤ) : Costed SignType :=
  SelC.signOfC fch n 1 (rowS A : ℚ) 0 (rowS A : ℚ) (1 * n - 1) G

/-- **`perronSignS` with steps** (template: `SelC.perronSignC`). -/
def perronSignCS (B' : Mat n) (o : Equiv.Perm (Fin n)) (d : Fin n) : Costed (Fin n → SignType) :=
  tick (cPreS n) >>= fun _ =>
  LinAlg.berkC n (coxeterAtS B' o) >>= fun fch =>
  LinAlg.adjC n (coxeterAtS B' o) >>= fun Bs =>
  tick (SelC.rowTick n) >>= fun _ =>
  SelC.tupG (fun r => SelC.tupG fun a => tick (SelC.adjTick n) >>= fun _ =>
    sgnCS (coxeterAtS B' o) fch (Sel.adjEntry Bs r a)) >>= fun sg =>
  tick (n * n) >>= fun _ =>
  tick (SelC.ciTick n) >>= fun _ =>
  SelC.tupG fun x => tick (SelC.zTick n) >>= fun _ =>
    sgnCS (coxeterAtS B' o) fch (Sel.zPoly Bs (companionInv (relabel o B')) (SelC.firstRow sg d) (o.symm x))

theorem val_perronSignCS (B' : Mat n) (o : Equiv.Perm (Fin n)) (d : Fin n) :
    (perronSignCS B' o d).val = perronSignS B' o d := by
  funext x
  simp only [perronSignCS, val_bind, SelC.val_tupG, LinAlg.val_berkC]
  rfl

/-- The steps of `perronSignCS`, given a bound `σ` for every charge `Exact.signCost`. -/
lemma cost_perronSignCS_le (B' : Mat n) (o : Equiv.Perm (Fin n)) (d : Fin n) {E σ : ℕ}
    (hA : ∀ i j, |coxeterAtS B' o i j| ≤ E)
    (hsig : ∀ G : List ℤ, (∃ r a, G = Sel.adjEntry (LinAlg.adjC n (coxeterAtS B' o)).val r a) ∨
      (∃ r i, G = Sel.zPoly (LinAlg.adjC n (coxeterAtS B' o)).val (companionInv (relabel o B')) r i) →
      Exact.signCost n 1 (rowS (coxeterAtS B' o) : ℚ) 0 (rowS (coxeterAtS B' o) : ℚ) (1 * n - 1) G ≤ σ) :
    (perronSignCS B' o d).cost ≤ cPreS n + 384 * (n + 1) ^ 8 * (E.size + 1) ^ 2 +
      576 * (n + 1) ^ 8 * (E.size + 1) ^ 2 + SelC.rowTick n + n * (n * (SelC.adjTick n + σ)) + n * n +
      SelC.ciTick n + n * (SelC.zTick n + σ) := by
  have h1 := LinAlg.cost_berkC_poly (coxeterAtS B' o) hA
  have h2 := LinAlg.cost_adjC_poly (coxeterAtS B' o) hA
  simp only [perronSignCS, cost_bind, cost_tick]
  set Bs := (LinAlg.adjC n (coxeterAtS B' o)).val
  set fch := (LinAlg.berkC n (coxeterAtS B' o)).val
  have h3 : (SelC.tupG fun r => SelC.tupG fun a => tick (SelC.adjTick n) >>= fun _ =>
      sgnCS (coxeterAtS B' o) fch (Sel.adjEntry Bs r a)).cost ≤ n * (n * (SelC.adjTick n + σ)) := by
    refine SelC.cost_tupG_le _ fun r => SelC.cost_tupG_le _ fun a => ?_
    simp only [cost_bind, cost_tick, sgnCS, SelC.signOfC]
    exact Nat.add_le_add_left (hsig _ (Or.inl ⟨r, a, rfl⟩)) _
  have h4 : ∀ sg : Fin n → Fin n → SignType, (SelC.tupG fun x => tick (SelC.zTick n) >>= fun _ =>
      sgnCS (coxeterAtS B' o) fch (Sel.zPoly Bs (companionInv (relabel o B')) (SelC.firstRow sg d)
        (o.symm x))).cost ≤ n * (SelC.zTick n + σ) := fun sg => by
    refine SelC.cost_tupG_le _ fun x => ?_
    simp only [cost_bind, cost_tick, sgnCS, SelC.signOfC]
    exact Nat.add_le_add_left (hsig _ (Or.inr ⟨_, _, rfl⟩)) _
  have := h4 (SelC.tupG fun r => SelC.tupG fun a => tick (SelC.adjTick n) >>= fun _ =>
      sgnCS (coxeterAtS B' o) fch (Sel.adjEntry Bs r a)).val
  omega

/-! ### The charge of one exact sign -/

/-- The exponent of the norms of the query polynomials of `perronSignCS`. -/
def cZS (n s sb : ℕ) : ℕ := 3 * n + (n + s) * n + n * (n * sb + n + 2)

/-- The bound of one exact-sign charge in `perronSignCS` (`s = size (maxAbs B')`, `sb = size (betaW B')`). -/
def sigPS (n s sb : ℕ) : ℕ := sigBq n 1 n (1 * n - 1) (n * (sb + 1) + 1) (cZS n s sb)

/-- **The steps of `perronSignCS`.** -/
def psPS (n s sb : ℕ) : ℕ :=
  cPreS n + 384 * (n + 1) ^ 8 * (n * sb + 2) ^ 2 + 576 * (n + 1) ^ 8 * (n * sb + 2) ^ 2 +
    SelC.rowTick n + n * (n * (SelC.adjTick n + sigPS n s sb)) + n * n + SelC.ciTick n +
    n * (SelC.zTick n + sigPS n s sb)

theorem cost_perronSignCS_le_psPS (B' : Mat n) (o : Equiv.Perm (Fin n)) (d : Fin n) :
    (perronSignCS B' o d).cost ≤
      psPS n (Nat.size (maxAbs B')) (Nat.size (DecideW.betaW B')) := by
  set s := Nat.size (maxAbs B')
  set β := DecideW.betaW B'
  set sb := Nat.size β
  have hβs : β ≤ 2 ^ s := SelC.betaW_le_two_pow B'
  have hβ : ∀ i j, |B' i j| ≤ β := fun i j =>
    (abs_le_maxAbs B' i j).trans (by unfold β DecideW.betaW; push_cast; exact le_max_right _ _)
  have hA : ∀ i j, |coxeterAtS B' o i j| ≤ (ePhiS n β : ℤ) := fun i j => abs_coxeterAtS_le hβ o i j
  have hE : (ePhiS n β).size + 1 ≤ n * sb + 2 :=
    Nat.add_le_add_right (size_le_of_le_two_pow' (ePhiS_le n β)) 1
  have hS1 : (1 : ℚ) ≤ (rowS (coxeterAtS B' o) : ℚ) := by
    exact_mod_cast (show 1 ≤ rowS (coxeterAtS B' o) by unfold rowS; omega)
  have hS0 : (0 : ℚ) ≤ (rowS (coxeterAtS B' o) : ℚ) := by linarith
  have hSb : rowS (coxeterAtS B' o) ≤ 2 ^ (n * (sb + 1) + 1) := (rowS_coxeterAtS_le hβ o).trans (SbS_le n β)
  have hlen := length_adjCS (coxeterAtS B' o)
  have hBs : ∀ k r a, |((LinAlg.adjC n (coxeterAtS B' o)).val.getD k 0) r a| ≤ (betaBS n β : ℤ) :=
    fun k r a => abs_adjC_leS hβ o k r a
  have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hlamA : n * betaBS n β ≤ 2 ^ cZS n s sb := by
    calc n * betaBS n β ≤ 2 ^ n * 2 ^ (n * (n * sb + n + 2)) := Nat.mul_le_mul hn (betaBS_le n β)
      _ = 2 ^ (n + n * (n * sb + n + 2)) := by rw [← pow_add]
      _ ≤ 2 ^ cZS n s sb := Nat.pow_le_pow_right (by norm_num) (by unfold cZS; omega)
  have hlamZ : n * (n * (SelC.ciB n β * betaBS n β)) ≤ 2 ^ cZS n s sb := by
    calc n * (n * (SelC.ciB n β * betaBS n β)) ≤
          2 ^ n * (2 ^ n * (2 ^ (n + (n + s) * n) * 2 ^ (n * (n * sb + n + 2)))) := by
          gcongr
          · exact SelC.ciB_le_two_pow hβs
          · exact betaBS_le n β
      _ = 2 ^ cZS n s sb := by unfold cZS; rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  have hsig : ∀ G : List ℤ, (∃ r a, G = Sel.adjEntry (LinAlg.adjC n (coxeterAtS B' o)).val r a) ∨
      (∃ r i, G = Sel.zPoly (LinAlg.adjC n (coxeterAtS B' o)).val (companionInv (relabel o B')) r i) →
      Exact.signCost n 1 (rowS (coxeterAtS B' o) : ℚ) 0 (rowS (coxeterAtS B' o) : ℚ) (1 * n - 1) G ≤
        sigPS n s sb := by
    intro G hG
    obtain ⟨hl, hlam⟩ : G.length ≤ n ∧ Exact.lnorm G ≤ ((2 ^ cZS n s sb : ℕ) : ℤ) := by
      rcases hG with ⟨r, a, rfl⟩ | ⟨r, i, rfl⟩
      · refine ⟨(SelC.adjEntry_length _ r a).trans hlen.le, ?_⟩
        refine (SelC.adjEntry_lnorm _ r a (fun k => hBs k r a)).trans ?_
        rw [hlen]; exact_mod_cast hlamA
      · refine ⟨(SelC.zPoly_length _ _ r i).trans hlen.le, ?_⟩
        refine (SelC.zPoly_lnorm _ _ r i (fun k a => hBs k r a)
          (fun a => SelC.abs_companionInv_le B' o a i)).trans ?_
        rw [hlen]; exact_mod_cast hlamZ
    refine (Exact.signCost_le n 1 (1 * n - 1) G hS1 hS0 hl hlam).trans ?_
    exact signCostB_le_sigBq n 1 n (1 * n - 1) hSb le_rfl
  refine (cost_perronSignCS_le B' o d hA hsig).trans ?_
  unfold psPS
  have h8 : ∀ c, c * (n + 1) ^ 8 * ((ePhiS n β).size + 1) ^ 2 ≤ c * (n + 1) ^ 8 * (n * sb + 2) ^ 2 :=
    fun c => by gcongr
  have := h8 384
  have := h8 576
  omega

/-! ### The costed SELECT -/

/-- **The costed species SELECT stage**: `[σ₊]` for `n ≥ 1`. -/
def candidatesCS : {n : ℕ} → Mat n → Costed (List (Equiv.Perm (Fin n)))
  | 0, _ => pure []
  | m + 1, B' =>
    tick (2 * (m + 1) * (m + 1)) >>= fun _ =>
    SelC.lambdaOrderC (signMatrixS B') 0 >>= fun o0 =>
    perronSignCS B' o0 0 >>= fun s =>
    SelC.perronExtC (signMatrixS B') o0 s >>= fun σ => pure [σ]

/-- **`candidatesCS` computes `candidatesS`.** -/
theorem val_candidatesCS (B' : Mat n) : (candidatesCS B').val = candidatesS B' := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [candidatesCS, val_bind, val_pure, (SelC.lambdaOrderC_spec _ 0).1, val_perronSignCS,
      (SelC.perronExtC_spec _ _ _).1]
    rfl

/-- The steps of SELECT. -/
def SelPS (n s sb : ℕ) : ℕ := 2 * n * n + SelC.lamP n + psPS n s sb + SelC.extP n

theorem cost_candidatesCS_le' (B' : Mat n) :
    (candidatesCS B').cost ≤ SelPS n (Nat.size (maxAbs B')) (Nat.size (DecideW.betaW B')) := by
  cases n with
  | zero => simp [candidatesCS]
  | succ m =>
    simp only [candidatesCS, cost_bind, cost_pure, cost_tick, add_zero]
    have h1 := (SelC.lambdaOrderC_spec (signMatrixS B') 0).2
    have h2 := cost_perronSignCS_le_psPS B' (SelC.lambdaOrderC (signMatrixS B') 0).val 0
    have h3 := (SelC.perronExtC_spec (signMatrixS B') (SelC.lambdaOrderC (signMatrixS B') 0).val
      (perronSignCS B' (SelC.lambdaOrderC (signMatrixS B') 0).val 0).val).2
    unfold SelPS; omega

open SkewUG.AccS in
/-- **SELECT is polynomial**: `≤ 10¹⁶ · Z³²` for every `Z ≥ n + size (maxAbs B') + 3`. -/
theorem cost_candidatesCS_le (B' : Mat n) {Z : ℕ} (hZ : n + Nat.size (maxAbs B') + 3 ≤ Z) :
    (candidatesCS B').cost ≤ 10 ^ 16 * Z ^ 32 := by
  refine (cost_candidatesCS_le' B').trans ?_
  set s := Nat.size (maxAbs B')
  set sb := Nat.size (DecideW.betaW B')
  have hsb : sb ≤ s + 1 := DecideW.size_betaW_le B'
  have hZ1 : 1 ≤ Z := by omega
  have hnZ : n + 2 ≤ Z := by omega
  have hsZ : sb + 1 ≤ Z := by omega
  have hs : s ≤ Z := by omega
  -- one exact sign
  have hsig : sigPS n s sb ≤ 10 ^ 15 * Z ^ 30 := by
    unfold sigPS
    have pa : PB Z (n * (sb + 1) + 1) 2 2 := by
      have := ((pb_var hZ1 (show n ≤ Z by omega)).mul (pb_var hZ1 hsZ)).add
        (pb_w hZ1 (PB.const 1) (by norm_num : 0 ≤ 2))
      exact this
    have pl : PB Z n 18 2 := (pb_var hZ1 (show n ≤ Z by omega)).mono hZ1 (by norm_num) (by norm_num)
    have pm : PB Z (1 * n - 1 + 1) 2 2 :=
      (pb_var hZ1 (show 1 * n - 1 + 1 ≤ Z by omega)).mono hZ1 (by norm_num) (by norm_num)
    have pc : PB Z (cZS n s sb) 9180 6 := by
      unfold PB cZS
      have h1 : (n + s) * n ≤ Z ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h2 : n * (n * sb + n + 2) ≤ 4 * Z ^ 3 := by
        have e : n * sb + n + 2 ≤ 4 * Z ^ 2 := by
          have : n * (sb + 1) ≤ Z * Z := Nat.mul_le_mul (by omega) hsZ
          have hZ2 : Z ≤ Z * Z := Nat.le_mul_of_pos_left Z hZ1
          rw [sq]; nlinarith
        calc n * (n * sb + n + 2) ≤ Z * (4 * Z ^ 2) := Nat.mul_le_mul (by omega) e
          _ = 4 * Z ^ 3 := by ring
      have p1 : Z ≤ Z ^ 6 := by
        calc Z = Z ^ 1 := (pow_one Z).symm
          _ ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
      have p2 : Z ^ 2 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
      have p3 : Z ^ 3 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
      omega
    exact sigBq_le_of (q := 1) hZ1 hnZ (by omega) pa pl pm pc
  -- the rest
  have hn1 : n + 1 ≤ Z := by omega
  have hlam := SelC.lamP_le n
  have hext := SelC.extP_le n
  unfold SelPS psPS cPreS SelC.ciTick SelC.rowTick SelC.adjTick SelC.zTick
  generalize sigPS n s sb = σ at hsig ⊢
  have hN8 : (n + 1) ^ 8 ≤ Z ^ 8 := Nat.pow_le_pow_left hn1 8
  have hN4 : (n + 1) ^ 4 ≤ Z ^ 4 := Nat.pow_le_pow_left hn1 4
  have hE : (n * sb + 2) ^ 2 ≤ Z ^ 4 := by
    have : n * sb + 2 ≤ Z ^ 2 := by
      have : n * sb ≤ (Z - 2) * Z := Nat.mul_le_mul (by omega) (by omega)
      rw [sq]
      have : (Z - 2) * Z + 2 ≤ Z * Z := by
        rcases Nat.lt_or_ge Z 2 with h | h
        · omega
        · obtain ⟨k, rfl⟩ : ∃ k, Z = k + 2 := ⟨Z - 2, by omega⟩
          simp only [Nat.add_sub_cancel]; nlinarith
      omega
    calc (n * sb + 2) ^ 2 ≤ (Z ^ 2) ^ 2 := Nat.pow_le_pow_left this 2
      _ = Z ^ 4 := by ring
  have hnZ' : n ≤ Z := by omega
  -- monomials in `n` are at most the same powers of `Z`
  have m2 : n * n ≤ Z ^ 2 := by rw [sq]; exact Nat.mul_le_mul hnZ' hnZ'
  have m3 : n * n * n ≤ Z ^ 3 := by
    calc n * n * n ≤ Z * Z * Z := Nat.mul_le_mul (Nat.mul_le_mul hnZ' hnZ') hnZ'
      _ = Z ^ 3 := by ring
  have m4 : n * (2 * n * n * n) ≤ 2 * Z ^ 4 := by
    calc n * (2 * n * n * n) ≤ Z * (2 * Z * Z * Z) := by gcongr
      _ = 2 * Z ^ 4 := by ring
  have m3' : n * (n * n) ≤ Z ^ 3 := by
    calc n * (n * n) ≤ Z * (Z * Z) := by gcongr
      _ = Z ^ 3 := by ring
  have hσn : n * (n * (n * (2 * n + 1) + σ)) ≤ 3 * Z ^ 4 + Z ^ 2 * σ := by
    have : n * (n * (n * (2 * n + 1) + σ)) = n * n * (n * (2 * n + 1)) + n * n * σ := by ring
    rw [this]
    have a1 : n * n * (n * (2 * n + 1)) ≤ 3 * Z ^ 4 := by
      calc n * n * (n * (2 * n + 1)) ≤ Z * Z * (Z * (2 * Z + Z)) := by
            gcongr
        _ = 3 * Z ^ 4 := by ring
    have a2 : n * n * σ ≤ Z ^ 2 * σ := Nat.mul_le_mul_right σ m2
    omega
  have hσz : n * (n * (4 * n + 1) + σ) ≤ 5 * Z ^ 3 + Z * σ := by
    have : n * (n * (4 * n + 1) + σ) = n * (n * (4 * n + 1)) + n * σ := by ring
    rw [this]
    have a1 : n * (n * (4 * n + 1)) ≤ 5 * Z ^ 3 := by
      calc n * (n * (4 * n + 1)) ≤ Z * (Z * (4 * Z + Z)) := by gcongr
        _ = 5 * Z ^ 3 := by ring
    have a2 : n * σ ≤ Z * σ := Nat.mul_le_mul_right σ hnZ'
    omega
  have hZσ : Z ^ 2 * σ ≤ 10 ^ 15 * Z ^ 32 := by
    calc Z ^ 2 * σ ≤ Z ^ 2 * (10 ^ 15 * Z ^ 30) := Nat.mul_le_mul_left _ hsig
      _ = 10 ^ 15 * Z ^ 32 := by ring
  have hZσ' : Z * σ ≤ 10 ^ 15 * Z ^ 32 := by
    calc Z * σ ≤ Z ^ 2 * σ := Nat.mul_le_mul_right σ (by rw [sq]; exact Nat.le_mul_of_pos_left Z hZ1)
      _ ≤ _ := hZσ
  have q8 : 384 * (n + 1) ^ 8 * (n * sb + 2) ^ 2 ≤ 384 * Z ^ 12 := by
    calc 384 * (n + 1) ^ 8 * (n * sb + 2) ^ 2 ≤ 384 * Z ^ 8 * Z ^ 4 := by gcongr
      _ = 384 * Z ^ 12 := by ring
  have q8' : 576 * (n + 1) ^ 8 * (n * sb + 2) ^ 2 ≤ 576 * Z ^ 12 := by
    calc 576 * (n + 1) ^ 8 * (n * sb + 2) ^ 2 ≤ 576 * Z ^ 8 * Z ^ 4 := by gcongr
      _ = 576 * Z ^ 12 := by ring
  have e1 : 2 * n * n ≤ 2 * Z ^ 2 := by
    calc 2 * n * n ≤ 2 * Z * Z := by gcongr
      _ = 2 * Z ^ 2 := by ring
  have f1 : 2 * n * n * n ≤ 2 * Z ^ 3 := by
    calc 2 * n * n * n ≤ 2 * Z * Z * Z := by gcongr
      _ = 2 * Z ^ 3 := by ring
  have w : ∀ k ≤ 32, Z ^ k ≤ Z ^ 32 := fun k hk => Nat.pow_le_pow_right hZ1 hk
  have w2 := w 2 (by norm_num); have w3 := w 3 (by norm_num); have w4 := w 4 (by norm_num)
  have w8 := w 8 (by norm_num); have w12 := w 12 (by norm_num)
  have w1 : Z ≤ Z ^ 32 := by simpa using w 1 (by norm_num)
  have w0 : 1 ≤ Z ^ 32 := Nat.one_le_pow _ _ hZ1
  have hZ8 : (n + 1) ^ 8 ≤ Z ^ 32 := hN8.trans w8
  have hZ4 : (n + 1) ^ 4 ≤ Z ^ 32 := hN4.trans w4
  omega

end QuiverMutation.SkewFinal

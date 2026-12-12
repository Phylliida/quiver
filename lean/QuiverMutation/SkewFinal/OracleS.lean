import QuiverMutation.SkewUG.AccelCertS
import QuiverMutation.SkewUG.AccelGoodPolyS
import QuiverMutation.DecideWildCost
import QuiverMutation.SkewSel.SelectStageS

/-!
# The exact oracle of the species grid functional (M5, piece 1)

At an order `σ` of a skew-symmetrizable `B'`, the Coxeter matrix `Φ = coxeterAtS B' σ` is an integer matrix
computed from `B'` alone. The raw exact oracle of the grid functional `σs · ψ_j`,
`ψ_j = Exact.psiF (adjC Φ) r₊ r₋ ε (2n+1) j t`, is the library `DecideW.rawO` with the characteristic polynomial
`berk n Φ`, the adjugate data `adjC n Φ` and the bracket `[0, SbS n β]`, `SbS n β = n (1+β)ⁿ + 1`
(`β ≥ |B'|`). It has no hypotheses.

* `exists_oracleS`: if `Φ` is integrally conjugate to `coxeter B⁰` (connected wild upper labelled `B⁰` with
  spectral data `sd`, `t^{2n+1} = ρ`), the raw oracle is the raw part of an exact oracle of `σs ψ_j`
  (`Exact.mkOracle` with the inputs `SkewSel.seed_oracle_inputsS`).
* `cost_rawO_linS`, `cost_rawO_quadS`: on vectors with entries `≤ VS n β D` (the query bound of the input-frame
  ACCEL-R, `SkewUG.AccS.VaccS`) every query costs at most `CoWS n β D`.
* `CoWS_le`: `CoWS n β D ≤ 10¹⁴ · Z³⁰`, `Z = n + size β + size D + 3`.
-/

namespace QuiverMutation.SkewFinal

open Matrix Polynomial QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP QuiverMutation.SkewSel

variable {n : ℕ}

/-! ### Parameters -/

/-- The entry bound `(1+β)ⁿ` of `Φ = coxeterAtS B' σ`. -/
def ePhiS (n β : ℕ) : ℕ := (1 + β) ^ n

/-- The oracle's bracket bound `S ≥ rowS Φ`. -/
def SbS (n β : ℕ) : ℕ := n * ePhiS n β + 1

/-- The entry bound of the adjugate data of `Φ`. -/
def betaBS (n β : ℕ) : ℕ := (2 * (n + 1) * (ePhiS n β + 1)) ^ n

/-- The entry bound of the vectors queried by the input-frame ACCEL-R. -/
def VS (n β D : ℕ) : ℕ := SkewUG.AccS.VaccS n (SkewUG.AccS.aS β D) (BnCS n β D)

/-- The norm bound of the query polynomials. -/
def lamWS (n β D : ℕ) : ℕ := 3 * Exact.gW n n (VS n β D) (betaBS n β) ^ 2

/-- **The charge of one oracle query.** -/
def CoWS (n β D : ℕ) : ℕ :=
  Exact.signCostB n (DecideW.qW n) (SbS n β : ℚ) 0 (SbS n β : ℚ) (DecideW.qW n * n - 1) (DecideW.ellW n)
    (lamWS n β D)

/-! ### Entry bounds -/

lemma length_adjCS (A : Mat n) : (LinAlg.adjC n A).val.length = n := by
  rw [LinAlg.val_adjC]; simp

section Bounds

variable {B' : Mat n} {β : ℕ} (hβ : ∀ i j, |B' i j| ≤ β)
include hβ

lemma abs_relabel_le (σ : Equiv.Perm (Fin n)) (i j : Fin n) : |relabel σ B' i j| ≤ β := by
  rw [relabel_apply]; exact hβ _ _

/-- The entries of `Φ = coxeterAtS B' σ` are at most `(1+β)ⁿ`. -/
lemma abs_coxeterAtS_le (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    |coxeterAtS B' σ i j| ≤ (ePhiS n β : ℤ) := by
  have h := coxUnitS_abs_le (abs_relabel_le hβ σ) i j
  unfold coxeterAtS; unfold ePhiS; push_cast; exact h

lemma rowsum_coxeterAtS_le (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    ∑ l, (|coxeterAtS B' σ k l| : ℝ) ≤ (n * ePhiS n β : ℕ) := by
  calc ∑ l, (|coxeterAtS B' σ k l| : ℝ) ≤ ∑ _l : Fin n, (ePhiS n β : ℝ) :=
        Finset.sum_le_sum fun l _ => by exact_mod_cast abs_coxeterAtS_le hβ σ k l
    _ = (n * ePhiS n β : ℕ) := by simp

lemma rowS_coxeterAtS_le (σ : Equiv.Perm (Fin n)) : rowS (coxeterAtS B' σ) ≤ SbS n β := by
  unfold rowS SbS
  have : (Finset.univ.sup fun k => ∑ l, (coxeterAtS B' σ k l).natAbs) ≤ n * ePhiS n β := by
    refine Finset.sup_le fun k _ => ?_
    have h := rowsum_coxeterAtS_le hβ σ k
    have e : ∑ l, (|coxeterAtS B' σ k l| : ℝ) = ((∑ l, (coxeterAtS B' σ k l).natAbs : ℕ) : ℝ) := by
      push_cast; refine Finset.sum_congr rfl fun l _ => ?_
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [e] at h; exact_mod_cast h
  omega

/-- The entries of the adjugate data of `Φ` are at most `betaBS n β`. -/
lemma abs_adjC_leS (σ : Equiv.Perm (Fin n)) (k : ℕ) (r a : Fin n) :
    |((LinAlg.adjC n (coxeterAtS B' σ)).val.getD k 0) r a| ≤ (betaBS n β : ℤ) := by
  rw [LinAlg.val_adjC]
  by_cases hk : k < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp only [List.getElem_map, List.getElem_range]
    have := LinAlg.abs_adjCoeff_le_nat (A := coxeterAtS B' σ) (E := ePhiS n β)
      (fun i j => abs_coxeterAtS_le hβ σ i j) k r a
    simpa [Fintype.card_fin, betaBS] using this
  · rw [List.getD_eq_default _ _ (by simpa using hk)]
    simp

end Bounds

/-! ### The exact oracle -/

/-- **An exact oracle of the species grid functional** whose raw part is `DecideW.rawO`. -/
theorem exists_oracleS {B0 : Mat n} (sd : SpectralData B0) {B' L : Mat n} {σ : Equiv.Perm (Fin n)}
    (hdetL : IsUnit L.det) (hcox : coxeter B0 * L = L * coxeterAtS B' σ) {β : ℕ} (hβ : ∀ i j, |B' i j| ≤ β)
    {t : ℝ} (ht : 0 < t) (htq : t ^ (2 * n + 1) = sd.ρ) (rp rm : Fin n) {sg ε : ℤ}
    (hsg : sg = 1 ∨ sg = -1) (j : ℕ) :
    ∃ O' : Accel.Oracle ((sg : ℝ) • Exact.psiF (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm ε (2 * n + 1) j t),
      O'.toRawO = DecideW.rawO (LinAlg.berk n (coxeterAtS B' σ)) (SbS n β) (LinAlg.adjC n (coxeterAtS B' σ)).val
        rp rm sg ε j := by
  set Φ := coxeterAtS B' σ with hΦ
  obtain ⟨hmon, hdeg, hroot, hdom, ⟨w, hw0, hw⟩, -, hc, htS⟩ :=
    seed_oracle_inputsS sd hdetL hcox (q := 2 * n + 1) (by omega) htq
  have hrow := rowS_coxeterAtS_le hβ σ
  have hSb1 : (1 : ℚ) ≤ ((SbS n β : ℕ) : ℚ) := by
    have : 1 ≤ SbS n β := by unfold SbS; omega
    exact_mod_cast this
  have hrowR : ((rowS Φ : ℚ) : ℝ) ≤ (((SbS n β : ℕ) : ℚ) : ℝ) := by exact_mod_cast hrow
  have hc' : ∀ k, ∑ l, (|Φ k l| : ℝ) ≤ (((SbS n β : ℕ) : ℚ) : ℝ) := fun k => (hc k).trans hrowR
  have hhi : t < (((SbS n β : ℕ) : ℚ) : ℝ) := lt_of_lt_of_le htS hrowR
  have htq' : t ^ DecideW.qW n = sd.ρ := htq
  set O0 := Exact.mkOracle (LinAlg.berk n Φ) n (DecideW.qW n) ((SbS n β : ℕ) : ℚ) 0 ((SbS n β : ℕ) : ℚ)
    (LinAlg.adjC n Φ).val rp rm ε j (t := t) (by unfold DecideW.qW; omega) hmon hdeg hroot hdom ht htq' Φ hw0 hw
    hSb1 hc' le_rfl (by simp [ht.le]) hhi le_rfl with hO0
  obtain ⟨O', hO'⟩ := DecideW.exists_oracle O0 rfl hsg
  exact ⟨O', hO'⟩

/-! ### The cost of one query -/

section Cost

variable {B' : Mat n} {β : ℕ} (hβ : ∀ i j, |B' i j| ≤ β) (σ : Equiv.Perm (Fin n)) {D : ℕ}
  {rp rm : Fin n} {sg ε : ℤ} {j : ℕ} (hε : |ε| ≤ 1) (hj : j ≤ 2 * n)

lemma SbS_one (n β : ℕ) : (1 : ℚ) ≤ (SbS n β : ℚ) := by
  have : 1 ≤ SbS n β := by unfold SbS; omega
  exact_mod_cast this

include hβ hε hj in
lemma cost_rawO_linS (v : Vec n) (hv : Accel.Small (VS n β D) v) :
    ((DecideW.rawO (LinAlg.berk n (coxeterAtS B' σ)) (SbS n β) (LinAlg.adjC n (coxeterAtS B' σ)).val
      rp rm sg ε j).lin v).cost ≤ CoWS n β D := by
  have key : Exact.signCost n (DecideW.qW n) (SbS n β : ℚ) 0 (SbS n β : ℚ) (DecideW.qW n * n - 1)
      (Exact.Gv (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm ε (DecideW.qW n) j v) ≤ CoWS n β D := by
    refine Exact.signCost_le _ _ _ _ (SbS_one n β) (by positivity) ?_ ?_
    · refine (Exact.Gv_length _ _ _ _ _ _ _).trans ?_
      rw [length_adjCS]
      have := DecideW.Nsh_le (len := n) (q := DecideW.qW n) hj
      unfold DecideW.ellW; omega
    · have h := Exact.Gv_lnorm (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm ε (DecideW.qW n) j hv
        (fun k r a => abs_adjC_leS hβ σ k r a) hε
      rw [length_adjCS] at h
      refine h.trans ?_
      unfold lamWS
      rcases Nat.eq_zero_or_pos (Exact.gW n n (VS n β D) (betaBS n β)) with h0 | h0
      · simp [h0]
      · have : (1 : ℤ) ≤ Exact.gW n n (VS n β D) (betaBS n β) := by exact_mod_cast h0
        push_cast; nlinarith
  unfold DecideW.rawO
  split_ifs
  · exact key
  · exact key

include hβ hε hj in
lemma cost_rawO_quadS (x y a b : Vec n) (hx : Accel.Small (VS n β D) x) (hy : Accel.Small (VS n β D) y)
    (ha : Accel.Small (VS n β D) a) (hb : Accel.Small (VS n β D) b) :
    ((DecideW.rawO (LinAlg.berk n (coxeterAtS B' σ)) (SbS n β) (LinAlg.adjC n (coxeterAtS B' σ)).val
      rp rm sg ε j).quad x y a b).cost ≤ CoWS n β D := by
  have key : Exact.signCost n (DecideW.qW n) (SbS n β : ℚ) 0 (SbS n β : ℚ) (DecideW.qW n * n - 1)
      (Exact.Gquad (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm ε (DecideW.qW n) j x y a b) ≤ CoWS n β D := by
    refine Exact.signCost_le _ _ _ _ (SbS_one n β) (by positivity) ?_ ?_
    · refine (Exact.Gquad_length _ _ _ _ _ _ _ _ _ _).trans ?_
      rw [length_adjCS]
      have := DecideW.Nsh_le (len := n) (q := DecideW.qW n) hj
      unfold DecideW.ellW; omega
    · have h := Exact.Gquad_lnorm (LinAlg.adjC n (coxeterAtS B' σ)).val rp rm ε (DecideW.qW n) j hx hy ha hb
        (fun k r a => abs_adjC_leS hβ σ k r a) hε
      rw [length_adjCS] at h
      unfold lamWS; push_cast; exact h
  unfold DecideW.rawO
  split_ifs
  · exact key
  · exact key

end Cost

/-! ### The closed bound of the charge -/

lemma size_le_of_le_two_pow' {x e : ℕ} (h : x ≤ 2 ^ e) : x.size ≤ e + 1 :=
  Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self e)))

/-- The bound of `signCostB d q S 0 S m ℓ λ` for `S ≤ 2^a`, `λ ≤ 2^c` (`SelC.sigB` with a general `q`). -/
def sigBq (d q ℓ m a c : ℕ) : ℕ :=
  (a + 2 + ℓ + (m + 1) * (c + a * ℓ) + 3) * (d + 2) ^ 2 *
      (q * (d + 1) * (a + 2 + ℓ + (m + 1) * (c + a * ℓ) + a + c + 6)) ^ 2 +
    (ℓ + 1) ^ 2 * (ℓ * (a + 2 + ℓ + (m + 1) * (c + a * ℓ) + a + c + 6)) ^ 2

lemma signCostB_le_sigBq (d q ℓ m : ℕ) {S lam a c : ℕ} (hS : S ≤ 2 ^ a) (hlam : lam ≤ 2 ^ c) :
    Exact.signCostB d q (S : ℚ) 0 (S : ℚ) m ℓ lam ≤ sigBq d q ℓ m a c := by
  have hceil : ⌈((S : ℚ) - 0) * 4 * ℓ * (((lam : ℚ) * (S : ℚ) ^ ℓ) * ((lam : ℚ) * (S : ℚ) ^ ℓ) ^ m)⌉.toNat =
      S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m) := by
    have : ((S : ℚ) - 0) * 4 * ℓ * (((lam : ℚ) * (S : ℚ) ^ ℓ) * ((lam : ℚ) * (S : ℚ) ^ ℓ) ^ m) =
        ((S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m) : ℕ) : ℚ) := by push_cast; ring
    rw [this, Int.ceil_natCast, Int.toNat_natCast]
  have hS' : ⌈(S : ℚ)⌉.toNat = S := by rw [Int.ceil_natCast, Int.toNat_natCast]
  have hQ : S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m) ≤ 2 ^ (a + 2 + ℓ + (m + 1) * (c + a * ℓ)) := by
    have hl : ℓ ≤ 2 ^ ℓ := Nat.lt_two_pow_self.le
    calc S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m)
        ≤ 2 ^ a * 2 ^ 2 * 2 ^ ℓ * ((2 ^ c * (2 ^ a) ^ ℓ) * (2 ^ c * (2 ^ a) ^ ℓ) ^ m) := by gcongr; norm_num
      _ = 2 ^ (a + 2 + ℓ + (m + 1) * (c + a * ℓ)) := by ring
  have hk := size_le_of_le_two_pow' hQ
  have hsS := size_le_of_le_two_pow' hS
  have hsl := size_le_of_le_two_pow' hlam
  unfold Exact.signCostB sigBq
  simp only [hceil, hS']
  set e := a + 2 + ℓ + (m + 1) * (c + a * ℓ)
  have hb : Nat.size (S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m)) + 1 + S.size + lam.size + 2 ≤
      e + a + c + 6 := by omega
  have hk1 : Nat.size (S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m)) + 1 + 1 ≤ e + 3 := by omega
  gcongr

/-- `1 + β ≤ 2^(size β)`. -/
lemma one_add_le_two_pow_size (β : ℕ) : 1 + β ≤ 2 ^ Nat.size β := by
  have := Nat.lt_size_self β; omega

lemma ePhiS_le (n β : ℕ) : ePhiS n β ≤ 2 ^ (n * Nat.size β) := by
  unfold ePhiS
  calc (1 + β) ^ n ≤ (2 ^ Nat.size β) ^ n := Nat.pow_le_pow_left (one_add_le_two_pow_size β) n
    _ = 2 ^ (n * Nat.size β) := by rw [← pow_mul, mul_comm]

lemma SbS_le (n β : ℕ) : SbS n β ≤ 2 ^ (n * (Nat.size β + 1) + 1) := by
  have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h1 : n * ePhiS n β ≤ 2 ^ (n * (Nat.size β + 1)) := by
    calc n * ePhiS n β ≤ 2 ^ n * 2 ^ (n * Nat.size β) := Nat.mul_le_mul hn (ePhiS_le n β)
      _ = 2 ^ (n * (Nat.size β + 1)) := by rw [← pow_add]; ring_nf
  have h2 : 1 ≤ 2 ^ (n * (Nat.size β + 1)) := Nat.one_le_two_pow
  unfold SbS; rw [pow_succ]; omega

lemma betaBS_le (n β : ℕ) : betaBS n β ≤ 2 ^ (n * (n * Nat.size β + n + 2)) := by
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have he : ePhiS n β + 1 ≤ 2 ^ (n * Nat.size β + 1) := by
    have := ePhiS_le n β
    have : 1 ≤ 2 ^ (n * Nat.size β) := Nat.one_le_two_pow
    rw [pow_succ]; omega
  unfold betaBS
  calc (2 * (n + 1) * (ePhiS n β + 1)) ^ n ≤ (2 ^ 1 * 2 ^ n * 2 ^ (n * Nat.size β + 1)) ^ n := by
        gcongr; norm_num
    _ = 2 ^ (n * (n * Nat.size β + n + 2)) := by simp only [← pow_add, ← pow_mul]; congr 1; ring

lemma VS_le (n β D : ℕ) : VS n β D ≤ 2 ^ (4584 * (n + 1) ^ 5 * (Nat.size β + Nat.size D + 1)) :=
  (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by norm_num) (SkewUG.AccS.size_VaccS (n := n) (β := β) (D := D)))

/-- The exponent of the norm bound `λ`. -/
def cExp (n β D : ℕ) : ℕ :=
  2 + 2 * (2 * n + 1 + 4584 * (n + 1) ^ 5 * (Nat.size β + Nat.size D + 1) + n * (n * Nat.size β + n + 2))

lemma lamWS_le (n β D : ℕ) : lamWS n β D ≤ 2 ^ cExp n β D := by
  have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h2n : 2 * n ≤ 2 ^ (n + 1) := by rw [pow_succ]; omega
  set v := 4584 * (n + 1) ^ 5 * (Nat.size β + Nat.size D + 1)
  set b := n * (n * Nat.size β + n + 2)
  have hg : Exact.gW n n (VS n β D) (betaBS n β) ≤ 2 ^ (2 * n + 1 + v + b) := by
    unfold Exact.gW
    calc 2 * n * (n * VS n β D * betaBS n β) ≤ 2 ^ (n + 1) * (2 ^ n * 2 ^ v * 2 ^ b) := by
          gcongr
          · exact VS_le n β D
          · exact betaBS_le n β
      _ = 2 ^ (2 * n + 1 + v + b) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  unfold lamWS cExp
  calc 3 * Exact.gW n n (VS n β D) (betaBS n β) ^ 2 ≤ 2 ^ 2 * (2 ^ (2 * n + 1 + v + b)) ^ 2 := by
        gcongr; norm_num
    _ = 2 ^ (2 + 2 * (2 * n + 1 + v + b)) := by rw [← pow_mul, ← pow_add]; ring_nf

section Poly

set_option linter.unusedSectionVars false

open SkewUG.AccS

variable {Z : ℕ} (hZ : 1 ≤ Z)
include hZ

lemma pb_sq {X c k : ℕ} (h : PB Z X c k) : PB Z (X ^ 2) (c * c) (k + k) := by
  rw [sq]; exact h.mul h

lemma pb_le {X Y c k : ℕ} (h : X ≤ Y) (hY : PB Z Y c k) : PB Z X c k := h.trans hY

lemma pb_w {X c k k' : ℕ} (h : PB Z X c k) (hk : k ≤ k') : PB Z X c k' := h.mono hZ le_rfl hk

lemma pb_var {X : ℕ} (h : X ≤ Z) : PB Z X 1 1 := by unfold PB; simpa using h

end Poly

open SkewUG.AccS in
/-- **The closed bound of `sigBq`** for parameters of the sizes met in the decider. -/
theorem sigBq_le_of {Z d q ℓ m a c : ℕ} (hZ : 1 ≤ Z) (hd : d + 2 ≤ Z) (hq : q ≤ 2 * Z)
    (pa : PB Z a 2 2) (pl : PB Z ℓ 18 2) (pm : PB Z (m + 1) 2 2) (pc : PB Z c 9180 6) :
    sigBq d q ℓ m a c ≤ 10 ^ 15 * Z ^ 30 := by
  have pN2 : PB Z (d + 2) 1 1 := pb_var hZ hd
  have pN1 : PB Z (d + 1) 1 1 := pb_var hZ (by omega)
  have pq : PB Z q 2 1 := by unfold PB; rw [pow_one]; exact hq
  have pAL : PB Z (a * ℓ) 36 4 := pa.mul pl
  have pCAL : PB Z (c + a * ℓ) 9216 6 := pc.add (pb_w hZ pAL (by norm_num : 4 ≤ 6))
  have pMC : PB Z ((m + 1) * (c + a * ℓ)) 18432 8 := pm.mul pCAL
  have pe : PB Z (a + 2 + ℓ + (m + 1) * (c + a * ℓ)) 18454 8 := by
    have := ((pb_w hZ pa (by norm_num : 2 ≤ 8)).add (pb_w hZ (PB.const 2) (by norm_num : 0 ≤ 8))).add
      (pb_w hZ pl (by norm_num : 2 ≤ 8)) |>.add pMC
    exact this
  have pe3 : PB Z (a + 2 + ℓ + (m + 1) * (c + a * ℓ) + 3) 18457 8 :=
    pe.add (pb_w hZ (PB.const 3) (by norm_num : 0 ≤ 8))
  have pE : PB Z (a + 2 + ℓ + (m + 1) * (c + a * ℓ) + a + c + 6) 27642 8 := by
    have := ((pe.add (pb_w hZ pa (by norm_num : 2 ≤ 8))).add (pb_w hZ pc (by norm_num : 6 ≤ 8))).add
      (pb_w hZ (PB.const 6) (by norm_num : 0 ≤ 8))
    exact this
  have t1 : PB Z ((a + 2 + ℓ + (m + 1) * (c + a * ℓ) + 3) * (d + 2) ^ 2 *
      (q * (d + 1) * (a + 2 + ℓ + (m + 1) * (c + a * ℓ) + a + c + 6)) ^ 2) _ _ :=
    (pe3.mul (pb_sq hZ pN2)).mul (pb_sq hZ ((pq.mul pN1).mul pE))
  have t2 : PB Z ((ℓ + 1) ^ 2 * (ℓ * (a + 2 + ℓ + (m + 1) * (c + a * ℓ) + a + c + 6)) ^ 2) _ _ :=
    (pb_sq hZ (pl.add (pb_w hZ (PB.const 1) (by norm_num : 0 ≤ 2)))).mul (pb_sq hZ (pl.mul pE))
  have t := (t1.mono hZ le_rfl (le_refl 30)).add (t2.mono hZ le_rfl (by norm_num : 24 ≤ 30))
  unfold sigBq
  exact t.mono hZ (by norm_num) le_rfl

/-- **The charge of one oracle query is polynomial**: `CoWS n β D ≤ 10¹⁵ · Z³⁰`,
`Z = n + size β + size D + 3`. -/
theorem CoWS_le (n β D : ℕ) : CoWS n β D ≤ 10 ^ 15 * (n + Nat.size β + Nat.size D + 3) ^ 30 := by
  open SkewUG.AccS in
  obtain ⟨Z, hZdef⟩ : ∃ Z, Z = n + Nat.size β + Nat.size D + 3 := ⟨_, rfl⟩
  rw [← hZdef]
  have hZ : 1 ≤ Z := by omega
  have hnZ : n ≤ Z := by omega
  have hn1 : n + 1 ≤ Z := by omega
  have hn2 : n + 2 ≤ Z := by omega
  have hsβ : Nat.size β + 1 ≤ Z := by omega
  have hs : Nat.size β + Nat.size D + 1 ≤ Z := by omega
  have h1 := signCostB_le_sigBq n (DecideW.qW n) (DecideW.ellW n) (DecideW.qW n * n - 1) (SbS_le n β)
    (lamWS_le n β D)
  refine (show CoWS n β D ≤ _ from h1).trans ?_
  -- the pieces
  have pN : PB Z n 1 1 := pb_var hZ hnZ
  have pN1 : PB Z (n + 1) 1 1 := pb_var hZ hn1
  have pN2 : PB Z (n + 2) 1 1 := pb_var hZ hn2
  have pSβ : PB Z (Nat.size β + 1) 1 1 := pb_var hZ hsβ
  have pq : PB Z (DecideW.qW n) 2 1 := by unfold PB DecideW.qW; rw [pow_one]; omega
  have pa : PB Z (n * (Nat.size β + 1) + 1) 2 2 := by
    have := (pN.mul pSβ).add (pb_w hZ (PB.const 1) (by norm_num : 0 ≤ 2))
    exact this
  have pl : PB Z (DecideW.ellW n) 18 2 := by
    unfold DecideW.ellW Exact.Nsh
    have e1 : n - 1 ≤ Z := by omega
    have h1 : PB Z (DecideW.qW n * (n - 1)) 2 2 := pq.mul (pb_var hZ e1)
    have h2 : PB Z (2 * n) 2 1 := by unfold PB; rw [pow_one]; omega
    have h3 := (h1.add (pb_w hZ h2 (by norm_num : 1 ≤ 2)))
    have h4 : PB Z (4 * (DecideW.qW n * (n - 1) + 2 * n)) (4 * (2 + 2)) 2 := (PB.const 4).mul h3
    have h5 := h4.add (pb_w hZ (PB.const 2) (by norm_num : 0 ≤ 2))
    exact h5
  have pm : PB Z (DecideW.qW n * n - 1 + 1) 2 2 := by
    have h1 : PB Z (DecideW.qW n * n) 2 2 := pq.mul pN
    unfold PB at h1 ⊢
    have : 1 ≤ 2 * Z ^ 2 := by have := Nat.one_le_pow 2 Z hZ; omega
    omega
  have pc : PB Z (cExp n β D) 9180 6 := by
    unfold cExp
    have hv : PB Z (4584 * (n + 1) ^ 5 * (Nat.size β + Nat.size D + 1)) 4584 6 := by
      unfold PB
      calc 4584 * (n + 1) ^ 5 * (Nat.size β + Nat.size D + 1) ≤ 4584 * Z ^ 5 * Z := by gcongr
        _ = 4584 * Z ^ 6 := by ring
    have hb : PB Z (n * (n * Nat.size β + n + 2)) 2 3 := by
      have h1 : PB Z (n * Nat.size β + n + 2) 2 2 := by
        have := (pN.mul pSβ).add (pb_w hZ (PB.const 2) (by norm_num : 0 ≤ 2))
        unfold PB at this ⊢
        have e : n * Nat.size β + n + 2 = n * (Nat.size β + 1) + 2 := by ring
        rw [e]; nlinarith [Nat.one_le_pow 2 Z hZ]
      have := pN.mul h1
      exact this
    have h2n : PB Z (2 * n + 1) 3 1 := by unfold PB; rw [pow_one]; omega
    have hs := ((pb_w hZ h2n (by norm_num : 1 ≤ 6)).add hv).add (pb_w hZ hb (by norm_num : 3 ≤ 6))
    have h2 := (PB.const 2).mul hs
    have h3 := (pb_w hZ (PB.const 2) (by norm_num : 0 ≤ 6)).add h2
    exact h3.mono hZ (by norm_num) le_rfl
  have hq : DecideW.qW n ≤ 2 * Z := by unfold DecideW.qW; omega
  exact sigBq_le_of (q := DecideW.qW n) hZ hn2 hq pa pl pm pc

end QuiverMutation.SkewFinal

import QuiverMutation.E2E.A_Comp
import QuiverMutation.E2E.A_CacheFinal

/-!
# E2E (A7): the components factor of `decidePolyN4`: `Z⁴⁸ → Z⁴⁷`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A7). The procedure `decidePolyN4` (`A_CacheFinal.lean`) is unchanged; only
its cost bound is sharpened. `cost_decidePolyN4_sharp` bounded each of the `≤ n` components by the cost of the
largest one (`4(2n+1)` cached runs), giving `n · 8Z · run = Z⁴⁸`. But the choice count `4(2nᵢ+1)` of a component
depends only on its own size `nᵢ`, and `Σᵢ (2nᵢ+1) ≤ 3n`.

* `decideCompN4_eq_compRec`: `decideCompN4 = compRec (decideConnN4)` (`A_Comp.lean`);
* `PH.cSeedC_split`: at a candidate order, `cSeedC ≤ 64011001 Z³³ + 4(2n+1) · 60943·10¹⁵ Z⁴⁶` (`PH.runCC` per run;
  the setup, SELECT-free part `≤ 64011001 Z³³`);
* `cost_decideConnN4_comp`: on a component of size `m ≤ n` with entries `≤ maxAbs B`, measured with the GLOBAL
  `Z = n + size (maxAbs B) + 3`: `decideConnN4 ≤ (2m+1) · 243772·10¹⁵ Z⁴⁶ + 64011002 Z³³`;
* `cost_compRec_le` then gives `≤ 3n · 243772·10¹⁵ Z⁴⁶ + n · 64011002 Z³³ + n(n+1)⁴ ≤ 731316·10¹⁵ Z⁴⁷`
  (`3n + 9 ≤ 3Z` absorbs the lower-order terms).

**`mutationAcyclic_in_P_N4_sharp47`**: `cost ≤ 731316·10¹⁵ (n + s + 3)^47`; **`mutationAcyclic_in_P_N4_pow74`**:
`cost ≤ (n + s + 3)^74` (`731316·10¹⁵ ≤ 6²⁷` for `n ≥ 3`; for `n ≤ 2` every component costs nothing).
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Affine Costed

set_option linter.unusedSectionVars false

/-- **`decideCompN4` is the component recursion of `decideConnN4`.** -/
theorem decideCompN4_eq_compRec : ∀ (n : ℕ) (B : Mat n),
    decideCompN4 n B = compRec (fun _ B => decideConnN4 B) n B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B
  cases n with
  | zero => rw [decideCompN4, compRec]
  | succ n => rw [decideCompN4, compRec, ih _ (Comp.length_compl_lt B)]

/-- **At a candidate order, split**: `cSeedC ≤ 64011001 Z³³ + 4(2n+1) · 60943·10¹⁵ Z⁴⁶` (the `4(2n+1)` cached runs
kept as a factor, everything else bounded). -/
theorem PH.cSeedC_split {n β Z : ℕ} (h : PH n β Z) {s : ℕ} (hs : n + s + 3 ≤ Z) :
    cSeedC n β s ≤ 64011001 * Z ^ 33 + 2 * (2 * (2 * n + 1)) * (60943 * 10 ^ 15 * Z ^ 46) := by
  have hZ6 := h.Z6
  have hZ1 : 1 ≤ Z := by omega
  have hnZ := h.nZ
  have hR := h.runCC hs
  have hmain : 2 * (2 * (2 * n + 1)) * (cRunC n β s + cXC n β s) ≤
      2 * (2 * (2 * n + 1)) * (60943 * 10 ^ 15 * Z ^ 46) := Nat.mul_le_mul_left _ hR
  have hE : (DecideW.ePhi n β).size + 1 ≤ 2 * Z ^ 2 := by
    have h1 := size_le_t2 h.ePhi_lt
    have h2 := h.nbn
    have : 2 ≤ Z * Z := by nlinarith
    rw [sq]; omega
  have hn1 := h.n1Z
  have hE2 : 384 * (n + 1) ^ 8 * ((DecideW.ePhi n β).size + 1) ^ 2 +
      576 * (n + 1) ^ 8 * ((DecideW.ePhi n β).size + 1) ^ 2 ≤ 3840 * Z ^ 12 := by
    calc _ ≤ 384 * Z ^ 8 * (2 * Z ^ 2) ^ 2 + 576 * Z ^ 8 * (2 * Z ^ 2) ^ 2 := by gcongr
      _ = 3840 * Z ^ 12 := by ring
  have hpre : cPre n ≤ 7 * Z ^ 4 := by
    unfold cPre
    calc 3 * n * n + n * (2 * n * n + 2 * n * n * n) ≤ 3 * Z * Z + Z * (2 * Z * Z + 2 * Z * Z * Z) := by gcongr
      _ = 3 * Z ^ 2 + 2 * Z ^ 3 + 2 * Z ^ 4 := by ring
      _ ≤ 7 * Z ^ 4 := by
          have : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
          have : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ1 (by norm_num)
          omega
  have hpar : cParam n β ≤ 500 * Z ^ 6 := by
    unfold cParam xW bnW
    have h1 := h.bs; have h2 := h.fuel
    have h3 : n * n ≤ Z ^ 2 := by
      calc n * n ≤ Z * Z := Nat.mul_le_mul hnZ hnZ
        _ = Z ^ 2 := by ring
    have g1 : Z ^ 2 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g2 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g3 : 7776 * Z ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 1) (k := 6) (by norm_num)
    omega
  have hparN : cParamN n β s ≤ 500 * Z ^ 6 := by
    unfold cParamN
    have h1 := h.xw'
    have g3 : 7776 * Z ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 1) (k := 6) (by norm_num)
    have g4 : 46656 ≤ Z ^ 6 := by simpa using pw6 hZ6 (i := 0) (k := 6) (by norm_num)
    omega
  have hparC := h.cParCB
  have hrows := cRows_le hs
  have hset := h.CoSNC
  unfold cSeedC
  have g1 : Z ^ 4 ≤ Z ^ 6 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 6 ≤ Z ^ 12 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2' : Z ^ 12 ≤ Z ^ 14 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2'' : Z ^ 14 ≤ Z ^ 21 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g3 : 2176782336 * Z ^ 21 ≤ Z ^ 33 := by simpa using pw6 hZ6 (i := 21) (k := 33) (by norm_num)
  generalize 2 * (2 * (2 * n + 1)) * (60943 * 10 ^ 15 * Z ^ 46) = W at hmain ⊢
  omega

/-- **One component, measured with the global `Z`**: a matrix `B'` of size `m ≤ n` with entries `≤ maxAbs B` costs
`decideConnN4 B' ≤ (2m+1) · 243772·10¹⁵ Z⁴⁶ + 64011002 Z³³`, `Z = n + size (maxAbs B) + 3`. -/
theorem cost_decideConnN4_comp {n : ℕ} (B : Mat n) {m : ℕ} (B' : Mat m) (hm : m ≤ n)
    (hB' : maxAbs B' ≤ maxAbs B) :
    (decideConnN4 B').cost ≤ (2 * m + 1) * (243772 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 46) +
      64011002 * (n + Nat.size (maxAbs B) + 3) ^ 33 := by
  unfold decideConnN4
  split_ifs with h2
  · simp
  · rw [cost_bind]
    have hU := cost_decideUnitC_le B'
    have hW := cost_decidePWN4_le B'
    have hs' : Nat.size (maxAbs B') ≤ Nat.size (maxAbs B) := Nat.size_le_size hB'
    have hb := size_betaW_le B'
    have hβ1 : 1 ≤ betaW B' := le_max_left _ _
    generalize Nat.size (maxAbs B') = s' at hU hW hs' hb
    generalize hZ : n + Nat.size (maxAbs B) + 3 = Z
    have h : PH m (betaW B') Z := ⟨by omega, hβ1, by omega⟩
    have hs : m + s' + 3 ≤ Z := by omega
    have hZ6 := h.Z6
    have hZ1 : 1 ≤ Z := by omega
    have hseed := h.cSeedC_split hs
    have hPU : PU m s' ≤ Z ^ 14 := (PU_le m s').trans (Nat.pow_le_pow_left (by omega) 14)
    have hSel : SelC.SelP m s' ≤ 524288 * Z ^ 21 := by
      refine (SelC.SelP_le m s').trans ?_
      calc 2 ^ 19 * (m + 1) ^ 18 * (s' + 1) ^ 3 ≤ 2 ^ 19 * Z ^ 18 * Z ^ 3 := by
            gcongr
            · omega
            · omega
        _ = 524288 * Z ^ 21 := by ring
    have e : 2 * (2 * (2 * m + 1)) * (60943 * 10 ^ 15 * Z ^ 46) =
        (2 * m + 1) * (243772 * 10 ^ 15 * Z ^ 46) := by ring
    rw [e] at hseed
    have g1 : Z ^ 14 ≤ Z ^ 21 := Nat.pow_le_pow_right hZ1 (by norm_num)
    have g2 : 2176782336 * Z ^ 21 ≤ Z ^ 33 := by simpa using pw6 hZ6 (i := 21) (k := 33) (by norm_num)
    generalize (2 * m + 1) * (243772 * 10 ^ 15 * Z ^ 46) = W at hseed ⊢
    split_ifs
    · rw [cost_pure]; omega
    · omega

/-- **The components, summed**: `decideCompN4 ≤ 731316·10¹⁵ Z⁴⁷` (`cost_compRec_le` with `F = 243772·10¹⁵ Z⁴⁶`,
`G = 64011002 Z³³`: `3n F + n G + n(n+1)⁴ ≤ 3Z F`). -/
theorem cost_decideCompN4_sharp47 (n : ℕ) (B : Mat n) :
    (decideCompN4 n B).cost ≤ 731316 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 47 := by
  rw [decideCompN4_eq_compRec]
  have h := cost_compRec_le (fun _ B' => decideConnN4 B') (N := n) (M := maxAbs B)
    (F := 243772 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 46)
    (G := 64011002 * (n + Nat.size (maxAbs B) + 3) ^ 33)
    (fun B' hm hM => cost_decideConnN4_comp B B' hm hM) n B le_rfl le_rfl
  have hnZ : n + 3 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  generalize n + Nat.size (maxAbs B) + 3 = Z at h hnZ ⊢
  generalize (compRec (fun _ B' => decideConnN4 B') n B).cost = c at h ⊢
  have hZ1 : 1 ≤ Z := by omega
  have h1 : 3 * n * (243772 * 10 ^ 15 * Z ^ 46) + 9 * (243772 * 10 ^ 15 * Z ^ 46) ≤
      731316 * 10 ^ 15 * Z ^ 47 := by
    calc _ = (3 * n + 9) * (243772 * 10 ^ 15 * Z ^ 46) := by ring
      _ ≤ (3 * Z) * (243772 * 10 ^ 15 * Z ^ 46) := Nat.mul_le_mul_right _ (by omega)
      _ = 731316 * 10 ^ 15 * Z ^ 47 := by ring
  have h2 : n * (64011002 * Z ^ 33) ≤ 64011002 * Z ^ 34 := by
    calc n * (64011002 * Z ^ 33) ≤ Z * (64011002 * Z ^ 33) := Nat.mul_le_mul_right _ (by omega)
      _ = 64011002 * Z ^ 34 := by ring
  have h3 : n * (n + 1) ^ 4 ≤ Z ^ 5 := by
    calc n * (n + 1) ^ 4 ≤ Z * Z ^ 4 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 4)
      _ = Z ^ 5 := by ring
  have g1 : Z ^ 5 ≤ Z ^ 34 := Nat.pow_le_pow_right hZ1 (by norm_num)
  have g2 : Z ^ 34 ≤ Z ^ 46 := Nat.pow_le_pow_right hZ1 (by norm_num)
  generalize 3 * n * (243772 * 10 ^ 15 * Z ^ 46) = A at h h1
  omega

/-- For `n ≤ 2` every component has size `≤ 2` and costs nothing: `decideCompN4 ≤ n(n+1)⁴`. -/
theorem cost_decideCompN4_small (n : ℕ) (B : Mat n) (hn : n ≤ 2) :
    (decideCompN4 n B).cost ≤ n * (n + 1) ^ 4 := by
  rw [decideCompN4_eq_compRec]
  have h := cost_compRec_le (fun _ B' => decideConnN4 B') (N := n) (M := maxAbs B) (F := 0) (G := 0)
    (fun {m} B' hm _ => by
      have h2 : m ≤ 2 := by omega
      simp [decideConnN4, h2]) n B le_rfl le_rfl
  simpa using h

end QuiverMutation.E2E.A

namespace QuiverMutation

open Matrix Costed

/-- **`decidePolyN4` with the components factor**: `≤ 731316·10¹⁵ (n + s + 3)^47` (vs `487547·10¹⁵ (n + s + 3)^48`
in `cost_decidePolyN4_sharp`). -/
theorem cost_decidePolyN4_sharp47 {n : ℕ} (B : Mat n) :
    (decidePolyN4 B).cost ≤ 731316 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 47 :=
  E2E.A.cost_decideCompN4_sharp47 n B

/-- **As a single power**: `≤ (n + s + 3)^74`. -/
theorem cost_decidePolyN4_pow74 {n : ℕ} (B : Mat n) :
    (decidePolyN4 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 74 := by
  have hZ1 : 1 ≤ n + Nat.size (maxAbs B) + 3 := by omega
  by_cases hn : n ≤ 2
  · have h := E2E.A.cost_decideCompN4_small n B hn
    show (E2E.A.decideCompN4 n B).cost ≤ _
    calc (E2E.A.decideCompN4 n B).cost ≤ n * (n + 1) ^ 4 := h
      _ ≤ (n + Nat.size (maxAbs B) + 3) * (n + Nat.size (maxAbs B) + 3) ^ 4 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 4)
      _ = (n + Nat.size (maxAbs B) + 3) ^ 5 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hZ1 (by norm_num)
  · have h := cost_decidePolyN4_sharp47 B
    have hZ6 : 6 ≤ n + Nat.size (maxAbs B) + 3 := by omega
    calc (decidePolyN4 B).cost ≤ 731316 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 47 := h
      _ ≤ 6 ^ 27 * (n + Nat.size (maxAbs B) + 3) ^ 47 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := E2E.A.pw6 hZ6 (i := 47) (k := 74) (by norm_num)

/-- **Mutation-acyclicity is decidable in polynomial time, components factor**: `decidePolyN4` (unchanged) costs
`≤ 731316·10¹⁵ (n + s + 3)^47`. -/
theorem mutationAcyclic_in_P_N4_sharp47 {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN4 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN4 B).cost ≤ 731316 * 10 ^ 15 * (n + Nat.size (maxAbs B) + 3) ^ 47 :=
  ⟨decidePolyN4_iff hB, cost_decidePolyN4_sharp47 B⟩

/-- **`mutationAcyclic_in_P_N4_sharp47` as a single power**: `k = 74` (vs `75`). -/
theorem mutationAcyclic_in_P_N4_pow74 {n : ℕ} (B : Mat n) (hB : IsSkew B) :
    ((decidePolyN4 B).val = true ↔ MutationAcyclic B) ∧
      (decidePolyN4 B).cost ≤ (n + Nat.size (maxAbs B) + 3) ^ 74 :=
  ⟨decidePolyN4_iff hB, cost_decidePolyN4_pow74 B⟩

end QuiverMutation

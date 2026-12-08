import QuiverMutation.GIUp.Main

/-!
# The cost of the reduction

`meqViaIso_cost`: outside the oracle, `meqViaIso` takes at most `(n + s + 3)^274` steps, `s` the bit size of the
largest entry of `B` and `B'`. Parts (`N = n + s + 3`): the two runs of `decidePoly` (`≤ N^272` each,
`cost_decidePoly_le`); the roots (`≤ N^6` each); the representatives (`≤ n (n² + PU + PolW') ≤ N^272` each, by
`cost_connRepO_le`); the greedy matching (`≤ 31 N^7`: at most `n²` tests of at most `30 N^5` steps each).
-/

namespace QuiverMutation

namespace GIUp

open Matrix Costed OCosted

variable {n : ℕ}

lemma cPush_mono {m m' : ℕ} (h : m ≤ m') : cPush m ≤ cPush m' := by unfold cPush; gcongr

lemma cCanon_mono {m m' : ℕ} (h : m ≤ m') : cCanon m ≤ cCanon m' := by
  unfold cCanon; exact Nat.mul_le_mul (Nat.mul_le_mul h h) (cPush_mono h)

lemma length_roots_le (B : Mat n) : (roots B).length ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

lemma cost_repsC_le (B : Mat n) (rs : List (Fin n)) {s : ℕ} (hs : Nat.size (maxAbs B) ≤ s) :
    (repsC B rs).cost ≤ rs.length * (n * n + PU n s + PolW' n s) := by
  have := List.sum_le_card_nsmul (rs.map fun r => n * n + (connRepO (blk B r).2).cost)
    (n * n + PU n s + PolW' n s) (by
      intro x hx
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      have h1 := cost_connRepO_le (blk B r).2
      have hsz : Nat.size (maxAbs (blk B r).2) ≤ s := (Nat.size_le_size (Comp.maxAbs_subM_le B _)).trans hs
      have h2 : PU (blk B r).1 (Nat.size (maxAbs (blk B r).2)) ≤ PU n s := PU_mono (blk_fst_le B r) hsz
      have h3 : PolW' (blk B r).1 (Nat.size (maxAbs (blk B r).2)) ≤ PolW' n s :=
        Comp.PolW'_mono (blk_fst_le B r) hsz
      omega)
  simpa [repsC] using this

lemma pow_mono' {N a b : ℕ} (hN : 1 ≤ N) (h : a ≤ b) : N ^ a ≤ N ^ b := Nat.pow_le_pow_right hN h

set_option exponentiation.threshold 300 in
/-- **The cost of the reduction**: at most `(n + s + 3)^274` steps outside the oracle. -/
theorem meqViaIso_cost (iso : (m : ℕ) → Mat m → Mat m → Bool) (B B' : Mat n) :
    (meqViaIso iso B B').cost ≤ (n + Nat.size (max (maxAbs B) (maxAbs B')) + 3) ^ 274 := by
  set s := Nat.size (max (maxAbs B) (maxAbs B'))
  set N := n + s + 3 with hNdef
  have hN : 3 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hnN : n ≤ N := by omega
  have hsB : Nat.size (maxAbs B) ≤ s := Nat.size_le_size (le_max_left _ _)
  have hsB' : Nat.size (maxAbs B') ≤ s := Nat.size_le_size (le_max_right _ _)
  have hd1 : (decidePoly B).cost ≤ N ^ 272 :=
    (cost_decidePoly_le B).trans (Nat.pow_le_pow_left (by omega) 272)
  have hd2 : (decidePoly B').cost ≤ N ^ 272 :=
    (cost_decidePoly_le B').trans (Nat.pow_le_pow_left (by omega) 272)
  have h9 : 9 ≤ N ^ 2 := by nlinarith
  have hfin : 7 * N ^ 272 ≤ N ^ 274 := by
    calc 7 * N ^ 272 ≤ N ^ 2 * N ^ 272 := Nat.mul_le_mul_right _ (by omega)
      _ = N ^ 274 := by rw [← pow_add]
  simp only [meqViaIso, OCosted.cost_bind, cost_liftC, val_liftC]
  split_ifs with hab
  · simp only [OCosted.cost_bind, cost_liftC, val_liftC]
    -- the roots
    have hroots : ∀ (M : Mat n), (rootsC M).cost ≤ N ^ 272 := by
      intro M
      show n * ((n + 2) ^ 4 + n) ≤ N ^ 272
      have h1 : (n + 2) ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have h2 : N ≤ N ^ 4 := Nat.le_self_pow (by norm_num) N
      have h3 : n * ((n + 2) ^ 4 + n) ≤ N * (2 * N ^ 4) := Nat.mul_le_mul hnN (by omega)
      have h4 : N * (2 * N ^ 4) ≤ N ^ 272 := by
        calc N * (2 * N ^ 4) ≤ N * (N * N ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
          _ = N ^ 6 := by ring
          _ ≤ N ^ 272 := pow_mono' hN1 (by norm_num)
      omega
    -- the representatives
    have hreps : ∀ (M : Mat n), Nat.size (maxAbs M) ≤ s → (repsC M (rootsC M).val).cost ≤ N ^ 272 := by
      intro M hsM
      have h0 := cost_repsC_le M (rootsC M).val hsM
      have hl : (rootsC M).val.length ≤ n := length_roots_le M
      have hPU : PU n s ≤ N ^ 269 := (PU_le n s).trans (pow_mono' hN1 (by norm_num))
      have hPW : PolW' n s ≤ 3 * N ^ 269 := PolW'_le n s
      have hnn : n * n ≤ N ^ 269 :=
        (Nat.mul_le_mul hnN hnN).trans (by rw [← sq]; exact pow_mono' hN1 (by norm_num))
      have h1 : (rootsC M).val.length * (n * n + PU n s + PolW' n s) ≤ N * (5 * N ^ 269) :=
        Nat.mul_le_mul (hl.trans hnN) (by omega)
      have h2 : N * (5 * N ^ 269) ≤ N ^ 272 := by
        calc N * (5 * N ^ 269) ≤ N * (N ^ 2 * N ^ 269) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
          _ = N ^ 272 := by rw [← pow_add, ← pow_succ']
      omega
    -- the matching
    have hcp : cPush n ≤ 14 * N ^ 2 := by
      unfold cPush
      have : n * (n + 1) + 12 * n * n ≤ N * (N + 1) + 12 * N * N := by gcongr
      nlinarith
    have hcc : cCanon n ≤ 14 * N ^ 4 := by
      unfold cCanon
      calc n * n * cPush n ≤ N * N * (14 * N ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul hnN hnN) hcp
        _ = 14 * N ^ 4 := by ring
    set C := cCanon n + n * (cCanon n + 2 * n * n) with hCdef
    have hC : C ≤ 30 * N ^ 5 := by
      have h1 : n * (cCanon n + 2 * n * n) ≤ N * (14 * N ^ 4 + 2 * N * N) :=
        Nat.mul_le_mul hnN (by have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnN) hnN; omega)
      have h2 : N * (14 * N ^ 4 + 2 * N * N) = 14 * N ^ 5 + 2 * N ^ 3 := by ring
      have h3 : N ^ 3 ≤ N ^ 5 := pow_mono' hN1 (by norm_num)
      have h4 : N ^ 4 ≤ N ^ 5 := pow_mono' hN1 (by norm_num)
      omega
    have htest : ∀ a ∈ (rootsC B).val, ∀ b ∈ (rootsC B').val,
        (testT iso ((repsC B (rootsC B).val).val a) ((repsC B' (rootsC B').val).val b)).cost ≤ C := by
      intro a _ b _
      refine (cost_testT_le iso _ _).trans ?_
      show cCanon (repOf B a).1 + (repOf B' b).1 * (cCanon (repOf B' b).1 + 2 * (repOf B' b).1 * (repOf B' b).1)
        ≤ C
      rw [repOf_fst, repOf_fst]
      have ha := blk_fst_le B a
      have hb := blk_fst_le B' b
      rw [hCdef]
      gcongr
      · exact cCanon_mono ha
      · exact cCanon_mono hb
    have hg := cost_greedyO_le _ C (rootsC B).val (rootsC B').val htest
    have hl1 : (rootsC B).val.length ≤ n := length_roots_le B
    have hl2 : (rootsC B').val.length ≤ n := length_roots_le B'
    have hg' : (rootsC B).val.length * ((rootsC B').val.length * C + (rootsC B').val.length) ≤
        N * (N * (30 * N ^ 5) + N) := by
      gcongr
      · exact hl1.trans hnN
      · exact hl2.trans hnN
      · exact hl2.trans hnN
    have hg2 : N * (N * (30 * N ^ 5) + N) ≤ N ^ 272 := by
      have e : N * (N * (30 * N ^ 5) + N) = 30 * N ^ 7 + N ^ 2 := by ring
      have h1 : N ^ 2 ≤ N ^ 7 := pow_mono' hN1 (by norm_num)
      have h81 : 31 ≤ N ^ 4 := by
        have : 3 ^ 4 ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
        norm_num at this; omega
      have h2 : 31 * N ^ 7 ≤ N ^ 4 * N ^ 7 := Nat.mul_le_mul_right _ h81
      have h3 : N ^ 4 * N ^ 7 ≤ N ^ 272 := by rw [← pow_add]; exact pow_mono' hN1 (by norm_num)
      omega
    have hr1 := hroots B
    have hr2 := hroots B'
    have hp1 := hreps B hsB
    have hp2 := hreps B' hsB'
    omega
  · simp only [OCosted.cost_pure, add_zero]
    omega

end GIUp

end QuiverMutation

import QuiverMutation.SimpleDesc.EvictBitsOrcDt
import QuiverMutation.SimpleDesc.EvictBitsInc

/-!
# LEVICT bit sizes: the step-5 oracle at a reachable call context (`LEVICT-PROOF.md` §8.2)

The oracle's model totals are evaluated on model pairings `p = pv ∘ π`, where `pv` is the pairing vector of the
block (`pv = p_W` on the block, `BlkOK`) at a state `W` (the entrant's checked firing, `sel_sit`); so `|p_j| ≤ K²`
(`CtxK.stp`, `K = ctxKval s n Z`). `totAt_bits` / `totDt_bits` bound every value of `totAtC2` / `totDtC2` by `B^16`
/ `B^12` with `B = 4(m+1)²(P+1)` / `8(k+3)²(P+1)`. **`evBits_orc`**: at a reachable call context, with `P = K²` and
model sizes `m ≤ n`, `k + 2 ≤ n`, these powers are `≤ bitVO s n Z = 2^(6000·(size s + n²Z²))` (still
`O(log s + n²Z²)` bits; the constant is larger than PBITS' 2000 because the totals are quadratic in the coordinates),
and every pairing of a state is `≤ K²`. So every value of the `Ã`/`D̃` totals of the oracle in a run is
`RB _ (bitVO s n Z)` (`totAt_bits`, `totDt_bits` with `RB.mono`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-- The oracle budget `2^(6000·(size s + n²Z²))`. -/
def bitVO (s n Z : ℕ) : ℤ := lamE s n Z ^ 6000

section Headline

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel}
include hU hs hZ

/-- **Bits of the step-5 oracle's model totals**: the units of `totAt_bits` (`m ≤ n`) and `totDt_bits`
(`k + 2 ≤ n`) at `P = K²` have `B^16 ≤ bitVO`, `B^12 ≤ bitVO`; every pairing of a state is `≤ K²`; and
`bitV ≤ bitVO`. -/
theorem evBits_orc {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x : Fin n}
    (hc : choosePair c.E c.h = some (x, c.y)) :
    (∀ m : ℕ, m ≤ n → (4 * ((m : ℤ) + 1) ^ 2 * (ctxKval s n Z ^ 2 + 1)) ^ 16 ≤ bitVO s n Z) ∧
    (∀ k : ℕ, k + 2 ≤ n → (8 * ((k : ℤ) + 3) ^ 2 * (ctxKval s n Z ^ 2 + 1)) ^ 12 ≤ bitVO s n Z) ∧
    (∀ (W₀ W : Vec n) (A : Finset (Fin n)), StP c W₀ A W → ∀ j, |c.p W j| ≤ ctxKval s n Z ^ 2) ∧
    bitV s n Z ≤ bitVO s n Z := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL2, hnL⟩ := reachEv_ctx hU hs hZ hR hc
  set Λ := lamE s n Z with hLam
  have hL0 : 0 ≤ Λ := by linarith
  have hK2 : ctxKval s n Z ^ 2 + 1 ≤ Λ ^ 367 := by
    have h1 : ctxKval s n Z ^ 2 ≤ Λ ^ 366 := by
      calc ctxKval s n Z ^ 2 ≤ (Λ ^ 183) ^ 2 := by gcongr
        _ = Λ ^ 366 := by ring
    have h2 : (1 : ℤ) ≤ Λ ^ 366 := one_le_pow₀ (by linarith)
    calc ctxKval s n Z ^ 2 + 1 ≤ 2 * Λ ^ 366 := by linarith
      _ ≤ Λ * Λ ^ 366 := by gcongr
      _ = Λ ^ 367 := by ring
  have hn1 : (n : ℤ) + 1 ≤ Λ ^ 2 := by nlinarith
  have hK20 : 0 ≤ ctxKval s n Z ^ 2 + 1 := by positivity
  have h8 : (8 : ℤ) ≤ Λ ^ 3 := cst_le hL2 3 (by norm_num)
  have h4 : (4 : ℤ) ≤ Λ ^ 2 := cst_le hL2 2 (by norm_num)
  have hpow : ∀ a b : ℕ, a ≤ b → Λ ^ a ≤ Λ ^ b := fun a b h => pow_le_pow_right₀ (by linarith) h
  refine ⟨fun m hm => ?_, fun k hk => ?_, fun W₀ W A hP j => (hK.stp hP).2.2.2.1 j, ?_⟩
  · have hm1 : (m : ℤ) + 1 ≤ Λ ^ 2 := by
      have : (m : ℤ) ≤ n := by exact_mod_cast hm
      linarith
    have hB : 4 * ((m : ℤ) + 1) ^ 2 * (ctxKval s n Z ^ 2 + 1) ≤ Λ ^ 2 * (Λ ^ 2) ^ 2 * Λ ^ 367 := by
      gcongr
    have e : Λ ^ 2 * (Λ ^ 2) ^ 2 * Λ ^ 367 = Λ ^ 373 := by ring
    rw [e] at hB
    calc (4 * ((m : ℤ) + 1) ^ 2 * (ctxKval s n Z ^ 2 + 1)) ^ 16 ≤ (Λ ^ 373) ^ 16 := by
          gcongr
      _ = Λ ^ 5968 := by ring
      _ ≤ Λ ^ 6000 := hpow _ _ (by norm_num)
  · have hk1 : (k : ℤ) + 3 ≤ Λ ^ 2 := by
      have : (k : ℤ) + 2 ≤ n := by exact_mod_cast hk
      linarith
    have hB : 8 * ((k : ℤ) + 3) ^ 2 * (ctxKval s n Z ^ 2 + 1) ≤ Λ ^ 3 * (Λ ^ 2) ^ 2 * Λ ^ 367 := by
      gcongr
    have e : Λ ^ 3 * (Λ ^ 2) ^ 2 * Λ ^ 367 = Λ ^ 374 := by ring
    rw [e] at hB
    calc (8 * ((k : ℤ) + 3) ^ 2 * (ctxKval s n Z ^ 2 + 1)) ^ 12 ≤ (Λ ^ 374) ^ 12 := by
          gcongr
      _ = Λ ^ 4488 := by ring
      _ ≤ Λ ^ 6000 := hpow _ _ (by norm_num)
  · rw [bitV_eq]; exact hpow _ _ (by norm_num)

end Headline

end QuiverMutation.SimpleDesc.Evict

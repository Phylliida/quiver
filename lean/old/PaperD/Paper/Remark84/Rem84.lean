import QuiverMutation.Paper.Remark84.Core

/-!
# Remark 8.4 (rem:cost): the good run of Theorem 6.3 has numbers of `O(Z)` bits

Agent PAPE (2026-12-18). Paper: "Recognizing mutation-acyclic quivers in polynomial time" (draft 4), Remark 8.4:

> In the run guaranteed by Theorem 6.3, with the frame `(E′, L′)` of its proof, every vector `v` has `L′v` a
> positive real root of `E′` of height at most `|w_j| ≤ 3𝓗^{4n+6}`, by (5.2). Since the simple roots have height
> at least `𝓗^{2n+3}` and the entries of `L′⁻¹` are at most `𝓗^{2n+3}`, the entries of `v` are at most
> `3n𝓗^{4n+6}`, so they and the contacts have `O(Z)` bits.

* `Z63 n β`: the bit bound `Z` of Theorem 6.3 as proved in `thm_6_3_bits` (`Z = 2 + (4n+6)K`,
  `K = 2n²(n+1)(size n + size β + 2) ≥ log₂ 𝓗`).
* `rem_8_4`: the statement above, for every state reached by Algorithm 5.2 on `(U, w_j)` and every crossing
  candidate (which is a reached state). Explicit bounds: entries `≤ 3n𝓗^{4n+6}` (the paper's constant; the
  argument gives `3𝓗^{4n+6}`, `rem_8_4_entry_sharp`), contacts `≤ 2D(3𝓗^{2n+3})² = 18D𝓗^{4n+6}`, and both have
  at most `2Z` bits.

The cost claims of the remark (`O(n⁵Z³)` for the run, `O(n¹⁸λ³)`, `Õ(n²³λ³)`) are bit-operation counts and
belong to Theorem 8.3 (pending, cost model).
-/

namespace QuiverMutation.Paper

open Matrix DState

variable {n : ℕ}

/-- The bit bound `Z` of Theorem 6.3 (`thm_6_3_bits`): `Z = 2 + (4n+6)·K` with
`K = 2n²(n+1)(size n + size β + 2)`, an upper bound for `log₂ 𝓗` (`Hn_le_two_pow`). -/
def Z63 (n β : ℕ) : ℕ := 2 + (4 * n + 6) * (2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2)))

lemma rem84_size_le_K (n β : ℕ) (hn : 1 ≤ n) :
    Nat.size n ≤ 2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2)) := by
  have h1 : 1 ≤ 2 * n ^ 2 * (n + 1) := Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hn _)) (by omega)
  calc Nat.size n ≤ Nat.size n + Nat.size β + 2 := by omega
    _ ≤ (2 * n ^ 2 * (n + 1)) * (Nat.size n + Nat.size β + 2) := Nat.le_mul_of_pos_left _ h1
    _ = _ := by ring

lemma rem84_natAbs_le {x : ℤ} {B : ℕ} (hx : |x| ≤ (B : ℤ)) : x.natAbs ≤ B := by
  have : ((x.natAbs : ℕ) : ℤ) ≤ (B : ℤ) := by rw [Int.natCast_natAbs]; exact hx
  exact_mod_cast this

/-- An integer of absolute value at most `3n𝓗^{4n+6}` has at most `2 + size n + (4n+6)K ≤ 2Z` bits. -/
lemma rem84_size_entry {n β : ℕ} (hn : 1 ≤ n) {x : ℤ}
    (hx : |x| ≤ 3 * n * (Hn n β : ℤ) ^ (4 * n + 6)) : Nat.size x.natAbs ≤ 2 * Z63 n β := by
  set K := 2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2)) with hK
  have hxN : x.natAbs ≤ 3 * n * Hn n β ^ (4 * n + 6) := rem84_natAbs_le (by push_cast; exact hx)
  have h1 : Hn n β ^ (4 * n + 6) ≤ 2 ^ (K * (4 * n + 6)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Hn_le_two_pow n β) _
  have h2 : n < 2 ^ Nat.size n := Nat.lt_size_self n
  have h3 : Nat.size n ≤ K := rem84_size_le_K n β hn
  have hZ : 2 + Nat.size n + K * (4 * n + 6) ≤ 2 * Z63 n β := by
    have : K ≤ K * (4 * n + 6) := Nat.le_mul_of_pos_right _ (by omega)
    have e : Z63 n β = 2 + K * (4 * n + 6) := by rw [Z63, ← hK, mul_comm]
    rw [e]; omega
  rw [Nat.size_le]
  have hp : 0 < 2 ^ (K * (4 * n + 6)) := by positivity
  calc x.natAbs ≤ 3 * n * Hn n β ^ (4 * n + 6) := hxN
    _ ≤ 3 * n * 2 ^ (K * (4 * n + 6)) := Nat.mul_le_mul_left _ h1
    _ < 4 * 2 ^ Nat.size n * 2 ^ (K * (4 * n + 6)) := by
        have : 3 * n < 4 * 2 ^ Nat.size n := by omega
        exact Nat.mul_lt_mul_of_pos_right this hp
    _ = 2 ^ (2 + Nat.size n + K * (4 * n + 6)) := by rw [pow_add, pow_add]; norm_num
    _ ≤ 2 ^ (2 * Z63 n β) := Nat.pow_le_pow_right (by norm_num) hZ

/-- An integer of absolute value at most `18D𝓗^{4n+6}` has at most `5 + (4n+7)K ≤ 2Z` bits. -/
lemma rem84_size_con {n β : ℕ} (hn : 2 ≤ n) {x : ℤ}
    (hx : |x| ≤ 18 * Dn n β * (Hn n β : ℤ) ^ (4 * n + 6)) : Nat.size x.natAbs ≤ 2 * Z63 n β := by
  set K := 2 * n ^ 2 * ((n + 1) * (Nat.size n + Nat.size β + 2)) with hK
  have hxN : x.natAbs ≤ 18 * Dn n β * Hn n β ^ (4 * n + 6) := rem84_natAbs_le (by push_cast; exact hx)
  have hH : Hn n β ≤ 2 ^ K := Hn_le_two_pow n β
  have h1 : Hn n β ^ (4 * n + 6) ≤ 2 ^ (K * (4 * n + 6)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hH _
  have hD : Dn n β ≤ 2 ^ K := by have := D_add_one_le_Hn (β := β) hn; omega
  have hK1 : 0 < K := lt_of_lt_of_le (Nat.size_pos.2 (by omega)) (rem84_size_le_K n β (by omega))
  have hZ : 5 + K + K * (4 * n + 6) ≤ 2 * Z63 n β := by
    have : 2 * K ≤ K * (4 * n + 6) := by
      rw [mul_comm 2 K]; exact Nat.mul_le_mul_left _ (by omega)
    have e : Z63 n β = 2 + K * (4 * n + 6) := by rw [Z63, ← hK, mul_comm]
    rw [e]; omega
  rw [Nat.size_le]
  have hp : 0 < 2 ^ (K * (4 * n + 6)) := by positivity
  have hp' : 0 < 2 ^ K := by positivity
  calc x.natAbs ≤ 18 * Dn n β * Hn n β ^ (4 * n + 6) := hxN
    _ ≤ 18 * 2 ^ K * 2 ^ (K * (4 * n + 6)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hD) h1
    _ < 32 * 2 ^ K * 2 ^ (K * (4 * n + 6)) := by
        apply Nat.mul_lt_mul_of_pos_right _ hp
        exact Nat.mul_lt_mul_of_pos_right (by norm_num) hp'
    _ = 2 ^ (5 + K + K * (4 * n + 6)) := by rw [pow_add, pow_add]; norm_num
    _ ≤ 2 ^ (2 * Z63 n β) := Nat.pow_le_pow_right (by norm_num) hZ

/-! ### The per-state bounds in the frame of the proof of Theorem 6.3 -/

section Frame

variable {U E L : Mat n} {w : Vec n} {ψ : Fin n → ℝ} {H k : ℕ} {Dm : ℤ} (hU : IsUnitri U)
  (hfr : IsFrame U E L) (hH : 0 < H) (hψ : ∀ i, (H : ℝ) ^ k ≤ ψ i) (hwψ : ∀ j, (w j : ℝ) = ev ψ (col L j))
  (hΛ : ∀ i k', |L⁻¹ i k'| ≤ (H : ℤ) ^ k) (hW : hbar w ≤ 3 * H ^ (2 * k)) (hE : ∀ i k', |E i k'| ≤ Dm)

lemma rem84_psi_pos (hH : 0 < H) (hψ : ∀ i, (H : ℝ) ^ k ≤ ψ i) : ∀ i, 0 < ψ i :=
  fun i => lt_of_lt_of_le (by positivity) (hψ i)

include hU hfr hH hψ hwψ hW in
/-- `Σ_i (L v)_i ≤ 3𝓗^{2n+3}`: the simple roots have height `≥ 𝓗^{2n+3}` and `L v` has height `≤ h̄ ≤ 3𝓗^{4n+6}`. -/
lemma rem84_rsum_le {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st) (ℓ : Fin n) :
    ∑ i, (L *ᵥ st.v ℓ) i ≤ 3 * (H : ℤ) ^ k := by
  obtain ⟨-, hnn, hev, -, hle⟩ := run_valid hU hfr (rem84_psi_pos hH hψ) hwψ hc hst ℓ
  have h1 := mul_sum_le_ev hψ hnn
  rw [hev] at h1
  have h2 : st.ht w ℓ ≤ 3 * (H : ℤ) ^ (2 * k) := hle.trans (by exact_mod_cast hW)
  have h3 : ((st.ht w ℓ : ℤ) : ℝ) ≤ 3 * (H : ℝ) ^ (2 * k) := by exact_mod_cast h2
  have e : (3 : ℝ) * (H : ℝ) ^ (2 * k) = (H : ℝ) ^ k * (3 * (H : ℝ) ^ k) := by rw [two_mul, pow_add]; ring
  have h4 : (H : ℝ) ^ k * ∑ i, (((L *ᵥ st.v ℓ) i : ℤ) : ℝ) ≤ (H : ℝ) ^ k * (3 * (H : ℝ) ^ k) := by linarith
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  exact_mod_cast h5

include hU hfr hH hψ hwψ hΛ hW in
/-- Entries: `|v_i| ≤ 𝓗^{2n+3} · 3𝓗^{2n+3} = 3𝓗^{4n+6}`. -/
lemma rem84_entry_le {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st) (ℓ i : Fin n) :
    |st.v ℓ i| ≤ 3 * (H : ℤ) ^ (2 * k) := by
  have hnn := (run_valid hU hfr (rem84_psi_pos hH hψ) hwψ hc hst ℓ).2.1
  have h1 := abs_entry_le_of_inv (hfr.det_unit hU) hΛ hnn i
  have h2 := mul_le_mul_of_nonneg_left (rem84_rsum_le hU hfr hH hψ hwψ hW hc hst ℓ)
    (by positivity : (0 : ℤ) ≤ (H : ℤ) ^ k)
  calc |st.v ℓ i| ≤ (H : ℤ) ^ k * ∑ j, (L *ᵥ st.v ℓ) j := h1
    _ ≤ (H : ℤ) ^ k * (3 * (H : ℤ) ^ k) := h2
    _ = 3 * (H : ℤ) ^ (2 * k) := by rw [two_mul, pow_add]; ring

include hU hfr hH hψ hwψ hW hE in
/-- Contacts: `|c(ℓ, ℓ')| = |(L v_ℓ, L v_ℓ')_E| ≤ 2D (3𝓗^{2n+3})² = 18D𝓗^{4n+6}`. -/
lemma rem84_con_le (hD : 0 ≤ Dm) {c : Cfg n} (hc : Reach U w c) {st : DState n} (hst : c.state = some st)
    (ℓ ℓ' : Fin n) : |st.con U ℓ ℓ'| ≤ 18 * Dm * (H : ℤ) ^ (2 * k) := by
  have hψ0 := rem84_psi_pos hH hψ
  have hnn := (run_valid hU hfr hψ0 hwψ hc hst ℓ).2.1
  have hnn' := (run_valid hU hfr hψ0 hwψ hc hst ℓ').2.1
  have hs := rem84_rsum_le hU hfr hH hψ hwψ hW hc hst ℓ
  have hs' := rem84_rsum_le hU hfr hH hψ hwψ hW hc hst ℓ'
  have h0 : 0 ≤ ∑ i, (L *ᵥ st.v ℓ) i := Finset.sum_nonneg fun i _ => hnn i
  have h0' : 0 ≤ ∑ i, (L *ᵥ st.v ℓ') i := Finset.sum_nonneg fun i _ => hnn' i
  have h1 : st.con U ℓ ℓ' = pair E (L *ᵥ st.v ℓ) (L *ᵥ st.v ℓ') := (pair_L hfr _ _).symm
  rw [h1]
  have h2 := abs_pair_le hE hnn hnn'
  have h3 : (∑ i, (L *ᵥ st.v ℓ) i) * ∑ i, (L *ᵥ st.v ℓ') i ≤ (3 * (H : ℤ) ^ k) * (3 * (H : ℤ) ^ k) :=
    mul_le_mul hs hs' h0' (by positivity)
  calc |pair E (L *ᵥ st.v ℓ) (L *ᵥ st.v ℓ')|
      ≤ 2 * Dm * ((∑ i, (L *ᵥ st.v ℓ) i) * ∑ i, (L *ᵥ st.v ℓ') i) := h2
    _ ≤ 2 * Dm * ((3 * (H : ℤ) ^ k) * (3 * (H : ℤ) ^ k)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 18 * Dm * (H : ℤ) ^ (2 * k) := by rw [two_mul k, pow_add]; ring

end Frame

/-! ### Remark 8.4 -/

/-- **Remark 8.4 (rem:cost)**, the entry and contact bounds of the good run. In the setting of Theorem 6.3
(`thm_6_3`), for the `j ∈ {1, …, n+1}` of Theorem 6.3, with the frame `(E', L')` of its proof (`thm_6_3_frame`,
normalized so that `w_j = ψL'`):
* the simple roots have height `ψ_i ≥ 𝓗^{2n+3}`, the entries of `L'⁻¹` are at most `𝓗^{2n+3}`, and
  `|w_j| ≤ 3𝓗^{4n+6}` (`hbar` = largest absolute entry);
* every state reached by Algorithm 5.2 on `(U, w_j)` has, for every label `ℓ`: `L'v_ℓ` a positive real root of
  `E'` (5.2) of height `ψ(L'v_ℓ) = h_ℓ ≤ |w_j|`; every entry of `v_ℓ` is at most `3n𝓗^{4n+6}` in absolute
  value; every contact is at most `18D𝓗^{4n+6}` in absolute value; and all these integers have at most `2Z` bits,
  `Z = Z63 n β` the bit bound of Theorem 6.3 (`thm_6_3_bits`), i.e. `O(Z)` bits;
* every crossing candidate formed during this run is a reached state, so the same bounds hold for it. -/
theorem rem_8_4 [NeZero n] {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ}
    (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ) {ρh : ℚ}
    (hρh : (ρh : ℝ) ≤ ρ) (hρh' : ρ - ρh ≤ (Hn n β : ℝ) ^ (-(n : ℤ)) / (2 * Dn n β))
    (w : ℕ → Vec n)
    (hw : ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ i,
      |(w j i : ℝ) - Mn n β * (xRow U ρ i - tj n ρh j * yRow U ρ i)| ≤ 1) :
    ∃ j, 1 ≤ j ∧ j ≤ n + 1 ∧ ∃ (E' L' : Mat n) (ψ : Fin n → ℝ),
      IsFrame U E' L' ∧ (∀ i, (Hn n β : ℝ) ^ (2 * n + 3) ≤ ψ i) ∧ (∀ c, (w j c : ℝ) = ev ψ (col L' c)) ∧
      (∀ i k, |L'⁻¹ i k| ≤ (Hn n β : ℤ) ^ (2 * n + 3)) ∧ hbar (w j) ≤ 3 * Hn n β ^ (4 * n + 6) ∧
      (∀ c, Reach U (w j) c → ∀ st, c.state = some st →
        (∀ ℓ, IsRealRoot (E' + E'ᵀ) (L' *ᵥ st.v ℓ) ∧ Nonneg (L' *ᵥ st.v ℓ) ∧
          ev ψ (L' *ᵥ st.v ℓ) = st.ht (w j) ℓ ∧ st.ht (w j) ℓ ≤ hbar (w j)) ∧
        (∀ ℓ i, |st.v ℓ i| ≤ 3 * n * (Hn n β : ℤ) ^ (4 * n + 6)) ∧
        (∀ ℓ ℓ', |st.con U ℓ ℓ'| ≤ 18 * Dn n β * (Hn n β : ℤ) ^ (4 * n + 6)) ∧
        (∀ ℓ i, Nat.size (st.v ℓ i).natAbs ≤ 2 * Z63 n β) ∧
        (∀ ℓ ℓ', Nat.size (st.con U ℓ ℓ').natAbs ≤ 2 * Z63 n β)) ∧
      (∀ st t g, Reach U (w j) (.sweep st t g) → st.pos t ≠ g →
        0 < st.con U t (st.slot (nbSlot (st.pos t) g)) →
        ∃ c, Reach U (w j) c ∧ c.state = some (crossCand U (w j) st t (st.slot (nbSlot (st.pos t) g)))) := by
  obtain ⟨j, hj1, hj2, E', L', ψ, hfr, hψ, hwψ, hΛ, hE'⟩ := thm_6_3_frame h6 hβ hρ hρh hρh' w hw
  have hn := h6.stand.two_le
  have hU := h6.unitri
  have hH0 : 0 < Hn n β := by have := D_add_one_le_Hn (β := β) hn; omega
  have hbarle : hbar (w j) ≤ 3 * Hn n β ^ (4 * n + 6) := Finset.sup_le fun i _ =>
    rem84_natAbs_le (by push_cast; exact (thm_6_3 h6 hβ hρ hρh hρh' w hw).2 j hj1 hj2 i)
  have hW : hbar (w j) ≤ 3 * Hn n β ^ (2 * (2 * n + 3)) := by
    rw [show 2 * (2 * n + 3) = 4 * n + 6 by ring]; exact hbarle
  have hψ0 := rem84_psi_pos hH0 hψ
  refine ⟨j, hj1, hj2, E', L', ψ, hfr, hψ, hwψ, hΛ, hbarle, fun c hc st hst => ?_,
    fun st t g hr hg hcon => cand_reached hU hfr hψ0 hwψ hr hg hcon⟩
  have e : 2 * (2 * n + 3) = 4 * n + 6 := by ring
  have hent : ∀ ℓ i, |st.v ℓ i| ≤ 3 * n * (Hn n β : ℤ) ^ (4 * n + 6) := fun ℓ i => by
    have h1 := rem84_entry_le hU hfr hH0 hψ hwψ hΛ hW hc hst ℓ i
    rw [e] at h1
    have h2 : (1 : ℤ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h3 : (0 : ℤ) ≤ 3 * (Hn n β : ℤ) ^ (4 * n + 6) := by positivity
    calc |st.v ℓ i| ≤ 3 * (Hn n β : ℤ) ^ (4 * n + 6) := h1
      _ = 1 * (3 * (Hn n β : ℤ) ^ (4 * n + 6)) := (one_mul _).symm
      _ ≤ n * (3 * (Hn n β : ℤ) ^ (4 * n + 6)) := mul_le_mul_of_nonneg_right h2 h3
      _ = 3 * n * (Hn n β : ℤ) ^ (4 * n + 6) := by ring
  have hcon : ∀ ℓ ℓ', |st.con U ℓ ℓ'| ≤ 18 * Dn n β * (Hn n β : ℤ) ^ (4 * n + 6) := fun ℓ ℓ' => by
    have h1 := rem84_con_le hU hfr hH0 hψ hwψ hW hE' (by positivity) hc hst ℓ ℓ'
    rwa [e] at h1
  refine ⟨fun ℓ => ?_, hent, hcon, fun ℓ i => rem84_size_entry (by omega) (hent ℓ i),
    fun ℓ ℓ' => rem84_size_con hn (hcon ℓ ℓ')⟩
  obtain ⟨h1, h2, h3, -, h5⟩ := run_valid hU hfr hψ0 hwψ hc hst ℓ
  exact ⟨h1, h2, h3, h5⟩

/-- **Remark 8.4, sharp form of the entry bound.** The argument of the remark gives `3𝓗^{4n+6}` (the sum, not the
largest entry, of `L'v` is at most `3𝓗^{2n+3}`), which implies the paper's `3n𝓗^{4n+6}`. -/
theorem rem_8_4_entry_sharp [NeZero n] {U Q L : Mat n} (h6 : Setting6 U Q L) {β : ℕ}
    (hβ : ∀ i j, i ≠ j → |U i j| ≤ β) {ρ : ℝ} (hρ : IsLargestRealRoot (fU U) ρ) {ρh : ℚ}
    (hρh : (ρh : ℝ) ≤ ρ) (hρh' : ρ - ρh ≤ (Hn n β : ℝ) ^ (-(n : ℤ)) / (2 * Dn n β))
    (w : ℕ → Vec n)
    (hw : ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ i,
      |(w j i : ℝ) - Mn n β * (xRow U ρ i - tj n ρh j * yRow U ρ i)| ≤ 1) :
    ∃ j, 1 ≤ j ∧ j ≤ n + 1 ∧ HypH U (w j) ∧ ∀ c, Reach U (w j) c → ∀ st, c.state = some st →
      ∀ ℓ i, |st.v ℓ i| ≤ 3 * (Hn n β : ℤ) ^ (4 * n + 6) := by
  obtain ⟨j, hj1, hj2, E', L', ψ, hfr, hψ, hwψ, hΛ, -⟩ := thm_6_3_frame h6 hβ hρ hρh hρh' w hw
  have hn := h6.stand.two_le
  have hH0 : 0 < Hn n β := by have := D_add_one_le_Hn (β := β) hn; omega
  have hW : hbar (w j) ≤ 3 * Hn n β ^ (2 * (2 * n + 3)) := by
    rw [show 2 * (2 * n + 3) = 4 * n + 6 by ring]
    exact Finset.sup_le fun i _ =>
      rem84_natAbs_le (by push_cast; exact (thm_6_3 h6 hβ hρ hρh hρh' w hw).2 j hj1 hj2 i)
  refine ⟨j, hj1, hj2, ⟨E', L', ψ, hfr, rem84_psi_pos hH0 hψ, Or.inl hwψ⟩, fun c hc st hst ℓ i => ?_⟩
  have h1 := rem84_entry_le h6.unitri hfr hH0 hψ hwψ hΛ hW hc hst ℓ i
  rwa [show 2 * (2 * n + 3) = 4 * n + 6 by ring] at h1

end QuiverMutation.Paper

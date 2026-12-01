import QuiverMutation.Collatz.DistanceMain
import QuiverMutation.Collatz.Derivation
import QuiverMutation.Tang.ForwardLen

/-!
# An explicit upper bound on the mutation distance (upper-bound milestone U5)

`docs/collatz/DISTANCE-BLUEPRINT.md`, §6. For the 388-vertex family `src5`, `tgt5 n` of `Collatz/DistanceMain.lean`:

* `trajMax n`: the largest value `M(n)` on the trajectory `n, C(n), …, C^{T(n)}(n) = 1`;
* `sizeBound n`: the size `S(n)` of the explicit relator derivation of `[c, W(n) b W(n)⁻¹]`
  (`RD_collatzWordBin`), a polynomial in `n`, `T(n)` and `M(n)`;
* **`collatz_distance_upper`**: there is a connecting mutation word of length `≤ 416 · S(n)²`
  (`S(n) = O(T(n)² M(n)²)`, so the distance is `O(T(n)⁴ M(n)⁴)`; `collatz_distance_upper'` with the explicit
  constant `416 · 170² = 12 022 400` in front of `((T + 1)(M + 1))⁴`).

The chain: derivation of size `S` (U4) → `(wOf u, 1)` has M-cost `≤ 52 S²` (U3) → `≤ 104 S²` reflections (U2) →
`≤ 4 · 104 S²` mutations (U1, full moves). Together with `collatz_distance_lower`
(`8 T(n) − 4 ≤ d`), `d` is squeezed between a linear function of `T(n)` and a polynomial in `T(n)` and `M(n)`.
A bound polynomial in `T(n)` and the bit lengths is out of reach for this binary group: the odd step
`s a^{6k} s⁻¹ = a^{2k}` is derived through `(a²)ᵏ`, in unary.
-/

namespace Collatz

open Tang WordProblem QuiverMutation

/-- The largest value on the trajectory of `n` up to its stopping time. -/
noncomputable def trajMax (n : ℕ) : ℕ := (Finset.range (collatzStop n + 1)).sup fun i => collatz^[i] n

theorem le_trajMax (n i : ℕ) (hi : i ≤ collatzStop n) : collatz^[i] n ≤ trajMax n :=
  Finset.le_sup (f := fun i => collatz^[i] n) (Finset.mem_range.2 (by omega))

theorem self_le_trajMax (n : ℕ) : n ≤ trajMax n := le_trajMax n 0 (Nat.zero_le _)

/-- The size `S(n)` of the explicit relator derivation. -/
noncomputable def sizeBound (n : ℕ) : ℕ :=
  2 * (10 * n * n + (2 * n + 1) * n + (collatzStop n * (6 * trajMax n * trajMax n + 29 * trajMax n + 16) +
    collatzStop n * collatzStop n * (2 * trajMax n + 1))) + (2 * n + collatzStop n * (2 * trajMax n + 1)) +
    (2 * collatzStop n * collatzStop n + 20 * collatzStop n + 9)

private lemma cast_word' {N N' : ℕ} (h : N = N') (B B' : Mat N) (ks : List (Fin N)) (π : Equiv.Perm (Fin N))
    (hw : mutateSeq ks B = relabel π B') :
    ∃ (ks' : List (Fin N')) (π' : Equiv.Perm (Fin N')), ks'.length = ks.length ∧
      mutateSeq ks' (h ▸ B : Mat N') = relabel π' (h ▸ B' : Mat N') := by
  subst h; exact ⟨ks, π, rfl, hw⟩

/-- **The explicit upper bound**: `src5` reaches `tgt5 n` in at most `416 · S(n)²` mutations. -/
theorem collatz_distance_upper (n : ℕ) (h : ∃ k, collatz^[k] n = 1) :
    ∃ (ks : List (Fin 388)) (π : Equiv.Perm (Fin 388)), mutateSeq ks src5 = relabel π (tgt5 n) ∧
      ks.length ≤ 416 * sizeBound n ^ 2 := by
  obtain ⟨D, hD, hv, -, hs⟩ := RD_collatzWordBin n h (trajMax n) (fun i hi => le_trajMax n i hi)
  obtain ⟨l, hl, hprod⟩ := refl_len_of_dval (repNP 4) (collatzWordBin n) D hD hv.symm
  obtain ⟨ks, π, hw, hks⟩ := mutate_len_of_refl (repNP 4) collatzRels (collatzWordBin n) l hprod
  obtain ⟨ks', π', hlen, hw'⟩ := cast_word' collatz5_size _ _ ks π hw
  refine ⟨ks', π', hw', ?_⟩
  have hS : dsize D ^ 2 ≤ sizeBound n ^ 2 := Nat.pow_le_pow_left hs 2
  rw [hlen]
  calc ks.length ≤ 4 * l.length := hks
    _ ≤ 4 * (104 * dsize D ^ 2) := by omega
    _ ≤ 416 * sizeBound n ^ 2 := by omega

/-- `S(n) ≤ 170 ((T + 1)(M + 1))²`. -/
theorem sizeBound_le (n : ℕ) :
    sizeBound n ≤ 170 * ((collatzStop n + 1) * (trajMax n + 1)) ^ 2 := by
  have hn := self_le_trajMax n
  set T := collatzStop n
  set M := trajMax n
  unfold sizeBound
  rw [← show collatzStop n = T from rfl, ← show trajMax n = M from rfl]
  have h1 : n * n ≤ M * M := Nat.mul_le_mul hn hn
  have hT : T ≤ T * T + T := by nlinarith
  nlinarith [Nat.zero_le T, Nat.zero_le M, Nat.zero_le n, Nat.mul_le_mul hn hn,
    Nat.mul_le_mul (Nat.le_refl T) (Nat.le_refl M), Nat.zero_le (T * M), Nat.zero_le (T * T * M),
    Nat.zero_le (T * M * M), Nat.zero_le (T * T * M * M)]

/-- **The upper bound in closed form**: at most `12 022 400 · ((T(n) + 1)(M(n) + 1))⁴` mutations. -/
theorem collatz_distance_upper' (n : ℕ) (h : ∃ k, collatz^[k] n = 1) :
    ∃ (ks : List (Fin 388)) (π : Equiv.Perm (Fin 388)), mutateSeq ks src5 = relabel π (tgt5 n) ∧
      ks.length ≤ 12022400 * ((collatzStop n + 1) * (trajMax n + 1)) ^ 4 := by
  obtain ⟨ks, π, hw, hlen⟩ := collatz_distance_upper n h
  refine ⟨ks, π, hw, hlen.trans ?_⟩
  have := Nat.pow_le_pow_left (sizeBound_le n) 2
  calc 416 * sizeBound n ^ 2 ≤ 416 * (170 * ((collatzStop n + 1) * (trajMax n + 1)) ^ 2) ^ 2 := by omega
    _ = 12022400 * ((collatzStop n + 1) * (trajMax n + 1)) ^ 4 := by ring

end Collatz

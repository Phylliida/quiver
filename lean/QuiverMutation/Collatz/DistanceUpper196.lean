import QuiverMutation.Collatz.DistanceUpper
import QuiverMutation.Collatz.Fast2

/-!
# The upper bound on the 196-vertex exported family

`docs/collatz/DISTANCE-BLUEPRINT.md`, §6. The exported family `collatzSourceSC2`, `collatzTargetBinSC2 n`
(`Collatz/QuiverSC2.lean`, `Collatz/Fast2.lean`; 196 vertices, the two-generator Higman–Neumann–Neumann form of
the presentation) inherits the upper bound: the explicit derivation of `[c, W(n) b W(n)⁻¹]` maps letter by letter
through `twoGenWord` (`a_j ↦ w_{j+1}`, of length `4(j + 1) + 10 ≤ 30`) to a derivation over `twoGenRels collatzRels`
of size `≤ 30 S(n)`.

* `twoHom`, `mk_twoGenWord`, `length_twoGenWord_le`, `mapD`, `dval_mapD`, `dsize_mapD_le`;
* **`collatz196_distance_upper`**: at most `374 400 · S(n)²` mutations (`416 · 30²`), and
  `collatz196_distance_upper'`: at most `416 · 30² · 170² ((T + 1)(M + 1))⁴`.
-/

namespace Collatz

open Tang WordProblem QuiverMutation

/-- The substitution `a_j ↦ w_{j+1}` as a homomorphism of free groups. -/
noncomputable def twoHom : FreeGroup (Fin 5) →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun j => FreeGroup.mk (wW (j.val + 1))

theorem mk_eq_evalW {k : ℕ} (w : Word k) : FreeGroup.mk w = evalW FreeGroup.of w := by
  rw [← lift_mk_eq_evalW, FreeGroup.lift_of_eq_id]; rfl

theorem mk_twoGenWord (u : Word 5) : FreeGroup.mk (twoGenWord u) = twoHom (FreeGroup.mk u) := by
  rw [mk_eq_evalW, evalW_twoGenWord, twoHom, lift_mk_eq_evalW]
  congr 1
  funext j
  rw [← mk_eq_evalW]

theorem length_twoGenWord_le : ∀ u : Word 5, (twoGenWord u).length ≤ 30 * u.length
  | [] => by simp [twoGenWord]
  | p :: u => by
    have ih := length_twoGenWord_le u
    have hp : (if p.2 then wW (p.1.val + 1) else invWord (wW (p.1.val + 1))).length ≤ 30 := by
      have h1 := wW_length (p.1.val + 1)
      have h2 := p.1.2
      split_ifs
      · omega
      · rw [length_invWord']; omega
    simp only [twoGenWord, List.flatMap_cons, List.length_append, List.length_cons] at ih hp ⊢
    omega
where
  length_invWord' {w : Word 2} : (invWord w).length = w.length := by simp [invWord]

/-- A derivation mapped through `twoGenWord`. -/
def mapD (D : DList) : List (Word 2 × Word 2 × Bool) :=
  D.map fun t => (twoGenWord t.1, twoGenWord t.2.1, t.2.2)

theorem dval_mapD : ∀ D : DList, dval (mapD D) = twoHom (dval D)
  | [] => by simp [mapD, dval]
  | t :: D => by
    have ih := dval_mapD D
    simp only [mapD, dval, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, map_mul, map_mul, map_mul, map_inv, mk_twoGenWord, mk_twoGenWord]
    split_ifs
    · rfl
    · rw [map_inv]

theorem dsize_mapD_le : ∀ D : DList, dsize (mapD D) ≤ 30 * dsize D
  | [] => by simp [mapD, dsize]
  | t :: D => by
    have ih := dsize_mapD_le D
    have h1 := length_twoGenWord_le t.1
    have h2 := length_twoGenWord_le t.2.1
    simp only [mapD, dsize, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- **The upper bound for the 196-vertex exported family**: at most `374 400 · S(n)²` mutations. -/
theorem collatz196_distance_upper (n : ℕ) (h : ∃ k, collatz^[k] n = 1) :
    ∃ (ks : List (Fin (NSC2 (twoGenRels collatzRels)))) (π : Equiv.Perm (Fin (NSC2 (twoGenRels collatzRels)))),
      mutateSeq ks collatzSourceSC2 = relabel π (collatzTargetBinSC2 n) ∧
        ks.length ≤ 374400 * sizeBound n ^ 2 := by
  obtain ⟨D, hD, hv, -, hs⟩ := RD_collatzWordBin n h (trajMax n) (fun i hi => le_trajMax n i hi)
  have hD' : ∀ t ∈ mapD D, t.2.1 ∈ twoGenRels collatzRels := by
    intro t ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact List.mem_map.2 ⟨t'.2.1, hD t' ht', rfl⟩
  have hv' : FreeGroup.mk (twoGenWord (collatzWordBin n)) = dval (mapD D) := by
    rw [dval_mapD, mk_twoGenWord, hv]
  obtain ⟨l, hl, hprod⟩ := refl_len_of_dval (repNP 1) (twoGenWord (collatzWordBin n)) (mapD D) hD' hv'
  obtain ⟨ks, π, hw, hks⟩ :=
    mutate_len_of_refl (repNP 1) (twoGenRels collatzRels) (twoGenWord (collatzWordBin n)) l hprod
  refine ⟨ks, π, hw, ?_⟩
  have hs' : dsize D ≤ sizeBound n := hs
  have h30 : dsize (mapD D) ≤ 30 * sizeBound n := (dsize_mapD_le D).trans (by omega)
  have hsq : dsize (mapD D) ^ 2 ≤ (30 * sizeBound n) ^ 2 := Nat.pow_le_pow_left h30 2
  calc ks.length ≤ 4 * l.length := hks
    _ ≤ 4 * (104 * dsize (mapD D) ^ 2) := Nat.mul_le_mul_left 4 hl
    _ ≤ 4 * (104 * (30 * sizeBound n) ^ 2) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 104 hsq)
    _ = 374400 * sizeBound n ^ 2 := by ring

/-- **Closed form**: at most `374 400 · 170² · ((T(n) + 1)(M(n) + 1))⁴` mutations. -/
theorem collatz196_distance_upper' (n : ℕ) (h : ∃ k, collatz^[k] n = 1) :
    ∃ (ks : List (Fin (NSC2 (twoGenRels collatzRels)))) (π : Equiv.Perm (Fin (NSC2 (twoGenRels collatzRels)))),
      mutateSeq ks collatzSourceSC2 = relabel π (collatzTargetBinSC2 n) ∧
        ks.length ≤ 10820160000 * ((collatzStop n + 1) * (trajMax n + 1)) ^ 4 := by
  obtain ⟨ks, π, hw, hlen⟩ := collatz196_distance_upper n h
  refine ⟨ks, π, hw, hlen.trans ?_⟩
  have := Nat.pow_le_pow_left (sizeBound_le n) 2
  calc 374400 * sizeBound n ^ 2 ≤ 374400 * (170 * ((collatzStop n + 1) * (trajMax n + 1)) ^ 2) ^ 2 := by omega
    _ = 10820160000 * ((collatzStop n + 1) * (trajMax n + 1)) ^ 4 := by ring

end Collatz

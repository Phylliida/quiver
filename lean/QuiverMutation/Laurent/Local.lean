import QuiverMutation.Laurent.Eval
import QuiverMutation.Laurent.LeftInv

/-!
# The three-step lemma: setup and the coprimality argument (Laurent phenomenon, part 4)

Fix a seed `s = (B; C)` with `B` skew-symmetric and indices `i ≠ j`. Along the path
`t₀ —i— t₁ —j— t₂ —i— t₃` (`t₀ = s`) of [FZ I, Lemma 3.3] we have the substitutions
`subI s i : x_i ↦ P_i / x_i` (`exchSubst`), and the composite `subF s i j` from `t₃` back to `t₀`.
In terms of the initial variables (those of `t₀`):

* `lz s i = z = x_i(t₁) = P_i / x_i`,
* `lu s i j = u = x_j(t₂)`, `lv s i j = v = x_i(t₃)`.

`subI s i (Dsub)` lies in `Dsub[1/z]` and `subF s i j (Dsub)` lies in `Dsub[1/(uv)]`
(`subI_mem_loc`, `subF_mem_loc`). If `P_i` is prime in `DZ`, `u, v ∈ Dsub` and `P_i ∤ u, v`, then
`subI s i (Dsub) ∩ subF s i j (Dsub) ⊆ Dsub` (`inter_subset_of_coprime`).

[FZ I] S. Fomin, A. Zelevinsky, *Cluster algebras I*, arXiv:math/0104151, §3.
-/

namespace QuiverMutation.Laurent

open QuiverMutation QuiverMutation.FK AddMonoidAlgebra

variable {n : ℕ}

/-! ### Localizations of a subring -/

/-- `R[1/z] = {w | ∃ N, w z^N ∈ R}` (for `z ∈ R`). -/
def locSub (R : Subring (Amb n)) {z : Amb n} (hz : z ∈ R) : Subring (Amb n) where
  carrier := {w | ∃ N : ℕ, w * z ^ N ∈ R}
  mul_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨N + M, by rw [pow_add, mul_mul_mul_comm]; exact R.mul_mem hN hM⟩
  one_mem' := ⟨0, by simp [R.one_mem]⟩
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    have e : (a + b) * z ^ (N + M) = (a * z ^ N) * z ^ M + (b * z ^ M) * z ^ N := by ring
    rw [e]
    exact R.add_mem (R.mul_mem hN (R.pow_mem hz M)) (R.mul_mem hM (R.pow_mem hz N))
  zero_mem' := ⟨0, by simp [R.zero_mem]⟩
  neg_mem' := by
    rintro a ⟨N, hN⟩
    exact ⟨N, by rw [neg_mul]; exact R.neg_mem hN⟩

lemma mem_locSub {R : Subring (Amb n)} {z : Amb n} (hz : z ∈ R) {w : Amb n} :
    w ∈ locSub R hz ↔ ∃ N : ℕ, w * z ^ N ∈ R := Iff.rfl

/-- `z^a z^N ∈ R` when `a + N ≥ 0`. -/
lemma zpow_mul_pow_mem {R : Subring (Amb n)} {z : Amb n} (hz : z ∈ R) (hz0 : z ≠ 0) (a : ℤ)
    (N : ℕ) (h : 0 ≤ a + N) : z ^ a * z ^ N ∈ R := by
  rw [← zpow_natCast, ← zpow_add₀ hz0]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h
  rw [hm, zpow_natCast]
  exact R.pow_mem hz m

/-! ### The substitutions along `t₀ —i— t₁ —j— t₂ —i— t₃` -/

/-- `x_k ↦ P_k / x_k` for the exchange binomial `P_k` of the seed `s`. -/
noncomputable def subI (s : Seed n) (k : Fin n) : Amb n →+* Amb n := exchSubst s.B s.C k

/-- `x_k(μ_k s) = P_k / x_k`. -/
noncomputable def lz (s : Seed n) (k : Fin n) : Amb n := zk k (exchPoly s.B s.C k)

/-- The composite substitution from `t₃ = μ_i μ_j μ_i s` back to `s`. -/
noncomputable def subF (s : Seed n) (i j : Fin n) : Amb n →+* Amb n :=
  (subI s i).comp ((subI (s.mutate i) j).comp (subI ((s.mutate i).mutate j) i))

/-- `u = x_j(t₂)` in terms of the cluster of `s`. -/
noncomputable def lu (s : Seed n) (i j : Fin n) : Amb n := subI s i (lz (s.mutate i) j)

/-- `v = x_i(t₃)` in terms of the cluster of `s`. -/
noncomputable def lv (s : Seed n) (i j : Fin n) : Amb n :=
  subI s i (subI (s.mutate i) j (lz ((s.mutate i).mutate j) i))

lemma lz_mem (s : Seed n) (k : Fin n) : lz s k ∈ Dsub n := zk_mem s k

lemma lz_ne_zero (s : Seed n) (k : Fin n) : lz s k ≠ 0 := zk_ne_zero s k

lemma subI_xinit (s : Seed n) {k : Fin n} (hk : s.B k k = 0) (l : Fin n) :
    subI s k (xinit l) = if l = k then lz s k else xinit l := by
  rw [subI, exchSubst_xinit _ hk]; rfl

lemma subI_xinit_self (s : Seed n) {k : Fin n} (hk : s.B k k = 0) : subI s k (xinit k) = lz s k := by
  rw [subI_xinit s hk, if_pos rfl]

lemma subI_xinit_ne (s : Seed n) {k l : Fin n} (hk : s.B k k = 0) (h : l ≠ k) :
    subI s k (xinit l) = xinit l := by
  rw [subI_xinit s hk, if_neg h]

lemma subI_mon (s : Seed n) {k : Fin n} (hk : s.B k k = 0) (e : LExp n) :
    subI s k (mon e) = mon (offK k e) * lz s k ^ e.1 k :=
  exchSubst_mon' s hk e

lemma subI_mon_of_eq_zero (s : Seed n) {k : Fin n} (hk : s.B k k = 0) {e : LExp n}
    (he : e.1 k = 0) : subI s k (mon e) = mon e :=
  exchSubst_mon_of_eq_zero s hk he

lemma subI_ne_zero (s : Seed n) (k : Fin n) {w : Amb n} (hw : w ≠ 0) : subI s k w ≠ 0 :=
  (map_ne_zero _).2 hw

lemma lu_ne_zero {s : Seed n} {i j : Fin n} : lu s i j ≠ 0 := subI_ne_zero _ _ (lz_ne_zero _ _)

lemma lv_ne_zero {s : Seed n} {i j : Fin n} : lv s i j ≠ 0 :=
  subI_ne_zero _ _ (subI_ne_zero _ _ (lz_ne_zero _ _))

section Path

variable {s : Seed n} {i j : Fin n} (hs : IsSkew s.B) (hij : i ≠ j)
include hs

lemma diag0 (k : Fin n) : s.B k k = 0 := diag_zero_of_isSkew hs k

lemma diag1 (k : Fin n) : (s.mutate i).B k k = 0 := diag_zero_of_isSkew (mutate_isSkew hs) k

lemma diag2 (k : Fin n) : ((s.mutate i).mutate j).B k k = 0 :=
  diag_zero_of_isSkew (mutate_isSkew (mutate_isSkew hs)) k

include hij

/-- `subF` on Laurent monomials: `x^e ↦ x^{e'} u^{e_j} v^{e_i}` (`e'`: `e` with `e_i = e_j = 0`). -/
lemma subF_mon (e : LExp n) :
    subF s i j (mon e) = mon (offK j (offK i e)) * lu s i j ^ e.1 j * lv s i j ^ e.1 i := by
  have h1 : (offK i e).1 j = e.1 j := offK_fst_ne (Ne.symm hij) e
  have h2 : (offK j (offK i e)).1 i = 0 := by rw [offK_fst_ne hij]; exact offK_fst_self i e
  simp only [subF, RingHom.comp_apply]
  rw [subI_mon _ (diag2 hs i), map_mul, map_zpow₀, subI_mon _ (diag1 hs j), h1, map_mul, map_mul,
    map_zpow₀, map_zpow₀, subI_mon_of_eq_zero _ (diag0 hs i) h2]
  rfl

end Path

/-- `subI s i` maps `Dsub` into `Dsub[1/z]`. -/
lemma subI_mem_loc {s : Seed n} {i : Fin n} (hi : s.B i i = 0) (g : DZ n) :
    subI s i (iD g) ∈ locSub (Dsub n) (lz_mem s i) := by
  refine map_iD_mem _ _ (fun e => ?_) g
  rw [subI_mon s hi]
  refine ⟨(e.1 i).natAbs, ?_⟩
  rw [mul_assoc]
  exact (Dsub n).mul_mem (mon_mem _)
    (zpow_mul_pow_mem (lz_mem s i) (lz_ne_zero s i) _ _ (by omega))

lemma lu_mem_or {s : Seed n} {i j : Fin n} {U V : DZ n} (hU : iD U = lu s i j)
    (hV : iD V = lv s i j) : lu s i j * lv s i j ∈ Dsub n := by
  rw [← hU, ← hV, ← map_mul]; exact iD_mem _

/-- `subF s i j` maps `Dsub` into `Dsub[1/(uv)]` (given `u, v ∈ Dsub`). -/
lemma subF_mem_loc {s : Seed n} {i j : Fin n} (hs : IsSkew s.B) (hij : i ≠ j) {U V : DZ n}
    (hU : iD U = lu s i j) (hV : iD V = lv s i j) (g : DZ n) :
    subF s i j (iD g) ∈ locSub (Dsub n) (lu_mem_or hU hV) := by
  refine map_iD_mem _ _ (fun e => ?_) g
  rw [subF_mon hs hij]
  refine ⟨(e.1 i).natAbs + (e.1 j).natAbs, ?_⟩
  have hu : lu s i j ∈ Dsub n := hU ▸ iD_mem U
  have hv : lv s i j ∈ Dsub n := hV ▸ iD_mem V
  have e1 : mon (offK j (offK i e)) * lu s i j ^ e.1 j * lv s i j ^ e.1 i *
      (lu s i j * lv s i j) ^ ((e.1 i).natAbs + (e.1 j).natAbs) =
      mon (offK j (offK i e)) *
        (lu s i j ^ e.1 j * lu s i j ^ ((e.1 i).natAbs + (e.1 j).natAbs)) *
        (lv s i j ^ e.1 i * lv s i j ^ ((e.1 i).natAbs + (e.1 j).natAbs)) := by
    rw [mul_pow]; ring
  rw [e1]
  refine (Dsub n).mul_mem ((Dsub n).mul_mem (mon_mem _) ?_) ?_
  · exact zpow_mul_pow_mem hu (lu_ne_zero) _ _ (by omega)
  · exact zpow_mul_pow_mem hv (lv_ne_zero) _ _ (by omega)

/-- **The coprimality argument** [FZ I, end of proof of Thm 3.2]: if `P_i` is prime in `DZ`,
`u, v ∈ Dsub` and `P_i ∤ u, v`, then `subI s i (Dsub) ∩ subF s i j (Dsub) ⊆ Dsub`. -/
theorem inter_subset_of_coprime {s : Seed n} {i j : Fin n} (hs : IsSkew s.B) (hij : i ≠ j)
    (hP : Prime (PZ (col s i))) {U V : DZ n} (hU : iD U = lu s i j) (hV : iD V = lv s i j)
    (hPU : ¬ PZ (col s i) ∣ U) (hPV : ¬ PZ (col s i) ∣ V) {w : Amb n}
    (h1 : w ∈ (Dsub n).map (subI s i)) (h2 : w ∈ (Dsub n).map (subF s i j)) : w ∈ Dsub n := by
  obtain ⟨_, ⟨g1, rfl⟩, rfl⟩ := Subring.mem_map.1 h1
  obtain ⟨_, ⟨g2, rfl⟩, hw⟩ := Subring.mem_map.1 h2
  obtain ⟨N1, ⟨h1', e1⟩⟩ := subI_mem_loc (diag0 hs i) g1
  obtain ⟨N2, ⟨h2', e2⟩⟩ := subF_mem_loc hs hij hU hV g2
  set w := subI s i (iD g1)
  set P := PZ (col s i)
  have hz : lz s i = iD (P * tz (-dx i)) := zk_eq_iD s i
  -- clear denominators in `DZ`
  have key : h1' * (U * V) ^ N2 * tz (dx i) ^ N1 = h2' * P ^ N1 := by
    apply iD_injective
    have hx : iD (tz (-dx i)) * iD (tz (dx i)) = 1 := by
      rw [← map_mul, mul_comm, ← tz_add, add_neg_cancel, tz_zero, map_one]
    rw [hw] at e2
    simp only [map_mul, map_pow, e1, e2, hU, hV]
    rw [hz, map_mul] at *
    calc w * (iD P * iD (tz (-dx i))) ^ N1 * (lu s i j * lv s i j) ^ N2 * iD (tz (dx i)) ^ N1
        = w * (lu s i j * lv s i j) ^ N2 * iD P ^ N1 *
            (iD (tz (-dx i)) * iD (tz (dx i))) ^ N1 := by ring
      _ = _ := by rw [hx, one_pow, mul_one]
  have hnd : ¬ P ∣ (U * V) ^ N2 * tz (dx i) ^ N1 := by
    intro h
    rcases hP.dvd_or_dvd h with h | h
    · rcases hP.dvd_or_dvd (hP.dvd_of_dvd_pow h) with h | h
      · exact hPU h
      · exact hPV h
    · exact hP.not_unit (isUnit_of_dvd_unit (hP.dvd_of_dvd_pow h) (isUnit_tz _))
  have hdvd : P ^ N1 ∣ h1' := by
    refine hP.pow_dvd_of_dvd_mul_right N1 hnd ?_
    rw [← mul_assoc, key]
    exact dvd_mul_left _ _
  obtain ⟨h3, rfl⟩ := hdvd
  -- `w z^{N1} = P^{N1} h3` gives `w = x_i^{N1} h3`
  have hw' : w = iD (h3 * tz (dx i) ^ N1) := by
    have hz0 : lz s i ≠ 0 := lz_ne_zero s i
    apply mul_right_cancel₀ (pow_ne_zero N1 hz0)
    rw [← e1, hz, map_mul, map_mul, map_mul, map_pow, map_pow, mul_pow]
    have hx : iD (tz (-dx i)) * iD (tz (dx i)) = 1 := by
      rw [← map_mul, mul_comm, ← tz_add, add_neg_cancel, tz_zero, map_one]
    calc iD P ^ N1 * iD h3 = iD P ^ N1 * iD h3 * (iD (tz (-dx i)) * iD (tz (dx i))) ^ N1 := by
          rw [hx, one_pow, mul_one]
      _ = _ := by ring
  rw [hw']
  exact iD_mem _

end QuiverMutation.Laurent

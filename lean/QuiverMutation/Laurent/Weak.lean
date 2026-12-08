import QuiverMutation.Laurent.Cases
import QuiverMutation.FK.Separation

/-!
# The Laurent phenomenon over `ℤ[y^{±1}]` (Laurent phenomenon, part 6)

The caterpillar induction of [FZ I, proof of Thm 3.2], run along the `n`-regular tree of
mutation sequences: for every seed `ks` of the principal-coefficient pattern at a skew-symmetric
`B⁰` and every path `q`, the cluster variables of `ks ++ q` are Laurent polynomials over
`ℤ[y^{±1}]` in the cluster of `ks`, i.e. lie in `clusSubst B⁰ ks (Dsub)` (`clusOf_mem_map`). The
step for `q = i :: j :: r` (`i ≠ j`) applies the induction hypothesis at `ks ++ [i]` (path `j :: r`)
and at `ks ++ [i, j, i]` (path `i :: r`, since `μ_i μ_i = id`) and concludes with the three-step
lemma `local_lemma`, pulled back through the injective `clusSubst B⁰ ks`.

[FZ I] S. Fomin, A. Zelevinsky, *Cluster algebras I*, arXiv:math/0104151, §3.
-/

namespace QuiverMutation.Laurent

open QuiverMutation QuiverMutation.FK

variable {n : ℕ}

lemma clusSubst_append_subI (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    clusSubst B0 (ks ++ [k]) = (clusSubst B0 ks).comp (subI (seedOf B0 ks) k) :=
  clusSubst_append_singleton B0 ks k

lemma clusSubst_append_three (B0 : Mat n) (ks : List (Fin n)) (i j : Fin n) :
    clusSubst B0 (ks ++ [i, j, i]) = (clusSubst B0 ks).comp (subF (seedOf B0 ks) i j) := by
  rw [show ks ++ [i, j, i] = ks ++ [i] ++ [j] ++ [i] by simp, clusSubst_append_singleton,
    clusSubst_append_singleton, clusSubst_append_singleton]
  simp only [seedOf_append_singleton]
  rfl

/-- **Laurent phenomenon over `ℤ[y^{±1}]`, relative version**: the cluster variables of the seed
`ks ++ q` lie in the image under `clusSubst B⁰ ks` (`x_i ↦ x_{i;ks}`, `y ↦ y`) of
`ℤ[x^{±1}, y^{±1}]`, i.e. are Laurent polynomials in the cluster of `ks` over `ℤ[y^{±1}]`. -/
theorem clusOf_mem_map {B0 : Mat n} (hB0 : IsSkew B0) :
    ∀ (m : ℕ) (ks q : List (Fin n)), q.length ≤ m → ∀ l : Fin n,
      (clusOf B0 (ks ++ q)).x l ∈ (Dsub n).map (clusSubst B0 ks) := by
  intro m
  induction m with
  | zero =>
    intro ks q hq l
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hq), List.append_nil]
    exact Subring.mem_map.2 ⟨xinit l, mon_mem _, clusSubst_xinit hB0 ks l⟩
  | succ m ih =>
    intro ks q hq l
    match q, hq with
    | [], _ =>
      rw [List.append_nil]
      exact Subring.mem_map.2 ⟨xinit l, mon_mem _, clusSubst_xinit hB0 ks l⟩
    | [k], _ =>
      have hk : (seedOf B0 ks).B k k = 0 := by
        rw [seedOf_B]; exact diag_zero_of_isSkew (mutateSeq_isSkew ks hB0) k
      refine Subring.mem_map.2 ⟨subI (seedOf B0 ks) k (xinit l), ?_, ?_⟩
      · rw [subI_xinit _ hk]
        split_ifs
        · exact lz_mem _ _
        · exact mon_mem _
      · rw [← RingHom.comp_apply, ← clusSubst_append_subI, clusSubst_xinit hB0]
    | k :: k' :: r, hq =>
      simp only [List.length_cons] at hq
      by_cases hkk : k = k'
      · subst hkk
        rw [show ks ++ k :: k :: r = ks ++ [k, k] ++ r by simp, clusOf_append_pair_append hB0]
        exact ih ks r (by omega) l
      · set s := seedOf B0 ks
        have hs : IsSkew s.B := by rw [seedOf_B]; exact mutateSeq_isSkew ks hB0
        have hA := ih (ks ++ [k]) (k' :: r) (by simp; omega) l
        have hB := ih (ks ++ [k, k', k]) (k :: r) (by simp; omega) l
        rw [show ks ++ [k] ++ k' :: r = ks ++ k :: k' :: r by simp,
          clusSubst_append_subI] at hA
        rw [show ks ++ [k, k', k] ++ k :: r = ks ++ [k, k'] ++ [k, k] ++ r by simp,
          clusOf_append_pair_append hB0, show ks ++ [k, k'] ++ r = ks ++ k :: k' :: r by simp,
          clusSubst_append_three] at hB
        obtain ⟨d1, hd1, e1⟩ := Subring.mem_map.1 hA
        obtain ⟨d2, hd2, e2⟩ := Subring.mem_map.1 hB
        have hw : subI s k d1 = subF s k k' d2 :=
          (clusSubst B0 ks).injective (e1.trans e2.symm)
        have hmem : subI s k d1 ∈ Dsub n :=
          local_lemma hs (hasLeftInv_seedOf hB0 ks) hkk (Subring.mem_map.2 ⟨d1, hd1, rfl⟩)
            (hw ▸ Subring.mem_map.2 ⟨d2, hd2, rfl⟩)
        exact Subring.mem_map.2 ⟨_, hmem, e1⟩

/-- **Laurent phenomenon with principal coefficients, `y` inverted** [FZ I, Thm 3.1]: every cluster
variable of the principal-coefficient cluster algebra at a skew-symmetric `B⁰` lies in
`ℤ[x_1^{±1}, …, x_n^{±1}, y_1^{±1}, …, y_n^{±1}]`. -/
theorem isClusterVar_mem_Dsub {B0 : Mat n} (hB0 : IsSkew B0) {z : Amb n}
    (hz : IsClusterVar B0 z) : z ∈ Dsub n := by
  obtain ⟨ks, l, rfl⟩ := hz
  have := clusOf_mem_map hB0 ks.length [] ks le_rfl l
  rwa [List.nil_append, clusSubst_nil, Subring.map_id] at this

end QuiverMutation.Laurent

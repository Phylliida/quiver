import QuiverMutation.FZCount.TypeE
import QuiverMutation.FZCount.PosRoots

/-!
# FZCOUNT: the Fomin–Zelevinsky counting theorems for simply-laced finite type

[FZII] S. Fomin, A. Zelevinsky, *Cluster algebras II: Finite type classification*, Invent. Math. 154 (2003),
arXiv:math/0208229, Thm 1.9; [YGA] S. Fomin, A. Zelevinsky, *Y-systems and generalized associahedra*,
Ann. Math. 158 (2003), arXiv:hep-th/0111053, Props 3.7–3.9.

For a skew-symmetric `B⁰ : Mat n` mutation equivalent to an orientation of a Dynkin diagram `X_n`
(`A_n`, `D_n`, `E_6`, `E_7`, `E_8`), with principal coefficients (`IsClusterVar`, `clusOf`) and coefficient-free
(`IsCFClusterVar`, `cfClusOf`):

* **`FZ_clusterVar_count`** ([FZII, Thm 1.9]): the number of cluster variables is `|Φ⁺(X)| + n`
  (`Φ⁺` = positive roots `rootSet (X.quiver n)`), i.e. `n(n+3)/2`, `n²`, `42`, `70`, `128`;
* **`FZ_clusterVar_bij`**: the cluster variables are in bijection with the almost positive roots
  `Φ_{≥-1} = {-α_i} ∪ Φ⁺` (through `g`- and `d`-vectors relative to an acyclic seed; not FZ's denominator map);
* **`FZ_clusters_count`** ([YGA, Prop. 3.9]): the number of clusters is the generalized Catalan number
  `A_n: C_{n+1} = C(2n+2,n+1)/(n+2)`, `D_n: (3n-2) C_{n-1} = (3n-2)/n · C(2n-2,n-1)`, `E_6: 833`, `E_7: 4160`,
  `E_8: 25080` (binomial forms: `numClusters_A`, `numClusters_D`).
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType FPSTData QuiverMutation.Laurent

/-- The number of cluster variables of type `X_n`. -/
def numClusterVars : DynkinFamily → ℕ → ℕ
  | .A, n => n * (n + 3) / 2
  | .D, n => n * n
  | .E, n => if n = 6 then 42 else if n = 7 then 70 else 128

/-- The number of clusters of type `X_n` (generalized Catalan numbers). -/
noncomputable def numClusters : DynkinFamily → ℕ → ℕ
  | .A, n => catalan (n + 1)
  | .D, n => (3 * n - 2) * catalan (n - 1)
  | .E, n => if n = 6 then 833 else if n = 7 then 4160 else 25080

/-- The almost positive roots `Φ_{≥-1} = {-α_i} ∪ Φ⁺`. -/
def AlmostPos {n : ℕ} (Q : Mat n) : Set (Vec n) :=
  Set.range (fun i => -simple i) ∪ (rootSet Q : Set (Vec n))

variable {n : ℕ}

lemma card_realized_quiver {X : DynkinFamily} (hX : X.Valid n) :
    (Realized (X.quiver n)).ncard = numClusterVars X n := by
  cases X
  · have h := card_realized_dynA (n := n) hX
    show (Realized (dynA n)).ncard = n * (n + 3) / 2
    rw [← h, Nat.mul_div_cancel _ (by norm_num)]
  · exact card_realized_dynD hX
  · rcases hX with rfl | rfl | rfl
    · exact card_realized_dynE6
    · exact card_realized_dynE7
    · exact card_realized_dynE8

lemma NQ_quiver {X : DynkinFamily} (hX : X.Valid n) : NQ (X.quiver n) = numClusters X n := by
  cases X
  · exact NQ_dynA n
  · exact NQ_dynD n (by simp [DynkinFamily.Valid] at hX; omega)
  · rcases hX with rfl | rfl | rfl
    · exact NQ_dynE6
    · exact NQ_dynE7
    · exact NQ_dynE8

/-- **[FZII, Thm 1.9], count**: a skew-symmetric `B⁰` mutation equivalent to an orientation `Q` of a Dynkin
diagram `X_n` has `|Φ⁺(X)| + n` cluster variables, with principal coefficients and coefficient-free; this number
is `n(n+3)/2`, `n²`, `42`, `70`, `128` for `A_n`, `D_n`, `E_6`, `E_7`, `E_8`. -/
theorem FZ_clusterVar_count {B0 : Mat n} (hB0 : IsSkew B0) {X : DynkinFamily} (hX : X.Valid n) {Q : Mat n}
    (hQ : IsOrientationOf X Q) (hm : MutEquiv B0 Q) :
    {z | IsClusterVar B0 z}.ncard = (rootSet (X.quiver n)).card + n ∧
      {z | IsCFClusterVar B0 z}.ncard = (rootSet (X.quiver n)).card + n ∧
      (rootSet (X.quiver n)).card + n = numClusterVars X n := by
  have hm' := hm.trans (hQ.mutEquiv_quiver hX)
  obtain ⟨h1, h2⟩ := ncard_clusterVar hB0 hX hm'
  have hr := ncard_realized (X.quiver_isSkew n) (X.quiver_upper n) (DynkinFamily.posDef_cartan hX)
  have hc := card_realized_quiver hX
  refine ⟨by rw [h1, hr]; ring, by rw [h2, hr]; ring, by rw [← hc, hr]; ring⟩

/-- **[YGA, Prop. 3.9] / [FZII]**: a skew-symmetric `B⁰` mutation equivalent to an orientation `Q` of a Dynkin
diagram `X_n` has `numClusters X n` clusters (principal coefficients and coefficient-free): `C_{n+1}` for `A_n`,
`(3n-2) C_{n-1}` for `D_n`, `833`, `4160`, `25080` for `E_6`, `E_7`, `E_8`. -/
theorem FZ_clusters_count {B0 : Mat n} (hB0 : IsSkew B0) {X : DynkinFamily} (hX : X.Valid n) {Q : Mat n}
    (hQ : IsOrientationOf X Q) (hm : MutEquiv B0 Q) :
    (Clusters B0).ncard = numClusters X n ∧ (CFClusters B0).ncard = numClusters X n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by cases X <;> simp [DynkinFamily.Valid] at hX <;> omega⟩
  have hm' := hm.trans (hQ.mutEquiv_quiver hX)
  obtain ⟨h1, h2⟩ := ncard_clusters hB0 (X.quiver_isSkew _) (X.quiver_upper _) (DynkinFamily.posDef_cartan hX)
    hX hm' ⟨[], 1, by simp [relabel]⟩
  rw [NQ_quiver hX] at h1 h2
  exact ⟨h1, h2⟩

/-- **[FZII, Thm 1.9], parametrization**: for `B⁰` as above there is an invariant `δ ks l` of the pairs
(seed, position) — the `d`-vector, relative to the acyclic seed `X.quiver n`, of the position `l` of the seed
reached along `ks` — such that two pairs carry the same cluster variable (principal coefficients, resp.
coefficient-free) iff they have the same `δ`, and the values of `δ` are exactly the realized `d`-vectors
`{[P_i]} ∪ -Φ⁺`; so `[P_i] ↦ -α_i`, `-β ↦ β` identifies the cluster variables with `Φ_{≥-1}`. -/
theorem FZ_clusterVar_bij {B0 : Mat n} (hB0 : IsSkew B0) {X : DynkinFamily} (hX : X.Valid n) {Q : Mat n}
    (hQ : IsOrientationOf X Q) (hm : MutEquiv B0 Q) :
    ∃ δ : List (Fin n) → Fin n → Vec n,
      (∀ ks l ks' l', (clusOf B0 ks).x l = (clusOf B0 ks').x l' ↔ δ ks l = δ ks' l') ∧
      (∀ ks l ks' l', (cfClusOf B0 ks).x l = (cfClusOf B0 ks').x l' ↔ δ ks l = δ ks' l') ∧
      (Set.range fun p : List (Fin n) × Fin n => δ p.1 p.2) = Realized (X.quiver n) ∧
      Realized (X.quiver n) = Set.range (projClass (X.quiver n)) ∪ Neg.neg '' (rootSet (X.quiver n) : Set (Vec n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by cases X <;> simp [DynkinFamily.Valid] at hX <;> omega⟩
  have hm' := hm.trans (hQ.mutEquiv_quiver hX)
  obtain ⟨E⟩ := nonempty_meq hm'
  have hQs := X.quiver_isSkew (m + 1)
  have hup := X.quiver_upper (m + 1)
  have hpd := DynkinFamily.posDef_cartan hX
  have hrefl : MutEquiv (X.quiver (m + 1)) (X.quiver (m + 1)) := ⟨[], 1, by simp [relabel]⟩
  refine ⟨E.dQ, fun ks l ks' l' => ⟨fun h => dQ_eq_of_clusterVar_eq hB0 hQs hup hpd hX hm' hrefl E h,
    fun h => E.clusterVar_eq_of_dQ hB0 hQs hup hpd h⟩, fun ks l ks' l' => ⟨fun h =>
    dQ_eq_of_cfVar_eq hB0 hQs hup hpd hX hm' hrefl E h, fun h => ?_⟩, ?_, realized_eq hQs hup hpd⟩
  · rw [cf_eq_F hB0 hQs hup hpd hX hm' hrefl, cf_eq_F hB0 hQs hup hpd hX hm' hrefl,
      E.clusterVar_eq_of_dQ hB0 hQs hup hpd h]
  · ext d; constructor
    · rintro ⟨⟨ks, l⟩, rfl⟩; exact ⟨_, _, rfl⟩
    · rintro ⟨p, a, rfl⟩
      obtain ⟨ks, l, h⟩ := E.exists_dQ hQs hup p a
      exact ⟨⟨ks, l⟩, h⟩

/-- `A_n`: `(n+2) · N(A_n) = C(2n+2, n+1)`. -/
theorem numClusters_A (n : ℕ) : (n + 2) * numClusters .A n = Nat.choose (2 * n + 2) (n + 1) := by
  show (n + 1 + 1) * catalan (n + 1) = _
  rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom]; ring_nf

/-- `D_n`: `n · N(D_n) = (3n-2) · C(2n-2, n-1)`. -/
theorem numClusters_D (n : ℕ) (hn : 1 ≤ n) :
    n * numClusters .D n = (3 * n - 2) * Nat.choose (2 * n - 2) (n - 1) := by
  show n * ((3 * n - 2) * catalan (n - 1)) = _
  have h := succ_mul_catalan_eq_centralBinom (n - 1)
  rw [show n - 1 + 1 = n by omega, Nat.centralBinom, show 2 * (n - 1) = 2 * n - 2 by omega] at h
  rw [← h]; ring

end QuiverMutation.FZCount

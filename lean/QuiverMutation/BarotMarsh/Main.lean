import QuiverMutation.BarotMarsh.Invariance
import QuiverMutation.FiniteType.BGZBase

/-!
# The Barot–Marsh theorem, quiver case ([BM, Theorem 5.4 (b), Theorem A])

M. Barot, R. J. Marsh, *Reflection group presentations arising from cluster algebras*, Trans. Amer. Math.
Soc. 367 (2015), 1945–1967, arXiv:1112.2300.

* `coxeterEquiv` ([BM, Remark 3.1]): for an acyclic quiver `Q` (no chordless cycle is oriented,
  `not_oriented_of_isAcyclic`), `W(Q)` is the Coxeter group of the underlying graph of `Q`.
* `barotMarsh_acyclic`: a 2-finite skew-symmetric `B` mutation equivalent to an acyclic `Q` has
  `W(B) ≃* W_Coxeter(Q)` (covers disconnected Dynkin types).
* **`barotMarsh`** ([BM, Theorem A / Theorem 5.4 (b)], quiver case): if `B` is mutation equivalent to an
  orientation `Q` of a simply-laced Dynkin diagram `Δ = X_n` (`A_n`, `D_n`, `E_6`, `E_7`, `E_8`), then
  `W(B) ≃* W(Δ)`, the Coxeter (Weyl) group of `Δ`.
* `barotMarsh_A`: for `Δ = A_n`, the target is Mathlib's `CoxeterMatrix.A`.
* `barotMarsh_connected` (Theorem A for connected quivers of finite type, `TwoFiniteFZ` = FZ's 2-finiteness):
  `W(B) ≃* W(X_n)` for some Dynkin `X_n` (via `twoFinite_iff_dynkin`).
* `barotMarsh_twoFinite` (Theorem A, possibly disconnected): `W(B)` is the Coxeter group of an acyclic
  quiver `Q ~ B` with positive definite Cartan matrix (an orientation of the Dynkin diagram of `B`), via
  `twoFinite_iff_acyclicPD`.
-/

namespace QuiverMutation

namespace BarotMarsh

open FiniteType

variable {n : ℕ}

/-- An acyclic quiver has no chordless cycle of weight-one arrows oriented cyclically. -/
lemma not_isCycle1_of_isAcyclic {Q : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q) {ℓ : ℕ} (w : Fin ℓ → Fin n) :
    ¬ IsCycle1 Q w := fun hw =>
  not_oriented_of_isAcyclic hQ ha hw.1 (Or.inl fun i => by rw [hw.2 i]; norm_num)

lemma coxMat_apply {Q : Mat n} (hQ : IsSkew Q) (i j : Fin n) :
    coxMat Q hQ i j = if i = j then 1 else mB Q i j := rfl

lemma isRep_simple {Q : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q) :
    IsRep Q (coxMat Q hQ).toCoxeterSystem.simple := by
  refine ⟨fun i => (coxMat Q hQ).toCoxeterSystem.simple_mul_simple_self i, fun i j hij => ?_,
    fun ℓ w hw => absurd hw (not_isCycle1_of_isAcyclic hQ ha w)⟩
  have := (coxMat Q hQ).toCoxeterSystem.simple_mul_simple_pow i j
  rwa [coxMat_apply, if_neg hij] at this

lemma isLiftable_s {Q : Mat n} (hQ : IsSkew Q) : (coxMat Q hQ).IsLiftable (W.s Q) := fun i j => by
  rw [coxMat_apply]
  split_ifs with hij
  · subst hij; rw [pow_one]; exact (W.isRep Q).r1 i
  · exact (W.isRep Q).r2 i j hij

/-- `W(Q) → W_Coxeter(Q)`, `s_i ↦ s_i`. -/
def toCox {Q : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q) : W Q →* (coxMat Q hQ).Group :=
  (isRep_simple hQ ha).lift

/-- `W_Coxeter(Q) → W(Q)`, `s_i ↦ s_i`. -/
def ofCox {Q : Mat n} (hQ : IsSkew Q) : (coxMat Q hQ).Group →* W Q :=
  (coxMat Q hQ).toCoxeterSystem.lift ⟨W.s Q, isLiftable_s hQ⟩

lemma ofCox_toCox {Q : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q) :
    (ofCox hQ).comp (toCox hQ ha) = MonoidHom.id _ :=
  W.hom_ext fun i => by
    rw [MonoidHom.comp_apply, toCox, IsRep.lift_s, ofCox, CoxeterSystem.lift_apply_simple]; rfl

lemma toCox_ofCox {Q : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q) :
    (toCox hQ ha).comp (ofCox hQ) = MonoidHom.id _ :=
  (coxMat Q hQ).toCoxeterSystem.ext_simple fun i => by
    rw [MonoidHom.comp_apply, ofCox, CoxeterSystem.lift_apply_simple, toCox]
    exact IsRep.lift_s _ i

/-- **[BM, Remark 3.1]** For an acyclic quiver `Q`, `W(Q)` is the Coxeter group of the underlying graph
(relations (R3) are void). -/
def coxeterEquiv {Q : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q) : W Q ≃* (coxMat Q hQ).Group :=
  MonoidHom.toMulEquiv (toCox hQ ha) (ofCox hQ) (ofCox_toCox hQ ha) (toCox_ofCox hQ ha)

/-- **Barot–Marsh, acyclic form.** A skew-symmetric 2-finite (finite type) `B` mutation equivalent to an
acyclic quiver `Q` has `W(B)` isomorphic to the Coxeter group of the underlying graph of `Q`. -/
theorem barotMarsh_acyclic {B Q : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) (hQ : IsSkew Q) (ha : IsAcyclic Q)
    (hm : MutEquiv B Q) : Nonempty (W B ≃* (coxMat Q hQ).Group) := by
  obtain ⟨e⟩ := nonempty_equiv_of_mutEquiv hB h2 hm
  exact ⟨e.trans (coxeterEquiv hQ ha)⟩

/-- **The Barot–Marsh theorem** ([BM, Theorem A and Theorem 5.4 (b)], quiver case). Let `B` be a
skew-symmetric matrix mutation equivalent to an orientation `Q` of a simply-laced Dynkin diagram
`Δ = X_n` (`A_n`, `D_n`, `E_6`, `E_7`, `E_8`). Then the group `W(B)` with generators `s_i`, relations
`s_i² = e`, `(s_i s_j)^{m_ij} = e` (`m_ij = 2` if `b_ij = 0`, `3` if `|b_ij| = 1`) and
`(s_{i_0} s_{i_1} ⋯ s_{i_{d-2}} s_{i_{d-1}} s_{i_{d-2}} ⋯ s_{i_1})² = e` for every chordless cycle
`i_0 → ⋯ → i_{d-1} → i_0` of `B` (all rotations), is isomorphic to the Weyl group `W(Δ)`. -/
theorem barotMarsh {B : Mat n} (hB : IsSkew B) {X : DynkinFamily} (hX : X.Valid n) {Q : Mat n}
    (hQ : IsOrientationOf X Q) (hm : MutEquiv B Q) : Nonempty (W B ≃* weylGroup X n) := by
  have hm' : MutEquiv B (X.quiver n) := hm.trans (hQ.mutEquiv_quiver hX)
  have h2 : TwoFinite B := (X.twoFinite hX).of_mutEquiv hm'.symm
  exact barotMarsh_acyclic hB h2 (X.quiver_isSkew n) (X.quiver_upper n).isAcyclic hm'

/-- **Barot–Marsh, Theorem A for connected quivers** ([BM, Theorem A]; finite type = 2-finite, [FZ II,
Thm 1.8]): for a connected skew-symmetric `B` on `n ≥ 1` vertices that is 2-finite in the sense of FZ
(`|b'_ij b'_ji| ≤ 3` for all mutation equivalent `B'`), `W(B)` is isomorphic to the Weyl group of a Dynkin
diagram `X_n`. -/
theorem barotMarsh_connected {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) (hn : 0 < n)
    (h : TwoFiniteFZ B) : ∃ X : DynkinFamily, X.Valid n ∧ Nonempty (W B ≃* weylGroup X n) := by
  obtain ⟨X, hX, Q, hQ, hm⟩ := (twoFinite_iff_dynkin hB hconn hn).1 h
  exact ⟨X, hX, barotMarsh hB hX hQ hm⟩

/-- **Barot–Marsh, Theorem A for all quivers of finite type** (possibly disconnected): a skew-symmetric
2-finite `B` is mutation equivalent to an acyclic quiver `Q` with positive definite Cartan matrix (an
orientation of the Dynkin diagram of `B`), and `W(B)` is isomorphic to the Coxeter group of `Q`. -/
theorem barotMarsh_twoFinite {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) :
    ∃ (Q : Mat n) (hQ : IsSkew Q), UpperLabelled Q ∧ PosDef (cartan Q) ∧ MutEquiv B Q ∧
      Nonempty (W B ≃* (coxMat Q hQ).Group) := by
  obtain ⟨Q, hQ, hup, hpd, hm⟩ := (twoFinite_iff_acyclicPD hB).1 h2
  exact ⟨Q, hQ, hup, hpd, hm, barotMarsh_acyclic hB h2 hQ hup.isAcyclic hm⟩

/-- The Coxeter matrix of the standard orientation of `A_n` is Mathlib's `CoxeterMatrix.A`. -/
lemma coxMat_A : coxMat (DynkinFamily.A.quiver n) (DynkinFamily.A.quiver_isSkew n) = CoxeterMatrix.A n := by
  ext i j
  rw [coxMat_apply]
  show _ = (if i = j then 1 else (if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2))
  have hv : DynkinFamily.A.quiver n i j =
      (if (i : ℕ) + 1 = j then 1 else if (j : ℕ) + 1 = i then -1 else 0) := rfl
  split_ifs with h1 h2
  · rfl
  · rcases h2 with h2 | h2
    · have : DynkinFamily.A.quiver n i j = -1 := by rw [hv, if_neg (by omega), if_pos h2]
      simp [mB, this]
    · have : DynkinFamily.A.quiver n i j = 1 := by rw [hv, if_pos h2]
      simp [mB, this]
  · have : DynkinFamily.A.quiver n i j = 0 := by rw [hv, if_neg (by omega), if_neg (by omega)]
    simp [mB, this]

/-- **Barot–Marsh, type `A_n`**, with the Coxeter group `W(A_n) = S_{n+1}` given by Mathlib's
`CoxeterMatrix.A`. -/
theorem barotMarsh_A {B : Mat n} (hB : IsSkew B) (hn : 1 ≤ n) {Q : Mat n}
    (hQ : IsOrientationOf DynkinFamily.A Q) (hm : MutEquiv B Q) :
    Nonempty (W B ≃* (CoxeterMatrix.A n).Group) := by
  have : Nonempty (W B ≃* (coxMat (DynkinFamily.A.quiver n) (DynkinFamily.A.quiver_isSkew n)).Group) :=
    barotMarsh hB (X := DynkinFamily.A) hn hQ hm
  rwa [coxMat_A] at this

end BarotMarsh

end QuiverMutation

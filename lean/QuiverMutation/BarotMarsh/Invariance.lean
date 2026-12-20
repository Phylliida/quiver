import QuiverMutation.BarotMarsh.MutCyc

/-!
# Barot–Marsh: invariance of `W(B)` under mutation ([BM, Theorem 5.4 (a)])

* `isRep_tGen` ([BM, Prop. 5.2]): the `t_i` satisfy the relations of `W(μ_k B)`;
* `mutateEquiv` ([BM, Theorem 5.4 (a)]): `W(B) ≃* W(μ_k B)` for `B` skew-symmetric of finite type (2-finite),
  with `φ : s'_i ↦ t_i` and `ψ : s_i ↦ t'_i` (`t'_i = s'_k s'_i s'_k` if `k → i` in `μ_k B`, else `s'_i`; we
  write it as the conjugate by `s'_k` of the `t`-elements of `μ_k B`, which avoids [BM, Prop. 5.3/4.5]);
* `relabelEquiv`: `W(B_σ) ≃* W(B)` for a relabelling;
* `nonempty_equiv_of_mutEquiv`: mutation equivalent 2-finite quivers have isomorphic groups.
-/

namespace QuiverMutation

namespace BarotMarsh

open FiniteType

variable {n : ℕ}

/-- **[BM, Prop. 5.2]** The elements `t_i` satisfy the defining relations of `W(μ_k B)`. -/
theorem isRep_tGen {G : Type*} [Group G] {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) {x : Fin n → G}
    (hx : IsRep B x) (k : Fin n) : IsRep (mutate k B) (tGen B k x) :=
  ⟨tGen_sq hx, fun _ _ hij => tGen_r2 hB h2 hx hij, fun ℓ w hw => tGen_r3 hB h2 hx ℓ w hw⟩

section Mut

/-- `φ : W(μ_k B) → W(B)`, `s'_i ↦ t_i`. -/
def phiHom {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) (k : Fin n) : W (mutate k B) →* W B :=
  (isRep_tGen hB h2 (W.isRep B) k).lift

lemma isRep_psi {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) (k : Fin n) : IsRep B (fun i => W.s (mutate k B) k * tGen (mutate k B) k (W.s (mutate k B)) i *
    (W.s (mutate k B) k)⁻¹) := by
  have h := isRep_tGen (mutate_isSkew hB) (h2.mutate k) (W.isRep (mutate k B)) k
  rw [mutate_mutate] at h
  exact h.conj _

/-- `ψ : W(B) → W(μ_k B)`, `s_i ↦ t'_i = s'_k t^{μ_k B}_i s'_k`. -/
def psiHom {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) (k : Fin n) : W B →* W (mutate k B) :=
  (isRep_psi hB h2 k).lift

lemma phiHom_s {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) (k j : Fin n) :
    phiHom hB h2 k (W.s (mutate k B) j) = tGen B k (W.s B) j := IsRep.lift_s _ _

lemma psiHom_s {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) (k j : Fin n) :
    psiHom hB h2 k (W.s B j) = W.s (mutate k B) k * tGen (mutate k B) k (W.s (mutate k B)) j *
      (W.s (mutate k B) k)⁻¹ := IsRep.lift_s _ _

lemma conj_conj_s {G : Type*} [Group G] {a b : G} (ha : a * a = 1) : a * (a * b * a) * a⁻¹ = b := by
  rw [inv_of_sq ha]
  calc a * (a * b * a) * a = (a * a) * b * (a * a) := by group
    _ = b := by rw [ha]; group

lemma phi_psi {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) (k i : Fin n) :
    phiHom hB h2 k (psiHom hB h2 k (W.s B i)) = W.s B i := by
  have hs := W.isRep B
  rw [psiHom_s]
  by_cases hpos : 0 < B i k
  · rw [tGen_nonpos (x := W.s (mutate k B)) (by rw [mut_col]; omega)]
    simp only [map_mul, map_inv, phiHom_s]
    rw [tGen_k hB, tGen_pos hpos]
    exact conj_conj_s (hs.r1 k)
  by_cases hneg : B i k < 0
  · rw [tGen_pos (x := W.s (mutate k B)) (by rw [mut_col]; omega)]
    simp only [map_mul, map_inv, phiHom_s]
    rw [tGen_k hB, tGen_nonpos hpos]
    exact conj_conj_s (hs.r1 k)
  · have h0 : B i k = 0 := by omega
    rw [tGen_nonpos (x := W.s (mutate k B)) (by rw [mut_col]; omega)]
    simp only [map_mul, map_inv, phiHom_s]
    rw [tGen_k hB, tGen_nonpos hpos, inv_of_sq (hs.r1 k)]
    exact hs.conj_self (hs.comm (by rw [hB, h0, neg_zero]))

lemma psi_phi {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) (k i : Fin n) :
    psiHom hB h2 k (phiHom hB h2 k (W.s (mutate k B) i)) = W.s (mutate k B) i := by
  have hs := W.isRep (mutate k B)
  have hB' : IsSkew (mutate k B) := mutate_isSkew hB
  have hψk : psiHom hB h2 k (W.s B k) = W.s (mutate k B) k := by
    rw [psiHom_s, tGen_k hB', inv_of_sq (hs.r1 k), mul_assoc, hs.r1, mul_one]
  rw [phiHom_s]
  by_cases hpos : 0 < B i k
  · rw [tGen_pos hpos, map_mul, map_mul, hψk, psiHom_s,
      tGen_nonpos (x := W.s (mutate k B)) (by rw [mut_col]; omega)]
    calc W.s (mutate k B) k * (W.s (mutate k B) k * W.s (mutate k B) i * (W.s (mutate k B) k)⁻¹) *
          W.s (mutate k B) k
        = (W.s (mutate k B) k * W.s (mutate k B) k) * W.s (mutate k B) i := by group
      _ = W.s (mutate k B) i := by rw [hs.r1, one_mul]
  rw [tGen_nonpos hpos, psiHom_s]
  by_cases hneg : B i k < 0
  · rw [tGen_pos (x := W.s (mutate k B)) (by rw [mut_col]; omega)]
    exact conj_conj_s (hs.r1 k)
  · have h0 : B i k = 0 := by omega
    rw [tGen_nonpos (x := W.s (mutate k B)) (by rw [mut_col]; omega), inv_of_sq (hs.r1 k)]
    exact hs.conj_self (hs.comm (by rw [mut_row, hB, h0]; simp))

/-- **[BM, Theorem 5.4 (a)]** For a skew-symmetric 2-finite (finite type) `B` and a vertex `k`,
`W(B) ≃* W(μ_k B)`. -/
def mutateEquiv {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) (k : Fin n) : W B ≃* W (mutate k B) :=
  MonoidHom.toMulEquiv (psiHom hB h2 k) (phiHom hB h2 k)
    (W.hom_ext fun i => phi_psi hB h2 k i) (W.hom_ext fun i => psi_phi hB h2 k i)

end Mut

/-! ### Relabelling -/

lemma cycleWord_comp {G : Type*} [Monoid G] (x : Fin n → G) (f : Fin n → Fin n) {ℓ : ℕ}
    (w : Fin ℓ → Fin n) : cycleWord (fun i => x (f i)) w = cycleWord x (fun i => f (w i)) := by
  unfold cycleWord
  have e : List.ofFn (fun i => f (w i)) = (List.ofFn w).map f := by rw [List.map_ofFn]; rfl
  rw [e]
  simp only [List.map_map, ← List.map_tail, ← List.map_dropLast, List.map_reverse]
  rfl

lemma IsRep.relabel {G : Type*} [Group G] {B : Mat n} {x : Fin n → G} (hx : IsRep B x)
    (σ : Equiv.Perm (Fin n)) : IsRep (relabel σ B) (fun i => x (σ i)) := by
  refine ⟨fun i => hx.r1 _, fun i j hij => hx.r2 _ _ (σ.injective.ne hij), fun ℓ w hw => ?_⟩
  rw [cycleWord_comp]
  apply hx.r3
  exact ⟨⟨hw.1.three, σ.injective.comp hw.1.inj, hw.1.adj, hw.1.chordless⟩, hw.2⟩

lemma relabel_symm_relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) : relabel σ.symm (relabel σ B) = B := by
  ext i j; simp [relabel]

/-- `W(B_σ) ≃* W(B)` for a relabelling `σ`, `s_a ↦ s_{σ a}`. -/
def relabelEquiv (B : Mat n) (σ : Equiv.Perm (Fin n)) : W (relabel σ B) ≃* W B :=
  have h1 : IsRep (relabel σ B) (fun i => W.s B (σ i)) := (W.isRep B).relabel σ
  have h2 : IsRep B (fun i => W.s (relabel σ B) (σ.symm i)) := by
    have := (W.isRep (relabel σ B)).relabel σ.symm
    rwa [relabel_symm_relabel] at this
  MonoidHom.toMulEquiv h1.lift h2.lift
    (W.hom_ext fun i => by simp)
    (W.hom_ext fun i => by simp)

/-! ### Mutation equivalence -/

lemma nonempty_equiv_mutateSeq {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) (ks : List (Fin n)) :
    Nonempty (W B ≃* W (mutateSeq ks B)) := by
  induction ks generalizing B with
  | nil => exact ⟨MulEquiv.refl _⟩
  | cons k ks ih =>
    obtain ⟨e⟩ := ih (mutate_isSkew hB) (h2.mutate k)
    exact ⟨(mutateEquiv hB h2 k).trans e⟩

/-- Mutation equivalent 2-finite quivers have isomorphic groups `W`. -/
theorem nonempty_equiv_of_mutEquiv {B B' : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) (hm : MutEquiv B B') :
    Nonempty (W B ≃* W B') := by
  obtain ⟨ks, π, h⟩ := hm
  obtain ⟨e⟩ := nonempty_equiv_mutateSeq hB h2 ks
  rw [h] at e
  exact ⟨e.trans (relabelEquiv B' π)⟩

end BarotMarsh

end QuiverMutation

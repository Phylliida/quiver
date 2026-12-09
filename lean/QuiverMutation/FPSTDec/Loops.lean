import QuiverMutation.FPSTDec.Trop

/-!
# Tropical path maps, mutation loops, and the order invariant

Notes: `docs/formalization-survey/fpdec/THEOREM-S-PLAN.md` §B–D; astraprover's proof
(`docs/prover-prompts-2026-12-08/P1-PROOF.md` §1).

`PathMap B B' φ ε`: `φ` is the tropical map of a mutation sequence `ks` from `B` followed by an identification
`π` of the end matrix with `B'` (`mutateSeq ks B = relabel π B'`), and `ε = sign π · (-1)^{|ks|}`.
On the nonnegative orthant `P` such a map is linear with matrix `matP φ`, whose rows are sign-coherent and whose
determinant is `ε` (`PathMap.linear`, `PathMap.row_sc`, `PathMap.det`).
-/

namespace QuiverMutation.FPSTDec

open Matrix QuiverMutation

variable {n : ℕ}

/-- Nonnegative vectors. -/
def NN (x : Fin n → ℤ) : Prop := ∀ i, 0 ≤ x i

/-- Path maps (see the module docstring). -/
def PathMap (B B' : Mat n) (φ : (Fin n → ℤ) → (Fin n → ℤ)) (ε : ℤ) : Prop :=
  ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), mutateSeq ks B = relabel π B' ∧
    (∀ x, φ x = (tropSeq B ks x) ∘ π.symm) ∧ ε = (Equiv.Perm.sign π : ℤ) * (-1) ^ ks.length

/-- The matrix of a map on the standard basis vectors. -/
def matP (φ : (Fin n → ℤ) → (Fin n → ℤ)) : Mat n := Matrix.of fun c i => φ (Pi.single i 1) c

namespace PathMap

lemma refl (B : Mat n) : PathMap B B id 1 := ⟨[], 1, rfl, fun x => by simp, by simp⟩

lemma mu (B : Mat n) (k : Fin n) : PathMap B (mutate k B) (trop B k) (-1) :=
  ⟨[k], 1, rfl, fun x => by simp, by simp⟩

lemma relabel_to (B : Mat n) (π : Equiv.Perm (Fin n)) :
    PathMap B (relabel π B) (fun x => x ∘ π) (Equiv.Perm.sign π : ℤ) :=
  ⟨[], π.symm, (relabel_symm π B).symm, fun x => by simp, by simp⟩

lemma comp {B B' B'' : Mat n} {φ ψ : (Fin n → ℤ) → (Fin n → ℤ)} {ε ε' : ℤ} (h1 : PathMap B B' φ ε)
    (h2 : PathMap B' B'' ψ ε') : PathMap B B'' (ψ ∘ φ) (ε * ε') := by
  obtain ⟨ks, π, hB, hφ, hε⟩ := h1
  obtain ⟨ks', π', hB', hψ, hε'⟩ := h2
  refine ⟨ks ++ ks'.map π.symm, π.trans π', ?_, fun x => ?_, ?_⟩
  · rw [mutateSeq_append, hB, ← relabel_mutateSeq, List.map_map]
    simp only [Equiv.self_comp_symm, List.map_id, hB', relabel_relabel]
  · rw [tropSeq_append, hB]
    have key := tropSeq_relabel π B' (ks'.map π.symm) ((tropSeq B ks x) ∘ π.symm)
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at key
    rw [key, List.map_map, Equiv.self_comp_symm, List.map_id, Function.comp_apply, hψ, ← hφ]
    funext c
    simp [Equiv.symm_trans_apply]
  · rw [hε, hε', List.length_append, List.length_map, Equiv.Perm.sign_trans, pow_add]
    push_cast; ring

/-- The inverse path map. -/
lemma inv {B B' : Mat n} {φ : (Fin n → ℤ) → (Fin n → ℤ)} {ε : ℤ} (h : PathMap B B' φ ε) :
    ∃ ψ, PathMap B' B ψ ε ∧ (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y) := by
  obtain ⟨ks, π, hB, hφ, hε⟩ := h
  set E := mutateSeq ks B
  have h1 : PathMap B' E (fun y => y ∘ π) (Equiv.Perm.sign π : ℤ) := by
    have := relabel_to B' π; rw [← hB] at this; exact this
  have h2 : PathMap E B (tropSeq E ks.reverse) ((-1) ^ ks.length) :=
    ⟨ks.reverse, 1, by simp [E, mutateSeq_reverse], fun x => by simp, by simp⟩
  refine ⟨tropSeq E ks.reverse ∘ (fun y => y ∘ π), ?_, fun x => ?_, fun y => ?_⟩
  · have := h1.comp h2; rw [hε]; exact this
  · simp only [Function.comp_apply, hφ, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact tropSeq_reverse B ks x
  · simp only [Function.comp_apply, hφ]
    have := tropSeq_reverse E ks.reverse (y ∘ π)
    rw [List.reverse_reverse, mutateSeq_reverse] at this
    rw [this]; funext c; simp

lemma _root_.QuiverMutation.FPSTDec.mutateSeq_neg'' (ks : List (Fin n)) (B : Mat n) :
    mutateSeq ks (-B) = -mutateSeq ks B := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => simp only [mutateSeq_cons, mutate_neg', ih]

/-- Negating all exchange matrices conjugates by `x ↦ -x`. -/
lemma neg {B B' : Mat n} {φ : (Fin n → ℤ) → (Fin n → ℤ)} {ε : ℤ} (h : PathMap B B' φ ε) :
    PathMap (-B) (-B') (fun x => -φ (-x)) ε := by
  obtain ⟨ks, π, hB, hφ, hε⟩ := h
  refine ⟨ks, π, ?_, fun x => ?_, hε⟩
  · rw [mutateSeq_neg'' ks B, hB]; ext a b; simp
  · show -φ (-x) = _
    rw [hφ, tropSeq_neg]; funext c; simp

/-- **Linearity on `P`.** -/
lemma linear {B B' : Mat n} (hB : IsSkew B) {φ : (Fin n → ℤ) → (Fin n → ℤ)} {ε : ℤ}
    (h : PathMap B B' φ ε) {x : Fin n → ℤ} (hx : NN x) : φ x = matP φ *ᵥ x := by
  obtain ⟨ks, π, hB', hφ, hε⟩ := h
  have hlin := fun y (hy : NN y) => tropSeq_linear hB ks (x := y) hy
  funext c
  simp only [matP, mulVec, dotProduct, of_apply, hφ, Function.comp_apply]
  rw [hlin x hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hlin _ (fun j => by simp [Pi.single_apply]; split_ifs <;> simp)]
  simp only [Pi.single_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp; ring

lemma matP_apply {B B' : Mat n} (hB : IsSkew B) {φ : (Fin n → ℤ) → (Fin n → ℤ)} {ε : ℤ}
    (h : PathMap B B' φ ε) : ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)),
      (∀ c i, matP φ c i = (seedOf B ks).C i (π.symm c)) ∧ ε = (Equiv.Perm.sign π : ℤ) * (-1) ^ ks.length := by
  obtain ⟨ks, π, hB', hφ, hε⟩ := h
  refine ⟨ks, π, fun c i => ?_, hε⟩
  simp only [matP, of_apply, hφ, Function.comp_apply]
  rw [tropSeq_linear hB ks (fun j => by simp [Pi.single_apply]; split_ifs <;> simp)]
  simp only [Pi.single_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- Rows of `matP φ` are sign-coherent. -/
lemma row_sc {B B' : Mat n} (hB : IsSkew B) {φ : (Fin n → ℤ) → (Fin n → ℤ)} {ε : ℤ}
    (h : PathMap B B' φ ε) (c : Fin n) : (∀ i, 0 ≤ matP φ c i) ∨ (∀ i, matP φ c i ≤ 0) := by
  obtain ⟨ks, π, hm, -⟩ := h.matP_apply hB
  simp only [hm]
  exact SignCoh.rootSC_of_isSkew hB ks (π.symm c)

/-- `det (matP φ) = ε`. -/
lemma det {B B' : Mat n} (hB : IsSkew B) {φ : (Fin n → ℤ) → (Fin n → ℤ)} {ε : ℤ}
    (h : PathMap B B' φ ε) : (matP φ).det = ε := by
  obtain ⟨ks, π, hm, hε⟩ := h.matP_apply hB
  have : matP φ = ((seedOf B ks).C)ᵀ.submatrix π.symm id := by
    ext c i; rw [hm]; rfl
  rw [this, det_permute, det_transpose, det_seedOf_C hB, hε]
  simp

end PathMap

end QuiverMutation.FPSTDec

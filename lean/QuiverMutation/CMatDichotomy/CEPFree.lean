import QuiverMutation.NormRoute.NormFwd

/-!
# The CEP-free (r+3)-norm theorem, unconditional for presentations on at most five generators

`docs/formalization-survey/misc/CEPFREE-ASSESSMENT.md` (agent MISC3). The norm route proved the
(r+3)-norm presentation theorem without Ol'shanskii's congruence extension property
(`NormRoute.normThm`, `NormRoute/NormFwd.lean`): for window-certified twisting words `ξ`, `u = 1` in
`⟨Fin k | rels⟩` iff `z_u ∈ ⟨⟨θ(g) g : g ∈ TLN rels ξ⟩⟩`. Its only hypothesis is the window certificate `WinHyp`
for the σ-closed family `hh (hJn ξ)`. This file discharges it for every `k ≤ 5`, using the first `k + 1` of the
six certified Collatz words (`NormRoute.winHyp_col`), and removes the two trivial norms `θ(T) T = θ(G) G = 1`:

* `winHyp_comp`: a window certificate restricts along an injective reindexing;
* `winHyp_hh_castLE`: the σ-closed family of a subfamily of `hCol` is certified;
* **`normThm_le5`**: for every `k ≤ 5`, every relator list `rels` on `k` generators and every word `u`:
  `u = 1` in `⟨Fin k | rels⟩` iff `z_u` lies in the normal closure of the **`r + 3` norms**
  `N(T⁴G), N(acd), N(adc), N(q_i T)` (`i < r = rels.length`), where `N(w) = θ(w) w`.
-/

namespace CMatDichotomy

open SmallCancel SmallCancel.FP SmallCancel.TheoremJ Tang WordProblem NormRoute

/-- A window certificate restricts along an injective reindexing. -/
theorem winHyp_comp {W W' n L : ℕ} {h : Fin W → List (Fin 3)} (hW : WinHyp h n L) (g : Fin W' → Fin W)
    (hg : Function.Injective g) : WinHyp (h ∘ g) n L where
  len j := hW.len (g j)
  pos := hW.pos
  L2 := hW.L2
  inj k₁ k₂ ε₁ ε₂ p₁ p₂ hp₁ hp₂ he := by
    obtain ⟨a, b, c⟩ := hW.inj (g k₁) (g k₂) ε₁ ε₂ p₁ p₂ hp₁ hp₂ he
    exact ⟨hg a, b, c⟩
  bound := hW.bound

/-- The reindexing of the σ-closed family along `Fin.castLE`. -/
def hhIdx {k m : ℕ} (hk : k ≤ m) : Fin ((k + 1) + (k + 1)) → Fin ((m + 1) + (m + 1)) :=
  Fin.addCases (fun j => Fin.castAdd (m + 1) (Fin.castLE (by omega) j))
    (fun j => Fin.natAdd (m + 1) (Fin.castLE (by omega) j))

theorem hhIdx_injective {k m : ℕ} (hk : k ≤ m) : Function.Injective (hhIdx hk) := by
  intro i j e
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [hhIdx, Fin.addCases_left, Fin.addCases_right, Fin.ext_iff, Fin.coe_castAdd, Fin.coe_natAdd,
      Fin.coe_castLE] at e ⊢ <;> omega

theorem hh_comp_castLE {k m : ℕ} (hk : k ≤ m) (h : Fin (m + 1) → List (Fin 3)) :
    hh (h ∘ Fin.castLE (by omega)) = hh h ∘ hhIdx hk := by
  funext i
  induction i using Fin.addCases <;>
    simp only [hh, hhIdx, Fin.append_left, Fin.append_right, Fin.addCases_left, Fin.addCases_right,
      Function.comp_apply]

/-- The first `k + 1` Collatz certificate words (`k ≤ 5`). -/
def ξLe (k : ℕ) (hk : k ≤ 5) : Fin (k + 1) → XYWord := fun j => ξCol (Fin.castLE (by omega) j)

/-- **The window certificate for the first `k + 1` Collatz words**, `k ≤ 5`. -/
theorem winHyp_hh_castLE {k : ℕ} (hk : k ≤ 5) : WinHyp (hh (hJn (ξLe k hk))) 146 23 := by
  have e : hJn (ξLe k hk) = hCol ∘ Fin.castLE (by omega) := rfl
  rw [e, hh_comp_castLE hk]
  exact winHyp_comp winHyp_col _ (hhIdx_injective hk)

theorem hJn_ξLe_reduced {k : ℕ} (hk : k ≤ 5) : ∀ j, (hJn (ξLe k hk) j).IsChain (· ≠ ·) :=
  fun j => hCol_reduced (Fin.castLE (by omega) j)

/-- The `r + 3` genuine norms: `T⁴G`, `acd`, `adc` and `q_i T` (`i < r`). -/
def TL3 {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord) : List W2 :=
  t4gW :: acdW :: adcW :: rels.map (qTW ξ)

theorem length_TL3 {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord) :
    (TL3 rels ξ).length = rels.length + 3 := by
  simp [TL3]

/-- The norms of `T` and `G` are trivial, so `TLN` and the `r + 3` norms have the same normal closure. -/
theorem nsubJ_TLN_eq {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord) :
    NsubJ (TLN rels ξ) = NsubJ (TL3 rels ξ) := by
  have hT : TLN rels ξ = [(0, true)] :: [(1, true)] :: TL3 rels ξ := rfl
  apply le_antisymm
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [hT] at hw
    rcases List.mem_cons.1 hw with rfl | hw
    · have : thetaA (FreeGroup.mk [((0 : Fin 2), true)]) * FreeGroup.mk [((0 : Fin 2), true)] = 1 := by
        rw [show FreeGroup.mk [((0 : Fin 2), true)] = FreeGroup.of 0 from rfl, thetaA_of, inv_mul_cancel]
      rw [this]; exact one_mem _
    rcases List.mem_cons.1 hw with rfl | hw
    · have : thetaA (FreeGroup.mk [((1 : Fin 2), true)]) * FreeGroup.mk [((1 : Fin 2), true)] = 1 := by
        rw [show FreeGroup.mk [((1 : Fin 2), true)] = FreeGroup.of 1 from rfl, thetaA_of, inv_mul_cancel]
      rw [this]; exact one_mem _
    · exact Subgroup.subset_normalClosure ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact Subgroup.subset_normalClosure ⟨_, ⟨w, by rw [hT]; simp [hw], rfl⟩, rfl⟩

/-- **The CEP-free (r+3)-norm theorem, unconditional for at most five generators.** For every `k ≤ 5`, every
finite relator list `rels` on `k` generators and every word `u`: `u = 1` in `⟨Fin k | rels⟩` iff
`z_u = κ([h_x, u(h)])` lies in the normal closure in `F(T, G)` of the `r + 3` norms `θ(g) g`,
`g ∈ {T⁴G, acd, adc} ∪ {q_i T}` (`a = G`, `c = TGT⁻¹`, `d = T⁻¹GT`, `q_i = κ(R_i(h))`). The certificate words
are the first `k + 1` Collatz words; no congruence extension property is used (the reverse direction is the
explicit σ-symmetric small-cancellation embedding `NormRoute.symm_twist_mem_iff`). -/
theorem normThm_le5 {k : ℕ} (hk : k ≤ 5) (rels : List (Word k)) (u : Word k) :
    IsTrivial rels u ↔ FreeGroup.mk (zW (ξLe k hk) u) ∈ NsubJ (TL3 rels (ξLe k hk)) := by
  rw [← nsubJ_TLN_eq]
  exact normThm rels (ξLe k hk) (winHyp_hh_castLE hk) (hJn_ξLe_reduced hk) u

end CMatDichotomy

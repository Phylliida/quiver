import QuiverMutation.WordProblem.BaseGroup
import QuiverMutation.WordProblem.Defs

/-!
# Two generators suffice: the Higman–Neumann–Neumann embedding (milestone S-B1)

`docs/size-reduction/BLUEPRINT-S.md`, §3.2–3.3 (Higman–Neumann–Neumann 1949; Lyndon–Schupp IV,
Thm 3.1). A finite presentation `⟨a₁, …, a_k | R⟩` is turned into a presentation on two generators
`a = 0`, `t = 1`: every letter `a_j` is replaced by the word
`w_{j+1} = t² a^{-i} t⁻¹ a t a^{i} t⁻² a^{-i} t a⁻¹ t⁻¹ a^{i}` (`i = j + 1`, length `4 i + 10`).

* `twoGenWord`, `twoGenRels` (computable), `wW_length`, `twoGenRels_length`;
* **`isTrivial_twoGen_iff : IsTrivial (twoGenRels rels) (twoGenWord u) ↔ IsTrivial rels u`.**

Proof. Let `P` be the presented group and `Q = P ∗ F(a, b)`. In `F(a, b)` the elements
`b^{-i} a b^{i}` (`0 ≤ i ≤ k`) are a free basis (`fA_inj`), and in `Q` so are `g_i a^{-i} b a^{i}` with
`g_0 = 1`, `g_i = a_i` (`fB_inj`); both via maps to the committed base group `G = F(ℤ²) ⋊ ℤ²`, where the
basis elements go to `t(i, 0)`. The HNN extension `K` of `Q` identifying the two subgroups contains
`Q` (`HNNExtension.of_injective`) and satisfies `a_i = w_i(a, t)` (`evalW_wW`). So `ψ : ⟨a, t | twoGenRels⟩ → K`
is defined and sends `twoGenWord u` to `u ∈ P ⊆ K` (⟹); the substitution `a_j ↦ w_{j+1}` gives (⟸).
-/

namespace WordProblem

/-! ### Freeness of the associated subgroups -/

/-- `aW i = b^{-i} a b^{i}` in `F(a, b)` (`a = of 0`, `b = of 1`). -/
def aW (i : ℕ) : FreeGroup (Fin 2) :=
  (FreeGroup.of 1) ^ (-(i : ℤ)) * FreeGroup.of 0 * (FreeGroup.of 1) ^ (i : ℤ)

/-- `F_{k+1} → F(a, b)`, basis to the `aW i`. -/
def fA (k : ℕ) : FreeGroup (Fin (k + 1)) →* FreeGroup (Fin 2) := FreeGroup.lift fun i => aW i.val

/-- `a ↦ t(0,0)`, `b ↦ x`. -/
def ρA : FreeGroup (Fin 2) →* G := FreeGroup.lift ![T0, X]

theorem ρA_aW (i : ℕ) : ρA (aW i) = tt i 0 := by
  simp [aW, ρA, tt_eq]

theorem inl_map_injective (k : ℕ) :
    Function.Injective ((SemidirectProduct.inl (φ := shiftAut)).comp
      (FreeGroup.map fun i : Fin (k + 1) => ((i.val : ℤ), (0 : ℤ)))) := by
  refine SemidirectProduct.inl_injective.comp (FreeGroup.map_injective ?_)
  intro i j hij
  simp only [Prod.mk.injEq, Nat.cast_inj, and_true] at hij
  exact Fin.ext hij

/-- **Lemma B.1**: the `b^{-i} a b^{i}` are a free basis. -/
theorem fA_inj (k : ℕ) : Function.Injective (fA k) := by
  have h : ρA.comp (fA k) =
      (SemidirectProduct.inl).comp (FreeGroup.map fun i : Fin (k + 1) => ((i.val : ℤ), (0 : ℤ))) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [MonoidHom.comp_apply, fA, FreeGroup.lift_apply_of, ρA_aW, FreeGroup.map.of]; rfl
  intro x y hxy
  apply inl_map_injective k
  have := congrArg ρA hxy
  simpa [← h] using this

variable {P : Type*} [Group P]

/-- `bW g i = g_i a^{-i} b a^{i}` in `P ∗ F(a, b)`. -/
def bW (g : ℕ → P) (i : ℕ) : Monoid.Coprod P (FreeGroup (Fin 2)) :=
  Monoid.Coprod.inl (g i) * Monoid.Coprod.inr
    ((FreeGroup.of 0) ^ (-(i : ℤ)) * FreeGroup.of 1 * (FreeGroup.of 0) ^ (i : ℤ))

/-- `F_{k+1} → P ∗ F(a, b)`, basis to the `bW g i`. -/
def fB (g : ℕ → P) (k : ℕ) : FreeGroup (Fin (k + 1)) →* Monoid.Coprod P (FreeGroup (Fin 2)) :=
  FreeGroup.lift fun i => bW g i.val

/-- `a ↦ x`, `b ↦ t(0,0)`. -/
def ρB : FreeGroup (Fin 2) →* G := FreeGroup.lift ![X, T0]

/-- **Lemma B.2**: the `g_i a^{-i} b a^{i}` are a free basis. -/
theorem fB_inj (g : ℕ → P) (k : ℕ) : Function.Injective (fB g k) := by
  have h : (ρB.comp Monoid.Coprod.snd).comp (fB g k) =
      (SemidirectProduct.inl).comp (FreeGroup.map fun i : Fin (k + 1) => ((i.val : ℤ), (0 : ℤ))) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    have : ρB ((FreeGroup.of 0) ^ (-(i.val : ℤ)) * FreeGroup.of 1 * (FreeGroup.of 0) ^ (i.val : ℤ)) =
        tt i.val 0 := by
      simp [ρB, tt_eq]
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, fB, FreeGroup.lift_apply_of, bW, map_mul,
      Monoid.Coprod.snd_apply_inl, Monoid.Coprod.snd_apply_inr, one_mul, this]
    simp only [MonoidHom.comp_apply, FreeGroup.map.of]; rfl
  intro x y hxy
  apply inl_map_injective k
  have := congrArg (ρB.comp Monoid.Coprod.snd) hxy
  simpa [← h] using this

/-! ### The words -/

/-- `w_i = t² a^{-i} t⁻¹ a t a^{i} t⁻² a^{-i} t a⁻¹ t⁻¹ a^{i}` on the generators `a = 0`, `t = 1`. -/
def wW (i : ℕ) : Word 2 :=
  [(1, true), (1, true)] ++ List.replicate i (0, false) ++ [(1, false), (0, true), (1, true)] ++
    List.replicate i (0, true) ++ [(1, false), (1, false)] ++ List.replicate i (0, false) ++
    [(1, true), (0, false), (1, false)] ++ List.replicate i (0, true)

theorem wW_length (i : ℕ) : (wW i).length = 4 * i + 10 := by
  simp only [wW, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  ring

/-- The word on two generators: `(j, true) ↦ w_{j+1}`, `(j, false) ↦ w_{j+1}⁻¹`. -/
def twoGenWord {k : ℕ} (u : Word k) : Word 2 :=
  u.flatMap fun p => if p.2 then wW (p.1.val + 1) else invWord (wW (p.1.val + 1))

/-- The relators on two generators. -/
def twoGenRels {k : ℕ} (rels : List (Word k)) : List (Word 2) := rels.map twoGenWord

theorem twoGenRels_length {k : ℕ} (rels : List (Word k)) :
    (twoGenRels rels).length = rels.length := List.length_map _

/-! ### Evaluation lemmas -/

theorem evalW_twoGenWord {H : Type*} [Group H] (h : Fin 2 → H) {k : ℕ} (u : Word k) :
    evalW h (twoGenWord u) = evalW (fun j : Fin k => evalW h (wW (j.val + 1))) u := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    obtain ⟨j, b⟩ := p
    show evalW h ((if b then wW (j.val + 1) else invWord (wW (j.val + 1))) ++ twoGenWord u) = _
    rw [evalW_append, ih, evalW_cons]
    cases b <;> simp [evalW_invWord]

theorem evalW_hom {H H' : Type*} [Group H] [Group H'] (f : H →* H') {k : ℕ} (g : Fin k → H)
    (w : Word k) : evalW (fun i => f (g i)) w = f (evalW g w) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    rw [evalW_cons, evalW_cons, ih, map_mul]
    cases b <;> simp

theorem mk_eq_lift_of' {k : ℕ} (rels : Set (FreeGroup (Fin k))) :
    PresentedGroup.mk rels = FreeGroup.lift PresentedGroup.of := by
  apply FreeGroup.ext_hom; intro x
  rw [FreeGroup.lift_apply_of]
  rfl

theorem evalW_of {k : ℕ} (rels : Set (FreeGroup (Fin k))) (w : Word k) :
    evalW (PresentedGroup.of (rels := rels)) w = PresentedGroup.mk rels (FreeGroup.mk w) := by
  rw [mk_eq_lift_of', lift_mk_eq_evalW]

theorem toGroup_mk {k : ℕ} {rels : Set (FreeGroup (Fin k))} {H : Type*} [Group H] {f : Fin k → H}
    (h : ∀ r ∈ rels, FreeGroup.lift f r = 1) (w : Word k) :
    PresentedGroup.toGroup h (PresentedGroup.mk rels (FreeGroup.mk w)) = evalW f w := by
  rw [← evalW_of, ← evalW_hom]
  congr 1
  funext i
  exact PresentedGroup.toGroup.of h

/-! ### The HNN extension -/

namespace TwoGenHNN

variable {k : ℕ} (rels : List (Word k))

/-- The generators of the presented group, from index `1`: `gG 0 = 1`, `gG (j + 1) = a_j`. -/
def gG : ℕ → PresentedGroup (relSet rels)
  | 0 => 1
  | j + 1 => if h : j < k then PresentedGroup.of ⟨j, h⟩ else 1

/-- `Q = P ∗ F(a, b)`. -/
abbrev QT := Monoid.Coprod (PresentedGroup (relSet rels)) (FreeGroup (Fin 2))

theorem hA : Function.Injective ((Monoid.Coprod.inr : FreeGroup (Fin 2) →* QT rels).comp (fA k)) :=
  Monoid.Coprod.inr_injective.comp (fA_inj k)

theorem hB : Function.Injective (fB (gG rels) k) := fB_inj _ k

/-- The identification of the two free subgroups, basis to basis. -/
noncomputable def φT : ((Monoid.Coprod.inr : FreeGroup (Fin 2) →* QT rels).comp (fA k)).range ≃*
    (fB (gG rels) k).range :=
  (MonoidHom.ofInjective (hA rels)).symm.trans (MonoidHom.ofInjective (hB rels))

/-- The HNN extension `K`. -/
abbrev KH := HNNExtension (QT rels) _ _ (φT rels)

theorem conj_aW (i : Fin (k + 1)) :
    (HNNExtension.t : KH rels) * HNNExtension.of (Monoid.Coprod.inr (aW i.val)) * HNNExtension.t⁻¹ =
      HNNExtension.of (bW (gG rels) i.val) := by
  have h := HNNExtension.equiv_eq_conj (φ := φT rels)
    (MonoidHom.ofInjective (hA rels) (FreeGroup.of i))
  have e1 : ((φT rels (MonoidHom.ofInjective (hA rels) (FreeGroup.of i)) : _) : QT rels) =
      bW (gG rels) i.val := by
    rw [φT, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MonoidHom.ofInjective_apply]
    simp only [fB, FreeGroup.lift_apply_of]
  have e2 : ((MonoidHom.ofInjective (hA rels) (FreeGroup.of i) : _) : QT rels) =
      Monoid.Coprod.inr (aW i.val) := by
    rw [MonoidHom.ofInjective_apply]
    simp only [MonoidHom.comp_apply, fA, FreeGroup.lift_apply_of]
  rw [e1, e2] at h
  exact h.symm

/-- **`a_j = w_{j+1}(a, t)` in `K`.** -/
theorem evalW_wW (j : Fin k) :
    evalW ![(HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 0)) : KH rels), HNNExtension.t]
      (wW (j.val + 1)) = HNNExtension.of (Monoid.Coprod.inl (PresentedGroup.of j)) := by
  set α : KH rels := HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 0)) with hα
  set β : KH rels := HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 1)) with hβ
  set τ : KH rels := HNNExtension.t with hτ
  set g : KH rels := HNNExtension.of (Monoid.Coprod.inl (PresentedGroup.of j)) with hg
  have h0 := conj_aW rels 0
  have hi := conj_aW rels ⟨j.val + 1, by omega⟩
  have hgj : gG rels (j.val + 1) = PresentedGroup.of j := by
    simp [gG, j.2]
  simp only [aW, bW, Fin.val_zero, Nat.cast_zero, neg_zero, zpow_zero, one_mul, mul_one, gG,
    map_one] at h0
  simp only [aW, bW, map_mul, map_zpow, hgj] at hi
  rw [← hα, ← hβ, ← hτ] at h0
  rw [← hα, ← hβ, ← hτ, ← hg] at hi
  have hβn : ∀ n : ℤ, β ^ n = τ * α ^ n * τ⁻¹ := by
    intro n; rw [← h0, conj_zpow]
  rw [hβn, hβn, ← h0] at hi
  have hg' := eq_mul_inv_of_mul_eq hi.symm
  rw [hg']
  simp only [wW, evalW_append, evalW_cons, evalW_nil, evalW_replicate_true, evalW_replicate_false,
    cond_true, cond_false, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  push_cast
  group

end TwoGenHNN

/-! ### Triviality is preserved -/

open TwoGenHNN in
/-- **Theorem B**: the two-generator presentation has the same word problem. -/
theorem isTrivial_twoGen_iff {k : ℕ} (rels : List (Word k)) (u : Word k) :
    IsTrivial (twoGenRels rels) (twoGenWord u) ↔ IsTrivial rels u := by
  rw [isTrivial_iff_mk, isTrivial_iff_mk]
  constructor
  · intro h
    -- `ψ : ⟨a, t | twoGenRels⟩ → K`
    let f : Fin 2 → KH rels := ![HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 0)), HNNExtension.t]
    have hsub : ∀ w : Word k, evalW f (twoGenWord w) =
        HNNExtension.of (Monoid.Coprod.inl (PresentedGroup.mk (relSet rels) (FreeGroup.mk w))) := by
      intro w
      have hf : (fun j : Fin k => evalW f (wW (j.val + 1))) =
          fun j => HNNExtension.of (Monoid.Coprod.inl (PresentedGroup.of j)) :=
        funext fun j => evalW_wW rels j
      rw [evalW_twoGenWord, hf, ← evalW_of]
      exact evalW_hom ((HNNExtension.of : QT rels →* KH rels).comp Monoid.Coprod.inl)
        PresentedGroup.of w
    have hrel : ∀ r ∈ relSet (twoGenRels rels), FreeGroup.lift f r = 1 := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hw
      rw [lift_mk_eq_evalW, hsub, mk_relator_eq_one hR, map_one, map_one]
    have h2 := congrArg (PresentedGroup.toGroup hrel) h
    rw [toGroup_mk, hsub, map_one] at h2
    have h3 : (HNNExtension.of (Monoid.Coprod.inl (PresentedGroup.mk (relSet rels) (FreeGroup.mk u))) :
        KH rels) = HNNExtension.of (Monoid.Coprod.inl 1) := by
      rw [h2, map_one, map_one]
    exact Monoid.Coprod.inl_injective (HNNExtension.of_injective (φ := φT rels) h3)
  · intro h
    -- the substitution `a_j ↦ w_{j+1}`
    let f : Fin k → PresentedGroup (relSet (twoGenRels rels)) :=
      fun j => evalW PresentedGroup.of (wW (j.val + 1))
    have hsub : ∀ w : Word k, evalW f w =
        PresentedGroup.mk (relSet (twoGenRels rels)) (FreeGroup.mk (twoGenWord w)) := by
      intro w
      rw [← evalW_of, evalW_twoGenWord]
    have hrel : ∀ r ∈ relSet rels, FreeGroup.lift f r = 1 := by
      rintro _ ⟨R, hR, rfl⟩
      rw [lift_mk_eq_evalW, hsub]
      exact mk_relator_eq_one (List.mem_map_of_mem hR)
    have h2 := congrArg (PresentedGroup.toGroup hrel) h
    rw [toGroup_mk, hsub, map_one] at h2
    exact h2

end WordProblem

/-
Axiom check (`lean/scratch-SB/Axioms.lean`, 2026-11-30): `fA_inj`, `fB_inj`, `TwoGenHNN.evalW_wW`,
`isTrivial_twoGen_iff` depend on [propext, Classical.choice, Quot.sound].
-/

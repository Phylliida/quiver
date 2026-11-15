import QuiverMutation.Q1Axis
import QuiverMutation.ReflClass

/-!
# Theorem B′: completeness of the axis walk (writeup Theorem `walk`)

Let `B` be mutation equivalent to a connected wild acyclic quiver `Q₀`. There is an order `σ` (the
seed order of a seed of the cluster pattern of a slice quiver `Q₁` of `Q₀`) such that, for every
choice of normalized Perron functionals `λ±` and every set `S` of `n + 1` positive rationals, some
`s ∈ S` has the following properties:

* every descent from `sλ₊ + s⁻¹λ₋` terminates;
* from every terminal basis `Γ₀`, the walk along the axis `θ ↦ θλ₊ + λ₋` in either direction never
  meets a chamber whose Euler Gram matrix is not triangular (in some order), and can always
  continue;
* in one of the two directions, after a fixed number `N` of steps — whatever the choices among
  coinciding walls — the walk reaches a basis at which the `m = 0` certificate test succeeds
  (`CertifyOK0`: the coordinates of `e_1, …, e_n` are sign-coherent up to a global sign and pass
  `StOk`).

Not formalized: the stopping rule of the algorithm ("until the sign patterns have stabilized, or
more than `n` walls were met in one period"); the walk here is unbounded. The proof uses
Theorem M but not Lemma `tau-shift` or the sign test.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The certificate test of the axis walk (`Certify` with `m = 0`). -/
def CertifyOK0 (B : Mat n) (σ π : Equiv.Perm (Fin n)) (Γ : Fin n → Vec n) : Prop :=
  ∃ (g' : ℤ) (r : Fin n → Vec n), (g' = 1 ∨ g' = -1) ∧
    (∀ k, colMat (Γ ∘ π) *ᵥ r k = g' • simple k) ∧ (∀ k, r k ≠ 0) ∧
    (∀ k, Nonneg (r k) ∨ Nonpos (r k)) ∧
    StOk (companionAt B σ) (fun k => if Nonneg (r k) then 1 else -1)

lemma CertifyOK0.toCertifyOK {B : Mat n} {σ π : Equiv.Perm (Fin n)} {Γ : Fin n → Vec n}
    (h : CertifyOK0 B σ π Γ) : CertifyOK B σ π Γ := by
  obtain ⟨g', r, hg, hr, hr0, hsc, hst⟩ := h
  exact ⟨0, g', r, hg, fun k => by rw [hr k]; simp [coxPow], hr0, hsc, hst⟩

lemma CertifyOK0.of_neg {B : Mat n} {σ π : Equiv.Perm (Fin n)} {Γ : Fin n → Vec n}
    (h : CertifyOK0 B σ π (fun i => -Γ i)) : CertifyOK0 B σ π Γ := by
  obtain ⟨g', r, hg, hr, hr0, hsc, hst⟩ := h
  refine ⟨-g', r, by rcases hg with rfl | rfl <;> norm_num, fun k => ?_, hr0, hsc, hst⟩
  have hc : colMat ((fun i => -Γ i) ∘ π) = -colMat (Γ ∘ π) := by ext; simp [colMat]
  have h := hr k
  rw [hc, neg_mulVec] at h
  rw [neg_smul, ← h, neg_neg]

/-- The Euler Gram matrix of `Γ` is, in some order, upper unitriangular with nonpositive entries
above the diagonal. -/
def GramOK (U : Mat n) (Γ : Fin n → Vec n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), IsUnitri (gramOf U Γ π) ∧ ∀ a b, a < b → gramOf U Γ π a b ≤ 0

lemma GramOK.of_neg {U : Mat n} {Γ : Fin n → Vec n} (h : GramOK U (fun i => -Γ i)) :
    GramOK U Γ := by
  obtain ⟨π, h1, h2⟩ := h
  rw [gramOf_neg] at h1 h2
  exact ⟨π, h1, h2⟩

/-- Every basis reachable by the walk along `t ↦ a + t b` passes the Gram test, and the walk can
continue from it. -/
def WalkOK (U : Mat n) (a b : Fin n → ℝ) (Γ0 : Fin n → Vec n) : Prop :=
  ∀ Γ, Relation.ReflTransGen (WalkStep (U + Uᵀ) a b) Γ0 Γ →
    GramOK U Γ ∧ ∃ Γ', WalkStep (U + Uᵀ) a b Γ Γ'

/-- Every walk along `t ↦ a + t b` passes the certificate test after `N` steps. -/
def WalkReaches (B : Mat n) (σ : Equiv.Perm (Fin n)) (a b : Fin n → ℝ) (Γ0 : Fin n → Vec n) :
    Prop :=
  ∃ N : ℕ, ∀ walk : ℕ → (Fin n → Vec n), walk 0 = Γ0 →
    (∀ k < N, WalkStep (companionAt B σ + (companionAt B σ)ᵀ) a b (walk k) (walk (k + 1))) →
    ∃ π, CertifyOK0 B σ π (walk N)

lemma reach_neg {S : Mat n} {a b : Fin n → ℝ} {Γ0 Γ : Fin n → Vec n}
    (h : Relation.ReflTransGen (WalkStep S a b) Γ0 Γ) :
    Relation.ReflTransGen (WalkStep S (-a) (-b)) (fun i => -Γ0 i) (fun i => -Γ i) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (walkStep_neg hs)

lemma WalkOK.of_neg {U : Mat n} {a b : Fin n → ℝ} {Γ0 : Fin n → Vec n}
    (h : WalkOK U (-a) (-b) (fun i => -Γ0 i)) : WalkOK U a b Γ0 := by
  intro Γ hΓ
  obtain ⟨hg, Γ'', hs⟩ := h _ (reach_neg hΓ)
  refine ⟨hg.of_neg, fun i => -Γ'' i, ?_⟩
  have := walkStep_neg hs
  simpa using this

lemma WalkReaches.of_neg {B : Mat n} {σ : Equiv.Perm (Fin n)} {a b : Fin n → ℝ}
    {Γ0 : Fin n → Vec n} (h : WalkReaches B σ (-a) (-b) (fun i => -Γ0 i)) :
    WalkReaches B σ a b Γ0 := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun walk h0 hw => ?_⟩
  obtain ⟨π, hπ⟩ := hN (fun k i => -walk k i) (by simp only [h0]) (fun k hk => walkStep_neg (hw k hk))
  exact ⟨π, hπ.of_neg⟩

lemma frame_reach {S S0 L : Mat n} (hL : Lᵀ * S0 * L = S) {a b a0 b0 : Fin n → ℝ} {ca cb : ℝ}
    (hca : 0 < ca) (hcb : 0 < cb) (ha : ∀ v, ev a v = ca * ev a0 (L *ᵥ v))
    (hb : ∀ v, ev b v = cb * ev b0 (L *ᵥ v)) {Γ0 Γ : Fin n → Vec n}
    (h : Relation.ReflTransGen (WalkStep S a b) Γ0 Γ) :
    Relation.ReflTransGen (WalkStep S0 a0 b0) (fun i => L *ᵥ Γ0 i) (fun i => L *ᵥ Γ i) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (walkStep_map hL hca hcb ha hb hs)

/-- A basis mapped by `L` onto a slice chamber passes the Gram test. -/
lemma gramOK_of_slice {B L U : Mat n} (hgram : Lᵀ * companion B * L = U) {Γ : Fin n → Vec n}
    (h : ∃ (w : Mat n) (σ' π : Equiv.Perm (Fin n)), DerivedModel.IsSliceChamber B w σ' ∧
      ∀ a, L *ᵥ Γ (π a) = w *ᵥ simple (σ' a)) : GramOK U Γ := by
  obtain ⟨w, σ', π, ⟨-, hG1, hG2, -⟩, hπ⟩ := h
  have hGram : gramOf U Γ π = (colMat fun a => w *ᵥ simple (σ' a))ᵀ * companion B *
      colMat fun a => w *ᵥ simple (σ' a) := by
    ext a b
    simp only [gramOf]
    rw [transpose_colMat_mul_mul_apply, transpose_colMat_mul_mul_apply, ← hgram,
      ← bil_mulVec_mulVec]
    simp only [Function.comp_apply, hπ]
  exact ⟨π, hGram ▸ hG1, fun a b hab => hGram ▸ hG2 a b hab⟩

/- The theorems themselves (`TF.walk_conclusion`, `TF.theoremBp`, `TF.theoremBp_reject`) are in
`TheoremBpT.lean`: they are proved there without a derived model (formerly they used the axiom
`derivedModel_nonempty` for the slice quiver `Q₁`). -/


end QuiverMutation

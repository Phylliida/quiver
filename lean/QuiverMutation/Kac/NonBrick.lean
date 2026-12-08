import QuiverMutation.Kac.MatRep
import QuiverMutation.Kac.LinCount

/-!
# Non-bricks have idempotent or square-zero endomorphisms (KAC-PROOF.md, Proposition 5.5)

For a matrix representation `x` of dimension `β` over a finite field `F` with `β` primitive (no `d > 1`
divides all `βᵢ`): if `End x ≠ F · 1` then `End x` contains an idempotent `e ≠ 0, 1` or a square-zero
`e ≠ 0`, and the rank vector `γ = (rank eᵢ)ᵢ` satisfies `0 ≠ γ ≠ β`, `γ ≤ β`.
(If `x` is indecomposable and has no nonzero nilpotent endomorphism, `End x` is a finite division ring `D`,
each `F^{βᵢ}` is a `D`-module, so `dim_F D` divides every `βᵢ`.)
-/

namespace QuiverMutation.KacThm

open Module ST Gabriel Matrix

variable {n : ℕ} {B0 : Mat n} {F : Type} [Field F] [Fintype F] [DecidableEq F] {β : Fin n → ℕ}

/-- `x` is a brick: `End x = F · 1`. -/
def IsBrick (x : MR F B0 β) : Prop :=
  ∀ e : VM F β β, IsHomM x x e → ∃ c : F, e = fun i => c • (1 : Matrix (Fin (β i)) (Fin (β i)) F)

/-- The rank vector. -/
noncomputable def rkV (e : VM F β β) : Fin n → ℕ := fun i => (e i).rank

lemma eq_zero_of_rank_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) F} (h : A.rank = 0) : A = 0 := by
  have : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h
  apply Matrix.toLin'.injective
  rw [map_zero]
  refine LinearMap.ext fun v => ?_
  have hv : A.mulVecLin v ∈ LinearMap.range A.mulVecLin := LinearMap.mem_range_self _ v
  rw [this, Submodule.mem_bot] at hv
  exact hv

lemma eq_one_of_idem_rank {m : ℕ} {A : Matrix (Fin m) (Fin m) F} (hA : A * A = A) (h : A.rank = m) :
    A = 1 := by
  have hr : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq; rw [Module.finrank_fin_fun]; exact h
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_one]
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, hw⟩ : v ∈ LinearMap.range A.mulVecLin := hr ▸ Submodule.mem_top
  change A.mulVecLin w = v at hw
  change A *ᵥ v = v
  rw [← hw]
  change A *ᵥ (A *ᵥ w) = A *ᵥ w
  rw [Matrix.mulVec_mulVec, hA]

lemma two_mul_rank_le_of_sq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) F} (hA : A * A = 0) :
    2 * A.rank ≤ m := by
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    change A *ᵥ (A *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, hA, Matrix.zero_mulVec]
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at h2
  change A.rank ≤ _ at h1
  change A.rank + _ = m at h2
  omega

lemma rkV_le (e : VM F β β) : rkV e ≤ β := fun i => Matrix.rank_le_width (e i)

lemma rkV_ne_zero {e : VM F β β} (he : e ≠ 0) : rkV e ≠ 0 := by
  intro h
  apply he
  funext i
  exact eq_zero_of_rank_zero (congrFun h i)

lemma isHomM_pow {x : MR F B0 β} {f : VM F β β} (hf : IsHomM x x f) (N : ℕ) :
    IsHomM x x (fun i => f i ^ N) := by
  induction N with
  | zero => simpa using (isHomM_one : IsHomM x x _)
  | succ N ih =>
    have := isHomM_comp ih hf
    simpa [pow_succ'] using this

/-- The matrices of a power of a homomorphism. -/
lemma matOfHom_npow {x : MR F B0 β} (f : HomSp (ofM x) (ofM x)) (N : ℕ) :
    matOfHom (HomSp.npow f N) = fun i => matOfHom f i ^ N := by
  induction N with
  | zero => exact matOfHom_id
  | succ N ih =>
    change matOfHom (HomSp.comp f (HomSp.npow f N)) = _
    rw [matOfHom_comp, ih]
    funext i; rw [pow_succ']

/-- **Non-brick witnesses.** -/
theorem nonbrick_witness (hβ0 : β ≠ 0) (hp : ∀ d : ℕ, 1 < d → ¬ ∀ i, d ∣ β i) (x : MR F B0 β)
    (hx : ¬ IsBrick x) :
    ∃ e : VM F β β, IsHomM x x e ∧ rkV e ≠ 0 ∧ rkV e ≠ β ∧
      ((∀ i, e i * e i = e i) ∨ ((∀ i, e i * e i = 0) ∧ e ≠ 0)) := by
  classical
  by_cases hind : IsIndec (ofM x)
  swap
  · -- a nontrivial idempotent
    rw [isIndec_ofM_iff] at hind
    push Not at hind
    obtain ⟨e, he, hee, hne0, hne1⟩ := hind hβ0
    refine ⟨e, he, rkV_ne_zero hne0, fun h => hne1 ?_, Or.inl hee⟩
    funext i
    exact eq_one_of_idem_rank (hee i) (congrFun h i)
  · -- indecomposable
    by_cases hnil : ∃ f : VM F β β, IsHomM x x f ∧ f ≠ 0 ∧ ∃ N, (fun i => f i ^ N) = 0
    · obtain ⟨f, hf, hf0, hN⟩ := hnil
      set N0 := Nat.find hN
      have hN0 : (fun i => f i ^ N0) = 0 := Nat.find_spec hN
      have hpos : 2 ≤ N0 := by
        by_contra hlt
        push Not at hlt
        interval_cases h : N0
        · -- `f^0 = 1 ≠ 0`
          obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
            by_contra hc; push Not at hc; exact hβ0 (funext hc)
          have := congrFun (congrFun (congrFun hN0 i) ⟨0, Nat.pos_of_ne_zero hi⟩) ⟨0, Nat.pos_of_ne_zero hi⟩
          simp at this
        · apply hf0; funext i; have := congrFun hN0 i; simpa using this
      set ψ : VM F β β := fun i => f i ^ (N0 - 1)
      have hψ0 : ψ ≠ 0 := Nat.find_min hN (show N0 - 1 < N0 by omega)
      have hψsq : ∀ i, ψ i * ψ i = 0 := by
        intro i
        simp only [ψ, ← pow_add]
        have : N0 - 1 + (N0 - 1) = N0 + (N0 - 2) := by omega
        rw [this, pow_add]
        have h0 := congrFun hN0 i
        simp only [Pi.zero_apply] at h0
        rw [h0, Matrix.zero_mul]
      refine ⟨ψ, isHomM_pow hf _, rkV_ne_zero hψ0, fun h => ?_, Or.inr ⟨hψsq, hψ0⟩⟩
      apply hβ0
      funext i
      have h2 := two_mul_rank_le_of_sq_zero (hψsq i)
      have h3 := congrFun h i
      simp only [rkV] at h3
      simp only [Pi.zero_apply]
      omega
    · -- `End x` is a division ring
      push Not at hnil
      exfalso
      obtain ⟨e, he, hens⟩ : ∃ e : VM F β β, IsHomM x x e ∧ ¬ ∃ c : F, e = fun i => c • (1 : Matrix _ _ F) := by
        by_contra hc; push Not at hc; exact hx hc
      -- the endomorphism algebra
      let D : Subalgebra F (VM F β β) :=
        { carrier := {e | IsHomM x x e}
          mul_mem' := fun {a b} ha hb => by
            have := isHomM_comp hb ha
            simpa using this
          add_mem' := fun ha hb => isHomM_add ha hb
          algebraMap_mem' := fun c => by
            have := isHomM_smul c (isHomM_one (M := x))
            convert this using 1
            funext i; simp [Algebra.algebraMap_eq_smul_one] }
      -- every nonzero element is a unit
      have hunit : ∀ a : D, IsUnit a ∨ a = 0 := by
        intro a
        by_cases ha : a = 0
        · exact Or.inr ha
        left
        have ha0 : (a : VM F β β) ≠ 0 := fun h => ha (Subtype.ext h)
        have hfit := fitting hind (homOfM (a : VM F β β) a.2)
        rcases hfit with ⟨N, hN⟩ | hinv
        · exfalso
          have := congrArg matOfHom hN
          rw [matOfHom_npow, matOfHom_homOfM, matOfHom_zero] at this
          exact hnil a a.2 ha0 N this
        · set u := HomSp.inv hinv
          have h1 := congrArg matOfHom (HomSp.inv_comp hinv)
          have h2 := congrArg matOfHom (HomSp.comp_inv hinv)
          rw [matOfHom_comp, matOfHom_homOfM, matOfHom_id] at h1 h2
          refine ⟨⟨a, ⟨matOfHom u, isHomM_matOfHom u⟩, ?_, ?_⟩, rfl⟩
          · apply Subtype.ext; funext i; exact congrFun h2 i
          · apply Subtype.ext; funext i; exact congrFun h1 i
      obtain ⟨i0, hi0⟩ : ∃ i, β i ≠ 0 := by
        by_contra hc; push Not at hc; exact hβ0 (funext hc)
      haveI : Nontrivial D := ⟨⟨0, 1, fun h => by
        have := congrFun (congrFun (congrFun (congrArg Subtype.val h) i0) ⟨0, Nat.pos_of_ne_zero hi0⟩)
          ⟨0, Nat.pos_of_ne_zero hi0⟩
        simp at this⟩⟩
      letI : DivisionRing D := DivisionRing.ofIsUnitOrEqZero hunit
      haveI : Fintype D := Fintype.ofFinite D
      -- `dim_F D ≥ 2`
      set dF := finrank F D
      have hdF : 2 ≤ dF := by
        have hpos : 0 < dF := Module.finrank_pos
        by_contra hlt
        have h1 : dF = 1 := by omega
        have h1' := (finrank_eq_one_iff_of_nonzero' (1 : D) one_ne_zero).1 h1 ⟨e, he⟩
        obtain ⟨c, hc⟩ := h1'
        apply hens
        refine ⟨c, ?_⟩
        have h2 : ((c • (1 : D) : D) : VM F β β) = e := congrArg Subtype.val hc
        rw [← h2]
        funext i; simp
      -- `dF ∣ βᵢ` for every `i`
      apply hp dF (by omega)
      intro i
      let ρ : D →+* Module.End F (Fin (β i) → F) :=
        (Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom).comp
          ((Pi.evalRingHom (fun j => Matrix (Fin (β j)) (Fin (β j)) F) i).comp D.val.toRingHom)
      letI : Module D (Fin (β i) → F) := Module.compHom _ ρ
      have hc1 : Fintype.card (Fin (β i) → F) = Fintype.card D ^ finrank D (Fin (β i) → F) :=
        Module.card_eq_pow_finrank (K := D)
      have hc2 : Fintype.card D = Fintype.card F ^ dF := Module.card_eq_pow_finrank (K := F)
      rw [hc2, Fintype.card_fun, Fintype.card_fin, ← pow_mul] at hc1
      have hq : 1 < Fintype.card F := Fintype.one_lt_card
      exact ⟨_, Nat.pow_right_injective hq hc1⟩

end QuiverMutation.KacThm

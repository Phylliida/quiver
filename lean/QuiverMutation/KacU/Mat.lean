import QuiverMutation.Kac.Transfer

/-!
# Kac's theorem for fields in every universe, part 1: matrix form

`KacThm.kac_theorem` (`Kac/Transfer.lean`) is stated for `K : Type`, because the representation
infrastructure (`ST.Rep`, `RepCl`, `PhiN`) lives in `Type`. The first-order part is universe independent:

* `UMR K B0 α`, `UVM K α β`, `UIsHomM`: matrix representations / vertexwise matrices / intertwiners over
  `K : Type u` (copies of `MR`, `VM`, `IsHomM`);
* `IndecM M`: `α ≠ 0` and every idempotent endomorphism of `M` is `0` or `1`; `IsoM M M'`: there are mutually
  inverse intertwiners; `PhiM K B0 α N`: there are `N` pairwise non-isomorphic indecomposable matrix
  representations of dimension `α`;
* `realize_phiM`: `K ⊨ phiF B0 α N ↔ PhiM K B0 α N` for every field `K : Type u` (the sentence `phiF` of
  `Kac/Transfer.lean`);
* `phiM_iff_phiN`: for `K : Type`, `PhiM K = PhiN K`;
* `realize_iff_of_ringChar`: algebraically closed fields of the same characteristic (in any universes)
  satisfy the same sentences (completeness of `ACF_p`, Mathlib);
* `kac_theorem_mat`: **Kac's theorem** in matrix form over every algebraically closed `K : Type u`.
-/

universe u v

namespace QuiverMutation.KacU

open FirstOrder FirstOrder.Language FirstOrder.Ring Matrix ST Gabriel KacThm

variable {n : ℕ} {B0 : Mat n}

/-- Matrix representations of dimension `α` over `K : Type u`. -/
abbrev UMR (K : Type u) (B0 : Mat n) (α : Fin n → ℕ) :=
  (p : ST.Arrow B0) → Matrix (Fin (α p.2.1)) (Fin (α p.1)) K

/-- Vertexwise matrices from dimension `α` to dimension `β`. -/
abbrev UVM (K : Type u) (α β : Fin n → ℕ) := (i : Fin n) → Matrix (Fin (β i)) (Fin (α i)) K

section Defs

variable {K : Type u} [Field K]

/-- `X` intertwines the matrix representations `M` and `N`. -/
def UIsHomM {α β : Fin n → ℕ} (M : UMR K B0 α) (N : UMR K B0 β) (X : UVM K α β) : Prop :=
  ∀ p : ST.Arrow B0, X p.2.1 * M p = N p * X p.1

/-- Indecomposability of a matrix representation: `α ≠ 0` and the only idempotent endomorphisms are
`0` and `1` (`isIndec_ofM_iff` for `K : Type`). -/
def IndecM {α : Fin n → ℕ} (M : UMR K B0 α) : Prop :=
  α ≠ 0 ∧ ∀ e : UVM K α α, UIsHomM M M e → (∀ i, e i * e i = e i) → e = 0 ∨ e = fun _ => 1

/-- Isomorphism of matrix representations: mutually inverse intertwiners (`iso_ofM_iff`). -/
def IsoM {α : Fin n → ℕ} (M M' : UMR K B0 α) : Prop :=
  ∃ g h : UVM K α α, UIsHomM M M' g ∧ UIsHomM M' M h ∧ (∀ i, h i * g i = 1) ∧ (∀ i, g i * h i = 1)

end Defs

/-- There are `N` pairwise non-isomorphic indecomposable matrix representations of dimension `α`. -/
def PhiM (K : Type u) [Field K] (B0 : Mat n) (α : Fin n → ℕ) (N : ℕ) : Prop :=
  ∃ M : Fin N → UMR K B0 α, (∀ k, IndecM (M k)) ∧ ∀ k k', IsoM (M k) (M k') → k = k'

/-! ### Realization in any universe -/

section Realize

variable {α : Fin n → ℕ} {N : ℕ} {K : Type u} [Field K] [CompatibleRing K]

lemma realize_eqF' {V : Type} (P Q : FreeCommRing V) (v : V → K) :
    (eqF P Q).Realize v ↔ FreeCommRing.lift v P = FreeCommRing.lift v Q := by
  simp [eqF]

/-- The `k`-th matrix representation of a valuation. -/
def urepOf (x : Av B0 α N → K) (k : Fin N) : UMR K B0 α := fun q => Matrix.of fun a b => x (k, ⟨q, a, b⟩)

/-- The first vertexwise matrix of a valuation. -/
def ugOf (w : Wv α → K) : UVM K α α := fun i => Matrix.of fun a b => w (Sum.inl ⟨i, a, b⟩)
/-- The second vertexwise matrix of a valuation. -/
def uhOf (w : Wv α → K) : UVM K α α := fun i => Matrix.of fun a b => w (Sum.inr ⟨i, a, b⟩)

lemma urealize_homF (x : Av B0 α N → K) (w : Wv α → K) (k k' : Fin N) (useH : Bool) :
    (homF k k' (if useH then hV else gV)).Realize (Sum.elim x w) ↔
      UIsHomM (urepOf x k) (urepOf x k') (if useH then uhOf w else ugOf w) := by
  simp only [homF, Formula.realize_iInf, realize_eqF', map_sum, map_mul]
  constructor
  · intro h q
    ext a b
    have := h ⟨q, a, b⟩
    cases useH <;> simpa [xV, gV, hV, urepOf, ugOf, uhOf, Matrix.mul_apply] using this
  · intro h x0
    have := congrFun (congrFun (h x0.1) x0.2.1) x0.2.2
    cases useH <;> simpa [xV, gV, hV, urepOf, ugOf, uhOf, Matrix.mul_apply] using this

lemma urealize_prodF (v : Vv B0 α N → K)
    (E E' C : (i : Fin n) → Fin (α i) → Fin (α i) → FreeCommRing (Vv B0 α N)) :
    (prodF E E' C).Realize v ↔ ∀ i a b, ∑ c, FreeCommRing.lift v (E i a c) * FreeCommRing.lift v (E' i c b) =
      FreeCommRing.lift v (C i a b) := by
  simp only [prodF, Formula.realize_iInf, realize_eqF', map_sum, map_mul]
  exact ⟨fun h i a b => h ⟨i, a, b⟩, fun h x => h x.1 x.2.1 x.2.2⟩

lemma urealize_eqMF (v : Vv B0 α N → K)
    (E C : (i : Fin n) → Fin (α i) → Fin (α i) → FreeCommRing (Vv B0 α N)) :
    (eqMF E C).Realize v ↔ ∀ i a b, FreeCommRing.lift v (E i a b) = FreeCommRing.lift v (C i a b) := by
  simp only [eqMF, Formula.realize_iInf, realize_eqF']
  exact ⟨fun h i a b => h ⟨i, a, b⟩, fun h x => h x.1 x.2.1 x.2.2⟩

omit [CompatibleRing K] in
lemma ulift_oneV (v : Vv B0 α N → K) (i : Fin n) (a b : Fin (α i)) :
    FreeCommRing.lift v (oneV i a b) = (1 : Matrix (Fin (α i)) (Fin (α i)) K) a b := by
  unfold oneV
  split_ifs with h
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

lemma urealize_indecF (x : Av B0 α N → K) (k : Fin N) :
    (indecF k).Realize x ↔ IndecM (urepOf x k) := by
  classical
  unfold IndecM indecF
  by_cases hα : α = 0
  · simp [hα]
  rw [if_neg hα, Formula.realize_iAlls]
  simp only [hα, ne_eq, not_false_eq_true, true_and]
  constructor
  · intro h e he hee
    set w : Wv α → K := Sum.elim (fun y : Ev α => e y.1 y.2.1 y.2.2) (fun _ => 0)
    have hgw : ugOf w = e := by funext i; ext a b; rfl
    have h1 := h w
    simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_sup] at h1
    have hh := (urealize_homF (B0 := B0) x w k k false).2 (by simpa [hgw] using he)
    simp only [Bool.false_eq_true, if_false] at hh
    have hp : (prodF gV gV gV).Realize (Sum.elim x w) := by
      rw [urealize_prodF]
      intro i a b
      have := congrFun (congrFun (hee i) a) b
      simpa [gV, w, Matrix.mul_apply] using this
    rcases h1 ⟨hh, hp⟩ with h0 | h1
    · left
      rw [urealize_eqMF] at h0
      funext i; ext a b
      simpa [gV, w] using h0 i a b
    · right
      rw [urealize_eqMF] at h1
      funext i; ext a b
      have := h1 i a b
      rw [ulift_oneV] at this
      simpa [gV, w] using this
  · intro h w
    simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_sup]
    rintro ⟨hh, hp⟩
    have hh' := (urealize_homF (B0 := B0) x w k k false).1 (by simpa using hh)
    simp only [Bool.false_eq_true, if_false] at hh'
    rw [urealize_prodF] at hp
    have hee : ∀ i, ugOf w i * ugOf w i = ugOf w i := by
      intro i; ext a b
      simpa [gV, ugOf, Matrix.mul_apply] using hp i a b
    rcases h (ugOf w) hh' hee with h0 | h1
    · left
      rw [urealize_eqMF]
      intro i a b
      have := congrFun (congrFun (congrFun h0 i) a) b
      simpa [gV, ugOf] using this
    · right
      rw [urealize_eqMF]
      intro i a b
      rw [ulift_oneV]
      have := congrFun (congrFun (congrFun h1 i) a) b
      simpa [gV, ugOf] using this

lemma urealize_isoF (x : Av B0 α N → K) (k k' : Fin N) :
    (isoF k k').Realize x ↔ IsoM (urepOf x k) (urepOf x k') := by
  unfold isoF IsoM
  rw [Formula.realize_iExs]
  simp only [Formula.realize_inf]
  constructor
  · rintro ⟨w, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hg := (urealize_homF (B0 := B0) x w k k' false).1 (by simpa using h1)
    have hh := (urealize_homF (B0 := B0) x w k' k true).1 (by simpa using h2)
    simp only [Bool.false_eq_true, if_false, if_true] at hg hh
    rw [urealize_prodF] at h3 h4
    refine ⟨ugOf w, uhOf w, hg, hh, fun i => ?_, fun i => ?_⟩
    · ext a b
      have := h3 i a b
      rw [ulift_oneV] at this
      simpa [gV, hV, ugOf, uhOf, Matrix.mul_apply] using this
    · ext a b
      have := h4 i a b
      rw [ulift_oneV] at this
      simpa [gV, hV, ugOf, uhOf, Matrix.mul_apply] using this
  · rintro ⟨g, h, hg, hh, hhg, hgh⟩
    set w : Wv α → K := Sum.elim (fun y : Ev α => g y.1 y.2.1 y.2.2) (fun y : Ev α => h y.1 y.2.1 y.2.2)
    have hgw : ugOf w = g := by funext i; ext a b; rfl
    have hhw : uhOf w = h := by funext i; ext a b; rfl
    refine ⟨w, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have := (urealize_homF (B0 := B0) x w k k' false).2 (by simpa [hgw] using hg)
      simpa using this
    · have := (urealize_homF (B0 := B0) x w k' k true).2 (by simpa [hhw] using hh)
      simpa using this
    · rw [urealize_prodF]
      intro i a b
      rw [ulift_oneV]
      have := congrFun (congrFun (hhg i) a) b
      simpa [gV, hV, w, Matrix.mul_apply] using this
    · rw [urealize_prodF]
      intro i a b
      rw [ulift_oneV]
      have := congrFun (congrFun (hgh i) a) b
      simpa [gV, hV, w, Matrix.mul_apply] using this

/-- **The encoding in every universe**: `K ⊨ phiF B0 α N ↔ PhiM K B0 α N`. -/
theorem realize_phiM : (phiF B0 α N).Realize K ↔ PhiM K B0 α N := by
  classical
  unfold Sentence.Realize phiF PhiM
  rw [Formula.realize_iExs]
  simp only [Formula.realize_relabel, bodyF, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_not]
  have hcomp : ∀ x : Av B0 α N → K, (Sum.elim (default : Empty → K) x ∘ Sum.inr) = x := fun x => rfl
  simp only [hcomp, urealize_indecF, urealize_isoF]
  have hrep : ∀ (M : Fin N → UMR K B0 α) k,
      urepOf (fun y : Av B0 α N => M y.1 y.2.1 y.2.2.1 y.2.2.2) k = M k := by
    intro M k; funext q; ext a b; rfl
  constructor
  · rintro ⟨x, hind, hiso⟩
    refine ⟨urepOf x, hind, fun k k' hkk => ?_⟩
    by_contra hne
    exact hiso ⟨(k, k'), hne⟩ hkk
  · rintro ⟨M, hind, hiso⟩
    refine ⟨fun y => M y.1 y.2.1 y.2.2.1 y.2.2.2, fun k => ?_, fun kk h => ?_⟩
    · rw [hrep]; exact hind k
    · rw [hrep, hrep] at h; exact kk.2 (hiso _ _ h)

end Realize

/-- For `K : Type`, the matrix count `PhiM` is the class count `PhiN` of `Kac/Reflect.lean`. -/
theorem phiM_iff_phiN (K : Type) [Field K] (B0 : Mat n) (α : Fin n → ℕ) (N : ℕ) :
    PhiM K B0 α N ↔ PhiN K B0 α N := by
  letI := compatibleRingOfRing K
  exact realize_phiM.symm.trans realize_phiF

/-! ### Transfer between universes -/

/-- Algebraically closed fields of the same characteristic, in any universes, satisfy the same
first-order sentences of rings (completeness of `ACF_p`; Mathlib). -/
theorem realize_iff_of_ringChar (ψ : Language.ring.Sentence) (K : Type u) [Field K] [IsAlgClosed K]
    (L : Type v) [Field L] [IsAlgClosed L] (h : ringChar K = ringChar L) :
    (letI := compatibleRingOfRing K; ψ.Realize K) ↔ (letI := compatibleRingOfRing L; ψ.Realize L) := by
  letI := compatibleRingOfRing K
  letI := compatibleRingOfRing L
  haveI : CharP K (ringChar K) := ringChar.charP K
  haveI : CharP L (ringChar K) := h ▸ ringChar.charP L
  have hc := FirstOrder.Field.ACF_isComplete (CharP.char_is_prime_or_zero K (ringChar K))
  exact (hc.realize_sentence_iff ψ K).trans (hc.realize_sentence_iff ψ L).symm

/-- Every algebraically closed field has an algebraically closed field of the same characteristic in
`Type` (`\bar F_p` or `\bar ℚ`). -/
theorem exists_acf_type_ringChar (K : Type u) [Field K] :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L), ringChar L = ringChar K := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · haveI : Fact (ringChar K).Prime := ⟨hp⟩
    refine ⟨Ω (ringChar K), inferInstance, inferInstance, ?_⟩
    exact ringChar.eq (Ω (ringChar K)) (ringChar K)
  · refine ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, ?_⟩
    rw [h0]
    exact ringChar.eq_zero

/-- Over an algebraically closed `K : Type u`, the counts `PhiM` agree with the class counts `PhiN` over an
algebraically closed field of the same characteristic in `Type`. -/
theorem exists_phiM_iff_phiN (K : Type u) [Field K] [IsAlgClosed K] :
    ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L),
      ∀ (n : ℕ) (B0 : Mat n) (α : Fin n → ℕ) (N : ℕ), PhiM K B0 α N ↔ PhiN L B0 α N := by
  obtain ⟨L, _, _, hL⟩ := exists_acf_type_ringChar K
  refine ⟨L, inferInstance, inferInstance, fun n B0 α N => ?_⟩
  rw [← phiM_iff_phiN]
  letI := compatibleRingOfRing K
  letI := compatibleRingOfRing L
  rw [← realize_phiM (K := K), ← realize_phiM (K := L)]
  exact realize_iff_of_ringChar _ K L hL.symm

/-- **Kac's theorem** in matrix form ([Kac80, Thm. 1, Thm. 2], [Kac83]) over an algebraically closed field
`K` in any universe: for a finite quiver `B0` without loops, with `Δ⁺ = IsKMPosRoot (gcm B0)`,
(a) there is an indecomposable matrix representation of dimension `α` iff `α ∈ Δ⁺`;
(b) for a positive real root, any two such are isomorphic (no two non-isomorphic ones);
for a positive imaginary root there are `N` pairwise non-isomorphic ones for every `N`. -/
theorem kac_theorem_mat (K : Type u) [Field K] [IsAlgClosed K] (B0 : Mat n) (hl : LoopFree B0)
    (α : Fin n → ℕ) :
    (PhiM K B0 α 1 ↔ IsKMPosRoot (gcm B0) (toZ α)) ∧
    (IsPosRe (gcm B0) (toZ α) → PhiM K B0 α 1 ∧ ¬ PhiM K B0 α 2) ∧
    (IsPosIm (gcm B0) (toZ α) → ∀ N, PhiM K B0 α N) := by
  obtain ⟨L, _, _, h⟩ := exists_phiM_iff_phiN K
  simp only [h]
  exact kac_theorem L B0 hl α

end QuiverMutation.KacU

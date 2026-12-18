import QuiverMutation.Paper.Spectral.Perron
import QuiverMutation.Comb.TauShift

/-!
# Paper §3.2: simple bases (reflections at sinks and sources) and their dual bases

Paper §3.2, the paragraph before Lemma 3.3. For the Euler matrix `E = companion Q` and a basis
`f = (f_1, …, f_n)` of `ℤⁿ`, the matrix of `χ_E` on `f` is `(χ_E(f_i, f_j))`. When it is the Euler
matrix of a quiver, `i` is a *sink* if `χ_E(f_i, f_j) = 0` for `j ≠ i` and a *source* if
`χ_E(f_j, f_i) = 0` for `j ≠ i`. Reflecting every vector of the basis in `f_i`,
`f'_j = s_{f_i}(f_j)`, is the reflection at `i`. A *simple basis* is a basis obtained from the
standard one by a sequence of reflections at sinks and sources (`IsSimpleBasis`). The *dual basis*
`D` of `f` is defined by `χ_E(D_i, f_j) = δ_ij` (`IsDual`).

Bridge to the library (`GenSection.lean`): simple bases are exactly the frame bases `w e_b` of the
sections `k` of `ℤQ` (`simpleBasis_iff`), and the dual basis of the frame basis of `k` is
`D_a = Φ^{k_a} E^{-ᵀ} e_a = tclass Q (k a) a`.
-/

namespace QuiverMutation.Paper

open Matrix

variable {n : ℕ}

/-- `i` is a sink of the quiver of the basis `f`: `χ_E(f_i, f_j) = 0` for all `j ≠ i`. -/
def IsSinkB (Q : Mat n) (f : Fin n → Vec n) (i : Fin n) : Prop :=
  ∀ j, j ≠ i → bil (companion Q) (f i) (f j) = 0

/-- `i` is a source of the quiver of the basis `f`: `χ_E(f_j, f_i) = 0` for all `j ≠ i`. -/
def IsSourceB (Q : Mat n) (f : Fin n → Vec n) (i : Fin n) : Prop :=
  ∀ j, j ≠ i → bil (companion Q) (f j) (f i) = 0

/-- The reflection of the basis `f` at `i`: every vector is reflected in `f_i`,
`f'_j = s_{f_i}(f_j) = f_j - (f_i, f_j)_E f_i` (so `f'_i = -f_i`). -/
def reflB (Q : Mat n) (f : Fin n → Vec n) (i : Fin n) : Fin n → Vec n :=
  fun j => reflMat (cartan Q) (f i) *ᵥ f j

/-- **Simple bases** (Paper §3.2): the bases obtained from the standard basis by a sequence of
reflections at sinks and at sources. -/
inductive IsSimpleBasis (Q : Mat n) : (Fin n → Vec n) → Prop
  | std : IsSimpleBasis Q simple
  | sink {f : Fin n → Vec n} (i : Fin n) :
      IsSimpleBasis Q f → IsSinkB Q f i → IsSimpleBasis Q (reflB Q f i)
  | source {f : Fin n → Vec n} (i : Fin n) :
      IsSimpleBasis Q f → IsSourceB Q f i → IsSimpleBasis Q (reflB Q f i)

/-- `D` is the dual basis of `f`: `χ_E(D_i, f_j) = δ_ij`. -/
def IsDual (Q : Mat n) (f D : Fin n → Vec n) : Prop :=
  ∀ i j, bil (companion Q) (D i) (f j) = if i = j then 1 else 0

/-! ### Frames of sections are simple bases -/

variable {Q : Mat n}

/-- The frame basis `b ↦ w e_b`. -/
def fb (w : Mat n) : Fin n → Vec n := fun b => w *ᵥ simple b

lemma reflB_fb (hskew : IsSkew Q) {w : Mat n} (hW : IsW (cartan Q) w) (i : Fin n) :
    reflB Q (fb w) i = fb (w * reflMat (cartan Q) (simple i)) := by
  funext b
  simp only [reflB, fb]
  rw [refl_simple_mulVec, reflMat_mulVec, hW.bil_mulVec (isCartanLike_cartan hskew),
    bil_cartan_simple]

lemma secE_eq_zero_iff {k : Fin n → ℤ} {a b : Fin n} (hab : a ≠ b) :
    secE Q k a b = 0 ↔ secQ Q k a b ≤ 0 := by
  simp only [secE, if_neg hab, neg_eq_zero, pos]
  constructor
  · intro h; have := le_max_left (secQ Q k a b) 0; rw [h] at this; exact this
  · intro h; exact max_eq_right h

lemma ne_of_pos (hskew : IsSkew Q) {p q : Fin n} (h : 0 < Q p q) : p ≠ q := by
  rintro rfl; have := hskew p p; omega

/-- A sink of the frame quiver `secQ Q k` gives a move down at `i`. -/
lemma isMove_of_sink (hskew : IsSkew Q) {k : Fin n → ℤ} (hk : IsSection Q k) {i : Fin n}
    (hsink : ∀ j, j ≠ i → secE Q k i j = 0) :
    IsMove Q k (Function.update k i (k i - 1)) i := by
  refine ⟨hk, fun p q hpq => ?_, Or.inr rfl⟩
  have hne := ne_of_pos hskew hpq
  by_cases hp : p = i
  · subst hp
    rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
    have h1 := hk p q hpq
    have h2 := (secE_eq_zero_iff hne).1 (hsink q (Ne.symm hne))
    simp only [secQ] at h2
    split_ifs at h2 with h3
    · omega
    · omega
  by_cases hq : q = i
  · subst hq
    rw [Function.update_self, Function.update_of_ne hp]
    have h1 := hk p q hpq
    have h2 := (secE_eq_zero_iff (Ne.symm hne)).1 (hsink p hne)
    have hs := hskew q p
    simp only [secQ] at h2
    split_ifs at h2 with h3
    · omega
    · omega
  · rw [Function.update_of_ne hp, Function.update_of_ne hq]; exact hk p q hpq

/-- A source of the frame quiver `secQ Q k` gives a move up at `i`. -/
lemma isMove_of_source (hskew : IsSkew Q) {k : Fin n → ℤ} (hk : IsSection Q k) {i : Fin n}
    (hsrc : ∀ j, j ≠ i → secE Q k j i = 0) :
    IsMove Q k (Function.update k i (k i + 1)) i := by
  refine ⟨hk, fun p q hpq => ?_, Or.inl rfl⟩
  have hne := ne_of_pos hskew hpq
  by_cases hp : p = i
  · subst hp
    rw [Function.update_self, Function.update_of_ne (Ne.symm hne)]
    have h1 := hk p q hpq
    have h2 := (secE_eq_zero_iff (Ne.symm hne)).1 (hsrc q (Ne.symm hne))
    have hs := hskew q p
    simp only [secQ] at h2
    split_ifs at h2 with h3
    · omega
    · omega
  by_cases hq : q = i
  · subst hq
    rw [Function.update_self, Function.update_of_ne hp]
    have h1 := hk p q hpq
    have h2 := (secE_eq_zero_iff hne).1 (hsrc p hne)
    simp only [secQ] at h2
    split_ifs at h2 with h3
    · omega
    · omega
  · rw [Function.update_of_ne hp, Function.update_of_ne hq]; exact hk p q hpq

/-- At a move, the vertex is a sink (moving down) or a source (moving up) of the frame basis. -/
lemma IsMove.sink_or_source (hskew : IsSkew Q) {k k' : Fin n → ℤ} {i : Fin n} (h : IsMove Q k k' i)
    {w : Mat n} (hw : SecFrame Q k w) :
    (k' i = k i - 1 ∧ IsSinkB Q (fb w) i) ∨ (k' i = k i + 1 ∧ IsSourceB Q (fb w) i) := by
  rcases h.2.2 with hk | hk
  · right
    have hki : k' i = k i + 1 := by rw [hk, Function.update_self]
    refine ⟨hki, fun j hj => ?_⟩
    simp only [fb]; rw [hw.2.2]
    exact ((h.euler hskew hj).1 hki).2.1
  · left
    have hki : k' i = k i - 1 := by rw [hk, Function.update_self]
    refine ⟨hki, fun j hj => ?_⟩
    simp only [fb]; rw [hw.2.2]
    exact ((h.euler hskew hj).2 hki).1

/-- **Simple bases are frame bases of sections**: every simple basis is `b ↦ w e_b` for a section
`k` with frame `w`. -/
theorem simpleBasis_section (hskew : IsSkew Q) (hup : UpperLabelled Q) {f : Fin n → Vec n}
    (hf : IsSimpleBasis Q f) :
    ∃ k w, IsSection Q k ∧ SecFrame Q k w ∧ f = fb w := by
  induction hf with
  | std => exact ⟨0, 1, isSection_zero Q, secFrame_zero hskew hup, by funext b; simp [fb]⟩
  | sink i _ hsink ih =>
    obtain ⟨k, w, hk, hw, rfl⟩ := ih
    have hs : ∀ j, j ≠ i → secE Q k i j = 0 := fun j hj => by
      rw [← hw.2.2]; exact hsink j hj
    have hm := isMove_of_sink hskew hk hs
    exact ⟨_, _, hm.2.1, hw.move hskew hup hm, reflB_fb hskew hw.1 i⟩
  | source i _ hsrc ih =>
    obtain ⟨k, w, hk, hw, rfl⟩ := ih
    have hs : ∀ j, j ≠ i → secE Q k j i = 0 := fun j hj => by
      rw [← hw.2.2]; exact hsrc j hj
    have hm := isMove_of_source hskew hk hs
    exact ⟨_, _, hm.2.1, hw.move hskew hup hm, reflB_fb hskew hw.1 i⟩

/-- **Every section has a frame whose basis is simple.** -/
theorem section_simpleBasis (hskew : IsSkew Q) (hup : UpperLabelled Q) {k : Fin n → ℤ}
    (hk : IsSection Q k) : ∃ w, SecFrame Q k w ∧ IsSimpleBasis Q (fb w) := by
  refine section_induction (P := fun k => ∃ w, SecFrame Q k w ∧ IsSimpleBasis Q (fb w)) hskew hup
    (isSection_zero Q) ⟨1, secFrame_zero hskew hup, ?_⟩ (fun k k' i hm ⟨w, hw, hs⟩ => ?_) hk
  · have : fb (1 : Mat n) = simple := by funext b; simp [fb]
    rw [this]; exact .std
  · refine ⟨_, hw.move hskew hup hm, ?_⟩
    rw [← reflB_fb hskew hw.1 i]
    rcases IsMove.sink_or_source hskew hm hw with ⟨-, h⟩ | ⟨-, h⟩
    · exact .sink i hs h
    · exact .source i hs h

/-! ### Dual bases -/

lemma isDual_secFrame {k : Fin n → ℤ} {w : Mat n} (hw : SecFrame Q k w) :
    IsDual Q (fb w) (fun a => tclass Q (k a) a) := fun a b => hw.2.1 a b

/-- The dual basis of a frame basis is unique. -/
lemma isDual_unique (hskew : IsSkew Q) {w : Mat n} (hW : IsW (cartan Q) w) {D D' : Fin n → Vec n}
    (hD : IsDual Q (fb w) D) (hD' : IsDual Q (fb w) D') : D = D' := by
  obtain ⟨N, -, -, hwN⟩ := hW.exists_inv (isCartanLike_cartan hskew)
  funext a
  set z := D a - D' a
  have h0 : ∀ b, bil (companion Q) z (w *ᵥ simple b) = 0 := fun b => by
    have := hD a b; have := hD' a b; simp only [fb] at *
    rw [bil_sub_l]; omega
  have h1 : ∀ y, bil (companion Q) z (w *ᵥ y) = 0 := fun y => by
    rw [mulVec_eq_sum_simple w y]
    simp only [bil, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_eq_zero fun b _ => by rw [show z ⬝ᵥ (companion Q *ᵥ (w *ᵥ simple b)) = 0 from
      h0 b, mul_zero]
  have h2 : ∀ y, bil (companion Q) z y = 0 := fun y => by
    have := h1 (N *ᵥ y); rwa [mulVec_mulVec, hwN, one_mulVec] at this
  have h3 : z ᵥ* companion Q = 0 := by
    funext j
    have := h2 (simple j)
    simp only [bil, dotProduct_mulVec] at this
    simpa [simple, dotProduct, Pi.single_apply] using this
  have h4 : z = 0 := by
    have := congrArg (· ᵥ* (companion Q)⁻¹) h3
    simp only [vecMul_vecMul, mul_inv_unitri (companion_isUnitri Q), vecMul_one, zero_vecMul] at this
    exact this
  exact sub_eq_zero.1 h4

/-- The dual basis of a simple basis. -/
theorem simpleBasis_dual (hskew : IsSkew Q) (hup : UpperLabelled Q) {f D : Fin n → Vec n}
    (hf : IsSimpleBasis Q f) (hD : IsDual Q f D) :
    ∃ k w, IsSection Q k ∧ SecFrame Q k w ∧ f = fb w ∧ D = fun a => tclass Q (k a) a := by
  obtain ⟨k, w, hk, hw, rfl⟩ := simpleBasis_section hskew hup hf
  exact ⟨k, w, hk, hw, rfl, isDual_unique hskew hw.1 hD (isDual_secFrame hw)⟩

/-- Every simple basis has a dual basis. -/
theorem simpleBasis_exists_dual (hskew : IsSkew Q) (hup : UpperLabelled Q) {f : Fin n → Vec n}
    (hf : IsSimpleBasis Q f) : ∃ D, IsDual Q f D := by
  obtain ⟨k, w, -, hw, rfl⟩ := simpleBasis_section hskew hup hf
  exact ⟨_, isDual_secFrame hw⟩

/-- The matrix of `χ_E` on a simple basis is the Euler matrix `secE Q k` of the quiver `secQ Q k`
of its section. -/
lemma simpleBasis_gram {k : Fin n → ℤ} {w : Mat n} (hw : SecFrame Q k w) (a b : Fin n) :
    bil (companion Q) (fb w a) (fb w b) = secE Q k a b := hw.2.2 a b

end QuiverMutation.Paper

import Mathlib

/-!
# Syllable combinatorics over free products (SC-M0)

`docs/small-cancellation/BLUEPRINT-SC.md`, §2.1. Words over a free product `*_i G i` are lists of syllables
`⟨i, g⟩ : Σ i, G i` (Lyndon–Schupp V.9):

* `Reduced`, `CycReduced`, `invW` (formal inverse), `prodW` (the element of `Monoid.CoprodI G`);
* `SemiRed b c r` — `r ≡ b · c` is a *semi-reduced* product (no cancellation; the last syllable of `b` and the
  first of `c` may merge);
* `IsPiece R b`, and the small cancellation condition **`C6 R`** (C′(1/6) for syllable length);
* `symmClosure rs`: the rotations of the `r^{±1}` (`r ∈ rs`) together with the *split* words
  `⟨i, y⁻¹x⟩ · t · ⟨i, y⟩` of a rotation `⟨i, x⟩ · t` (the weakly cyclically reduced conjugates);
* `normalClosure_prodW_symmClosure`: the symmetrized closure has the same normal closure as `rs`;
* `SemiRed.getElem?_eq`: in `r ≡ b · c` all syllables of `b` but the last are syllables of `r`.
-/

namespace SmallCancel

open Monoid

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

variable (G) in
/-- A syllable: a factor index and an element of that factor. -/
abbrev Syl := Σ i, G i

/-- Reduced words: no trivial syllable, adjacent syllables in different factors. -/
def Reduced (l : List (Syl G)) : Prop := (∀ s ∈ l, s.2 ≠ 1) ∧ l.IsChain fun a b => a.1 ≠ b.1

/-- Cyclically reduced words: reduced, and (for length `≥ 2`) first and last syllables in different factors. -/
def CycReduced (l : List (Syl G)) : Prop :=
  Reduced l ∧ ∀ a ∈ l.head?, ∀ b ∈ l.getLast?, 2 ≤ l.length → a.1 ≠ b.1

/-- The formal inverse of a word. -/
def invW (l : List (Syl G)) : List (Syl G) := (l.map fun s => ⟨s.1, s.2⁻¹⟩).reverse

/-- `r ≡ b · c` is semi-reduced: either plain concatenation with the junction syllables in different
factors, or the last syllable of `b` and the first of `c` merge into a nontrivial syllable. -/
def SemiRed (b c r : List (Syl G)) : Prop :=
  (r = b ++ c ∧ ∀ x ∈ b.getLast?, ∀ y ∈ c.head?, x.1 ≠ y.1) ∨
  ∃ (b' c' : List (Syl G)) (i : ι) (u v : G i), b = b' ++ [⟨i, u⟩] ∧ c = ⟨i, v⟩ :: c' ∧
    u * v ≠ 1 ∧ r = b' ++ ⟨i, u * v⟩ :: c'

/-- `b` is a piece of `R`: a common semi-reduced left factor of two distinct elements of `R`. -/
def IsPiece (R : Set (List (Syl G))) (b : List (Syl G)) : Prop :=
  ∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ ∃ c₁ c₂, SemiRed b c₁ r₁ ∧ SemiRed b c₂ r₂

/-- **C′(1/6)** for syllable length: relators have length `> 6`, and a piece `b` with `r ≡ b · c` has
`6 |b| < |r|`. -/
def C6 (R : Set (List (Syl G))) : Prop :=
  ∀ r ∈ R, 6 < r.length ∧ ∀ b c, SemiRed b c r → IsPiece R b → 6 * b.length < r.length

/-- The words of the symmetrized closure coming from one rotation `ρ`: `ρ` itself and, if `ρ = ⟨i, x⟩ :: t`,
the split words `⟨i, y⁻¹ x⟩ :: t ++ [⟨i, y⟩]` (`y ∉ {1, x}`), i.e. the conjugates `y⁻¹ ρ y`. -/
def SymmOf (ρ r : List (Syl G)) : Prop :=
  r = ρ ∨ ∃ (i : ι) (x y : G i) (t : List (Syl G)), ρ = ⟨i, x⟩ :: t ∧ y ≠ 1 ∧ y ≠ x ∧
    r = ⟨i, y⁻¹ * x⟩ :: (t ++ [⟨i, y⟩])

/-- The symmetrized closure of a list of (cyclically reduced) relators. -/
def symmClosure (rs : List (List (Syl G))) : Set (List (Syl G)) :=
  {r | ∃ r₀ ∈ rs, ∃ ε : Bool, ∃ p : ℕ, SymmOf ((if ε then r₀ else invW r₀).rotate p) r}

theorem mem_symmClosure_self {rs : List (List (Syl G))} {r : List (Syl G)} (hr : r ∈ rs) :
    r ∈ symmClosure rs :=
  ⟨r, hr, true, 0, Or.inl (by simp)⟩

/-! ### Products in the free product -/

/-- The element of the free product represented by a word. -/
def prodW (l : List (Syl G)) : CoprodI G := (l.map fun s => CoprodI.of s.2).prod

@[simp] theorem prodW_nil : prodW ([] : List (Syl G)) = 1 := rfl

@[simp] theorem prodW_cons (s : Syl G) (l : List (Syl G)) : prodW (s :: l) = CoprodI.of s.2 * prodW l := by
  simp [prodW]

@[simp] theorem prodW_append (l l' : List (Syl G)) : prodW (l ++ l') = prodW l * prodW l' := by
  simp [prodW]

theorem prodW_invW (l : List (Syl G)) : prodW (invW l) = (prodW l)⁻¹ := by
  induction l with
  | nil => simp [invW]
  | cons s l ih =>
    simp only [invW, List.map_cons, List.reverse_cons, prodW_append] at ih ⊢
    rw [ih]
    simp [prodW, map_inv]

theorem prodW_rotate (l : List (Syl G)) (p : ℕ) :
    ∃ c : CoprodI G, prodW (l.rotate p) = c⁻¹ * prodW l * c := by
  obtain ⟨c, hc⟩ : ∃ c, c = prodW (l.take (p % l.length)) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hl : prodW l = prodW (l.take (p % l.length)) * prodW (l.drop (p % l.length)) := by
    rw [← prodW_append, List.take_append_drop]
  rw [List.rotate_eq_drop_append_take_mod, prodW_append, hl, ← hc]
  group

theorem prodW_symmOf {ρ r : List (Syl G)} (h : SymmOf ρ r) :
    ∃ c : CoprodI G, prodW r = c⁻¹ * prodW ρ * c := by
  rcases h with rfl | ⟨i, x, y, t, rfl, -, -, rfl⟩
  · exact ⟨1, by group⟩
  · refine ⟨CoprodI.of y, ?_⟩
    simp only [prodW_cons, prodW_append, prodW_nil, mul_one, map_mul, map_inv]
    group

/-- The symmetrized closure has the same normal closure as the relators. -/
theorem normalClosure_prodW_symmClosure (rs : List (List (Syl G))) :
    Subgroup.normalClosure (prodW '' symmClosure rs) =
      Subgroup.normalClosure (prodW '' {r | r ∈ rs}) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨r, ⟨r₀, hr₀, ε, p, hρ⟩, rfl⟩
    obtain ⟨c₁, hc₁⟩ := prodW_symmOf hρ
    obtain ⟨c₂, hc₂⟩ := prodW_rotate (if ε then r₀ else invW r₀) p
    have h0 : prodW r₀ ∈ Subgroup.normalClosure (prodW '' {r | r ∈ rs}) :=
      Subgroup.subset_normalClosure ⟨r₀, hr₀, rfl⟩
    have hε : prodW (if ε then r₀ else invW r₀) ∈ Subgroup.normalClosure (prodW '' {r | r ∈ rs}) := by
      cases ε
      · simpa [prodW_invW] using inv_mem h0
      · simpa using h0
    have hN := (Subgroup.normalClosure_normal (s := prodW '' {r | r ∈ rs}))
    rw [SetLike.mem_coe, hc₁, hc₂]
    have := hN.conj_mem _ (hN.conj_mem _ hε c₂⁻¹) c₁⁻¹
    simpa [mul_assoc] using this
  · apply Subgroup.normalClosure_mono
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, mem_symmClosure_self hr, rfl⟩

/-! ### Semi-reduced products -/

/-- In `r ≡ b · c`, every syllable of `b` except possibly the last is a syllable of `r`. -/
theorem SemiRed.getElem?_eq {b c r : List (Syl G)} (h : SemiRed b c r) {j : ℕ} (hj : j + 1 < b.length) :
    r[j]? = b[j]? := by
  rcases h with ⟨rfl, -⟩ | ⟨b', c', i, u, v, rfl, rfl, -, rfl⟩
  · exact List.getElem?_append_left (by omega)
  · simp only [List.length_append, List.length_singleton] at hj
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]

theorem SemiRed.length_le {b c r : List (Syl G)} (h : SemiRed b c r) : b.length ≤ r.length + 1 := by
  rcases h with ⟨rfl, -⟩ | ⟨b', c', i, u, v, rfl, rfl, -, rfl⟩
  · simp only [List.length_append]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega

end SmallCancel

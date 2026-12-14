import QuiverMutation.WordProblem.HNN
import QuiverMutation.WordProblem.Tower

/-!
# BOONEDEG, part A3: Britton's lemma for towers of HNN extensions (several stable letters)

For `ds : List (HNNData G)` and the iterated extension `tower G ds`, a *multi-word* is
`(g₀, [(i₁, b₁, g₁), …, (iₘ, bₘ, gₘ)])` with value `emb g₀ · ∏ letter_{iₖ}^{±1} · emb gₖ` (`valT`).
It is *reduced* (`RedT`) if no consecutive entries `(i, b, g), (i, ¬b, _)` have `g ∈ Asub ds i b`
(`H` for `b = true`, `K` for `b = false`) and all letters are in range.

**`britton_multi`**: a reduced multi-word with at least one letter is not in the image of `emb`.
Proof: induction on `ds`; the outermost letter is letter `0`; splitting at its occurrences (`split0`) gives a
one-letter reduced word over the inner tower (inner segments with letters are not in the inner base by
induction), and Mathlib's `ReducedWord.toList_eq_nil_of_mem_of_range` applies.
-/

namespace BooneDeg

open WordProblem HNNExtension

variable {G : Type} [Group G]

/-- The associated subgroup of letter `i` with sign `b`. -/
def Asub (ds : List (HNNData G)) (i : ℕ) (b : Bool) : Subgroup G :=
  match ds[i]? with
  | some D => if b then D.H else D.K
  | none => ⊥

theorem Asub_cons_succ (D : HNNData G) (ds : List (HNNData G)) (k : ℕ) (b : Bool) :
    Asub (D :: ds) (k + 1) b = Asub ds k b := rfl

theorem Asub_cons_zero (D : HNNData G) (ds : List (HNNData G)) (b : Bool) :
    Asub (D :: ds) 0 b = if b then D.H else D.K := rfl

/-- `letter i ^ (±1)`. -/
def sgn (E : Tower G) (i : ℕ) (b : Bool) : E.P := if b then E.letter i else (E.letter i)⁻¹

/-- The value of a multi-word. -/
def valT (E : Tower G) (g0 : G) (l : List (ℕ × Bool × G)) : E.P :=
  E.emb g0 * (l.map fun x => sgn E x.1 x.2.1 * E.emb x.2.2).prod

/-- No pinch between two consecutive entries. -/
def NoPinch (ds : List (HNNData G)) (x y : ℕ × Bool × G) : Prop :=
  ¬ (x.1 = y.1 ∧ y.2.1 = !x.2.1 ∧ x.2.2 ∈ Asub ds x.1 x.2.1)

/-- Reduced multi-words. -/
def RedT (ds : List (HNNData G)) (l : List (ℕ × Bool × G)) : Prop :=
  l.IsChain (NoPinch ds) ∧ ∀ x ∈ l, x.1 < ds.length

/-! ### Splitting at the outermost letter -/

/-- Split at the occurrences of letter `0`: the initial inner run, then the segments
`(sign, piece, inner run)`; inner letters are shifted down by one. -/
def split0 : List (ℕ × Bool × G) → List (ℕ × Bool × G) × List (Bool × G × List (ℕ × Bool × G))
  | [] => ([], [])
  | x :: rest =>
    match x.1 with
    | 0 => ([], (x.2.1, x.2.2, (split0 rest).1) :: (split0 rest).2)
    | k + 1 => ((k, x.2.1, x.2.2) :: (split0 rest).1, (split0 rest).2)

/-- The unit `±1`. -/
def uB (b : Bool) : ℤˣ := if b then 1 else -1

section Split

variable (D : HNNData G) (ds : List (HNNData G))

local notation "E'" => tower G ds
local notation "Ex" => Tower.ext (tower G ds) D

/-- The tail product of a multi-word. -/
def prodT (E : Tower G) (l : List (ℕ × Bool × G)) : E.P := (l.map fun x => sgn E x.1 x.2.1 * E.emb x.2.2).prod

theorem sgn_zero (b : Bool) :
    sgn Ex 0 b = (HNNExtension.t ^ ((uB b : ℤˣ) : ℤ) : (Ex).P) := by
  rw [sgn, Tower.ext_letter_zero]
  cases b <;> simp [uB]

theorem sgn_succ (k : ℕ) (b : Bool) : sgn Ex (k + 1) b = HNNExtension.of (sgn E' k b) := by
  rw [sgn, sgn, Tower.ext_letter_succ]
  cases b <;> simp

theorem prodT_split (l : List (ℕ × Bool × G)) :
    prodT Ex l = HNNExtension.of (prodT E' (split0 l).1) *
      ((split0 l).2.map fun s => (HNNExtension.t ^ ((uB s.1 : ℤˣ) : ℤ) : (Ex).P) *
        HNNExtension.of (valT E' s.2.1 s.2.2)).prod := by
  induction l with
  | nil => simp [prodT, split0]
  | cons x rest ih =>
    obtain ⟨i, b, g⟩ := x
    rcases i with _ | k
    · simp only [split0, prodT, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih, sgn_zero, Tower.ext_emb]
      simp only [prodT, List.map_nil, List.prod_nil, map_one, one_mul, valT, map_mul, mul_assoc]
    · simp only [split0, prodT, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih, sgn_succ, Tower.ext_emb]
      simp only [map_mul, mul_assoc]

theorem valT_split (g0 : G) (l : List (ℕ × Bool × G)) :
    valT Ex g0 l = HNNExtension.of (valT E' g0 (split0 l).1) *
      ((split0 l).2.map fun s => (HNNExtension.t ^ ((uB s.1 : ℤˣ) : ℤ) : (Ex).P) *
        HNNExtension.of (valT E' s.2.1 s.2.2)).prod := by
  have := prodT_split D ds l
  simp only [valT, prodT] at this ⊢
  rw [this, Tower.ext_emb, map_mul, mul_assoc]

theorem split0_snd_nil {l : List (ℕ × Bool × G)} (h : (split0 l).2 = []) :
    l = (split0 l).1.map fun x => (x.1 + 1, x.2.1, x.2.2) := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨i, b, g⟩ := x
    rcases i with _ | k
    · simp [split0] at h
    · simp only [split0] at h ⊢
      rw [List.map_cons, ← ih h]

theorem split0_head {l : List (ℕ × Bool × G)} {b : Bool} {g : G} {pk : List (ℕ × Bool × G)}
    {rest : List (Bool × G × List (ℕ × Bool × G))}
    (h : split0 l = ([], (b, g, pk) :: rest)) : l.head? = some (0, b, g) := by
  rcases l with _ | ⟨⟨i, b', g'⟩, l⟩
  · simp [split0] at h
  · rcases i with _ | k
    · simp only [split0, Prod.mk.injEq, List.cons.injEq] at h
      obtain ⟨-, ⟨rfl, rfl, -⟩, -⟩ := h
      rfl
    · simp [split0] at h

/-- Reducedness passes to the pieces of the splitting. -/
theorem red_split (l : List (ℕ × Bool × G)) (hl : RedT (D :: ds) l) :
    RedT ds (split0 l).1 ∧ (∀ s ∈ (split0 l).2, RedT ds s.2.2) ∧
      (split0 l).2.IsChain (fun s s' => s.2.2 = [] → s.2.1 ∈ (if s.1 then D.H else D.K) → s'.1 = s.1) := by
  induction l with
  | nil => simp [split0, RedT]
  | cons x rest ih =>
    obtain ⟨hc, hlen⟩ := hl
    have hrest : RedT (D :: ds) rest := ⟨hc.tail, fun y hy => hlen y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨h1, h2, h3⟩ := ih hrest
    obtain ⟨i, b, g⟩ := x
    have hhead : ∀ y ∈ rest.head?, NoPinch (D :: ds) (i, b, g) y := (List.isChain_cons.1 hc).1
    rcases i with _ | k
    · simp only [split0]
      refine ⟨⟨List.isChain_nil, by simp⟩, ?_, ?_⟩
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        · exact h1
        · exact h2 s hs
      · refine List.isChain_cons.2 ⟨?_, h3⟩
        intro s' hs' hpk hg
        rcases hsp : (split0 rest).2 with _ | ⟨⟨b', g', pk'⟩, rest'⟩
        · rw [hsp] at hs'; cases hs'
        · rw [hsp] at hs'
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs'
          subst hs'
          have hsplit : split0 rest = ([], (b', g', pk') :: rest') := by
            rw [Prod.ext_iff]; exact ⟨hpk, hsp⟩
          have hh := split0_head hsplit
          have hnp := hhead (0, b', g') hh
          simp only [NoPinch, Asub_cons_zero, true_and, not_and] at hnp
          by_contra hne
          exact hnp (by cases b <;> cases b' <;> simp_all) hg
    · simp only [split0]
      refine ⟨⟨?_, ?_⟩, h2, h3⟩
      · refine List.isChain_cons.2 ⟨?_, h1.1⟩
        intro y hy
        rcases hsp : (split0 rest).1 with _ | ⟨⟨k', b', g'⟩, pre'⟩
        · rw [hsp] at hy; cases hy
        · rw [hsp] at hy
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy
          -- the head of `rest` is `(k' + 1, b', g')`
          have hr : rest.head? = some (k' + 1, b', g') := by
            rcases rest with _ | ⟨⟨i'', b'', g''⟩, rest''⟩
            · simp [split0] at hsp
            · rcases i'' with _ | k''
              · simp [split0] at hsp
              · simp only [split0, List.cons.injEq, Prod.mk.injEq] at hsp
                obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := hsp
                rfl
          have hnp := hhead _ hr
          simpa [NoPinch, Asub_cons_succ] using hnp
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · have := hlen _ List.mem_cons_self
          simp at this ⊢; omega
        · exact h1.2 y hy

end Split

/-- **Britton's lemma for towers.** A reduced multi-word with at least one letter does not lie in the
image of the base group. -/
theorem britton_multi : ∀ (ds : List (HNNData G)) (g0 : G) (l : List (ℕ × Bool × G)),
    RedT ds l → l ≠ [] → valT (tower G ds) g0 l ∉ Set.range (tower G ds).emb
  | [], g0, l, hl, hne => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hne
    exact absurd (hl.2 x hx) (Nat.not_lt_zero _)
  | D :: ds, g0, l, hl, hne => by
    rintro ⟨x, hx⟩
    obtain ⟨h1, h2, h3⟩ := red_split D ds l hl
    let E' := tower G ds
    let A := D.H.map E'.emb
    let B := D.K.map E'.emb
    have hsub : ∀ b, toSubgroup A B (uB b) = (if b then D.H else D.K).map E'.emb := by
      intro b; cases b <;> rfl
    have hchain : ((split0 l).2.map fun s => (uB s.1, valT E' s.2.1 s.2.2)).IsChain
        (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
      rw [List.isChain_map]
      refine h3.imp_of_mem_imp fun s s' hs _ hR hmem => ?_
      rw [hsub] at hmem
      by_cases hpk : s.2.2 = []
      · have hv : valT E' s.2.1 s.2.2 = E'.emb s.2.1 := by rw [hpk]; simp [valT]
        rw [hv, Subgroup.mem_map_iff_mem E'.inj] at hmem
        rw [hR hpk hmem]
      · obtain ⟨y, -, hy⟩ := Subgroup.mem_map.1 hmem
        exact absurd ⟨y, hy⟩ (britton_multi ds s.2.1 s.2.2 (h2 s hs) hpk)
    let w : NormalWord.ReducedWord E'.P A B :=
      ⟨valT E' g0 (split0 l).1, (split0 l).2.map fun s => (uB s.1, valT E' s.2.1 s.2.2), hchain⟩
    have hw : w.prod (D.transport E'.emb E'.inj) = valT ((tower G ds).ext D) g0 l := by
      rw [valT_split]
      simp only [NormalWord.ReducedWord.prod, w, List.map_map]
      rfl
    have hx' : valT ((tower G ds).ext D) g0 l = HNNExtension.of (E'.emb x) := hx.symm
    have hnil := ReducedWord.toList_eq_nil_of_mem_of_range (D.transport E'.emb E'.inj) w
      (by rw [hw, hx']; exact ⟨E'.emb x, rfl⟩)
    have hsegs : (split0 l).2 = [] := List.map_eq_nil_iff.1 hnil
    have hl' := split0_snd_nil hsegs
    have hpre : (split0 l).1 ≠ [] := by
      intro h; rw [h] at hl'; exact hne hl'
    have hv : valT ((tower G ds).ext D) g0 l = HNNExtension.of (valT E' g0 (split0 l).1) := by
      rw [valT_split, hsegs]; simp; rfl
    rw [hv] at hx'
    have hv' : E'.emb x = valT E' g0 (split0 l).1 := (HNNExtension.of_injective _ hx').symm
    exact britton_multi ds g0 (split0 l).1 h1 hpre ⟨x, hv'⟩

end BooneDeg

import QuiverMutation.TLPSurf.AnnFlip

/-!
# Re-cutting an annulus triangulation along another bridge (TLPSURF4, affine A)

Let `d ≠ c` be a bridge with chord `(u, v)` (`u ≤ p < v`) in the polygon cut along `c`. It divides the
polygon into the region `R` (vertices `u, …, v`) and the region `L` (vertices `0, …, u` and
`v, …, p+q+1`). Cutting along `d` instead translates `L` by one period: the new vertex of an
`R`-vertex `x` is `psiR x` (`x - u` for outer `x`, `x + p+q+1 - v` for inner `x`), that of an
`L`-vertex is `psiL x` (`x + p - u` for `x ≤ u`, `x + p + 1 - v` for `x ≥ v`). The old cut becomes the
diagonal `(p - u, 2p+q+2 - v)`; `d` becomes the cut.

* `recut p q d T`: the re-cut triangulation.
* General facts: `arrE_map` (monotone relabelling preserves arrows), `not_arrE_cross` (no arrow
  between chords on the two sides of an edge).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {m : ℕ}

/-! ### General facts -/

/-- A strictly monotone relabelling of vertices that matches the edges preserves the arrows. -/
lemma arrE_map {S : ℕ → Prop} {f : ℕ → ℕ} (hf : ∀ x y, S x → S y → (x < y ↔ f x < f y))
    {E E' : ℕ × ℕ → Prop} (hE : ∀ a b, S a → S b → a < b → (E (a, b) ↔ E' (f a, f b)))
    {x y : ℕ × ℕ} (hx1 : S x.1) (hx2 : S x.2) (hy1 : S y.1) (hy2 : S y.2) (hx : x.1 < x.2)
    (hy : y.1 < y.2) :
    ArrE E x y ↔ ArrE E' (f x.1, f x.2) (f y.1, f y.2) := by
  have inj : ∀ a b, S a → S b → (a = b ↔ f a = f b) := by
    intro a b ha hb
    constructor
    · rintro rfl; rfl
    · intro h; by_contra hne; rcases lt_or_gt_of_ne hne with h' | h'
      · have := (hf a b ha hb).1 h'; omega
      · have := (hf b a hb ha).1 h'; omega
  have fx := (hf _ _ hx1 hx2).1 hx
  have fy := (hf _ _ hy1 hy2).1 hy
  unfold ArrE
  simp only
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h3⟩)
    · exact Or.inl ⟨(inj _ _ hx1 hy1).1 h1, (hf _ _ hx2 hy2).1 h2, (hE _ _ hx2 hy2 h2).1 h3⟩
    · exact Or.inr (Or.inl ⟨(inj _ _ hx2 hy2).1 h1, (hf _ _ hx1 hy1).1 h2,
        (hE _ _ hx1 hy1 h2).1 h3⟩)
    · exact Or.inr (Or.inr ⟨(inj _ _ hx1 hy2).1 h1, (hE _ _ hy1 hx2 (by omega)).1 h3⟩)
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h3⟩)
    · have h2' := (hf _ _ hx2 hy2).2 h2
      exact Or.inl ⟨(inj _ _ hx1 hy1).2 h1, h2', (hE _ _ hx2 hy2 h2').2 h3⟩
    · have h2' := (hf _ _ hx1 hy1).2 h2
      exact Or.inr (Or.inl ⟨(inj _ _ hx2 hy2).2 h1, h2', (hE _ _ hx1 hy1 h2').2 h3⟩)
    · have h1' := (inj _ _ hx1 hy2).2 h1
      exact Or.inr (Or.inr ⟨h1', (hE _ _ hy1 hx2 (by omega)).2 h3⟩)

lemma phi_map {S : ℕ → Prop} {f : ℕ → ℕ} (hf : ∀ x y, S x → S y → (x < y ↔ f x < f y))
    {E E' : ℕ × ℕ → Prop} (hE : ∀ a b, S a → S b → a < b → (E (a, b) ↔ E' (f a, f b)))
    {x y : ℕ × ℕ} (hx1 : S x.1) (hx2 : S x.2) (hy1 : S y.1) (hy2 : S y.2) (hx : x.1 < x.2)
    (hy : y.1 < y.2) :
    phi E x y = phi E' (f x.1, f x.2) (f y.1, f y.2) := by
  unfold phi
  rw [arrE_map hf hE hx1 hx2 hy1 hy2 hx hy, arrE_map hf hE hy1 hy2 hx1 hx2 hy hx]

/-- **No arrow between the two sides of an edge.** -/
lemma not_arrE_cross {n N : ℕ} {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {u v : ℕ}
    (huv : Edge N T (u, v)) {x y : ℕ × ℕ} (hx : x.1 < x.2) (hy : y.1 < y.2)
    (hxR : u ≤ x.1 ∧ x.2 ≤ v) (hyL : y.2 ≤ u ∨ v ≤ y.1 ∨ (y.1 ≤ u ∧ v ≤ y.2))
    (hx' : x ≠ (u, v)) (hy' : y ≠ (u, v)) :
    ¬ ArrE (Edge N T) x y ∧ ¬ ArrE (Edge N T) y x := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  simp only [ne_eq, Prod.mk.injEq] at hx hy hxR hyL hx' hy'
  unfold ArrE
  simp only
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h3⟩)
    · have := edge_noncross hT huv h3; unfold Cross at this; simp only at this; omega
    · have := edge_noncross hT huv h3; unfold Cross at this; simp only at this; omega
    · have := edge_noncross hT huv h3; unfold Cross at this; simp only at this; omega
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h3⟩)
    · have := edge_noncross hT huv h3; unfold Cross at this; simp only at this; omega
    · have := edge_noncross hT huv h3; unfold Cross at this; simp only at this; omega
    · have := edge_noncross hT huv h3; unfold Cross at this; simp only at this; omega

lemma phi_cross {n N : ℕ} {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {u v : ℕ}
    (huv : Edge N T (u, v)) {x y : ℕ × ℕ} (hx : x.1 < x.2) (hy : y.1 < y.2)
    (hxR : u ≤ x.1 ∧ x.2 ≤ v) (hyL : y.2 ≤ u ∨ v ≤ y.1 ∨ (y.1 ≤ u ∧ v ≤ y.2))
    (hx' : x ≠ (u, v)) (hy' : y ≠ (u, v)) : phi (Edge N T) x y = 0 := by
  obtain ⟨h1, h2⟩ := not_arrE_cross hT huv hx hy hxR hyL hx' hy'
  unfold phi; rw [ind_neg h1, ind_neg h2]; ring

/-- A strictly monotone relabelling preserves crossings. -/
lemma cross_map {S : ℕ → Prop} {f : ℕ → ℕ} (hf : ∀ x y, S x → S y → (x < y ↔ f x < f y))
    {x y : ℕ × ℕ} (hx1 : S x.1) (hx2 : S x.2) (hy1 : S y.1) (hy2 : S y.2) :
    Cross x y ↔ Cross (f x.1, f x.2) (f y.1, f y.2) := by
  unfold Cross
  simp only
  rw [hf _ _ hx1 hy1, hf _ _ hy1 hx2, hf _ _ hy2 hx1, hf _ _ hx2 hy2, hf _ _ hx1 hy2,
    hf _ _ hy2 hx2, hf _ _ hy1 hx1, hf _ _ hx2 hy1]

/-- Chords inside and outside an interval do not cross. -/
lemma noncross_sep {u v : ℕ} {x y : ℕ × ℕ} (hx : u ≤ x.1 ∧ x.2 ≤ v)
    (hy : y.2 ≤ u ∨ v ≤ y.1 ∨ (y.1 ≤ u ∧ v ≤ y.2)) (hx' : x.1 < x.2) (hy' : y.1 < y.2) :
    ¬ Cross x y ∧ ¬ Cross y x := by
  unfold Cross; omega

/-! ### The re-cut maps -/

/-- New position of a vertex of the region `R = [u, v]`. -/
def psiR (p q u v x : ℕ) : ℕ := if x ≤ p then x - u else x + (p + q + 1) - v

/-- New position of a vertex of the region `L = [0, u] ∪ [v, p+q+1]`. -/
def psiL (p u v x : ℕ) : ℕ := if x ≤ u then x + p - u else x + p + 1 - v

/-- A chord in the region `R`. -/
def InR (u v : ℕ) (z : ℕ × ℕ) : Prop := u ≤ z.1 ∧ z.2 ≤ v

/-- New chord of an old chord not crossing `(u, v)`. -/
noncomputable def cmap (p q u v : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  if InR u v z then (psiR p q u v z.1, psiR p q u v z.2) else (psiL p u v z.1, psiL p u v z.2)

/-- **The triangulation cut along the bridge `d`.** -/
noncomputable def recut (p q : ℕ) (d : Fin (m + 1)) (T : Fin (m + 1) → ℕ × ℕ) :
    Fin (m + 1) → ℕ × ℕ :=
  fun i => if i = d then (0, p + q + 1) else cmap p q (T d).1 (T d).2 (T i)

/-- Inverse of `psiR` on the new outside vertices. -/
def psiRinv (p q u v y : ℕ) : ℕ := if y ≤ p - u then y + u else y + v - (p + q + 1)

/-- Inverse of `psiL` on the new inside vertices. -/
def psiLinv (p u v y : ℕ) : ℕ := if y ≤ p then y + u - p else y + v - p - 1

section Recut

variable {p q : ℕ} {c d : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
  (hdc : d ≠ c) {u v : ℕ} (hTd : T d = (u, v)) (hbr : u ≤ p ∧ p < v)
include hT hdc hTd hbr

lemma recut_d : recut p q d T d = (0, p + q + 1) := by unfold recut; simp

lemma recut_ne {i : Fin (m + 1)} (hi : i ≠ d) : recut p q d T i = cmap p q u v (T i) := by
  unfold recut; rw [if_neg hi, hTd]

lemma uv_facts : u + 2 ≤ v ∧ v ≤ p + q + 1 ∧ ¬ (u = 0 ∧ v = p + q + 1) := by
  have := hT.lt hdc; rw [hTd] at this; simp only at this; omega

lemma recut_c : recut p q d T c = (p - u, 2 * p + q + 2 - v) := by
  have uf := uv_facts hT hdc hTd hbr
  rw [recut_ne hT hdc hTd hbr hdc.symm, hT.cut]
  unfold cmap InR psiL
  rw [if_neg (by simp only; omega)]
  simp only
  ext <;> simp only <;> split_ifs <;> omega

/-- Every other label lies in `R` or in `L` (it does not cross `d`). -/
lemma region {i : Fin (m + 1)} (hi : i ≠ d) (hic : i ≠ c) :
    (InR u v (T i) ∧ T i ≠ (u, v)) ∨
    (((T i).2 ≤ u ∨ v ≤ (T i).1 ∨ ((T i).1 ≤ u ∧ v ≤ (T i).2)) ∧ T i ≠ (u, v)) := by
  have hne : T i ≠ (u, v) := fun e => hi (hT.inj hic hdc (e.trans hTd.symm))
  have hx := hT.noncross (hT.edge hic) (hT.edge hdc)
  have hl := hT.lt hic
  rw [hTd] at hx
  have key : InR u v (T i) ∨
      ((T i).2 ≤ u ∨ v ≤ (T i).1 ∨ ((T i).1 ≤ u ∧ v ≤ (T i).2)) := by
    unfold InR
    unfold Cross at hx; simp only at hx
    omega
  exact key.imp (fun h => ⟨h, hne⟩) (fun h => ⟨h, hne⟩)

end Recut

section Recut2

variable {p q : ℕ} {c d : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
  (hdc : d ≠ c) {u v : ℕ} (hTd : T d = (u, v)) (hbr : u ≤ p ∧ p < v)
include hT hdc hTd hbr

lemma psiR_mono : ∀ x y, (u ≤ x ∧ x ≤ v) → (u ≤ y ∧ y ≤ v) →
    (x < y ↔ psiR p q u v x < psiR p q u v y) := by
  have uf := uv_facts hT hdc hTd hbr
  intro x y hx hy; unfold psiR; split_ifs <;> omega

lemma psiL_mono : ∀ x y, ((x ≤ u ∨ v ≤ x) ∧ x ≤ p + q + 1) → ((y ≤ u ∨ v ≤ y) ∧ y ≤ p + q + 1) →
    (x < y ↔ psiL p u v x < psiL p u v y) := by
  have uf := uv_facts hT hdc hTd hbr
  intro x y hx hy; unfold psiL; split_ifs <;> omega

lemma psiR_inj {x y : ℕ} (hx : u ≤ x ∧ x ≤ v) (hy : u ≤ y ∧ y ≤ v)
    (h : psiR p q u v x = psiR p q u v y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · have := (psiR_mono hT hdc hTd hbr x y hx hy).1 h'; omega
  · exact h'
  · have := (psiR_mono hT hdc hTd hbr y x hy hx).1 h'; omega

lemma psiL_inj {x y : ℕ} (hx : (x ≤ u ∨ v ≤ x) ∧ x ≤ p + q + 1)
    (hy : (y ≤ u ∨ v ≤ y) ∧ y ≤ p + q + 1)
    (h : psiL p u v x = psiL p u v y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · have := (psiL_mono hT hdc hTd hbr x y hx hy).1 h'; omega
  · exact h'
  · have := (psiL_mono hT hdc hTd hbr y x hy hx).1 h'; omega

/-- The three kinds of labels after re-cutting. -/
lemma recut_cases {i : Fin (m + 1)} (hi : i ≠ d) :
    (i = c ∧ recut p q d T i = (p - u, 2 * p + q + 2 - v)) ∨
    (i ≠ c ∧ (u ≤ (T i).1 ∧ (T i).2 ≤ v) ∧ ¬ ((T i).1 = u ∧ (T i).2 = v) ∧
      recut p q d T i = (psiR p q u v (T i).1, psiR p q u v (T i).2)) ∨
    (i ≠ c ∧ ((T i).2 ≤ u ∨ v ≤ (T i).1 ∨ ((T i).1 ≤ u ∧ v ≤ (T i).2)) ∧
      ¬ ((T i).1 = u ∧ (T i).2 = v) ∧
      recut p q d T i = (psiL p u v (T i).1, psiL p u v (T i).2)) := by
  by_cases hic : i = c
  · exact Or.inl ⟨hic, by rw [hic]; exact recut_c hT hdc hTd hbr⟩
  have hl := hT.lt hic
  rcases region hT hdc hTd hbr hi hic with ⟨hR, hne⟩ | ⟨hL, hne⟩
  · have hne' : ¬ ((T i).1 = u ∧ (T i).2 = v) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
    refine Or.inr (Or.inl ⟨hic, hR, hne', ?_⟩)
    rw [recut_ne hT hdc hTd hbr hi]; unfold cmap; rw [if_pos hR]
  · have hne' : ¬ ((T i).1 = u ∧ (T i).2 = v) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
    refine Or.inr (Or.inr ⟨hic, hL, hne', ?_⟩)
    rw [recut_ne hT hdc hTd hbr hi]; unfold cmap; rw [if_neg (by unfold InR; omega)]

lemma recut_diag {i : Fin (m + 1)} (hi : i ≠ d) : IsDiag (p + q + 2) (recut p q d T i) := by
  have uf := uv_facts hT hdc hTd hbr
  have hp := hT.hp; have hq := hT.hq
  unfold IsDiag
  rcases recut_cases hT hdc hTd hbr hi with ⟨-, e⟩ | ⟨hic, hR, hne, e⟩ | ⟨hic, hL, hne, e⟩
  · rw [e]; simp only; omega
  · have hl := hT.lt hic; rw [e]; simp only; unfold psiR; split_ifs <;> omega
  · have hl := hT.lt hic; rw [e]; simp only; unfold psiL; split_ifs <;> omega

lemma recut_inj {i j : Fin (m + 1)} (hi : i ≠ d) (hj : j ≠ d)
    (hij : recut p q d T i = recut p q d T j) : i = j := by
  have uf := uv_facts hT hdc hTd hbr
  have hp := hT.hp; have hq := hT.hq
  rcases recut_cases hT hdc hTd hbr hi with ⟨hic, e⟩ | ⟨hic, hR, hne, e⟩ | ⟨hic, hL, hne, e⟩ <;>
  rcases recut_cases hT hdc hTd hbr hj with ⟨hjc, e'⟩ | ⟨hjc, hR', hne', e'⟩ | ⟨hjc, hL', hne', e'⟩
  · rw [hic, hjc]
  all_goals rw [e, e'] at hij; simp only [Prod.mk.injEq] at hij
  · have hl := hT.lt hjc; unfold psiR at hij; split_ifs at hij <;> omega
  · have hl := hT.lt hjc; unfold psiL at hij; split_ifs at hij <;> omega
  · have hl := hT.lt hic; unfold psiR at hij; split_ifs at hij <;> omega
  · have hl := hT.lt hic; have hl' := hT.lt hjc
    exact hT.inj hic hjc (Prod.ext (psiR_inj hT hdc hTd hbr ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hij.1)
      (psiR_inj hT hdc hTd hbr ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hij.2))
  · have hl := hT.lt hic; have hl' := hT.lt hjc
    unfold psiR psiL at hij; split_ifs at hij <;> omega
  · have hl := hT.lt hic; unfold psiL at hij; split_ifs at hij <;> omega
  · have hl := hT.lt hic; have hl' := hT.lt hjc
    unfold psiR psiL at hij; split_ifs at hij <;> omega
  · have hl := hT.lt hic; have hl' := hT.lt hjc
    exact hT.inj hic hjc (Prod.ext (psiL_inj hT hdc hTd hbr ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hij.1)
      (psiL_inj hT hdc hTd hbr ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hij.2))

lemma recut_noncross {i j : Fin (m + 1)} (hi : i ≠ d) (hj : j ≠ d) :
    ¬ Cross (recut p q d T i) (recut p q d T j) := by
  have uf := uv_facts hT hdc hTd hbr
  have hp := hT.hp; have hq := hT.hq
  rcases recut_cases hT hdc hTd hbr hi with ⟨hic, e⟩ | ⟨hic, hR, hne, e⟩ | ⟨hic, hL, hne, e⟩ <;>
  rcases recut_cases hT hdc hTd hbr hj with ⟨hjc, e'⟩ | ⟨hjc, hR', hne', e'⟩ | ⟨hjc, hL', hne', e'⟩ <;>
  rw [e, e']
  · exact not_cross_self _
  · have hl := hT.lt hjc
    refine (noncross_sep (u := p - u) (v := 2 * p + q + 2 - v) ?_ ?_ ?_ ?_).1 <;>
      (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega
  · have hl := hT.lt hjc
    refine (noncross_sep (u := p - u) (v := 2 * p + q + 2 - v) ?_ ?_ ?_ ?_).2 <;>
      (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega
  · have hl := hT.lt hic
    refine (noncross_sep (u := p - u) (v := 2 * p + q + 2 - v) ?_ ?_ ?_ ?_).2 <;>
      (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega
  · have hl := hT.lt hic; have hl' := hT.lt hjc
    have := hT.noncross (hT.edge hic) (hT.edge hjc)
    rwa [cross_map (psiR_mono hT hdc hTd hbr) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩] at this
  · have hl := hT.lt hic; have hl' := hT.lt hjc
    refine (noncross_sep (u := p - u) (v := 2 * p + q + 2 - v) ?_ ?_ ?_ ?_).2 <;>
      (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega
  · have hl := hT.lt hic
    refine (noncross_sep (u := p - u) (v := 2 * p + q + 2 - v) ?_ ?_ ?_ ?_).1 <;>
      (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega
  · have hl := hT.lt hic; have hl' := hT.lt hjc
    refine (noncross_sep (u := p - u) (v := 2 * p + q + 2 - v) ?_ ?_ ?_ ?_).1 <;>
      (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega
  · have hl := hT.lt hic; have hl' := hT.lt hjc
    have := hT.noncross (hT.edge hic) (hT.edge hjc)
    rwa [cross_map (psiL_mono hT hdc hTd hbr) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩] at this

lemma recut_maximal {z : ℕ × ℕ} (hz : IsDiag (p + q + 2) z)
    (hnc : ∀ i, i ≠ d → ¬ Cross z (recut p q d T i)) : ∃ i, i ≠ d ∧ recut p q d T i = z := by
  have uf := uv_facts hT hdc hTd hbr
  have hp := hT.hp; have hq := hT.hq
  have hcz := hnc c hdc.symm
  rw [recut_c hT hdc hTd hbr] at hcz
  rcases z with ⟨z1, z2⟩
  unfold IsDiag at hz; simp only at hz
  by_cases hzc : z1 = p - u ∧ z2 = 2 * p + q + 2 - v
  · refine ⟨c, hdc.symm, ?_⟩
    rw [recut_c hT hdc hTd hbr, hzc.1, hzc.2]
  have hcase : (p - u ≤ z1 ∧ z2 ≤ 2 * p + q + 2 - v) ∨
      (z2 ≤ p - u ∨ 2 * p + q + 2 - v ≤ z1 ∨ (z1 ≤ p - u ∧ 2 * p + q + 2 - v ≤ z2)) := by
    unfold Cross at hcz; simp only at hcz; omega
  -- the preimage chord
  have key : ∀ w : ℕ × ℕ, IsDiag (p + q + 2) w →
      (∀ i, i ≠ c → i ≠ d → ¬ Cross w (T i)) → ¬ Cross w (u, v) → w ≠ (u, v) →
      (∀ i, i ≠ c → i ≠ d → T i = w → recut p q d T i = (z1, z2)) →
      ∃ i, i ≠ d ∧ recut p q d T i = (z1, z2) := by
    intro w hw hwc hwd hwne hrec
    obtain ⟨i', hi'⟩ := hT.tri.maximal w hw (fun i' => by
      have hic := Fin.succAbove_ne c i'
      simp only [Function.comp_apply]
      by_cases hid : c.succAbove i' = d
      · rw [hid, hTd]; exact hwd
      · exact hwc _ hic hid)
    simp only [Function.comp_apply] at hi'
    have hic := Fin.succAbove_ne c i'
    have hid : c.succAbove i' ≠ d := fun e => hwne (by rw [← hi', e, hTd])
    exact ⟨_, hid, hrec _ hic hid hi'⟩
  rcases hcase with hin | hout
  · -- inside: preimage in `L`
    set w : ℕ × ℕ := (psiLinv p u v z1, psiLinv p u v z2) with hw
    have hw1 : (w.1 ≤ u ∨ v ≤ w.1) ∧ w.1 ≤ p + q + 1 := by
      simp only [hw, psiLinv]; split_ifs <;> omega
    have hw2 : (w.2 ≤ u ∨ v ≤ w.2) ∧ w.2 ≤ p + q + 1 := by
      simp only [hw, psiLinv]; split_ifs <;> omega
    have hpw1 : psiL p u v w.1 = z1 := by simp only [hw, psiLinv, psiL]; split_ifs <;> omega
    have hpw2 : psiL p u v w.2 = z2 := by simp only [hw, psiLinv, psiL]; split_ifs <;> omega
    have hwd : IsDiag (p + q + 2) w := by
      unfold IsDiag; simp only [hw, psiLinv]; split_ifs <;> omega
    have hwL : w.2 ≤ u ∨ v ≤ w.1 ∨ (w.1 ≤ u ∧ v ≤ w.2) := by
      simp only [hw, psiLinv]; split_ifs <;> omega
    have hwne : ¬ (w.1 = u ∧ w.2 = v) := by
      simp only [hw, psiLinv]; split_ifs <;> omega
    have hwl : w.1 < w.2 := by unfold IsDiag at hwd; omega
    refine key w hwd (fun i hic hid => ?_) ?_ (fun e => hwne ⟨by rw [e], by rw [e]⟩) ?_
    · have hl := hT.lt hic
      rcases recut_cases hT hdc hTd hbr hid with ⟨h, -⟩ | ⟨-, hR, hne, e⟩ | ⟨-, hL, hne, e⟩
      · exact absurd h hic
      · exact (noncross_sep (u := u) (v := v) hR hwL (by omega) hwl).2
      · have := hnc i hid
        rw [e, ← hpw1, ← hpw2, ← cross_map (psiL_mono hT hdc hTd hbr) hw1 hw2
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩] at this
        exact this
    · exact (noncross_sep (u := u) (v := v) (x := (u, v)) ⟨le_rfl, le_rfl⟩ hwL (by simp; omega)
        hwl).2
    · intro i hic hid e
      have hl := hT.lt hic
      rcases recut_cases hT hdc hTd hbr hid with ⟨h, -⟩ | ⟨-, hR, hne, e'⟩ | ⟨-, hL, hne, e'⟩
      · exact absurd h hic
      · rw [e] at hR hne; omega
      · rw [e', e, hpw1, hpw2]
  · -- outside: preimage in `R`
    set w : ℕ × ℕ := (psiRinv p q u v z1, psiRinv p q u v z2) with hw
    have hw1 : u ≤ w.1 ∧ w.1 ≤ v := by simp only [hw, psiRinv]; split_ifs <;> omega
    have hw2 : u ≤ w.2 ∧ w.2 ≤ v := by simp only [hw, psiRinv]; split_ifs <;> omega
    have hpw1 : psiR p q u v w.1 = z1 := by simp only [hw, psiRinv, psiR]; split_ifs <;> omega
    have hpw2 : psiR p q u v w.2 = z2 := by simp only [hw, psiRinv, psiR]; split_ifs <;> omega
    have hwd : IsDiag (p + q + 2) w := by
      unfold IsDiag; simp only [hw, psiRinv]; split_ifs <;> omega
    have hwne : ¬ (w.1 = u ∧ w.2 = v) := by
      simp only [hw, psiRinv]; split_ifs <;> omega
    have hwl : w.1 < w.2 := by unfold IsDiag at hwd; omega
    refine key w hwd (fun i hic hid => ?_) ?_ (fun e => hwne ⟨by rw [e], by rw [e]⟩) ?_
    · have hl := hT.lt hic
      rcases recut_cases hT hdc hTd hbr hid with ⟨h, -⟩ | ⟨-, hR, hne, e⟩ | ⟨-, hL, hne, e⟩
      · exact absurd h hic
      · have := hnc i hid
        rw [e, ← hpw1, ← hpw2, ← cross_map (psiR_mono hT hdc hTd hbr) hw1 hw2
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩] at this
        exact this
      · exact (noncross_sep (u := u) (v := v) ⟨hw1.1, hw2.2⟩ hL hwl (by omega)).1
    · unfold Cross; simp only; omega
    · intro i hic hid e
      have hl := hT.lt hic
      rcases recut_cases hT hdc hTd hbr hid with ⟨h, -⟩ | ⟨-, hR, hne, e'⟩ | ⟨-, hL, hne, e'⟩
      · exact absurd h hic
      · rw [e', e, hpw1, hpw2]
      · rw [e] at hL hne; omega

/-- **The re-cut triangulation is a cut triangulation along `d`.** -/
theorem AnnTri.recut : AnnTri p q d (recut p q d T) := by
  refine ⟨hT.hp, hT.hq, recut_d hT hdc hTd hbr, ⟨fun i' => ?_, fun i' j' h => ?_, fun i' j' => ?_,
    fun z hz hnc => ?_⟩⟩
  · exact recut_diag hT hdc hTd hbr (Fin.succAbove_ne d i')
  · exact Fin.succAbove_right_injective
      (recut_inj hT hdc hTd hbr (Fin.succAbove_ne d i') (Fin.succAbove_ne d j') h)
  · exact recut_noncross hT hdc hTd hbr (Fin.succAbove_ne d i') (Fin.succAbove_ne d j')
  · obtain ⟨i, hid, hi⟩ := recut_maximal hT hdc hTd hbr hz (fun i hid => by
      obtain ⟨i', rfl⟩ := exists_pre hid
      exact hnc i')
    obtain ⟨i', rfl⟩ := exists_pre hid
    exact ⟨i', hi⟩


end Recut2

lemma ae_iff' {p q : ℕ} {c' : Fin (m + 1)} {T' : Fin (m + 1) → ℕ × ℕ} (z : ℕ × ℕ) :
    AE p q c' T' z ↔ IsSide (p + q + 2) z ∨ ∃ i, i ≠ c' ∧ T' i = z := by
  unfold AE Edge
  constructor
  · rintro (h | ⟨i', rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, Fin.succAbove_ne c' i', rfl⟩
  · rintro (h | ⟨i, hi, rfl⟩)
    · exact Or.inl h
    · obtain ⟨i', rfl⟩ := exists_pre hi; exact Or.inr ⟨i', rfl⟩

section Recut3

variable {p q : ℕ} {c d : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
  (hdc : d ≠ c) {u v : ℕ} (hTd : T d = (u, v)) (hbr : u ≤ p ∧ p < v)
include hT hdc hTd hbr

/-- Edges of the region `R` correspond. -/
lemma edge_R {a b : ℕ} (ha : u ≤ a) (hab : a < b) (hb : b ≤ v) :
    AE p q c T (a, b) ↔ AE p q d (recut p q d T) (psiR p q u v a, psiR p q u v b) := by
  have uf := uv_facts hT hdc hTd hbr
  have hp := hT.hp; have hq := hT.hq
  rw [ae_iff', ae_iff']
  constructor
  · rintro (hs | ⟨i, hic, hi⟩)
    · unfold IsSide at hs; simp only at hs
      by_cases hap : a = p
      · refine Or.inr ⟨c, hdc.symm, ?_⟩
        rw [recut_c hT hdc hTd hbr]; unfold psiR; ext <;> simp only <;> split_ifs <;> omega
      · left; unfold IsSide psiR; simp only; split_ifs <;> omega
    · by_cases hid : i = d
      · rw [hid, hTd] at hi; simp only [Prod.mk.injEq] at hi
        left; unfold IsSide psiR; simp only; split_ifs <;> omega
      · refine Or.inr ⟨i, hid, ?_⟩
        rcases recut_cases hT hdc hTd hbr hid with ⟨h, -⟩ | ⟨-, hR, hne, e⟩ | ⟨-, hL, hne, e⟩
        · exact absurd h hic
        · rw [e, hi]
        · rw [hi] at hL hne; simp only at hL hne; omega
  · rintro (hs | ⟨i, hid, hi⟩)
    · unfold IsSide psiR at hs; simp only at hs
      by_cases h0 : a = u ∧ b = v
      · exact Or.inr ⟨d, hdc, by rw [hTd, h0.1, h0.2]⟩
      · left; unfold IsSide; simp only; split_ifs at hs <;> omega
    · rcases recut_cases hT hdc hTd hbr hid with ⟨hic, e⟩ | ⟨hic, hR, hne, e⟩ | ⟨hic, hL, hne, e⟩
      · rw [e] at hi; simp only [Prod.mk.injEq] at hi
        left; unfold IsSide; unfold psiR at hi; simp only; split_ifs at hi <;> omega
      · rw [e] at hi; simp only [Prod.mk.injEq] at hi
        have hl := hT.lt hic
        refine Or.inr ⟨i, hic, Prod.ext ?_ ?_⟩
        · exact psiR_inj hT hdc hTd hbr ⟨by omega, by omega⟩ ⟨ha, by omega⟩ hi.1
        · exact psiR_inj hT hdc hTd hbr ⟨by omega, by omega⟩ ⟨by omega, hb⟩ hi.2
      · rw [e] at hi; simp only [Prod.mk.injEq] at hi
        have hl := hT.lt hic
        unfold psiR psiL at hi; split_ifs at hi <;> omega

/-- Edges of the region `L` correspond. -/
lemma edge_L {a b : ℕ} (ha : (a ≤ u ∨ v ≤ a) ∧ a ≤ p + q + 1) (hb : (b ≤ u ∨ v ≤ b) ∧ b ≤ p + q + 1)
    (hab : a < b) :
    AE p q c T (a, b) ↔ AE p q d (recut p q d T) (psiL p u v a, psiL p u v b) := by
  have uf := uv_facts hT hdc hTd hbr
  have hp := hT.hp; have hq := hT.hq
  rw [ae_iff', ae_iff']
  constructor
  · rintro (hs | ⟨i, hic, hi⟩)
    · unfold IsSide at hs; simp only at hs
      by_cases h0 : a = 0 ∧ b = p + q + 1
      · refine Or.inr ⟨c, hdc.symm, ?_⟩
        rw [recut_c hT hdc hTd hbr]; unfold psiL; ext <;> simp only <;> split_ifs <;> omega
      · left; unfold IsSide psiL; simp only; split_ifs <;> omega
    · by_cases hid : i = d
      · rw [hid, hTd] at hi; simp only [Prod.mk.injEq] at hi
        left; unfold IsSide psiL; simp only; split_ifs <;> omega
      · refine Or.inr ⟨i, hid, ?_⟩
        rcases recut_cases hT hdc hTd hbr hid with ⟨h, -⟩ | ⟨-, hR, hne, e⟩ | ⟨-, hL, hne, e⟩
        · exact absurd h hic
        · rw [hi] at hR hne; simp only at hR hne; omega
        · rw [e, hi]
  · rintro (hs | ⟨i, hid, hi⟩)
    · unfold IsSide psiL at hs; simp only at hs
      by_cases h0 : a = u ∧ b = v
      · exact Or.inr ⟨d, hdc, by rw [hTd, h0.1, h0.2]⟩
      · left; unfold IsSide; simp only; split_ifs at hs <;> omega
    · rcases recut_cases hT hdc hTd hbr hid with ⟨hic, e⟩ | ⟨hic, hR, hne, e⟩ | ⟨hic, hL, hne, e⟩
      · rw [e] at hi; simp only [Prod.mk.injEq] at hi
        left; unfold IsSide; unfold psiL at hi; simp only; split_ifs at hi <;> omega
      · rw [e] at hi; simp only [Prod.mk.injEq] at hi
        have hl := hT.lt hic
        unfold psiR psiL at hi; split_ifs at hi <;> omega
      · rw [e] at hi; simp only [Prod.mk.injEq] at hi
        have hl := hT.lt hic
        refine Or.inr ⟨i, hic, Prod.ext ?_ ?_⟩
        · exact psiL_inj hT hdc hTd hbr ⟨by omega, by omega⟩ ha hi.1
        · exact psiL_inj hT hdc hTd hbr ⟨by omega, by omega⟩ hb hi.2

lemma phi_R {x y : ℕ × ℕ} (hx : u ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ v) (hy : u ≤ y.1 ∧ y.1 < y.2 ∧ y.2 ≤ v) :
    phi (AE p q c T) x y = phi (AE p q d (recut p q d T))
      (psiR p q u v x.1, psiR p q u v x.2) (psiR p q u v y.1, psiR p q u v y.2) :=
  phi_map (S := fun z => u ≤ z ∧ z ≤ v) (psiR_mono hT hdc hTd hbr)
    (fun a b ha hb hab => edge_R hT hdc hTd hbr ha.1 hab hb.2)
    ⟨hx.1, by omega⟩ ⟨by omega, hx.2.2⟩ ⟨hy.1, by omega⟩ ⟨by omega, hy.2.2⟩ hx.2.1 hy.2.1

lemma phi_L {x y : ℕ × ℕ} (hx1 : (x.1 ≤ u ∨ v ≤ x.1) ∧ x.1 ≤ p + q + 1)
    (hx2 : (x.2 ≤ u ∨ v ≤ x.2) ∧ x.2 ≤ p + q + 1) (hy1 : (y.1 ≤ u ∨ v ≤ y.1) ∧ y.1 ≤ p + q + 1)
    (hy2 : (y.2 ≤ u ∨ v ≤ y.2) ∧ y.2 ≤ p + q + 1) (hx : x.1 < x.2) (hy : y.1 < y.2) :
    phi (AE p q c T) x y = phi (AE p q d (recut p q d T))
      (psiL p u v x.1, psiL p u v x.2) (psiL p u v y.1, psiL p u v y.2) :=
  phi_map (S := fun z => (z ≤ u ∨ v ≤ z) ∧ z ≤ p + q + 1) (psiL_mono hT hdc hTd hbr)
    (fun a b ha hb hab => edge_L hT hdc hTd hbr ha hb hab) hx1 hx2 hy1 hy2 hx hy

lemma phi_old_cross {x y : ℕ × ℕ} (hx : x.1 < x.2) (hy : y.1 < y.2)
    (hxR : u ≤ x.1 ∧ x.2 ≤ v) (hyL : y.2 ≤ u ∨ v ≤ y.1 ∨ (y.1 ≤ u ∧ v ≤ y.2))
    (hx' : ¬ (x.1 = u ∧ x.2 = v)) (hy' : ¬ (y.1 = u ∧ y.2 = v)) : phi (AE p q c T) x y = 0 := by
  have he := hT.edge hdc
  rw [hTd] at he
  exact phi_cross hT.tri he hx hy hxR hyL (fun e => hx' ⟨by rw [e], by rw [e]⟩)
    (fun e => hy' ⟨by rw [e], by rw [e]⟩)

lemma phi_new_cross {x y : ℕ × ℕ} (hx : x.1 < x.2) (hy : y.1 < y.2)
    (hxR : p - u ≤ x.1 ∧ x.2 ≤ 2 * p + q + 2 - v)
    (hyL : y.2 ≤ p - u ∨ 2 * p + q + 2 - v ≤ y.1 ∨ (y.1 ≤ p - u ∧ 2 * p + q + 2 - v ≤ y.2))
    (hx' : ¬ (x.1 = p - u ∧ x.2 = 2 * p + q + 2 - v))
    (hy' : ¬ (y.1 = p - u ∧ y.2 = 2 * p + q + 2 - v)) :
    phi (AE p q d (recut p q d T)) x y = 0 := by
  have hT'' := hT.recut hdc hTd hbr
  have he := hT''.edge hdc.symm
  rw [recut_c hT hdc hTd hbr] at he
  exact phi_cross hT''.tri he hx hy hxR hyL (fun e => hx' ⟨by rw [e], by rw [e]⟩)
    (fun e => hy' ⟨by rw [e], by rw [e]⟩)

lemma psiR_p : psiR p q u v p = p - u := by
  have uf := uv_facts hT hdc hTd hbr; unfold psiR; split_ifs <;> omega
lemma psiR_p1 : psiR p q u v (p + 1) = 2 * p + q + 2 - v := by
  have uf := uv_facts hT hdc hTd hbr; unfold psiR; split_ifs <;> omega
lemma psiR_u : psiR p q u v u = 0 := by
  have uf := uv_facts hT hdc hTd hbr; unfold psiR; split_ifs <;> omega
lemma psiR_v : psiR p q u v v = p + q + 1 := by
  have uf := uv_facts hT hdc hTd hbr; unfold psiR; split_ifs <;> omega
lemma psiL_0 : psiL p u v 0 = p - u := by
  have uf := uv_facts hT hdc hTd hbr; unfold psiL; split_ifs <;> omega
lemma psiL_N : psiL p u v (p + q + 1) = 2 * p + q + 2 - v := by
  have uf := uv_facts hT hdc hTd hbr; unfold psiL; split_ifs <;> omega
lemma psiL_u : psiL p u v u = p := by
  have uf := uv_facts hT hdc hTd hbr; unfold psiL; split_ifs <;> omega
lemma psiL_v : psiL p u v v = p + 1 := by
  have uf := uv_facts hT hdc hTd hbr; unfold psiL; split_ifs <;> omega

lemma recut_row_c {j : Fin (m + 1)} (hjc : j ≠ c) (hjd : j ≠ d) :
    annB p q d (recut p q d T) c j = annB p q c T c j := by
  have uf := uv_facts hT hdc hTd hbr
  have hp := hT.hp; have hq := hT.hq
  have hl := hT.lt hjc
  rw [annB_off _ hdc.symm hjd, annB_cut_row _ hjc, recut_c hT hdc hTd hbr]
  rcases recut_cases hT hdc hTd hbr hjd with ⟨h, -⟩ | ⟨-, hR, hne, ej⟩ | ⟨-, hL, hne, ej⟩
  · exact absurd h hjc
  · rw [ej, phi_anti _ (0, p + q + 1), phi_old_cross hT hdc hTd hbr (by omega) (by simp only; omega)
      hR (by simp only; omega) hne (by simp only; omega),
      phi_R hT hdc hTd hbr (x := (p, p + 1)) (by simp only; omega) (by omega)]
    simp only [psiR_p hT hdc hTd hbr, psiR_p1 hT hdc hTd hbr]; ring
  · rw [ej, phi_old_cross hT hdc hTd hbr (x := (p, p + 1)) (by simp only; omega) (by omega)
      (by simp only; omega) hL (by simp only; omega) hne,
      phi_L hT hdc hTd hbr (x := (0, p + q + 1)) (by simp only; omega) (by simp only; omega)
        (by omega) (by omega) (by simp only; omega) (by omega)]
    simp only [psiL_0 hT hdc hTd hbr, psiL_N hT hdc hTd hbr]; ring

lemma recut_row_d {j : Fin (m + 1)} (hjc : j ≠ c) (hjd : j ≠ d) :
    annB p q d (recut p q d T) d j = annB p q c T d j := by
  have uf := uv_facts hT hdc hTd hbr
  have hp := hT.hp; have hq := hT.hq
  have hl := hT.lt hjc
  rw [annB_cut_row _ hjd, annB_off _ hdc hjc, hTd]
  rcases recut_cases hT hdc hTd hbr hjd with ⟨h, -⟩ | ⟨-, hR, hne, ej⟩ | ⟨-, hL, hne, ej⟩
  · exact absurd h hjc
  · rw [ej, phi_R hT hdc hTd hbr (x := (u, v)) (by simp only; omega) (by omega),
      psiR_u hT hdc hTd hbr, psiR_v hT hdc hTd hbr,
      phi_new_cross hT hdc hTd hbr (x := (p, p + 1)) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega)]
    ring
  · rw [ej, phi_L hT hdc hTd hbr (x := (u, v)) (by simp only; omega) (by simp only; omega)
        (by omega) (by omega) (by simp only; omega) (by omega),
      psiL_u hT hdc hTd hbr, psiL_v hT hdc hTd hbr, phi_anti _ (0, p + q + 1),
      phi_new_cross hT hdc hTd hbr (y := (0, p + q + 1)) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega)]
    ring

lemma recut_row {i j : Fin (m + 1)} (hic : i ≠ c) (hid : i ≠ d) (hjc : j ≠ c) (hjd : j ≠ d) :
    annB p q d (recut p q d T) i j = annB p q c T i j := by
  have uf := uv_facts hT hdc hTd hbr
  have hp := hT.hp; have hq := hT.hq
  have hl := hT.lt hjc; have hl' := hT.lt hic
  rw [annB_off _ hid hjd, annB_off _ hic hjc]
  rcases recut_cases hT hdc hTd hbr hid with ⟨h, -⟩ | ⟨-, hR, hne, ei⟩ | ⟨-, hL, hne, ei⟩ <;>
  rcases recut_cases hT hdc hTd hbr hjd with ⟨h', -⟩ | ⟨-, hR', hne', ej⟩ | ⟨-, hL', hne', ej⟩
  · exact absurd h hic
  · exact absurd h hic
  · exact absurd h hic
  · exact absurd h' hjc
  · rw [ei, ej, phi_R hT hdc hTd hbr ⟨hR.1, by omega, hR.2⟩ ⟨hR'.1, by omega, hR'.2⟩]
  · rw [ei, ej, phi_old_cross hT hdc hTd hbr (by omega) (by omega) hR hL' hne hne', phi_anti,
      phi_new_cross hT hdc hTd hbr (x := (psiL p u v (T j).1, psiL p u v (T j).2))
        (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega)]
    ring
  · exact absurd h' hjc
  · rw [ei, ej, phi_new_cross hT hdc hTd hbr (x := (psiL p u v (T i).1, psiL p u v (T i).2))
        (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega) (by (try simp only [psiR, psiL]) <;> (try split_ifs) <;> omega), phi_anti (AE p q c T) (T i),
      phi_old_cross hT hdc hTd hbr (by omega) (by omega) hR' hL hne' hne]
    ring
  · rw [ei, ej, phi_L hT hdc hTd hbr (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)]

lemma recut_cd : annB p q d (recut p q d T) c d = annB p q c T c d := by
  have uf := uv_facts hT hdc hTd hbr
  have hp := hT.hp; have hq := hT.hq
  rw [annB_cut_col _ hdc.symm, annB_cut_row _ hdc, recut_c hT hdc hTd hbr, hTd,
    phi_L hT hdc hTd hbr (x := (0, p + q + 1)) (y := (u, v)) (by simp only; omega)
      (by simp only; omega) (by simp only; omega) (by simp only; omega) (by simp only; omega)
      (by simp only; omega),
    phi_R hT hdc hTd hbr (x := (p, p + 1)) (y := (u, v)) (by simp only; omega)
      (by simp only; omega)]
  simp only [psiL_0 hT hdc hTd hbr, psiL_N hT hdc hTd hbr, psiL_u hT hdc hTd hbr,
    psiL_v hT hdc hTd hbr, psiR_p hT hdc hTd hbr, psiR_p1 hT hdc hTd hbr, psiR_u hT hdc hTd hbr,
    psiR_v hT hdc hTd hbr]
  ring

/-- **Re-cutting does not change the matrix.** -/
theorem annB_recut : annB p q d (recut p q d T) = annB p q c T := by
  have H : ∀ i j, i ≠ j → ((j ≠ c ∧ j ≠ d) ∨ (i = c ∧ j = d)) →
      annB p q d (recut p q d T) i j = annB p q c T i j := by
    intro i j hij hj
    rcases hj with ⟨hjc, hjd⟩ | ⟨rfl, rfl⟩
    · by_cases hic : i = c
      · rw [hic]; exact recut_row_c hT hdc hTd hbr hjc hjd
      by_cases hid : i = d
      · rw [hid]; exact recut_row_d hT hdc hTd hbr hjc hjd
      exact recut_row hT hdc hTd hbr hic hid hjc hjd
    · exact recut_cd hT hdc hTd hbr
  ext i j
  by_cases hij : i = j
  · rw [hij, annB_self, annB_self]
  by_cases hj : (j ≠ c ∧ j ≠ d) ∨ (i = c ∧ j = d)
  · exact H i j hij hj
  · have h2 : (i ≠ c ∧ i ≠ d) ∨ (j = c ∧ i = d) := by
      by_cases hjc : j = c
      · by_cases hid : i = d
        · exact Or.inr ⟨hjc, hid⟩
        · left; exact ⟨fun e => hij (e.trans hjc.symm), hid⟩
      · have hjd : j = d := by tauto
        by_cases hic : i = c
        · exact absurd ⟨hic, hjd⟩ (fun h => hj (Or.inr h))
        · exact Or.inl ⟨hic, fun e => hij (e.trans hjd.symm)⟩
    have := H j i (Ne.symm hij) h2
    rw [annB_isSkew p q d _ i j, annB_isSkew p q c T i j] at this
    linarith

/-- Re-cutting preserves the kind of every label. -/
lemma recut_kind (i : Fin (m + 1)) :
    (IsBr p (recut p q d T i) ↔ IsBr p (T i)) ∧ (IsOut p (recut p q d T i) ↔ IsOut p (T i)) ∧
    (IsIn p (recut p q d T i) ↔ IsIn p (T i)) := by
  have uf := uv_facts hT hdc hTd hbr
  have hp := hT.hp; have hq := hT.hq
  unfold IsBr IsOut IsIn
  by_cases hid : i = d
  · rw [hid, recut_d hT hdc hTd hbr, hTd]; simp only; omega
  rcases recut_cases hT hdc hTd hbr hid with ⟨hic, e⟩ | ⟨hic, hR, hne, e⟩ | ⟨hic, hL, hne, e⟩
  · rw [e, hic, hT.cut]; simp only; omega
  · have hl := hT.lt hic; rw [e]; simp only [psiR]; split_ifs <;> omega
  · have hl := hT.lt hic; rw [e]; simp only [psiL]; split_ifs <;> omega

lemma recut_lex {i j : Fin (m + 1)} (hic : i ≠ c) (hid : i ≠ d) (hjc : j ≠ c) (hjd : j ≠ d)
    (hij : annB p q c T i j ≠ 0) :
    ((recut p q d T j).1 < (recut p q d T i).1 ↔ (T j).1 < (T i).1) := by
  have uf := uv_facts hT hdc hTd hbr
  have hl := hT.lt hjc; have hl' := hT.lt hic
  rw [annB_off _ hic hjc] at hij
  rcases recut_cases hT hdc hTd hbr hid with ⟨h, -⟩ | ⟨-, hR, hne, ei⟩ | ⟨-, hL, hne, ei⟩ <;>
  rcases recut_cases hT hdc hTd hbr hjd with ⟨h', -⟩ | ⟨-, hR', hne', ej⟩ | ⟨-, hL', hne', ej⟩
  · exact absurd h hic
  · exact absurd h hic
  · exact absurd h hic
  · exact absurd h' hjc
  · rw [ei, ej]; exact (psiR_mono hT hdc hTd hbr _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).symm
  · exact absurd (phi_old_cross hT hdc hTd hbr (by omega) (by omega) hR hL' hne hne') hij
  · exact absurd h' hjc
  · rw [phi_anti, phi_old_cross hT hdc hTd hbr (by omega) (by omega) hR' hL hne' hne] at hij
    simp at hij
  · rw [ei, ej]; exact (psiL_mono hT hdc hTd hbr _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).symm

/-- Re-cutting preserves the reference degrees on the arrows. -/
lemma recut_gP {i j : Fin (m + 1)} (hij : annB p q c T i j ≠ 0) :
    gP p (recut p q d T) i j = gP p T i j := by
  have ki := (recut_kind hT hdc hTd hbr i).1
  have kj := (recut_kind hT hdc hTd hbr j).1
  unfold gP
  by_cases hbi : IsBr p (T i)
  · by_cases hbj : IsBr p (T j)
    · rw [if_pos (ki.2 hbi), if_pos hbi, if_pos (kj.2 hbj), if_pos hbj]
    · rw [if_pos (ki.2 hbi), if_pos hbi, if_neg (fun h => hbj (kj.1 h)), if_neg hbj]
  · rw [if_neg (fun h => hbi (ki.1 h)), if_neg hbi]
    by_cases hbj : IsBr p (T j)
    · rw [if_pos (kj.2 hbj), if_pos hbj]
    · rw [if_neg (fun h => hbj (kj.1 h)), if_neg hbj]
      have hic : i ≠ c := fun e => hbi (e ▸ hT.br_cut)
      have hjc : j ≠ c := fun e => hbj (e ▸ hT.br_cut)
      have hid : i ≠ d := fun e => hbi (by rw [e, hTd]; exact hbr)
      have hjd : j ≠ d := fun e => hbj (by rw [e, hTd]; exact hbr)
      by_cases hlx : (T j).1 < (T i).1
      · rw [if_pos ((recut_lex hT hdc hTd hbr hic hid hjc hjd hij).2 hlx), if_pos hlx]
      · rw [if_neg (fun h => hlx ((recut_lex hT hdc hTd hbr hic hid hjc hjd hij).1 h)), if_neg hlx]

end Recut3

end QuiverMutation.TLP.Annulus

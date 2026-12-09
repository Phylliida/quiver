import QuiverMutation.FPSTDec.LissEvents
import QuiverMutation.FPSTDec.DivideE

/-!
# The quiver of the Lissajous divide is a grid

Notes: `docs/formalization-survey/fpdec/BLUEPRINT.md` §2.3.

The vertices of `Q(liss a b c)` correspond to the squares `(j, l)` of a `(a-1) × (b-1)` grid (`j ∈ [0, a-2]`
column, `l ∈ [1, b-1]` level): the node in column `J = j + 1` at level `l` if `j + l + c` is odd, the region at
level `l` between columns `j` and `j + 2` (ending at the event in column `J = j + 2`) if it is even
(`gridEquiv`). In these coordinates (`quiver_grid`):
* node `(j, l)` and region `(j', l')` are joined iff `l' = l, |j - j'| = 1` or `j' = j, |l - l'| = 1`
  (node `→ ⊕`, `⊖ →` node);
* regions `(j, l)`, `(j', l + 1)` are joined iff `|j - j'| = 1` (`⊕ → ⊖`);
* nothing else.
-/

namespace QuiverMutation.FPSTDec

open FPSTConj FPST Matrix Tang

set_option linter.unusedSectionVars false

variable {a b c : ℕ}

section events

variable (ha : 1 ≤ a)
include ha

lemma pos_inj {x y : ℕ} (hx : x < (liss a b c).N) (hy : y < (liss a b c).N) (hc : col a b c x = col a b c y)
    (hl : ((liss a b c).ev x).lvl = ((liss a b c).ev y).lvl) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases lex_of_lt ha hy h with h' | h' <;> omega
  · exact h
  · rcases lex_of_lt ha hx h with h' | h' <;> omega

lemma lt_iff_lex {x y : ℕ} (hx : x < (liss a b c).N) (hy : y < (liss a b c).N) :
    x < y ↔ col a b c x < col a b c y ∨
      (col a b c x = col a b c y ∧ ((liss a b c).ev x).lvl < ((liss a b c).ev y).lvl) := by
  constructor
  · exact lex_of_lt ha hy
  · intro h
    rcases lt_trichotomy x y with h' | h' | h'
    · exact h'
    · subst h'; omega
    · rcases lex_of_lt ha hx h' with h'' | h'' <;> omega

lemma hasPrev_iff {x : ℕ} (hx : x < (liss a b c).N) : HasPrev (liss a b c).ev x ↔ 2 ≤ col a b c x := by
  have hb := lvl_bounds ha hx
  constructor
  · rintro ⟨p, hp, hl⟩
    have hpN : p < (liss a b c).N := lt_trans hp hx
    have hb' := lvl_bounds ha hpN
    rcases (lt_iff_lex ha hpN hx).mp hp with h | h
    · omega
    · omega
  · intro h2
    obtain ⟨p, hpN, hpc, hpl⟩ := exists_pos (b := b) (c := c) ha (J := col a b c x - 2) (l := ((liss a b c).ev x).lvl)
      (by have := col_le a b c x; omega) hb.1 hb.2.1 (by omega)
    exact hasPrev_of ((lt_iff_lex ha hpN hx).mpr (Or.inl (by omega))) hpl

lemma prv_coords {x : ℕ} (hx : x < (liss a b c).N) (h2 : 2 ≤ col a b c x) :
    prv (liss a b c).ev x < (liss a b c).N ∧ col a b c (prv (liss a b c).ev x) = col a b c x - 2 ∧
      ((liss a b c).ev (prv (liss a b c).ev x)).lvl = ((liss a b c).ev x).lvl := by
  have hb := lvl_bounds ha hx
  obtain ⟨p, hpN, hpc, hpl⟩ := exists_pos (b := b) (c := c) ha (J := col a b c x - 2) (l := ((liss a b c).ev x).lvl)
    (by have := col_le a b c x; omega) hb.1 hb.2.1 (by omega)
  have hpx : p < x := (lt_iff_lex ha hpN hx).mpr (Or.inl (by omega))
  have : prv (liss a b c).ev x = p := by
    refine prv_eq_of hpx hpl (fun q hq hqx hql => ?_)
    have hqN : q < (liss a b c).N := lt_trans hqx hx
    have hb' := lvl_bounds ha hqN
    rcases (lt_iff_lex ha hpN hqN).mp hq with h | h <;> rcases (lt_iff_lex ha hqN hx).mp hqx with h' | h' <;>
      omega
  rw [this]; exact ⟨hpN, hpc, hpl⟩

end events

/-! ### Grid coordinates -/

/-- Column index of a vertex: `col - 1` for a node, `col - 2` for a region. -/
def gx (v : (liss a b c).V) : ℕ := if v.1.1 then col a b c v.1.2 - 1 else col a b c v.1.2 - 2

/-- Level of a vertex. -/
def gl (v : (liss a b c).V) : ℕ := ((liss a b c).ev v.1.2).lvl

lemma vert_node {v : (liss a b c).V} (ha : 1 ≤ a) (h : v.1.1 = true) :
    1 ≤ col a b c v.1.2 ∧ col a b c v.1.2 + 1 ≤ a := by
  have hv := v.2; unfold IsVert at hv; rw [if_pos h] at hv
  exact (node_iff ha v.1.2.2).mp hv

lemma vert_reg {v : (liss a b c).V} (ha : 1 ≤ a) (h : v.1.1 = false) : 2 ≤ col a b c v.1.2 := by
  have hv := v.2; unfold IsVert at hv; rw [if_neg (by simp [h])] at hv
  exact (hasPrev_iff ha v.1.2.2).mp hv

lemma gx_lt (ha : 1 ≤ a) (v : (liss a b c).V) : gx v < a - 1 := by
  unfold gx
  have := col_le a b c v.1.2
  cases h : v.1.1
  · have := vert_reg ha h; simp; omega
  · have := vert_node ha h; simp; omega

lemma gl_bounds (ha : 1 ≤ a) (v : (liss a b c).V) :
    1 ≤ gl v ∧ gl v + 1 ≤ b ∧ gl v % 2 = (c + col a b c v.1.2) % 2 := lvl_bounds ha v.1.2.2

/-- The type of a vertex is determined by the parity of `gx + gl + c`. -/
lemma node_iff_parity (ha : 1 ≤ a) (v : (liss a b c).V) : v.1.1 = true ↔ (gx v + gl v + c) % 2 = 1 := by
  have hb := gl_bounds ha v
  unfold gx
  cases h : v.1.1
  · have := vert_reg ha h; simp; omega
  · have := vert_node ha h; simp; omega

/-- The grid map `Q(liss a b c)₀ → Fin (a-1) × Fin (b-1)`. -/
def gmap (ha : 1 ≤ a) (v : (liss a b c).V) : Fin (a - 1) × Fin (b - 1) :=
  (⟨gx v, gx_lt ha v⟩, ⟨gl v - 1, by have := gl_bounds ha v; omega⟩)

lemma gmap_injective (ha : 1 ≤ a) : Function.Injective (gmap (b := b) (c := c) ha) := by
  intro v w h
  simp only [gmap, Prod.mk.injEq, Fin.mk.injEq] at h
  have hv := gl_bounds ha v; have hw := gl_bounds ha w
  have hl : gl v = gl w := by omega
  have ht : v.1.1 = w.1.1 := by
    have h1 := node_iff_parity ha v; have h2 := node_iff_parity ha w
    rw [h.1, hl] at h1
    cases hv' : v.1.1 <;> cases hw' : w.1.1 <;> simp_all
  have hc : col a b c v.1.2 = col a b c w.1.2 := by
    have e1 := h.1; unfold gx at e1; rw [ht] at e1
    cases hw' : w.1.1
    · have := vert_reg ha hw'; have := vert_reg ha (ht.trans hw'); simp [hw'] at e1; omega
    · have := vert_node ha hw'; have := vert_node ha (ht.trans hw'); simp [hw'] at e1; omega
  have hpos := pos_inj ha v.1.2.2 w.1.2.2 hc hl
  apply Subtype.ext; apply Prod.ext ht; exact Fin.ext hpos

lemma gmap_surjective (ha : 1 ≤ a) : Function.Surjective (gmap (b := b) (c := c) ha) := by
  rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩
  by_cases hp : (j + (i + 1) + c) % 2 = 1
  · obtain ⟨x, hxN, hxc, hxl⟩ := exists_pos (b := b) (c := c) ha (J := j + 1) (l := i + 1) (by omega) (by omega)
      (by omega) (by omega)
    have hvert : IsVert (liss a b c).ev (liss a b c).N (true, ⟨x, hxN⟩) := by
      unfold IsVert; simp only [if_true]; exact (node_iff ha hxN).mpr (by omega)
    refine ⟨⟨(true, ⟨x, hxN⟩), hvert⟩, ?_⟩
    simp only [gmap, gx, gl, if_true, hxc, hxl]; simp
  · obtain ⟨x, hxN, hxc, hxl⟩ := exists_pos (b := b) (c := c) ha (J := j + 2) (l := i + 1) (by omega) (by omega)
      (by omega) (by omega)
    have hvert : IsVert (liss a b c).ev (liss a b c).N (false, ⟨x, hxN⟩) := by
      unfold IsVert; simp only [Bool.false_eq_true, if_false]; exact (hasPrev_iff ha hxN).mpr (by omega)
    refine ⟨⟨(false, ⟨x, hxN⟩), hvert⟩, ?_⟩
    simp only [gmap, gx, gl, Bool.false_eq_true, if_false, hxc, hxl]; simp

/-- **The grid equivalence** `Q(liss a b c)₀ ≃ Fin (a-1) × Fin (b-1)`. -/
noncomputable def gridEquiv (ha : 1 ≤ a) : (liss a b c).V ≃ Fin (a - 1) × Fin (b - 1) :=
  Equiv.ofBijective (gmap ha) ⟨gmap_injective ha, gmap_surjective ha⟩

lemma gridEquiv_apply (ha : 1 ≤ a) (v : (liss a b c).V) : gridEquiv ha v = gmap ha v := rfl

end QuiverMutation.FPSTDec

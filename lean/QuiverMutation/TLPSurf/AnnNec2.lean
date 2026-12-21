import QuiverMutation.TLPSurf.AnnNec1

/-!
# Necessity: bridges against the cut (TLPSURF4, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Necessary bounds between families": for the
cut `c` (a bridge) and another label `f`, after inserting suitable chords (keeping `c` and `f`) the
faces at the two copies of the cut give
* `nec_cut_bridge`: `|H c - H f| ≤ 1` for a bridge `f` (common neighbour `(u, p+q+1)`);
* `nec_cut_out`: `H f ≤ H c ≤ H f + 1` for an outer peripheral `f`;
* `nec_cut_in`: `H f ≤ H c ≤ H f + 1` for an inner peripheral `f`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon QuiverMutation.COQ
open scoped Classical

variable {m p q : ℕ}

namespace ASt

/-- **A comparison through an insertion** keeping the cut and the labels `e`, `f`. -/
theorem nec_ins (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o)
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) {e f : Fin (m + 1)}
    (L : List (ℕ × ℕ)) (hL : ∀ z ∈ L, z.1 < z.2 ∧ z.2 < p + q + 2)
    (hLL : ∀ z ∈ L, ∀ w ∈ L, ¬ Cross z w)
    (hK : ∀ i, (i = e ∨ i = f) → i ≠ x.c → ∀ z ∈ L, ¬ Cross z (x.T i)) {c₀ : ℤ}
    (Hyp : ∀ y : ASt p q m, y.c = x.c → y.T e = x.T e → y.T f = x.T f →
      (∀ z ∈ L, AE p q y.c y.T z) → ∀ H' : Fin (m + 1) → ℤ,
      (∀ i j, 0 < y.B i j → 0 ≤ y.D H' i j ∧ y.D H' i j ≤ 1) →
      (∀ a b c', 0 < y.B a b → 0 < y.B b c' → ¬ (y.D H' a b = 1 ∧ y.D H' b c' = 1)) →
      H' e - H' f ≤ c₀) :
    H e - H f ≤ c₀ := by
  obtain ⟨ks, hks, hc, hE, hkeep⟩ := x.exists_insert L hL hLL (fun i => i = e ∨ i = f) hK
  refine x.nec_le htlp hd ks (fun h => (hks e h).1 (Or.inl rfl))
    (fun h => (hks f h).1 (Or.inr rfl)) (fun H' h1 h2 => ?_)
  exact Hyp _ hc (hkeep e (Or.inl rfl)) (hkeep f (Or.inr rfl)) (by rw [hc]; exact hE) H' h1 h2

/-- Degrees on an arrow between carrying chords. -/
lemma deg_face (y : ASt p q m) {H' : Fin (m + 1) → ℤ}
    (hdeg : ∀ i j, 0 < y.B i j → 0 ≤ y.D H' i j ∧ y.D H' i j ≤ 1) {i j : Fin (m + 1)}
    {u w : ℕ × ℕ} (hu : Sits p y.c y.T i u) (hw : Sits p y.c y.T j w) (h : 0 < y.B i j) :
    0 ≤ gC p u w + H' j - H' i ∧ gC p u w + H' j - H' i ≤ 1 := by
  have := hdeg i j h; unfold D at this; rw [y.h.gP_eq_gC hu hw] at this; exact this

/-- **Two bridges**: the cut and another bridge have heights within one. -/
theorem nec_cut_bridge (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o)
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) {f : Fin (m + 1)} (hf : f ≠ x.c)
    (hb : IsBr p (x.T f)) : H x.c - H f ≤ 1 ∧ H f - H x.c ≤ 1 := by
  have hp := x.h.hp; have hq := x.h.hq
  have hl := x.h.lt hf
  rcases hTf : x.T f with ⟨u, v⟩
  rw [hTf] at hl hb; unfold IsBr at hb; simp only at hl hb
  by_cases hv : v = p + q + 1
  · -- `f = (u, N-1)`: the face `(0, u, N-1)` joins the cut and `f`
    have key : ∀ y : ASt p q m, y.c = x.c → y.T x.c = x.T x.c → y.T f = x.T f →
        (∀ z ∈ [((0 : ℕ), u)], AE p q y.c y.T z) → ∀ H' : Fin (m + 1) → ℤ,
        (∀ i j, 0 < y.B i j → 0 ≤ y.D H' i j ∧ y.D H' i j ≤ 1) →
        0 ≤ H' f - H' x.c ∧ H' f - H' x.c ≤ 1 := by
      intro y hc _ hyf hE H' hdeg
      have hfy : Sits p y.c y.T f (u, p + q + 1) := Or.inl (by rw [hyf, hTf, hv])
      have hcy : Sits p y.c y.T y.c (0, p + q + 1) := y.h.sits_cut
      have harr := y.h.face_ae_be (a := 0) (b := u) (e := p + q + 1) (by omega)
        (hE _ List.mem_cons_self) hcy hfy
      have := y.deg_face hdeg hcy hfy harr
      rw [hc] at this
      unfold gC IsBr at this; simp only at this; split_ifs at this <;> omega
    have hLL1 : ∀ z ∈ [((0 : ℕ), u)], ∀ w ∈ [((0 : ℕ), u)], ¬ Cross z w := by
      intro z hz w hw; simp only [List.mem_singleton] at hz hw; subst hz; subst hw
      exact not_cross_self _
    have hL1 : ∀ z ∈ [((0 : ℕ), u)], z.1 < z.2 ∧ z.2 < p + q + 2 := by
      intro z hz; simp only [List.mem_singleton] at hz; subst hz; simp only; omega
    have hK1 : ∀ i, (i = x.c ∨ i = f) → i ≠ x.c → ∀ z ∈ [((0 : ℕ), u)], ¬ Cross z (x.T i) := by
      intro i hi hic z hz
      rcases hi with h | h
      · exact absurd h hic
      · subst h; simp only [List.mem_singleton] at hz; subst hz; rw [hTf]; unfold Cross; omega
    constructor
    · exact x.nec_ins htlp hd [((0 : ℕ), u)] hL1 hLL1 hK1 (fun y hc hce hcf hE H' h1 _ => by
        have := key y hc hce hcf hE H' h1; omega)
    · exact x.nec_ins htlp hd [((0 : ℕ), u)] (e := f) (f := x.c) hL1 hLL1
        (fun i hi hic => hK1 i hi.symm hic) (fun y hc hce hcf hE H' h1 _ => by
        have := key y hc hcf hce hE H' h1; omega)
  by_cases hu : u = 0
  · -- `f = (0, v)`: the face `(0, v, N-1)`
    subst hu
    have hL1 : ∀ z ∈ [(v, p + q + 1)], z.1 < z.2 ∧ z.2 < p + q + 2 := by
      intro z hz; simp only [List.mem_singleton] at hz; subst hz; simp only; omega
    have hLL1 : ∀ z ∈ [(v, p + q + 1)], ∀ w ∈ [(v, p + q + 1)], ¬ Cross z w := by
      intro z hz w hw; simp only [List.mem_singleton] at hz hw; subst hz; subst hw
      exact not_cross_self _
    have hK1 : ∀ i, (i = x.c ∨ i = f) → i ≠ x.c → ∀ z ∈ [(v, p + q + 1)], ¬ Cross z (x.T i) := by
      intro i hi hic z hz
      rcases hi with h | h
      · exact absurd h hic
      · subst h; simp only [List.mem_singleton] at hz; subst hz; rw [hTf]; unfold Cross; omega
    have key : ∀ y : ASt p q m, y.c = x.c → y.T x.c = x.T x.c → y.T f = x.T f →
        (∀ z ∈ [(v, p + q + 1)], AE p q y.c y.T z) → ∀ H' : Fin (m + 1) → ℤ,
        (∀ i j, 0 < y.B i j → 0 ≤ y.D H' i j ∧ y.D H' i j ≤ 1) →
        0 ≤ H' x.c - H' f ∧ H' x.c - H' f ≤ 1 := by
      intro y hc _ hyf hE H' hdeg
      have hfy : Sits p y.c y.T f (0, v) := Or.inl (by rw [hyf, hTf])
      have hcy : Sits p y.c y.T y.c (0, p + q + 1) := y.h.sits_cut
      have harr := y.h.face_ab_ae (a := 0) (b := v) (e := p + q + 1) (by omega)
        (hE _ List.mem_cons_self) hfy hcy
      have := y.deg_face hdeg hfy hcy harr
      rw [hc] at this
      unfold gC IsBr at this; simp only at this; split_ifs at this <;> omega
    constructor
    · exact x.nec_ins htlp hd [(v, p + q + 1)] hL1 hLL1 hK1 (fun y hc hce hcf hE H' h1 _ => by
        have := key y hc hce hcf hE H' h1; omega)
    · exact x.nec_ins htlp hd [(v, p + q + 1)] (e := f) (f := x.c) hL1 hLL1
        (fun i hi hic => hK1 i hi.symm hic) (fun y hc hce hcf hE H' h1 _ => by
        have := key y hc hcf hce hE H' h1; omega)
  -- general position: common neighbour `w = (u, N-1)` of both
  -- the chords to insert, depending on the position of `f`
  set L : List (ℕ × ℕ) := [(0, u), (u, p + q + 1), (v, p + q + 1)] with hLdef
  have hL : ∀ z ∈ L, z.1 < z.2 ∧ z.2 < p + q + 2 := by
    intro z hz; simp only [hLdef, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> simp only <;> omega
  have hLL : ∀ z ∈ L, ∀ w ∈ L, ¬ Cross z w := by
    intro z hz w hw
    simp only [hLdef, List.mem_cons, List.not_mem_nil, or_false] at hz hw
    rcases hz with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> unfold Cross <;>
      simp only <;> omega
  have hK : ∀ i, (i = x.c ∨ i = f) → i ≠ x.c → ∀ z ∈ L, ¬ Cross z (x.T i) := by
    intro i hi hic z hz
    rcases hi with h | h
    · exact absurd h hic
    · subst h
      simp only [hLdef, List.mem_cons, List.not_mem_nil, or_false] at hz
      rw [hTf]; rcases hz with rfl | rfl | rfl <;> unfold Cross <;> simp only <;> omega
  have key : ∀ y : ASt p q m, y.c = x.c → y.T x.c = x.T x.c → y.T f = x.T f →
      (∀ z ∈ L, AE p q y.c y.T z) → ∀ H' : Fin (m + 1) → ℤ,
      (∀ i j, 0 < y.B i j → 0 ≤ y.D H' i j ∧ y.D H' i j ≤ 1) →
      H' x.c - H' f ≤ 1 ∧ H' f - H' x.c ≤ 1 := by
    intro y hc _ hyf hE H' hdeg
    have e0 := hE (0, u) (by simp [hLdef])
    have e1 := hE (u, p + q + 1) (by simp [hLdef])
    have e2 := hE (v, p + q + 1) (by simp [hLdef])
    have hfy : Sits p y.c y.T f (u, v) := Or.inl (by rw [hyf, hTf])
    have hcy : Sits p y.c y.T y.c (0, p + q + 1) := y.h.sits_cut
    obtain ⟨w, hwy⟩ := y.h.sits_of_edge e1 (Or.inl (by simp only; omega))
    have a1 := y.h.face_ae_be (a := 0) (b := u) (e := p + q + 1) (by omega) e0 hcy hwy
    have a2 := y.h.face_ab_ae (a := u) (b := v) (e := p + q + 1) (by omega) e2 hfy hwy
    have d1 := y.deg_face hdeg hcy hwy a1
    have d2 := y.deg_face hdeg hfy hwy a2
    rw [hc] at d1
    unfold gC IsBr at d1 d2; simp only at d1 d2; split_ifs at d1 d2 <;> omega
  constructor
  · exact x.nec_ins htlp hd L hL hLL hK (fun y hc hce hcf hE H' h1 _ =>
      (key y hc hce hcf hE H' h1).1)
  · exact x.nec_ins htlp hd L (e := f) (f := x.c) hL hLL (fun i hi hic => hK i hi.symm hic)
      (fun y hc hce hcf hE H' h1 _ => (key y hc hcf hce hE H' h1).2)

end ASt

end QuiverMutation.TLP.Annulus

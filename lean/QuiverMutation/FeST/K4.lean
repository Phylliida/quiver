import QuiverMutation.FeST.NT

/-!
# Closed sets and the complete quiver on four vertices (SURF5b)

* `MND.closed`: a proper nonempty vertex set without outgoing arrows contradicts connectivity;
* `FibSys.share_one`: two vertices joined by a simple arrow lie in exactly one common triangle;
* `FibSys.no_K4`: four pairwise joined vertices (simple arrows) do not occur in a fibre system;
* `MND.no_K4`: hence no four pairwise joined vertices with simple arrows in `S` (minimality).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V] [Fintype V]

namespace FibSys

variable (Φ : FibSys V)

lemma contrib_abs_le (s : Φ.J) (a b : V) : Φ.contrib s a b = 0 ∨ Φ.contrib s a b = 1 ∨ Φ.contrib s a b = -1 := by
  by_cases ha : ∃ i, a ∈ Φ.F s i
  · by_cases hb : ∃ k, b ∈ Φ.F s k
    · obtain ⟨i, hi⟩ := ha; obtain ⟨k, hk⟩ := hb
      rw [Φ.contrib_eval hi hk]; split_ifs <;> simp
    · push Not at hb; left; exact Φ.contrib_of_not_mem' hb a
  · push Not at ha; left; exact Φ.contrib_of_not_mem ha b

/-- Two vertices joined by a simple arrow share exactly one triangle. -/
lemma share_one {u w : V} (huw : Φ.mat u w = 1 ∨ Φ.mat u w = -1) {j j' : Φ.J} (hj : Φ.At u j)
    (hj' : Φ.At u j') (hwj : Φ.At w j) (hwj' : Φ.At w j') : j = j' := by
  by_contra hne
  have only : ∀ r, r ≠ j → r ≠ j' → ∀ l, u ∉ Φ.F r l := by
    intro r h1 h2 l hl
    rcases Φ.at_two hj hj' ⟨l, hl⟩ with e | e | e
    · exact hne e
    · exact h1 e.symm
    · exact h2 e.symm
  have hsum := Φ.mat_eq_two hne only w
  -- each contribution is `±1`: same fibre would make `u` a dead end of `j`
  have nz : ∀ r, Φ.At u r → Φ.At w r → (r = j ∨ r = j') →
      Φ.contrib r u w ≠ 0 := by
    intro r hur hwr hr
    obtain ⟨i, hi⟩ := hur; obtain ⟨k, hk⟩ := hwr
    by_cases hik : i = k
    · subst hik
      exfalso
      have huw' : u ≠ w := by rintro rfl; have := Φ.mat_skew' u u; rcases huw with h | h <;> omega
      have hs := Φ.same_of_pair hi hk huw'
      -- `u` lies in a fibre of size 2, hence only in `r`
      have hcard : (Φ.F r i).card ≠ 1 := by
        intro h1; obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
        rw [hx, Finset.mem_singleton] at hi hk; exact huw' (hi.trans hk.symm)
      rcases hr with rfl | rfl
      · obtain ⟨l, hl⟩ := hj'; exact hcard (Φ.single r j' i l u (fun e => hne e) hi hl)
      · obtain ⟨l, hl⟩ := hj; exact hcard (Φ.single r j i l u (fun e => hne e.symm) hi hl)
    · exact Φ.contrib_ne_zero hi hk hik
  have n1 := nz j hj hwj (Or.inl rfl)
  have n2 := nz j' hj' hwj' (Or.inr rfl)
  rcases Φ.contrib_abs_le j u w with h1 | h1 | h1 <;> rcases Φ.contrib_abs_le j' u w with h2 | h2 | h2 <;>
    rcases huw with h | h <;> simp_all <;> omega

/-- Two adjacent vertices are not in one fibre. -/
lemma not_same_of_adj {x x' : V} (hxx : x ≠ x') (hadj : Φ.mat x x' ≠ 0) {t : Φ.J} {i : Fin 3}
    (hx : x ∈ Φ.F t i) (hx' : x' ∈ Φ.F t i) : False := by
  apply hadj
  rw [Φ.mat_eq_of_same (Φ.same_of_pair hx hx' hxx) x']
  have := Φ.mat_skew' x' x'; omega

/-- **No K₄** with simple arrows in a fibre system. -/
theorem no_K4 {v w c d : V} (hvw : v ≠ w) (hvc : v ≠ c) (hvd : v ≠ d) (hwc : w ≠ c) (hwd : w ≠ d) (hcd : c ≠ d)
    (s1 : ∀ x y, (x = v ∨ x = w ∨ x = c ∨ x = d) → (y = v ∨ y = w ∨ y = c ∨ y = d) → x ≠ y →
      (Φ.mat x y = 1 ∨ Φ.mat x y = -1)) : False := by
  have ne0 : ∀ x y, (x = v ∨ x = w ∨ x = c ∨ x = d) → (y = v ∨ y = w ∨ y = c ∨ y = d) → x ≠ y →
      Φ.mat x y ≠ 0 := fun x y hx hy hxy => by rcases s1 x y hx hy hxy with h | h <;> rw [h] <;> decide
  -- a triangle containing `v` and two of `w, c, d`; by symmetry we treat the generic case
  have core : ∀ (p q r : V), (p = w ∨ p = c ∨ p = d) → (q = w ∨ q = c ∨ q = d) → (r = w ∨ r = c ∨ r = d) →
      p ≠ q → p ≠ r → q ≠ r → ∀ t, Φ.At v t → Φ.At p t → Φ.At q t → False := by
    intro p q r hp hq hr hpq hpr hqr t hvt hpt hqt
    have hvp : v ≠ p := by rcases hp with rfl | rfl | rfl <;> assumption
    have hvq : v ≠ q := by rcases hq with rfl | rfl | rfl <;> assumption
    have hvr : v ≠ r := by rcases hr with rfl | rfl | rfl <;> assumption
    have V4 : ∀ x, (x = v ∨ x = p ∨ x = q ∨ x = r) → (x = v ∨ x = w ∨ x = c ∨ x = d) := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr hp
      · exact Or.inr hq
      · exact Or.inr hr
    have adj : ∀ x y, (x = v ∨ x = p ∨ x = q ∨ x = r) → (y = v ∨ y = p ∨ y = q ∨ y = r) → x ≠ y →
        Φ.mat x y = 1 ∨ Φ.mat x y = -1 := fun x y hx hy hxy => s1 x y (V4 x hx) (V4 y hy) hxy
    have adj0 : ∀ x y, (x = v ∨ x = p ∨ x = q ∨ x = r) → (y = v ∨ y = p ∨ y = q ∨ y = r) → x ≠ y →
        Φ.mat x y ≠ 0 := fun x y hx hy hxy => ne0 x y (V4 x hx) (V4 y hy) hxy
    -- `r` is not in `t` (else two of `v, p, q, r` share a fibre)
    have hrt : ¬ Φ.At r t := by
      intro hrt
      obtain ⟨iv, mv⟩ := hvt; obtain ⟨ip, mp⟩ := hpt; obtain ⟨iq, mq⟩ := hqt; obtain ⟨ir, mr⟩ := hrt
      have pig : iv = ip ∨ iv = iq ∨ iv = ir ∨ ip = iq ∨ ip = ir ∨ iq = ir := by
        have key : ∀ a b c d : Fin 3, a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by decide
        exact key iv ip iq ir
      rcases pig with e | e | e | e | e | e <;> subst e
      · exact Φ.not_same_of_adj hvp (adj0 v p (Or.inl rfl) (Or.inr (Or.inl rfl)) hvp) mv mp
      · exact Φ.not_same_of_adj hvq (adj0 v q (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hvq) mv mq
      · exact Φ.not_same_of_adj hvr (adj0 v r (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) hvr) mv mr
      · exact Φ.not_same_of_adj hpq (adj0 p q (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) hpq) mp mq
      · exact Φ.not_same_of_adj hpr (adj0 p r (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hpr) mp mr
      · exact Φ.not_same_of_adj hqr (adj0 q r (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hqr)
          mq mr
    obtain ⟨jr, hvjr, hrjr⟩ := Φ.exists_at_of_ne (adj0 v r (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) hvr)
    obtain ⟨jp, hpjp, hrjp⟩ := Φ.exists_at_of_ne (adj0 p r (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr rfl))) hpr)
    obtain ⟨jq, hqjq, hrjq⟩ := Φ.exists_at_of_ne
      (adj0 q r (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) hqr)
    have hjr : jr ≠ t := fun e => hrt (e ▸ hrjr)
    have hjp : jp ≠ t := fun e => hrt (e ▸ hrjp)
    rcases Φ.at_two hrjr hrjp hrjq with e | e | e
    · subst e
      exact hjr (Φ.share_one (adj v p (Or.inl rfl) (Or.inr (Or.inl rfl)) hvp) hvjr hvt hpjp hpt)
    · subst e
      exact hjr (Φ.share_one (adj v q (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hvq) hvjr hvt hqjq hqt)
    · subst e
      exact hjp (Φ.share_one (adj p q (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl))) hpq) hpjp hpt hqjq hqt)
  obtain ⟨jw, h1, h2⟩ := Φ.exists_at_of_ne (ne0 v w (Or.inl rfl) (Or.inr (Or.inl rfl)) hvw)
  obtain ⟨jc, h3, h4⟩ := Φ.exists_at_of_ne (ne0 v c (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hvc)
  obtain ⟨jd, h5, h6⟩ := Φ.exists_at_of_ne (ne0 v d (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) hvd)
  rcases Φ.at_two h1 h3 h5 with e | e | e
  · subst e; exact core w c d (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hwc hwd hcd jw h1 h2 h4
  · subst e; exact core w d c (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hwd hwc (Ne.symm hcd) jw h1 h2 h6
  · subst e; exact core c d w (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) hcd (Ne.symm hwc) (Ne.symm hwd)
      jc h3 h4 h6

end FibSys

namespace MND

variable {S : Matrix V V ℤ} (h : MND S)
include h

/-- A closed proper nonempty vertex set contradicts connectivity. -/
lemma closed (P : V → Prop) {a x : V} (ha : P a) (hx : ¬ P x) (hcl : ∀ y z, P y → ¬ P z → S y z = 0) :
    False := by
  have hp := h.conn a x
  induction hp with
  | refl => exact hx ha
  | @tail y z _ hyz ih =>
    by_cases hy : P y
    · exact hyz (hcl y z hy hx)
    · exact ih hy

/-- **No K₄** with simple arrows in a minimal non-decomposable quiver with ≥ 8 vertices. -/
theorem no_K4 {v w c d : V} (hvw : v ≠ w) (hvc : v ≠ c) (hvd : v ≠ d) (hwc : w ≠ c) (hwd : w ≠ d) (hcd : c ≠ d)
    (s1 : ∀ x y, (x = v ∨ x = w ∨ x = c ∨ x = d) → (y = v ∨ y = w ∨ y = c ∨ y = d) → x ≠ y →
      (S x y = 1 ∨ S x y = -1)) : False := by
  have hP : ({v, w, c, d} : Finset V).card + 3 ≤ Fintype.card V := by
    have := Finset.card_le_four (a := v) (b := w) (c := c) (d := d); have := h.card8; omega
  obtain ⟨x, -, -, -, -, -, hx, -, -⟩ := exists_three_outside _ hP
  obtain ⟨Θ, hΘ, -⟩ := h.fib_set (· ∈ ({v, w, c, d} : Finset V)) hx
  have memP : ∀ x, (x = v ∨ x = w ∨ x = c ∨ x = d) → x ∈ ({v, w, c, d} : Finset V) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton]; exact hx
  exact Θ.no_K4 hvw hvc hvd hwc hwd hcd (fun x y hx hy hxy => by
    rw [hΘ x y (memP x hx) (memP y hy)]; exact s1 x y hx hy hxy)

end MND

end QuiverMutation.FeST

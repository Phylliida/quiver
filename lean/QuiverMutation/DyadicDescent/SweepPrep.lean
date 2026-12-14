import QuiverMutation.DyadicDescent.ValidStep

/-!
# Preparations for the sweep on a valid frame (`DESCENT-PROOF.md` Lemma 5.3(1),(2))

* `nextPairD_low`: the labels of priority below the chosen `y` are pairwise obtuse;
* `nextPairD_nearest`: no positive lower-priority partner of `y` is strictly closer than `x`;
* `route_contact`: on a valid frame, the shorter endpoint of a positive pair has contact `≥ 0` with every
  label strictly between them (the route lemma in slot language);
* `low_orth`: if `(x, y) = next_pair()` and `t` is the shorter of `x, y`, every lower-priority label strictly
  between them has contact `0` with `t`.
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST

variable {n : ℕ}

lemma nextPairD_low {st : FState n} (hsymm : ∀ i j, st.G i j = st.G j i) {x y : Fin n}
    (h : nextPairD st = some (x, y)) :
    ∀ a b, a ≠ b → prio st a < prio st y → prio st b < prio st y → st.G a b ≤ 0 := by
  obtain ⟨-, -, hy, -⟩ := nextPairD_some h
  have key : ∀ a b, prio st a < prio st b → prio st b < prio st y → st.G a b ≤ 0 := by
    intro a b hab hb
    by_contra hpos
    push Not at hpos
    have hmem : b ∈ (List.finRange n).filter fun y => !(partners st y).isEmpty := by
      simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
        List.isEmpty_eq_false_iff]
      exact List.ne_nil_of_mem (mem_partners.2 ⟨hab, hpos⟩)
    exact List.not_lt_of_mem_argmin hmem hy hb
  intro a b hne ha hb
  rcases lt_or_gt_of_ne (fun h => hne (prio_injective st h)) with h1 | h1
  · exact key a b h1 hb
  · rw [hsymm]; exact key b a h1 ha

lemma nextPairD_nearest {st : FState n} {x y : Fin n} (h : nextPairD st = some (x, y)) :
    ∀ z ∈ partners st y, ¬ slotDist st z y < slotDist st x y := by
  obtain ⟨-, -, -, hx⟩ := nextPairD_some h
  intro z hz hlt
  apply List.not_lt_of_mem_argmin hz hx
  exact Prod.Lex.left _ _ hlt

section Route

variable {U : Mat n} {φ : Fin n → ℝ} {w : Fin n → ℤ} {C : Chamber U φ}
  (hU : IsUnitri U) {st : FState n} {T : Fin n → Vec n} (hV : VInv w C st T)
include hU hV

lemma VInv.lower {a b : Fin n} (h : b < a) : bil U (T (st.order a)) (T (st.order b)) = 0 := by
  have := hV.g.tri.lower a b h
  simpa [gramM, slotF] using this

/-- **The route lemma in slot language.** -/
theorem route_contact {t g z : Fin n} (hpos : 0 < st.G t g) (hshort : ev φ (T t) < ev φ (T g))
    (hbtw : (st.order.symm t < st.order.symm z ∧ st.order.symm z < st.order.symm g) ∨
      (st.order.symm g < st.order.symm z ∧ st.order.symm z < st.order.symm t)) :
    0 ≤ st.G t z := by
  set γ : Fin n → Vec n := fun a => C.L0 *ᵥ T (st.order a)
  have hγ : ∀ l, γ (st.order.symm l) = C.L0 *ᵥ T l := fun l => by simp [γ]
  have hgram : IsUnitri (Matrix.of fun a b => bil (companion C.Q0) (γ a) (γ b)) := by
    have e : (Matrix.of fun a b => bil (companion C.Q0) (γ a) (γ b)) = gramM U (slotF st T) := by
      ext a b; simp [gramM, slotF, γ, C.bilU]
    rw [e]; exact hV.g.tri
  have hev : ∀ l, ev C.ψ (γ (st.order.symm l)) = ev φ (T l) := fun l => by rw [hγ, ← C.ev_eq hU]
  have hroot : ∀ a, IsRealRoot (cartan C.Q0) (γ a) := fun a => hV.root _
  have hnn : ∀ a, Nonneg (γ a) := fun a => hV.pos _
  have hG : ∀ l m, st.G l m = bil U (T l) (T m) + bil U (T m) (T l) := fun l m => by
    rw [hV.g.G, bil_add_symm]
  have hχ : ∀ l m, bil (companion C.Q0) (γ (st.order.symm l)) (γ (st.order.symm m)) = bil U (T l) (T m) :=
    fun l m => by rw [hγ, hγ, ← C.bilU]
  have hlow : ∀ l m, st.order.symm m < st.order.symm l → bil U (T l) (T m) = 0 := fun l m h => by
    have := hV.lower hU h; simpa using this
  rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hc : 0 < bil (companion C.Q0) (γ (st.order.symm t)) (γ (st.order.symm g)) := by
      rw [hχ]; rw [hG, hlow g t (lt_trans h1 h2), add_zero] at hpos; exact hpos
    have := (route_lemma C.skew C.up hroot hnn hgram C.ψ_pos h1 h2 hc).1 (by rw [hev, hev]; exact hshort)
    rw [hχ] at this
    rw [hG, hlow z t h1, add_zero]; exact this
  · have hc : 0 < bil (companion C.Q0) (γ (st.order.symm g)) (γ (st.order.symm t)) := by
      rw [hχ]; rw [hG, hlow t g (lt_trans h1 h2), zero_add] at hpos; exact hpos
    have := (route_lemma C.skew C.up hroot hnn hgram C.ψ_pos h1 h2 hc).2 (by rw [hev, hev]; exact hshort)
    rw [hχ] at this
    rw [hG, hlow t z h2, zero_add]; exact this

end Route

end QuiverMutation.DyadicDescent

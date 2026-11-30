import Mathlib

/-!
# One-letter HNN extensions: consequences of Britton's lemma

Milestone N5 (first half) of `docs/tang-undecidability/BLUEPRINT-N.md`, §2.8.

Mathlib's convention is `HNNExtension.t_mul_of : t * of a = of (φ a) * t`, i.e. `t a t⁻¹ = φ a`.

Main results:
* `t_comm_iff`: in `HNNExtension P A A (MulEquiv.refl A)`, `t` commutes with `of g` iff `g ∈ A`.
* `of_mem_closure_iff_of_good`: if `B ≤ P` is *good* for `φ : H ≃* K` (i.e. `h ∈ B ↔ φ h ∈ B` for
  `h ∈ H`), then `of x ∈ ⟨of B, t⟩ ↔ x ∈ B`.

Proof of the second result: every element of `⟨of B, t⟩` has a *B-normal form*
`bprod h l = of h * ∏ (t ^ uᵢ * of gᵢ)` with `h, gᵢ ∈ B` (left closure induction). If the list is not
reduced, a pinch `t ^ u * of g * t ^ (-u)` with `g ∈ toSubgroup u` is replaced by `of g'` with
`g' ∈ B` (goodness), which shortens the list by 2. A reduced normal form whose product lies in
`of.range` has empty list by Britton's lemma.
-/

namespace WordProblem

open HNNExtension

section TComm

variable {P : Type} [Group P]

/-- Theorem 8 step: in the HNN extension with `A = B` and `φ = id`, the stable letter `t` commutes
with `of g` iff `g ∈ A`. -/
theorem t_comm_iff (A : Subgroup P) (g : P) :
    (HNNExtension.t : HNNExtension P A A (MulEquiv.refl A)) * HNNExtension.of g =
      HNNExtension.of g * HNNExtension.t ↔ g ∈ A := by
  constructor
  · intro h
    by_contra hg
    let w : NormalWord.ReducedWord P A A :=
      ⟨g⁻¹, [(1, g), (-1, 1)], by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        intro hmem
        simp [HNNExtension.toSubgroup] at hmem
        exact absurd hmem hg⟩
    have hprod : NormalWord.ReducedWord.prod (MulEquiv.refl A) w = 1 := by
      simp only [NormalWord.ReducedWord.prod, w, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, Units.val_one, zpow_one, Units.val_neg, zpow_neg, map_one, mul_one, map_inv]
      rw [h]; group
    have := ReducedWord.toList_eq_nil_of_mem_of_range (MulEquiv.refl A) w
      (by rw [hprod]; exact one_mem _)
    simp [w] at this
  · intro hg
    have := t_mul_of (φ := MulEquiv.refl A) ⟨g, hg⟩
    simpa using this

end TComm

namespace HNNGood

variable {P : Type} [Group P] {H K : Subgroup P} (φ : H ≃* K)

/-- The product of a normal form `(h, [(u₁, g₁), …, (uₙ, gₙ)])`:
`of h * t ^ u₁ * of g₁ * ⋯ * t ^ uₙ * of gₙ`. This is `ReducedWord.prod`'s formula. -/
def bprod (h : P) (l : List (ℤˣ × P)) : HNNExtension P H K φ :=
  of h * (l.map fun p => t ^ (p.1 : ℤ) * of p.2).prod

/-- Every element of `⟨of B, t⟩` is the product of a normal form with all base components in `B`. -/
theorem exists_bprod (B : Subgroup P) {y : HNNExtension P H K φ}
    (hy : y ∈ Subgroup.closure (of '' (B : Set P) ∪ {t})) :
    ∃ (h : P) (l : List (ℤˣ × P)), h ∈ B ∧ (∀ p ∈ l, p.2 ∈ B) ∧ bprod φ h l = y := by
  induction hy using Subgroup.closure_induction_left with
  | one => exact ⟨1, [], one_mem _, by simp, by simp [bprod]⟩
  | mul_left x hx y _ ih =>
    obtain ⟨h, l, hh, hl, rfl⟩ := ih
    rcases hx with ⟨b, hb, rfl⟩ | hx
    · exact ⟨b * h, l, mul_mem hb hh, hl, by simp [bprod, mul_assoc]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨1, (1, h) :: l, one_mem _, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        exacts [hh, hl p hp]
      · simp [bprod, mul_assoc]
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨h, l, hh, hl, rfl⟩ := ih
    rcases hx with ⟨b, hb, rfl⟩ | hx
    · exact ⟨b⁻¹ * h, l, mul_mem (inv_mem hb) hh, hl, by simp [bprod, mul_assoc]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨1, (-1, h) :: l, one_mem _, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        exacts [hh, hl p hp]
      · simp [bprod, mul_assoc]

/-- The pinch: `t ^ u * of g * t ^ v` with `g ∈ toSubgroup H K u` and `u ≠ v` is `of g'` for some
`g' ∈ B`, when `B` is good and `g ∈ B`. -/
theorem pinch (B : Subgroup P) (hB : ∀ h : H, (h : P) ∈ B ↔ (φ h : P) ∈ B)
    (u v : ℤˣ) (g : P) (hg : g ∈ toSubgroup H K u) (huv : u ≠ v) (hgB : g ∈ B) :
    ∃ g' ∈ B, (t ^ (u : ℤ) * of g * t ^ (v : ℤ) : HNNExtension P H K φ) = of g' := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · have hv : v = -1 := (Int.units_eq_one_or v).resolve_left (Ne.symm huv)
    subst hv
    rw [toSubgroup_one] at hg
    refine ⟨φ ⟨g, hg⟩, (hB ⟨g, hg⟩).1 hgB, ?_⟩
    rw [equiv_eq_conj]
    simp
  · have hv : v = 1 := (Int.units_eq_one_or v).resolve_right (Ne.symm huv)
    subst hv
    rw [toSubgroup_neg_one] at hg
    refine ⟨φ.symm ⟨g, hg⟩, (hB (φ.symm ⟨g, hg⟩)).2 (by simpa using hgB), ?_⟩
    rw [equiv_symm_eq_conj]
    simp

/-- If a normal form with components in a good subgroup `B` has product `of x`, then `x ∈ B`.
Strong induction on the length of the list. -/
theorem mem_of_bprod_eq (B : Subgroup P) (hB : ∀ h : H, (h : P) ∈ B ↔ (φ h : P) ∈ B) (x : P) :
    ∀ (n : ℕ) (h : P) (l : List (ℤˣ × P)), l.length = n → h ∈ B → (∀ p ∈ l, p.2 ∈ B) →
      bprod φ h l = of x → x ∈ B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h l hn hh hl he
  by_cases hc : l.IsChain (fun a b => a.2 ∈ toSubgroup H K a.1 → a.1 = b.1)
  · -- reduced: Britton's lemma
    let w : NormalWord.ReducedWord P H K := ⟨h, l, hc⟩
    have hw : w.prod φ = of x := he
    have hnil : w.toList = [] :=
      ReducedWord.toList_eq_nil_of_mem_of_range φ w (by rw [hw]; exact ⟨x, rfl⟩)
    have hl0 : l = [] := hnil
    subst hl0
    have hhx : (of h : HNNExtension P H K φ) = of x := by simpa [bprod] using he
    rw [← of_injective φ hhx]
    exact hh
  · -- not reduced: pinch and recurse
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hc
    push Not at hc
    obtain ⟨p, q, l₁, l₂, rfl, hpq, hne⟩ := hc
    obtain ⟨g', hg'B, hg'⟩ := pinch φ B hB p.1 q.1 p.2 hpq hne (hl p (by simp))
    have hqB : q.2 ∈ B := hl q (by simp)
    rcases l₁.eq_nil_or_concat' with rfl | ⟨l₀, r, rfl⟩
    · -- absorb into the head
      refine ih l₂.length (by simp at hn; omega) (h * g' * q.2) l₂ rfl
        (mul_mem (mul_mem hh hg'B) hqB) (fun p' hp' => hl p' (by simp [hp'])) ?_
      rw [← he]
      simp only [bprod, List.nil_append, List.map_cons, List.prod_cons, map_mul]
      rw [← hg']
      simp only [mul_assoc]
    · -- absorb into the last pair of the prefix
      refine ih (l₀ ++ (r.1, r.2 * g' * q.2) :: l₂).length (by simp at hn ⊢; omega) h
        (l₀ ++ (r.1, r.2 * g' * q.2) :: l₂) rfl hh ?_ ?_
      · intro p' hp'
        simp only [List.mem_append, List.mem_cons] at hp'
        rcases hp' with hp' | rfl | hp'
        · exact hl p' (by simp [hp'])
        · exact mul_mem (mul_mem (hl r (by simp)) hg'B) hqB
        · exact hl p' (by simp [hp'])
      · rw [← he]
        simp only [bprod, List.append_assoc, List.singleton_append, List.map_append,
          List.map_cons, List.prod_append, List.prod_cons, map_mul]
        rw [← hg']
        simp only [mul_assoc]

end HNNGood

/-- **Good-subgroup lemma, one stable letter** (Simpson's Definition 2). If `B ≤ P` satisfies
`h ∈ B ↔ φ h ∈ B` for all `h ∈ H`, then `⟨of B, t⟩ ∩ of P = of B`. -/
theorem of_mem_closure_iff_of_good {P : Type} [Group P] {H K : Subgroup P} (φ : H ≃* K)
    (B : Subgroup P) (hB : ∀ h : H, (h : P) ∈ B ↔ (φ h : P) ∈ B) (x : P) :
    (HNNExtension.of x : HNNExtension P H K φ) ∈
      Subgroup.closure (HNNExtension.of '' (B : Set P) ∪ {HNNExtension.t}) ↔ x ∈ B := by
  constructor
  · intro hx
    obtain ⟨h, l, hh, hl, he⟩ := HNNGood.exists_bprod φ B hx
    exact HNNGood.mem_of_bprod_eq φ B hB x l.length h l rfl hh hl he
  · intro hx
    exact Subgroup.subset_closure (Or.inl ⟨x, hx, rfl⟩)

end WordProblem

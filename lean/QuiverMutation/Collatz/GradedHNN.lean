import QuiverMutation.WordProblem.HNN

/-!
# Graded good subgroups for one-letter HNN extensions (milestone D3, part 1)

`docs/collatz/DISTANCE-BLUEPRINT.md`, §2.4. A quantitative version of `WordProblem.HNNGood.mem_of_bprod_eq`
(Britton's lemma plus pinch removal), with a *cost* `C x ρ m` on the base group: radius `ρ` and `m` stable letters.
If the cost is monotone, multiplicative at fixed radius (`m` adds), and a pinch `t^{±1} g t^{∓1}` of a base element of
cost `(ρ, m)` costs `(ρ + m/2 + 1, 0)`, then a normal form `of h ∏ (t^{uᵢ} of gᵢ)` with costs `(ρ, mᵢ)` whose
product lies in the base has a value of cost `(ρ', m')` with `2ρ' + m' ≤ 2ρ + (m₀ + Σ mᵢ + #letters)`.

* `gprod`, `gcost`, `pinch_graded`, **`graded_of_gprod_eq`**.
-/

namespace Collatz

open HNNExtension WordProblem

namespace GradedHNN

variable {P : Type} [Group P] {H K : Subgroup P} (φ : H ≃* K)

/-- The product of a graded normal form (the costs are ignored). -/
def gprod (h : P) (l : List (ℤˣ × P × ℕ)) : HNNExtension P H K φ :=
  of h * (l.map fun p => t ^ (p.1 : ℤ) * of p.2.1).prod

/-- The total cost of a graded normal form: head cost, component costs, and one per stable letter. -/
def gcost (m₀ : ℕ) (l : List (ℤˣ × P × ℕ)) : ℕ := m₀ + (l.map fun p => p.2.2).sum + l.length

variable (C : P → ℕ → ℕ → Prop)

/-- The graded pinch. -/
theorem pinch_graded
    (hH : ∀ (g : P) (hg : g ∈ H) (ρ m : ℕ), C g ρ m → C (φ ⟨g, hg⟩ : P) (ρ + m / 2 + 1) 0)
    (hK : ∀ (g : P) (hg : g ∈ K) (ρ m : ℕ), C g ρ m → C (φ.symm ⟨g, hg⟩ : P) (ρ + m / 2 + 1) 0)
    (u v : ℤˣ) (g : P) (hg : g ∈ toSubgroup H K u) (huv : u ≠ v) (ρ m : ℕ) (hC : C g ρ m) :
    ∃ g', C g' (ρ + m / 2 + 1) 0 ∧ (t ^ (u : ℤ) * of g * t ^ (v : ℤ) : HNNExtension P H K φ) = of g' := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · have hv : v = -1 := (Int.units_eq_one_or v).resolve_left (Ne.symm huv)
    subst hv
    rw [toSubgroup_one] at hg
    refine ⟨φ ⟨g, hg⟩, hH g hg ρ m hC, ?_⟩
    rw [equiv_eq_conj]
    simp
  · have hv : v = 1 := (Int.units_eq_one_or v).resolve_right (Ne.symm huv)
    subst hv
    rw [toSubgroup_neg_one] at hg
    refine ⟨φ.symm ⟨g, hg⟩, hK g hg ρ m hC, ?_⟩
    rw [equiv_symm_eq_conj]
    simp

/-- **Graded Britton.** -/
theorem graded_of_gprod_eq
    (hmono : ∀ x ρ ρ' m m', C x ρ m → ρ ≤ ρ' → m ≤ m' → C x ρ' m')
    (hmul : ∀ x y ρ a b, C x ρ a → C y ρ b → C (x * y) ρ (a + b))
    (hH : ∀ (g : P) (hg : g ∈ H) (ρ m : ℕ), C g ρ m → C (φ ⟨g, hg⟩ : P) (ρ + m / 2 + 1) 0)
    (hK : ∀ (g : P) (hg : g ∈ K) (ρ m : ℕ), C g ρ m → C (φ.symm ⟨g, hg⟩ : P) (ρ + m / 2 + 1) 0)
    (x : P) :
    ∀ (n : ℕ) (h : P) (m₀ : ℕ) (l : List (ℤˣ × P × ℕ)) (ρ : ℕ), l.length = n → C h ρ m₀ →
      (∀ p ∈ l, C p.2.1 ρ p.2.2) → gprod φ h l = of x →
      ∃ ρ' m', C x ρ' m' ∧ 2 * ρ' + m' ≤ 2 * ρ + gcost m₀ l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h m₀ l ρ hn hh hl he
  by_cases hc : (l.map fun p => (p.1, p.2.1)).IsChain
      (fun a b => a.2 ∈ toSubgroup H K a.1 → a.1 = b.1)
  · -- reduced: Britton's lemma
    let w : NormalWord.ReducedWord P H K := ⟨h, l.map fun p => (p.1, p.2.1), hc⟩
    have hw : w.prod φ = of x := by
      rw [← he]
      simp [w, NormalWord.ReducedWord.prod, gprod, List.map_map, Function.comp_def]
    have hnil : w.toList = [] :=
      ReducedWord.toList_eq_nil_of_mem_of_range φ w (by rw [hw]; exact ⟨x, rfl⟩)
    have hl0 : l = [] := List.map_eq_nil_iff.1 hnil
    subst hl0
    have hhx : (of h : HNNExtension P H K φ) = of x := by simpa [gprod] using he
    rw [← of_injective φ hhx]
    exact ⟨ρ, m₀, hh, by simp [gcost]⟩
  · -- not reduced: pinch and recurse
    rw [List.isChain_iff_forall_rel_of_append_cons_cons] at hc
    push Not at hc
    obtain ⟨p', q', l₁', l₂', hsplit, hpq, hne⟩ := hc
    -- lift the split to the graded list
    obtain ⟨l₁, p, q, l₂, rfl, rfl, rfl, rfl, rfl⟩ :
        ∃ l₁ p q l₂, l = l₁ ++ p :: q :: l₂ ∧ l₁' = l₁.map (fun p => (p.1, p.2.1)) ∧
          p' = (p.1, p.2.1) ∧ q' = (q.1, q.2.1) ∧ l₂' = l₂.map (fun p => (p.1, p.2.1)) := by
      obtain ⟨l₁, r, h1, h2, h3⟩ := List.map_eq_append_iff.1 hsplit
      obtain ⟨p, r', rfl, rfl, h4⟩ := List.map_eq_cons_iff.1 h3
      obtain ⟨q, l₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h4
      exact ⟨l₁, p, q, l₂, by rw [h1], h2.symm, rfl, rfl, rfl⟩
    have hp := hl p (by simp)
    have hq := hl q (by simp)
    obtain ⟨g', hg'C, hg'⟩ := pinch_graded φ C hH hK p.1 q.1 p.2.1 hpq hne ρ p.2.2 hp
    set ρ'' := ρ + p.2.2 / 2 + 1 with hρ''
    have hle : ρ ≤ ρ'' := by omega
    have hl'' : ∀ r ∈ l₁ ++ l₂, C r.2.1 ρ'' r.2.2 := fun r hr =>
      hmono _ _ _ _ _ (hl r (by simp at hr ⊢; tauto)) hle le_rfl
    rcases l₁.eq_nil_or_concat' with rfl | ⟨l₀, r, rfl⟩
    · -- absorb into the head
      have hhead : C (h * g' * q.2.1) ρ'' (m₀ + 0 + q.2.2) :=
        hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmono _ _ _ _ _ hh hle le_rfl) hg'C)
          (hmono _ _ _ _ _ hq hle le_rfl)
      obtain ⟨ρ', m', hC', hb⟩ := ih l₂.length (by simp at hn; omega) (h * g' * q.2.1) (m₀ + 0 + q.2.2)
        l₂ ρ'' rfl hhead (fun r hr => hl'' r (by simp [hr])) (by
          rw [← he]
          simp only [gprod, List.nil_append, List.map_cons, List.prod_cons, map_mul]
          rw [← hg']
          simp only [mul_assoc])
      refine ⟨ρ', m', hC', ?_⟩
      simp only [gcost, List.nil_append, List.map_cons, List.sum_cons, List.length_cons] at hb ⊢
      have : 2 * (p.2.2 / 2) ≤ p.2.2 := Nat.mul_div_le _ _
      omega
    · -- absorb into the last pair of the prefix
      have hr := hl r (by simp)
      have hcomp : C (r.2.1 * g' * q.2.1) ρ'' (r.2.2 + 0 + q.2.2) :=
        hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmono _ _ _ _ _ hr hle le_rfl) hg'C)
          (hmono _ _ _ _ _ hq hle le_rfl)
      obtain ⟨ρ', m', hC', hb⟩ := ih (l₀ ++ (r.1, r.2.1 * g' * q.2.1, r.2.2 + 0 + q.2.2) :: l₂).length
        (by simp at hn ⊢; omega) h m₀ (l₀ ++ (r.1, r.2.1 * g' * q.2.1, r.2.2 + 0 + q.2.2) :: l₂) ρ'' rfl
        (hmono _ _ _ _ _ hh hle le_rfl) (by
          intro r' hr'
          simp only [List.mem_append, List.mem_cons] at hr'
          rcases hr' with hr' | rfl | hr'
          · exact hl'' r' (by simp [hr'])
          · exact hcomp
          · exact hl'' r' (by simp [hr'])) (by
          rw [← he]
          simp only [gprod, List.append_assoc, List.singleton_append, List.map_append,
            List.map_cons, List.prod_append, List.prod_cons, map_mul]
          rw [← hg']
          simp only [mul_assoc])
      refine ⟨ρ', m', hC', ?_⟩
      simp only [gcost, List.append_assoc, List.singleton_append, List.map_append, List.map_cons,
        List.sum_append, List.sum_cons, List.length_append, List.length_cons] at hb ⊢
      have : 2 * (p.2.2 / 2) ≤ p.2.2 := Nat.mul_div_le _ _
      omega

end GradedHNN

end Collatz

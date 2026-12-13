import QuiverMutation.SimpleDesc.Count
import QuiverMutation.SimpleDesc.FreeBound

/-!
# SDESC: concrete stretches, part 1

Facts about a concrete stretch `[α, β)` of a run with target `y` (`SDESC-PROOF.md` (S1)–(S2)):

* `search_supp`: the partner of a successful search is supported in the component of the pivot;
* `Run.stretch_pair`, `Run.stretch_inv`: the target is `y` throughout, and the other columns, their heights and
  all bins are unchanged;
* `stS`, `stG`: the fixed block `S = {c ≠ y : bin c < bin y}` and its Gram matrix (a symmetric GCM);
* `Run.elig_iff`: eligible labels are the labels of `S` with `2h ≤ H` and `p ≥ −KR`.
-/

namespace QuiverMutation.SimpleDesc

open Finset UGFinite Matrix

variable {n : ℕ} {κ : Cfg}

/-- **Search connectivity.** The partner is supported in the component of the pivot. -/
lemma search_supp {E : Mat n} {h : Vec n} {x y : Fin n} {z : Vec n} {G : Mat n}
    (hGA : ∀ a b, elig κ E h x y a = true → elig κ E h x y b = true → G a b = symA E a b)
    (hs : search κ E h x y = some z) :
    ∀ c, z c ≠ 0 → c ∈ comp G (univ.filter fun j => elig κ E h x y j = true) x := by
  set X := univ.filter fun j => elig κ E h x y j = true
  unfold search at hs
  simp only at hs
  split_ifs at hs with hx
  rcases hf : (List.finRange n).find?
      (fun j => elig κ E h x y j && decide (j ≠ x) && decide (symA E x j < 0)) with _ | j₀
  · rw [hf] at hs; simp at hs
  rw [hf] at hs
  simp only at hs
  split_ifs at hs with hc
  simp only [Option.some.injEq] at hs
  subst hs
  have h0 := List.find?_some hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨⟨hj₀V, -⟩, hj₀A⟩ := h0
  have hxX : x ∈ X := mem_filter.2 ⟨mem_univ _, hx⟩
  have hj₀C : j₀ ∈ comp G X x :=
    comp_closed (mem_comp_self hxX) (mem_filter.2 ⟨mem_univ _, hj₀V⟩) (by rw [hGA x j₀ hx hj₀V]; omega)
  refine searchLoop_induct _ _ _ (fun z => ∀ c, z c ≠ 0 → c ∈ comp G X x) ?_ _ _ ?_
  · intro z z' hz hz'
    obtain ⟨j, hjV, hj, rfl, -⟩ := stepZ_some hz'
    have hjC : j ∈ comp G X x := by
      by_contra hjC
      have : (z ᵥ* symA E) j = 0 := by
        simp only [vecMul, dotProduct]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : z c = 0
        · rw [hc, zero_mul]
        · have hcC := hz c hc
          have hcV : elig κ E h x y c = true := (mem_filter.1 (comp_subset _ _ _ hcC)).2
          have : G c j = 0 := by
            by_contra h; exact hjC (comp_closed hcC (mem_filter.2 ⟨mem_univ _, hjV⟩) h)
          rw [← hGA c j hcV hjV, this, mul_zero]
      omega
    intro c hc
    by_cases hcj : c = j
    · rw [hcj]; exact hjC
    · apply hz c; simpa [ev, Pi.single_apply, hcj] using hc
  · intro c hc
    have : c = j₀ := by by_contra h; simp [ev, Pi.single_apply, h] at hc
    rw [this]; exact hj₀C

/-- The fixed block of a stretch. -/
def stS (w : Vec n) (y : Fin n) : Finset (Fin n) := univ.filter fun c => c ≠ y ∧ bin (w c) < bin (w y)

/-- The Gram matrix of the fixed block (identity-like outside). -/
def stG (A : Mat n) (S : Finset (Fin n)) : Mat n := fun a b =>
  if a ∈ S ∧ b ∈ S then A a b else if a = b then 2 else 0

namespace Run

variable {E : ℕ → Mat n} {h : ℕ → Vec n} {M : ℕ → Mat n} {L : ℕ} (R : Run κ E h M L)
include R

lemma stretch_pair {α β : ℕ} (hβ : β ≤ L) (hst : IsStretch E h α β) {x₀ y : Fin n}
    (hc : choosePair (E α) (h α) = some (x₀, y)) {ρ : ℕ} (h1 : α ≤ ρ) (h2 : ρ < β) :
    ∃ x, choosePair (E ρ) (h ρ) = some (x, y) := by
  have ht := (hst ρ h1 h2).2
  obtain ⟨x, y', hc'⟩ := R.pair ρ (by omega)
  have : tgt E h ρ = some y' := by simp [tgt, hc']
  have hα : tgt E h α = some y := by simp [tgt, hc]
  rw [this, hα] at ht
  cases ht
  exact ⟨x, hc'⟩

/-- **(S1)** Along a stretch only the target column changes. -/
lemma stretch_inv {α β : ℕ} (hβ : β ≤ L) (hst : IsStretch E h α β) {x₀ y : Fin n}
    (hc : choosePair (E α) (h α) = some (x₀, y)) :
    ∀ ρ, α ≤ ρ → ρ ≤ β → (∀ c, c ≠ y → h ρ c = h α c) ∧
      (∀ c c', c ≠ y → c' ≠ y → symA (E ρ) c c' = symA (E α) c c') ∧ ∀ c, bin (h ρ c) = bin (h α c) := by
  intro ρ h1 h2
  induction ρ, h1 using Nat.le_induction with
  | base => exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ => rfl⟩
  | succ ρ hρ ih =>
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    obtain ⟨x, hcx⟩ := R.stretch_pair hβ hst hc hρ (by omega)
    have hsm := (hst ρ hρ (by omega)).1
    obtain ⟨f1, f2, -, -⟩ := R.small_facts (by omega) hsm hcx
    exact ⟨fun c hc => by rw [f1 c hc, i1 c hc], fun c c' hc hc' => by rw [f2 c c' hc hc', i2 c c' hc hc'],
      fun c => by rw [hsm c, i3 c]⟩

/-- Labels of the fixed block are lower than the target, and the block is pairwise obtuse. -/
lemma stS_lt {α β : ℕ} (hβ : β ≤ L) (hst : IsStretch E h α β) {x₀ y : Fin n}
    (hc : choosePair (E α) (h α) = some (x₀, y)) {ρ : ℕ} (h1 : α ≤ ρ) (h2 : ρ ≤ β) {c : Fin n}
    (hcS : c ∈ stS (h α) y) : c ≠ y ∧ h ρ c < h ρ y := by
  obtain ⟨i1, -, i3⟩ := R.stretch_inv hβ hst hc ρ h1 h2
  obtain ⟨hcy, hbin⟩ := (mem_filter.1 hcS).2
  refine ⟨hcy, ?_⟩
  by_contra hge; push_neg at hge
  have := bin_mono hge
  rw [i3, i3] at this
  omega

lemma stG_gcm {α β : ℕ} (hβ : β ≤ L) (hst : IsStretch E h α β) (hαβ : α < β) {x₀ y : Fin n}
    (hc : choosePair (E α) (h α) = some (x₀, y)) : GCM (stG (symA (E α)) (stS (h α) y)) where
  diag a := by
    unfold stG
    by_cases h1 : a ∈ stS (h α) y ∧ a ∈ stS (h α) y
    · rw [if_pos h1]; exact symA_diag (R.inv α (by omega)).1 a
    · rw [if_neg h1, if_pos rfl]
  off a b hab := by
    unfold stG
    by_cases h1 : a ∈ stS (h α) y ∧ b ∈ stS (h α) y
    · rw [if_pos h1]
      exact lower_obtuse hc hab (R.stS_lt hβ hst hc le_rfl hαβ.le h1.1).2
        (R.stS_lt hβ hst hc le_rfl hαβ.le h1.2).2
    · rw [if_neg h1, if_neg hab]
  symm a b := by
    unfold stG
    by_cases h1 : a ∈ stS (h α) y ∧ b ∈ stS (h α) y
    · rw [if_pos h1, if_pos ⟨h1.2, h1.1⟩, symA_symm]
    · have h1' : ¬(b ∈ stS (h α) y ∧ a ∈ stS (h α) y) := fun h => h1 ⟨h.2, h.1⟩
      rw [if_neg h1, if_neg h1']
      by_cases hab : a = b
      · subst hab; rfl
      · rw [if_neg hab, if_neg (Ne.symm hab)]

/-- **(S2)** Eligible labels lie in the fixed block. -/
lemma elig_iff {α β : ℕ} (hβ : β ≤ L) (hst : IsStretch E h α β) {x₀ y : Fin n}
    (hc : choosePair (E α) (h α) = some (x₀, y)) {ρ : ℕ} (h1 : α ≤ ρ) (h2 : ρ < β) {x j : Fin n} :
    elig κ (E ρ) (h ρ) x y j = true ↔ j ∈ stS (h α) y ∧ 2 * h α j ≤ h ρ y ∧
      -κ.K * symA (E ρ) x y ≤ symA (E ρ) y j := by
  obtain ⟨i1, -, i3⟩ := R.stretch_inv hβ hst hc ρ h1 h2.le
  have hpos := (R.inv ρ (by omega)).2
  simp only [elig, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e1, e2⟩
    have hjy : j ≠ y := by rintro rfl; have := hpos j; omega
    have hjS : j ∈ stS (h α) y := by
      refine mem_filter.2 ⟨mem_univ _, hjy, ?_⟩
      have := bin_lt_of_two_le (hpos j) e1
      rwa [i3, i3] at this
    exact ⟨hjS, by rw [← i1 j hjy]; exact e1, e2⟩
  · rintro ⟨hjS, e1, e2⟩
    have hjy : j ≠ y := (mem_filter.1 hjS).2.1
    exact ⟨by rw [i1 j hjy]; exact e1, e2⟩

end Run

end QuiverMutation.SimpleDesc

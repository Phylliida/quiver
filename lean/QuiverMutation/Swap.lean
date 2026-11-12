import QuiverMutation.SeedOrder

/-!
# Lemma `swap`: exchanging adjacent unjoined labels of a seed order

Properties (a)–(c) of Proposition `seedorder` for an order `σ` of a seed `t` are preserved when
two adjacent positions `a, a+1` whose labels are not joined by an arrow of `B^t` are exchanged.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- Properties (a)–(c) of Proposition `seedorder` for the order `σ` of the seed `t`. -/
def SeedOrderProps (B0 : Mat n) (t : Seed n) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ a b, bil (companion B0) (t.cvec (σ a)) (t.cvec (σ b)) = companionAt t.B σ a b) ∧
  StOk (companionAt t.B σ) (fun a => if Nonneg (t.cvec (σ a)) then 1 else -1) ∧
  (∀ i, ∃ L : List (Fin n), reflMat (cartan B0) (simple i) =
    (L.map fun a => reflMat (cartan B0) (t.cvec (σ a))).prod)

/-- Seed orders (Proposition `seedorder`) have properties (a)–(c). -/
lemma exists_seedOrderProps {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) : ∃ σ, SeedOrderProps B0 (seedOf B0 ks) σ := by
  obtain ⟨σ, ha, hb, hc, -, -⟩ := seedOrder hskew hup ks
  exact ⟨σ, ha, hb, hc⟩

/-- An adjacent transposition preserves the order of every other pair. -/
lemma swap_lt_iff {a b x y : Fin n} (hab : b.val = a.val + 1) (hxy : ¬ (x = a ∧ y = b))
    (hyx : ¬ (x = b ∧ y = a)) : Equiv.swap a b x < Equiv.swap a b y ↔ x < y := by
  have key : ∀ z : Fin n, (Equiv.swap a b z).val =
      if z.val = a.val then b.val else if z.val = b.val then a.val else z.val := by
    intro z; rw [Equiv.swap_apply_def]; split_ifs <;> simp_all [Fin.ext_iff]
  rw [Fin.lt_def, Fin.lt_def, key, key]
  simp only [Fin.ext_iff] at hxy hyx
  split_ifs <;> omega

/-- **Lemma `swap`.** -/
theorem seedOrder_swap {B0 : Mat n} {t : Seed n} (hskew : IsSkew t.B) {σ : Equiv.Perm (Fin n)}
    (h : SeedOrderProps B0 t σ) {a b : Fin n} (hab : b.val = a.val + 1)
    (hB : t.B (σ a) (σ b) = 0) : SeedOrderProps B0 t ((Equiv.swap a b).trans σ) := by
  obtain ⟨ha, hb, hc⟩ := h
  set s := Equiv.swap a b
  have hab' : a ≠ b := fun h => by rw [h] at hab; omega
  have hlt : a < b := by rw [Fin.lt_def]; omega
  have hB' : t.B (σ b) (σ a) = 0 := by rw [hskew, hB, neg_zero]
  have hss : ∀ x, s (s x) = x := Equiv.swap_apply_self a b
  -- the companion entries in the new order
  have hcomp : ∀ x y, companionAt t.B ((Equiv.swap a b).trans σ) x y =
      companionAt t.B σ (s x) (s y) := by
    intro x y
    simp only [companionAt, companion, relabel_apply, Equiv.trans_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    have hsxy : s x ≠ s y := fun h => hxy (s.injective h)
    simp only [if_neg hxy, if_neg hsxy]
    by_cases hpair : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [s, Equiv.swap_apply_left, Equiv.swap_apply_right, hB, hB']
      · simp [s, Equiv.swap_apply_left, Equiv.swap_apply_right, hB, hB']
    push Not at hpair
    have hiff := swap_lt_iff hab (fun h => hpair.1 h.1 h.2) (fun h => hpair.2 h.1 h.2)
    by_cases hlt' : x < y
    · rw [if_pos hlt', if_pos (hiff.2 hlt')]
    · rw [if_neg hlt', if_neg (fun h => hlt' (hiff.1 h))]
  refine ⟨fun x y => ?_, fun x y hxy => ?_, fun i => ?_⟩
  · rw [hcomp]; exact ha (s x) (s y)
  · rw [hcomp]
    simp only [Equiv.trans_apply]
    by_cases hpair : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := hpair
      have h0 : companionAt t.B σ (s x) (s y) = 0 := by
        simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right, companionAt, companion,
          relabel_apply]
        simp [hab'.symm, not_lt_of_gt hlt, hB']
      rw [h0]; exact ⟨fun _ => le_refl _, fun _ _ => rfl⟩
    · have hyx : ¬ (x = b ∧ y = a) := fun h => by
        obtain ⟨rfl, rfl⟩ := h; exact absurd hxy (not_lt_of_gt hlt)
      have hsxy : s x < s y := (swap_lt_iff hab hpair hyx).2 hxy
      exact hb (s x) (s y) hsxy
  · obtain ⟨L, hL⟩ := hc i
    refine ⟨L.map s, ?_⟩
    rw [hL, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp [hss]

end QuiverMutation

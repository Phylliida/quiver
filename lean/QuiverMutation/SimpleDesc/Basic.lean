import QuiverMutation.SimpleDesc.Rule

/-!
# SDESC: basic facts about one step

`SDESC-PROOF.md` §1. Specification of the pair choice (`choosePair_spec`, `choosePair_none`), the obtuse lower
columns (Lemma 1.3, `lower_obtuse`), and the bilinear form of `Mᵀ E M` (`congr_apply`).
-/

namespace QuiverMutation.SimpleDesc

open Matrix

variable {n : ℕ} {κ : Cfg}

/-! ### The pair choice -/

lemma better_iff (E : Mat n) (h : Vec n) (p q : Fin n × Fin n) :
    better E h p q = true ↔ h p.2 < h q.2 ∨ (h p.2 = h q.2 ∧ symA E q.1 q.2 < symA E p.1 p.2) := by
  simp [better]

lemma argBest_cons (E : Mat n) (h : Vec n) (a : Fin n × Fin n) (l : List (Fin n × Fin n)) :
    argBest E h (a :: l) = match argBest E h l with
      | none => some a
      | some q => if better E h q a then some q else some a := rfl

lemma argBest_mem (E : Mat n) (h : Vec n) :
    ∀ {l : List (Fin n × Fin n)} {p}, argBest E h l = some p → p ∈ l
  | [], p, hp => by simp [argBest] at hp
  | a :: l, p, hp => by
    rcases hq : argBest E h l with _ | q <;> simp only [argBest_cons, hq] at hp
    · simp only [Option.some.injEq] at hp; simp [hp]
    · split_ifs at hp with hb
      · simp only [Option.some.injEq] at hp; subst hp; exact List.mem_cons_of_mem _ (argBest_mem E h hq)
      · simp only [Option.some.injEq] at hp; simp [hp]

lemma argBest_eq_none (E : Mat n) (h : Vec n) :
    ∀ {l : List (Fin n × Fin n)}, argBest E h l = none → l = []
  | [], _ => rfl
  | a :: l, hp => by
    rcases hq : argBest E h l with _ | q
    · simp [argBest_cons, hq] at hp
    · simp only [argBest_cons, hq] at hp; split_ifs at hp

lemma argBest_min (E : Mat n) (h : Vec n) :
    ∀ {l : List (Fin n × Fin n)} {p}, argBest E h l = some p → ∀ q ∈ l, better E h q p = false
  | [], p, hp => by simp [argBest] at hp
  | a :: l, p, hp => by
    rcases hq : argBest E h l with _ | q <;> simp only [argBest_cons, hq] at hp
    · simp only [Option.some.injEq] at hp
      subst hp
      have hl : l = [] := argBest_eq_none E h hq
      subst hl
      intro q hq'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      subst hq'
      simp [better]
    · have ih := argBest_min E h hq
      split_ifs at hp with hb
      · simp only [Option.some.injEq] at hp
        subst hp
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · rw [better_iff] at hb
          rw [← Bool.not_eq_true, better_iff]
          omega
        · exact ih r hr
      · simp only [Option.some.injEq] at hp
        subst hp
        intro r hr
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · simp [better]
        · have h1 := ih r hr
          rw [better_iff] at hb
          rw [← Bool.not_eq_true, better_iff] at h1 ⊢
          omega

lemma symA_symm (E : Mat n) (u v : Fin n) : symA E u v = symA E v u := by
  simp [symA, add_comm]

lemma mem_cands {E : Mat n} {h : Vec n} {x y : Fin n} :
    (x, y) ∈ cands E h ↔ 0 < symA E x y ∧ (h x < h y ∨ (h x = h y ∧ x < y)) := by
  simp [cands, isCand, List.mem_filter, List.mem_flatMap, List.mem_map]

/-- Every pair of distinct labels with positive pairing gives a candidate (in one of the two orders). -/
lemma cand_of_pos {E : Mat n} {h : Vec n} {u v : Fin n} (huv : u ≠ v) (hp : 0 < symA E u v) :
    (u, v) ∈ cands E h ∨ (v, u) ∈ cands E h := by
  rw [mem_cands, mem_cands, symA_symm E v u]
  rcases lt_trichotomy (h u) (h v) with hl | he | hg
  · exact Or.inl ⟨hp, Or.inl hl⟩
  · rcases lt_or_gt_of_ne huv with hl | hg
    · exact Or.inl ⟨hp, Or.inr ⟨he, hl⟩⟩
    · exact Or.inr ⟨hp, Or.inr ⟨he.symm, hg⟩⟩
  · exact Or.inr ⟨hp, Or.inl hg⟩

/-- **Specification of the pair choice.** -/
lemma choosePair_spec {E : Mat n} {h : Vec n} {x y : Fin n} (hc : choosePair E h = some (x, y)) :
    0 < symA E x y ∧ (h x < h y ∨ (h x = h y ∧ x < y)) ∧
      ∀ u v, (u, v) ∈ cands E h → h y ≤ h v ∧ (h v = h y → symA E u v ≤ symA E x y) := by
  have hm := argBest_mem E h hc
  rw [mem_cands] at hm
  refine ⟨hm.1, hm.2, fun u v huv => ?_⟩
  have := argBest_min E h hc (u, v) huv
  rw [← Bool.not_eq_true, better_iff] at this
  simp only [not_or, not_and, not_lt] at this
  exact ⟨this.1, fun he => this.2 he⟩

/-- **No candidate: the pairing is obtuse.** -/
lemma choosePair_none {E : Mat n} {h : Vec n} (hc : choosePair E h = none) :
    ∀ u v, u ≠ v → symA E u v ≤ 0 := by
  intro u v huv
  by_contra hp
  push_neg at hp
  have hne : cands E h ≠ [] := by
    rcases cand_of_pos huv hp with h1 | h1 <;> exact List.ne_nil_of_mem h1
  exact hne (argBest_eq_none E h hc)

/-- **Lemma 1.3.** Two distinct columns of height `< h y` pair nonpositively. -/
lemma lower_obtuse {E : Mat n} {h : Vec n} {x y : Fin n} (hc : choosePair E h = some (x, y))
    {u v : Fin n} (huv : u ≠ v) (hu : h u < h y) (hv : h v < h y) : symA E u v ≤ 0 := by
  by_contra hp
  push_neg at hp
  have hmin := (choosePair_spec hc).2.2
  rcases cand_of_pos (h := h) huv hp with h1 | h1
  · have := (hmin u v h1).1; omega
  · have := (hmin v u h1).1; omega

/-! ### The congruence `Mᵀ E M` -/

/-- The Euler form `uᵀ E v`. -/
def bilE (E : Mat n) (u v : Vec n) : ℤ := u ⬝ᵥ (E *ᵥ v)

/-- The symmetric pairing `(u, v) = uᵀ (E + Eᵀ) v`. -/
def pr (E : Mat n) (u v : Vec n) : ℤ := u ⬝ᵥ (symA E *ᵥ v)

/-- Column `j` of `M`. -/
def col (M : Mat n) (j : Fin n) : Vec n := fun r => M r j

lemma congr_apply (M E : Mat n) (i j : Fin n) : (Mᵀ * E * M) i j = bilE E (col M i) (col M j) := by
  simp only [bilE, col, Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma pr_eq (E : Mat n) (u v : Vec n) : pr E u v = bilE E u v + bilE E v u := by
  simp only [pr, bilE, symA, add_mulVec, dotProduct_add]
  congr 1
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma pr_symm (E : Mat n) (u v : Vec n) : pr E u v = pr E v u := by
  rw [pr_eq, pr_eq, add_comm]

lemma symA_congr (M E : Mat n) (i j : Fin n) :
    symA (Mᵀ * E * M) i j = pr E (col M i) (col M j) := by
  have : symA (Mᵀ * E * M) i j = (Mᵀ * E * M) i j + (Mᵀ * E * M) j i := by
    simp only [symA, Matrix.add_apply, transpose_apply]
  rw [this, congr_apply, congr_apply, pr_eq]

lemma pr_ev_ev (E : Mat n) (i j : Fin n) : pr E (ev i) (ev j) = symA E i j := by
  simp [pr, ev, mulVec_single]

lemma pr_ev_left (E : Mat n) (i : Fin n) (v : Vec n) : pr E (ev i) v = (symA E *ᵥ v) i := by
  simp [pr, ev, single_dotProduct]

lemma pr_ev_right (E : Mat n) (v : Vec n) (j : Fin n) : pr E v (ev j) = (v ᵥ* symA E) j := by
  simp [pr, ev, mulVec_single, dotProduct, vecMul]

lemma pr_add_left (E : Mat n) (u v w : Vec n) : pr E (u + v) w = pr E u w + pr E v w := by
  simp [pr, add_dotProduct]

lemma pr_add_right (E : Mat n) (u v w : Vec n) : pr E u (v + w) = pr E u v + pr E u w := by
  simp [pr, mulVec_add, dotProduct_add]

lemma pr_smul_left (E : Mat n) (c : ℤ) (u w : Vec n) : pr E (c • u) w = c * pr E u w := by
  rw [pr, smul_dotProduct, smul_eq_mul]; rfl

lemma pr_smul_right (E : Mat n) (c : ℤ) (u w : Vec n) : pr E u (c • w) = c * pr E u w := by
  rw [pr, mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl

lemma pr_neg_left (E : Mat n) (u w : Vec n) : pr E (-u) w = -pr E u w := by
  simp [pr, neg_dotProduct]

lemma pr_neg_right (E : Mat n) (u w : Vec n) : pr E u (-w) = -pr E u w := by
  simp [pr, mulVec_neg, dotProduct_neg]

lemma pr_sub_left (E : Mat n) (u v w : Vec n) : pr E (u - v) w = pr E u w - pr E v w := by
  rw [sub_eq_add_neg, pr_add_left, pr_neg_left]; ring

lemma pr_sub_right (E : Mat n) (u v w : Vec n) : pr E u (v - w) = pr E u v - pr E u w := by
  rw [sub_eq_add_neg, pr_add_right, pr_neg_right]; ring

/-- `bilE E u u = pr E u u / 2`. -/
lemma two_bilE_self (E : Mat n) (u : Vec n) : 2 * bilE E u u = pr E u u := by
  rw [pr_eq]; ring

end QuiverMutation.SimpleDesc

import QuiverMutation.SimpleDesc.EvictBitCostGrow

/-!
# Local eviction with bit costs: pruning, entrant scans, components

On every input: evictions do not increase `phiD M D = ‖β‖₁ + (M+1)‖R‖₁ + Σ len` (`M = ‖G‖₁`) nor any array length,
so every operand bound of `pruneCB` is at most `max (xGr G (L+1)) (opX (cmag + Φ₀))` when `phiD ≤ Φ₀` and all lengths
are `≤ L` at the start (adjacency lists `adjP` have length `≤ len + 1`); the entrant scans and `bfsB` read fixed data.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-- The potential of the arrays under evictions. -/
def phiD (M : ℕ) (D : Dat n) : ℕ := nrmZ D.β + (M + 1) * nrmZ D.R + lenMag D

lemma dMag_le_phiD (M : ℕ) (D : Dat n) : dMag D ≤ phiD M D := by
  unfold dMag phiD; nlinarith

lemma row_le_nrmM (G : Mat n) (i : Fin n) : ∑ j, (G i j).natAbs ≤ nrmM G :=
  Finset.single_le_sum (f := fun i => ∑ j, (G i j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma evict_len (c : Ctx n) (D : Dat n) (i j : Fin n) : (D.evict c i).len j ≤ D.len j := by
  simp only [Dat.evict]; split_ifs <;> omega

lemma evict_phiD (c : Ctx n) (D : Dat n) (i : Fin n) : phiD (nrmM c.G) (D.evict c i) ≤ phiD (nrmM c.G) D := by
  have hb : nrmZ (D.evict c i).β ≤ nrmZ D.β + nrmM c.G * (D.R i).natAbs := by
    have e : nrmZ (D.evict c i).β ≤ ∑ j, ((D.β j).natAbs + (c.G i j).natAbs * (D.R i).natAbs) := by
      unfold nrmZ; simp only [Dat.evict]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Int.natAbs_mul]; exact Int.natAbs_sub_le _ _
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at e
    have := Nat.mul_le_mul_right (D.R i).natAbs (row_le_nrmM c.G i)
    have e2 : nrmZ D.β = ∑ j, (D.β j).natAbs := rfl
    omega
  have hR : nrmZ (D.evict c i).R + (D.R i).natAbs = nrmZ D.R := by
    have := nrmZ_update D.R i 0; simp only [Int.natAbs_zero, add_zero] at this
    simpa [Dat.evict] using this
  have hl : lenMag (D.evict c i) ≤ lenMag D := Finset.sum_le_sum fun j _ => evict_len c D i j
  have h2 : (nrmM c.G + 1) * nrmZ (D.evict c i).R + (nrmM c.G + 1) * (D.R i).natAbs =
      (nrmM c.G + 1) * nrmZ D.R := by rw [← mul_add, hR]
  have h3 : nrmM c.G * (D.R i).natAbs ≤ (nrmM c.G + 1) * (D.R i).natAbs := Nat.mul_le_mul_right _ (by omega)
  unfold phiD; omega

lemma evictL_bnd (c : Ctx n) : ∀ (is : List (Fin n)) (D : Dat n),
    phiD (nrmM c.G) (evictL c D is) ≤ phiD (nrmM c.G) D ∧ ∀ j, (evictL c D is).len j ≤ D.len j
  | [], D => ⟨le_rfl, fun _ => le_rfl⟩
  | i :: is, D => by
    obtain ⟨h1, h2⟩ := evictL_bnd c is (D.evict c i)
    exact ⟨le_trans h1 (evict_phiD c D i), fun j => le_trans (h2 j) (evict_len c D i j)⟩

lemma adjP_len (c : Ctx n) (D : Dat n) (x l : Fin n) : (adjP c D x l).length ≤ D.len l + 1 := by
  unfold adjP
  split_ifs with h1 h2
  · subst h1; rw [rl_length]; omega
  · simp [rl_length]
  · rw [rl_length]; omega

/-- **Operand bound of pruning.** -/
theorem pruneCB_bnd (c : Ctx n) (x : Fin n) {Φ₀ L : ℕ} : ∀ (k : ℕ) (A : Finset (Fin n)) (D : Dat n),
    phiD (nrmM c.G) D ≤ Φ₀ → (∀ l, D.len l ≤ L) →
    (pruneCB c x k A D).mx ≤ max (xGr c.G (L + 1)) (opX (c.cmag + Φ₀)) ∧
    nrmZ (pruneCB c x k A D).val.2.1 ≤ gBg c.G (L + 1) ∧ phiD (nrmM c.G) (pruneCB c x k A D).val.2.2 ≤ Φ₀ ∧
      ∀ l, (pruneCB c x k A D).val.2.2.len l ≤ L
  | 0, _, D, hp, hl => ⟨Nat.zero_le _, by simp [pruneCB, nrmZ_zero], hp, hl⟩
  | k + 1, A, D, hp, hl => by
    have hadj : ∀ l, (adjP c D x l).length ≤ L + 1 := fun l => le_trans (adjP_len c D x l) (by have := hl l; omega)
    obtain ⟨m1, v1⟩ := growTB_bnd c (adjP c D x) (L + 1) hadj (insert x A)
    simp only [pruneCB, BC.mx_bind, BC.val_bind]
    rcases hr : (growTB c (adjP c D x) (insert x A)).val with ⟨b, g⟩ | _ | _
    · exact ⟨max_le (le_trans m1 (le_max_left _ _)) (Nat.zero_le _), v1 b g hr, hp, hl⟩
    · have m2 := witRB_bnd c.G (adjP c D x) (L + 1) hadj (n + 1) {x} (toL A) (toL_length_le A)
      have hX : xD c D ≤ opX (c.cmag + Φ₀) := opX_mono (by have := dMag_le_phiD (nrmM c.G) D; omega)
      obtain ⟨e1, e2⟩ := evictL_bnd c (toL ((witRB c.G (adjP c D x) (n + 1) {x} (toL A)).val.erase x)) D
      obtain ⟨m3, v3, v4, v5⟩ := pruneCB_bnd c x k (A \ (witRB c.G (adjP c D x) (n + 1) {x} (toL A)).val)
        (evictL c D (toL ((witRB c.G (adjP c D x) (n + 1) {x} (toL A)).val.erase x))) (le_trans e1 hp)
        (fun l => le_trans (e2 l) (hl l))
      simp only [BC.mx_bind, BC.val_bind, mx_btick, val_btick]
      refine ⟨max_le (le_trans m1 (le_max_left _ _)) (max_le (le_trans m2 (le_max_left _ _))
        (max_le (le_trans hX (le_max_right _ _)) (max_le m3 ?_))), ?_⟩
      · rcases (pruneCB c x k _ _).val with ⟨_ | _, g, D'⟩ <;> exact Nat.zero_le _
      · revert v3 v4 v5
        rcases (pruneCB c x k _ _).val with ⟨_ | _, g, D'⟩ <;> exact fun a b c => ⟨a, b, c⟩
    · exact ⟨max_le (le_trans m1 (le_max_left _ _)) (Nat.zero_le _), by simp [nrmZ_zero], hp, hl⟩

/-! ### Entrant scans and components -/

lemma posCB_bnd (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) :
    ∀ l : List (Fin n), (posCB c A D l).mx ≤ xD c D
  | [] => Nat.zero_le _
  | j :: js => by
    simp only [posCB, BC.mx_bind, mx_btick]
    exact max_le le_rfl (max_le (posCB_bnd c A D js) (Nat.zero_le _))

lemma servCB_bnd (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) (snap srv : Finset (Fin n)) :
    ∀ l : List (Fin n), (servCB c A D snap srv l).mx ≤ xD c D
  | [] => Nat.zero_le _
  | j :: js => by
    simp only [servCB, BC.mx_bind, mx_btick]
    refine max_le le_rfl ?_
    by_cases h1 : j ∈ snap ∧ j ∉ srv ∧ c.inS j
    · simp only [if_pos h1, BC.mx_bind, mx_btick]
      refine max_le le_rfl ?_
      by_cases h2 : 0 < pval c A D j
      · simp only [if_pos h2]; exact Nat.zero_le _
      · simp only [if_neg h2]; exact servCB_bnd c A D snap srv js
    · simp only [if_neg h1]; exact servCB_bnd c A D snap srv js

lemma scanDB_bnd (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) (d : ℕ) :
    ∀ l : List (Fin n), (scanDB c A D d l).mx ≤ opX (c.cmag + dMag D + d)
  | [] => Nat.zero_le _
  | j :: js => by
    have hX : xD c D ≤ opX (c.cmag + dMag D + d) := opX_mono (by omega)
    simp only [scanDB, BC.mx_bind, mx_btick]
    refine max_le le_rfl ?_
    by_cases h1 : c.inS j ∧ D.len j + (if j ∈ A then 1 else 0) = d
    · simp only [if_pos h1, BC.mx_bind, mx_btick]
      refine max_le hX ?_
      by_cases h2 : 0 < pval c A D j
      · simp only [if_pos h2]; exact Nat.zero_le _
      · simp only [if_neg h2]; exact scanDB_bnd c A D d js
    · simp only [if_neg h1]; exact scanDB_bnd c A D d js

lemma fillCB_bnd (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) :
    ∀ f d : ℕ, (fillCB c A D f d).mx ≤ opX (c.cmag + dMag D + (d + f))
  | 0, _ => Nat.zero_le _
  | f + 1, d => by
    simp only [fillCB, BC.mx_bind]
    refine max_le (le_trans (scanDB_bnd c A D d _) (opX_mono (by omega))) ?_
    rcases (scanDB c A D d (List.finRange n)).val with _ | j
    · exact le_trans (fillCB_bnd c A D f (d + 1)) (opX_mono (by omega))
    · exact Nat.zero_le _

/-- **Operand bound of the entrant choice.** -/
theorem entCB_bnd (c : Ctx n) (s : St n) (D : Dat n) : (entCB c s D).mx ≤ opX (c.cmag + dMag D + (n + 1)) := by
  have hX : xD c D ≤ opX (c.cmag + dMag D + (n + 1)) := opX_mono (by omega)
  have h1 : (snapCB c s D).mx ≤ xD c D := by
    unfold snapCB; split_ifs
    · exact posCB_bnd c s.A D _
    · exact Nat.zero_le _
  simp only [entCB, BC.mx_bind]
  refine max_le (le_trans h1 hX) (max_le (le_trans (servCB_bnd c s.A D _ _ _) hX) ?_)
  rcases (servCB c s.A D _ _ (List.finRange n)).val with _ | j
  · simp only [BC.mx_bind]
    exact max_le (le_trans (fillCB_bnd c s.A D (n + 1) 0) (opX_mono (by omega))) (Nat.zero_le _)
  · exact Nat.zero_le _

/-- **Operand bound of the component search.** -/
theorem bfsB_bnd (D : Dat n) : ∀ (f : ℕ) (q : List (Fin n)) (V : Finset (Fin n)) (out : List (Fin n)),
    (bfsB D f q V out).mx ≤ opX (n + lenMag D)
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, [], _, _ => Nat.zero_le _
  | f + 1, u :: q, V, out => by
    simp only [bfsB, BC.mx_bind, mx_btick]
    exact max_le le_rfl (bfsB_bnd D f _ _ _)

end QuiverMutation.SimpleDesc.Evict

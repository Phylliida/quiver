import QuiverMutation.Tang.MCost
import QuiverMutation.Tang.WordsNP

/-!
# From relator derivations to reflection words, quantitatively (upper-bound milestone U3)

`docs/collatz/DISTANCE-BLUEPRINT.md`, §6, step 3. Tang's centrality argument (`isTrivial_iff_mem_N`, ⟹) with costs.
A *derivation* `D` of a word `u` over a presentation `rels` is a list of conjugates `cⱼ rⱼ^{±1} cⱼ⁻¹` (`rⱼ ∈ rels`)
whose product is `u` in the free group; its size is `dsize D = Σ (|cⱼ| + |rⱼ| + 1)`.

* `dval`, `dsize`;
* `NC_comm_letter`: `[y, Z^{±1}]` (`y` a letter, `Z = subst r`) costs `≤ 4|Z| + 7` (from the normals `θ(Z)Z` and
  `θ(qZ)qZ`); `NC_comm_word`, `NC_comm_conj`, `NC_comm_dval` (commutator calculus);
* **`NC_commWP_of_dval`**: `(wOf u, 1)` has M-cost `≤ 52 · dsize D ²`;
* **`refl_len_of_dval`**: hence `≤ 104 · dsize D ²` reflections with product `L_u`, for any letter representation.
-/

namespace Tang

open Matrix LetterRep
open scoped commutatorElement

variable {k : ℕ} (rels : List (WordProblem.Word (k + 1)))

/-- The value of a derivation: `∏ cⱼ rⱼ^{±1} cⱼ⁻¹`. -/
def dval (D : List (WordProblem.Word (k + 1) × WordProblem.Word (k + 1) × Bool)) : FreeGroup (Fin (k + 1)) :=
  (D.map fun t => FreeGroup.mk t.1 * (if t.2.2 then FreeGroup.mk t.2.1 else (FreeGroup.mk t.2.1)⁻¹) *
    (FreeGroup.mk t.1)⁻¹).prod

/-- The size of a derivation. -/
def dsize (D : List (WordProblem.Word (k + 1) × WordProblem.Word (k + 1) × Bool)) : ℕ :=
  (D.map fun t => t.1.length + t.2.1.length + 1).sum

theorem length_substWP : ∀ u : WordProblem.Word (k + 1), (substWP u).length = 2 * u.length
  | [] => rfl
  | p :: u => by
    have h2 : (substLetterP p.1).length = 2 := by
      cases p.1 using Fin.cases <;> simp [substLetterP]
    simp only [substWP, List.flatMap_cons, List.length_append, List.length_cons] at *
    rw [show (List.flatMap (fun p => if p.2 = true then substLetterP p.1 else invW (substLetterP p.1)) u).length
      = (substWP u).length from rfl, length_substWP u]
    split_ifs
    · rw [h2]; ring
    · rw [invW, List.length_reverse, List.length_map, h2]; ring

theorem length_invW (w : GWord k) : (invW w).length = w.length := by simp [invW]

variable {rels}

theorem substWP_mem {r : WordProblem.Word (k + 1)} (hr : r ∈ rels) : substWP r ∈ TWP rels := by
  simp only [TWP, List.mem_append, List.mem_map, List.mem_flatMap]
  exact Or.inl (Or.inr ⟨r, hr, rfl⟩)

theorem cons_substWP_mem (q : Gen k) {r : WordProblem.Word (k + 1)} (hr : r ∈ rels) :
    (q, true) :: substWP r ∈ TWP rels := by
  simp only [TWP, List.mem_append, List.mem_map, List.mem_flatMap]
  exact Or.inr ⟨q, mem_allGens q, substWP r, ⟨r, hr, rfl⟩, rfl⟩

/-! ### Commutators with a substituted relator -/

section Comm

variable {r : WordProblem.Word (k + 1)} (hr : r ∈ rels)

include hr

/-- `q⁻¹ Z⁻¹ q Z ∈ N` with cost `2|Z| + 5`. -/
theorem NC_E0 (q : Gen k) :
    NC (TWP rels) ((FreeGroup.of q)⁻¹ * (FreeGroup.mk (substWP r))⁻¹ * FreeGroup.of q *
      FreeGroup.mk (substWP r)) (2 * (substWP r).length + 5) := by
  have hg := hasGens_TWP rels
  have n1 := NC_gen hg (substWP_mem hr)
  have n2 := NC_gen hg (cons_substWP_mem q hr)
  have n1' := NC.conj hg n1 [(q, false)]
  rw [mk_false] at n1'
  rw [mk_cons, map_mul, show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, theta_of] at n2
  have h := n1'.inv.mul n2
  refine NC.mono (h.of_eq ?_) (by simp only [List.length_cons, List.length_nil]; omega)
  group

theorem NC_comm_letter (q : Gen k) (b ε : Bool) :
    NC (TWP rels) ⁅FreeGroup.mk [(q, b)],
      (if ε then FreeGroup.mk (substWP r) else (FreeGroup.mk (substWP r))⁻¹)⁆ (4 * (substWP r).length + 7) := by
  have hg := hasGens_TWP rels
  have E := NC_E0 hr q
  cases b <;> cases ε
  · -- `[q⁻¹, Z⁻¹] = E0`
    simp only [mk_false, if_false, Bool.false_eq_true, commutatorElement_def]
    refine NC.mono (E.of_eq ?_) (by omega)
    group
  · -- `[q⁻¹, Z] = Z E0⁻¹ Z⁻¹`
    simp only [mk_false, if_true, commutatorElement_def]
    have h := NC.conj hg E.inv (substWP r)
    refine NC.mono (h.of_eq ?_) (by omega)
    group
  · -- `[q, Z⁻¹] = (q E0 q⁻¹)⁻¹`
    simp only [if_false, Bool.false_eq_true, commutatorElement_def]
    have h := (NC.conj hg E [(q, true)]).inv
    refine NC.mono (h.of_eq ?_) (by simp only [List.length_singleton]; omega)
    rw [show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl]; group
  · -- `[q, Z] = (qZ) E0 (qZ)⁻¹`
    simp only [if_true, commutatorElement_def]
    have h := NC.conj hg E ((q, true) :: substWP r)
    refine NC.mono (h.of_eq ?_) (by simp only [List.length_cons]; omega)
    rw [mk_cons, show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl]; group

/-- `[C, Z^{±1}]` for a word `C`. -/
theorem NC_comm_word (ε : Bool) : ∀ C : GWord k,
    NC (TWP rels) ⁅FreeGroup.mk C,
      (if ε then FreeGroup.mk (substWP r) else (FreeGroup.mk (substWP r))⁻¹)⁆
      (C.length * (4 * (substWP r).length + 9))
  | [] => by simpa [commutatorElement_def] using NC.one (TL := TWP rels) 0
  | (q, b) :: C => by
    have hg := hasGens_TWP rels
    have ih := NC_comm_word ε C
    have h1 := NC.conj hg ih [(q, b)]
    have h2 := NC_comm_letter hr q b ε
    have h := h1.mul h2
    refine NC.mono (h.of_eq ?_) (by simp only [List.length_cons, List.length_nil]; nlinarith)
    rw [mk_cons (q, b) C]
    simp only [commutatorElement_def]
    group

omit hr in
theorem length_wε (ε : Bool) : (if ε then substWP r else invW (substWP r)).length = (substWP r).length := by
  cases ε <;> simp [length_invW]

omit hr in
theorem mk_wε' (ε : Bool) : FreeGroup.mk (if ε then substWP r else invW (substWP r)) =
    (if ε then FreeGroup.mk (substWP r) else (FreeGroup.mk (substWP r))⁻¹) := by
  cases ε
  · simp [mk_invW]
  · simp

/-- `[x, C Z^{±1} C⁻¹]`. -/
theorem NC_comm_conj (ε : Bool) (C : GWord k) :
    NC (TWP rels) ⁅FreeGroup.of (Gen.x : Gen k), FreeGroup.mk C *
      (if ε then FreeGroup.mk (substWP r) else (FreeGroup.mk (substWP r))⁻¹) * (FreeGroup.mk C)⁻¹⁆
      (2 * (C.length * (4 * (substWP r).length + 9)) + 8 * (substWP r).length + 4 * C.length + 9) := by
  have hg := hasGens_TWP rels
  have hn := NC_comm_word hr ε C
  -- `[x, n] = (x n x⁻¹) n⁻¹`
  have h1 := (NC.conj hg hn [(Gen.x, true)]).mul hn.inv
  -- the word of `n = [C, Zε]`
  have hWn : FreeGroup.mk (C ++ (if ε then substWP r else invW (substWP r)) ++ invW C ++
      invW (if ε then substWP r else invW (substWP r))) =
      ⁅FreeGroup.mk C, (if ε then FreeGroup.mk (substWP r) else (FreeGroup.mk (substWP r))⁻¹)⁆ := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_invW, mk_invW, mk_wε' ε,
      commutatorElement_def]
  have h2 := NC.conj hg (NC_comm_letter hr Gen.x true ε) (C ++ (if ε then substWP r else invW (substWP r)) ++
    invW C ++ invW (if ε then substWP r else invW (substWP r)))
  rw [hWn] at h2
  have h := h1.mul h2
  refine NC.mono (h.of_eq ?_) ?_
  · simp only [show FreeGroup.mk [((Gen.x : Gen k), true)] = FreeGroup.of Gen.x from rfl,
      commutatorElement_def]
    group
  · simp only [List.length_append, length_invW, length_wε ε, List.length_singleton]
    nlinarith

end Comm

/-! ### The commutator with a derivation -/

/-- The cost of one derivation term. -/
def tcost (t : WordProblem.Word (k + 1) × WordProblem.Word (k + 1) × Bool) : ℕ :=
  2 * ((substWP t.1).length * (4 * (substWP t.2.1).length + 9)) + 8 * (substWP t.2.1).length +
    4 * (substWP t.1).length + 9 + 2 * (2 * (substWP t.1).length + (substWP t.2.1).length)

theorem NC_comm_dval : ∀ D : List (WordProblem.Word (k + 1) × WordProblem.Word (k + 1) × Bool),
    (∀ t ∈ D, t.2.1 ∈ rels) →
      NC (TWP rels) ⁅FreeGroup.of (Gen.x : Gen k), substP k (dval D)⁆ (D.map tcost).sum
  | [], _ => by simpa [dval, commutatorElement_def] using NC.one (TL := TWP rels) 0
  | t :: D, hD => by
    have hg := hasGens_TWP rels
    have ht := hD t List.mem_cons_self
    have ih := NC_comm_dval D (fun t' ht' => hD t' (List.mem_cons_of_mem _ ht'))
    have hy : substP k (FreeGroup.mk t.1 * (if t.2.2 then FreeGroup.mk t.2.1 else (FreeGroup.mk t.2.1)⁻¹) *
        (FreeGroup.mk t.1)⁻¹) = FreeGroup.mk (substWP t.1) *
          (if t.2.2 then FreeGroup.mk (substWP t.2.1) else (FreeGroup.mk (substWP t.2.1))⁻¹) *
            (FreeGroup.mk (substWP t.1))⁻¹ := by
      split_ifs <;> simp only [map_mul, map_inv, ← mk_substWP]
    have hWy : FreeGroup.mk (substWP t.1 ++ (if t.2.2 then substWP t.2.1 else invW (substWP t.2.1)) ++
        invW (substWP t.1)) = FreeGroup.mk (substWP t.1) *
          (if t.2.2 then FreeGroup.mk (substWP t.2.1) else (FreeGroup.mk (substWP t.2.1))⁻¹) *
            (FreeGroup.mk (substWP t.1))⁻¹ := by
      rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_invW, mk_wε' t.2.2]
    have h1 := NC_comm_conj ht t.2.2 (substWP t.1)
    have h2 := NC.conj hg ih (substWP t.1 ++ (if t.2.2 then substWP t.2.1 else invW (substWP t.2.1)) ++
        invW (substWP t.1))
    rw [hWy] at h2
    have h := h1.mul h2
    refine NC.mono (h.of_eq ?_) ?_
    · simp only [dval, List.map_cons, List.prod_cons]
      rw [map_mul, hy]
      simp only [dval] at ih
      simp only [commutatorElement_def]
      group
    · simp only [List.length_append, length_invW, length_wε t.2.2, List.map_cons, List.sum_cons, tcost]
      omega

theorem sum_tcost_le : ∀ D : List (WordProblem.Word (k + 1) × WordProblem.Word (k + 1) × Bool),
    (D.map tcost).sum ≤ 52 * dsize D ^ 2
  | [] => by simp [dsize]
  | t :: D => by
    have ih := sum_tcost_le D
    have hl1 := length_substWP t.1
    have hl2 := length_substWP t.2.1
    simp only [List.map_cons, List.sum_cons, dsize] at ih ⊢
    simp only [tcost, hl1, hl2]
    set a := t.1.length
    set b := t.2.1.length
    set S := (List.map (fun t => t.1.length + t.2.1.length + 1) D).sum
    nlinarith [Nat.zero_le a, Nat.zero_le b, Nat.zero_le S]

/-- **The compiled N-cost.** -/
theorem NC_commWP_of_dval (u : WordProblem.Word (k + 1))
    (D : List (WordProblem.Word (k + 1) × WordProblem.Word (k + 1) × Bool)) (hD : ∀ t ∈ D, t.2.1 ∈ rels)
    (hu : FreeGroup.mk u = dval D) :
    NC (TWP rels) (FreeGroup.mk (commWP u)) (52 * dsize D ^ 2) := by
  have h := NC_comm_dval D hD
  rw [← hu] at h
  refine NC.mono (h.of_eq ?_) (sum_tcost_le D)
  rw [mk_commWP, wOfP]

/-- **Reflection words from derivations**: `≤ 104 · dsize D ²` reflections with product `L_u`. -/
theorem refl_len_of_dval (ρ : LetterRep k) (u : WordProblem.Word (k + 1))
    (D : List (WordProblem.Word (k + 1) × WordProblem.Word (k + 1) × Bool)) (hD : ∀ t ∈ D, t.2.1 ∈ rels)
    (hu : FreeGroup.mk u = dval D) :
    ∃ l : List (Fin (mTP rels)), l.length ≤ 104 * dsize D ^ 2 ∧
      (l.map fun i => refl (ρ.vTP rels i)).prod = ρ.LTP rels u := by
  obtain ⟨l, hl, hprod⟩ := refl_len_of_NC ρ (commWP u) (NC_commWP_of_dval u D hD hu)
  exact ⟨l, hl.trans (by omega), hprod⟩

end Tang

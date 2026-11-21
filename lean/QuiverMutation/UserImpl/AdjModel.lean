import QuiverMutation.UserImpl.Model
import QuiverMutation.AdjDescent.Wiggles

/-!
# A faithful model of `user-impl/is_mutation_acyclic_adj.sage`, with an entry cap

The adjacent program replaces `descend` (any pair, in place) by `descend_adjacent`: the first
height-lowering Hurwitz move on a wiggle-adjacent pair, after the wiggle reordering, with the
rows kept in an order in which the Gram matrix `C U Cᵀ` is upper unitriangular.

## The model
* `adjGram U C` (`G = C * U * C.T`), `adjPrec U C` (Sage's `prec` table: the transitive closure
  of `G[a,b] != 0` along increasing indices, `dp_table_eq_prec`), the wiggle test
  (`AdjDescent.WiggleAdj`).
* `wigOrd U C a b` (`list(range(a)) + L + [a, b] + R + list(range(b+1, n))`), `wigPos U C a b`
  (`p = a + len(L)`), `hurVec` (`r = C[moved] - al*C[pivot]`), `AdjTest` (the tests), `adjResult`
  (`rows[p], rows[p+1] = ...`).
* `adjMoves n`: `itertools.combinations(range(n), 2)`, each pair followed by its two directions
  `(moved, pivot) = (b, a)` (`true`, the Hurwitz move `σ_p`) and `(a, b)` (`false`, `σ_p⁻¹`).
  `adjStep U ψ C` is the first move of this list that passes `AdjTest` (`descend_adjacent`).
* The main loop is a state machine `loopBody U ψ cap mmax` on `LoopState` (`run C` / `done b`).
  `cap = none` is the program as written; `cap = some E` is the patched program, which returns
  `False` as soon as the current family has an entry of absolute value `> E` (the check is made at
  the top of every iteration, so every family the loop holds is checked, the initial one
  included). `AdjReturns U ψ mmax b` / `AdjReturnsCapped U ψ E mmax b`: the program returns `b`.
* `adjFinal U C mmax`: `all(G[a,b] <= 0 for a<b) and certify(U, C, mmax) is not None`.

## Results
* Faithfulness: `adjStep_eq_some_iff` (first passing move in Sage's order), `adjStep_eq_none_iff`
  (no admissible move), `adjStep_astep` (every step is an `AStep` of `AdjDescent`, with the
  reordering `wigOrd` a linear extension of the precedence, i.e. a wiggle sequence by
  `AdjDescent.isUnitri_comp_iff_wiggles`), `adjStep_none_iff` (`adjStep = none` iff no `AStep`),
  `Visited.reach` (visited families are `AStep`-reachable and have unitriangular Gram matrix),
  `Visited.heightInv` (every vector ever held has height in `[0, max_j |ψ_j|]`).
* **Halting** `adj_capped_halts`: for every `U`, `ψ`, `E`, `mmax` the capped program returns.
* **Answer preservation** `adjReturnsCapped_iff_of_bounded`, `adjReturnsCapped_of_adjReturns`:
  if every visited family has entries `≤ E`, the capped and uncapped programs return the same
  answer (and the uncapped one halts, `adjReturns_exists_of_bounded`);
  `adjReturns_of_capped_true`: a capped `True` is an uncapped `True`.
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.AdjDescent

variable {n : ℕ}

/-! ### `descend_adjacent` -/

/-- `G = C * U * C.T` (rows of `C` are the vectors `C i`). -/
def adjGram (U : Mat n) (C : Fin n → Vec n) : Mat n := Matrix.of C * U * (Matrix.of C)ᵀ

/-- The relation `G[x,y] != 0` behind Sage's `prec` table. -/
def adjRel (U : Mat n) (C : Fin n → Vec n) (x y : Fin n) : Prop := adjGram U C x y ≠ 0

/-- Sage's table `prec[a][b]` ("`a` precedes `b`"): the transitive closure of `G[x,y] != 0`
along increasing indices (`dp_table_eq_prec`):
```
    prec = [[False]*n for _ in range(n)]
    for a in reversed(range(n)):
        for b in range(a+1, n):
            prec[a][b] = G[a,b] != 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b))
```
-/
def adjPrec (U : Mat n) (C : Fin n → Vec n) : Fin n → Fin n → Prop := Prec (adjRel U C)

open Classical in
/-- `L = [r for r in range(a+1, b) if prec[r][b]]` -/
noncomputable def lList (U : Mat n) (C : Fin n → Vec n) (a b : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun r => decide (a < r ∧ r < b ∧ adjPrec U C r b)

open Classical in
/-- `R = [r for r in range(a+1, b) if not prec[r][b]]` -/
noncomputable def rList (U : Mat n) (C : Fin n → Vec n) (a b : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun r => decide (a < r ∧ r < b ∧ ¬ adjPrec U C r b)

/-- The wiggle reordering `list(range(a)) + L + [a, b] + R + list(range(b+1, n))`. -/
noncomputable def wigOrd (U : Mat n) (C : Fin n → Vec n) (a b : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun x => decide (x < a)) ++ lList U C a b ++ [a, b] ++ rList U C a b ++
    (List.finRange n).filter (fun x => decide (b < x))

/-- `p = a + len(L)`: the position of `a` in `wigOrd` (and `b` is at `p + 1`). -/
noncomputable def wigPos (U : Mat n) (C : Fin n → Vec n) (a b : Fin n) : ℕ :=
  (a : ℕ) + (lList U C a b).length

/-- The candidate moves in Sage's order:
```
    for a, b in itertools.combinations(range(n), 2):
        ...
        for moved, pivot in ((b, a), (a, b)):
```
`(a, b, true)` is `(moved, pivot) = (b, a)` (the Hurwitz move `σ_p`), `(a, b, false)` is
`(moved, pivot) = (a, b)` (`σ_p⁻¹`). -/
def adjMoves (n : ℕ) : List (Fin n × Fin n × Bool) :=
  (List.finRange n).flatMap fun a => ((List.finRange n).filter fun b => decide (a < b)).flatMap
    fun b => [(a, b, true), (a, b, false)]

/-- `moved` -/
def movedOf (m : Fin n × Fin n × Bool) : Fin n := if m.2.2 then m.2.1 else m.1

/-- `pivot` -/
def pivotOf (m : Fin n × Fin n × Bool) : Fin n := if m.2.2 then m.1 else m.2.1

/-- `r = C[moved] - al*C[pivot]` with `al = G[a,b]`. -/
def hurVec (U : Mat n) (C : Fin n → Vec n) (m : Fin n × Fin n × Bool) : Vec n :=
  C (movedOf m) - adjGram U C m.1 m.2.1 • C (pivotOf m)

/-- The tests of `descend_adjacent` at the pair `(a, b)` and the direction `moved`:
```
        al = G[a,b]
        if al <= 0 or any(prec[a][r] and prec[r][b] for r in range(a+1, b)): continue
        ...
            r = C[moved] - al*C[pivot]
            if abs(r*beacon) < C[moved]*beacon:
```
(`WiggleAdj` also contains `a < b`, which holds on `adjMoves`; `prec[a][r] and prec[r][b]` forces
`a < r < b`, so the range restriction of `any` is automatic.) -/
def AdjTest (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) (m : Fin n × Fin n × Bool) : Prop :=
  0 < adjGram U C m.1 m.2.1 ∧ WiggleAdj (adjRel U C) m.1 m.2.1 ∧
    |ev ψ (hurVec U C m)| < ev ψ (C (movedOf m))

/-- The new family:
```
        rows = [C[i] for i in list(range(a)) + L + [a, b] + R + list(range(b+1, n))]
        p = a + len(L)
            ...
                v = normalize(r, beacon)
                rows[p], rows[p+1] = (v, C[a]) if moved == b else (C[b], v)
                return (a, b), matrix(rows)
```
-/
noncomputable def adjResult (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n)
    (m : Fin n × Fin n × Bool) : Fin n → Vec n := fun k =>
  if (k : ℕ) = wigPos U C m.1 m.2.1 then (if m.2.2 then normalize ψ (hurVec U C m) else C m.2.1)
  else if (k : ℕ) = wigPos U C m.1 m.2.1 + 1 then
    (if m.2.2 then C m.1 else normalize ψ (hurVec U C m))
  else C ((wigOrd U C m.1 m.2.1).getD k m.1)

noncomputable instance (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) (m : Fin n × Fin n × Bool) :
    Decidable (AdjTest U ψ C m) := Classical.dec _

/-- Sage:
```
def descend_adjacent(C, beacon, U):
    n = C.nrows(); G = C * U * C.T
    prec = ...
    for a, b in itertools.combinations(range(n), 2):
        ...
    return False
```
The first move of `adjMoves` that passes `AdjTest`, with the pair `(a, b)` and the new family;
`none` is `return False`. -/
noncomputable def adjStep (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) :
    Option ((Fin n × Fin n) × (Fin n → Vec n)) :=
  ((adjMoves n).find? fun m => decide (AdjTest U ψ C m)).map
    fun m => ((m.1, m.2.1), adjResult U ψ C m)

/-! ### The main loop, with and without the entry cap -/

/-- ```
    G = C_vectors * U * C_vectors.T
    ok = all(G[a,b] <= 0 for a in range(n) for b in range(a+1, n)) and
         certify(U, C_vectors, mmax) is not None
``` -/
noncomputable def adjFinal (U : Mat n) (C : Fin n → Vec n) (mmax : ℕ) : Bool :=
  decide (∀ a b : Fin n, a < b → adjGram U C a b ≤ 0) && (certify U (Matrix.of C) mmax).isSome

/-- All entries of the family have absolute value `≤ E`. -/
def EntriesLe (E : ℕ) (C : Fin n → Vec n) : Prop := ∀ i j, |C i j| ≤ (E : ℤ)

/-- The entry cap: `none` is the program as written (never fires); `some E` fires when some vector
has an entry of absolute value `> E`. -/
def CapHit : Option ℕ → (Fin n → Vec n) → Prop
  | none, _ => False
  | some E, C => ∃ i j, (E : ℤ) < |C i j|

/-- The state of the main loop: still running with the family `C`, or returned `b`. -/
inductive LoopState (n : ℕ) where
  | run (C : Fin n → Vec n)
  | done (b : Bool)

open Classical in
/-- One iteration of
```
    while True:
        if max(abs(x) for x in C_vectors.list()) > E: return False     # the patch (cap = some E)
        result = descend_adjacent(C_vectors, beacon, U)
        if print_reflections:
            print(result)
        if not result:
            break
        C_vectors = result[1]
    ...
    return ok
```
(the `break` followed by the final test is `done (adjFinal …)`). -/
noncomputable def loopBody (U : Mat n) (ψ : Fin n → ℝ) (cap : Option ℕ) (mmax : ℕ) :
    LoopState n → LoopState n
  | .run C =>
    if CapHit cap C then .done false
    else match adjStep U ψ C with
      | none => .done (adjFinal U C mmax)
      | some r => .run r.2
  | .done b => .done b

/-- The program (after `beacon_vector`) with cap `cap` returns `b`: the loop starts at the
normalized identity
```
    C_vectors = identity_matrix(n)
    for i in range(n):
        C_vectors[i] = normalize(C_vectors[i], beacon)
```
and reaches `done b`. -/
def AdjRunsTo (U : Mat n) (ψ : Fin n → ℝ) (cap : Option ℕ) (mmax : ℕ) (b : Bool) : Prop :=
  ∃ k, (loopBody U ψ cap mmax)^[k] (.run (initFamily ψ)) = .done b

/-- `is_mutation_acyclic_adj` as written (beacon `ψ`, `certify` window `mmax`) returns `b`. -/
def AdjReturns (U : Mat n) (ψ : Fin n → ℝ) (mmax : ℕ) (b : Bool) : Prop := AdjRunsTo U ψ none mmax b

/-- The patched program with entry cap `E` returns `b`. -/
def AdjReturnsCapped (U : Mat n) (ψ : Fin n → ℝ) (E mmax : ℕ) (b : Bool) : Prop :=
  AdjRunsTo U ψ (some E) mmax b

/-- `k` successful calls of `descend_adjacent` from `C`. -/
noncomputable def adjIter (U : Mat n) (ψ : Fin n → ℝ) : ℕ → (Fin n → Vec n) → Option (Fin n → Vec n)
  | 0, C => some C
  | k + 1, C => (adjStep U ψ C).bind fun r => adjIter U ψ k r.2

/-- The families held by the loop of the uncapped program. -/
def Visited (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) : Prop :=
  ∃ k, adjIter U ψ k (initFamily ψ) = some C

/-- The total height `Σ_i ψ(C_i)`. -/
noncomputable def totalHeight (ψ : Fin n → ℝ) (C : Fin n → Vec n) : ℝ := ∑ i, ev ψ (C i)

/-! ## Lemmas -/

/-! ### Sage's `prec` table -/

lemma adjGram_apply (U : Mat n) (C : Fin n → Vec n) (a b : Fin n) :
    adjGram U C a b = bil U (C a) (C b) := gram_rows_apply U C a b

lemma adjRel_eq (U : Mat n) (C : Fin n → Vec n) :
    adjRel U C = fun x y => bil U (C x) (C y) ≠ 0 := by
  funext x y; simp only [adjRel, adjGram_apply]

lemma adjPrec_eq (U : Mat n) (C : Fin n → Vec n) :
    adjPrec U C = Prec (fun x y => bil U (C x) (C y) ≠ 0) := by
  rw [adjPrec, adjRel_eq]

/-- The recurrence of Sage's dynamic programme holds for the precedence. -/
lemma prec_iff_rec {m : ℕ} (R : Fin m → Fin m → Prop) (a b : Fin m) :
    Prec R a b ↔ a < b ∧ (R a b ∨ ∃ r, a < r ∧ r < b ∧ Prec R a r ∧ Prec R r b) := by
  constructor
  · intro h
    refine ⟨Prec.lt h, ?_⟩
    cases h with
    | single h => exact Or.inl h.2
    | tail h1 h2 => exact Or.inr ⟨_, Prec.lt h1, h2.1, h1, Relation.TransGen.single h2⟩
  · rintro ⟨hab, h | ⟨r, -, -, h1, h2⟩⟩
    · exact Relation.TransGen.single ⟨hab, h⟩
    · exact h1.trans h2

/-- **Sage's `prec` table is the precedence.** Sage fills `prec[a][b]` (`a < b`) in an order in
which `prec[a][r]` (`r < b`) and `prec[r][b]` (`r > a`) are already final, so the table satisfies
the recurrence `T a b ↔ G[a,b] ≠ 0 ∨ ∃ r ∈ (a, b), T a r ∧ T r b`; every such table is `Prec`. -/
theorem dp_table_eq_prec {m : ℕ} (R : Fin m → Fin m → Prop) (T : Fin m → Fin m → Prop)
    (hT : ∀ a b, a < b → (T a b ↔ R a b ∨ ∃ r, a < r ∧ r < b ∧ T a r ∧ T r b)) :
    ∀ a b, a < b → (T a b ↔ Prec R a b) := by
  intro a b
  induction hd : (b : ℕ) - a using Nat.strong_induction_on generalizing a b with
  | _ d ih =>
    intro hab
    rw [hT a b hab, prec_iff_rec]
    have key : ∀ r, a < r → r < b → ((T a r ∧ T r b) ↔ (Prec R a r ∧ Prec R r b)) := by
      intro r har hrb
      have har' : (a : ℕ) < r := har
      have hrb' : (r : ℕ) < b := hrb
      rw [ih ((r : ℕ) - a) (by omega) a r rfl har, ih ((b : ℕ) - r) (by omega) r b rfl hrb]
    constructor
    · rintro (h | ⟨r, h1, h2, h3⟩)
      · exact ⟨hab, Or.inl h⟩
      · exact ⟨hab, Or.inr ⟨r, h1, h2, (key r h1 h2).1 h3⟩⟩
    · rintro ⟨-, h | ⟨r, h1, h2, h3⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨r, h1, h2, (key r h1 h2).2 h3⟩

/-! ### The machine -/

section Machine

variable {U : Mat n} {ψ : Fin n → ℝ} {cap : Option ℕ} {mmax : ℕ}

lemma iterate_done (U : Mat n) (ψ : Fin n → ℝ) (cap : Option ℕ) (mmax : ℕ) (b : Bool) (k : ℕ) :
    (loopBody U ψ cap mmax)^[k] (.done b) = .done b :=
  Function.iterate_fixed rfl k

lemma loopBody_capHit {C : Fin n → Vec n} (h : CapHit cap C) :
    loopBody U ψ cap mmax (.run C) = .done false := by
  simp only [loopBody, if_pos h]

lemma loopBody_none {C : Fin n → Vec n} (hc : ¬ CapHit cap C) (h : adjStep U ψ C = none) :
    loopBody U ψ cap mmax (.run C) = .done (adjFinal U C mmax) := by
  simp only [loopBody, if_neg hc, h]

lemma loopBody_some {C : Fin n → Vec n} {r : (Fin n × Fin n) × (Fin n → Vec n)}
    (hc : ¬ CapHit cap C) (h : adjStep U ψ C = some r) :
    loopBody U ψ cap mmax (.run C) = .run r.2 := by
  simp only [loopBody, if_neg hc, h]

lemma not_capHit_none (C : Fin n → Vec n) : ¬ CapHit none C := id

lemma capHit_some_iff (E : ℕ) (C : Fin n → Vec n) : CapHit (some E) C ↔ ¬ EntriesLe E C := by
  simp only [CapHit, EntriesLe, not_forall, not_le]

/-- The program is deterministic. -/
lemma AdjRunsTo.unique {b b' : Bool} (h1 : AdjRunsTo U ψ cap mmax b)
    (h2 : AdjRunsTo U ψ cap mmax b') : b = b' := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨k', hk'⟩ := h2
  wlog hle : k ≤ k' generalizing k k' b b'
  · exact (this k' hk' k hk (by omega)).symm
  obtain ⟨d, rfl⟩ : ∃ d, k' = d + k := ⟨k' - k, by omega⟩
  rw [Function.iterate_add_apply, hk, iterate_done] at hk'
  exact LoopState.done.inj hk'

/-- The run states of the uncapped machine are the families of `adjIter`. -/
lemma iterate_none_run :
    ∀ (k : ℕ) (C0 C : Fin n → Vec n),
      (loopBody U ψ none mmax)^[k] (.run C0) = .run C ↔ adjIter U ψ k C0 = some C
  | 0, C0, C => by
    simp only [Function.iterate_zero, id, adjIter, Option.some.injEq]
    exact ⟨fun h => LoopState.run.inj h, fun h => h ▸ rfl⟩
  | k + 1, C0, C => by
    rw [Function.iterate_succ_apply]
    cases h : adjStep U ψ C0 with
    | none =>
      rw [loopBody_none (not_capHit_none C0) h, iterate_done]
      simp [adjIter, h]
    | some r =>
      rw [loopBody_some (not_capHit_none C0) h, iterate_none_run k r.2 C]
      simp [adjIter, h]

/-- The uncapped machine stops exactly at the first family with no admissible move. -/
lemma iterate_none_done :
    ∀ (k : ℕ) (C0 : Fin n → Vec n) (b : Bool),
      (loopBody U ψ none mmax)^[k] (.run C0) = .done b →
        ∃ j C, adjIter U ψ j C0 = some C ∧ adjStep U ψ C = none ∧ adjFinal U C mmax = b
  | 0, C0, b, h => by simp at h
  | k + 1, C0, b, h => by
    rw [Function.iterate_succ_apply] at h
    cases hs : adjStep U ψ C0 with
    | none =>
      rw [loopBody_none (not_capHit_none C0) hs, iterate_done] at h
      exact ⟨0, C0, rfl, hs, LoopState.done.inj h⟩
    | some r =>
      rw [loopBody_some (not_capHit_none C0) hs] at h
      obtain ⟨j, C, h1, h2, h3⟩ := iterate_none_done k r.2 b h
      exact ⟨j + 1, C, by simp [adjIter, hs, h1], h2, h3⟩

/-- **The uncapped program returns `b`** iff the loop exits (`descend_adjacent` returns `False`)
at a visited family `C` with final test `b`. -/
theorem adjReturns_iff {b : Bool} :
    AdjReturns U ψ mmax b ↔
      ∃ C, Visited U ψ C ∧ adjStep U ψ C = none ∧ adjFinal U C mmax = b := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, C, h1, h2, h3⟩ := iterate_none_done k _ b hk
    exact ⟨C, ⟨j, h1⟩, h2, h3⟩
  · rintro ⟨C, ⟨j, hj⟩, h2, h3⟩
    refine ⟨j + 1, ?_⟩
    rw [Function.iterate_succ_apply', (iterate_none_run j _ C).2 hj,
      loopBody_none (not_capHit_none C) h2, h3]

end Machine

/-! ### The wiggle reordering is a permutation and a linear extension -/

section Wiggle

variable {U : Mat n} {C : Fin n → Vec n} {a b : Fin n}

/-- The relation that holds between any two terms of `wigOrd` in their order: distinct, and the
later one does not precede the earlier one. -/
def OrdOK (U : Mat n) (C : Fin n → Vec n) (x y : Fin n) : Prop := x ≠ y ∧ ¬ adjPrec U C y x

lemma ordOK_of_lt {x y : Fin n} (h : x < y) : OrdOK U C x y :=
  ⟨ne_of_lt h, fun hp => lt_asymm h (Prec.lt hp)⟩

lemma mem_lList {x : Fin n} : x ∈ lList U C a b ↔ a < x ∧ x < b ∧ adjPrec U C x b := by
  simp [lList]

lemma mem_rList {x : Fin n} : x ∈ rList U C a b ↔ a < x ∧ x < b ∧ ¬ adjPrec U C x b := by
  simp [rList]

lemma filter_lt_pairwise (p : Fin n → Bool) :
    ((List.finRange n).filter p).Pairwise (OrdOK U C) :=
  ((List.pairwise_lt_finRange n).filter p).imp ordOK_of_lt

lemma wigOrd_eq (U : Mat n) (C : Fin n → Vec n) (a b : Fin n) :
    wigOrd U C a b = (List.finRange n).filter (fun x => decide (x < a)) ++
      (lList U C a b ++ (a :: b :: (rList U C a b ++
        (List.finRange n).filter (fun x => decide (b < x))))) := by
  simp [wigOrd, List.append_assoc]

/-- `wigOrd` lists distinct vertices, and never puts a vertex after one it precedes. -/
lemma wigOrd_pairwise (hw : WiggleAdj (adjRel U C) a b) :
    (wigOrd U C a b).Pairwise (OrdOK U C) := by
  have hab := hw.1
  rw [wigOrd_eq]
  refine List.pairwise_append.2 ⟨filter_lt_pairwise _, ?_, ?_⟩
  · refine List.pairwise_append.2 ⟨filter_lt_pairwise _, ?_, ?_⟩
    · refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, ?_⟩⟩
      · intro y hy
        simp only [List.mem_cons, List.mem_append, mem_rList, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq] at hy
        rcases hy with rfl | ⟨h1, -⟩ | h1
        · exact ordOK_of_lt hab
        · exact ordOK_of_lt h1
        · exact ordOK_of_lt (hab.trans h1)
      · intro y hy
        simp only [List.mem_append, mem_rList, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq] at hy
        rcases hy with ⟨-, h2, h3⟩ | h1
        · exact ⟨(ne_of_lt h2).symm, h3⟩
        · exact ordOK_of_lt h1
      · exact List.pairwise_append.2 ⟨filter_lt_pairwise _, filter_lt_pairwise _, fun x hx y hy => by
          rw [mem_rList] at hx
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hy
          exact ordOK_of_lt (hx.2.1.trans hy)⟩
    · intro x hx y hy
      rw [mem_lList] at hx
      obtain ⟨hax, hxb, hxP⟩ := hx
      simp only [List.mem_cons, List.mem_append, mem_rList, List.mem_filter, List.mem_finRange,
        true_and, decide_eq_true_eq] at hy
      rcases hy with rfl | rfl | ⟨-, -, hyP⟩ | hy
      · exact ⟨(ne_of_lt hax).symm, fun hp => hw.2 ⟨x, hp, hxP⟩⟩
      · exact ordOK_of_lt hxb
      · exact ⟨fun e => hyP (e ▸ hxP), fun hp => hyP (hp.trans hxP)⟩
      · exact ordOK_of_lt (hxb.trans hy)
  · intro x hx y hy
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
    simp only [List.mem_append, mem_lList, List.mem_cons, mem_rList, List.mem_filter,
      List.mem_finRange, true_and, decide_eq_true_eq] at hy
    rcases hy with ⟨h1, -⟩ | rfl | rfl | ⟨h1, -⟩ | h1
    · exact ordOK_of_lt (hx.trans h1)
    · exact ordOK_of_lt hx
    · exact ordOK_of_lt (hx.trans hab)
    · exact ordOK_of_lt (hx.trans h1)
    · exact ordOK_of_lt (hx.trans (hab.trans h1))

/-- `wigOrd` lists every vertex. -/
lemma mem_wigOrd (hab : a < b) (x : Fin n) : x ∈ wigOrd U C a b := by
  rw [wigOrd_eq]
  simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    mem_lList, List.mem_cons, mem_rList]
  rcases lt_trichotomy x a with h | rfl | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl rfl))
  rcases lt_trichotomy x b with h' | rfl | h'
  · by_cases hP : adjPrec U C x b
    · exact Or.inr (Or.inl ⟨h, h', hP⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h', hP⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))

lemma length_filter_lt (a : Fin n) :
    ((List.finRange n).filter (fun x => decide (x < a))).length = a := by
  have h := List.toFinset_card_of_nodup ((List.nodup_finRange n).filter (fun x => decide (x < a)))
  rw [← h, List.toFinset_filter, List.toFinset_finRange]
  have : (Finset.univ.filter fun x : Fin n => decide (x < a) = true) = Finset.Iio a := by
    ext x; simp
  rw [this, Fin.card_Iio]

/-- **The wiggle reordering.** For a wiggle-adjacent pair `a < b`, `wigOrd` is `List.ofFn π` for
a permutation `π` with `a` at position `p = wigPos` and `b` at `p + 1`, and `π` is a linear
extension of the precedence (`x ≺ y` implies `π⁻¹ x < π⁻¹ y`). -/
theorem wigOrd_perm (hw : WiggleAdj (adjRel U C) a b) :
    ∃ (π : Equiv.Perm (Fin n)) (hp : wigPos U C a b + 1 < n), List.ofFn π = wigOrd U C a b ∧
      π ⟨wigPos U C a b, by omega⟩ = a ∧ π ⟨wigPos U C a b + 1, hp⟩ = b ∧
      ∀ x y, adjPrec U C x y → π.symm x < π.symm y := by
  have hab := hw.1
  have hpw := wigOrd_pairwise hw
  obtain ⟨π, hπ⟩ := exists_perm_ofFn (hpw.imp fun h => h.1) (mem_wigOrd hab)
  have hlen : (wigOrd U C a b).length = n := by rw [← hπ, List.length_ofFn]
  have heq : wigOrd U C a b = ((List.finRange n).filter (fun x => decide (x < a)) ++
      lList U C a b) ++ a :: (b :: (rList U C a b ++
        (List.finRange n).filter (fun x => decide (b < x)))) := by
    rw [wigOrd_eq, List.append_assoc]
  have heq' : wigOrd U C a b = ((List.finRange n).filter (fun x => decide (x < a)) ++
      lList U C a b ++ [a]) ++ b :: (rList U C a b ++
        (List.finRange n).filter (fun x => decide (b < x))) := by
    rw [heq]; simp
  have hl1 : ((List.finRange n).filter (fun x => decide (x < a)) ++ lList U C a b).length =
      wigPos U C a b := by
    rw [List.length_append, length_filter_lt]; rfl
  have hl2 : ((List.finRange n).filter (fun x => decide (x < a)) ++ lList U C a b ++
      [a]).length = wigPos U C a b + 1 := by
    rw [List.length_append, hl1]; rfl
  have hp : wigPos U C a b + 1 < n := by
    have := congrArg List.length heq'
    rw [List.length_append, hl2, List.length_cons, hlen] at this
    omega
  have hget : ∀ (i : ℕ) (hi : i < n), π ⟨i, hi⟩ = (wigOrd U C a b)[i]'(by omega) := by
    intro i hi
    have := List.getElem_ofFn (f := π) (i := i) (by simpa using hi)
    rw [← this]
    exact List.getElem_of_eq hπ _
  refine ⟨π, hp, hπ, ?_, ?_, ?_⟩
  · rw [hget]; exact List.getElem_of_append heq hl1
  · rw [hget]; exact List.getElem_of_append heq' hl2
  · intro x y hxy
    rw [← hπ, List.pairwise_ofFn] at hpw
    by_contra hc
    rcases lt_or_eq_of_le (not_lt.1 hc) with h | h
    · have := hpw h
      simp only [Equiv.apply_symm_apply] at this
      exact this.2 hxy
    · have := π.symm.injective h
      subst this
      exact lt_irrefl _ (Prec.lt hxy)

lemma getD_wigOrd {π : Equiv.Perm (Fin n)} (hπ : List.ofFn π = wigOrd U C a b) (k : Fin n)
    (d : Fin n) : (wigOrd U C a b).getD k d = π k := by
  have hk : (k : ℕ) < (wigOrd U C a b).length := by rw [← hπ, List.length_ofFn]; exact k.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have := List.getElem_ofFn (f := π) (i := k) (by simp)
  rw [← List.getElem_of_eq hπ (by simp), this]

end Wiggle

/-! ### The new family, in the form of `AdjDescent.Moves` -/

section Result

variable {U : Mat n} {ψ : Fin n → ℝ} {C : Fin n → Vec n} {a b : Fin n}

lemma hurVec_true : hurVec U C (a, b, true) = C b - adjGram U C a b • C a := rfl

lemma hurVec_false : hurVec U C (a, b, false) = C a - adjGram U C a b • C b := rfl

/-- The result of the move `(moved, pivot) = (b, a)`: the family reordered by `π`, then
`(x, y) ↦ (normalize(y - α x), x)` at positions `p, p + 1` (the form of `fwd_result_eq`). -/
lemma adjResult_true {π : Equiv.Perm (Fin n)} (hπ : List.ofFn π = wigOrd U C a b)
    (hp : wigPos U C a b + 1 < n) (hpa : π ⟨wigPos U C a b, by omega⟩ = a) :
    adjResult U ψ C (a, b, true) =
      Function.update ((C ∘ π) ∘ Equiv.swap (⟨wigPos U C a b, by omega⟩ : Fin n)
        ⟨wigPos U C a b + 1, hp⟩) ⟨wigPos U C a b, by omega⟩
        (normalize ψ (C b - adjGram U C a b • C a)) := by
  funext k
  by_cases h1 : (k : ℕ) = wigPos U C a b
  · have hk : k = ⟨wigPos U C a b, by omega⟩ := Fin.ext h1
    rw [hk, Function.update_self]
    simp only [adjResult, ite_true]; rfl
  · have hk : k ≠ ⟨wigPos U C a b, by omega⟩ := fun e => h1 (by rw [e])
    by_cases h2 : (k : ℕ) = wigPos U C a b + 1
    · have hk2 : k = ⟨wigPos U C a b + 1, hp⟩ := Fin.ext h2
      rw [Function.update_of_ne hk, hk2, Function.comp_apply, Function.comp_apply,
        Equiv.swap_apply_right, hpa]
      simp only [adjResult, ite_true, Nat.succ_ne_self, ite_false]
    · have hk2 : k ≠ ⟨wigPos U C a b + 1, hp⟩ := fun e => h2 (by rw [e])
      rw [Function.update_of_ne hk, Function.comp_apply, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hk hk2]
      simp only [adjResult]
      rw [if_neg h1, if_neg h2, getD_wigOrd hπ]

/-- The result of the move `(moved, pivot) = (a, b)`: the family reordered by `π`, then
`(x, y) ↦ (y, normalize(x - α y))` at positions `p, p + 1` (the form of `bwd_result_eq`). -/
lemma adjResult_false {π : Equiv.Perm (Fin n)} (hπ : List.ofFn π = wigOrd U C a b)
    (hp : wigPos U C a b + 1 < n) (hpb : π ⟨wigPos U C a b + 1, hp⟩ = b) :
    adjResult U ψ C (a, b, false) =
      Function.update ((C ∘ π) ∘ Equiv.swap (⟨wigPos U C a b, by omega⟩ : Fin n)
        ⟨wigPos U C a b + 1, hp⟩) ⟨wigPos U C a b + 1, hp⟩
        (normalize ψ (C a - adjGram U C a b • C b)) := by
  funext k
  by_cases h1 : (k : ℕ) = wigPos U C a b
  · have hk : k = ⟨wigPos U C a b, by omega⟩ := Fin.ext h1
    rw [hk, Function.update_of_ne (by simp), Function.comp_apply, Function.comp_apply,
      Equiv.swap_apply_left, hpb]
    simp only [adjResult, ite_true, ite_false, Bool.false_eq_true]
  · by_cases h2 : (k : ℕ) = wigPos U C a b + 1
    · have hk2 : k = ⟨wigPos U C a b + 1, hp⟩ := Fin.ext h2
      rw [hk2, Function.update_self]
      simp only [adjResult, ite_true, ite_false, Bool.false_eq_true, Nat.succ_ne_self]; rfl
    · have hk : k ≠ ⟨wigPos U C a b, by omega⟩ := fun e => h1 (by rw [e])
      have hk2 : k ≠ ⟨wigPos U C a b + 1, hp⟩ := fun e => h2 (by rw [e])
      rw [Function.update_of_ne hk2, Function.comp_apply, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hk hk2]
      simp only [adjResult]
      rw [if_neg h1, if_neg h2, getD_wigOrd hπ]

lemma adjStep_eq_some {r : (Fin n × Fin n) × (Fin n → Vec n)} (h : adjStep U ψ C = some r) :
    ∃ m, AdjTest U ψ C m ∧ r = ((m.1, m.2.1), adjResult U ψ C m) := by
  unfold adjStep at h
  obtain ⟨m, hm, hme⟩ := Option.map_eq_some_iff.1 h
  have hm' := List.find?_some hm
  exact ⟨m, of_decide_eq_true hm', hme.symm⟩

lemma mem_adjMoves {m : Fin n × Fin n × Bool} : m ∈ adjMoves n ↔ m.1 < m.2.1 := by
  obtain ⟨a, b, d⟩ := m
  cases d <;> simp [adjMoves]

/-- The order of `adjMoves`: the pairs in `itertools.combinations` order (lexicographic), and for
one pair the direction `moved = b` before `moved = a`. -/
def MoveLt (m m' : Fin n × Fin n × Bool) : Prop :=
  m.1 < m'.1 ∨ (m.1 = m'.1 ∧ m.2.1 < m'.2.1) ∨
    (m.1 = m'.1 ∧ m.2.1 = m'.2.1 ∧ m.2.2 = true ∧ m'.2.2 = false)

lemma moveLt_asymm {m m' : Fin n × Fin n × Bool} (h : MoveLt m m') : ¬ MoveLt m' m := by
  simp only [MoveLt, Fin.lt_def, Fin.ext_iff] at h ⊢
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ <;>
    rintro (h' | ⟨h1', h2'⟩ | ⟨h1', h2', h3', h4'⟩) <;> first | omega | simp_all

lemma moveLt_irrefl (m : Fin n × Fin n × Bool) : ¬ MoveLt m m := fun h => moveLt_asymm h h

lemma adjMoves_pairwise (n : ℕ) : (adjMoves n).Pairwise MoveLt := by
  unfold adjMoves
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun b _ => ?_, ?_⟩
    · simp [MoveLt]
    · refine ((List.pairwise_lt_finRange n).filter _).imp fun {b b'} h => ?_
      intro x hx y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact Or.inr (Or.inl ⟨rfl, h⟩)
  · refine (List.pairwise_lt_finRange n).imp fun {a a'} h => ?_
    intro x hx y hy
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    obtain ⟨b, -, hx⟩ := hx
    obtain ⟨b', -, hy⟩ := hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact Or.inl h

lemma find?_adjMoves_eq_some {p : Fin n × Fin n × Bool → Bool} {m : Fin n × Fin n × Bool} :
    (adjMoves n).find? p = some m ↔
      m ∈ adjMoves n ∧ p m = true ∧ ∀ m', m' ∈ adjMoves n → MoveLt m' m → p m' = false := by
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hm, as, bs, hl, has⟩
    refine ⟨by rw [hl]; simp, hm, fun m' hm' hlt => ?_⟩
    have hpw := adjMoves_pairwise n
    rw [hl] at hm' hpw
    rw [List.pairwise_append, List.pairwise_cons] at hpw
    rcases List.mem_append.1 hm' with h | h
    · simpa using has m' h
    · rcases List.mem_cons.1 h with rfl | h
      · exact absurd hlt (moveLt_irrefl _)
      · exact absurd hlt (moveLt_asymm (hpw.2.1.1 m' h))
  · rintro ⟨hmem, hm, hmin⟩
    obtain ⟨as, bs, hl⟩ := List.append_of_mem hmem
    refine ⟨hm, as, bs, hl, fun m' hm' => ?_⟩
    have hpw := adjMoves_pairwise n
    rw [hl, List.pairwise_append] at hpw
    have hmem' : m' ∈ adjMoves n := by rw [hl]; exact List.mem_append_left _ hm'
    simp [hmin m' hmem' (hpw.2.2 m' hm' m List.mem_cons_self)]

/-- **`descend_adjacent` takes the first admissible move in Sage's order**: it returns the pair
`(a, b)` and the family `C'` iff some direction `d` passes the tests at `(a, b)`, no earlier move
(earlier pair in `itertools.combinations` order, or the same pair with `moved = b` before
`moved = a`) passes them, and `C'` is the family `adjResult` of that move. -/
theorem adjStep_eq_some_iff {a b : Fin n} {C' : Fin n → Vec n} :
    adjStep U ψ C = some ((a, b), C') ↔
      ∃ d : Bool, AdjTest U ψ C (a, b, d) ∧ (∀ m, MoveLt m (a, b, d) → ¬ AdjTest U ψ C m) ∧
        C' = adjResult U ψ C (a, b, d) := by
  unfold adjStep
  constructor
  · intro h
    obtain ⟨⟨a', b', d⟩, hm, hme⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at hme
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hme
    obtain ⟨-, ht, hmin⟩ := find?_adjMoves_eq_some.1 hm
    refine ⟨d, of_decide_eq_true ht, fun m hlt hm' => ?_, rfl⟩
    have := hmin m (mem_adjMoves.2 hm'.2.1.1) hlt
    simp [hm'] at this
  · rintro ⟨d, ht, hmin, rfl⟩
    rw [Option.map_eq_some_iff]
    refine ⟨(a, b, d), find?_adjMoves_eq_some.2 ⟨mem_adjMoves.2 ht.2.1.1, decide_eq_true ht,
      fun m _ hlt => ?_⟩, rfl⟩
    simpa using hmin m hlt

/-- **`descend_adjacent` returns `False` iff no move is admissible.** -/
theorem adjStep_eq_none_iff : adjStep U ψ C = none ↔ ∀ m, ¬ AdjTest U ψ C m := by
  unfold adjStep
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h m hm
    exact h m (mem_adjMoves.2 hm.2.1.1) (decide_eq_true hm)
  · intro h m _ hm
    exact h m (of_decide_eq_true hm)

/-! ### The total height strictly decreases -/

lemma totalHeight_update_swap (π : Equiv.Perm (Fin n)) (i j k : Fin n) (v : Vec n) :
    totalHeight ψ (Function.update ((C ∘ π) ∘ Equiv.swap i j) k v) =
      totalHeight ψ C - ev ψ (C (π (Equiv.swap i j k))) + ev ψ v := by
  set F : Fin n → ℝ := fun x => ev ψ (((C ∘ π) ∘ Equiv.swap i j) x) with hF
  have h1 : ∀ x, ev ψ (Function.update ((C ∘ π) ∘ Equiv.swap i j) k v x) =
      Function.update F k (ev ψ v) x := fun x =>
    Function.apply_update (fun _ w => ev ψ w) _ k v x
  have h2 : ∑ x, F x = totalHeight ψ C := by
    simp only [hF, totalHeight, Function.comp_apply]
    rw [Equiv.sum_comp (Equiv.swap i j) (fun x => ev ψ (C (π x))),
      Equiv.sum_comp π (fun x => ev ψ (C x))]
  have h3 := Finset.sum_update_of_mem (Finset.mem_univ k) F (ev ψ v)
  have h4 := Finset.sum_eq_sum_diff_singleton_add (Finset.mem_univ k) F
  have h5 : F k = ev ψ (C (π (Equiv.swap i j k))) := rfl
  unfold totalHeight at h2 ⊢
  simp only [h1]
  rw [h3]
  linarith

/-- **Each step of `descend_adjacent` strictly lowers the total height** (for every `U` and `ψ`:
the moved vector is replaced by one of smaller height, the others are reordered). -/
theorem totalHeight_adjStep {r : (Fin n × Fin n) × (Fin n → Vec n)} (h : adjStep U ψ C = some r) :
    totalHeight ψ r.2 < totalHeight ψ C := by
  obtain ⟨⟨a, b, d⟩, ⟨-, hw, hdec⟩, rfl⟩ := adjStep_eq_some h
  dsimp only at hw hdec
  obtain ⟨π, hp, hπ, hpa, hpb, -⟩ := wigOrd_perm hw
  cases d with
  | true =>
    change |ev ψ (C b - adjGram U C a b • C a)| < ev ψ (C b) at hdec
    simp only
    rw [adjResult_true hπ hp hpa, totalHeight_update_swap, Equiv.swap_apply_left, hpb,
      ev_normalize]
    linarith
  | false =>
    change |ev ψ (C a - adjGram U C a b • C b)| < ev ψ (C a) at hdec
    simp only
    rw [adjResult_false hπ hp hpb, totalHeight_update_swap, Equiv.swap_apply_right, hpa,
      ev_normalize]
    linarith

end Result

/-! ### Halting of the capped program -/

/-- There are finitely many families with all entries `≤ E` in absolute value. -/
lemma entriesLe_finite (E : ℕ) : {C : Fin n → Vec n | EntriesLe E C}.Finite := by
  have h : (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n =>
      Set.Icc (-(E : ℤ)) E).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine h.subset fun C hC => ?_
  simp only [Set.mem_univ_pi, Set.mem_Icc]
  intro i j
  exact abs_le.1 (hC i j)

/-- **Halting** (for every input). For every integer matrix `U`, every beacon `ψ`, every cap `E`
and every window `mmax`, the patched program returns. Proof: while the cap does not fire, the
loop holds families with entries `≤ E`, of which there are finitely many; the total height
strictly decreases along the loop, so no family repeats. -/
theorem adj_capped_halts (U : Mat n) (ψ : Fin n → ℝ) (E mmax : ℕ) :
    ∃ b, AdjReturnsCapped U ψ E mmax b := by
  by_contra hno
  push Not at hno
  set f := loopBody U ψ (some E) mmax with hf
  have hrun : ∀ k, ∃ C, f^[k] (.run (initFamily ψ)) = .run C := by
    intro k
    cases h : f^[k] (.run (initFamily ψ)) with
    | run C => exact ⟨C, rfl⟩
    | done b => exact absurd (⟨k, h⟩ : AdjRunsTo U ψ (some E) mmax b) (hno b)
  choose Cs hCs using hrun
  have hstep : ∀ k, EntriesLe E (Cs k) ∧
      ∃ r, adjStep U ψ (Cs k) = some r ∧ r.2 = Cs (k + 1) := by
    intro k
    have h1 := hCs (k + 1)
    rw [Function.iterate_succ_apply', hCs k] at h1
    by_cases hc : CapHit (some E) (Cs k)
    · rw [hf, loopBody_capHit hc] at h1; cases h1
    · refine ⟨by rwa [capHit_some_iff, not_not] at hc, ?_⟩
      cases ha : adjStep U ψ (Cs k) with
      | none => rw [hf, loopBody_none hc ha] at h1; cases h1
      | some r => rw [hf, loopBody_some hc ha] at h1; exact ⟨r, rfl, LoopState.run.inj h1⟩
  have hanti : StrictAnti fun k => totalHeight ψ (Cs k) := by
    refine strictAnti_nat_of_succ_lt fun k => ?_
    obtain ⟨-, r, hr, hr2⟩ := hstep k
    rw [← hr2]; exact totalHeight_adjStep hr
  have hinj : Function.Injective Cs := fun i j h => hanti.injective (congrArg (totalHeight ψ) h)
  exact Set.infinite_of_injective_forall_mem hinj (fun k => (hstep k).1) (entriesLe_finite E)

/-! ### Answer preservation -/

section Preserve

variable {U : Mat n} {ψ : Fin n → ℝ}

/-- If every visited family has entries `≤ E`, the capped and uncapped loops agree at every
iteration. -/
theorem capped_iterate_eq {E : ℕ} (hE : ∀ C, Visited U ψ C → EntriesLe E C) (mmax : ℕ) :
    ∀ k, (loopBody U ψ (some E) mmax)^[k] (.run (initFamily ψ)) =
      (loopBody U ψ none mmax)^[k] (.run (initFamily ψ))
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', capped_iterate_eq hE mmax k]
    cases h : (loopBody U ψ none mmax)^[k] (.run (initFamily ψ)) with
    | done b => rfl
    | run C =>
      have hv : Visited U ψ C := ⟨k, (iterate_none_run k _ C).1 h⟩
      have hc : ¬ CapHit (some E) C := by rw [capHit_some_iff, not_not]; exact hE C hv
      cases ha : adjStep U ψ C with
      | none => rw [loopBody_none hc ha, loopBody_none (not_capHit_none C) ha]
      | some r => rw [loopBody_some hc ha, loopBody_some (not_capHit_none C) ha]

/-- **Answer preservation.** If every family visited by the uncapped program has entries `≤ E`,
the capped program returns `b` iff the uncapped one does. -/
theorem adjReturnsCapped_iff_of_bounded {E mmax : ℕ} (hE : ∀ C, Visited U ψ C → EntriesLe E C)
    {b : Bool} : AdjReturnsCapped U ψ E mmax b ↔ AdjReturns U ψ mmax b := by
  unfold AdjReturnsCapped AdjReturns AdjRunsTo
  simp only [capped_iterate_eq hE mmax]

/-- Under the same hypothesis the uncapped program halts. -/
theorem adjReturns_exists_of_bounded {E : ℕ} (hE : ∀ C, Visited U ψ C → EntriesLe E C)
    (mmax : ℕ) : ∃ b, AdjReturns U ψ mmax b := by
  obtain ⟨b, hb⟩ := adj_capped_halts U ψ E mmax
  exact ⟨b, (adjReturnsCapped_iff_of_bounded hE).1 hb⟩

/-- **Answer preservation** (the form of the task): if the uncapped program returns `b` and every
family along its run has entries `≤ E`, the capped program returns `b`. -/
theorem adjReturnsCapped_of_adjReturns {E mmax : ℕ} {b : Bool} (h : AdjReturns U ψ mmax b)
    (hE : ∀ C, Visited U ψ C → EntriesLe E C) : AdjReturnsCapped U ψ E mmax b :=
  (adjReturnsCapped_iff_of_bounded hE).2 h

/-- The capped loop either agrees with the uncapped one or has returned `False`. -/
lemma capped_sim (E mmax : ℕ) : ∀ k,
    (loopBody U ψ (some E) mmax)^[k] (.run (initFamily ψ)) =
        (loopBody U ψ none mmax)^[k] (.run (initFamily ψ)) ∨
      (loopBody U ψ (some E) mmax)^[k] (.run (initFamily ψ)) = .done false
  | 0 => Or.inl rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rcases capped_sim E mmax k with h | h
    · rw [h]
      cases h' : (loopBody U ψ none mmax)^[k] (.run (initFamily ψ)) with
      | done b => exact Or.inl rfl
      | run C =>
        by_cases hc : CapHit (some E) C
        · exact Or.inr (loopBody_capHit hc)
        · left
          cases ha : adjStep U ψ C with
          | none => rw [loopBody_none hc ha, loopBody_none (not_capHit_none C) ha]
          | some r => rw [loopBody_some hc ha, loopBody_some (not_capHit_none C) ha]
    · rw [h]; exact Or.inr rfl

/-- The capped program answers `False` or what the uncapped program answers. -/
theorem capped_false_or {E mmax : ℕ} {b : Bool} (h : AdjReturnsCapped U ψ E mmax b) :
    b = false ∨ AdjReturns U ψ mmax b := by
  obtain ⟨k, hk⟩ := h
  rcases capped_sim E mmax k with h' | h'
  · exact Or.inr ⟨k, h'.symm.trans hk⟩
  · rw [h'] at hk; exact Or.inl (LoopState.done.inj hk).symm

/-- **A capped `True` is an uncapped `True`.** -/
theorem adjReturns_of_capped_true {E mmax : ℕ} (h : AdjReturnsCapped U ψ E mmax true) :
    AdjReturns U ψ mmax true := by
  rcases capped_false_or h with h' | h'
  · exact absurd h' (by decide)
  · exact h'

end Preserve

/-! ### Faithfulness: the steps are steps of `AdjDescent` -/

section Faithful

variable {U : Mat n} {ψ : Fin n → ℝ} {C : Fin n → Vec n}

/-- **Every step of `descend_adjacent` is an `AStep`** of `AdjDescent` (reordering by the linear
extension `wigOrd` of the precedence, then `σ_p` for `moved = b` or `σ_p⁻¹` for `moved = a`,
then `normalize`), when the Gram matrix of the current family is upper unitriangular. -/
theorem adjStep_astep (hΓ : IsUnitri (gram U C)) {r : (Fin n × Fin n) × (Fin n → Vec n)}
    (h : adjStep U ψ C = some r) : AStep U ψ C r.2 := by
  obtain ⟨⟨a, b, d⟩, ⟨hα, hw, hdec⟩, rfl⟩ := adjStep_eq_some h
  dsimp only at hα hw hdec
  obtain ⟨π, hp, hπ, hpa, hpb, hlin⟩ := wigOrd_perm hw
  have hπU : IsUnitri (gram U (C ∘ π)) := by
    refine (isUnitri_comp_iff hΓ π).2 fun x y hxy => hlin x y ?_
    rwa [adjPrec_eq]
  have hlow : bil U ((C ∘ π) ⟨wigPos U C a b + 1, hp⟩) ((C ∘ π) ⟨wigPos U C a b, by omega⟩) = 0 := by
    simpa using hπU.lower ⟨wigPos U C a b + 1, hp⟩ ⟨wigPos U C a b, by omega⟩
      (Fin.lt_def.2 (by simp))
  have hα' : 0 < bil U (C (π ⟨wigPos U C a b, by omega⟩)) (C (π ⟨wigPos U C a b + 1, hp⟩)) := by
    rw [hpa, hpb, ← adjGram_apply]; exact hα
  simp only
  cases d with
  | true =>
    change |ev ψ (C b - adjGram U C a b • C a)| < ev ψ (C b) at hdec
    rw [adjGram_apply] at hdec
    have hd : |ev ψ (ST.hurwitz (U + Uᵀ) (true, wigPos U C a b) (C ∘ π)
        ⟨wigPos U C a b, by omega⟩)| < ev ψ (C (π ⟨wigPos U C a b + 1, hp⟩)) := by
      rw [hurwitz_true_apply U (C ∘ π) hp hlow]
      simp only [Function.comp_apply, hpa, hpb]
      exact hdec
    have hs := AStep.fwd C π hπU _ hp hα' hd
    rw [fwd_result_eq U ψ (C ∘ π) hp hlow] at hs
    simp only [Function.comp_apply, hpa, hpb] at hs
    rw [adjResult_true hπ hp hpa, adjGram_apply]
    exact hs
  | false =>
    change |ev ψ (C a - adjGram U C a b • C b)| < ev ψ (C a) at hdec
    rw [adjGram_apply] at hdec
    have hd : |ev ψ (ST.hurwitz (U + Uᵀ) (false, wigPos U C a b) (C ∘ π)
        ⟨wigPos U C a b + 1, hp⟩)| < ev ψ (C (π ⟨wigPos U C a b, by omega⟩)) := by
      rw [hurwitz_false_apply U (C ∘ π) hp hlow]
      simp only [Function.comp_apply, hpa, hpb]
      exact hdec
    have hs := AStep.bwd C π hπU _ hp hα' hd
    rw [bwd_result_eq U ψ (C ∘ π) hp hlow] at hs
    simp only [Function.comp_apply, hpa, hpb] at hs
    rw [adjResult_false hπ hp hpb, adjGram_apply]
    exact hs

/-- The pair at consecutive positions of a reordering that keeps the Gram matrix upper
unitriangular is wiggle-adjacent when its pairing is positive. -/
lemma wiggleAdj_of_consecutive (hΓ : IsUnitri (gram U C)) {π : Equiv.Perm (Fin n)}
    (hπ : IsUnitri (gram U (C ∘ π))) {p : ℕ} (hp : p + 1 < n)
    (hα : 0 < bil U (C (π ⟨p, by omega⟩)) (C (π ⟨p + 1, hp⟩))) :
    WiggleAdj (adjRel U C) (π ⟨p, by omega⟩) (π ⟨p + 1, hp⟩) := by
  have hlin := (isUnitri_comp_iff hΓ π).1 hπ
  refine ⟨?_, ?_⟩
  · rcases lt_trichotomy (π ⟨p, by omega⟩) (π ⟨p + 1, hp⟩) with h | h | h
    · exact h
    · exact absurd (π.injective h) (by simp [Fin.ext_iff])
    · have := hΓ.lower _ _ h
      rw [gram_apply] at this
      omega
  · rintro ⟨r, h1, h2⟩
    rw [adjRel_eq] at h1 h2
    have e1 := hlin _ _ h1
    have e2 := hlin _ _ h2
    simp only [Equiv.symm_apply_apply] at e1 e2
    have e1' := Fin.lt_def.1 e1
    have e2' := Fin.lt_def.1 e2
    simp only at e1' e2'
    omega

/-- **`descend_adjacent` returns `False` iff there is no `AStep`** (for a family with upper
unitriangular Gram matrix): `AStep` allows any reordering and any consecutive pair, but a
height-lowering move at consecutive positions of such a reordering is a move on a
wiggle-adjacent pair, which `descend_adjacent` tries. -/
theorem adjStep_none_iff (hΓ : IsUnitri (gram U C)) :
    adjStep U ψ C = none ↔ ∀ Γ', ¬ AStep U ψ C Γ' := by
  constructor
  · intro h Γ' hs
    rw [adjStep_eq_none_iff] at h
    cases hs with
    | fwd π hπ p hp hα hdec =>
      have hlow : bil U ((C ∘ π) ⟨p + 1, hp⟩) ((C ∘ π) ⟨p, by omega⟩) = 0 := by
        simpa using hπ.lower ⟨p + 1, hp⟩ ⟨p, by omega⟩ (Fin.lt_def.2 (by simp))
      rw [hurwitz_true_apply U (C ∘ π) hp hlow] at hdec
      simp only [Function.comp_apply] at hdec
      refine h (π ⟨p, by omega⟩, π ⟨p + 1, hp⟩, true)
        ⟨by rw [adjGram_apply]; exact hα, wiggleAdj_of_consecutive hΓ hπ hp hα, ?_⟩
      change |ev ψ (C (π ⟨p + 1, hp⟩) - adjGram U C _ _ • C (π ⟨p, by omega⟩))| <
        ev ψ (C (π ⟨p + 1, hp⟩))
      rw [adjGram_apply]; exact hdec
    | bwd π hπ p hp hα hdec =>
      have hlow : bil U ((C ∘ π) ⟨p + 1, hp⟩) ((C ∘ π) ⟨p, by omega⟩) = 0 := by
        simpa using hπ.lower ⟨p + 1, hp⟩ ⟨p, by omega⟩ (Fin.lt_def.2 (by simp))
      rw [hurwitz_false_apply U (C ∘ π) hp hlow] at hdec
      simp only [Function.comp_apply] at hdec
      refine h (π ⟨p, by omega⟩, π ⟨p + 1, hp⟩, false)
        ⟨by rw [adjGram_apply]; exact hα, wiggleAdj_of_consecutive hΓ hπ hp hα, ?_⟩
      change |ev ψ (C (π ⟨p, by omega⟩) - adjGram U C _ _ • C (π ⟨p + 1, hp⟩))| <
        ev ψ (C (π ⟨p, by omega⟩))
      rw [adjGram_apply]; exact hdec
  · intro h
    cases hs : adjStep U ψ C with
    | none => rfl
    | some r => exact absurd (adjStep_astep hΓ hs) (h r.2)

/-- The normalized simple family has the Gram matrix of `U` up to signs (`AdjDescent`'s
`isUnitri_gram_start`). -/
lemma isUnitri_gram_initFamily (hU : IsUnitri U) (ψ : Fin n → ℝ) :
    IsUnitri (gram U (initFamily ψ)) := by
  have hb : ∀ (c d : ℤ) (a b : Fin n), bil U (c • simple a) (d • simple b) = c * d * U a b := by
    intro c d a b
    simp only [bil, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    simp [simple, mulVec, dotProduct, Pi.single_apply]
    ring
  refine ⟨fun a => ?_, fun a b hba => ?_⟩
  · obtain ⟨ε, hε, he⟩ := normPos_eq ψ (simple a)
    rw [gram_apply, initFamily, normalize_eq_normPos, he, hb, hU.diag]
    rcases hε with rfl | rfl <;> norm_num
  · obtain ⟨ε, -, he⟩ := normPos_eq ψ (simple a)
    obtain ⟨ε', -, he'⟩ := normPos_eq ψ (simple b)
    rw [gram_apply, initFamily, initFamily, normalize_eq_normPos, normalize_eq_normPos, he, he', hb,
      hU.lower a b hba, mul_zero]

/-- `k` steps of `descend_adjacent` are a chain of `AStep`s and keep the Gram matrix upper
unitriangular. -/
lemma adjIter_reach :
    ∀ (k : ℕ) (C0 C : Fin n → Vec n), IsUnitri (gram U C0) → adjIter U ψ k C0 = some C →
      Relation.ReflTransGen (AStep U ψ) C0 C ∧ IsUnitri (gram U C)
  | 0, C0, C, h0, h => by
    simp only [adjIter, Option.some.injEq] at h
    subst h; exact ⟨.refl, h0⟩
  | k + 1, C0, C, h0, h => by
    simp only [adjIter] at h
    obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have hs := adjStep_astep h0 h1
    obtain ⟨hch, hU⟩ := adjIter_reach k r.2 C hs.isUnitri h2
    exact ⟨.head hs hch, hU⟩

/-- **Visited families** are reached from the normalized simple family by `AStep`s, and have upper
unitriangular Gram matrix (Sage's comment "upper unitriangular throughout the adjacent
descent"). -/
theorem Visited.reach (hU : IsUnitri U) (h : Visited U ψ C) :
    Relation.ReflTransGen (AStep U ψ) (initFamily ψ) C ∧ IsUnitri (gram U C) := by
  obtain ⟨k, hk⟩ := h
  exact adjIter_reach k _ C (isUnitri_gram_initFamily hU ψ) hk

end Faithful

/-! ### Heights along the run -/

section Heights

variable {U : Mat n} {ψ : Fin n → ℝ}

/-- Every term of the new family is the new vector or a term of the old family. -/
lemma adjResult_cases (C : Fin n → Vec n) (m : Fin n × Fin n × Bool) (k : Fin n) :
    adjResult U ψ C m k = normalize ψ (hurVec U C m) ∨ ∃ j, adjResult U ψ C m k = C j := by
  unfold adjResult
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩

/-- The height invariant: heights in `[0, max_j |ψ_j|]`. -/
def HeightInv (ψ : Fin n → ℝ) (C : Fin n → Vec n) : Prop :=
  ∀ i, 0 ≤ ev ψ (C i) ∧ ∃ j, ev ψ (C i) ≤ |ψ j|

lemma heightInv_adjStep {C : Fin n → Vec n} (hC : HeightInv ψ C)
    {r : (Fin n × Fin n) × (Fin n → Vec n)} (h : adjStep U ψ C = some r) : HeightInv ψ r.2 := by
  obtain ⟨m, ⟨-, -, hdec⟩, rfl⟩ := adjStep_eq_some h
  intro k
  rcases adjResult_cases C m k with hk | ⟨j, hk⟩
  · simp only
    rw [hk, ev_normalize]
    obtain ⟨-, j, hj⟩ := hC (movedOf m)
    exact ⟨abs_nonneg _, j, (hdec.trans_le hj).le⟩
  · simp only
    rw [hk]; exact hC j

/-- **Heights along the run**: every vector of every visited family has height in
`[0, max_j |ψ_j|]` (a new vector is lower than the vector it replaces). -/
theorem Visited.heightInv {C : Fin n → Vec n} (h : Visited U ψ C) : HeightInv ψ C := by
  obtain ⟨k, hk⟩ := h
  have key : ∀ (k : ℕ) (C0 C : Fin n → Vec n), HeightInv ψ C0 → adjIter U ψ k C0 = some C →
      HeightInv ψ C := by
    intro k
    induction k with
    | zero =>
      intro C0 C h0 h
      simp only [adjIter, Option.some.injEq] at h
      exact h ▸ h0
    | succ k ih =>
      intro C0 C h0 h
      simp only [adjIter] at h
      obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      exact ih r.2 C (heightInv_adjStep h0 h1) h2
  refine key k _ C (fun i => ?_) hk
  rw [initFamily, ev_normalize, ev_simple]
  exact ⟨abs_nonneg _, i, le_rfl⟩

end Heights

end QuiverMutation.UserImpl

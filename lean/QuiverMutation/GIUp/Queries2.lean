import QuiverMutation.GIUp.Main

/-!
# At most `n²` oracle calls

PAPER-DRAFT counts at most `n²` oracle calls. In the greedy matching, a test of a component `a` of `B` against a
component `b` of `B'` makes at most `|b|` calls, and for each `a` the remaining components of `B'` are scanned once,
so at most `Σ_b |b| = n` calls per component of `B` (`queries_greedyO_length'`), and the component sizes add up
to `n` (`sum_card_closure_roots`). Hence **`meqViaIso` makes at most `n²` oracle calls**
(`meqViaIso_queries_length_sq`).
-/

namespace QuiverMutation

namespace GIUp

open Matrix OCosted

variable {α β : Type}

lemma sum_map_erase_le [DecidableEq β] (Q : β → ℕ) (b : β) :
    ∀ l : List β, ((l.erase b).map Q).sum ≤ (l.map Q).sum
  | [] => by simp
  | a :: l => by
    rw [List.erase_cons]
    split_ifs
    · simp
    · simp only [List.map_cons, List.sum_cons]
      have := sum_map_erase_le Q b l
      omega

lemma queries_findO_length' (t : β → OCosted Bool) (Q : β → ℕ) :
    ∀ l, (∀ b ∈ l, (t b).queries.length ≤ Q b) → (findO t l).queries.length ≤ (l.map Q).sum
  | [], _ => by simp [findO]
  | b :: l, h => by
    simp only [findO, queries_bind, List.length_append, List.map_cons, List.sum_cons]
    have h1 := h b List.mem_cons_self
    have h2 := queries_findO_length' t Q l fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    split <;> (try simp only [queries_pure, List.length_nil]) <;> omega

/-- Greedy matching: at most `|L| · Σ_{b ∈ L'} Q b` queries if testing against `b` makes at most `Q b`. -/
lemma queries_greedyO_length' [DecidableEq β] (t : α → β → OCosted Bool) (Q : β → ℕ) :
    ∀ (L : List α) (L' : List β), (∀ a ∈ L, ∀ b ∈ L', (t a b).queries.length ≤ Q b) →
      (greedyO t L L').queries.length ≤ L.length * (L'.map Q).sum
  | [], L', _ => by simp [greedyO]
  | a :: L, L', h => by
    simp only [greedyO, queries_bind, List.length_append, List.length_cons]
    have h1 := queries_findO_length' (t a) Q L' fun b hb => h a List.mem_cons_self b hb
    split
    · simp only [queries_pure, List.length_nil]; nlinarith
    · next b hfb =>
      simp only [queries_bind, queries_otick, List.nil_append]
      have h2 := queries_greedyO_length' t Q L (L'.erase b) fun a' ha' b' hb' =>
        h a' (List.mem_cons_of_mem _ ha') b' (List.mem_of_mem_erase hb')
      have h3 : L.length * ((L'.erase b).map Q).sum ≤ L.length * (L'.map Q).sum :=
        Nat.mul_le_mul_left _ (sum_map_erase_le Q b L')
      nlinarith

variable {n : ℕ}

/-- **The components of a skew quiver have `n` vertices in total.** -/
lemma sum_card_closure_roots {B : Mat n} (hB : IsSkew B) :
    ((roots B).map fun r => (Comp.closure B r).card).sum = n := by
  classical
  rw [← List.sum_toFinset _ (roots_nodup B), ← Finset.card_biUnion]
  · have : (roots B).toFinset.biUnion (Comp.closure B) = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_univ, iff_true]
      exact ⟨rootOf B x, rootOf_mem_roots hB x, mem_closure_rootOf hB x⟩
    rw [this, Finset.card_univ, Fintype.card_fin]
  · intro r hr s hs hrs
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxr hxs
    exact hrs (eq_of_mem_closure_roots hB (List.mem_toFinset.1 hr) (List.mem_toFinset.1 hs) hxr hxs)

/-- **At most `n²` oracle calls** (PAPER-DRAFT, "Matching"). -/
theorem meqViaIso_queries_length_sq (iso : (m : ℕ) → Mat m → Mat m → Bool) {B B' : Mat n} (hB' : IsSkew B') :
    (meqViaIso iso B B').queries.length ≤ n * n := by
  simp only [meqViaIso, queries_bind, queries_liftC, List.nil_append, val_liftC]
  split_ifs
  · have hq := queries_greedyO_length' (fun r r' => testT iso (repOf B r) (repOf B' r'))
      (fun r' => (Comp.closure B' r').card) (roots B) (roots B')
      (fun a _ b _ => by
        refine (queries_testT_length iso _ _).trans (le_of_eq ?_)
        rw [repOf_fst]
        exact Comp.length_vlist _)
    rw [sum_card_closure_roots hB'] at hq
    have h1 : (roots B).length ≤ n := (List.length_filter_le _ _).trans (by simp)
    refine hq.trans ?_
    show (roots B).length * n ≤ n * n
    exact Nat.mul_le_mul_right _ h1
  · simp

end GIUp

end QuiverMutation

import QuiverMutation.COQ2.Markov
import QuiverMutation.COQ2.NCycle
import QuiverMutation.COQ.Neville
import QuiverMutation.FiniteType.Connect

/-!
# Corollaries of Neville's theorem ([Ne, Cor 6.2, 6.6, 6.7])

[Ne] S. Neville, *Mutation-acyclic quivers are totally proper*, arXiv:2409.17832 (theorem numbers of
the current source `ATP.tex`; the survey's earlier labels "Cor 7.2, 7.6–7.8" refer to these).
[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

* `neville_cor_6_2`: an acyclic quiver whose underlying graph is a chordless cycle `O`: a cyclic
  ordering is totally proper iff `wind(O) = 0`.
* `neville_cor_6_6`: a totally proper mutation-acyclic COQ has `M_Q ≥ 0`, and `M_Q ≥ n - 1` if it is
  connected.
* `neville_cor_6_7`: for fixed `n` and `k` there are only finitely many acyclic quivers (with a
  topological order) with `M_Q = k`, hence only finitely many with a given Alexander polynomial; and a
  connected totally proper mutation-acyclic COQ with `M_Q = n - 1` is mutation equivalent to a quiver
  whose underlying graph is a tree with no parallel arrows.

All proofs go through an acyclic representative of the proper mutation class
(`exists_topological_rep`), using [Ne, Thm 1.1, Rem 1.2] (`COQ.neville_rem_1_2`), [FN, Thm 14.3] and
the invariance of the Alexander polynomial [FN, Cor 8.5].
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ QuiverMutation.FiniteType

variable {n : ℕ}

/-- An acyclic quiver has a linear order in which every arrow goes forward. -/
lemma topological_of_isAcyclic {A : Mat n} (hA : IsSkew A) (h : IsAcyclic A) :
    ∃ o : Equiv.Perm (Fin n), ∀ v w, 0 < A v w → opos o v < opos o w := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, fun v w hvw => ?_⟩
  simp only [opos]
  have hne : σ.symm v ≠ σ.symm w := fun e => by
    have := σ.symm.injective e; subst this; have := hA v v; omega
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact h1
  · have := hσ _ _ h1
    simp only [relabel_apply, Equiv.apply_symm_apply] at this
    have := hA v w; omega

/-- The Markov invariant is constant on proper mutation classes (it is read off from the Alexander
polynomial, [FN, Cor 8.5]). -/
lemma markov_pmClass {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    {q : Mat n × Equiv.Perm (Fin n)} (h : PMClass (B, o) q) :
    markov (companionAt q.1 q.2) = markov (companionAt B o) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [markov, trace]
  have h1 : IsUnitri (companionAt q.1 q.2) := companion_isUnitri _
  have h2 : IsUnitri (companionAt B o) := companion_isUnitri _
  rw [markov_eq_coeff h1 hn, markov_eq_coeff h2 hn, fn_cor_8_6 hB h]

/-- A totally proper COQ on a mutation-acyclic quiver is proper-mutation equivalent to a COQ
`(A, o_t)` with `A` acyclic (mutation equivalent to `B`) and every arrow of `A` going forward. -/
lemma exists_topological_rep {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B)
    {o : Equiv.Perm (Fin n)} (h : TotallyProper B o) :
    ∃ (ks : List (Fin n)) (ot : Equiv.Perm (Fin n)), PMClass (B, o) (mutateSeq ks B, ot) ∧
      ∀ v w, 0 < mutateSeq ks B v w → opos ot v < opos ot w := by
  obtain ⟨ks, hA⟩ := hMA
  have hAs := mutateSeq_isSkew ks hB
  obtain ⟨ot, htop⟩ := topological_of_isAcyclic hAs hA
  obtain ⟨o', hpm, htp⟩ := TotallyProper.exists_mutateSeq hB h ks
  have htt := neville_rem_1_2 hAs htop
  exact ⟨ks, ot, hpm.trans (PMClass.of_wEquiv (fn_thm_14_3 hAs htp htt)), htop⟩

/-! ### [Ne, Cor 6.2] -/

/-- **[Ne, Cor 6.2]** Let `Q` be an acyclic quiver whose underlying unoriented simple graph is a
chordless cycle `O` (through all vertices). Then a cyclic ordering `σ` of the vertices of `Q` is
totally proper if and only if `wind_σ(O) = 0`. (No assumption on arrow multiplicities.) -/
theorem neville_cor_6_2 {B : Mat n} (hB : IsSkew B) (hA : IsAcyclic B) {w : Fin n → Fin n}
    (hw : IsChordlessCycle B w) (o : Equiv.Perm (Fin n)) : TotallyProper B o ↔ wind B o w = 0 := by
  have hMA : MutationAcyclic B := ⟨[], hA⟩
  have hno := not_oriented_of_isAcyclic hB hA hw
  have hfb : ¬ IsFwd B w ∧ ¬ IsBwd B w := not_or.1 hno
  rw [neville_totallyProper_iff hB hMA]
  constructor
  · intro hΛ
    have := hΛ n w hw
    rw [if_neg hfb.1, if_neg hfb.2] at this
    exact this
  · intro h0
    obtain ⟨ot, htop⟩ := topological_of_isAcyclic hB hA
    have hΛt := inLambda_of_topological hB htop
    have ht : wind B ot w = 0 := by
      have := hΛt n w hw; rwa [if_neg hfb.1, if_neg hfb.2] at this
    exact InLambda.of_wEquiv hB hΛt ((wEquiv_of_wind_eq hB hw (h0.trans ht.symm)).symm hB)

/-! ### Counting edges -/

lemma card_edges_eq {A : Mat n} (hA : IsSkew A) (o : Equiv.Perm (Fin n)) :
    (Nat.card (CKFin.ugraph A).edgeSet : ℤ) =
      ∑ a, ∑ b, (if a < b ∧ A (o a) (o b) ≠ 0 then 1 else 0) := by
  classical
  have h2 := (CKFin.ugraph A).sum_degrees_eq_twice_card_edges
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at h2
  have hdeg : ∀ v, ((CKFin.ugraph A).degree v : ℤ) = ∑ w, (if A v w ≠ 0 then 1 else 0) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [CKFin.ugraph_adj_iff hA]
  have hsplit : ∑ x, ∑ y, (if A x y ≠ 0 then (1 : ℤ) else 0) =
      2 * ∑ a, ∑ b, (if a < b ∧ A (o a) (o b) ≠ 0 then 1 else 0) := by
    rw [← Equiv.sum_comp o, Finset.sum_congr rfl fun a _ => (Equiv.sum_comp o _).symm]
    have : ∀ a b : Fin n, (if A (o a) (o b) ≠ 0 then (1 : ℤ) else 0) =
        (if a < b ∧ A (o a) (o b) ≠ 0 then 1 else 0) + (if b < a ∧ A (o b) (o a) ≠ 0 then 1 else 0) := by
      intro a b
      have hab := hA (o a) (o b)
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, not_lt.2 h.le, hab]
      · have h0 : A (o a) (o a) = 0 := by have := hA (o a) (o a); omega
        simp [h0]
      · simp [h, not_lt.2 h.le, hab]
    simp only [this, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a b => if b < a ∧ A (o b) (o a) ≠ 0 then (1 : ℤ) else 0)]
    ring
  have : (2 : ℤ) * (Nat.card (CKFin.ugraph A).edgeSet : ℤ) =
      2 * ∑ a, ∑ b, (if a < b ∧ A (o a) (o b) ≠ 0 then 1 else 0) := by
    rw [← hsplit]
    have h2' : ((∑ v, (CKFin.ugraph A).degree v : ℕ) : ℤ) =
        2 * (Nat.card (CKFin.ugraph A).edgeSet : ℤ) := by exact_mod_cast h2
    rw [← h2']; push_cast
    exact Finset.sum_congr rfl fun v _ => hdeg v
  linarith

lemma abs_le_sq (x : ℤ) : x ≤ x ^ 2 ∧ -x ≤ x ^ 2 := by
  rcases le_or_gt x 0 with h | h
  · constructor <;> nlinarith
  · constructor <;> nlinarith

lemma sq_ge_indicator (x : ℤ) : (if x ≠ 0 then (1 : ℤ) else 0) ≤ x ^ 2 := by
  split_ifs with h
  · have : 0 < x ^ 2 := by positivity
    omega
  · positivity

lemma pairs_le_sq (A : Mat n) (o : Equiv.Perm (Fin n)) :
    ∑ a, ∑ b, (if a < b ∧ A (o a) (o b) ≠ 0 then (1 : ℤ) else 0) ≤
      ∑ a, ∑ b, (if a < b then A (o a) (o b) ^ 2 else 0) :=
  Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
    by_cases hab : a < b
    · simpa [hab] using sq_ge_indicator (A (o a) (o b))
    · simp [hab]

lemma connected_card {A : Mat n} (hA : IsSkew A) (hc : IsConnected A) (hn : 0 < n) :
    (n : ℤ) ≤ (Nat.card (CKFin.ugraph A).edgeSet : ℤ) + 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hG : (CKFin.ugraph A).Connected := ⟨(isConnected_iff_preconnected hA).1 hc⟩
  have := hG.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  exact_mod_cast this

/-! ### [Ne, Cor 6.6] -/

/-- **[Ne, Cor 6.6]** If `(Q, σ)` is a totally proper COQ on a mutation-acyclic quiver with `n`
vertices, then `M_Q ≥ 0`; if moreover `Q` is connected, then `M_Q ≥ n - 1`. -/
theorem neville_cor_6_6 {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B)
    {o : Equiv.Perm (Fin n)} (h : TotallyProper B o) :
    0 ≤ markov (companionAt B o) ∧ (IsConnected B → (n : ℤ) - 1 ≤ markov (companionAt B o)) := by
  obtain ⟨ks, ot, hpm, htop⟩ := exists_topological_rep hB hMA h
  have hAs := mutateSeq_isSkew ks hB
  rw [← markov_pmClass hB hpm]
  have hge := markov_ge_of_topological hAs htop
  have hsq : 0 ≤ ∑ a, ∑ b, (if a < b then mutateSeq ks B (ot a) (ot b) ^ 2 else 0) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by split_ifs <;> positivity
  refine ⟨hsq.trans hge, fun hc => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, zero_sub]; linarith [hsq.trans hge]
  have hc' := isConnected_mutateSeq hc ks
  have h1 := connected_card hAs hc' hn
  rw [card_edges_eq hAs ot] at h1
  have h2 := pairs_le_sq (mutateSeq ks B) ot
  linarith

/-! ### [Ne, Cor 6.7] -/

/-- **[Ne, Cor 6.7], finiteness.** For fixed `n` and `k` there are only finitely many acyclic quivers
`Q` on the vertex set `{1, …, n}` with `M_Q = k` (computed with a linear order in which every arrow
goes forward); hence only finitely many acyclic quivers with a given Alexander polynomial. -/
theorem neville_cor_6_7_finite (k : ℤ) :
    {B : Mat n | IsSkew B ∧ ∃ o : Equiv.Perm (Fin n), (∀ v w, 0 < B v w → opos o v < opos o w) ∧
      markov (companionAt B o) = k}.Finite := by
  have hfin : {B : Mat n | ∀ i j, B i j ∈ Finset.Icc (-k) k}.Finite := by
    have : {B : Mat n | ∀ i j, B i j ∈ Finset.Icc (-k) k} =
        Set.range (fun f : Fin n → Fin n → Finset.Icc (-k) k => (Matrix.of fun i j => (f i j : ℤ))) := by
      ext B
      simp only [Set.mem_setOf_eq, Set.mem_range]
      constructor
      · intro h; exact ⟨fun i j => ⟨B i j, h i j⟩, by ext i j; simp⟩
      · rintro ⟨f, rfl⟩ i j; simp
    rw [this]; exact Set.finite_range _
  refine hfin.subset fun B ⟨hB, o, htop, hk⟩ i j => ?_
  have hge := markov_ge_of_topological hB htop
  rw [hk] at hge
  have hnn : ∀ a b : Fin n, 0 ≤ (if a < b then B (o a) (o b) ^ 2 else 0) := fun a b => by
    split_ifs <;> positivity
  have hk0 : 0 ≤ k := le_trans (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hnn a b) hge
  -- the entry `B i j` appears (up to sign) as one of the summands
  have hbound : B i j ^ 2 ≤ k := by
    set a := o.symm i; set b := o.symm j
    have hi : o a = i := o.apply_symm_apply i
    have hj : o b = j := o.apply_symm_apply j
    have hsingle : ∀ x y : Fin n, (if x < y then B (o x) (o y) ^ 2 else 0) ≤
        ∑ a, ∑ b, (if a < b then B (o a) (o b) ^ 2 else 0) := fun x y =>
      (Finset.single_le_sum (fun b _ => hnn x b) (Finset.mem_univ y)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, (if a < b then B (o a) (o b) ^ 2 else 0))
          (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ x))
    rcases lt_trichotomy a b with h | h | h
    · have := hsingle a b; rw [if_pos h, hi, hj] at this; linarith
    · have : i = j := by rw [← hi, ← hj, h]
      subst this
      have h0 : B i i = 0 := by have := hB i i; omega
      rw [h0]; nlinarith
    · have := hsingle b a; rw [if_pos h, hi, hj, hB i j, neg_sq] at this; linarith
  rw [Finset.mem_Icc]
  have := abs_le_sq (B i j)
  constructor <;> linarith [this.1, this.2]

/-- **[Ne, Cor 6.7], second claim.** If a connected quiver `Q` admits a totally proper cyclic
ordering `σ` with `M_Q = n - 1` and is mutation-acyclic (e.g. `Q` acyclic with its standard
ordering, [Ne, Rem 1.2]), then `Q` is mutation equivalent to a quiver whose underlying graph is a
tree, with no parallel arrows. -/
theorem neville_cor_6_7_tree {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B)
    (hc : IsConnected B) {o : Equiv.Perm (Fin n)} (h : TotallyProper B o)
    (hM : markov (companionAt B o) = n - 1) :
    ∃ T : Mat n, MutEquiv B T ∧ (CKFin.ugraph T).IsTree ∧ ∀ i j, |T i j| ≤ 1 := by
  classical
  obtain ⟨ks, ot, hpm, htop⟩ := exists_topological_rep hB hMA h
  set A := mutateSeq ks B
  have hAs : IsSkew A := mutateSeq_isSkew ks hB
  rw [← markov_pmClass hB hpm] at hM
  have hge := markov_ge_of_topological hAs htop
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨A, ⟨ks, 1, by rw [relabel_one]⟩, ?_, fun i => i.elim0⟩
    exact absurd (Nat.zero_lt_one) (by
      have := hM; simp [markov, trace] at this)
  have hc' := isConnected_mutateSeq hc ks
  have h1 := connected_card hAs hc' hn
  rw [card_edges_eq hAs ot] at h1
  have h2 := pairs_le_sq A ot
  -- all inequalities are equalities
  have heq : ∑ a, ∑ b, (if a < b ∧ A (ot a) (ot b) ≠ 0 then (1 : ℤ) else 0) =
      ∑ a, ∑ b, (if a < b then A (ot a) (ot b) ^ 2 else 0) := by linarith
  have hpt : ∀ a b, (if a < b ∧ A (ot a) (ot b) ≠ 0 then (1 : ℤ) else 0) =
      (if a < b then A (ot a) (ot b) ^ 2 else 0) := by
    have hle : ∀ a b, (if a < b ∧ A (ot a) (ot b) ≠ 0 then (1 : ℤ) else 0) ≤
        (if a < b then A (ot a) (ot b) ^ 2 else 0) := fun a b => by
      by_cases hab : a < b
      · simpa [hab] using sq_ge_indicator (A (ot a) (ot b))
      · simp [hab]
    have hrow : ∀ a, ∑ b, (if a < b ∧ A (ot a) (ot b) ≠ 0 then (1 : ℤ) else 0) =
        ∑ b, (if a < b then A (ot a) (ot b) ^ 2 else 0) :=
      (Finset.sum_eq_sum_iff_of_le fun a _ => Finset.sum_le_sum fun b _ => hle a b).1 heq |>
        fun h a => h a (Finset.mem_univ a)
    intro a b
    exact (Finset.sum_eq_sum_iff_of_le fun b _ => hle a b).1 (hrow a) b (Finset.mem_univ b)
  refine ⟨A, ⟨ks, 1, by rw [relabel_one]⟩, ?_, fun i j => ?_⟩
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨(isConnected_iff_preconnected hAs).1 hc'⟩, ?_⟩
    rw [Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin]
    have := card_edges_eq hAs ot
    have : (Nat.card (CKFin.ugraph A).edgeSet : ℤ) + 1 = n := by linarith
    exact_mod_cast this
  · -- each entry has absolute value `≤ 1`
    set a := ot.symm i; set b := ot.symm j
    have hi : ot a = i := ot.apply_symm_apply i
    have hj : ot b = j := ot.apply_symm_apply j
    have key : ∀ x : ℤ, (if x ≠ 0 then (1 : ℤ) else 0) = x ^ 2 → |x| ≤ 1 := fun x hx => by
      split_ifs at hx with h0
      · nlinarith [abs_mul_abs_self x, abs_nonneg x, sq_abs x]
      · rw [not_not] at h0; simp [h0]
    rcases lt_trichotomy a b with hab | hab | hab
    · have := hpt a b; simp only [hab, true_and, if_true, hi, hj] at this
      exact key _ this
    · have : i = j := by rw [← hi, ← hj, hab]
      subst this
      have h0 : A i i = 0 := by have := hAs i i; omega
      rw [h0]; simp
    · have := hpt b a; simp only [hab, true_and, if_true, hi, hj] at this
      have hji := key _ this
      rwa [hAs i j, abs_neg] at hji

end QuiverMutation.COQ2

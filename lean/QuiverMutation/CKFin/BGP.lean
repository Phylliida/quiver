import QuiverMutation.CKFin.Cyc

/-!
# Bernstein–Gelfand–Ponomarev: all orientations of a forest are reflection equivalent (CKFin)

`bgp`: let `Q` be an acyclic quiver whose underlying graph is a forest, and `Q'` any quiver with the
same weights `|b'_ij| = |b_ij|`. Then `Q'` is obtained from `Q` by reflections at sinks and sources
(no relabelling needed). [BGP] I. N. Bernstein, I. M. Gelfand, V. A. Ponomarev, *Coxeter functors and
Gabriel's theorem*, Russian Math. Surveys 28 (1973), §1 (Lemma 1.2 for trees).

Proof: every edge `u — v` of a forest is a bridge; the component `X` of `v` after removing it is joined
to the rest only through `u — v`, so the flip across `X` reverses exactly this edge, and it is reached
by reflections (`reflTransGen_flipAcross`). Induct on the number of edges oriented differently.
-/

namespace QuiverMutation

namespace CKFin

open Matrix

variable {n : ℕ}

/-- Mutation at a sink or source keeps a ranking. -/
lemma ranked_mutate {B : Mat n} (hB : IsSkew B) (hR : Ranked B) {k : Fin n}
    (hk : IsSinkOrSource B k) : Ranked (mutate k B) := by
  obtain ⟨r, hr, hrB⟩ := hR
  rw [mutate_eq_flipAcross hB hk]
  have hBk : B k k = 0 := by have := hB k k; omega
  rcases hk with hsrc | hsink
  · set M := ∑ i, r i
    have hle : ∀ i, r i ≤ M := fun i =>
      Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    refine ⟨fun i => if i = k then M + 1 else r i, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i = k <;> by_cases hj : j = k
      · rw [hi, hj]
      · simp only [hi, hj, if_true, if_false] at hij; have := hle j; omega
      · simp only [hi, hj, if_true, if_false] at hij; have := hle i; omega
      · simp only [hi, hj, if_false] at hij; exact hr hij
    · intro i j hij
      simp only [flipAcross_apply, Finset.mem_singleton] at hij
      by_cases hi : i = k <;> by_cases hj : j = k
      · subst hi hj; simp [hBk] at hij
      · exfalso; rw [if_neg (by simp [hi, hj]), hi] at hij; have := hsrc j; linarith
      · rw [if_neg (by simp [hi, hj]), hj] at hij
        simp only [hi, hj, if_true, if_false]; have := hle i; omega
      · rw [if_pos (by simp [hi, hj])] at hij
        simp only [hi, hj, if_false]; exact hrB i j hij
  · refine ⟨fun i => if i = k then 0 else r i + 1, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i = k <;> by_cases hj : j = k
      · rw [hi, hj]
      · simp only [hi, hj, if_true, if_false] at hij; omega
      · simp only [hi, hj, if_true, if_false] at hij; omega
      · simp only [hi, hj, if_false] at hij; exact hr (by omega)
    · intro i j hij
      simp only [flipAcross_apply, Finset.mem_singleton] at hij
      by_cases hi : i = k <;> by_cases hj : j = k
      · subst hi hj; simp [hBk] at hij
      · simp [hi, hj]
      · exfalso; rw [if_neg (by simp [hi, hj]), hj] at hij
        have := hsink i; have e := hB k i; linarith
      · rw [if_pos (by simp [hi, hj])] at hij
        simp only [hi, hj, if_false]; have := hrB i j hij; omega

lemma isAcyclic_of_reflTransGen {B B' : Mat n} (hB : IsSkew B) (hA : IsAcyclic B)
    (h : Relation.ReflTransGen ReflStep B B') : IsSkew B' ∧ IsAcyclic B' := by
  induction h with
  | refl => exact ⟨hB, hA⟩
  | tail _ hs ih =>
    obtain ⟨k, hk, rfl⟩ := hs
    exact ⟨mutate_isSkew ih.1,
      (ranked_mutate ih.1 (ranked_of_isAcyclic ih.1 ih.2) hk).isAcyclic (mutate_isSkew ih.1)⟩

/-- The disagreement count. -/
def disagree (Q Q' : Mat n) : ℕ := (Finset.univ.filter fun p : Fin n × Fin n => Q p.1 p.2 ≠ Q' p.1 p.2).card

/-- **BGP for forests.** -/
theorem bgp_reflTransGen :
    ∀ (N : ℕ) {Q Q' : Mat n}, disagree Q Q' = N → IsSkew Q → IsAcyclic Q → (ugraph Q).IsAcyclic →
      IsSkew Q' → (∀ i j, |Q' i j| = |Q i j|) → Relation.ReflTransGen ReflStep Q Q' := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro Q Q' hN hQ ha hf hQ' habs
  by_cases hall : ∀ i j, Q i j = Q' i j
  · have : Q = Q' := by ext i j; exact hall i j
    rw [this]
  push Not at hall
  obtain ⟨u, v, huv⟩ := hall
  have hQuv : Q u v ≠ 0 := by
    intro h; apply huv; rw [h]; have := habs u v; rw [h, abs_zero] at this; exact (abs_eq_zero.1 this).symm
  have hQ'uv : Q' u v = -Q u v := by
    rcases abs_eq_abs.1 (habs u v) with h | h
    · exact absurd h.symm huv
    · exact h
  have hne : u ≠ v := by rintro rfl; have := hQ u u; omega
  set G := ugraph Q
  have hadj : G.Adj u v := (ugraph_adj_iff hQ).2 hQuv
  have hbridge : G.IsBridge s(u, v) := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hf hadj
  have hnr : ¬ (G.deleteEdges {s(u, v)}).Reachable u v := (SimpleGraph.isBridge_iff.1 hbridge).2
  set G' := G.deleteEdges {s(u, v)}
  set X : Finset (Fin n) := Finset.univ.filter fun x => G'.Reachable v x
  have hvX : v ∈ X := by simp [X]
  have huX : u ∉ X := by
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => hnr h.symm
  -- the only arrows across `X` join `u` and `v`
  have hcross : ∀ a ∈ X, ∀ b ∉ X, Q a b ≠ 0 → a = v ∧ b = u := by
    intro a ha b hb hab
    have hGab : G.Adj a b := (ugraph_adj_iff hQ).2 hab
    by_contra hcon
    apply hb
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    refine ha.trans (SimpleGraph.Adj.reachable ?_)
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hGab, fun hmem => ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huX (by simpa [X] using ha)
    · exact hcon ⟨rfl, rfl⟩
  have hreach : Relation.ReflTransGen ReflStep Q (flipAcross X Q) := by
    rcases lt_or_gt_of_ne (show Q v u ≠ 0 by rw [hQ]; exact neg_ne_zero.2 hQuv) with hlt | hgt
    · refine reflTransGen_flipAcross hQ ha fun i hi j hj => ?_
      by_cases h : Q i j = 0
      · rw [h]
      · obtain ⟨rfl, rfl⟩ := hcross i hi j hj h; exact hlt.le
    · refine reflTransGen_flipAcross' hQ ha fun i hi j hj => ?_
      by_cases h : Q i j = 0
      · rw [hQ i j, h, neg_zero]
      · obtain ⟨rfl, rfl⟩ := hcross i hi j hj h
        have e := hQ i j; linarith
  set Q1 := flipAcross X Q
  obtain ⟨hQ1s, hQ1a⟩ := isAcyclic_of_reflTransGen hQ ha hreach
  have habs1 : ∀ i j, |Q1 i j| = |Q i j| := abs_flipAcross X Q
  have hG1 : ugraph Q1 = G := by
    ext i j
    rw [ugraph_adj_iff hQ1s, ugraph_adj_iff hQ, ← abs_ne_zero, habs1, abs_ne_zero]
  have hf1 : (ugraph Q1).IsAcyclic := by rw [hG1]; exact hf
  have habs' : ∀ i j, |Q' i j| = |Q1 i j| := fun i j => by rw [habs1, habs]
  -- `Q1` agrees with `Q` off `{(u,v), (v,u)}` and with `Q'` on it
  have hQ1off : ∀ a b, ¬ (a = u ∧ b = v) → ¬ (a = v ∧ b = u) → Q1 a b = Q a b := by
    intro a b h1 h2
    simp only [Q1, flipAcross_apply]
    split_ifs with hiff
    · rfl
    · by_cases h0 : Q a b = 0
      · rw [h0, neg_zero]
      · exfalso
        by_cases ha : a ∈ X
        · have hb : b ∉ X := fun hb => hiff ⟨fun _ => hb, fun _ => ha⟩
          exact h2 (hcross a ha b hb h0)
        · have hb : b ∈ X := by by_contra hb; exact hiff ⟨fun h => absurd h ha, fun h => absurd h hb⟩
          have : b = v ∧ a = u := hcross b hb a ha (by rw [hQ]; exact neg_ne_zero.2 h0)
          exact h1 ⟨this.2, this.1⟩
  have hQ1uv : Q1 u v = Q' u v := by
    simp only [Q1, flipAcross_apply, if_neg (show ¬ (u ∈ X ↔ v ∈ X) by tauto), hQ'uv]
  have hQ1vu : Q1 v u = Q' v u := by
    simp only [Q1, flipAcross_apply, if_neg (show ¬ (v ∈ X ↔ u ∈ X) by tauto)]
    have e1 := hQ' u v; have e2 := hQ u v
    rw [e1, hQ'uv, e2]
  have hlt : disagree Q1 Q' < N := by
    rw [← hN]
    unfold disagree
    apply Finset.card_lt_card
    refine ⟨fun p hp => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_cases h1 : p.1 = u ∧ p.2 = v
      · exfalso; obtain ⟨e1, e2⟩ := h1; apply hp; rw [e1, e2, hQ1uv]
      · by_cases h2 : p.1 = v ∧ p.2 = u
        · exfalso; obtain ⟨e1, e2⟩ := h2; apply hp; rw [e1, e2, hQ1vu]
        · rwa [hQ1off _ _ h1 h2] at hp
    · have := hsub (show (u, v) ∈ Finset.univ.filter fun p : Fin n × Fin n => Q p.1 p.2 ≠ Q' p.1 p.2 by
        simp [huv])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this hQ1uv
  exact hreach.trans (ih _ hlt rfl hQ1s hQ1a hf1 hQ' habs')

/-- **Bernstein–Gelfand–Ponomarev** ([BGP], §1): if the underlying graph of an acyclic quiver `Q` is a
forest, every quiver `Q'` with the same weights `|b'_ij| = |b_ij|` is obtained from `Q` by reflections at
sinks and sources, without relabelling. -/
theorem bgp {Q Q' : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q) (hf : (ugraph Q).IsAcyclic)
    (hQ' : IsSkew Q') (habs : ∀ i j, |Q' i j| = |Q i j|) : Relation.ReflTransGen ReflStep Q Q' :=
  bgp_reflTransGen _ rfl hQ ha hf hQ' habs

end CKFin

end QuiverMutation

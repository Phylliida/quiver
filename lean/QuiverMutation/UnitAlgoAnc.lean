import QuiverMutation.UnitCompSys
import QuiverMutation.DecideCost
import QuiverMutation.Glue

/-!
# Strict ancestors inside a vertex set

`ancSet M H i` is the set of strict `H`-ancestors of `i`: the vertices `a ∈ H` with a directed path
`a → ⋯ → i` of positive entries `M x y > 0` inside `H`. It is computed by `n` rounds of predecessor closure
(`predStep`), starting from the in-neighbours of `i` in `H`.

* `ancSet_closed`: after `n` rounds the set is closed under predecessors (a strictly increasing chain of subsets of
  `Fin n` has at most `n` steps), so `mem_ancSet_pred`, `ancSet_trans`;
* `ancSet_path`: every element is the start of an `IsPathIn` path to `i` of positive length;
* `exists_src_in_anc`: if `M` is acyclic on `H` (a ranking `RankIn M H r`), some strict ancestor is a source of `H`;
* `ancSet_mutate_subset`: mutating at a source `k ≠ i` of `H` removes `k` and adds nothing.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace UnitAlgo

/-- `r` increases along the arrows of `M` inside `H`. -/
def RankIn (M : Mat n) (H : Finset (Fin n)) (r : Fin n → ℕ) : Prop :=
  ∀ a b, a ∈ H → b ∈ H → 0 < M a b → r a < r b

/-- One round of predecessor closure inside `H`. -/
def predStep (M : Mat n) (H S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ H.filter fun a => ∃ b ∈ S, 0 < M a b

/-- The in-neighbours of `i` inside `H`. -/
def anc0 (M : Mat n) (H : Finset (Fin n)) (i : Fin n) : Finset (Fin n) := H.filter fun a => 0 < M a i

/-- The strict `H`-ancestors of `i`: `n` rounds of predecessor closure. -/
def ancSet (M : Mat n) (H : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (predStep M H)^[n] (anc0 M H i)

section Basic

variable {M : Mat n} {H : Finset (Fin n)} {i : Fin n}

lemma subset_predStep (S : Finset (Fin n)) : S ⊆ predStep M H S := Finset.subset_union_left

lemma predStep_subset {S : Finset (Fin n)} (hS : S ⊆ H) : predStep M H S ⊆ H :=
  Finset.union_subset hS (Finset.filter_subset _ _)

lemma iter_succ (S : Finset (Fin n)) (t : ℕ) :
    (predStep M H)^[t + 1] S = predStep M H ((predStep M H)^[t] S) :=
  Function.iterate_succ_apply' _ _ _

lemma iter_mono (S : Finset (Fin n)) {t s : ℕ} (h : t ≤ s) :
    (predStep M H)^[t] S ⊆ (predStep M H)^[s] S := by
  induction s with
  | zero => rw [Nat.le_zero.1 h]
  | succ s ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · rw [iter_succ]; exact (ih (Nat.lt_succ_iff.1 h')).trans (subset_predStep _)
    · rw [h']

lemma iter_subset {S : Finset (Fin n)} (hS : S ⊆ H) (t : ℕ) : (predStep M H)^[t] S ⊆ H := by
  induction t with
  | zero => exact hS
  | succ t ih => rw [iter_succ]; exact predStep_subset ih

lemma anc0_subset : anc0 M H i ⊆ H := Finset.filter_subset _ _

lemma ancSet_subset : ancSet M H i ⊆ H := iter_subset anc0_subset n

/-- Once a round adds nothing, nothing is ever added. -/
lemma iter_const {S : Finset (Fin n)} {t : ℕ} (h : (predStep M H)^[t + 1] S = (predStep M H)^[t] S) :
    ∀ s, (predStep M H)^[t + s] S = (predStep M H)^[t] S := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih => rw [← Nat.add_assoc, iter_succ, ih, ← iter_succ, h]

/-- **Stabilisation**: `n` rounds reach a set closed under predecessors. -/
lemma iter_closed (S : Finset (Fin n)) :
    predStep M H ((predStep M H)^[n] S) = (predStep M H)^[n] S := by
  by_contra hne
  rw [← iter_succ] at hne
  have hall : ∀ t ≤ n, (predStep M H)^[t + 1] S ≠ (predStep M H)^[t] S := fun t ht he => by
    have h1 := iter_const he (n + 1 - t)
    have h2 := iter_const he (n - t)
    rw [show t + (n + 1 - t) = n + 1 by omega] at h1
    rw [show t + (n - t) = n by omega] at h2
    exact hne (h1.trans h2.symm)
  have hcard : ∀ t ≤ n + 1, t ≤ ((predStep M H)^[t] S).card := by
    intro t ht
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hsub : (predStep M H)^[t] S ⊂ (predStep M H)^[t + 1] S :=
        Finset.ssubset_iff_subset_ne.2 ⟨iter_mono S (Nat.le_succ t), (hall t (by omega)).symm⟩
      have := Finset.card_lt_card hsub
      have := ih (by omega)
      omega
  have h1 := hcard (n + 1) le_rfl
  have h2 : ((predStep M H)^[n + 1] S).card ≤ n := by
    have := Finset.card_le_univ ((predStep M H)^[n + 1] S)
    simpa using this
  omega

lemma ancSet_closed : predStep M H (ancSet M H i) = ancSet M H i := iter_closed _

lemma anc0_subset_ancSet : anc0 M H i ⊆ ancSet M H i := iter_mono _ (Nat.zero_le n)

lemma mem_ancSet_base {a : Fin n} (ha : a ∈ H) (h : 0 < M a i) : a ∈ ancSet M H i :=
  anc0_subset_ancSet (Finset.mem_filter.2 ⟨ha, h⟩)

/-- Predecessors of strict ancestors are strict ancestors. -/
lemma mem_ancSet_pred {a b : Fin n} (hb : b ∈ ancSet M H i) (ha : a ∈ H) (h : 0 < M a b) :
    a ∈ ancSet M H i := by
  rw [← ancSet_closed]
  exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, b, hb, h⟩)

/-- A set closed under predecessors and containing the in-neighbours of `i` contains `ancSet`. -/
lemma ancSet_subset_of {T : Finset (Fin n)} (h0 : ∀ a ∈ H, 0 < M a i → a ∈ T)
    (hc : ∀ a b, b ∈ T → a ∈ H → 0 < M a b → a ∈ T) : ancSet M H i ⊆ T := by
  have key : ∀ t, (predStep M H)^[t] (anc0 M H i) ⊆ T := by
    intro t
    induction t with
    | zero =>
      intro a ha
      obtain ⟨haH, hai⟩ := Finset.mem_filter.1 ha
      exact h0 a haH hai
    | succ t ih =>
      rw [iter_succ]
      intro a ha
      rcases Finset.mem_union.1 ha with ha | ha
      · exact ih ha
      · obtain ⟨haH, b, hb, hab⟩ := Finset.mem_filter.1 ha
        exact hc a b (ih hb) haH hab
  exact key n

/-- Strict ancestors of a strict ancestor are strict ancestors. -/
lemma ancSet_trans {a : Fin n} (ha : a ∈ ancSet M H i) : ancSet M H a ⊆ ancSet M H i :=
  ancSet_subset_of (fun _ hx h => mem_ancSet_pred ha hx h) (fun _ _ hb hx h => mem_ancSet_pred hb hx h)

/-- The path `a → f 0 → ⋯ → f k`. -/
lemma pathIn_cons {P : Fin n → Prop} {f : ℕ → Fin n} {k : ℕ} (hf : IsPathIn M P f k) {a : Fin n}
    (ha : P a) (hab : 0 < M a (f 0)) :
    IsPathIn M P (fun m => if m = 0 then a else f (m - 1)) (k + 1) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · beta_reduce
    split_ifs
    · exact ha
    · exact hf.1 _ (by omega)
  · beta_reduce
    rw [if_neg (by omega : m + 1 ≠ 0), Nat.add_sub_cancel]
    split_ifs with h
    · subst h; exact hab
    · have := hf.2 (m - 1) (by omega)
      rwa [show m - 1 + 1 = m by omega] at this

/-- **Strict ancestors are path starts.** -/
lemma ancSet_path {a : Fin n} (ha : a ∈ ancSet M H i) (hi : i ∈ H) :
    ∃ k f, IsPathIn M (· ∈ H) f k ∧ 0 < k ∧ f 0 = a ∧ f k = i := by
  classical
  set T := H.filter fun a => ∃ k f, IsPathIn M (· ∈ H) f k ∧ 0 < k ∧ f 0 = a ∧ f k = i
  suffices h : ancSet M H i ⊆ T from (Finset.mem_filter.1 (h ha)).2
  refine ancSet_subset_of (fun x hx h => Finset.mem_filter.2 ⟨hx, ?_⟩) (fun x b hb hx h => ?_)
  · refine ⟨1, fun m => if m = 0 then x else i, ⟨fun m hm => ?_, fun m hm => ?_⟩, one_pos, rfl, rfl⟩
    · beta_reduce; split_ifs; exacts [hx, hi]
    · rw [show m = 0 by omega]; simpa using h
  · obtain ⟨-, k, f, hf, hk, hf0, hfk⟩ := Finset.mem_filter.1 hb
    refine Finset.mem_filter.2 ⟨hx, k + 1, _, pathIn_cons (M := M) (P := (· ∈ H)) hf hx (by rw [hf0]; exact h),
      by omega, ?_, ?_⟩
    · simp
    simp only [if_neg (by omega : k + 1 ≠ 0), Nat.add_sub_cancel]; exact hfk

/-- On an acyclic part, `i` is not its own strict ancestor. -/
lemma not_mem_ancSet_self {r : Fin n → ℕ} (hr : RankIn M H r) (hi : i ∈ H) : i ∉ ancSet M H i := by
  intro h
  obtain ⟨k, f, hf, hk, hf0, hfk⟩ := ancSet_path h hi
  have := hf.rank_lt (r := r) (fun a b ha hb hab => hr a b ha hb hab) hk le_rfl
  rw [hf0, hfk] at this; omega

/-- **On an acyclic part some strict ancestor is a source of `H`.** -/
lemma exists_src_in_anc (hM : IsSkew M) {r : Fin n → ℕ} (hr : RankIn M H r) (hne : (ancSet M H i).Nonempty) :
    ∃ a ∈ ancSet M H i, ∀ j ∈ H, 0 ≤ M a j := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (ancSet M H i) r hne
  refine ⟨a, ha, fun j hj => ?_⟩
  by_contra hneg
  have hja : 0 < M j a := by rw [hM a j]; omega
  have h1 := hmin j (mem_ancSet_pred ha hj hja)
  have h2 := hr j a hj (ancSet_subset ha) hja
  omega

end Basic

/-! ### Mutation at a source -/

/-- Mutation at a source `k` of `H` does not change the entries of `H` away from `k`. -/
lemma mutate_src_H {M : Mat n} (hM : IsSkew M) {H : Finset (Fin n)} {k : Fin n} (hk : ∀ j ∈ H, 0 ≤ M k j)
    {x y : Fin n} (hx : x ∈ H) (hy : y ∈ H) (hxk : x ≠ k) (hyk : y ≠ k) : mutate k M x y = M x y := by
  have h1 : M x k ≤ 0 := by rw [hM k x]; have := hk x hx; omega
  have h2 := hk y hy
  simp only [mutate, if_neg (show ¬ (x = k ∨ y = k) by tauto)]
  rw [pos_of_nonpos' h1, pos_of_nonpos' (by omega : -M k y ≤ 0)]
  ring

/-- Mutation at `a` with `M d a = 0` does not change the row of `d`. -/
lemma mutate_row_zero {M : Mat n} {d a : Fin n} (hda : d ≠ a) (h0 : M d a = 0) :
    ∀ j, mutate a M d j = M d j := by
  intro j
  by_cases hj : j = a
  · subst hj; rw [mutate_apply_k_right, h0, neg_zero]
  · simp only [mutate, if_neg (show ¬ (d = a ∨ j = a) by tauto), h0, neg_zero]
    simp [pos]

/-- **Mutation at a source `k ≠ i` of `H` removes `k` from the strict ancestors of `i` and adds nothing.** -/
lemma ancSet_mutate_subset {M : Mat n} (hM : IsSkew M) {H : Finset (Fin n)} {k i : Fin n} (hkH : k ∈ H)
    (hk : ∀ j ∈ H, 0 ≤ M k j) (hki : k ≠ i) (hi : i ∈ H) :
    ancSet (mutate k M) H i ⊆ (ancSet M H i).erase k := by
  refine ancSet_subset_of (fun a ha h => ?_) (fun a b hb ha h => ?_)
  · have hak : a ≠ k := by
      rintro rfl
      rw [mutate_apply_k_left] at h; have := hk i hi; omega
    rw [mutate_src_H hM hk ha hi hak (Ne.symm hki)] at h
    exact Finset.mem_erase.2 ⟨hak, mem_ancSet_base ha h⟩
  · obtain ⟨hbk, hb'⟩ := Finset.mem_erase.1 hb
    have hbH := ancSet_subset hb'
    have hak : a ≠ k := by
      rintro rfl
      rw [mutate_apply_k_left] at h; have := hk b hbH; omega
    rw [mutate_src_H hM hk ha hbH hak hbk] at h
    exact Finset.mem_erase.2 ⟨hak, mem_ancSet_pred hb' ha h⟩

end UnitAlgo

end QuiverMutation

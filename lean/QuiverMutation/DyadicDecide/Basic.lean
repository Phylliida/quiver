import QuiverMutation.DecideTop

/-!
# Dyadic decision procedure: basic checks (DYAD2)

Transcriptions of three routines of `mutation_acyclic.py` (`docs/dyadic-descent/src-zip/`), with their correctness:

* `isAcyclicB` = `is_acyclic(B)`: repeatedly remove the least source of the remaining vertices;
  `isAcyclicB_iff`: for skew `B`, `isAcyclicB B = true ↔ IsAcyclic B`.
* `isConnectedB` = `is_connected(M)` (`len(components(M)) <= 1`): the component of vertex `0` is everything;
  `isConnectedB_iff`: for `M` with symmetric support, `isConnectedB M = true ↔ IsConnected M`.
* `decideCompD D` = `all(D(B|C) for C in components(B))`: the component of the least vertex first, the rest
  recursively (`Comp.closure`, `Comp.subM`: the same components in the same order, each in sorted vertex order);
  `decideCompD_iff`: if `D` decides mutation-acyclicity on connected skew inputs, `decideCompD D` decides it on all
  skew inputs.
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

/-! ### `is_acyclic` -/

/-- One loop of `is_acyclic` with fuel `f`: if `rem` is empty accept; otherwise remove the least `v ∈ rem` with
`B w v ≤ 0` for all `w ∈ rem` (a source of `rem`), or reject if there is none. -/
def peel (B : Mat n) : ℕ → Finset (Fin n) → Bool
  | 0, rem => decide (rem = ∅)
  | f + 1, rem =>
    if rem = ∅ then true else
    match (List.finRange n).find? (fun v => decide (v ∈ rem ∧ ∀ w ∈ rem, B w v ≤ 0)) with
    | none => false
    | some v => peel B f (rem.erase v)

/-- **`is_acyclic(B)`** (each round removes one vertex, so fuel `n` never binds). -/
def isAcyclicB (B : Mat n) : Bool := peel B n Finset.univ

lemma peel_heights (B : Mat n) : ∀ (f : ℕ) (rem : Finset (Fin n)), peel B f rem = true →
    ∃ h : Fin n → ℕ, (∀ x ∈ rem, ∀ y ∈ rem, h x = h y → x = y) ∧
      ∀ x ∈ rem, ∀ y ∈ rem, 0 < B x y → h x < h y := by
  intro f
  induction f with
  | zero =>
    intro rem h
    simp only [peel, decide_eq_true_eq] at h
    subst h
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ f ih =>
    intro rem h
    by_cases h0 : rem = ∅
    · subst h0; exact ⟨fun _ => 0, by simp, by simp⟩
    simp only [peel, if_neg h0] at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      have hp := List.find?_some hv
      simp only [decide_eq_true_eq] at hp
      obtain ⟨hvr, hsrc⟩ := hp
      obtain ⟨g, hginj, hgarr⟩ := ih _ h
      refine ⟨fun x => if x = v then 0 else g x + 1, ?_, ?_⟩
      · intro x hx y hy hxy
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · rw [hxv, hyv]
        · simp [hxv, hyv] at hxy
        · simp [hxv, hyv] at hxy
        · simp only [hxv, hyv, if_false, add_left_inj] at hxy
          exact hginj x (Finset.mem_erase.2 ⟨hxv, hx⟩) y (Finset.mem_erase.2 ⟨hyv, hy⟩) hxy
      · intro x hx y hy hxy
        by_cases hyv : y = v
        · subst hyv; have := hsrc x hx; omega
        by_cases hxv : x = v
        · simp [hxv, hyv]
        · simp only [hxv, hyv, if_false, add_lt_add_iff_right]
          exact hgarr x (Finset.mem_erase.2 ⟨hxv, hx⟩) y (Finset.mem_erase.2 ⟨hyv, hy⟩) hxy

lemma peel_of_acyclic {B : Mat n} (hB : IsSkew B) (hA : IsAcyclic B) :
    ∀ (f : ℕ) (rem : Finset (Fin n)), rem.card ≤ f → peel B f rem = true := by
  obtain ⟨σ, hσ⟩ := hA
  intro f
  induction f with
  | zero =>
    intro rem h
    simp only [peel, decide_eq_true_eq]
    exact Finset.card_eq_zero.1 (Nat.le_zero.1 h)
  | succ f ih =>
    intro rem hcard
    by_cases h0 : rem = ∅
    · simp [peel, h0]
    simp only [peel, if_neg h0]
    -- the `σ`-least element of `rem` is a source of `rem`
    have hne : (rem.image σ.symm).Nonempty := (Finset.nonempty_iff_ne_empty.2 h0).image _
    set k := (rem.image σ.symm).min' hne
    have hk : k ∈ rem.image σ.symm := Finset.min'_mem _ hne
    obtain ⟨v0, hv0, hv0k⟩ := Finset.mem_image.1 hk
    have hsrc0 : ∀ w ∈ rem, B w v0 ≤ 0 := by
      intro w hw
      by_cases hwv : w = v0
      · subst hwv; have := hB w w; omega
      have hle : k ≤ σ.symm w := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
      have hlt : σ.symm v0 < σ.symm w := by
        rw [hv0k]; exact lt_of_le_of_ne hle (fun h => hwv (σ.symm.injective (by rw [hv0k, h])))
      have := hσ _ _ hlt
      simp only [relabel, submatrix_apply, Equiv.apply_symm_apply] at this
      rw [hB v0 w]; omega
    split
    · rename_i hnone
      rw [List.find?_eq_none] at hnone
      exact absurd (by simp only [decide_eq_true_eq]; exact ⟨hv0, hsrc0⟩) (hnone v0 (List.mem_finRange v0))
    · rename_i v hv
      have hp := List.find?_some hv
      simp only [decide_eq_true_eq] at hp
      apply ih
      rw [Finset.card_erase_of_mem hp.1]; omega

/-- **`is_acyclic` decides acyclicity** (skew input). -/
theorem isAcyclicB_iff {B : Mat n} (hB : IsSkew B) : isAcyclicB B = true ↔ IsAcyclic B := by
  constructor
  · intro h
    obtain ⟨g, hginj, hgarr⟩ := peel_heights B n Finset.univ h
    exact isAcyclic_of_height hB g (fun x y hxy => hginj x (Finset.mem_univ _) y (Finset.mem_univ _) hxy)
      (fun x y hxy => hgarr x (Finset.mem_univ _) y (Finset.mem_univ _) hxy)
  · intro h
    exact peel_of_acyclic hB h n Finset.univ (by simp)

/-! ### `is_connected` -/

/-- **`is_connected(M)`**, i.e. `len(components(M)) <= 1`: the component of vertex `0` contains every vertex. -/
def isConnectedB : {n : ℕ} → Mat n → Bool
  | 0, _ => true
  | _ + 1, M => decide (∀ j, j ∈ Comp.closure M 0)

lemma reach_of_mem_iter (M : Mat n) (r : Fin n) :
    ∀ (k : ℕ) (y : Fin n), y ∈ (Comp.stepS M)^[k] {r} → Relation.ReflTransGen (Adj M) r y := by
  intro k
  induction k with
  | zero =>
    intro y hy
    simp only [Function.iterate_zero, id, Finset.mem_singleton] at hy
    rw [hy]
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply'] at hy
    rcases Finset.mem_union.1 hy with hy | hy
    · exact ih y hy
    · obtain ⟨-, x, hx, hxy⟩ := Finset.mem_filter.1 hy
      exact (ih x hx).tail hxy

lemma mem_closure_of_reach (M : Mat n) (r : Fin n) {y : Fin n} (h : Relation.ReflTransGen (Adj M) r y) :
    y ∈ Comp.closure M r := by
  induction h with
  | refl => exact Comp.mem_closure_self M r
  | tail _ hab ih => exact Comp.closure_adj ih hab

/-- **`is_connected` decides connectedness** for a matrix with symmetric support. -/
theorem isConnectedB_iff {M : Mat n} (hM : ∀ i j, M i j ≠ 0 → M j i ≠ 0) :
    isConnectedB M = true ↔ IsConnected M := by
  have hsymm : Symmetric (Adj M) := fun a b h => hM a b h
  cases n with
  | zero =>
    simp only [isConnectedB, true_iff]
    intro i; exact i.elim0
  | succ m =>
    simp only [isConnectedB, decide_eq_true_eq]
    constructor
    · intro h i j
      have hi := reach_of_mem_iter M 0 _ i (h i)
      have hj := reach_of_mem_iter M 0 _ j (h j)
      exact (Relation.ReflTransGen.symmetric hsymm hi).trans hj
    · intro h j
      exact mem_closure_of_reach M 0 (h 0 j)

/-- Connectedness only depends on the off-diagonal support. -/
lemma isConnected_congr {M M' : Mat n} (h : ∀ i j, i ≠ j → (M i j ≠ 0 ↔ M' i j ≠ 0)) :
    IsConnected M → IsConnected M' := by
  intro hc i j
  have key : ∀ a b, Relation.ReflTransGen (Adj M) a b → Relation.ReflTransGen (Adj M') a b := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hcd ih =>
      rename_i c d _
      by_cases hcd' : c = d
      · rw [← hcd']; exact ih
      · exact ih.tail ((h c d hcd').1 hcd)
  exact key i j (hc i j)

/-! ### The components -/

/-- **`all(D(B|C) for C in components(B))`**: the component of vertex `0` (in sorted vertex order), then the
remaining vertices recursively. -/
def decideCompD (D : ∀ {m : ℕ}, Mat m → Bool) : (n : ℕ) → Mat n → Bool
  | 0, _ => true
  | n + 1, B => D (Comp.subM B (Comp.closure B 0)) && decideCompD D _ (Comp.subM B (Comp.closure B 0)ᶜ)
termination_by n => n
decreasing_by exact Comp.length_compl_lt B

/-- **Correctness of the component split.** -/
theorem decideCompD_iff (D : ∀ {m : ℕ}, Mat m → Bool)
    (hD : ∀ {m : ℕ} (B : Mat m), IsSkew B → IsConnected B → (D B = true ↔ MutationAcyclic B)) :
    ∀ (n : ℕ) (B : Mat n), IsSkew B → (decideCompD D n B = true ↔ MutationAcyclic B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB
  cases n with
  | zero =>
    rw [decideCompD]
    exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  | succ n =>
    rw [decideCompD, Bool.and_eq_true,
      hD _ (Comp.subM_skew hB _) (Comp.isConnected_subM_closure hB 0),
      ih _ (Comp.length_compl_lt B) _ (Comp.subM_skew hB _),
      Comp.mutationAcyclic_iff_split hB (Comp.closed_closure hB 0)]

end QuiverMutation.Dyadic

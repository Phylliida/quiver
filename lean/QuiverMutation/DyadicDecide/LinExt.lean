import QuiverMutation.SelectSigns

/-!
# Dyadic decision procedure: Python's `linear_extension` (Kahn with a min-heap) (DYAD2)

Python (`mutation_acyclic.py`):
```
def linear_extension(n, O):
    indeg = [0]*n; out = [[] for _ in range(n)]
    for a, b in O: indeg[b] += 1; out[a].append(b)
    h = [v for v in range(n) if indeg[v] == 0]; heapq.heapify(h); res = []
    while h:
        v = heapq.heappop(h); res.append(v)
        for b in out[v]:
            indeg[b] -= 1
            if indeg[b] == 0: heapq.heappush(h, b)
    return tuple(res) if len(res) == n else None
```
The heap always holds exactly the vertices not yet output all of whose in-neighbours are output, so each pop is
the least source of the remaining vertices, and `None` means that at some point no source remains. `kahnK` records
the position (pop step) of every vertex; `linExt` sorts by it (`Sel.sortBy`), i.e. returns Python's `res`.

The orientation of `_select` is `O = {i -> j : B i j ≠ 0, before o₀ s i j}` (`Sel.before`: `o₀` puts `i` first
and the signs agree, or `o₀` puts `j` first and the signs differ), i.e. Python's
`[(i, j) if signs[i] == signs[j] else (j, i) for i, j in orientation(B, initial)]`.

`linExt_sameOr`: if some order `o` realizes this orientation, `linExt` returns some `σ` with `SameOr B o σ`.
-/

namespace QuiverMutation.Dyadic

open Matrix

variable {n : ℕ}

/-- Kahn's algorithm with the least available source first: `key v` is the step at which `v` is output. -/
def kahnK (E : Fin n → Fin n → Prop) [DecidableRel E] :
    ℕ → Finset (Fin n) → ℕ → (Fin n → ℕ) → Option (Fin n → ℕ)
  | 0, rem, _, key => if rem = ∅ then some key else none
  | f + 1, rem, t, key =>
    if rem = ∅ then some key else
    match (List.finRange n).find? (fun v => decide (v ∈ rem ∧ ∀ u ∈ rem, ¬ E u v)) with
    | none => none
    | some v => kahnK E f (rem.erase v) (t + 1) (Function.update key v t)

/-- The orientation of the Perron rule as a relation. -/
def perronO (B : Mat n) (o0 : Equiv.Perm (Fin n)) (s : Fin n → SignType) (x y : Fin n) : Prop :=
  B x y ≠ 0 ∧ Sel.before o0 s x y

instance (B : Mat n) (o0 : Equiv.Perm (Fin n)) (s : Fin n → SignType) : DecidableRel (perronO B o0 s) :=
  fun x y => by unfold perronO; infer_instance

/-- **`linear_extension(n, O)`** for the Perron-rule orientation `O`. -/
def linExt (B : Mat n) (o0 : Equiv.Perm (Fin n)) (s : Fin n → SignType) : Option (Equiv.Perm (Fin n)) :=
  match kahnK (perronO B o0 s) n Finset.univ 0 (fun _ => 0) with
  | none => none
  | some key => some (Sel.sortBy fun v => (key v : ℤ))

/-- The invariant of `kahnK`. -/
def KInv (E : Fin n → Fin n → Prop) (rem : Finset (Fin n)) (t : ℕ) (key : Fin n → ℕ) : Prop :=
  (∀ v, v ∉ rem → key v < t) ∧ (∀ u v, u ∉ rem → v ∉ rem → key u = key v → u = v) ∧
    ∀ x y, E x y → y ∉ rem → x ∉ rem ∧ key x < key y

lemma kahnK_inv (E : Fin n → Fin n → Prop) [DecidableRel E] :
    ∀ (f : ℕ) (rem : Finset (Fin n)) (t : ℕ) (key key' : Fin n → ℕ), KInv E rem t key →
      kahnK E f rem t key = some key' → KInv E ∅ t key' ∨ ∃ t', KInv E ∅ t' key' := by
  intro f
  induction f with
  | zero =>
    intro rem t key key' hI h
    simp only [kahnK] at h
    split_ifs at h with h0
    cases h; subst h0; exact Or.inl hI
  | succ f ih =>
    intro rem t key key' hI h
    simp only [kahnK] at h
    split_ifs at h with h0
    · cases h; subst h0; exact Or.inl hI
    split at h
    · exact absurd h (by simp)
    rename_i v hv
    have hp := List.find?_some hv
    simp only [decide_eq_true_eq] at hp
    obtain ⟨hvr, hsrc⟩ := hp
    obtain ⟨h1, h2, h3⟩ := hI
    have hI' : KInv E (rem.erase v) (t + 1) (Function.update key v t) := by
      refine ⟨fun w hw => ?_, fun u w hu hw huw => ?_, fun x y hxy hy => ?_⟩
      · by_cases hwv : w = v
        · subst hwv; simp
        · rw [Function.update_of_ne hwv]
          have := h1 w (fun hw' => hw (Finset.mem_erase.2 ⟨hwv, hw'⟩)); omega
      · by_cases huv : u = v <;> by_cases hwv : w = v
        · rw [huv, hwv]
        · subst huv
          rw [Function.update_self, Function.update_of_ne hwv] at huw
          have := h1 w (fun hw' => hw (Finset.mem_erase.2 ⟨hwv, hw'⟩)); omega
        · subst hwv
          rw [Function.update_self, Function.update_of_ne huv] at huw
          have := h1 u (fun hu' => hu (Finset.mem_erase.2 ⟨huv, hu'⟩)); omega
        · rw [Function.update_of_ne huv, Function.update_of_ne hwv] at huw
          exact h2 u w (fun hu' => hu (Finset.mem_erase.2 ⟨huv, hu'⟩))
            (fun hw' => hw (Finset.mem_erase.2 ⟨hwv, hw'⟩)) huw
      · by_cases hyv : y = v
        · subst hyv
          have hx : x ∉ rem := fun hx => hsrc x hx hxy
          have hxv : x ≠ y := fun e => hx (e ▸ hvr)
          refine ⟨fun hx' => hx (Finset.mem_of_mem_erase hx'), ?_⟩
          rw [Function.update_self, Function.update_of_ne hxv]
          exact h1 x hx
        · have hy' : y ∉ rem := fun hy' => hy (Finset.mem_erase.2 ⟨hyv, hy'⟩)
          obtain ⟨hx, hlt⟩ := h3 x y hxy hy'
          have hxv : x ≠ v := fun e => hx (e ▸ hvr)
          refine ⟨fun hx' => hx (Finset.mem_of_mem_erase hx'), ?_⟩
          rw [Function.update_of_ne hxv, Function.update_of_ne hyv]; exact hlt
    exact Or.inr (by
      rcases ih _ _ _ _ hI' h with h' | ⟨t', h'⟩
      · exact ⟨t + 1, h'⟩
      · exact ⟨t', h'⟩)

lemma kahnK_some (E : Fin n → Fin n → Prop) [DecidableRel E] {o : Equiv.Perm (Fin n)}
    (ho : ∀ u v, E u v → opos o u < opos o v) :
    ∀ (f : ℕ) (rem : Finset (Fin n)) (t : ℕ) (key : Fin n → ℕ), rem.card ≤ f →
      (kahnK E f rem t key).isSome := by
  intro f
  induction f with
  | zero =>
    intro rem t key h
    have : rem = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 h)
    simp [kahnK, this]
  | succ f ih =>
    intro rem t key hcard
    simp only [kahnK]
    split_ifs with h0
    · simp
    -- the `o`-least vertex of `rem` is a source of `rem`
    have hne : (rem.image (opos o)).Nonempty := (Finset.nonempty_iff_ne_empty.2 h0).image _
    obtain ⟨v0, hv0, hv0k⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
    have hsrc0 : ∀ u ∈ rem, ¬ E u v0 := by
      intro u hu hE
      have h1 := ho u v0 hE
      have h2 : (rem.image (opos o)).min' hne ≤ opos o u := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)
      omega
    split
    · rename_i hnone
      rw [List.find?_eq_none] at hnone
      exact absurd (by simp only [decide_eq_true_eq]; exact ⟨hv0, hsrc0⟩) (hnone v0 (List.mem_finRange v0))
    · rename_i v hv
      have hp := List.find?_some hv
      simp only [decide_eq_true_eq] at hp
      apply ih
      rw [Finset.card_erase_of_mem hp.1]; omega

/-- **`linear_extension` realizes the orientation**: if `o` realizes the Perron-rule orientation, Python's
extension exists and induces the same orientation. -/
theorem linExt_sameOr {B : Mat n} (hB : IsSkew B) (o0 : Equiv.Perm (Fin n)) (s : Fin n → SignType)
    {o : Equiv.Perm (Fin n)} (ho : ∀ v w, B v w ≠ 0 → (opos o v < opos o w ↔ Sel.before o0 s v w)) :
    ∃ σ, linExt B o0 s = some σ ∧ SameOr B o σ := by
  have hreal : ∀ u v, perronO B o0 s u v → opos o u < opos o v := fun u v h => (ho u v h.1).2 h.2
  have hsome := kahnK_some (perronO B o0 s) hreal n Finset.univ 0 (fun _ => 0) (by simp)
  obtain ⟨key, hkey⟩ := Option.isSome_iff_exists.1 hsome
  have hI0 : KInv (perronO B o0 s) Finset.univ 0 (fun _ => 0) :=
    ⟨fun v hv => absurd (Finset.mem_univ v) hv, fun u _ hu => absurd (Finset.mem_univ u) hu,
      fun _ y _ hy => absurd (Finset.mem_univ y) hy⟩
  have hI : ∃ t, KInv (perronO B o0 s) ∅ t key := by
    rcases kahnK_inv _ n _ _ _ _ hI0 hkey with h | h
    · exact ⟨0, h⟩
    · exact h
  obtain ⟨t, -, -, hedge⟩ := hI
  refine ⟨Sel.sortBy fun v => (key v : ℤ), by simp [linExt, hkey], fun v w hvw => ?_⟩
  have hne := ne_of_joined hB hvw
  have hwv : B w v ≠ 0 := by rw [hB v w]; exact neg_ne_zero.2 hvw
  constructor
  · intro h
    have hb := (ho v w hvw).1 h
    have := (hedge v w ⟨hvw, hb⟩ (Finset.notMem_empty w)).2
    exact Sel.opos_sortBy_lt (by exact_mod_cast this)
  · intro h
    by_contra hc
    have hb : Sel.before o0 s w v := (Sel.before_swap hne).2 (fun hb => hc ((ho v w hvw).2 hb))
    have := (hedge w v ⟨hwv, hb⟩ (Finset.notMem_empty v)).2
    have h2 := Sel.opos_sortBy_lt (key := fun v => (key v : ℤ)) (u := w) (v := v)
      (by simp only; exact_mod_cast this)
    omega

end QuiverMutation.Dyadic

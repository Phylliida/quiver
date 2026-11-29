import QuiverMutation.UnitCompSys

/-!
# Glue for the correctness proof of the one-vertex extension algorithm

Representation-independent consequences of the companion lemmas, in the form the algorithm's invariants use:
* rankings: a source mutation inside `H` keeps `H` acyclic (`rank_mutate_source`), and a sink extends a ranking
  (`rank_insert_sink`);
* the count hypothesis of `source_game_count` (`posDefZ_game`, `posDefZ_final`);
* a state with positive vertices but none pickable has a minimal blocked vertex (`blocked_min`);
* intermediate and pivot games never block (`intermediate_noblock`, `pivot_noblock`);
* at a block of the final game: the unique positive vertex `p`, `RadAt` and the pivot form at `p`, and a ranking
  off `p` (`final_block`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- A ranking of `B` on `H`: it increases along arrows inside `H`. -/
def RankOn (B : Mat n) (H : Fin n → Prop) (r : Fin n → ℕ) : Prop :=
  ∀ a b, H a → H b → 0 < B a b → r a < r b

lemma le_sup_univ (r : Fin n → ℕ) (x : Fin n) : r x ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ x)

/-- Mutating at a source of `H` keeps `H` acyclic (the source moves to the top). -/
theorem rank_mutate_source {B : Mat n} (hB : IsSkew B) {H : Fin n → Prop} {r : Fin n → ℕ} (hr : RankOn B H r)
    {k : Fin n} (hsrc : ∀ j, H j → B j k ≤ 0) : ∃ r', RankOn (mutate k B) H r' := by
  refine ⟨fun x => if x = k then Finset.univ.sup r + 1 else r x, fun a b ha hb hab => ?_⟩
  by_cases hak : a = k
  · exfalso
    rw [hak] at hab
    simp only [mutate, true_or, if_true] at hab
    have h1 := hsrc b hb; have h2 := hB k b; linarith
  · by_cases hbk : b = k
    · simp only [if_neg hak, if_pos hbk]; have := le_sup_univ r a; omega
    · simp only [if_neg hak, if_neg hbk]
      apply hr a b ha hb
      simp only [mutate, hak, hbk, or_self, if_false] at hab
      rw [show pos (B a k) = 0 from max_eq_right (hsrc a ha),
        show pos (-B k b) = 0 from max_eq_right (by have := hsrc b hb; have := hB k b; linarith)] at hab
      linarith

/-- A vertex that is a sink towards `H` extends a ranking on `H`. -/
theorem rank_insert_sink {B : Mat n} (hB : IsSkew B) {H : Fin n → Prop} {r : Fin n → ℕ} (hr : RankOn B H r)
    {d : Fin n} (hd : ∀ i, H i → B d i ≤ 0) : ∃ r', RankOn B (fun x => x = d ∨ H x) r' := by
  refine ⟨fun x => if x = d then Finset.univ.sup r + 1 else r x, fun a b ha hb hab => ?_⟩
  by_cases had : a = d
  · exfalso
    rw [had] at hab
    rcases hb with hb | hb
    · rw [hb] at hab; have := hB d d; linarith
    · have := hd b hb; linarith
  · rcases ha with ha | ha
    · exact absurd ha had
    by_cases hbd : b = d
    · simp only [if_neg had, if_pos hbd]; have := le_sup_univ r a; omega
    · rcases hb with hb | hb
      · exact absurd hb hbd
      · simp only [if_neg had, if_neg hbd]; exact hr a b ha hb hab

section Companion

variable {S B : Mat n} (hB : IsSkew B) (hadm : Admissible S B) (hsym : ∀ i j, S i j = S j i)
  (hpsd : ∀ x : Vec n, 0 ≤ bil S x x)

include hB hadm hsym hpsd

/-- **The count hypothesis of an intermediate game** on `insert u I`. -/
theorem posDefZ_game {w : Fin n} (hrad : RadAt S w) {I : Finset (Fin n)} (hwI : w ∉ I) {r : Fin n → ℕ}
    (hr : RankOn B (· ∈ I) r) {u : Fin n} : UGFinite.PosDefZ (cartanOff (restrictM B (insert u I)) u) := by
  have heq : cartanOff (restrictM B (insert u I)) u = cartanOff (restrictM B I) u := by
    funext a b
    simp only [cartanOff, cartan, restrictM, Finset.mem_insert, a.2, b.2, false_or]
  rw [heq]
  exact posDefZ_cartanOff_of fun y hy _ =>
    cartan_restrict_pd hB hadm hsym r hr (fun x hx hxI => RadAt.pos hpsd hrad hx (hxI w hwI)) y hy

/-- **The count hypothesis of the final (or pivot) game.** -/
theorem posDefZ_final {v : Fin n} (hrad : RadAt S v) {r : Fin n → ℕ} (hr : RankOn B (· ≠ v) r) :
    UGFinite.PosDefZ (cartanOff B v) := by
  have h := posDefZ_game hB hadm hsym hpsd hrad (I := Finset.univ.erase v) (by simp) (r := r)
    (fun a b ha hb => hr a b (by simpa using ha) (by simpa using hb)) (u := v)
  have heq : restrictM B (insert v (Finset.univ.erase v)) = B := by
    funext i j; simp [restrictM, Finset.insert_erase (Finset.mem_univ v)]
  rwa [heq] at h

end Companion

/-- **A blocked state has a minimal blocked vertex**: positive, no positive strict ancestor, a negative one. -/
theorem blocked_min {B : Mat n} {H : Fin n → Prop} {d : Fin n} {r : Fin n → ℕ} (hr : RankOn B H r)
    (hnp : ∀ i, H i → 0 < B d i → ∃ k f, IsPathIn B H f k ∧ 0 < k ∧ f k = i ∧ B d (f 0) ≠ 0)
    (hex : ∃ i, H i ∧ 0 < B d i) :
    ∃ p, H p ∧ 0 < B d p ∧ (∀ k f, IsPathIn B H f k → 0 < k → f k = p → B d (f 0) ≤ 0) ∧
      ∃ k f, IsPathIn B H f k ∧ f k = p ∧ B d (f 0) < 0 := by
  classical
  obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => H i ∧ 0 < B d i) r
    (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hpmin
  have hanc : ∀ k f, IsPathIn B H f k → 0 < k → f k = p → B d (f 0) ≤ 0 := by
    intro k f hf hk hfk
    by_contra hpos
    push Not at hpos
    have h1 := hpmin (f 0) ⟨hf.1 0 (Nat.zero_le _), hpos⟩
    have h2 := hf.rank_lt hr hk le_rfl
    rw [hfk] at h2; omega
  obtain ⟨k, f, hf, hk, hfk, hf0⟩ := hnp p hp.1 hp.2
  exact ⟨p, hp.1, hp.2, hanc, k, f, hf, hfk, lt_of_le_of_ne (hanc k f hf hk hfk) hf0⟩

section Companion

variable {S B : Mat n} (hB : IsSkew B) (hadm : Admissible S B) (hsym : ∀ i j, S i j = S j i)
  (hpsd : ∀ x : Vec n, 0 ≤ bil S x x)

include hB hadm hsym hpsd

/-- **An intermediate game never blocks.** -/
theorem intermediate_noblock {w : Fin n} (hrad : RadAt S w) {I : Finset (Fin n)} (hwI : w ∉ I) {u : Fin n}
    (hwu : w ≠ u) (huI : u ∉ I) {r : Fin n → ℕ} (hr : RankOn B (· ∈ I) r)
    (hnp : ∀ i, i ∈ I → 0 < B u i → ∃ k f, IsPathIn B (· ∈ I) f k ∧ 0 < k ∧ f k = i ∧ B u (f 0) ≠ 0)
    (hex : ∃ i, i ∈ I ∧ 0 < B u i) : False := by
  obtain ⟨p, -, hzp, hanc, hblk⟩ := blocked_min hr hnp hex
  obtain ⟨x, hx, hq, -, -, hsupp, -, -⟩ :=
    block_radical hadm hsym hB hpsd (H := (· ∈ I)) huI r hr hzp hanc hblk
  apply hrad x hx hq
  by_contra hxw
  rcases hsupp w hxw with h | h
  · exact hwu h
  · exact hwI h

/-- **A block of the final game.** The positive vertex `p` is unique; `RadAt` and the pivot form hold at `p`,
and `B` is acyclic off `p`. -/
theorem final_block {v : Fin n} (hrad : RadAt S v) {r : Fin n → ℕ} (hr : RankOn B (· ≠ v) r)
    (hnp : ∀ i, i ≠ v → 0 < B v i → ∃ k f, IsPathIn B (· ≠ v) f k ∧ 0 < k ∧ f k = i ∧ B v (f 0) ≠ 0)
    (hex : ∃ i, i ≠ v ∧ 0 < B v i) :
    ∃ p, p ≠ v ∧ 0 < B v p ∧ (∀ p', p' ≠ v → 0 < B v p' → p' = p) ∧ RadAt S p ∧ DForm S B p ∧
      ∃ r', RankOn B (· ≠ p) r' := by
  obtain ⟨p, hpv, hzp, hanc, hblk⟩ := blocked_min hr hnp hex
  obtain ⟨x0, hx0, hq0, -, hx0p, -, hsink, hpos0⟩ :=
    block_radical hadm hsym hB hpsd (H := (· ≠ v)) (fun h => h rfl) r hr hzp hanc hblk
  have huniq : ∀ p', p' ≠ v → 0 < B v p' → p' = p := by
    intro p' hp'v hzp'
    obtain ⟨x', -, hq', -, hx'p', -⟩ :=
      ancestor_radical hadm hsym hB hpsd (H := (· ≠ v)) (fun h => h rfl) r hr hzp' (hnp p' hp'v hzp')
    exact hpos0 p' (hrad.supp hsym hpsd hx0 hq0 hq' hx'p') hzp'
  have hradp := hrad.transfer hsym hpsd hq0 hx0p
  have hr' : RankOn B (· ≠ p) (fun x => if x = v then Finset.univ.sup r + 1 else r x) := by
    intro a b ha hb hab
    by_cases hav : a = v
    · exfalso
      rw [hav] at hab
      have hbv : b ≠ v := fun h => by rw [h] at hab; have := hB v v; omega
      exact hb (huniq b hbv hab)
    · by_cases hbv : b = v
      · simp only [if_neg hav, if_pos hbv]; have := le_sup_univ r a; omega
      · simp only [if_neg hav, if_neg hbv]; exact hr a b hav hbv hab
  exact ⟨p, hpv, hzp, huniq, hradp, pivot_aT hB hadm hsym hpsd hradp _ hr' hx0 hq0 hsink, _, hr'⟩

omit hsym hpsd in
/-- **The pivot game never blocks.** -/
theorem pivot_noblock {π : Fin n} (hD : DForm S B π) {r : Fin n → ℕ} (hr : RankOn B (· ≠ π) r)
    (hnp : ∀ i, i ≠ π → 0 < B π i → ∃ k f, IsPathIn B (· ≠ π) f k ∧ 0 < k ∧ f k = i ∧ B π (f 0) ≠ 0)
    (hex : ∃ i, i ≠ π ∧ 0 < B π i) : False := by
  obtain ⟨p, -, hzp, hanc, hblk⟩ := blocked_min hr hnp hex
  exact game2_noblock hB hadm hD r hr hzp hanc hblk

end Companion

end QuiverMutation

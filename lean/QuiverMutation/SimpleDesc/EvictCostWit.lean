import QuiverMutation.SimpleDesc.EvictCostGrow

/-!
# LEVICT costs: the eviction set by top-down rounds

LEVICT's eviction set `witnessSet c F x A = shrink c F x (toL A) (insert x A)` is a one-pass greedy deletion: the
residents `l₀ < l₁ < … < l_{k−1}` are visited in increasing order and `l_i` is dropped iff the remaining set stays
indefinite. Testing every deletion costs `Θ(k)` tests per event. **Top-down rounds** compute the same set with at most
`|K| ≤ 10` growth computations of size `O(|A|)`: with the kept base `B` (initially `{x}`) and the unvisited
residents `rest`, insert `rest` into the growth vector of `B` **from the top** (`tdIns`) until it becomes indefinite,
at `rest = pre ++ k :: r`; then the greedy drops all of `pre` (the remaining set contains `B ∪ {k} ∪ r`, indefinite),
keeps `k` (`B ∪ r` is PSD) and continues with base `insert k B` on `r` (`shrink_split`). If `B` itself is indefinite,
everything left is dropped (`shrink_drop`).

* `witR_eq`: the rounds return `shrink c F x rest (B ∪ rest)` (exact PSD tests via `insG_spec`/`insL_spec`).
* `witR_cost`: each round costs at most `3·Dw` with `Dw = Σ_{l ∈ B ∪ rest} (34|adj l| + 34)`, and there are at most
  `|result| − |B| + 1` rounds.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- Outcome of the top-down insertion: the first label (from the top) whose insertion is indefinite, with the labels
above it; or everything inserted (stabilized); or out of fuel. -/
inductive TD (n : ℕ) where
  | stop : Fin n → List (Fin n) → TD n
  | all : Vec n → Vec n → TD n
  | oof : TD n

/-- **Top-down insertion** of `ls` into the growth state `(b, g)` of `P`: the tail first, then the head. -/
def tdIns (G : Mat n) (adj : Fin n → List (Fin n)) : List (Fin n) → Finset (Fin n) → Vec n → Vec n → Costed (TD n)
  | [], _, b, g => pure (.all b g)
  | l :: ls, P, b, g => do
    let r ← tdIns G adj ls P b g
    match r with
    | .stop k rs => pure (.stop k rs)
    | .oof => pure .oof
    | .all b' g' => do
      let q ← insG G adj (P ∪ ls.toFinset) l b' g'
      match q with
      | .ok b'' g'' => pure (.all b'' g'')
      | .indef => pure (.stop l ls)
      | .oof => pure .oof

/-- **Top-down rounds** with base `B` on the unvisited labels `rest` (fuel = number of rounds); one round: the
growth vector of `B`, then `tdIns`; the bookkeeping of the split costs `|rest| + 2`. -/
def witR (G : Mat n) (adj : Fin n → List (Fin n)) : ℕ → Finset (Fin n) → List (Fin n) → Costed (Finset (Fin n))
  | 0, B, rest => pure (B ∪ rest.toFinset)
  | f + 1, B, rest => do
    tick (rest.length + 2)
    let r₀ ← insL G adj (toL B) ∅ 0 0
    match r₀ with
    | .indef => pure B
    | .oof => pure B
    | .ok bB gB => do
      let r ← tdIns G adj rest B bB gB
      match r with
      | .stop k rs => witR G adj f (insert k B) rs
      | .all _ _ => pure (B ∪ rest.toFinset)
      | .oof => pure B

/-! ### The greedy deletion -/

section Greedy

variable {c : Ctx n} (hc : CtxOK c) {F : EvFuel} (hF : 6 * n < F.grow) (x : Fin n)
include hc hF

lemma shrink_nil (K : Finset (Fin n)) : shrink c F x [] K = K := rfl

/-- If the base is indefinite, the greedy drops every listed label. -/
lemma shrink_drop {B : Finset (Fin n)} (hBS : ∀ l ∈ B, c.inS l) (hx : x ∈ B)
    (hB : ¬ UGStrategy.PSDon c.G B) :
    ∀ rest : List (Fin n), (∀ l ∈ rest, c.inS l) → rest.Nodup → (∀ l ∈ rest, l ∉ B) →
      shrink c F x rest (B ∪ rest.toFinset) = B
  | [], _, _, _ => by simp [shrink]
  | l :: ls, hS, hnd, hdis => by
    have hlB := hdis l (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.1 hnd
    have e : (B ∪ (l :: ls).toFinset).erase l = B ∪ ls.toFinset := by
      ext m; by_cases hm : m = l
      · subst hm; simp [hlB, hnd'.1]
      · simp [hm]
    have hlx : l ≠ x := fun h => hlB (h ▸ hx)
    have hind : isIndef (test c F ((B ∪ (l :: ls).toFinset).erase l)) = true := by
      rw [e, test_indef_iff hc hF (fun m hm => by
        rcases mem_union.1 hm with h | h
        · exact hBS m h
        · exact hS m (List.mem_cons_of_mem _ (List.mem_toFinset.1 h)))]
      exact fun h => hB (psd_mono subset_union_left h)
    rw [shrink, if_pos ⟨hlx, hind⟩, e]
    exact shrink_drop hBS hx hB ls (fun m hm => hS m (List.mem_cons_of_mem _ hm)) hnd'.2
      (fun m hm => hdis m (List.mem_cons_of_mem _ hm))

/-- **One round of the greedy**: if `B ∪ r` is PSD and `B ∪ {k} ∪ r` is not, the greedy over `pre ++ k :: r` drops
`pre` and keeps `k`. -/
lemma shrink_split {B : Finset (Fin n)} (hBS : ∀ l ∈ B, c.inS l) (hx : x ∈ B) (k : Fin n) (r : List (Fin n))
    (hpsd : UGStrategy.PSDon c.G (B ∪ r.toFinset)) (hnp : ¬ UGStrategy.PSDon c.G (insert k B ∪ r.toFinset)) :
    ∀ pre : List (Fin n), (∀ l ∈ pre ++ k :: r, c.inS l) → (pre ++ k :: r).Nodup →
      (∀ l ∈ pre ++ k :: r, l ∉ B) →
      shrink c F x (pre ++ k :: r) (B ∪ (pre ++ k :: r).toFinset) = shrink c F x r (insert k B ∪ r.toFinset)
  | [], hS, hnd, hdis => by
    simp only [List.nil_append] at hS hnd hdis ⊢
    have hkB := hdis k (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.1 hnd
    have e : (B ∪ (k :: r).toFinset).erase k = B ∪ r.toFinset := by
      ext m; by_cases hm : m = k
      · subst hm; simp [hkB, hnd'.1]
      · simp [hm]
    have hni : ¬ isIndef (test c F ((B ∪ (k :: r).toFinset).erase k)) = true := by
      rw [e, test_indef_iff hc hF (fun m hm => by
        rcases mem_union.1 hm with h | h
        · exact hBS m h
        · exact hS m (List.mem_cons_of_mem _ (List.mem_toFinset.1 h)))]
      exact fun h => h hpsd
    rw [shrink, if_neg (fun h => hni h.2)]
    congr 1
    ext m; simp
  | a :: pre, hS, hnd, hdis => by
    have haB := hdis a (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.1 hnd
    have hax : a ≠ x := fun h => haB (h ▸ hx)
    have e : (B ∪ (a :: (pre ++ k :: r)).toFinset).erase a = B ∪ (pre ++ k :: r).toFinset := by
      ext m; by_cases hm : m = a
      · subst hm; simp only [mem_erase, ne_eq, not_true_eq_false, false_and, false_iff]
        intro h; rcases mem_union.1 h with h | h
        · exact haB h
        · exact hnd'.1 (List.mem_toFinset.1 h)
      · simp [hm]
    have hind : isIndef (test c F ((B ∪ (a :: (pre ++ k :: r)).toFinset).erase a)) = true := by
      rw [e, test_indef_iff hc hF (fun m hm => by
        rcases mem_union.1 hm with h | h
        · exact hBS m h
        · exact hS m (by simp only [List.cons_append, List.mem_cons]; exact Or.inr (List.mem_toFinset.1 h)))]
      intro h
      refine hnp (psd_mono (fun m hm => ?_) h)
      rcases mem_union.1 hm with h | h
      · rcases mem_insert.1 h with rfl | h
        · exact mem_union_right _ (by simp)
        · exact mem_union_left _ h
      · exact mem_union_right _ (by simp [List.mem_toFinset.1 h])
    rw [List.cons_append, shrink, if_pos ⟨hax, hind⟩, e]
    exact shrink_split hBS hx k r hpsd hnp pre (fun m hm => hS m (by simp [hm]))
      (by simpa using hnd'.2) (fun m hm => hdis m (by simp [hm]))

end Greedy

/-! ### Specification of the top-down insertion -/

lemma tdIns_spec {c : Ctx n} (hc : CtxOK c) {adj : Fin n → List (Fin n)} :
    ∀ (ls : List (Fin n)) (P : Finset (Fin n)) (b g : Vec n), GI c P b → (∀ l ∈ P, g l = gb c.G b l) →
      (∀ i ∈ ls, c.inS i) → ls.Nodup → (∀ i ∈ ls, i ∉ P) → AdjOK c adj (P ∪ ls.toFinset) →
      (∀ b' g', (tdIns c.G adj ls P b g).val = .all b' g' →
          GI c (P ∪ ls.toFinset) b' ∧ ∀ l ∈ P ∪ ls.toFinset, g' l = gb c.G b' l) ∧
        (∀ k r, (tdIns c.G adj ls P b g).val = .stop k r → ∃ pre, ls = pre ++ k :: r ∧
          UGStrategy.PSDon c.G (P ∪ r.toFinset) ∧ ¬ UGStrategy.PSDon c.G (insert k P ∪ r.toFinset)) ∧
        (tdIns c.G adj ls P b g).val ≠ .oof
  | [], P, b, g, hgi, hgv, _, _, _, _ => by
    refine ⟨fun b' g' h => ?_, fun k r h => by simp [tdIns] at h, by simp [tdIns]⟩
    simp only [tdIns, val_pure, TD.all.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simpa using ⟨hgi, hgv⟩
  | l :: ls, P, b, g, hgi, hgv, hS, hnd, hdis, hadj => by
    have hnd' := List.nodup_cons.1 hnd
    have hadj' : AdjOK c adj (P ∪ ls.toFinset) := hadj.mono (by
      intro m hm; rcases mem_union.1 hm with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (by simp [List.mem_toFinset.1 h]))
    obtain ⟨i1, i2, i3⟩ := tdIns_spec hc ls P b g hgi hgv (fun i hi => hS i (List.mem_cons_of_mem _ hi)) hnd'.2
      (fun i hi => hdis i (List.mem_cons_of_mem _ hi)) hadj'
    simp only [tdIns, val_bind]
    rcases hr : (tdIns c.G adj ls P b g).val with ⟨k, r⟩ | ⟨b₁, g₁⟩ | _
    · obtain ⟨pre, he, h1, h2⟩ := i2 k r hr
      refine ⟨fun _ _ h => by simp at h, fun k' r' h => ?_, by simp⟩
      simp only [val_pure, TD.stop.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨l :: pre, by simp [he], h1, h2⟩
    · obtain ⟨hgi₁, hgv₁⟩ := i1 b₁ g₁ hr
      have hlS := hS l (List.mem_cons_self ..)
      have hlP : l ∉ P ∪ ls.toFinset := by
        intro h; rcases mem_union.1 h with h | h
        · exact hdis l (List.mem_cons_self ..) h
        · exact hnd'.1 (List.mem_toFinset.1 h)
      have e : insert l (P ∪ ls.toFinset) = P ∪ (l :: ls).toFinset := by
        rw [List.toFinset_cons, Finset.union_insert]
      obtain ⟨j1, j2, j3⟩ := insG_spec hc hgi₁ hgv₁ hlS hlP (by rw [e]; exact hadj)
      simp only [val_bind]
      rcases hq : (insG c.G adj (P ∪ ls.toFinset) l b₁ g₁).val with ⟨b₂, g₂⟩ | _ | _
      · refine ⟨fun b' g' h => ?_, fun _ _ h => by simp at h, by simp⟩
        simp only [val_pure, TD.all.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [← e]; exact j1 b₂ g₂ hq
      · refine ⟨fun _ _ h => by simp at h, fun k r h => ?_, by simp⟩
        simp only [val_pure, TD.stop.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨[], rfl, psd_of_GI hc hgi₁, fun h => j2 hq ?_⟩
        rwa [Finset.insert_union] at h
      · exact absurd hq j3
    · exact absurd hr i3

/-- **The top-down rounds compute the greedy deletion** (`shrink`), for an indefinite start `B ∪ rest`. -/
theorem witR_eq {c : Ctx n} (hc : CtxOK c) {F : EvFuel} (hF : 6 * n < F.grow) {adj : Fin n → List (Fin n)}
    (x : Fin n) : ∀ (f : ℕ) (B : Finset (Fin n)) (rest : List (Fin n)), rest.length < f →
      x ∈ B → (∀ l ∈ B, c.inS l) → (∀ l ∈ rest, c.inS l) → rest.Nodup → (∀ l ∈ rest, l ∉ B) →
      AdjOK c adj (B ∪ rest.toFinset) → ¬ UGStrategy.PSDon c.G (B ∪ rest.toFinset) →
      (witR c.G adj f B rest).val = shrink c F x rest (B ∪ rest.toFinset)
  | 0, _, _, hf, _, _, _, _, _, _, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, B, rest, hf, hx, hBS, hS, hnd, hdis, hadj, hnp => by
    have hadjB : AdjOK c adj B := hadj.mono subset_union_left
    obtain ⟨i1, i2, i3⟩ := insL_spec hc (adj := adj) (toL B) ∅ 0 0 (GI.empty c) (by simp)
      (fun i hi => hBS i (mem_toL.1 hi)) (toL_nodup B) (by simp) (by simpa [toL_toFinset] using hadjB)
    simp only [empty_union, toL_toFinset] at i1 i2
    simp only [witR, val_bind, val_tick]
    rcases hr : (insL c.G adj (toL B) ∅ 0 0).val with ⟨bB, gB⟩ | _ | _
    · obtain ⟨hgiB, hgvB⟩ := i1 bB gB hr
      obtain ⟨t1, t2, t3⟩ := tdIns_spec hc rest B bB gB hgiB hgvB hS hnd hdis hadj
      simp only [val_bind]
      rcases ht : (tdIns c.G adj rest B bB gB).val with ⟨k, r⟩ | ⟨b₁, g₁⟩ | _
      · obtain ⟨pre, he, hpsd, hnp'⟩ := t2 k r ht
        subst he
        rw [shrink_split hc hF x hBS hx k r hpsd hnp' pre hS hnd hdis]
        have hkB : k ∉ B := hdis k (by simp)
        have hnd2 := (List.nodup_append.1 hnd).2.1
        refine witR_eq hc hF x f (insert k B) r ?_ (mem_insert_of_mem hx) ?_ ?_ (List.nodup_cons.1 hnd2).2 ?_ ?_ hnp'
        · simp only [List.length_append, List.length_cons] at hf; omega
        · intro l hl; rcases mem_insert.1 hl with rfl | hl
          · exact hS l (by simp)
          · exact hBS l hl
        · exact fun l hl => hS l (by simp [hl])
        · intro l hl hlk
          rcases mem_insert.1 hlk with rfl | hlk
          · exact (List.nodup_cons.1 hnd2).1 hl
          · exact hdis l (by simp [hl]) hlk
        · refine hadj.mono fun m hm => ?_
          rcases mem_union.1 hm with h | h
          · rcases mem_insert.1 h with rfl | h
            · exact mem_union_right _ (by simp)
            · exact mem_union_left _ h
          · exact mem_union_right _ (by simp [List.mem_toFinset.1 h])
      · exact absurd (psd_of_GI hc (t1 b₁ g₁ ht).1) hnp
      · exact absurd ht t3
    · simp only [val_pure]
      exact (shrink_drop hc hF x hBS hx (i2 hr) rest hS hnd hdis).symm
    · exact absurd hr i3

/-- **The eviction set by top-down rounds** (`x ∉ A`, `insert x A` indefinite). -/
theorem witR_witnessSet {c : Ctx n} (hc : CtxOK c) {F : EvFuel} (hF : 6 * n < F.grow)
    {adj : Fin n → List (Fin n)} {x : Fin n} {A : Finset (Fin n)} (hxS : c.inS x) (hAS : ∀ l ∈ A, c.inS l)
    (hxA : x ∉ A) (hadj : AdjOK c adj (insert x A)) (hnp : ¬ UGStrategy.PSDon c.G (insert x A)) :
    (witR c.G adj (n + 1) {x} (toL A)).val = witnessSet c F x A := by
  have e : ({x} : Finset (Fin n)) ∪ (toL A).toFinset = insert x A := by
    rw [toL_toFinset]; rfl
  unfold witnessSet
  rw [← e]
  refine witR_eq hc hF x (n + 1) {x} (toL A) ?_ (mem_singleton_self x) (by simpa using hxS)
    (fun l hl => hAS l (mem_toL.1 hl)) (toL_nodup A) (fun l hl hlx => hxA (by
      rw [mem_singleton.1 hlx] at hl; exact mem_toL.1 hl)) (by rwa [e]) (by rwa [e])
  have := (toL_nodup A).length_le_card
  simp only [Fintype.card_fin] at this; omega

/-! ### Costs -/

/-- Size of the adjacency data of `U`: `Σ_{l∈U} (34|adj l| + 34)`. -/
def Dw (adj : Fin n → List (Fin n)) (U : Finset (Fin n)) : ℕ := ∑ l ∈ U, (34 * (adj l).length + 34)

lemma Dw_mono (adj : Fin n → List (Fin n)) {U V : Finset (Fin n)} (h : U ⊆ V) : Dw adj U ≤ Dw adj V :=
  Finset.sum_le_sum_of_subset h

lemma sum_map_eq_Dw (adj : Fin n → List (Fin n)) {ls : List (Fin n)} (hnd : ls.Nodup) :
    (ls.map fun j => 34 * (adj j).length + 34).sum = Dw adj ls.toFinset := by
  unfold Dw; rw [List.sum_toFinset _ hnd]

lemma Ψg_le_Dw {c : Ctx n} {adj : Fin n → List (Fin n)} {P : Finset (Fin n)} {b : Vec n} (h : GrowOK c P b) :
    Ψg adj P b ≤ Dw adj P :=
  Finset.sum_le_sum fun l hl => by
    have := h.pos l hl
    have h5 : (6 - b l).toNat ≤ 5 := by omega
    nlinarith

/-- The potential left after a top-down outcome. -/
def TDfin (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) : TD n → ℕ
  | .all b _ => Ψg adj P b
  | _ => 0

lemma tdIns_cost {c : Ctx n} (hc : CtxOK c) {adj : Fin n → List (Fin n)} :
    ∀ (ls : List (Fin n)) (P : Finset (Fin n)) (b g : Vec n), GI c P b → (∀ l ∈ P, g l = gb c.G b l) →
      (∀ i ∈ ls, c.inS i) → ls.Nodup → (∀ i ∈ ls, i ∉ P) → AdjOK c adj (P ∪ ls.toFinset) →
      (tdIns c.G adj ls P b g).cost + TDfin adj (P ∪ ls.toFinset) (tdIns c.G adj ls P b g).val ≤
        Ψg adj P b + (ls.map fun j => 34 * (adj j).length + 34).sum
  | [], P, b, g, _, _, _, _, _, _ => by simp [tdIns, TDfin]
  | l :: ls, P, b, g, hgi, hgv, hS, hnd, hdis, hadj => by
    have hnd' := List.nodup_cons.1 hnd
    have hadj' : AdjOK c adj (P ∪ ls.toFinset) := hadj.mono (by
      intro m hm; rcases mem_union.1 hm with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (by simp [List.mem_toFinset.1 h]))
    have ih := tdIns_cost hc ls P b g hgi hgv (fun i hi => hS i (List.mem_cons_of_mem _ hi)) hnd'.2
      (fun i hi => hdis i (List.mem_cons_of_mem _ hi)) hadj'
    obtain ⟨i1, -, -⟩ := tdIns_spec hc ls P b g hgi hgv (fun i hi => hS i (List.mem_cons_of_mem _ hi)) hnd'.2
      (fun i hi => hdis i (List.mem_cons_of_mem _ hi)) hadj'
    simp only [tdIns, cost_bind, val_bind, List.map_cons, List.sum_cons]
    rcases hr : (tdIns c.G adj ls P b g).val with ⟨k, r⟩ | ⟨b₁, g₁⟩ | _ <;> rw [hr] at ih <;>
      simp only [TDfin] at ih
    · simp only [TDfin, cost_pure, val_pure]; omega
    · have hgi₁ := (i1 b₁ g₁ hr).1
      have hlP : l ∉ P ∪ ls.toFinset := by
        intro h; rcases mem_union.1 h with h | h
        · exact hdis l (List.mem_cons_self ..) h
        · exact hnd'.1 (List.mem_toFinset.1 h)
      have e : insert l (P ∪ ls.toFinset) = P ∪ (l :: ls).toFinset := by
        rw [List.toFinset_cons, Finset.union_insert]
      have hc2 := insG_cost c.G adj g₁ hlP hgi₁.ok.le6'
      simp only [cost_bind, val_bind]
      rcases hq : (insG c.G adj (P ∪ ls.toFinset) l b₁ g₁).val with ⟨b₂, g₂⟩ | _ | _ <;> rw [hq] at hc2 <;>
        simp only [Ψfin] at hc2 <;> simp only [cost_pure, val_pure, TDfin]
      · rw [← e]; omega
      · omega
      · omega
    · simp only [TDfin, cost_pure, val_pure]; omega

lemma witR_sub (G : Mat n) (adj : Fin n → List (Fin n)) :
    ∀ (f : ℕ) (B : Finset (Fin n)) (rest : List (Fin n)), B ⊆ (witR G adj f B rest).val
  | 0, B, rest => by simp [witR]
  | f + 1, B, rest => by
    simp only [witR, val_bind]
    rcases hr : (insL G adj (toL B) ∅ 0 0).val with ⟨bB, gB⟩ | _ | _
    · simp only [val_bind]
      rcases ht : (tdIns G adj rest B bB gB).val with ⟨k, r⟩ | ⟨b₁, g₁⟩ | _
      · exact (subset_insert _ _).trans (witR_sub G adj f _ _)
      · exact subset_union_left
      · exact subset_refl _
    · exact subset_refl _
    · exact subset_refl _

/-- **Cost of the rounds**: at most `|result| − |B| + 1` rounds of `3·Dw(B ∪ rest)` each. -/
theorem witR_cost {c : Ctx n} (hc : CtxOK c) {adj : Fin n → List (Fin n)} :
    ∀ (f : ℕ) (B : Finset (Fin n)) (rest : List (Fin n)), B.Nonempty → (∀ l ∈ B, c.inS l) →
      (∀ l ∈ rest, c.inS l) → rest.Nodup → (∀ l ∈ rest, l ∉ B) → AdjOK c adj (B ∪ rest.toFinset) →
      (witR c.G adj f B rest).cost ≤
        ((witR c.G adj f B rest).val.card + 1 - B.card) * (3 * Dw adj (B ∪ rest.toFinset))
  | 0, B, rest, _, _, _, _, _, _ => by simp [witR]
  | f + 1, B, rest, hne, hBS, hS, hnd, hdis, hadj => by
    have hadjB : AdjOK c adj B := hadj.mono subset_union_left
    obtain ⟨i1, -, -⟩ := insL_spec hc (adj := adj) (toL B) ∅ 0 0 (GI.empty c) (by simp)
      (fun i hi => hBS i (mem_toL.1 hi)) (toL_nodup B) (by simp) (by simpa [toL_toFinset] using hadjB)
    simp only [empty_union, toL_toFinset] at i1
    have hB0 := insL_cost c.G adj (toL B) ∅ 0 0 (by simp) (toL_nodup B) (by simp)
    rw [sum_map_eq_Dw adj (toL_nodup B), toL_toFinset] at hB0
    simp only [Ψg, sum_empty, zero_add] at hB0
    have hDU : Dw adj (B ∪ rest.toFinset) = Dw adj B + Dw adj rest.toFinset := by
      unfold Dw; rw [sum_union (by
        rw [Finset.disjoint_left]; intro a ha hb; exact hdis a (List.mem_toFinset.1 hb) ha)]
    have hDB : 34 ≤ Dw adj B := by
      obtain ⟨a, ha⟩ := hne
      unfold Dw
      have := Finset.single_le_sum (f := fun l => 34 * (adj l).length + 34) (fun _ _ => Nat.zero_le _) ha
      simp only at this; omega
    have hDr : rest.length ≤ Dw adj rest.toFinset := by
      unfold Dw
      rw [← List.toFinset_card_of_nodup hnd, card_eq_sum_ones]
      exact Finset.sum_le_sum fun _ _ => by omega
    simp only [witR, cost_bind, cost_tick, val_bind, val_tick]
    rcases hr : (insL c.G adj (toL B) ∅ 0 0).val with ⟨bB, gB⟩ | _ | _
    · obtain ⟨hgiB, hgvB⟩ := i1 bB gB hr
      have htd := tdIns_cost hc rest B bB gB hgiB hgvB hS hnd hdis hadj
      rw [sum_map_eq_Dw adj hnd] at htd
      have hΨ := Ψg_le_Dw (adj := adj) hgiB.ok
      obtain ⟨t1, t2, -⟩ := tdIns_spec hc rest B bB gB hgiB hgvB hS hnd hdis hadj
      simp only [cost_bind, val_bind]
      rcases ht : (tdIns c.G adj rest B bB gB).val with ⟨k, r⟩ | ⟨b₁, g₁⟩ | _ <;> rw [ht] at htd <;>
        simp only [TDfin] at htd
      · obtain ⟨pre, he, -, -⟩ := t2 k r ht
        subst he
        dsimp only
        have hkB : k ∉ B := hdis k (by simp)
        have hnd2 := (List.nodup_append.1 hnd).2.1
        have hsub : insert k B ∪ r.toFinset ⊆ B ∪ (pre ++ k :: r).toFinset := by
          intro m hm
          rcases mem_union.1 hm with h | h
          · rcases mem_insert.1 h with rfl | h
            · exact mem_union_right _ (by simp)
            · exact mem_union_left _ h
          · exact mem_union_right _ (by simp [List.mem_toFinset.1 h])
        have ih := witR_cost hc f (insert k B) r ⟨k, mem_insert_self _ _⟩ (fun l hl => by
            rcases mem_insert.1 hl with rfl | hl
            · exact hS l (by simp)
            · exact hBS l hl) (fun l hl => hS l (by simp [hl])) (List.nodup_cons.1 hnd2).2
          (fun l hl hlk => by
            rcases mem_insert.1 hlk with rfl | hlk
            · exact (List.nodup_cons.1 hnd2).1 hl
            · exact hdis l (by simp [hl]) hlk) (hadj.mono hsub)
        have hmono := Dw_mono adj hsub
        have hsubv := witR_sub c.G adj f (insert k B) r
        have hcard : (insert k B).card ≤ (witR c.G adj f (insert k B) r).val.card := card_le_card hsubv
        rw [card_insert_of_notMem hkB] at hcard ih
        have hih2 : (witR c.G adj f (insert k B) r).cost ≤
            ((witR c.G adj f (insert k B) r).val.card - B.card) * (3 * Dw adj (B ∪ (pre ++ k :: r).toFinset)) :=
          ih.trans (Nat.mul_le_mul (by omega) (by omega))
        set V := (witR c.G adj f (insert k B) r).val.card
        set D := Dw adj (B ∪ (pre ++ k :: r).toFinset)
        have hround : (pre ++ k :: r).length + 2 + Dw adj B + (Dw adj B + Dw adj (pre ++ k :: r).toFinset) ≤
            3 * D := by omega
        have : (V + 1 - B.card) * (3 * D) = (V - B.card) * (3 * D) + 3 * D := by
          rw [show V + 1 - B.card = (V - B.card) + 1 by omega, add_mul, one_mul]
        rw [this]
        omega
      · simp only [cost_pure, val_pure]
        have := card_le_card (subset_union_left (s₁ := B) (s₂ := rest.toFinset))
        have h1 : 1 ≤ (B ∪ rest.toFinset).card + 1 - B.card := by omega
        have := Nat.le_mul_of_pos_left (3 * Dw adj (B ∪ rest.toFinset)) h1
        omega
      · simp only [cost_pure, val_pure]
        have h1 : 1 ≤ B.card + 1 - B.card := by omega
        have := Nat.le_mul_of_pos_left (3 * Dw adj (B ∪ rest.toFinset)) h1
        omega
    · simp only [cost_pure, val_pure]
      have h1 : 1 ≤ B.card + 1 - B.card := by omega
      have := Nat.le_mul_of_pos_left (3 * Dw adj (B ∪ rest.toFinset)) h1
      omega
    · simp only [cost_pure, val_pure]
      have h1 : 1 ≤ B.card + 1 - B.card := by omega
      have := Nat.le_mul_of_pos_left (3 * Dw adj (B ∪ rest.toFinset)) h1
      omega

end QuiverMutation.SimpleDesc.Evict

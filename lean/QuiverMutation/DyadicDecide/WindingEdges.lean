import QuiverMutation.DyadicDecide.WindingBasis

/-!
# Edges, arrows, non-tree arrows (DYAD3)

Membership and nodup for `edgesL`, `arrowsL`, `colL`; `edgeIdx` on joined pairs (`< |edgesL|`, injective on
unordered pairs); `eF B a b` is the indicator of `edgeIdx B a b`; `card_nontree`: the fundamental cycles are as many
as the non-tree arrows (`|fam0 B| = |colL B|`).
-/

namespace QuiverMutation.Dyadic.Wind

variable {n : ℕ}

lemma mem_edgesL {B : Mat n} {e : Fin n × Fin n} : e ∈ edgesL B ↔ e.1 < e.2 ∧ B e.1 e.2 ≠ 0 := by
  obtain ⟨a, b⟩ := e
  simp only [edgesL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', b', h, rfl, rfl⟩; exact h
  · intro h; exact ⟨a, b, h, rfl, rfl⟩

lemma nodup_edgesL (B : Mat n) : (edgesL B).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun a _ => ?_, ?_⟩
  · refine (List.nodup_finRange n).filterMap fun b b' x hb hb' => ?_
    have h1 : (a, b) = x := by split_ifs at hb <;> simp_all
    have h2 : (a, b') = x := by split_ifs at hb' <;> simp_all
    rw [← h2] at h1; exact (Prod.mk.inj h1).2
  · refine (List.nodup_finRange n).imp fun {a a'} hne => ?_
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro x hx hx'
    simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.ite_none_right_eq_some,
      Option.some.injEq] at hx hx'
    obtain ⟨b, -, rfl⟩ := hx
    obtain ⟨b', -, e⟩ := hx'
    exact hne (congrArg Prod.fst e).symm

lemma mem_arrowsL {B : Mat n} {e : Fin n × Fin n} : e ∈ arrowsL B ↔ 0 < B e.1 e.2 := by
  obtain ⟨a, b⟩ := e
  simp only [arrowsL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨a', b', h, rfl, rfl⟩; exact h
  · intro h; exact ⟨a, b, h, rfl, rfl⟩

lemma nodup_arrowsL (B : Mat n) : (arrowsL B).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun a _ => ?_, ?_⟩
  · refine (List.nodup_finRange n).filterMap fun b b' x hb hb' => ?_
    have h1 : (a, b) = x := by split_ifs at hb <;> simp_all
    have h2 : (a, b') = x := by split_ifs at hb' <;> simp_all
    rw [← h2] at h1; exact (Prod.mk.inj h1).2
  · refine (List.nodup_finRange n).imp fun {a a'} hne => ?_
    show List.Disjoint _ _
    rw [List.disjoint_left]
    intro x hx hx'
    simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.ite_none_right_eq_some,
      Option.some.injEq] at hx hx'
    obtain ⟨b, -, rfl⟩ := hx
    obtain ⟨b', -, e⟩ := hx'
    exact hne (congrArg Prod.fst e).symm

/-! ### Edge indices -/

lemma minmax_mem {B : Mat n} (hB : IsSkew B) {a b : Fin n} (h : B a b ≠ 0) : (min a b, max a b) ∈ edgesL B := by
  have hne : a ≠ b := ne_of_joined hB h
  rw [mem_edgesL]
  rcases lt_or_gt_of_ne hne with hab | hab
  · simp only [min_eq_left hab.le, max_eq_right hab.le]; exact ⟨hab, h⟩
  · simp only [min_eq_right hab.le, max_eq_left hab.le]
    exact ⟨hab, by rw [hB]; exact neg_ne_zero.2 h⟩

lemma edgeIdx_lt {B : Mat n} (hB : IsSkew B) {a b : Fin n} (h : B a b ≠ 0) :
    edgeIdx B a b < (edgesL B).length :=
  List.idxOf_lt_length_of_mem (minmax_mem hB h)

lemma edgesL_edgeIdx {B : Mat n} (hB : IsSkew B) {a b : Fin n} (h : B a b ≠ 0) :
    (edgesL B)[edgeIdx B a b]'(edgeIdx_lt hB h) = (min a b, max a b) :=
  List.getElem_idxOf (edgeIdx_lt hB h)

lemma edgeIdx_inj {B : Mat n} (hB : IsSkew B) {a b c d : Fin n} (h1 : B a b ≠ 0) (h2 : B c d ≠ 0)
    (e : edgeIdx B a b = edgeIdx B c d) : (min a b, max a b) = (min c d, max c d) := by
  rw [← edgesL_edgeIdx hB h1, ← edgesL_edgeIdx hB h2]
  simp only [e]

lemma edgeIdx_comm (B : Mat n) (a b : Fin n) : edgeIdx B b a = edgeIdx B a b := by
  unfold edgeIdx; rw [min_comm, max_comm]

lemma edgeIdx_of_mem {B : Mat n} {e : Fin n × Fin n} (h : e ∈ edgesL B) :
    edgeIdx B e.1 e.2 = (edgesL B).idxOf e := by
  have := (mem_edgesL.1 h).1
  unfold edgeIdx; rw [min_eq_left this.le, max_eq_right this.le]

lemma bitsOf_shift (e j : ℕ) : bitsOf (1 <<< e) j = if j = e then 1 else 0 := by
  unfold bitsOf
  rw [Nat.testBit_shiftLeft]
  by_cases h : j = e
  · subst h; simp
  · rw [if_neg h, if_neg]
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.testBit_one_eq_true_iff_self_eq_zero]
    intro hj; omega

lemma eF_apply (B : Mat n) (a b : Fin n) (j : ℕ) : eF B a b j = if j = edgeIdx B a b then 1 else 0 :=
  bitsOf_shift _ _

/-! ### Non-tree arrows and the count -/

variable {m : ℕ} {B : Mat (m + 1)}

lemma isTreeE_swap (par : Fin (m + 1) → Option (Fin (m + 1))) (a b : Fin (m + 1)) :
    isTreeE par (a, b) ↔ isTreeE par (b, a) := by unfold isTreeE; simp only; tauto

lemma mem_colL {e : Fin (m + 1) × Fin (m + 1)} : e ∈ colL B ↔ 0 < B e.1 e.2 ∧ ¬ isTreeE (bfs B).par e := by
  unfold colL isTreeE
  rw [List.mem_filter, mem_arrowsL]
  simp only [decide_eq_true_eq, ne_eq]
  tauto

lemma nodup_colL (B : Mat (m + 1)) : (colL B).Nodup := (nodup_arrowsL B).filter _

/-- The unordered pair of an arrow. -/
def unord (e : Fin (m + 1) × Fin (m + 1)) : Fin (m + 1) × Fin (m + 1) := (min e.1 e.2, max e.1 e.2)

lemma card_nontree (hB : IsSkew B) :
    ((edgesL B).filter fun e => ¬ isTreeE (bfs B).par e).length = (colL B).length := by
  have hnd1 : ((colL B).map unord).Nodup := by
    refine (nodup_colL B).map_on fun x hx y hy hxy => ?_
    rw [mem_colL] at hx hy
    obtain ⟨u, v⟩ := x
    obtain ⟨u', v'⟩ := y
    simp only [unord, Prod.mk.injEq] at hxy hx hy
    have huv : u ≠ v := ne_of_joined hB hx.1.ne'
    have huv' : u' ≠ v' := ne_of_joined hB hy.1.ne'
    rcases lt_or_gt_of_ne huv with h1 | h1 <;> rcases lt_or_gt_of_ne huv' with h2 | h2 <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1.le, h2.le] at hxy <;>
      obtain ⟨rfl, rfl⟩ := hxy
    · rfl
    · have := hB u v; linarith [hx.1, hy.1]
    · have := hB u v; linarith [hx.1, hy.1]
    · rfl
  have hnd2 := (nodup_edgesL B).filter (fun e => decide ¬ isTreeE (bfs B).par e)
  have hperm : List.Perm ((colL B).map unord) ((edgesL B).filter fun e => ¬ isTreeE (bfs B).par e) := by
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro x
    rw [List.mem_map, List.mem_filter, mem_edgesL]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨u, v⟩, he, rfl⟩
      rw [mem_colL] at he
      obtain ⟨hpos, hnt⟩ := he
      have huv : u ≠ v := ne_of_joined hB hpos.ne'
      have hm := mem_edgesL.1 (minmax_mem hB hpos.ne')
      refine ⟨hm, ?_⟩
      simp only [unord]
      rcases lt_or_gt_of_ne huv with h | h
      · simp only [min_eq_left h.le, max_eq_right h.le]; exact hnt
      · simp only [min_eq_right h.le, max_eq_left h.le]; rwa [isTreeE_swap]
    · rintro ⟨⟨hab, hB0⟩, hnt⟩
      obtain ⟨a, b⟩ := x
      simp only at hab hB0 hnt
      rcases lt_or_gt_of_ne hB0 with hneg | hpos
      · refine ⟨(b, a), mem_colL.2 ⟨by rw [hB]; simp only; linarith, by rwa [isTreeE_swap]⟩, ?_⟩
        simp [unord, min_eq_right hab.le, max_eq_left hab.le]
      · exact ⟨(a, b), mem_colL.2 ⟨hpos, hnt⟩, by simp [unord, min_eq_left hab.le, max_eq_right hab.le]⟩
  rw [← hperm.length_eq, List.length_map]

lemma length_fam0 (hB : IsSkew B) : (fam0 B).length = (colL B).length := by
  rw [← card_nontree hB]; simp [fam0]

end QuiverMutation.Dyadic.Wind

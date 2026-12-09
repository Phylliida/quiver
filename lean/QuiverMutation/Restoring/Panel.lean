import QuiverMutation.Restoring.RankTwo

/-!
# Commuting panels (RESTO, T6 input)

**Generic part** (any index type): if the entries of `E` vanish on `L × L` (`PZ E L`), mutations at letters of
`L` commute, `L` keeps this property, and the result of a word in `L` depends only on the parities of the letter
counts (`gmutateSeq_parity`).

**Rank two** (`Good2 B`: skew, rank `≤ 2`, no zero row): the class `cls B k = {j | b_kj = 0}` is an equivalence
class (`cls_eq_of_mem`), with vanishing entries (`pz_cls`), unchanged by mutation inside it (`cls_mutate`).
The canonical corner `can B L` of the panel `{μ_S B : S ⊆ L}` flips exactly the rows of `L` whose first nonzero
entry is negative; it is the same for every corner (`can_mutate`).
-/

namespace Restoring

open QuiverMutation Matrix Tang KDesc

/-! ### Generic: words in a set of mutually orthogonal letters -/

section Generic

variable {ι : Type*} [DecidableEq ι]

/-- The entries of `E` vanish on `L × L`. -/
def PZ (E : Matrix ι ι ℤ) (L : ι → Prop) : Prop := ∀ i j, L i → L j → E i j = 0

lemma PZ.gmutate {E : Matrix ι ι ℤ} {L : ι → Prop} (h : PZ E L) {k : ι} (hk : L k) : PZ (gmutate k E) L := by
  intro i j hi hj
  rw [gmutate_apply]
  split_ifs
  · rw [h i j hi hj, neg_zero]
  · rw [h i j hi hj, h i k hi hk, corr_zero_left, add_zero]

lemma PZ.gmutateSeq {E : Matrix ι ι ℤ} {L : ι → Prop} (h : PZ E L) :
    ∀ {m : List ι}, (∀ x ∈ m, L x) → PZ (gmutateSeq m E) L := by
  intro m
  induction m generalizing E with
  | nil => intro _; exact h
  | cons x m ih =>
    intro hm
    exact ih (h.gmutate (hm x (by simp))) (fun y hy => hm y (by simp [hy]))

lemma gmutateSeq_gmutate_comm {E : Matrix ι ι ℤ} {L : ι → Prop} (h : PZ E L) {k : ι} (hk : L k) :
    ∀ {m : List ι}, (∀ x ∈ m, L x) → gmutateSeq m (gmutate k E) = gmutate k (gmutateSeq m E) := by
  intro m
  induction m generalizing E with
  | nil => intro _; rfl
  | cons x m ih =>
    intro hm
    have hx : L x := hm x (by simp)
    have hm' : ∀ y ∈ m, L y := fun y hy => hm y (by simp [hy])
    simp only [gmutateSeq_cons]
    have hc : gmutate x (gmutate k E) = gmutate k (gmutate x E) := by
      by_cases hxk : x = k
      · rw [hxk]
      · exact gmutate_comm (Ne.symm hxk) (h k x hk hx) (h x k hx hk)
    rw [hc]
    exact ih (h.gmutate hx) hm'

lemma gmutateSeq_perm {E : Matrix ι ι ℤ} {L : ι → Prop} (h : PZ E L) {l l' : List ι}
    (hl : ∀ x ∈ l, L x) (hp : l.Perm l') : gmutateSeq l E = gmutateSeq l' E := by
  induction hp generalizing E with
  | nil => rfl
  | cons x _ ih =>
    simp only [gmutateSeq_cons]
    exact ih (h.gmutate (hl x (by simp))) (fun y hy => hl y (by simp [hy]))
  | swap x y l =>
    simp only [gmutateSeq_cons]
    have hx : L x := hl x (by simp)
    have hy : L y := hl y (by simp)
    by_cases hxy : x = y
    · rw [hxy]
    · first
        | rw [gmutate_comm (Ne.symm hxy) (h y x hy hx) (h x y hx hy)]
        | rw [gmutate_comm hxy (h x y hx hy) (h y x hy hx)]
  | trans _ _ ih₁ ih₂ =>
    rw [ih₁ h hl, ih₂ h (fun x hx => hl x (by rwa [List.Perm.mem_iff (by assumption)]))]

/-- A word in `L` with all letter counts even acts trivially. -/
lemma gmutateSeq_even {L : ι → Prop} :
    ∀ (N : ℕ) (l : List ι), l.length = N → ∀ {E : Matrix ι ι ℤ}, PZ E L → (∀ x ∈ l, L x) →
      (∀ x, l.count x % 2 = 0) → gmutateSeq l E = E := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro l hlen E h hl hev
    rcases l with _ | ⟨k, l⟩
    · rfl
    · have hk : L k := hl k (by simp)
      have hl' : ∀ y ∈ l, L y := fun y hy => hl y (by simp [hy])
      have hodd : l.count k % 2 = 1 := by
        have := hev k; rw [List.count_cons_self] at this; omega
      have hmem : k ∈ l := by
        by_contra hn; rw [List.count_eq_zero_of_not_mem hn] at hodd; omega
      have hp : l.Perm (k :: l.erase k) := List.perm_cons_erase hmem
      rw [gmutateSeq_cons, gmutateSeq_perm (h.gmutate hk) hl' hp, gmutateSeq_cons, gmutate_gmutate]
      have hlen' : (l.erase k).length < N := by
        rw [List.length_erase_of_mem hmem]; simp at hlen; omega
      refine ih _ hlen' _ rfl h (fun y hy => hl' y (List.mem_of_mem_erase hy)) ?_
      intro x
      have hx := hev x
      by_cases hxk : x = k
      · subst hxk
        rw [List.count_erase_self]; omega
      · rw [List.count_erase_of_ne hxk]
        rw [List.count_cons_of_ne (Ne.symm hxk)] at hx; exact hx

/-- **Parity lemma.** Two words in `L` with the same letter-count parities act identically. -/
theorem gmutateSeq_parity {E : Matrix ι ι ℤ} {L : ι → Prop} (h : PZ E L) {l l' : List ι}
    (hl : ∀ x ∈ l, L x) (hl' : ∀ x ∈ l', L x) (hpar : ∀ x, l.count x % 2 = l'.count x % 2) :
    gmutateSeq l E = gmutateSeq l' E := by
  have he := gmutateSeq_even _ (l ++ l'.reverse) rfl h
    (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact hl x hx
      · exact hl' x (List.mem_reverse.1 hx))
    (fun x => by rw [List.count_append, List.count_reverse]; have := hpar x; omega)
  rw [gmutateSeq_append] at he
  have h2 : ∀ X : Matrix ι ι ℤ, gmutateSeq l' (gmutateSeq l'.reverse X) = X := fun X => by
    simpa using gmutateSeq_reverse l'.reverse X
  have := congrArg (gmutateSeq l') he
  rwa [h2] at this

end Generic

/-! ### Rank two: classes and panels -/

variable {n : ℕ}

/-- Skew, rank `≤ 2`, no zero row. -/
structure Good2 (B : Mat n) : Prop where
  skew : IsSkew B
  rank : B.rank ≤ 2
  row : ∀ k, ∃ l, B k l ≠ 0

/-- The class of `k`: the vertices not adjacent to `k` (including `k`). -/
def cls (B : Mat n) (k : Fin n) : Finset (Fin n) := Finset.univ.filter (fun j => B k j = 0)

lemma mem_cls {B : Mat n} {k j : Fin n} : j ∈ cls B k ↔ B k j = 0 := by simp [cls]

lemma self_mem_cls {B : Mat n} (hs : IsSkew B) (k : Fin n) : k ∈ cls B k := by
  rw [mem_cls]; have := hs k k; omega

lemma cls_eq_of_mem {B : Mat n} (hG : Good2 B) {k j : Fin n} (h : j ∈ cls B k) : cls B j = cls B k := by
  rw [mem_cls] at h
  ext i
  rw [mem_cls, mem_cls]
  obtain ⟨l, hl⟩ := hG.row j
  obtain ⟨l', hl'⟩ := hG.row k
  constructor
  · intro hji; exact zero_trans hG.skew hG.rank hl h hji
  · intro hki
    have hjk : B j k = 0 := by rw [hG.skew k j, h, neg_zero]
    exact zero_trans hG.skew hG.rank hl' hjk hki

lemma pz_cls {B : Mat n} (hG : Good2 B) (k : Fin n) : PZ B (· ∈ cls B k) := by
  intro i j hi hj
  rw [mem_cls] at hi hj
  obtain ⟨l, hl⟩ := hG.row k
  have hik : B i k = 0 := by rw [hG.skew k i, hi, neg_zero]
  exact zero_trans hG.skew hG.rank hl hik hj

/-- Mutation at a letter of the class of `k` changes row `k` at most by a sign. -/
lemma row_mutate_of_mem {B : Mat n} {k k' : Fin n} (h : k' ∈ cls B k) (j : Fin n) :
    mutate k' B k j = if k = k' then -B k j else B k j := by
  rw [mem_cls] at h
  rw [mutate_eq_gmutate, gmutate_apply]
  by_cases hk : k = k'
  · simp [hk]
  · by_cases hj : j = k'
    · subst hj; simp [hk, h]
    · simp [hk, hj, h]

lemma cls_mutate {B : Mat n} {k k' : Fin n} (h : k' ∈ cls B k) : cls (mutate k' B) k = cls B k := by
  ext j
  rw [mem_cls, mem_cls, row_mutate_of_mem h]
  split_ifs <;> simp

/-- The first nonzero entry of `r` is negative. -/
def FirstNeg (r : Fin n → ℤ) : Prop := ∃ j, r j < 0 ∧ ∀ j' < j, r j' = 0

instance (r : Fin n → ℤ) : Decidable (FirstNeg r) := by unfold FirstNeg; infer_instance

lemma firstNeg_neg {r : Fin n → ℤ} (hr : ∃ l, r l ≠ 0) : FirstNeg (-r) ↔ ¬ FirstNeg r := by
  classical
  set S := Finset.univ.filter (fun j => r j ≠ 0) with hS
  have hne : S.Nonempty := by obtain ⟨l, hl⟩ := hr; exact ⟨l, by simp [hS, hl]⟩
  set j₀ := S.min' hne
  have hj₀ : r j₀ ≠ 0 := by have := S.min'_mem hne; simpa [hS] using this
  have hbefore : ∀ j' < j₀, r j' = 0 := by
    intro j' hj'
    by_contra hc
    have : j₀ ≤ j' := S.min'_le j' (by simp [hS, hc])
    exact absurd hj' (not_lt.2 this)
  have key : ∀ s : Fin n → ℤ, (∀ j, s j = 0 ↔ r j = 0) → (FirstNeg s ↔ s j₀ < 0) := by
    intro s hs
    constructor
    · rintro ⟨j, hj, hb⟩
      rcases lt_trichotomy j j₀ with hlt | heq | hgt
      · have := (hs j).2 (hbefore j hlt); omega
      · exact heq ▸ hj
      · have := hb j₀ hgt
        exact absurd ((hs j₀).1 this) hj₀
    · intro h
      exact ⟨j₀, h, fun j' hj' => (hs j').2 (hbefore j' hj')⟩
  rw [key (-r) (fun j => by simp), key r (fun j => Iff.rfl)]
  simp only [Pi.neg_apply, neg_neg_iff_pos, not_lt]
  constructor
  · intro h; exact le_of_lt h
  · intro h; exact lt_of_le_of_ne h (Ne.symm hj₀)

/-- The rows of `L` to flip to reach the canonical corner. -/
def flipList (B : Mat n) (L : Finset (Fin n)) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (i ∈ L ∧ FirstNeg (B i)))

/-- The canonical corner of the panel of `B` along `L`. -/
def can (B : Mat n) (L : Finset (Fin n)) : Mat n := mutateSeq (flipList B L) B

lemma mem_flipList {B : Mat n} {L : Finset (Fin n)} {i : Fin n} :
    i ∈ flipList B L ↔ i ∈ L ∧ FirstNeg (B i) := by
  simp [flipList]

lemma count_flipList (B : Mat n) (L : Finset (Fin n)) (i : Fin n) :
    (flipList B L).count i = if i ∈ L ∧ FirstNeg (B i) then 1 else 0 := by
  have hnd : (flipList B L).Nodup := (List.nodup_finRange n).filter _
  split_ifs with h
  · exact List.count_eq_one_of_mem hnd (mem_flipList.2 h)
  · exact List.count_eq_zero_of_not_mem (fun hm => h (mem_flipList.1 hm))

lemma flipList_sub (B : Mat n) (L : Finset (Fin n)) : ∀ x ∈ flipList B L, x ∈ L :=
  fun _ hx => (mem_flipList.1 hx).1

/-- Letter-count parity of the flip lists of two corners `B`, `μ_{k'} B` of a panel. -/
theorem count_flip_mutate {B : Mat n} (hG : Good2 B) {k k' : Fin n} (h : k' ∈ cls B k) (x : Fin n) :
    (k' :: flipList (mutate k' B) (cls B k)).count x % 2 = (flipList B (cls B k)).count x % 2 := by
  rw [List.count_cons, count_flipList, count_flipList]
  by_cases hx : x ∈ cls B k
  · have hrow : (mutate k' B) x = if x = k' then -(B x) else B x := by
      funext j
      rw [row_mutate_of_mem (by rw [cls_eq_of_mem hG hx]; exact h) j]
      split_ifs <;> rfl
    by_cases hxk : x = k'
    · subst hxk
      simp only [hrow, ↓reduceIte]
      have hfn := firstNeg_neg (hG.row x)
      by_cases hf : FirstNeg (B x)
      · have hf' : ¬ FirstNeg (-B x) := fun h' => (hfn.1 h') hf
        simp [hx, hf, hf']
      · have hf' : FirstNeg (-B x) := hfn.2 hf
        simp [hx, hf, hf']
    · simp only [hrow, if_neg hxk]
      simp [Ne.symm hxk]
  · have hxk : x ≠ k' := fun e => hx (e ▸ h)
    simp [hx, Ne.symm hxk]

/-- **The canonical corner is the same for all corners of a panel.** -/
theorem can_mutate {B : Mat n} (hG : Good2 B) {k k' : Fin n} (h : k' ∈ cls B k) :
    can (mutate k' B) (cls B k) = can B (cls B k) := by
  unfold can
  rw [← mutateSeq_cons, mutateSeq_eq_gmutateSeq, mutateSeq_eq_gmutateSeq]
  refine gmutateSeq_parity (pz_cls hG k) ?_ (flipList_sub B _) (count_flip_mutate hG h)
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h
  · exact flipList_sub _ _ x hx

end Restoring

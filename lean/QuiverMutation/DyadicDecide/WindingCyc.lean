import QuiverMutation.DyadicDecide.Winding

/-!
# List cycles, cyclic sums, chord splits (DYAD3)

* `LCyc B c`: `c` is a nodup list of length `≥ 3` whose cyclically consecutive entries are joined.
* `csum F c = Σ_{(a,b) ∈ steps c} F a b`; `csum_split`: for antisymmetric `F` (values in a commutative group),
  splitting `c = A ++ p :: M ++ q :: Z` along the chord `p — q` gives `csum c = csum (p :: M ++ [q]) +
  csum (q :: Z ++ A ++ [p])`.
* `findChordP` (the chord search of `chordless_cycle_basis`): `findChordP_some`, `findChordP_none`;
  `split_lcyc`: both halves of a chord split are shorter list cycles; `chordless_of_findChordP`: a list cycle
  without chord gives an `IsChordlessCycle`.
-/

namespace QuiverMutation.Dyadic.Wind

open Matrix

variable {n : ℕ}

/-- A list cycle. -/
structure LCyc (B : Mat n) (c : List (Fin n)) : Prop where
  three : 3 ≤ c.length
  nodup : c.Nodup
  chain : c.IsChain (fun a b => B a b ≠ 0)
  close : ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, B a b ≠ 0

/-! ### Sums over consecutive pairs -/

section Sums

variable {G : Type*} [AddCommGroup G]

/-- The sum of `F` over consecutive pairs of a list. -/
def psum (F : Fin n → Fin n → G) : List (Fin n) → G
  | [] => 0
  | [_] => 0
  | v :: w :: L => F v w + psum F (w :: L)

/-- The sum of `F` over the steps of a cycle. -/
def csum (F : Fin n → Fin n → G) (c : List (Fin n)) : G := ((steps c).map fun e => F e.1 e.2).sum

lemma psum_split (F : Fin n → Fin n → G) (L1 : List (Fin n)) (x : Fin n) (L2 : List (Fin n)) :
    psum F (L1 ++ x :: L2) = psum F (L1 ++ [x]) + psum F (x :: L2) := by
  induction L1 with
  | nil => cases L2 <;> simp [psum]
  | cons a L1 ih =>
    cases L1 with
    | nil => simp [psum]
    | cons b L1 =>
      simp only [List.cons_append] at ih ⊢
      rw [psum, psum, ih]; abel

lemma psum_zip (F : Fin n → Fin n → G) : ∀ (x : Fin n) (L : List (Fin n)),
    psum F (x :: L) = ((List.zip (x :: L) L).map fun e => F e.1 e.2).sum
  | _, [] => by simp [psum]
  | x, y :: L => by rw [psum, psum_zip F y L]; simp

lemma zip_append_single_left {α : Type*} : ∀ (L1 L2 : List α) (x : α), L2.length ≤ L1.length →
    List.zip (L1 ++ [x]) L2 = List.zip L1 L2
  | _, [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | a :: L1, b :: L2, x, h => by
    rw [List.cons_append, List.zip_cons_cons, List.zip_cons_cons,
      zip_append_single_left L1 L2 x (by simp at h; omega)]

lemma getLast_cons_append_single {α : Type*} (x w : α) (L : List α) (h : x :: (L ++ [w]) ≠ []) :
    (x :: (L ++ [w])).getLast h = w := by
  rw [List.getLast_cons (by simp), List.getLast_append_singleton]

lemma csum_cons (F : Fin n → Fin n → G) (t : Fin n) (T : List (Fin n)) :
    csum F (t :: T) = psum F (t :: (T ++ [t])) := by
  rw [csum, steps, psum_zip, List.rotate_cons_succ, List.rotate_zero]
  congr 2
  rw [← List.cons_append, zip_append_single_left _ _ _ (by simp)]

lemma psum_append_single (F : Fin n → Fin n → G) (x w : Fin n) (L : List (Fin n)) :
    psum F (x :: (L ++ [w])) = psum F (x :: L) + F ((x :: L).getLast (List.cons_ne_nil _ _)) w := by
  induction L generalizing x with
  | nil => simp [psum]
  | cons y L ih =>
    rw [List.cons_append, psum, ih, psum, List.getLast_cons_cons]; abel

@[simp] lemma psum_pair (F : Fin n → Fin n → G) (a b : Fin n) : psum F [a, b] = F a b := by simp [psum]

/-- **Chord split** of a cyclic sum. -/
lemma csum_split (F : Fin n → Fin n → G) (hF : ∀ a b, F a b + F b a = 0) (A M Z : List (Fin n))
    (p q : Fin n) : csum F (A ++ p :: (M ++ q :: Z)) =
      csum F (p :: (M ++ [q])) + csum F (q :: (Z ++ A ++ [p])) := by
  have hqp := hF q p
  have e2 : csum F (p :: (M ++ [q])) = psum F (p :: (M ++ [q])) + F q p := by
    rw [csum_cons]; simpa using psum_split F (p :: M) q [p]
  cases A with
  | nil =>
    have e1 : csum F (p :: (M ++ q :: Z)) = psum F (p :: (M ++ [q])) + psum F (q :: (Z ++ [p])) := by
      rw [csum_cons]; simpa using psum_split F (p :: M) q (Z ++ [p])
    have e3 : csum F (q :: (Z ++ [] ++ [p])) = psum F (q :: (Z ++ [p])) + F p q := by
      rw [csum_cons]; simpa using psum_split F (q :: Z) p [q]
    rw [List.nil_append, e1, e2, e3]
    rw [← add_zero (psum F (p :: (M ++ [q])) + psum F (q :: (Z ++ [p]))), ← hqp]; abel
  | cons a A =>
    have e1 : csum F (a :: A ++ p :: (M ++ q :: Z)) =
        psum F (a :: (A ++ [p])) + psum F (p :: (M ++ q :: (Z ++ [a]))) := by
      rw [List.cons_append, csum_cons]; simpa using psum_split F (a :: A) p (M ++ q :: (Z ++ [a]))
    have e1' : psum F (p :: (M ++ q :: (Z ++ [a]))) = psum F (p :: (M ++ [q])) + psum F (q :: (Z ++ [a])) := by
      simpa using psum_split F (p :: M) q (Z ++ [a])
    have e3' : psum F (a :: (A ++ [p, q])) = psum F (a :: (A ++ [p])) + F p q := by
      simpa using psum_split F (a :: A) p [q]
    have e3 : csum F (q :: (Z ++ a :: A ++ [p])) =
        psum F (q :: (Z ++ [a])) + (psum F (a :: (A ++ [p])) + F p q) := by
      rw [csum_cons, ← e3']; simpa using psum_split F (q :: Z) a (A ++ [p, q])
    rw [e1, e1', e2, e3]
    rw [← add_zero (psum F (a :: (A ++ [p])) + (psum F (p :: (M ++ [q])) + psum F (q :: (Z ++ [a])))),
      ← hqp]; abel

end Sums

/-! ### Chords -/

variable {m : ℕ} {B : Mat (m + 1)}

lemma mem_chordCands {k i j : ℕ} : (i, j) ∈ (List.range k).flatMap (fun i => (List.range k).filterMap fun j =>
    if i + 2 ≤ j ∧ (i, j) ≠ (0, k - 1) then some (i, j) else none) ↔
      i < k ∧ j < k ∧ i + 2 ≤ j ∧ (i, j) ≠ (0, k - 1) := by
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨i', hi', j', hj', ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨hi', hj', h1, h2⟩
  · rintro ⟨hi, hj, h1, h2⟩; exact ⟨i, hi, j, hj, ⟨h1, h2⟩, rfl, rfl⟩

lemma findChordP_some {c : List (Fin (m + 1))} {ij : ℕ × ℕ} (h : findChordP B c = some ij) :
    ij.1 + 2 ≤ ij.2 ∧ ij.2 < c.length ∧ ij ≠ (0, c.length - 1) ∧ B (c.getD ij.1 0) (c.getD ij.2 0) ≠ 0 := by
  unfold findChordP at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  obtain ⟨i, j⟩ := ij
  rw [mem_chordCands] at hm
  simp only [decide_eq_true_eq] at hp
  exact ⟨hm.2.2.1, hm.2.1, hm.2.2.2, hp⟩

lemma findChordP_none {c : List (Fin (m + 1))} (h : findChordP B c = none) :
    ∀ i j, i + 2 ≤ j → j < c.length → (i, j) ≠ (0, c.length - 1) → B (c.getD i 0) (c.getD j 0) = 0 := by
  intro i j h1 h2 h3
  unfold findChordP at h
  have := List.find?_eq_none.1 h (i, j) (mem_chordCands.2 ⟨by omega, h2, h1, h3⟩)
  simpa using this

/-! ### List cycles -/

lemma finRotate_val : ∀ {L : ℕ} (i : Fin L), (finRotate L i : ℕ) = (i + 1) % L
  | 0, i => i.elim0
  | L + 1, i => by
    rw [finRotate_succ_apply, Fin.val_add_one]
    split_ifs with h
    · rw [h, Fin.val_last, Nat.mod_self]
    · have : (i : ℕ) < L := Fin.val_lt_last h
      rw [Nat.mod_eq_of_lt (by omega)]

lemma LCyc.adj {cs : List (Fin (m + 1))} (h : LCyc B cs) (i : Fin cs.length) :
    B cs[i] cs[finRotate cs.length i] ≠ 0 := by
  have hr := finRotate_val i
  by_cases h1 : (i : ℕ) + 1 < cs.length
  · rw [Nat.mod_eq_of_lt h1] at hr
    have := List.isChain_iff_getElem.1 h.chain i h1
    simp only [Fin.getElem_fin, hr]; exact this
  · have hi' : (i : ℕ) = cs.length - 1 := by omega
    rw [show (i : ℕ) + 1 = cs.length by omega, Nat.mod_self] at hr
    simp only [Fin.getElem_fin, hr]
    exact h.close _ (by rw [List.getLast?_eq_getElem?]; simp [hi']) _ (by rw [List.head?_eq_getElem?]; simp)

lemma getLast?_cons_append_single {α : Type*} (x w : α) (L : List α) :
    (x :: (L ++ [w])).getLast? = some w := by
  rw [← List.cons_append, List.getLast?_append]; simp

lemma close_of {x w : Fin (m + 1)} {L : List (Fin (m + 1))} (h : B w x ≠ 0) :
    ∀ a ∈ (x :: (L ++ [w])).getLast?, ∀ b ∈ (x :: (L ++ [w])).head?, B a b ≠ 0 := by
  intro a ha b hb
  rw [getLast?_cons_append_single, Option.mem_some_iff] at ha
  rw [List.head?_cons, Option.mem_some_iff] at hb
  subst ha; subst hb; exact h

/-- Both halves of a chord split are shorter list cycles. -/
lemma split_lcyc (hB : IsSkew B) {A M Z : List (Fin (m + 1))} {p q : Fin (m + 1)}
    (h : LCyc B (A ++ p :: (M ++ q :: Z))) (hpq : B p q ≠ 0) (hM : M ≠ []) (hAZ : A ≠ [] ∨ Z ≠ []) :
    LCyc B (p :: (M ++ [q])) ∧ LCyc B (q :: (Z ++ A ++ [p])) ∧
      (p :: (M ++ [q])).length < (A ++ p :: (M ++ q :: Z)).length ∧
      (q :: (Z ++ A ++ [p])).length < (A ++ p :: (M ++ q :: Z)).length := by
  have hqp : B q p ≠ 0 := by rw [hB]; exact neg_ne_zero.2 hpq
  have hMl : 1 ≤ M.length := List.length_pos_iff.2 hM
  have hAZl : 1 ≤ A.length + Z.length := by
    rcases hAZ with h | h
    · have := List.length_pos_iff.2 h; omega
    · have := List.length_pos_iff.2 h; omega
  have hinf : List.IsInfix (p :: (M ++ [q])) (A ++ p :: (M ++ q :: Z)) := ⟨A, Z, by simp⟩
  refine ⟨⟨by simp; omega, h.nodup.sublist hinf.sublist, h.chain.infix hinf, close_of hqp⟩,
    ⟨by simp; omega, ?_, ?_, close_of hpq⟩, by simp; omega, by simp; omega⟩
  · have hsub : List.Sublist ((A ++ [p]) ++ (q :: Z)) (A ++ p :: (M ++ q :: Z)) := by
      simpa using (List.Sublist.append_left ((List.sublist_append_right M (q :: Z)).cons₂ p) A)
    have hnd := h.nodup.sublist hsub
    have hperm : List.Perm ((A ++ [p]) ++ (q :: Z)) (q :: (Z ++ A ++ [p])) := by
      simpa using List.perm_append_comm (l₁ := A ++ [p]) (l₂ := q :: Z)
    exact hperm.nodup_iff.1 hnd
  · have hc := h.chain
    have e : q :: (Z ++ A ++ [p]) = (q :: Z) ++ (A ++ [p]) := by simp
    rw [e, List.isChain_append]
    have hsuf : List.IsSuffix (q :: Z) (A ++ p :: (M ++ q :: Z)) := ⟨A ++ p :: M, by simp⟩
    have hpre : List.IsPrefix (A ++ [p]) (A ++ p :: (M ++ q :: Z)) := ⟨M ++ q :: Z, by simp⟩
    refine ⟨hc.infix hsuf.isInfix, hc.infix hpre.isInfix, fun x hx y hy => h.close x ?_ y ?_⟩
    · rw [List.getLast?_append, ← List.cons_append, List.getLast?_append]; simpa using hx
    · cases A <;> simpa using hy

/-- The decomposition of a list at a chord `(i, j)`. -/
lemma chord_lists {α : Type*} (cs : List α) {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < cs.length) :
    cs = cs.take i ++ cs[i] :: ((cs.drop (i + 1)).take (j - i - 1) ++ cs[j] :: cs.drop (j + 1)) ∧
    (cs.drop i).take (j - i + 1) = cs[i] :: ((cs.drop (i + 1)).take (j - i - 1) ++ [cs[j]]) ∧
    cs.drop j ++ cs.take (i + 1) = cs[j] :: (cs.drop (j + 1) ++ cs.take i ++ [cs[i]]) ∧
    ((cs.drop (i + 1)).take (j - i - 1)).length = j - i - 1 := by
  have hd1 : (cs.drop (i + 1)).drop (j - i - 1) = cs[j] :: cs.drop (j + 1) := by
    rw [List.drop_drop, show i + 1 + (j - i - 1) = j by omega, List.drop_eq_getElem_cons hj]
  have hdi : cs.drop i = cs[i] :: cs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
  set M := (cs.drop (i + 1)).take (j - i - 1) with hM
  have hlen : M.length = j - i - 1 := by
    simp only [hM, List.length_take, List.length_drop]; omega
  have hsplit : cs.drop (i + 1) = M ++ (cs[j] :: cs.drop (j + 1)) := by
    rw [← hd1, hM, List.take_append_drop]
  refine ⟨?_, ?_, ?_, hlen⟩
  · conv_lhs => rw [← List.take_append_drop i cs, hdi, hsplit]
  · rw [hdi, hsplit, show j - i + 1 = (j - i) + 1 by omega, List.take_succ_cons,
      List.take_append, List.take_of_length_le (by omega), hlen,
      show j - i - (j - i - 1) = 1 by omega]
    rfl
  · rw [List.drop_eq_getElem_cons hj, List.take_add_one, List.getElem?_eq_getElem (by omega)]
    simp only [List.cons_append, List.append_assoc, Option.toList_some]

/-- A list cycle without chord (as found by `findChordP`) is a chordless cycle. -/
lemma chordless_of_findChordP (hB : IsSkew B) {cs : List (Fin (m + 1))} (h : LCyc B cs)
    (hn : findChordP B cs = none) : IsChordlessCycle B (fun i : Fin cs.length => cs[i]) where
  three := h.three
  inj := fun i j e => Fin.ext ((List.Nodup.getElem_inj_iff h.nodup).1 e)
  adj := fun i => h.adj i
  chordless := by
    have key : ∀ i j : Fin cs.length, (i : ℕ) < j → j ≠ finRotate _ i → i ≠ finRotate _ j → B cs[i] cs[j] = 0 := by
      intro i j hij h1 h2
      have hnc := findChordP_none hn i j ?_ j.isLt ?_
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt,
          List.getElem?_eq_getElem j.isLt] using hnc
      · by_contra hc
        apply h1; apply Fin.ext; rw [finRotate_val, Nat.mod_eq_of_lt (by omega)]; omega
      · intro e
        simp only [Prod.mk.injEq] at e
        apply h2; apply Fin.ext; rw [finRotate_val, e.2, show cs.length - 1 + 1 = cs.length by omega,
          Nat.mod_self, e.1]
    intro i j hij h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact key i j hlt h1 h2
    · rw [hB, key j i hlt h2 h1, neg_zero]

end QuiverMutation.Dyadic.Wind

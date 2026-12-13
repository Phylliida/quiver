import QuiverMutation.CounterSim.StateWord

/-!
# Reduction of site words to syllables (P6 proof, §5.1)

Sites carry blocks `blk`, with `E_ab = 0` inside a block. A site word is reduced to *syllables*
(a block and a nonempty set of its sites; consecutive blocks distinct), stored in reverse order.
`reduceW w` has the same action on states as `w` (`act_reduceW`), is well formed (`revOK_reduceW`)
and has total size at most `|w|` (`size_reduceW`).
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {S O κ : Type*} [DecidableEq S] [DecidableEq O] [DecidableEq κ]

/-- Firing a set on states. -/
def fireS (E : Matrix S S ℤ) (U : Finset S) (st : SSt S O) : SSt S O :=
  (fireF U st.1, fireX E U st.2.1, fireY E U st.2.1 st.2.2)

/-- Push a site onto a reversed syllable list. -/
def pushH (blk : S → κ) : List (κ × Finset S) → S → List (κ × Finset S)
  | [], a => [(blk a, {a})]
  | (k, U) :: R, a =>
    if blk a = k then
      (if a ∈ U then (if U.erase a = ∅ then R else (k, U.erase a) :: R) else (k, insert a U) :: R)
    else (blk a, {a}) :: (k, U) :: R

/-- Reduce a site word (result in reverse order). -/
def reduceW (blk : S → κ) (w : List S) : List (κ × Finset S) := w.foldl (pushH blk) []

/-- Action of a reversed syllable list (deepest element first). -/
def actRev (E : Matrix S S ℤ) : List (κ × Finset S) → SSt S O → SSt S O
  | [], st => st
  | (_, U) :: R, st => fireS E U (actRev E R st)

/-- Well-formed reversed syllable lists. -/
def RevOK (blk : S → κ) : List (κ × Finset S) → Prop
  | [] => True
  | (k, U) :: R => U.Nonempty ∧ (∀ a ∈ U, blk a = k) ∧ RevOK blk R ∧
      (match R with | [] => True | (k', _) :: _ => k ≠ k')

/-- Total size. -/
def sizeR : List (κ × Finset S) → ℕ
  | [] => 0
  | (_, U) :: R => U.card + sizeR R

variable (blk : S → κ) {E : Matrix S S ℤ}

lemma fireS_empty (st : SSt S O) : fireS E ∅ st = st := by
  obtain ⟨f, X, Y⟩ := st
  simp only [fireS, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext <;> simp [fireF, fireX, fireY]

lemma fireS_eq_foldl (hz : ∀ a b, blk a = blk b → E a b = 0) {k : κ} (U : Finset S)
    (hU : ∀ a ∈ U, blk a = k) (st : SSt S O) : fireS E U st = U.toList.foldl (smS E) st := by
  rw [foldl_smS_block U.toList (Finset.nodup_toList U)
    (fun a ha b hb => hz a b (by rw [hU a (Finset.mem_toList.1 ha), hU b (Finset.mem_toList.1 hb)]))]
  simp [fireS]

lemma fireS_insert (hz : ∀ a b, blk a = blk b → E a b = 0) {k : κ} (U : Finset S)
    (hU : ∀ a ∈ U, blk a = k) {a : S} (ha : a ∉ U) (hak : blk a = k) (st : SSt S O) :
    fireS E (insert a U) st = smS E (fireS E U st) a := by
  have hl : (U.toList ++ [a]).Nodup := by
    rw [List.nodup_append]; refine ⟨Finset.nodup_toList U, List.nodup_singleton a, ?_⟩
    intro x hx y hy; simp at hy; subst hy; intro h; exact ha (h ▸ Finset.mem_toList.1 hx)
  have hz' : ∀ x ∈ U.toList ++ [a], ∀ y ∈ U.toList ++ [a], E x y = 0 := by
    intro x hx y hy
    apply hz
    have hbx : blk x = k := by
      rcases List.mem_append.1 hx with h | h
      · exact hU x (Finset.mem_toList.1 h)
      · simp at h; rw [h, hak]
    have hby : blk y = k := by
      rcases List.mem_append.1 hy with h | h
      · exact hU y (Finset.mem_toList.1 h)
      · simp at h; rw [h, hak]
    rw [hbx, hby]
  have := foldl_smS_block (U.toList ++ [a]) hl hz' st
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← fireS_eq_foldl blk hz U hU] at this
  rw [this]
  have : (U.toList ++ [a]).toFinset = insert a U := by ext x; simp [or_comm]
  rw [this]; rfl

theorem act_pushH (hz : ∀ a b, blk a = blk b → E a b = 0) (hEaa : ∀ a, E a a = 0) :
    ∀ (R : List (κ × Finset S)), RevOK blk R → ∀ (a : S) (st : SSt S O),
      actRev E (pushH blk R a) st = smS E (actRev E R st) a
  | [], _, a, st => by
    simp only [pushH, actRev]
    rw [show ({a} : Finset S) = insert a ∅ by simp,
      fireS_insert blk hz ∅ (by simp) (Finset.notMem_empty a) rfl, fireS_empty]
  | (k, U) :: R, ⟨_, hU, _, _⟩, a, st => by
    simp only [pushH]
    by_cases hak : blk a = k
    · rw [if_pos hak]
      by_cases haU : a ∈ U
      · rw [if_pos haU]
        have hU' : ∀ x ∈ U.erase a, blk x = k := fun x hx => hU x (Finset.mem_of_mem_erase hx)
        have key : fireS E U (actRev E R st) = smS E (fireS E (U.erase a) (actRev E R st)) a := by
          rw [← fireS_insert blk hz (U.erase a) hU' (Finset.notMem_erase a U) hak,
            Finset.insert_erase haU]
        simp only [actRev]
        rw [key, smS_smS hEaa]
        split_ifs with he
        · rw [he, fireS_empty]
        · rfl
      · rw [if_neg haU]
        simp only [actRev]
        exact fireS_insert blk hz U hU haU hak _
    · rw [if_neg hak]
      simp only [actRev]
      rw [show ({a} : Finset S) = insert a ∅ by simp,
        fireS_insert blk hz ∅ (by simp) (Finset.notMem_empty a) rfl, fireS_empty]

theorem revOK_pushH : ∀ (R : List (κ × Finset S)), RevOK blk R → ∀ a, RevOK blk (pushH blk R a)
  | [], _, a => ⟨⟨a, by simp⟩, by simp, trivial, trivial⟩
  | (k, U) :: R, h, a => by
    obtain ⟨hne, hU, hR, hd⟩ := h
    simp only [pushH]
    by_cases hak : blk a = k
    · rw [if_pos hak]
      by_cases haU : a ∈ U
      · rw [if_pos haU]
        split_ifs with he
        · exact hR
        · exact ⟨Finset.nonempty_iff_ne_empty.2 he, fun x hx => hU x (Finset.mem_of_mem_erase hx),
            hR, hd⟩
      · rw [if_neg haU]
        refine ⟨⟨a, Finset.mem_insert_self a U⟩, ?_, hR, hd⟩
        intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hak
        · exact hU x hx
    · rw [if_neg hak]
      exact ⟨⟨a, by simp⟩, by simp, ⟨hne, hU, hR, hd⟩, hak⟩

theorem size_pushH : ∀ (R : List (κ × Finset S)) a, sizeR (pushH blk R a) ≤ sizeR R + 1
  | [], a => by simp [pushH, sizeR]
  | (k, U) :: R, a => by
    simp only [pushH]
    split_ifs with h1 h2 h3
    · simp only [sizeR]; omega
    · simp only [sizeR]
      have := Finset.card_erase_of_mem h2; omega
    · simp only [sizeR]; have := Finset.card_insert_le a U; omega
    · simp only [sizeR]; simp; omega

lemma reduce_aux (hz : ∀ a b, blk a = blk b → E a b = 0) (hEaa : ∀ a, E a a = 0) :
    ∀ (w : List S) (R : List (κ × Finset S)), RevOK blk R → ∀ st : SSt S O,
      RevOK blk (w.foldl (pushH blk) R) ∧
      actRev E (w.foldl (pushH blk) R) st = w.foldl (smS E) (actRev E R st) ∧
      sizeR (w.foldl (pushH blk) R) ≤ sizeR R + w.length
  | [], R, hR, st => ⟨hR, rfl, by simp⟩
  | a :: w, R, hR, st => by
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := reduce_aux hz hEaa w (pushH blk R a) (revOK_pushH blk R hR a) st
    refine ⟨h1, ?_, ?_⟩
    · rw [h2, act_pushH blk hz hEaa R hR a st]
    · have := size_pushH blk R a; simp only [List.length_cons]; omega

/-- **§5.1 reduction.** The syllable form has the same action, is well formed, and is no longer. -/
theorem reduceW_spec (hz : ∀ a b, blk a = blk b → E a b = 0) (hEaa : ∀ a, E a a = 0)
    (w : List S) (st : SSt S O) :
    RevOK blk (reduceW blk w) ∧ actRev E (reduceW blk w) st = w.foldl (smS E) st ∧
      sizeR (reduceW blk w) ≤ w.length := by
  obtain ⟨h1, h2, h3⟩ := reduce_aux blk hz hEaa w [] trivial st
  exact ⟨h1, h2, by simpa [sizeR] using h3⟩

end CounterSim

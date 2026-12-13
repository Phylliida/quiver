import QuiverMutation.CounterSim.SiteMove

/-!
# State-level site words (P6 proof, §§3.1, 5.1)

The single-copy state is `(f, X, Y)` (flips, averages, differences). `smS E a` is formula (6) on
states. `foldl_smove_Msite`: a word of site moves acts on `Msite` through the state-level word
(the outside block is carried along). `smS_smS`: a site move is an involution on states.
`smS_comm`: moves at sites with zero mutual entry commute.
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {S O : Type*} [DecidableEq S] [DecidableEq O]

/-- Single-copy state: flips, averages, differences. -/
abbrev SSt (S O : Type*) := (S → Bool) × (O → S → ℤ) × (O → S → ℤ)

/-- Formula (6) on states. -/
def smS (E : Matrix S S ℤ) (st : SSt S O) (a : S) : SSt S O :=
  (Function.update st.1 a (!st.1 a), Xmv E a st.2.1, Ymv E a st.2.1 st.2.2)

/-- A word of site moves on `Msite` is the state-level word. -/
theorem foldl_smove_Msite {E : Matrix S S ℤ} (hE : ∀ a b, E b a = -E a b) :
    ∀ (w : List S) (st : SSt S O) (W : Matrix O O ℤ), (∀ o o', W o' o = -W o o') →
      ∃ W' : Matrix O O ℤ, (∀ o o', W' o' o = -W' o o') ∧
        w.foldl (fun B a => smove a B) (Msite E st.1 st.2.1 st.2.2 W) =
          Msite E (w.foldl (smS E) st).1 (w.foldl (smS E) st).2.1 (w.foldl (smS E) st).2.2 W'
  | [], st, W, hW => ⟨W, hW, rfl⟩
  | a :: w, st, W, hW => by
    simp only [List.foldl_cons]
    rw [smove_Msite hE hW]
    exact foldl_smove_Msite hE w (smS E st a) _ (drift_skew_of hE hW a st.1 st.2.1 st.2.2)

lemma Phi_neg_left (x y : ℤ) : Phi (-x) y = -Phi x y := by
  rw [← Phi_neg_neg, neg_neg, Phi_neg_right]

/-- A site move is an involution on states (when `E_aa = 0`). -/
theorem smS_smS {E : Matrix S S ℤ} (hEaa : ∀ a, E a a = 0) (st : SSt S O) (a : S) :
    smS E (smS E st a) a = st := by
  obtain ⟨f, X, Y⟩ := st
  simp only [smS, Function.update_self, Bool.not_not, Function.update_idem, Function.update_eq_self,
    Prod.mk.injEq, true_and]
  constructor
  · funext o b; unfold Xmv; by_cases hb : b = a
    · subst hb; simp
    · simp only [hb, if_false, if_true]; ring
  · funext o b; unfold Ymv Xmv; by_cases hb : b = a
    · subst hb; simp
    · simp only [hb, if_false, if_true, Phi_neg_left]; ring

/-- Moves at distinct sites with zero mutual entries commute on states. -/
theorem smS_comm {E : Matrix S S ℤ} (st : SSt S O) {a b : S} (hab : a ≠ b) (h1 : E a b = 0)
    (h2 : E b a = 0) : smS E (smS E st a) b = smS E (smS E st b) a := by
  obtain ⟨f, X, Y⟩ := st
  simp only [smS, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_of_ne (Ne.symm hab), Function.update_of_ne hab]
    exact Function.update_comm hab _ _ f
  · funext o c
    by_cases hca : c = a <;> by_cases hcb : c = b
    · exact absurd (hca.symm.trans hcb) hab
    · subst hca; simp [Xmv, hab, Ne.symm hab, h1, h2]
    · subst hcb; simp [Xmv, hab, Ne.symm hab, h1, h2]
    · simp only [Xmv, hca, hcb, hab, Ne.symm hab, h1, h2, if_false, abs_zero, zero_mul, add_zero]
      ring
  · funext o c
    by_cases hca : c = a <;> by_cases hcb : c = b
    · exact absurd (hca.symm.trans hcb) hab
    · subst hca; simp [Xmv, Ymv, hab, Ne.symm hab, h1, h2]
    · subst hcb; simp [Xmv, Ymv, hab, Ne.symm hab, h1, h2]
    · simp only [Xmv, Ymv, hca, hcb, hab, Ne.symm hab, h1, h2, if_false, abs_zero, zero_mul,
        add_zero]
      ring

/-- Firing a duplicate-free list of pairwise non-adjacent sites, on states. -/
theorem foldl_smS_block {E : Matrix S S ℤ} :
    ∀ (U : List S), U.Nodup → (∀ a ∈ U, ∀ b ∈ U, E a b = 0) → ∀ st : SSt S O,
      U.foldl (smS E) st =
        (fireF U.toFinset st.1, fireX E U.toFinset st.2.1, fireY E U.toFinset st.2.1 st.2.2)
  | [], _, _, st => by
    obtain ⟨f, X, Y⟩ := st
    simp only [List.foldl_nil, List.toFinset_nil, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> funext <;> simp [fireF, fireX, fireY]
  | a :: U, hnd, hz, st => by
    obtain ⟨f, X, Y⟩ := st
    have ha : a ∉ U := (List.nodup_cons.1 hnd).1
    have hz' : ∀ x ∈ U, ∀ y ∈ U, E x y = 0 := fun x hx y hy =>
      hz x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have hza : ∀ b ∈ U, E a b = 0 := fun b hb => hz a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
    have hzb : ∀ b ∈ U, E b a = 0 := fun b hb => hz b (List.mem_cons_of_mem _ hb) a List.mem_cons_self
    have hne : ∀ b ∈ U, b ≠ a := fun b hb h => ha (h ▸ hb)
    rw [List.foldl_cons, foldl_smS_block U (List.nodup_cons.1 hnd).2 hz']
    have hXU : ∀ o, ∀ b ∈ U, Xmv E a X o b = X o b := by
      intro o b hb; simp [Xmv, hne b hb, hza b hb]
    have hYU : ∀ o, ∀ b ∈ U, Ymv E a X Y o b = Y o b := by
      intro o b hb; simp [Ymv, hne b hb, hza b hb]
    have hfU : ∀ b ∈ U, Function.update f a (!f a) b = f b := by
      intro b hb; simp [Function.update_apply, hne b hb]
    simp only [smS, List.toFinset_cons]
    have hnot : a ∉ U.toFinset := by simpa using ha
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext b
      by_cases hb : b ∈ U
      · simp [fireF, hb, hfU b hb]
      · by_cases hba : b = a
        · subst hba; simp [fireF, hb]
        · simp [fireF, hb, hba, Function.update_apply]
    · funext o b
      by_cases hb : b ∈ U
      · simp only [fireX, List.mem_toFinset, hb, if_true, Finset.mem_insert, or_true, hXU o b hb]
      · simp only [fireX, List.mem_toFinset, hb, if_false, Finset.mem_insert, or_false,
          Finset.sum_insert hnot]
        rw [Finset.sum_congr rfl (fun x hx => by rw [hXU o x (List.mem_toFinset.1 hx)])]
        by_cases hba : b = a
        · subst hba
          simp only [if_true, Xmv]
          rw [Finset.sum_eq_zero (fun x hx => by rw [hzb x (List.mem_toFinset.1 hx), abs_zero, zero_mul])]
          simp
        · simp only [hba, if_false, Xmv]; ring
    · funext o b
      by_cases hb : b ∈ U
      · simp only [fireY, List.mem_toFinset, hb, if_true, Finset.mem_insert, or_true, hYU o b hb]
      · simp only [fireY, List.mem_toFinset, hb, if_false, Finset.mem_insert, or_false,
          Finset.sum_insert hnot]
        rw [Finset.sum_congr rfl (fun x hx => by
          rw [hXU o x (List.mem_toFinset.1 hx), hYU o x (List.mem_toFinset.1 hx)])]
        by_cases hba : b = a
        · subst hba
          simp only [if_true, Ymv]
          rw [Finset.sum_eq_zero (fun x hx => by rw [hzb x (List.mem_toFinset.1 hx), zero_mul])]
          simp
        · simp only [hba, if_false, Ymv]; ring

end CounterSim

import QuiverMutation.TLPRank4.TwoIndexZeroW

/-!
# Two-index words in arbitrary rank (TLP5, milestone M1)

[P10-PROOF, "Acceleration for words on two indices in arbitrary rank", Proposition: *for a
mutation-acyclic input, the universal lifting condition restricted to all words using at most two
different indices is decidable*; "Computing the whole table for the two-index restriction"].

* `twoIndexOK B o f s : Bool` (computable): with `r = B f s ≥ 0` (otherwise the letters are
  exchanged), it checks the difference systems (`solCons`, initial heights `0`) of finitely many
  words on `{f, s}`: for `r = 0` the words `[]`, `[f]`, `[s]`, `[f, s]`; for `r ≥ 1` the test words
  `testW A B` (from `0` to `A`, then to `B`, on the line of alternating letters) with
  `|A|, |B| ≤ N`, `N = 20` for `r = 1` and `N = 6 + ∑_u [B_uf]₊` for `r ≥ 2`.
* **`twoIndexOK_iff`**: for skew-symmetric mutation-acyclic `B` of any size, `o` with the prescribed
  windings (`InLambda B o`, i.e. in the totally proper class) and `f ≠ s`:
  `twoIndexOK B o f s = true ↔` every word on the letters `{f, s}` has a run from `o` ending in a
  linearly proper order.

Proof: `run_iff_sol` turns runs into the difference systems; on the line of the two centres they are
`WSol` (`IsLine.sol_iff_wsol`). For `r ≥ 1` the pair conditions `Cond` are equivalent to all walks
(`IsLine.wsol_of_cond`, `IsLine.condW_of_tests`) and are decided by a window
(`IsLine.cond_of_condW_one`, `IsLine.cond_of_condW_ge_two`); for `r = 0` the short words suffice
(`IsLine.wsol_of_short`).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- The gauge with central degree `0`. -/
def twoGauge (o : Equiv.Perm (Fin n)) (f s : Fin n) : Fin n → Fin n → ℤ :=
  cob (cutDeg o) (ind s (-cutDeg o f s))

/-- A word passes: its difference system admits the initial heights `0`. -/
def wordOK (B : Mat n) (o : Equiv.Perm (Fin n)) (w : List (Fin n)) : Bool :=
  (solCons B (cutDeg o) w).all fun x => decide (0 ≤ x.2.2)

/-- The window `[-N, N]`. -/
def winList (N : ℕ) : List ℤ := (List.range (2 * N + 1)).map fun i : ℕ => (i : ℤ) - (N : ℤ)

/-- The window size for central weight at least two. -/
def stabN (B : Mat n) (f : Fin n) : ℕ := 6 + ∑ u : Fin n, (B u f).toNat

/-- The test for `0 ≤ B f s`. -/
def coreOK (B : Mat n) (o : Equiv.Perm (Fin n)) (f s : Fin n) : Bool :=
  if B f s = 0 then [[], [f], [s], [f, s]].all (wordOK B o)
  else
    (winList (if B f s = 1 then 20 else stabN B f)).all fun A =>
      (winList (if B f s = 1 then 20 else stabN B f)).all fun A' =>
        wordOK B o (testW (altc f s) A A')

/-- **The two-index test**: every word on the letters `f, s` can be performed from `o`, ending in
a linearly proper order. -/
def twoIndexOK (B : Mat n) (o : Equiv.Perm (Fin n)) (f s : Fin n) : Bool :=
  if 0 ≤ B f s then coreOK B o f s else coreOK B o s f

lemma wordOK_iff {B : Mat n} {o : Equiv.Perm (Fin n)} {w : List (Fin n)} :
    wordOK B o w = true ↔ Sol B (cutDeg o) w 0 := by
  rw [sol_iff_satAll]
  unfold wordOK SatAll
  simp only [List.all_eq_true, decide_eq_true_eq, Pi.zero_apply, sub_self]

lemma mem_winList {N : ℕ} {t : ℤ} : t ∈ winList N ↔ |t| ≤ N := by
  unfold winList
  rw [List.mem_map, abs_le]
  constructor
  · rintro ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; constructor <;> omega
  · rintro ⟨h1, h2⟩; exact ⟨(t + N).toNat, by rw [List.mem_range]; omega, by omega⟩

lemma letters_fwdw (c : ℤ → Fin n) : ∀ (m : ℕ) (t : ℤ), ∀ l ∈ fwdw c t m, ∃ s, l = c s
  | 0, _, l, h => by simp [fwdw] at h
  | m + 1, t, l, h => by
    simp only [fwdw, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨t, rfl⟩
    · exact letters_fwdw c m _ l h

lemma letters_bwdw (c : ℤ → Fin n) : ∀ (m : ℕ) (t : ℤ), ∀ l ∈ bwdw c t m, ∃ s, l = c s
  | 0, _, l, h => by simp [bwdw] at h
  | m + 1, t, l, h => by
    simp only [bwdw, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨t - 1, rfl⟩
    · exact letters_bwdw c m _ l h

lemma letters_testW (f s : Fin n) (A B : ℤ) : ∀ l ∈ testW (altc f s) A B, l = f ∨ l = s := by
  intro l hl
  have key : ∀ t t', ∀ l ∈ pathw (altc f s) t t', l = f ∨ l = s := by
    intro t t' l hl
    unfold pathw at hl
    split_ifs at hl
    · obtain ⟨u, rfl⟩ := letters_fwdw _ _ _ l hl; exact altc_mem f s u
    · obtain ⟨u, rfl⟩ := letters_bwdw _ _ _ l hl; exact altc_mem f s u
  simp only [testW, List.mem_append] at hl
  rcases hl with hl | hl <;> exact key _ _ l hl

/-- The central formal degree stays `0` (any number of vertices). -/
lemma IsLine.central_deg0 {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n}
    (L : IsLine Bt Gt c) {r : ℤ} (hR : ∀ t, Bt t (c t) (c (t + 1)) = r) (hr : 0 < r)
    (h0 : Gt 0 (c 0) (c 1) = 0) (t : ℤ) : Gt t (c t) (c (t + 1)) = 0 := by
  have rel : ∀ t, Gt (t + 1) (c (t + 1)) (c (t + 1 + 1)) = -Gt t (c t) (c (t + 1)) := by
    intro t
    rw [L.c_succ_succ]
    have harr : 0 < Bt (t + 1) (c (t + 1)) (c t) := by
      rw [L.step t, mutate_apply_k_right]
      have := L.skew t (c t) (c (t + 1)); rw [hR] at this; linarith
    rw [L.gstep t _ _ harr]
    unfold fstep
    rw [if_neg (L.ne t), if_pos rfl]
  have h := int_const (fun t => (Gt t (c t) (c (t + 1))) ^ 2) (fun t => by simp only [rel]; ring) t
  simp only [Int.reduceAdd, h0] at h
  have : (Gt t (c t) (c (t + 1))) ^ 2 = 0 := by simpa using h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

/-- **The test for `0 ≤ B f s`.** -/
theorem coreOK_iff {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) {o : Equiv.Perm (Fin n)}
    (hΛ : InLambda B o) {f s : Fin n} (hfs : f ≠ s) (h0 : 0 ≤ B f s) :
    coreOK B o f s = true ↔ ∀ w : List (Fin n), (∀ l ∈ w, l = f ∨ l = s) →
      ∃ o', LRun B o w o' ∧ LinProper (mutateSeq w B) o' := by
  have hT := totallyProper_of_inLambda hB hMA hΛ
  have hd : HasDeg B o (cutDeg o) 0 := fun i j _ => by simp
  -- runs are solutions
  have runs : ∀ w, (∃ o', LRun B o w o' ∧ LinProper (mutateSeq w B) o') ↔ Sol B (cutDeg o) w 0 :=
    fun w => run_iff_sol w hB hT hd
  set g := cutDeg o with hg
  set G := twoGauge o f s with hGdef
  have hG : IsRef B G := (isRef_cutDeg hT).cob _
  have L := isLine_lineP hB hMA hG hfs
  set Bt : ℤ → Mat n := fun t => (lineP B G f s t).1 with hBt
  set Gt : ℤ → Fin n → Fin n → ℤ := fun t => (lineP B G f s t).2 with hGt
  set c := altc f s with hc
  have c0 : c 0 = f := by simp [hc, altc]
  have c1 : c 1 = s := by simp [hc, altc]
  have l0 : lineP B G f s 0 = (B, G) := by simp [lineP, fwdL]
  have B0 : Bt 0 = B := by simp only [hBt, l0]
  have G0 : Gt 0 = G := by simp only [hGt, l0]
  set b₀ := g f s with hb₀
  -- solutions from the origin are line solutions
  have toW : ∀ w : List (Fin n), (∀ l ∈ w, l = f ∨ l = s) →
      (Sol B g w 0 ↔ WSol Bt Gt c 0 0 b₀ w) := by
    intro w hw
    have e1 : g = cob G (ind s b₀) := by
      rw [hGdef, twoGauge, cob_cob]
      have : ind s (-cutDeg o f s) + ind s b₀ = (0 : Fin n → ℤ) := by
        funext v; simp only [ind, Pi.add_apply, Pi.zero_apply, hb₀, hg]; split_ifs <;> ring
      rw [this, cob_zero]
    have e2 : (0 : Fin n → ℤ) + ind s b₀ = cenH c 0 0 b₀ := by
      funext v
      simp only [Pi.add_apply, Pi.zero_apply, zero_add, ind, cenH, c0, zero_add, c1]
      by_cases hv : v = f
      · subst hv; simp [hfs]
      · simp [hv]
    rw [e1, sol_cob, e2]
    have := L.sol_iff_wsol w 0 0 b₀ (fun l hl => by rw [c0, c1]; exact hw l hl)
    rw [← this]
    simp only [hBt, hGt, l0]
  -- the central weight
  have hR : ∀ t, Bt t (c t) (c (t + 1)) = B f s := by
    intro t; rw [L.central_const t]; simp only [hBt, l0, c0, c1]
  -- the words pass iff all walks are line solutions
  have all_iff : (∀ w : List (Fin n), (∀ l ∈ w, l = f ∨ l = s) →
      ∃ o', LRun B o w o' ∧ LinProper (mutateSeq w B) o') ↔
      ∀ w : List (Fin n), (∀ l ∈ w, l = f ∨ l = s) → WSol Bt Gt c 0 0 b₀ w := by
    refine forall_congr' fun w => imp_congr_right fun hw => ?_
    rw [runs, toW w hw]
  rw [all_iff]
  have wok : ∀ w : List (Fin n), (∀ l ∈ w, l = f ∨ l = s) →
      (wordOK B o w = true ↔ WSol Bt Gt c 0 0 b₀ w) := fun w hw => by
    rw [wordOK_iff, ← hg, toW w hw]
  unfold coreOK
  split_ifs with hr0 hr1
  · -- `r = 0`
    have hR0 : ∀ t, Bt t (c t) (c (t + 1)) = 0 := fun t => by rw [hR, hr0]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      intro w _
      refine L.wsol_of_short hR0 ((wok [] (by simp)).1 h1) ?_ ?_ ?_ w
      · rw [c0]; exact (wok [f] (by simp)).1 h2
      · rw [c1]; exact (wok [s] (by simp)).1 h3
      · rw [c0, c1]; exact (wok [f, s] (by simp)).1 h4
    · intro h
      exact ⟨(wok [] (by simp)).2 (h [] (by simp)), (wok [f] (by simp)).2 (h [f] (by simp)),
        (wok [s] (by simp)).2 (h [s] (by simp)), (wok [f, s] (by simp)).2 (h [f, s] (by simp))⟩
  all_goals
    have hr : 0 < B f s := lt_of_le_of_ne h0 (Ne.symm hr0)
    have hG0 : ∀ t, Gt t (c t) (c (t + 1)) = 0 :=
      L.central_deg0 hR hr (by rw [G0, c0, c1, hGdef, twoGauge]; simp [cob, ind, hfs])
    have gen : ∀ N : ℕ, (CondW Bt Gt c 0 b₀ N → Cond Bt Gt c 0 b₀) →
        ((winList N).all (fun A => (winList N).all fun A' => wordOK B o (testW c A A')) = true ↔
          ∀ w : List (Fin n), (∀ l ∈ w, l = f ∨ l = s) → WSol Bt Gt c 0 0 b₀ w) := by
      intro N hred
      simp only [List.all_eq_true, mem_winList]
      constructor
      · intro hok w _
        exact L.wsol_of_cond hR hr hG0 0 b₀ (hred (L.condW_of_tests hR hr hG0 0 b₀ N
          (fun A A' hA hA' => (wok _ (letters_testW f s A A')).1 (hok A hA A' hA')))) w
      · intro h A hA A' hA'
        exact (wok _ (letters_testW f s A A')).2 (h _ (letters_testW f s A A'))
  · exact gen 20 (fun h => L.cond_of_condW_one (by intro t; rw [hR, hr1]) hG0 0 b₀ h)
  · have hr2 : 2 ≤ B f s := by omega
    have eN : stabT Bt c + 2 = ((stabN B f : ℕ) : ℤ) := by
      unfold stabT stabN; push_cast; simp only [hBt, l0, c0]; ring
    exact gen (stabN B f) (fun h => L.cond_of_condW_ge_two hR hr2 hG0 0 b₀ (by rw [eN]; exact h))

/-- **Two-index words in arbitrary rank** [P10-PROOF, "Acceleration for words on two indices in
arbitrary rank", Proposition]: for a skew-symmetric mutation-acyclic `B` of any size, an order `o`
with the prescribed windings (the totally proper class) and two indices `f ≠ s`, the computable
test `twoIndexOK B o f s` holds iff every word on the letters `f, s` has a run from `o` ending in a
linearly proper order. -/
theorem twoIndexOK_iff {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B)
    {o : Equiv.Perm (Fin n)} (hΛ : InLambda B o) {f s : Fin n} (hfs : f ≠ s) :
    twoIndexOK B o f s = true ↔ ∀ w : List (Fin n), (∀ l ∈ w, l = f ∨ l = s) →
      ∃ o', LRun B o w o' ∧ LinProper (mutateSeq w B) o' := by
  unfold twoIndexOK
  split_ifs with h0
  · exact coreOK_iff hB hMA hΛ hfs h0
  · rw [coreOK_iff hB hMA hΛ hfs.symm (by have := hB f s; omega)]
    exact forall_congr' fun w => imp_congr_left (forall_congr' fun l => imp_congr_right
      fun _ => or_comm)

end QuiverMutation.TLP

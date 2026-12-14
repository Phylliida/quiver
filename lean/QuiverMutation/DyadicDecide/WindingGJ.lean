import QuiverMutation.DyadicDecide.Winding

/-!
# Python's Gauss–Jordan in `winding_order` (DYAD3)

`Wind.gaussJordan k rows` (`Winding.lean`): partial pivoting on the `k` columns of the `k × (k+1)` augmented
matrix `rows`. `gaussJordan_spec`: if the system has a solution `x*` and the coefficient matrix is injective, then
`gaussJordan` returns `some rows'` with last column `x*`. Invariants (after the columns `< c`): the solution set
is unchanged, and the columns `< c` are unit columns. A missing pivot in column `c` would give a nonzero kernel
vector `e_c − Σ_{j<c} M_jc e_j`.
-/

namespace QuiverMutation.Dyadic.Wind

/-- The entries of a list matrix. -/
def ent (rows : List (List ℚ)) (i j : ℕ) : ℚ := (rows.getD i []).getD j 0

/-- `k` rows of length `k + 1`. -/
def WF (k : ℕ) (rows : List (List ℚ)) : Prop := rows.length = k ∧ ∀ i < k, (rows.getD i []).length = k + 1

/-- The residual of row `i` at `x`. -/
def resid (k : ℕ) (M : ℕ → ℕ → ℚ) (x : Fin k → ℚ) (i : ℕ) : ℚ := ∑ j : Fin k, M i j * x j - M i k

/-- The entries after one Gauss–Jordan column `c` with pivot row `p`. -/
def gjF (M : ℕ → ℕ → ℚ) (c p : ℕ) (i j : ℕ) : ℚ :=
  if i = c then M p j / M p c else M (Equiv.swap c p i) j - M (Equiv.swap c p i) c * (M p j / M p c)

/-! ### List lemmas -/

lemma getD_set_eq {α : Type*} {l : List α} {i j : ℕ} {a d : α} (hi : i < l.length) :
    (l.set i a).getD j d = if j = i then a else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h1 h2 h2
  · simp [hi]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

lemma length_getD_set {l : List (List ℚ)} {i : ℕ} {a : List ℚ} : (l.set i a).length = l.length :=
  List.length_set ..

lemma getD_map_zero {l : List ℚ} {g : ℚ → ℚ} (hg : g 0 = 0) (j : ℕ) : (l.map g).getD j 0 = g (l.getD j 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp [hg]

lemma getD_zipWith {l1 l2 : List ℚ} {f : ℚ → ℚ → ℚ} {j : ℕ} (h1 : j < l1.length) (h2 : j < l2.length) :
    (List.zipWith f l1 l2).getD j 0 = f (l1.getD j 0) (l2.getD j 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2]

/-! ### One step -/

lemma gjStep_none {k c : ℕ} {rows : List (List ℚ)} (h : gjStep k rows c = none) :
    ∀ i, c ≤ i → i < k → ent rows i c = 0 := by
  intro i hci hik
  unfold gjStep at h
  split at h
  · rename_i hf
    have := List.find?_eq_none.1 hf i (List.mem_range.2 hik)
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_not] at this
    exact this hci
  · exact absurd h (by simp)

lemma gjStep_some {k c : ℕ} {rows rows' : List (List ℚ)} (hwf : WF k rows) (hc : c < k)
    (h : gjStep k rows c = some rows') : ∃ p, c ≤ p ∧ p < k ∧ ent rows p c ≠ 0 ∧ WF k rows' ∧
      ∀ i < k, ∀ j ≤ k, ent rows' i j = gjF (ent rows) c p i j := by
  unfold gjStep at h
  split at h
  · exact absurd h (by simp)
  rename_i p hp
  have hpk : p < k := List.mem_range.1 (List.mem_of_find?_eq_some hp)
  have hpp := List.find?_some hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpp
  obtain ⟨hcp, hpiv⟩ := hpp
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨hlen, hrow⟩ := hwf
  -- the swapped rows
  set rows1 := (rows.set c (rows.getD p [])).set p (rows.getD c []) with hr1
  have hl1 : rows1.length = k := by simp [hr1, hlen]
  have hr1i : ∀ i < k, rows1.getD i [] = rows.getD (Equiv.swap c p i) [] := by
    intro i hi
    rw [hr1, getD_set_eq (by simp [hlen]; omega), getD_set_eq (by omega)]
    rcases eq_or_ne i p with rfl | hip
    · simp [Equiv.swap_apply_right]
    · rw [if_neg hip]
      rcases eq_or_ne i c with rfl | hic
      · simp [Equiv.swap_apply_left]
      · rw [if_neg hic, Equiv.swap_apply_of_ne_of_ne hic hip]
  set rc := (rows1.getD c []).map (· / (rows1.getD c []).getD c 0) with hrc
  have hpc : (rows1.getD c []).getD c 0 = ent rows p c := by
    rw [hr1i c hc, Equiv.swap_apply_left]; rfl
  have hrcj : ∀ j, rc.getD j 0 = ent rows p j / ent rows p c := by
    intro j
    rw [hrc, getD_map_zero (by simp), hpc, hr1i c hc, Equiv.swap_apply_left]; rfl
  have hrclen : rc.length = k + 1 := by
    rw [hrc, List.length_map, hr1i c hc, Equiv.swap_apply_left]; exact hrow p hpk
  set rows2 := rows1.set c rc with hr2
  have hl2 : rows2.length = k := by simp [hr2, hl1]
  have hr2i : ∀ i < k, rows2.getD i [] = if i = c then rc else rows.getD (Equiv.swap c p i) [] := by
    intro i hi
    rw [hr2, getD_set_eq (by omega)]
    split_ifs
    · rfl
    · exact hr1i i hi
  have hr2len : ∀ i < k, (rows2.getD i []).length = k + 1 := by
    intro i hi
    rw [hr2i i hi]
    split_ifs
    · exact hrclen
    · exact hrow _ (by
        rcases eq_or_ne i p with rfl | hip
        · rw [Equiv.swap_apply_right]; exact hc
        · rcases eq_or_ne i c with rfl | hic
          · rw [Equiv.swap_apply_left]; exact hpk
          · rw [Equiv.swap_apply_of_ne_of_ne hic hip]; exact hi)
  have hfin : ∀ i < k, ((List.range rows2.length).map fun i =>
      let ri := rows2.getD i []
      if i ≠ c ∧ ri.getD c 0 ≠ 0 then List.zipWith (fun x y => x - ri.getD c 0 * y) ri rc else ri).getD i [] =
      (let ri := rows2.getD i []
       if i ≠ c ∧ ri.getD c 0 ≠ 0 then List.zipWith (fun x y => x - ri.getD c 0 * y) ri rc else ri) := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  refine ⟨p, hcp, hpk, hpiv, ⟨by simp [hl2], fun i hi => ?_⟩, fun i hi j hj => ?_⟩
  · rw [hfin i hi]
    simp only
    split_ifs
    · rw [List.length_zipWith, hr2len i hi, hrclen, min_self]
    · exact hr2len i hi
  · unfold ent
    rw [hfin i hi]
    simp only
    have hj1 : j < (rows2.getD i []).length := by rw [hr2len i hi]; omega
    unfold gjF
    by_cases hic : i = c
    · subst hic
      rw [if_neg (by simp), if_pos rfl, hr2i i hi, if_pos rfl, hrcj]; rfl
    · rw [if_neg hic]
      by_cases hz : (rows2.getD i []).getD c 0 = 0
      · rw [if_neg (fun h => h.2 hz)]
        rw [hr2i i hi, if_neg hic] at hz ⊢
        change ent rows _ j = ent rows _ j - ent rows _ c * _
        rw [show ent rows (Equiv.swap c p i) c = 0 from hz]; ring
      · rw [if_pos ⟨hic, hz⟩, getD_zipWith hj1 (by rw [hrclen]; omega), hrcj, hr2i i hi, if_neg hic]; rfl

/-! ### Matrix-level invariants -/

lemma resid_congr {k : ℕ} {M M' : ℕ → ℕ → ℚ} {i : ℕ} (h : ∀ j ≤ k, M' i j = M i j) (x : Fin k → ℚ) :
    resid k M' x i = resid k M x i := by
  unfold resid
  rw [h k le_rfl]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [h j j.isLt.le]

lemma resid_gjF {k : ℕ} (M : ℕ → ℕ → ℚ) (c p i : ℕ) (x : Fin k → ℚ) :
    resid k (gjF M c p) x i = if i = c then resid k M x p / M p c else
      resid k M x (Equiv.swap c p i) - M (Equiv.swap c p i) c * (resid k M x p / M p c) := by
  have e1 : ∑ j : Fin k, M p j / M p c * x j = (∑ j : Fin k, M p j * x j) / M p c := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  unfold resid gjF
  split_ifs
  · rw [e1]; ring
  · set s := Equiv.swap c p i
    have e2 : ∑ j : Fin k, (M s j - M s c * (M p j / M p c)) * x j =
        ∑ j : Fin k, M s j * x j - M s c * ((∑ j : Fin k, M p j * x j) / M p c) := by
      rw [← e1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2]; ring

lemma swap_lt {k c p i : ℕ} (hc : c < k) (hp : p < k) (hi : i < k) : Equiv.swap c p i < k := by
  rcases eq_or_ne i p with rfl | hip
  · rw [Equiv.swap_apply_right]; exact hc
  · rcases eq_or_ne i c with rfl | hic
    · rw [Equiv.swap_apply_left]; exact hp
    · rw [Equiv.swap_apply_of_ne_of_ne hic hip]; exact hi

lemma sol_gjF_iff {k : ℕ} {M : ℕ → ℕ → ℚ} {c p : ℕ} (hc : c < k) (hp : p < k) (hpiv : M p c ≠ 0)
    (x : Fin k → ℚ) : (∀ i < k, resid k (gjF M c p) x i = 0) ↔ (∀ i < k, resid k M x i = 0) := by
  constructor
  · intro h
    have h0 : resid k M x p = 0 := by
      have := h c hc
      rw [resid_gjF, if_pos rfl, div_eq_zero_iff] at this
      exact this.resolve_right hpiv
    intro i' hi'
    have hs := h (Equiv.swap c p i') (swap_lt hc hp hi')
    rw [resid_gjF] at hs
    split_ifs at hs with hsc
    · have : i' = p := by
        have := congrArg (Equiv.swap c p) hsc
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      rw [this]; exact h0
    · rw [Equiv.swap_apply_self, h0, zero_div, mul_zero, sub_zero] at hs; exact hs
  · intro h i hi
    rw [resid_gjF, h p hp, zero_div, mul_zero, sub_zero]
    split_ifs
    · rfl
    · exact h _ (swap_lt hc hp hi)

lemma ident_gjF {k : ℕ} {M : ℕ → ℕ → ℚ} {c p : ℕ} (hcp : c ≤ p) (hpiv : M p c ≠ 0)
    (hid : ∀ j < c, ∀ i < k, M i j = if i = j then 1 else 0) (hp : p < k) (hc : c < k) :
    ∀ j < c + 1, ∀ i < k, gjF M c p i j = if i = j then 1 else 0 := by
  intro j hj i hi
  unfold gjF
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
  · have hpj : M p j = 0 := by rw [hid j hj p hp, if_neg (by omega)]
    rw [hpj, zero_div, mul_zero, sub_zero]
    by_cases h1 : i = c
    · rw [if_pos h1, if_neg (by omega)]
    · rw [if_neg h1, hid j hj _ (swap_lt hc hp hi)]
      rcases eq_or_ne i p with rfl | hip
      · rw [Equiv.swap_apply_right, if_neg (by omega), if_neg (by omega)]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 hip]
  · rw [hj]
    by_cases h1 : i = c
    · rw [if_pos h1, if_pos h1, div_self hpiv]
    · rw [if_neg h1, if_neg h1, div_self hpiv]; ring

/-! ### The whole elimination -/

/-- **Gauss–Jordan returns the solution** of a solvable system with injective coefficient matrix. -/
theorem gaussJordan_spec {k : ℕ} {rows : List (List ℚ)} (hwf : WF k rows) {xs : Fin k → ℚ}
    (hxs : ∀ i < k, resid k (ent rows) xs i = 0)
    (hinj : ∀ y : Fin k → ℚ, (∀ i < k, ∑ j : Fin k, ent rows i j * y j = 0) → y = 0) :
    ∃ rows', gaussJordan k rows = some rows' ∧ ∀ c : Fin k, ent rows' c k = xs c := by
  have key : ∀ c ≤ k, ∃ r, (List.range c).foldlM (gjStep k) rows = some r ∧ WF k r ∧
      (∀ x : Fin k → ℚ, (∀ i < k, resid k (ent r) x i = 0) ↔ (∀ i < k, resid k (ent rows) x i = 0)) ∧
      (∀ j < c, ∀ i < k, ent r i j = if i = j then 1 else 0) := by
    intro c
    induction c with
    | zero => intro _; exact ⟨rows, rfl, hwf, fun x => Iff.rfl, fun j hj => absurd hj (by omega)⟩
    | succ c ih =>
      intro hck
      obtain ⟨r, hr, hwfr, hsol, hid⟩ := ih (by omega)
      rw [List.range_succ, List.foldlM_append, hr]
      simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil]
      cases hstep : gjStep k r c with
      | none =>
        exfalso
        have hz := gjStep_none hstep
        set y : Fin k → ℚ := fun j => if (j : ℕ) = c then 1 else if (j : ℕ) < c then -ent r j c else 0
        have hy : ∀ i < k, ∑ j : Fin k, ent r i j * y j = 0 := by
          intro i hi
          by_cases hic : c ≤ i
          · refine Finset.sum_eq_zero fun j _ => ?_
            simp only [y]
            split_ifs with h1 h2
            · rw [show (j : ℕ) = c from h1, hz i hic hi, zero_mul]
            · rw [hid j h2 i hi, if_neg (by omega), zero_mul]
            · rw [mul_zero]
          · push Not at hic
            have e : ∀ j : Fin k, ent r i j * y j =
                (if j = (⟨c, by omega⟩ : Fin k) then ent r i c else 0) -
                (if j = (⟨i, hi⟩ : Fin k) then ent r i c else 0) := by
              intro j
              simp only [y, Fin.ext_iff]
              split_ifs with h1 h2 h3 h4 h5 <;> first | omega | skip
              · rw [h1, mul_one, sub_zero]
              · rw [hid j h3 i hi, if_pos h4.symm, ← h4]; ring
              · rw [hid j h3 i hi, if_neg (Ne.symm h4)]; ring
              · rw [mul_zero]; ring
            rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, Finset.sum_ite_eq',
              Finset.sum_ite_eq']
            simp
        have h1 : ∀ i < k, resid k (ent r) (xs + y) i = 0 := by
          intro i hi
          have h0 := (hsol xs).2 hxs i hi
          unfold resid at h0 ⊢
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hy i hi]
          linarith
        have h2 := (hsol _).1 h1
        have hy0 := hinj y (fun i hi => by
          have a := h2 i hi; have b := hxs i hi
          unfold resid at a b
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib] at a
          linarith)
        have := congrFun hy0 ⟨c, by omega⟩
        simp [y] at this
      | some r' =>
        obtain ⟨p, hcp, hpk, hpiv, hwf', hent⟩ := gjStep_some hwfr (by omega) hstep
        refine ⟨r', rfl, hwf', fun x => ?_, fun j hj i hi => ?_⟩
        · rw [← hsol x, ← sol_gjF_iff (by omega) hpk hpiv x]
          exact forall₂_congr fun i hi => by rw [resid_congr (hent i hi) x]
        · rw [hent i hi j (by omega)]
          exact ident_gjF hcp hpiv hid hpk (by omega) j hj i hi
  obtain ⟨r, hr, -, hsol, hid⟩ := key k le_rfl
  refine ⟨r, hr, fun c => ?_⟩
  have h0 := (hsol xs).2 hxs c c.isLt
  unfold resid at h0
  have e : ∑ j : Fin k, ent r c j * xs j = xs c := by
    rw [Finset.sum_eq_single c]
    · rw [hid c c.isLt c c.isLt, if_pos rfl, one_mul]
    · intro j _ hj
      rw [hid j j.isLt c c.isLt, if_neg (fun h => hj (Fin.ext h).symm), zero_mul]
    · simp
  linarith

end QuiverMutation.Dyadic.Wind

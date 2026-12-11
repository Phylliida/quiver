import QuiverMutation.FeST.K4

/-!
# Double edges in a minimal non-decomposable quiver (SURF5b, towards FeST Cor 5.10)

* `FibSys.double_tris`: an entry `2` comes from exactly two triangles in which both vertices are singletons;
* `FibSys.double_anti`, `FibSys.double_sign`: then the rows are opposite off `{u, w}` and all other neighbours
  of `u` are in-neighbours;
* `MND.double_exact`: in `S`, a double arrow `u ⇒ w` makes `u, w` exact anti-twins with `N(u) ∖ w → u`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V] [Fintype V]

namespace FibSys

variable (Φ : FibSys V)

/-- An entry `2` comes from two triangles in which `u` precedes `w`, both singletons, and `u, w` lie in no
other triangle. -/
lemma double_tris {u w : V} (h2 : Φ.mat u w = 2) :
    ∃ t t' : Φ.J, ∃ i i' : Fin 3, t ≠ t' ∧ Φ.F t i = {u} ∧ Φ.F t (i + 1) = {w} ∧ Φ.F t' i' = {u} ∧
      Φ.F t' (i' + 1) = {w} ∧ (∀ r, Φ.At u r → r = t ∨ r = t') ∧ (∀ r, Φ.At w r → r = t ∨ r = t') := by
  obtain ⟨t, i, hu, hw⟩ := Φ.exists_next (show 0 < Φ.mat u w by omega)
  have huw : u ≠ w := by rintro rfl; have := Φ.mat_skew' u u; omega
  have hct : Φ.contrib t u w = 1 := by rw [Φ.contrib_eval hu hw]; simp
  obtain ⟨t', ht't, ht'⟩ : ∃ t', t' ≠ t ∧ Φ.contrib t' u w ≠ 0 := by
    by_contra hno; push Not at hno
    have : Φ.mat u w = Φ.contrib t u w := by
      rw [mat_eq_sum, Finset.sum_eq_single t (fun r _ hr => hno r hr) (fun h => absurd (Finset.mem_univ t) h)]
    omega
  obtain ⟨i', k', hu', hw', hik⟩ := Φ.mem_of_contrib_ne ht'
  have only_u : ∀ r, Φ.At u r → r = t ∨ r = t' := by
    intro r hr
    rcases Φ.at_two ⟨i, hu⟩ ⟨i', hu'⟩ hr with e | e | e
    · exact absurd e.symm ht't
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have only_w : ∀ r, Φ.At w r → r = t ∨ r = t' := by
    intro r hr
    rcases Φ.at_two ⟨i + 1, hw⟩ ⟨k', hw'⟩ hr with e | e | e
    · exact absurd e.symm ht't
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have hsum : Φ.mat u w = Φ.contrib t u w + Φ.contrib t' u w :=
    Φ.mat_eq_two (Ne.symm ht't) (fun r h1 h2 l hl => by rcases only_u r ⟨l, hl⟩ with e | e; exacts [h1 e, h2 e]) w
  have hct' : Φ.contrib t' u w = 1 := by omega
  rw [Φ.contrib_eval hu' hw'] at hct'
  have hk : k' = i' + 1 := by
    by_contra hk; rw [if_neg hk] at hct'; split_ifs at hct' <;> omega
  subst hk
  refine ⟨t, t', i, i', Ne.symm ht't, Φ.card_one_of_two (Ne.symm ht't) hu hu', Φ.card_one_of_two (Ne.symm ht't) hw hw',
    Φ.card_one_of_two ht't hu' hu, Φ.card_one_of_two ht't hw' hw, only_u, only_w⟩

/-- Rows of a double pair are opposite off the pair. -/
lemma double_anti {u w : V} (h2 : Φ.mat u w = 2) (z : V) (hzu : z ≠ u) (hzw : z ≠ w) :
    Φ.mat w z = -Φ.mat u z := by
  obtain ⟨t, t', i, i', htt, h1, h2', h3, h4, ou, ow⟩ := Φ.double_tris h2
  have hi : i ≠ i + 1 := by fin_cases i <;> decide
  have hi' : i' ≠ i' + 1 := by fin_cases i' <;> decide
  have eu : Φ.mat u z = Φ.contrib t u z + Φ.contrib t' u z :=
    Φ.mat_eq_two htt (fun r a b l hl => by rcases ou r ⟨l, hl⟩ with e | e; exacts [a e, b e]) z
  have ew : Φ.mat w z = Φ.contrib t w z + Φ.contrib t' w z :=
    Φ.mat_eq_two htt (fun r a b l hl => by rcases ow r ⟨l, hl⟩ with e | e; exacts [a e, b e]) z
  rw [ew, eu, Φ.contrib_anti hi h1 h2' hzu hzw, Φ.contrib_anti hi' h3 h4 hzu hzw]; ring

/-- All other neighbours of the tail of a double arrow are in-neighbours. -/
lemma double_sign {u w : V} (h2 : Φ.mat u w = 2) (z : V) (hzw : z ≠ w) : Φ.mat u z ≤ 0 := by
  obtain ⟨t, t', i, i', htt, h1, h2', h3, h4, ou, -⟩ := Φ.double_tris h2
  have eu : Φ.mat u z = Φ.contrib t u z + Φ.contrib t' u z :=
    Φ.mat_eq_two htt (fun r a b l hl => by rcases ou r ⟨l, hl⟩ with e | e; exacts [a e, b e]) z
  have one : ∀ (s : Φ.J) (k : Fin 3), Φ.F s k = {u} → Φ.F s (k + 1) = {w} → Φ.contrib s u z ≤ 0 := by
    intro s k hk hk1
    by_cases hz : ∃ l, z ∈ Φ.F s l
    · obtain ⟨l, hl⟩ := hz
      have hu : u ∈ Φ.F s k := by rw [hk]; exact Finset.mem_singleton_self u
      rw [Φ.contrib_eval hu hl]
      have hlk1 : l ≠ k + 1 := by
        rintro rfl; rw [hk1, Finset.mem_singleton] at hl; exact hzw hl
      rw [if_neg hlk1]; split_ifs <;> omega
    · push Not at hz; rw [Φ.contrib_of_not_mem' hz u]
  have := one t i h1 h2'; have := one t' i' h3 h4; omega

end FibSys

namespace FibSys

variable (Φ : FibSys V)

/-- `j` contains `w` in fibre `k`, and `i` is the fibre before. -/
def Pre (w : V) (j : Φ.J) (i : Fin 3) : Prop := ∃ k, w ∈ Φ.F j k ∧ i = k + 2

/-- The fibres of the optional new arc. -/
def arcFib (u w : V) (arc : Bool) : Fin 3 → Finset V := if arc then ![{u}, {w}, ∅] else ![∅, ∅, ∅]

omit [Fintype V] in
lemma arcFib_false (u w v : V) (i : Fin 3) : v ∉ arcFib u w false i := by
  fin_cases i <;> simp [arcFib]

omit [Fintype V] in
lemma arcFib_true (u w v : V) (i : Fin 3) : v ∈ arcFib u w true i ↔ (i = 0 ∧ v = u) ∨ (i = 1 ∧ v = w) := by
  fin_cases i <;> simp [arcFib]

/-- **Re-insertion gadget**: insert `u` (in no triangle) into the (empty) fibre before `w` in every triangle
of `w`, and, if `arc`, add a new arc triangle `u → w`. -/
noncomputable def insBefore (u w : V) (arc : Bool) (hu : ∀ j i, u ∉ Φ.F j i) (huw : u ≠ w)
    (hpre : ∀ j k, w ∈ Φ.F j k → Φ.F j (k + 2) = ∅) (hws : ∀ j k, w ∈ Φ.F j k → Φ.F j k = {w})
    (harc : arc = true → ∀ j j' k k', w ∈ Φ.F j k → w ∈ Φ.F j' k' → j = j') : FibSys V where
  J := Φ.J ⊕ Unit
  F := fun j => match j with
    | .inl j => fun i => if Φ.Pre w j i then {u} else Φ.F j i
    | .inr _ => arcFib u w arc
  card_le := by
    rintro (j | _) i
    · simp only; split_ifs
      · simp
      · exact Φ.card_le j i
    · cases arc <;> fin_cases i <;> simp [arcFib]
  disj := by
    rintro (j | _) i i' hii
    · simp only
      split_ifs with h1 h2 h2
      · obtain ⟨k, hk, rfl⟩ := h1; obtain ⟨k', hk', rfl⟩ := h2
        have := Φ.mem_unique hk hk'; subst this; exact absurd rfl hii
      · rw [Finset.disjoint_singleton_left]; exact hu j i'
      · rw [Finset.disjoint_singleton_right]; exact hu j i
      · exact Φ.disj j i i' hii
    · cases arc <;> fin_cases i <;> fin_cases i' <;> simp_all [eq_comm, arcFib]
  single := by
    rintro (j | _) (j' | _) i i' v hjj h1 h2
    · simp only at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ with p1 p2 p2
      · simp
      · simp
      · rw [Finset.mem_singleton] at h2; subst h2; exact absurd h1 (hu j i)
      · exact Φ.single j j' i i' v (fun e => hjj (congrArg _ e)) h1 h2
    · simp only at h1 h2 ⊢
      split_ifs at h1 ⊢ with p1
      · simp
      · cases arc
        · exact absurd h2 (arcFib_false u w v i')
        · rcases (arcFib_true u w v i').1 h2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact absurd h1 (hu j i)
          · rw [hws j i h1]; simp
    · simp only at h1 h2 ⊢
      cases arc
      · exact absurd h1 (arcFib_false u w v i)
      · rcases (arcFib_true u w v i).1 h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [arcFib]
    · exact absurd rfl hjj
  three := by
    intro j1 j2 j3 i1 i2 i3 v h12 h13 h23 m1 m2 m3
    -- memberships of `v ≠ u` are those of `Φ` (plus the arc for `v = w`)
    by_cases hvu : v = u
    · subst hvu
      -- `u` lies in triangles of `w` (and the arc); `w` lies in at most two triangles
      have inl_w : ∀ (j : Φ.J) (i : Fin 3), v ∈ (if Φ.Pre w j i then ({v} : Finset V) else Φ.F j i) →
          ∃ k, w ∈ Φ.F j k := by
        intro j i hm; split_ifs at hm with hp
        · obtain ⟨k, hk, -⟩ := hp; exact ⟨k, hk⟩
        · exact absurd hm (hu j i)
      rcases j1 with j1 | _ <;> rcases j2 with j2 | _ <;> rcases j3 with j3 | _
      · obtain ⟨k1, w1⟩ := inl_w j1 i1 m1; obtain ⟨k2, w2⟩ := inl_w j2 i2 m2; obtain ⟨k3, w3⟩ := inl_w j3 i3 m3
        exact Φ.three j1 j2 j3 k1 k2 k3 w (fun e => h12 (congrArg _ e)) (fun e => h13 (congrArg _ e))
          (fun e => h23 (congrArg _ e)) w1 w2 w3
      · cases arc
        · exact absurd m3 (arcFib_false _ _ _ _)
        · obtain ⟨k1, w1⟩ := inl_w j1 i1 m1; obtain ⟨k2, w2⟩ := inl_w j2 i2 m2
          exact h12 (congrArg _ (harc rfl j1 j2 k1 k2 w1 w2))
      · cases arc
        · exact absurd m2 (arcFib_false _ _ _ _)
        · obtain ⟨k1, w1⟩ := inl_w j1 i1 m1; obtain ⟨k3, w3⟩ := inl_w j3 i3 m3
          exact h13 (congrArg _ (harc rfl j1 j3 k1 k3 w1 w3))
      · exact h23 rfl
      · cases arc
        · exact absurd m1 (arcFib_false _ _ _ _)
        · obtain ⟨k2, w2⟩ := inl_w j2 i2 m2; obtain ⟨k3, w3⟩ := inl_w j3 i3 m3
          exact h23 (congrArg _ (harc rfl j2 j3 k2 k3 w2 w3))
      · exact h13 rfl
      · exact h12 rfl
      · exact h12 rfl
    · have inl_mem : ∀ (j : Φ.J) (i : Fin 3), v ∈ (if Φ.Pre w j i then ({u} : Finset V) else Φ.F j i) →
          v ∈ Φ.F j i := by
        intro j i hm; split_ifs at hm
        · exact absurd (Finset.mem_singleton.1 hm) hvu
        · exact hm
      rcases j1 with j1 | _ <;> rcases j2 with j2 | _ <;> rcases j3 with j3 | _
      · exact Φ.three j1 j2 j3 i1 i2 i3 v (fun e => h12 (congrArg _ e)) (fun e => h13 (congrArg _ e))
          (fun e => h23 (congrArg _ e)) (inl_mem _ _ m1) (inl_mem _ _ m2) (inl_mem _ _ m3)
      · cases arc
        · exact absurd m3 (arcFib_false _ _ _ _)
        · have hvw : v = w := by
            rcases (arcFib_true _ _ _ _).1 m3 with ⟨-, h⟩ | ⟨-, h⟩; exacts [absurd h hvu, h]
          subst hvw
          exact h12 (congrArg _ (harc rfl j1 j2 i1 i2 (inl_mem _ _ m1) (inl_mem _ _ m2)))
      · cases arc
        · exact absurd m2 (arcFib_false _ _ _ _)
        · have hvw : v = w := by
            rcases (arcFib_true _ _ _ _).1 m2 with ⟨-, h⟩ | ⟨-, h⟩; exacts [absurd h hvu, h]
          subst hvw
          exact h13 (congrArg _ (harc rfl j1 j3 i1 i3 (inl_mem _ _ m1) (inl_mem _ _ m3)))
      · exact h23 rfl
      · cases arc
        · exact absurd m1 (arcFib_false _ _ _ _)
        · have hvw : v = w := by
            rcases (arcFib_true _ _ _ _).1 m1 with ⟨-, h⟩ | ⟨-, h⟩; exacts [absurd h hvu, h]
          subst hvw
          exact h23 (congrArg _ (harc rfl j2 j3 i2 i3 (inl_mem _ _ m2) (inl_mem _ _ m3)))
      · exact h13 rfl
      · exact h12 rfl
      · exact h12 rfl
  fJ := inferInstance

section insmat
variable {u w : V} {arc : Bool} {hu : ∀ j i, u ∉ Φ.F j i} {huw : u ≠ w}
  {hpre : ∀ j k, w ∈ Φ.F j k → Φ.F j (k + 2) = ∅} {hws : ∀ j k, w ∈ Φ.F j k → Φ.F j k = {w}}
  {harc : arc = true → ∀ j j' k k', w ∈ Φ.F j k → w ∈ Φ.F j' k' → j = j'}

lemma insBefore_mem_inl {x : V} (hx : x ≠ u) (j : Φ.J) (i : Fin 3) :
    x ∈ (Φ.insBefore u w arc hu huw hpre hws harc).F (.inl j) i ↔ x ∈ Φ.F j i := by
  show x ∈ (if Φ.Pre w j i then {u} else Φ.F j i) ↔ _
  split_ifs with hp
  · rw [Finset.mem_singleton]
    obtain ⟨k, hk, rfl⟩ := hp
    rw [hpre j k hk]; simp [hx]
  · rfl

/-- Entries away from `u` are unchanged. -/
lemma insBefore_mat {x y : V} (hx : x ≠ u) (hy : y ≠ u) :
    (Φ.insBefore u w arc hu huw hpre hws harc).mat x y = Φ.mat x y := by
  set Γ := Φ.insBefore u w arc hu huw hpre hws harc with hΓ
  have arcw : ∀ z i, z ≠ u → z ∈ Γ.F (.inr ()) i → z = w := by
    intro z i hz hm
    cases arc
    · exact absurd hm (arcFib_false u w z i)
    · rcases (arcFib_true u w z i).1 hm with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h hz
      · exact h
  have harc0 : Γ.contrib (.inr ()) x y = 0 := by
    by_cases hxa : ∃ i, x ∈ Γ.F (.inr ()) i
    · obtain ⟨i, hi⟩ := hxa
      have hxw := arcw x i hx hi
      by_cases hya : ∃ i, y ∈ Γ.F (.inr ()) i
      · obtain ⟨i', hi'⟩ := hya
        have hyw := arcw y i' hy hi'
        rw [hxw, hyw]; exact Γ.contrib_self _ w
      · push Not at hya; exact Γ.contrib_of_not_mem' hya x
    · push Not at hxa; exact Γ.contrib_of_not_mem hxa y
  rw [mat_eq_sum, mat_eq_sum]
  show (∑ s : Φ.J ⊕ Unit, Γ.contrib s x y) = _
  rw [Fintype.sum_sum_type, show (∑ a : Unit, Γ.contrib (.inr a) x y) = Γ.contrib (.inr ()) x y from
    Fintype.sum_unique _, harc0, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold contrib
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ind01_eq (Φ.insBefore_mem_inl hx j i), ind01_eq (Φ.insBefore_mem_inl hy j (i + 1)),
    ind01_eq (Φ.insBefore_mem_inl hy j i), ind01_eq (Φ.insBefore_mem_inl hx j (i + 1))]

lemma insBefore_contrib_inl {x y : V} (hx : x ≠ u) (hy : y ≠ u) (j : Φ.J) :
    (Φ.insBefore u w arc hu huw hpre hws harc).contrib (.inl j) x y = Φ.contrib j x y := by
  unfold contrib
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ind01_eq (Φ.insBefore_mem_inl hx j i), ind01_eq (Φ.insBefore_mem_inl hy j (i + 1)),
    ind01_eq (Φ.insBefore_mem_inl hy j i), ind01_eq (Φ.insBefore_mem_inl hx j (i + 1))]

lemma insBefore_mem_u (j : Φ.J) (k : Fin 3) (hk : w ∈ Φ.F j k) :
    (Φ.insBefore u w arc hu huw hpre hws harc).F (.inl j) (k + 2) = {u} := by
  show (if Φ.Pre w j (k + 2) then {u} else Φ.F j (k + 2)) = {u}
  rw [if_pos ⟨k, hk, rfl⟩]

lemma insBefore_not_u (j : Φ.J) (hj : ∀ k, w ∉ Φ.F j k) (i : Fin 3) :
    u ∉ (Φ.insBefore u w arc hu huw hpre hws harc).F (.inl j) i := by
  show u ∉ (if Φ.Pre w j i then {u} else Φ.F j i)
  rw [if_neg (fun ⟨k, hk, _⟩ => hj k hk)]; exact hu j i

/-- The new row: opposite to the row of `w` off `{u, w}`. -/
lemma insBefore_row {z : V} (hzu : z ≠ u) (hzw : z ≠ w) :
    (Φ.insBefore u w arc hu huw hpre hws harc).mat u z = -Φ.mat w z := by
  set Γ := Φ.insBefore u w arc hu huw hpre hws harc with hΓ
  have per : ∀ j, Γ.contrib (.inl j) u z = -Φ.contrib j w z := by
    intro j
    by_cases hj : ∃ k, w ∈ Φ.F j k
    · obtain ⟨k, hk⟩ := hj
      have hU : Γ.F (.inl j) (k + 2) = {u} := Φ.insBefore_mem_u j k hk
      have hW : Γ.F (.inl j) k = {w} := by
        show (if Φ.Pre w j k then {u} else Φ.F j k) = {w}
        rw [if_neg]
        · exact hws j k hk
        · rintro ⟨k', hk', e⟩
          have := Φ.mem_unique hk hk'
          subst this
          revert e; fin_cases k <;> decide
      have hk2 : k + 2 ≠ k := by fin_cases k <;> decide
      have := Γ.contrib_anti hk2 hU hW hzu hzw
      rw [Φ.insBefore_contrib_inl (Ne.symm huw) hzu j] at this
      rw [this, neg_neg]
    · push Not at hj
      rw [Γ.contrib_of_not_mem (Φ.insBefore_not_u j hj) z, Φ.contrib_of_not_mem hj z, neg_zero]
  have harc0 : Γ.contrib (.inr ()) u z = 0 := by
    refine Γ.contrib_of_not_mem' (fun i hi => ?_) u
    cases arc
    · exact arcFib_false u w z i hi
    · rcases (arcFib_true u w z i).1 hi with ⟨-, h⟩ | ⟨-, h⟩
      · exact hzu h
      · exact hzw h
  rw [mat_eq_sum, mat_eq_sum]
  show (∑ s : Φ.J ⊕ Unit, Γ.contrib s u z) = _
  rw [Fintype.sum_sum_type, show (∑ a : Unit, Γ.contrib (.inr a) u z) = Γ.contrib (.inr ()) u z from
    Fintype.sum_unique _, harc0, add_zero, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => per j

/-- The new entry `(u, w)`: one per triangle of `w`, plus the arc. -/
lemma insBefore_uw :
    (Φ.insBefore u w arc hu huw hpre hws harc).mat u w =
      (∑ j : Φ.J, if Φ.At w j then (1 : ℤ) else 0) + (if arc then 1 else 0) := by
  set Γ := Φ.insBefore u w arc hu huw hpre hws harc with hΓ
  have per : ∀ j, Γ.contrib (.inl j) u w = if Φ.At w j then 1 else 0 := by
    intro j
    by_cases hj : Φ.At w j
    · obtain ⟨k, hk⟩ := hj
      rw [if_pos ⟨k, hk⟩]
      have hU : u ∈ Γ.F (.inl j) (k + 2) := by rw [Φ.insBefore_mem_u j k hk]; exact Finset.mem_singleton_self u
      have hW : w ∈ Γ.F (.inl j) k := (Φ.insBefore_mem_inl (Ne.symm huw) j k).2 hk
      rw [Γ.contrib_eval hU hW]; fin_cases k <;> decide
    · rw [if_neg hj]
      exact Γ.contrib_of_not_mem (Φ.insBefore_not_u j (fun k hk => hj ⟨k, hk⟩)) w
  have harc1 : Γ.contrib (.inr ()) u w = if arc then 1 else 0 := by
    cases arc
    · exact Γ.contrib_of_not_mem (fun i => arcFib_false u w u i) w
    · have h0 : u ∈ Γ.F (.inr ()) 0 := (arcFib_true u w u 0).2 (Or.inl ⟨rfl, rfl⟩)
      have h1 : w ∈ Γ.F (.inr ()) 1 := (arcFib_true u w w 1).2 (Or.inr ⟨rfl, rfl⟩)
      rw [Γ.contrib_eval h0 h1]; decide
  rw [mat_eq_sum]
  show (∑ s : Φ.J ⊕ Unit, Γ.contrib s u w) = _
  rw [Fintype.sum_sum_type, show (∑ a : Unit, Γ.contrib (.inr a) u w) = Γ.contrib (.inr ()) u w from
    Fintype.sum_unique _, harc1]
  congr 1
  exact Finset.sum_congr rfl fun j _ => per j

end insmat

/-- In the triangles of a double pair, every third vertex is a neighbour of `u`. -/
lemma double_tri_nbr {u w : V} (h2 : Φ.mat u w = 2) {t : Φ.J} (hut : Φ.At u t) (hwt : Φ.At w t) {x : V}
    (hxt : Φ.At x t) (hxu : x ≠ u) (hxw : x ≠ w) : Φ.mat u x ≠ 0 := by
  obtain ⟨t1, t2, i1, i2, h12, a1, b1, a2, b2, ou, -⟩ := Φ.double_tris h2
  have eu : Φ.mat u x = Φ.contrib t1 u x + Φ.contrib t2 u x :=
    Φ.mat_eq_two h12 (fun r a b l hl => by rcases ou r ⟨l, hl⟩ with e | e; exacts [a e, b e]) x
  -- each contribution is `≤ 0`, and the one of `t` is `-1`
  have one : ∀ (s : Φ.J) (k : Fin 3), Φ.F s k = {u} → Φ.F s (k + 1) = {w} →
      (Φ.contrib s u x ≤ 0) ∧ (Φ.At x s → Φ.contrib s u x = -1) := by
    intro s k hk hk1
    have hu : u ∈ Φ.F s k := by rw [hk]; exact Finset.mem_singleton_self u
    have key : ∀ l, x ∈ Φ.F s l → Φ.contrib s u x = -1 := by
      intro l hl
      rw [Φ.contrib_eval hu hl]
      have hlk : l ≠ k := by rintro rfl; rw [hk, Finset.mem_singleton] at hl; exact hxu hl
      have hlk1 : l ≠ k + 1 := by rintro rfl; rw [hk1, Finset.mem_singleton] at hl; exact hxw hl
      have : l = k + 2 := by revert hlk hlk1; fin_cases l <;> fin_cases k <;> decide
      subst this; fin_cases k <;> decide
    refine ⟨?_, fun ⟨l, hl⟩ => key l hl⟩
    by_cases hx : ∃ l, x ∈ Φ.F s l
    · obtain ⟨l, hl⟩ := hx; rw [key l hl]; omega
    · push Not at hx; rw [Φ.contrib_of_not_mem' hx u]
  obtain ⟨c1, d1⟩ := one t1 i1 a1 b1
  obtain ⟨c2, d2⟩ := one t2 i2 a2 b2
  rcases ou t hut with rfl | rfl
  · have := d1 hxt; omega
  · have := d2 hxt; omega

/-- **Budget lemma.** If `c` lies in a triangle `t` and in at most one other triangle, then `c` has no three
pairwise non-adjacent neighbours outside `t`. -/
lemma budget {c : V} {t s : Φ.J} (hct : Φ.At c t) (hcs : Φ.At c s) (hts : t ≠ s)
    (h2 : ∀ r, Φ.At c r → r = t ∨ r = s) {x1 x2 x3 : V} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (a1 : Φ.mat c x1 ≠ 0) (a2 : Φ.mat c x2 ≠ 0) (a3 : Φ.mat c x3 ≠ 0)
    (n1 : ¬ Φ.At x1 t) (n2 : ¬ Φ.At x2 t) (n3 : ¬ Φ.At x3 t)
    (z12 : Φ.mat x1 x2 = 0) (z13 : Φ.mat x1 x3 = 0) (z23 : Φ.mat x2 x3 = 0) : False := by
  obtain ⟨i, hi⟩ := hcs
  -- every `xₖ` lies in `s`, outside the fibre of `c`
  have ins : ∀ x, Φ.mat c x ≠ 0 → ¬ Φ.At x t → ∃ l, l ≠ i ∧ x ∈ Φ.F s l := by
    intro x hx hxt
    obtain ⟨r, hcr, hxr⟩ := Φ.exists_at_of_ne hx
    rcases h2 r hcr with rfl | rfl
    · exact absurd hxr hxt
    · obtain ⟨l, hl⟩ := hxr
      refine ⟨l, ?_, hl⟩
      rintro rfl
      -- `c` would have a fibre-mate, but it lies in two triangles
      have hcx : c ≠ x := by rintro rfl; exact hx (by have := Φ.mat_skew' c c; omega)
      have hc1 : (Φ.F r l).card = 1 := by
        obtain ⟨k, hk⟩ := hct; exact Φ.single r t l k c (Ne.symm hts) hi hk
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hc1
      rw [hy, Finset.mem_singleton] at hi hl; exact hcx (hi.trans hl.symm)
  obtain ⟨l1, ne1, m1⟩ := ins x1 a1 n1
  obtain ⟨l2, ne2, m2⟩ := ins x2 a2 n2
  obtain ⟨l3, ne3, m3⟩ := ins x3 a3 n3
  -- two of them share a fibre; the third is joined to them
  have only : ∀ {x x' : V} {l : Fin 3}, x ∈ Φ.F s l → x' ∈ Φ.F s l → x ≠ x' → ∀ r, Φ.At x r → r = s := by
    intro x x' l hx hx' hne r ⟨k, hk⟩
    by_contra hr
    have := Φ.single s r l k x (Ne.symm hr) hx hk
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 this
    rw [hy, Finset.mem_singleton] at hx hx'; exact hne (hx.trans hx'.symm)
  have clash : ∀ {x x' x'' : V} {l l'' : Fin 3}, x ∈ Φ.F s l → x' ∈ Φ.F s l → x ≠ x' → x'' ∈ Φ.F s l'' →
      l ≠ l'' → Φ.mat x x'' = 0 → False := by
    intro x x' x'' l l'' hx hx' hne hx'' hll h0
    apply Φ.contrib_ne_zero hx hx'' hll
    rw [← h0, mat_eq_sum, Finset.sum_eq_single s]
    · intro r _ hr; exact Φ.contrib_of_not_mem (fun k hk => hr (only hx hx' hne r ⟨k, hk⟩)) x''
    · intro h; exact absurd (Finset.mem_univ s) h
  have three_le : ∀ {l : Fin 3}, x1 ∈ Φ.F s l → x2 ∈ Φ.F s l → x3 ∈ Φ.F s l → False := by
    intro l h1 h2 h3
    have : ({x1, x2, x3} : Finset V) ⊆ Φ.F s l := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23] at hc
    have := Φ.card_le s l; omega
  have pig : l1 = l2 ∨ l1 = l3 ∨ l2 = l3 := by
    revert ne1 ne2 ne3; fin_cases i <;> fin_cases l1 <;> fin_cases l2 <;> fin_cases l3 <;> decide
  rcases pig with e | e | e
  · subst e
    by_cases e3 : l1 = l3
    · subst e3; exact three_le m1 m2 m3
    · exact clash m1 m2 h12 m3 e3 z13
  · subst e
    by_cases e2 : l1 = l2
    · subst e2; exact three_le m1 m2 m3
    · exact clash m1 m3 h13 m2 e2 z12
  · subst e
    by_cases e1 : l2 = l1
    · subst e1; exact three_le m1 m2 m3
    · exact clash m2 m3 h23 m1 e1 (by rw [Φ.mat_skew', z12, neg_zero])

/-- Entries of a fibre system lie in `[-2, 2]`. -/
lemma mat_le_two (a b : V) : Φ.mat a b ≤ 2 := by
  by_cases hab : Φ.mat a b ≤ 0
  · omega
  push Not at hab
  obtain ⟨t, i, ha, hb⟩ := Φ.exists_next hab
  by_cases h2 : ∃ t', t' ≠ t ∧ Φ.At a t'
  · obtain ⟨t', ht', ha'⟩ := h2
    have := Φ.mat_eq_two (Ne.symm ht') (fun r h1 h2' l hl => by
      rcases Φ.at_two ⟨i, ha⟩ ha' ⟨l, hl⟩ with e | e | e
      · exact ht' e.symm
      · exact h1 e.symm
      · exact h2' e.symm) b
    rcases Φ.contrib_abs_le t a b with e1 | e1 | e1 <;> rcases Φ.contrib_abs_le t' a b with e2 | e2 | e2 <;> omega
  · push Not at h2
    have : Φ.mat a b = Φ.contrib t a b := by
      rw [FibSys.mat_eq_sum, Finset.sum_eq_single t]
      · intro r _ hr; exact Φ.contrib_of_not_mem (fun l hl => (h2 r hr ⟨l, hl⟩).elim) b
      · intro h; exact absurd (Finset.mem_univ t) h
    rcases Φ.contrib_abs_le t a b with e | e | e <;> omega

end FibSys

namespace MND

variable {S : Matrix V V ℤ} (h : MND S)
include h

/-- **A double arrow `u ⇒ w` makes `u, w` exact anti-twins**, and all other neighbours of `u` point to `u`. -/
theorem double_exact {u w : V} (h2 : S u w = 2) :
    (∀ z, z ≠ u → z ≠ w → S w z = -S u z) ∧ (∀ z, z ≠ w → S u z ≤ 0) := by
  have huw : u ≠ w := h.ne_of_ne (by rw [h2]; decide)
  have hs : ({u, w} : Finset V).card + 3 ≤ Fintype.card V := by
    have := Finset.card_le_two (a := u) (b := w); have := h.card8; omega
  obtain ⟨y1, y2, -, h12, -, -, n1, n2, -⟩ := exists_three_outside _ hs
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n1 n2
  have at_y : ∀ y, y ≠ u → y ≠ w →
      (∀ z, z ≠ u → z ≠ w → z ≠ y → S w z = -S u z) ∧ (∀ z, z ≠ w → z ≠ y → S u z ≤ 0) := by
    intro y hyu hyw
    obtain ⟨Φ, hΦ, -⟩ := h.fib y
    have h2' : Φ.mat u w = 2 := by rw [hΦ u w (Ne.symm hyu) (Ne.symm hyw)]; exact h2
    refine ⟨fun z hzu hzw hzy => ?_, fun z hzw hzy => ?_⟩
    · rw [← hΦ w z (Ne.symm hyw) hzy, ← hΦ u z (Ne.symm hyu) hzy]; exact Φ.double_anti h2' z hzu hzw
    · rw [← hΦ u z (Ne.symm hyu) hzy]; exact Φ.double_sign h2' z hzw
  obtain ⟨a1, b1⟩ := at_y y1 n1.1 n1.2
  obtain ⟨a2, b2⟩ := at_y y2 n2.1 n2.2
  refine ⟨fun z hzu hzw => ?_, fun z hzw => ?_⟩
  · by_cases hz : z = y1
    · subst hz; exact a2 z hzu hzw h12
    · exact a1 z hzu hzw hz
  · by_cases hz : z = y1
    · subst hz; exact b2 z hzw h12
    · exact b1 z hzw hz

/-- A set closed except through `c` (and not everything) contains a neighbour of `c`. -/
lemma exists_adj_of_closed {c : V} {U : Finset V} (hsep : ∀ y ∈ U, ∀ z, z ∉ U → z ≠ c → S y z = 0)
    {y : V} (hy : y ∈ U) {z : V} (hzU : z ∉ U) (hzc : z ≠ c) (hcU : c ∉ U) : ∃ x ∈ U, S c x ≠ 0 := by
  have hp := h.reach_b hsep hzU hzc hy
  rcases Relation.ReflTransGen.cases_tail hp with e | ⟨x, -, hx, -, hxc⟩
  · exact absurd (e ▸ hy) hcU
  · rcases Finset.mem_insert.1 hx with rfl | hxU
    · exact absurd (h.diag x) hxc
    · exact ⟨x, hxU, h.symm_ne hxc⟩

/-- **Cut or two**: a set `R` (|R| ≥ 3, at most `n - 3`) closed except through `c` either contradicts the cut
lemma, or contains two non-adjacent neighbours of `c`. -/
theorem cut_or_two (c : V) (R : Finset V) (hcR : c ∉ R) (hR3 : 3 ≤ R.card) (hRn : R.card + 3 ≤ Fintype.card V)
    (hsep : ∀ y ∈ R, ∀ z, z ∉ R → z ≠ c → S y z = 0) :
    ∃ r1 r2, r1 ∈ R ∧ r2 ∈ R ∧ r1 ≠ r2 ∧ S c r1 ≠ 0 ∧ S c r2 ≠ 0 ∧ S r1 r2 = 0 := by
  obtain ⟨z0, hz0⟩ : ∃ z, z ∉ insert c R := by
    by_contra hall; push Not at hall
    have : (Finset.univ : Finset V) ⊆ insert c R := fun z _ => hall z
    have := Finset.card_le_card this; rw [Finset.card_univ, Finset.card_insert_of_notMem hcR] at this; omega
  rw [Finset.mem_insert, not_or] at hz0
  obtain ⟨y0, hy0⟩ : R.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨r1, hr1, hcr1⟩ := h.exists_adj_of_closed hsep hy0 hz0.2 hz0.1 hcR
  let Rel := fun a b => a ∈ R ∧ b ∈ R ∧ S a b ≠ 0
  set A := R.filter (fun x => Relation.ReflTransGen Rel r1 x) with hA
  have memA : ∀ x, x ∈ A ↔ x ∈ R ∧ Relation.ReflTransGen Rel r1 x := fun x => by simp [hA]
  have hr1A : r1 ∈ A := (memA r1).2 ⟨hr1, Relation.ReflTransGen.refl⟩
  have Aclosed : ∀ y ∈ A, ∀ z, z ∉ A → z ≠ c → S y z = 0 := by
    intro y hy z hz hzc
    by_contra hne
    obtain ⟨hyR, hpy⟩ := (memA y).1 hy
    by_cases hzR : z ∈ R
    · exact hz ((memA z).2 ⟨hzR, hpy.tail ⟨hyR, hzR, hne⟩⟩)
    · exact hne (hsep y hyR z hzR hzc)
  have lift : ∀ x, Relation.ReflTransGen Rel r1 x →
      Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ S a b ≠ 0) r1 x := by
    intro x hx
    induction hx with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b d hb hbd ih =>
      refine ih.tail ⟨(memA b).2 ⟨hbd.1, hb⟩, (memA d).2 ⟨hbd.2.1, hb.tail hbd⟩, hbd.2.2⟩
  have hAc : GConn S A := by
    have hsym : Symmetric (fun a b => a ∈ A ∧ b ∈ A ∧ S a b ≠ 0) :=
      fun a b hab => ⟨hab.2.1, hab.1, h.symm_ne hab.2.2⟩
    intro a ha b hb
    exact (Relation.ReflTransGen.symmetric hsym (lift a ((memA a).1 ha).2)).trans (lift b ((memA b).1 hb).2)
  have hcA : c ∉ A := fun hc => hcR ((memA c).1 hc).1
  have hAR : A ⊆ R := fun x hx => ((memA x).1 hx).1
  by_cases hA3 : 3 ≤ A.card
  · exact (h.cut c A hcA hA3 (by have := Finset.card_le_card hAR; omega) hAc Aclosed).elim
  · push Not at hA3
    obtain ⟨y1, hy1⟩ : (R \ A).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hAR]; omega
    have hsep' : ∀ y ∈ R \ A, ∀ z, z ∉ R \ A → z ≠ c → S y z = 0 := by
      intro y hy z hz hzc
      rw [Finset.mem_sdiff] at hy
      by_cases hzA : z ∈ A
      · rw [h.skew]; rw [Aclosed z hzA y hy.2 (fun e => hcR (e ▸ hy.1))]; rfl
      · have hzR : z ∉ R := fun hzR => hz (Finset.mem_sdiff.2 ⟨hzR, hzA⟩)
        exact hsep y hy.1 z hzR hzc
    obtain ⟨r2, hr2, hcr2⟩ := h.exists_adj_of_closed hsep' hy1
      (show r1 ∉ R \ A from fun h' => (Finset.mem_sdiff.1 h').2 hr1A) (fun e => hcR (e ▸ hr1))
      (fun h' => hcR (Finset.mem_sdiff.1 h').1)
    rw [Finset.mem_sdiff] at hr2
    exact ⟨r1, r2, hr1, hr2.1, fun e => hr2.2 (e ▸ hr1A), hcr1, hcr2,
      Aclosed r1 hr1A r2 hr2.2 (fun e => hcR (e ▸ hr2.1))⟩

lemma exists_outside (s : Finset V) (hs : s.card < Fintype.card V) : ∃ x, x ∉ s := by
  by_contra hall; push Not at hall
  have : (Finset.univ : Finset V) ⊆ s := fun z _ => hall z
  have := Finset.card_le_card this; rw [Finset.card_univ] at this; omega

/-- The case `N(u) = {w, c}` of a double arrow, with a further vertex `z0` whose only neighbour is `c`. -/
lemma no_double_c1 {u w c z0 : V} (h2 : S u w = 2) (hNu : ∀ z, z ≠ w → z ≠ c → S u z = 0)
    (hNw : ∀ z, z ≠ u → z ≠ c → S w z = 0) (hNz : ∀ z, z ≠ c → S z0 z = 0) (hcz : S c z0 ≠ 0)
    (hz0u : z0 ≠ u) (hz0w : z0 ≠ w) (hz0c : z0 ≠ c) (hcu : c ≠ u) (hcw : c ≠ w) (huc : S u c ≠ 0) : False := by
  have huw : u ≠ w := h.ne_of_ne (by rw [h2]; decide)
  set K : Finset V := {u, w, z0, c} with hK
  set R : Finset V := Finset.univ \ K with hR
  have hKc : K.card ≤ 4 := Finset.card_le_four
  have memR : ∀ x, x ∈ R ↔ x ≠ u ∧ x ≠ w ∧ x ≠ z0 ∧ x ≠ c := by intro x; simp [hR, hK]
  have hRc : R.card + 4 ≥ Fintype.card V := by
    rw [hR, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  have hKc' : K.card = 4 := by
    rw [hK, Finset.card_insert_of_notMem (by simp [huw, Ne.symm hz0u, Ne.symm hcu]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hz0w, Ne.symm hcw]), Finset.card_pair (Ne.symm hz0c).symm]
  have hRc' : R.card + 4 = Fintype.card V := by
    rw [hR, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hKc']
    have := Finset.card_le_univ K; omega
  have hsep : ∀ y ∈ R, ∀ x, x ∉ R → x ≠ c → S y x = 0 := by
    intro y hy x hx hxc
    obtain ⟨hyu, hyw, hyz, hyc⟩ := (memR y).1 hy
    have hx' : x = u ∨ x = w ∨ x = z0 := by
      by_contra hn; push Not at hn; exact hx ((memR x).2 ⟨hn.1, hn.2.1, hn.2.2, hxc⟩)
    rw [h.skew]
    rcases hx' with rfl | rfl | rfl
    · rw [hNu y hyw hyc, neg_zero]
    · rw [hNw y hyu hyc, neg_zero]
    · rw [hNz y hyc, neg_zero]
  have hcR : c ∉ R := fun hc => ((memR c).1 hc).2.2.2 rfl
  have h8 := h.card8
  obtain ⟨r1, r2, hr1, hr2, hr12, hc1, hc2, h0⟩ := h.cut_or_two c R hcR (by omega) (by omega) hsep
  obtain ⟨y, hy⟩ := h.exists_outside ({u, w, z0, c, r1, r2} : Finset V) (by
    have := Finset.card_le_six (a := u) (b := w) (c := z0) (d := c) (e := r1) (f := r2); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨hyu, hyw, hyz, hyc, hy1, hy2⟩ := hy
  obtain ⟨Φ, hΦ, -⟩ := h.fib y
  have e : ∀ a b, a ≠ y → b ≠ y → Φ.mat a b = S a b := fun a b ha hb => hΦ a b ha hb
  have h2' : Φ.mat u w = 2 := by rw [e u w (Ne.symm hyu) (Ne.symm hyw)]; exact h2
  obtain ⟨t1, t2, i1, i2, ht12, a1, b1, a2, b2, ou, -⟩ := Φ.double_tris h2'
  have hwt : ∀ r, (r = t1 ∨ r = t2) → Φ.At u r ∧ Φ.At w r := by
    rintro r (rfl | rfl)
    · exact ⟨⟨i1, by rw [a1]; exact Finset.mem_singleton_self u⟩, ⟨i1 + 1, by rw [b1]; exact Finset.mem_singleton_self w⟩⟩
    · exact ⟨⟨i2, by rw [a2]; exact Finset.mem_singleton_self u⟩, ⟨i2 + 1, by rw [b2]; exact Finset.mem_singleton_self w⟩⟩
  obtain ⟨T, huT, hcT⟩ := Φ.exists_at_of_ne (show Φ.mat u c ≠ 0 by rw [e u c (Ne.symm hyu) (Ne.symm hyc)]; exact huc)
  have hT := ou T huT
  obtain ⟨-, hwT⟩ := hwt T hT
  have notT : ∀ x, x ≠ u → x ≠ w → x ≠ y → S u x = 0 → ¬ Φ.At x T := by
    intro x hxu hxw hxy h0 hx
    exact Φ.double_tri_nbr h2' huT hwT hx hxu hxw (by rw [e u x (Ne.symm hyu) hxy]; exact h0)
  obtain ⟨s', hcs, hzs⟩ := Φ.exists_at_of_ne (show Φ.mat c z0 ≠ 0 by rw [e c z0 (Ne.symm hyc) (Ne.symm hyz)]; exact hcz)
  have hz0T := notT z0 hz0u hz0w (Ne.symm hyz) (hNu z0 (Ne.symm hz0w).symm hz0c)
  have hTs : T ≠ s' := fun h' => hz0T (h' ▸ hzs)
  have h2c : ∀ r, Φ.At c r → r = T ∨ r = s' := by
    intro r hr
    rcases Φ.at_two hcT hcs hr with e' | e' | e'
    · exact absurd e' hTs
    · exact Or.inl e'.symm
    · exact Or.inr e'.symm
  obtain ⟨hr1u, hr1w, hr1z, hr1c⟩ := (memR r1).1 hr1
  obtain ⟨hr2u, hr2w, hr2z, hr2c⟩ := (memR r2).1 hr2
  exact Φ.budget hcT hcs hTs h2c (x1 := z0) (x2 := r1) (x3 := r2) (Ne.symm hr1z) (Ne.symm hr2z) hr12
    (by rw [e c z0 (Ne.symm hyc) (Ne.symm hyz)]; exact hcz)
    (by rw [e c r1 (Ne.symm hyc) (Ne.symm hy1)]; exact hc1)
    (by rw [e c r2 (Ne.symm hyc) (Ne.symm hy2)]; exact hc2)
    hz0T (notT r1 hr1u hr1w (Ne.symm hy1) (hNu r1 hr1w hr1c)) (notT r2 hr2u hr2w (Ne.symm hy2) (hNu r2 hr2w hr2c))
    (by rw [e z0 r1 (Ne.symm hyz) (Ne.symm hy1)]; exact hNz r1 hr1c)
    (by rw [e z0 r2 (Ne.symm hyz) (Ne.symm hy2)]; exact hNz r2 hr2c)
    (by rw [e r1 r2 (Ne.symm hy1) (Ne.symm hy2)]; exact h0)

/-- A closed vertex set that is not everything contradicts connectivity. -/
lemma closed_small (K : Finset V) (hK : K.card < Fintype.card V) {a : V} (ha : a ∈ K)
    (hcl : ∀ y ∈ K, ∀ z, z ∉ K → S y z = 0) : False := by
  obtain ⟨x, hx⟩ := h.exists_outside K hK
  exact h.closed (· ∈ K) ha hx (fun y z hy hz => hcl y hy z hz)

/-- **No double arrows** ([FeST, Cor 5.10]). -/
theorem no_double {u w : V} (h2 : S u w = 2) : False := by
  have huw : u ≠ w := h.ne_of_ne (by rw [h2]; decide)
  obtain ⟨anti, sign⟩ := h.double_exact h2
  obtain ⟨Φ, hΦ, hΦu⟩ := h.fib u
  have h8 := h.card8
  have mw : ∀ x, x ≠ u → Φ.mat w x = S w x := fun x hx => hΦ w x (Ne.symm huw) hx
  have F1 : ∀ x, x ≠ u → 0 ≤ Φ.mat w x := by
    intro x hx
    rw [mw x hx]
    by_cases hxw : x = w
    · subst hxw; rw [h.diag]
    · rw [anti x hx hxw]; have := sign x hxw; omega
  have hNu : ∀ x, x ≠ w → (S u x ≠ 0 ↔ Φ.mat w x ≠ 0) := by
    intro x hxw
    by_cases hxu : x = u
    · subst hxu; rw [h.diag]
      simp only [ne_eq, not_true_eq_false, false_iff, not_not]
      rw [FibSys.mat_eq_sum]; exact Finset.sum_eq_zero fun j _ => Φ.contrib_of_not_mem' (hΦu j) w
    · rw [mw x hxu, anti x hxu hxw]; simp
  have Swu : ∀ x, x ≠ u → x ≠ w → S u x = -Φ.mat w x := by
    intro x hxu hxw; rw [mw x hxu, anti x hxu hxw, neg_neg]
  -- (W0) `w` in no triangle
  by_cases hw0 : ∀ j k, w ∉ Φ.F j k
  · exact h.closed_small {u, w} (by have := Finset.card_le_two (a := u) (b := w); omega)
      (Finset.mem_insert_self _ _) (fun y hy z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy hz
        rcases hy with rfl | rfl
        · by_contra hne
          have := (hNu z hz.2).1 hne
          rw [FibSys.mat_eq_sum] at this
          exact this (Finset.sum_eq_zero fun j _ => Φ.contrib_of_not_mem (hw0 j) z)
        · rw [← mw z hz.1, FibSys.mat_eq_sum]
          exact Finset.sum_eq_zero fun j _ => Φ.contrib_of_not_mem (hw0 j) z)
  push Not at hw0
  have closed_uw : (∀ x, Φ.mat w x = 0) → False := by
    intro hz
    refine h.closed_small {u, w} (by have := Finset.card_le_two (a := u) (b := w); omega)
      (Finset.mem_insert_self _ _) (fun y hy z hz' => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy hz'
    rcases hy with rfl | rfl
    · by_contra hne; exact (hNu z hz'.2).1 hne (hz z)
    · rw [← mw z hz'.1]; exact hz z
  -- contribution of a triangle of `w` to its row
  have cw : ∀ (j : Φ.J) (k : Fin 3) (x : V), w ∈ Φ.F j k →
      Φ.contrib j w x = (if x ∈ Φ.F j (k + 1) then 1 else 0) - (if x ∈ Φ.F j (k + 2) then 1 else 0) := by
    intro j k x hk
    by_cases hx : ∃ l, x ∈ Φ.F j l
    · obtain ⟨l, hl⟩ := hx
      rw [Φ.contrib_eval hk hl]
      have e1 : x ∈ Φ.F j (k + 1) ↔ l = k + 1 := (Φ.mem_iff_of_singleton hl (k + 1)).trans eq_comm
      have e2 : x ∈ Φ.F j (k + 2) ↔ l = k + 2 := (Φ.mem_iff_of_singleton hl (k + 2)).trans eq_comm
      simp only [e1, e2]
      fin_cases k <;> fin_cases l <;> decide
    · push Not at hx
      rw [Φ.contrib_of_not_mem' hx w, if_neg (hx _), if_neg (hx _)]; rfl
  by_cases hpair : ∃ j k w2, w ∈ Φ.F j k ∧ w2 ∈ Φ.F j k ∧ w2 ≠ w
  · -- (B) `w` has a fibre-mate `w2`
    obtain ⟨j, k, w2, hwj, hw2j, hw2w⟩ := hpair
    have only_j : ∀ r, Φ.At w r → r = j := by
      rintro r ⟨l, hl⟩
      by_contra hr
      have hc := Φ.single j r k l w (Ne.symm hr) hwj hl
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hc
      rw [hy, Finset.mem_singleton] at hwj hw2j; exact hw2w (hw2j.trans hwj.symm)
    have roww : ∀ x, Φ.mat w x = Φ.contrib j w x := by
      intro x
      rw [FibSys.mat_eq_sum, Finset.sum_eq_single j]
      · intro r _ hr; exact Φ.contrib_of_not_mem (fun l hl => hr (only_j r ⟨l, hl⟩)) x
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have pre0 : ∀ x, x ∉ Φ.F j (k + 2) := by
      intro x hx
      have hxu : x ≠ u := fun e => hΦu j (k + 2) (e ▸ hx)
      have := F1 x hxu
      rw [roww, cw j k x hwj, if_pos hx] at this
      have hx1 : x ∉ Φ.F j (k + 1) := fun h1 =>
        Finset.disjoint_left.1 (Φ.disj j (k + 1) (k + 2) (by fin_cases k <;> decide)) h1 hx
      rw [if_neg hx1] at this; omega
    have rowP : ∀ x, Φ.mat w x = if x ∈ Φ.F j (k + 1) then 1 else 0 := by
      intro x; rw [roww, cw j k x hwj, if_neg (pre0 x), sub_zero]
    have hsame := Φ.same_of_pair hwj hw2j (Ne.symm hw2w)
    have hw2u : w2 ≠ u := fun e => hΦu j k (e ▸ hw2j)
    have hw2P : w2 ∉ Φ.F j (k + 1) := fun h1 =>
      Finset.disjoint_left.1 (Φ.disj j k (k + 1) (by fin_cases k <;> decide)) hw2j h1
    have rowS : ∀ x, x ≠ u → S w2 x = if x ∈ Φ.F j (k + 1) then 1 else 0 := by
      intro x hxu; rw [← hΦ w2 x hw2u hxu, ← Φ.mat_eq_of_same hsame x, rowP]
    have Sw2u : S w2 u = 0 := by
      rw [h.skew, Swu w2 hw2u hw2w, rowP, if_neg hw2P]; simp
    have SuP : ∀ x, x ≠ w → (S u x ≠ 0 ↔ x ∈ Φ.F j (k + 1)) := by
      intro x hxw; rw [hNu x hxw, rowP]; split_ifs <;> simp_all
    have hPc : (Φ.F j (k + 1)).card ≤ 2 := Φ.card_le j (k + 1)
    -- the fibre of `w` is exactly `{w, w2}`
    have fibk : ∀ y, y ∈ Φ.F j k → y = w ∨ y = w2 := by
      intro y hy
      by_contra hn; push Not at hn
      have hsub : ({w, w2, y} : Finset V) ⊆ Φ.F j k := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm hw2w, Ne.symm hn.1]),
        Finset.card_pair (Ne.symm hn.2)] at this
      have := Φ.card_le j k; omega
    rcases Nat.lt_or_ge (Φ.F j (k + 1)).card 1 with hP0 | hP1
    · exact closed_uw (fun x => by
        rw [rowP, if_neg (fun hx => by have := Finset.card_pos.2 ⟨x, hx⟩; omega)])
    rcases Nat.lt_or_ge (Φ.F j (k + 1)).card 2 with hP1' | hP2
    · -- `P = {c}`
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (by omega : (Φ.F j (k + 1)).card = 1)
      have hcP : c ∈ Φ.F j (k + 1) := by rw [hc]; exact Finset.mem_singleton_self c
      have hcu : c ≠ u := fun e => hΦu j (k + 1) (e ▸ hcP)
      have hcw : c ≠ w := fun e => Finset.disjoint_left.1 (Φ.disj j k (k + 1) (by fin_cases k <;> decide))
        hwj (e ▸ hcP)
      refine h.no_double_c1 (c := c) (z0 := w2) h2 (fun z hzw hzc => ?_) (fun z hzu hzc => ?_)
        (fun z hzc => ?_) ?_ hw2u hw2w (fun e => hw2P (e ▸ hcP)) hcu hcw ((SuP c hcw).2 hcP)
      · by_contra hne; have := (SuP z hzw).1 hne; rw [hc, Finset.mem_singleton] at this; exact hzc this
      · rw [← mw z hzu, rowP, if_neg (by rw [hc, Finset.mem_singleton]; exact hzc)]
      · by_cases hzu : z = u
        · subst hzu; exact Sw2u
        · rw [rowS z hzu, if_neg (by rw [hc, Finset.mem_singleton]; exact hzc)]
      · rw [h.skew, rowS c hcu, if_pos hcP]; decide
    · -- `P = {c₁, c₂}`: both dead ends, `{u, w, w2} ∪ P` closed
      have only_P : ∀ x ∈ Φ.F j (k + 1), ∀ r, Φ.At x r → r = j := by
        intro x hx r ⟨l, hl⟩
        by_contra hr
        have := Φ.single j r (k + 1) l x (Ne.symm hr) hx hl
        omega
      have rowc : ∀ x ∈ Φ.F j (k + 1), ∀ y, y ≠ w → y ≠ w2 → Φ.mat x y = 0 := by
        intro x hx y hyw hyw2
        rw [FibSys.mat_eq_sum, Finset.sum_eq_single j]
        · by_cases hy : ∃ l, y ∈ Φ.F j l
          · obtain ⟨l, hl⟩ := hy
            have hlk : l ≠ k := by
              rintro rfl; rcases fibk y hl with e | e; exacts [hyw e, hyw2 e]
            have hlk2 : l ≠ k + 2 := by rintro rfl; exact pre0 y hl
            rw [Φ.contrib_eval hx hl]
            revert hlk hlk2; fin_cases k <;> fin_cases l <;> decide
          · push Not at hy; exact Φ.contrib_of_not_mem' hy x
        · intro r _ hr; exact Φ.contrib_of_not_mem (fun l hl => hr (only_P x hx r ⟨l, hl⟩)) y
        · intro hj; exact absurd (Finset.mem_univ j) hj
      refine h.closed_small (insert u (insert w (insert w2 (Φ.F j (k + 1))))) ?_ (Finset.mem_insert_self _ _) ?_
      · have := Finset.card_insert_le u (insert w (insert w2 (Φ.F j (k + 1))))
        have := Finset.card_insert_le w (insert w2 (Φ.F j (k + 1)))
        have := Finset.card_insert_le w2 (Φ.F j (k + 1))
        omega
      · intro y hy z hz
        simp only [Finset.mem_insert, not_or] at hy hz
        obtain ⟨hzu, hzw, hzw2, hzP⟩ := hz
        rcases hy with rfl | rfl | rfl | hyP
        · by_contra hne; exact hzP ((SuP z hzw).1 hne)
        · rw [← mw z hzu, rowP, if_neg hzP]
        · rw [rowS z hzu, if_neg hzP]
        · have hyu : y ≠ u := fun e => hΦu j (k + 1) (e ▸ hyP)
          rw [← hΦ y z hyu hzu]; exact rowc y hyP z hzw hzw2
  · push Not at hpair
    have hsing : ∀ j k, w ∈ Φ.F j k → Φ.F j k = {w} := by
      intro j k hk
      exact Finset.eq_singleton_iff_unique_mem.2 ⟨hk, fun y hy => hpair j k y hk hy⟩
    by_cases hpre : ∀ j k, w ∈ Φ.F j k → Φ.F j (k + 2) = ∅
    · -- (A) re-insert `u`
      let arc : Bool := decide (∀ j j' : Φ.J, ∀ k k' : Fin 3, w ∈ Φ.F j k → w ∈ Φ.F j' k' → j = j')
      have harc : arc = true → ∀ j j' k k', w ∈ Φ.F j k → w ∈ Φ.F j' k' → j = j' := by
        intro ha; exact of_decide_eq_true ha
      set Γ := Φ.insBefore u w arc hΦu huw hpre hsing harc with hΓ
      obtain ⟨j0, k0, hj0⟩ := hw0
      have hcount : (∑ j : Φ.J, if Φ.At w j then (1 : ℤ) else 0) + (if arc then 1 else 0) = 2 := by
        have hsum : (∑ j : Φ.J, if Φ.At w j then (1 : ℤ) else 0) =
            ((Finset.univ.filter (fun j : Φ.J => Φ.At w j)).card : ℤ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hle : (Finset.univ.filter (fun j : Φ.J => Φ.At w j)).card ≤ 2 := by
          convert Φ.card_tri_le w
        have hj0m : j0 ∈ Finset.univ.filter (fun j : Φ.J => Φ.At w j) := by simp; exact ⟨k0, hj0⟩
        rw [hsum]
        by_cases ha : arc = true
        · rw [if_pos ha]
          have : (Finset.univ.filter (fun j : Φ.J => Φ.At w j)) = {j0} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨l, hl⟩; exact harc ha r j0 l k0 hl hj0
            · rintro rfl; exact ⟨k0, hj0⟩
          rw [this]; simp
        · rw [if_neg ha]
          have hna : ¬ ∀ j j' : Φ.J, ∀ k k' : Fin 3, w ∈ Φ.F j k → w ∈ Φ.F j' k' → j = j' := by
            intro hall; exact ha (decide_eq_true hall)
          push Not at hna
          obtain ⟨j1, j2, k1, k2, h1, h2', h12⟩ := hna
          have : 2 ≤ (Finset.univ.filter (fun j : Φ.J => Φ.At w j)).card := by
            refine Finset.one_lt_card.2 ⟨j1, ?_, j2, ?_, h12⟩ <;> simp
            exacts [⟨k1, h1⟩, ⟨k2, h2'⟩]
          have : (Finset.univ.filter (fun j : Φ.J => Φ.At w j)).card = 2 := by omega
          rw [this]; norm_num
      have hmat : Γ.mat = S := by
        funext x y
        by_cases hxu : x = u
        · subst hxu
          by_cases hyu : y = x
          · subst hyu; rw [h.diag]; have := Γ.mat_skew' y y; omega
          by_cases hyw : y = w
          · subst hyw; rw [Φ.insBefore_uw, hcount, h2]
          · rw [Φ.insBefore_row hyu hyw, Swu y hyu hyw]
        · by_cases hyu : y = u
          · subst hyu
            rw [Γ.mat_skew', h.skew y x]
            by_cases hxw : x = w
            · subst hxw; rw [Φ.insBefore_uw, hcount, h2]
            · rw [Φ.insBefore_row hxu hxw, Swu x hxu hxw]
          · rw [Φ.insBefore_mat hxu hyu, hΦ x y hxu hyu]
      exact h.nondec (hmat ▸ Γ.decomposable)
    · -- (C) a crossing partner `z` of `w`
      push Not at hpre
      obtain ⟨j, k, hwj, hjne⟩ := hpre
      obtain ⟨z, hzj⟩ := hjne
      have hzu : z ≠ u := fun e => hΦu j (k + 2) (e ▸ hzj)
      have hz1 : z ∉ Φ.F j (k + 1) := fun h1 =>
        Finset.disjoint_left.1 (Φ.disj j (k + 1) (k + 2) (by fin_cases k <;> decide)) h1 hzj
      have hcj : Φ.contrib j w z = -1 := by rw [cw j k z hwj, if_neg hz1, if_pos hzj]; rfl
      obtain ⟨j', hj'j, hwj'⟩ : ∃ j', j' ≠ j ∧ Φ.At w j' := by
        by_contra hno; push Not at hno
        have : Φ.mat w z = Φ.contrib j w z := by
          rw [FibSys.mat_eq_sum, Finset.sum_eq_single j]
          · intro r _ hr; exact Φ.contrib_of_not_mem (fun l hl => hno r hr ⟨l, hl⟩) z
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have := F1 z hzu; omega
      have only_w : ∀ r, Φ.At w r → r = j ∨ r = j' := by
        intro r hr
        rcases Φ.at_two ⟨k, hwj⟩ hwj' hr with e | e | e
        · exact absurd e.symm hj'j
        · exact Or.inl e.symm
        · exact Or.inr e.symm
      have esum : ∀ x, Φ.mat w x = Φ.contrib j w x + Φ.contrib j' w x := fun x =>
        Φ.mat_eq_two (Ne.symm hj'j) (fun r a b l hl => by rcases only_w r ⟨l, hl⟩ with e | e; exacts [a e, b e]) x
      obtain ⟨k', hk'⟩ := hwj'
      have hcj' : Φ.contrib j' w z = 1 := by
        have := F1 z hzu; rw [esum, hcj] at this
        rw [cw j' k' z hk'] at this ⊢
        split_ifs at this ⊢ <;> omega
      have hzj' : z ∈ Φ.F j' (k' + 1) := by
        rw [cw j' k' z hk'] at hcj'; split_ifs at hcj' with e <;> first | exact e | omega
      have hwz0 : Φ.mat w z = 0 := by rw [esum, hcj, hcj']; rfl
      have hwz : w ≠ z := fun e =>
        Finset.disjoint_left.1 (Φ.disj j k (k + 2) (by fin_cases k <;> decide)) hwj (e ▸ hzj)
      have hzsing : Φ.F j (k + 2) = {z} := Φ.card_one_of_two (Ne.symm hj'j) hzj hzj' |>.trans rfl
      have hzsing' : Φ.F j' (k' + 1) = {z} := Φ.card_one_of_two hj'j hzj' hzj
      have only_z : ∀ r, Φ.At z r → r = j ∨ r = j' := by
        intro r hr
        rcases Φ.at_two ⟨k + 2, hzj⟩ ⟨k' + 1, hzj'⟩ hr with e | e | e
        · exact absurd e.symm hj'j
        · exact Or.inl e.symm
        · exact Or.inr e.symm
      have anti' : ∀ x, x ≠ w → x ≠ z → Φ.mat z x = -Φ.mat w x :=
        Φ.cross_anti hj'j ⟨k, hwj⟩ ⟨k + 2, hzj⟩ ⟨k', hk'⟩ ⟨k' + 1, hzj'⟩ hwz only_w only_z
          (fun i hi => by
            obtain ⟨h1, h2⟩ := hi
            have e := Φ.mem_unique hwj h1; subst e
            rw [hsing j _ hwj, Finset.mem_singleton] at h2; exact hwz h2.symm)
          (fun i hi => by
            obtain ⟨h1, h2⟩ := hi
            have e := Φ.mem_unique hk' h1; subst e
            rw [hsing j' _ hk', Finset.mem_singleton] at h2; exact hwz h2.symm)
      have hwu0 : Φ.mat w u = 0 := by
        rw [FibSys.mat_eq_sum]; exact Finset.sum_eq_zero fun r _ => Φ.contrib_of_not_mem' (hΦu r) w
      have outQ : ∀ x, Φ.mat w x ≠ 0 → x ∈ Φ.F j (k + 1) := by
        intro x hx
        by_contra hxQ
        have hxz : x ≠ z := fun e => hx (e ▸ hwz0)
        have hxu : x ≠ u := fun e => hx (e ▸ hwu0)
        have h1 := esum x
        rw [cw j k x hwj, cw j' k' x hk', if_neg hxQ, hzsing, hzsing'] at h1
        simp only [Finset.mem_singleton, hxz, if_false] at h1
        have := F1 x hxu
        split_ifs at h1 <;> omega
      by_cases hC0 : ∀ x, Φ.mat w x = 0
      · exact closed_uw hC0
      push Not at hC0
      obtain ⟨c, hc⟩ := hC0
      have hcQ := outQ c hc
      have hcu : c ≠ u := fun e => hc (e ▸ hwu0)
      have hcw : c ≠ w := fun e => hc (by rw [e]; have := Φ.mat_skew' w w; omega)
      have hcz : c ≠ z := fun e => hc (e ▸ hwz0)
      have Szx : ∀ x, x ≠ c → (∀ y, Φ.mat w y ≠ 0 → y = c) → S z x = 0 := by
        intro x hxc huniq
        by_cases hxu : x = u
        · subst hxu; rw [h.skew, Swu z hzu (Ne.symm hwz), hwz0]; simp
        rw [← hΦ z x hzu hxu]
        by_cases hxw : x = w
        · subst hxw; rw [Φ.mat_skew', hwz0, neg_zero]
        by_cases hxz : x = z
        · subst hxz; have := Φ.mat_skew' x x; omega
        rw [anti' x hxw hxz]
        by_contra hne
        exact hxc (huniq x (fun h0 => hne (by rw [h0, neg_zero])))
      by_cases huniq : ∀ y, Φ.mat w y ≠ 0 → y = c
      · -- (C1) one out-neighbour
        refine h.no_double_c1 (c := c) (z0 := z) h2 (fun x hxw hxc => ?_) (fun x hxu hxc => ?_)
          (fun x hxc => Szx x hxc huniq) ?_ hzu (Ne.symm hwz) (Ne.symm hcz) hcu hcw ((hNu c hcw).2 hc)
        · by_contra hne; exact hxc (huniq x ((hNu x hxw).1 hne))
        · rw [← mw x hxu]; by_contra hne; exact hxc (huniq x hne)
        · rw [h.skew, ← hΦ z c hzu hcu, anti' c hcw hcz, neg_neg]; exact hc
      · -- (C2) two out-neighbours: both dead ends
        push Not at huniq
        obtain ⟨c2, hc2, hc2c⟩ := huniq
        have hc2Q := outQ c2 hc2
        have hQ2 : (Φ.F j (k + 1)).card = 2 := by
          have hsub : ({c, c2} : Finset V) ⊆ Φ.F j (k + 1) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have := Finset.card_le_card hsub
          rw [Finset.card_pair (Ne.symm hc2c)] at this
          have := Φ.card_le j (k + 1); omega
        have only_Q : ∀ x ∈ Φ.F j (k + 1), ∀ r, Φ.At x r → r = j := by
          intro x hx r ⟨l, hl⟩
          by_contra hr
          have := Φ.single j r (k + 1) l x (Ne.symm hr) hx hl
          omega
        have Qeq : ∀ x, x ∈ Φ.F j (k + 1) → x = c ∨ x = c2 := by
          intro x hx
          by_contra hn; push Not at hn
          have hsub : ({c, c2, x} : Finset V) ⊆ Φ.F j (k + 1) := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> assumption
          have := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [Ne.symm hc2c, Ne.symm hn.1]),
            Finset.card_pair (Ne.symm hn.2)] at this
          omega
        have rowc : ∀ x ∈ Φ.F j (k + 1), ∀ y, y ≠ w → y ≠ z → Φ.mat x y = 0 := by
          intro x hx y hyw hyz
          rw [FibSys.mat_eq_sum, Finset.sum_eq_single j]
          · by_cases hy : ∃ l, y ∈ Φ.F j l
            · obtain ⟨l, hl⟩ := hy
              have hlk : l ≠ k := by
                rintro rfl; rw [hsing j l hwj, Finset.mem_singleton] at hl; exact hyw hl
              have hlk2 : l ≠ k + 2 := by
                rintro rfl; rw [hzsing, Finset.mem_singleton] at hl; exact hyz hl
              rw [Φ.contrib_eval hx hl]
              revert hlk hlk2; fin_cases k <;> fin_cases l <;> decide
            · push Not at hy; exact Φ.contrib_of_not_mem' hy x
          · intro r _ hr; exact Φ.contrib_of_not_mem (fun l hl => hr (only_Q x hx r ⟨l, hl⟩)) y
          · intro hj; exact absurd (Finset.mem_univ j) hj
        refine h.closed_small {u, w, z, c, c2} (by
          have := Finset.card_le_five (a := u) (b := w) (c := z) (d := c) (e := c2); omega)
          (Finset.mem_insert_self _ _) ?_
        intro y hy x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy hx
        obtain ⟨hxu, hxw, hxz, hxc, hxc2⟩ := hx
        have hxQ : x ∉ Φ.F j (k + 1) := fun hq => by rcases Qeq x hq with e | e; exacts [hxc e, hxc2 e]
        rcases hy with rfl | rfl | rfl | rfl | rfl
        · by_contra hne; exact hxQ (outQ x ((hNu x hxw).1 hne))
        · rw [← mw x hxu]; by_contra hne; exact hxQ (outQ x hne)
        · rw [← hΦ y x hzu hxu, anti' x hxw hxz]
          by_contra hne; exact hxQ (outQ x (fun h0 => hne (by rw [h0, neg_zero])))
        · rw [← hΦ y x hcu hxu]; exact rowc y hcQ x hxw hxz
        · rw [← hΦ y x (fun e => hc2 (e ▸ hwu0)) hxu]; exact rowc y hc2Q x hxw hxz

/-- **Simple arrows** (FeST Thm 2.6 bound + Cor 5.10): every entry is `0` or `±1`. -/
theorem simple (u w : V) : S u w = 0 ∨ S u w = 1 ∨ S u w = -1 := by
  by_cases huw : u = w
  · subst huw; left; exact h.diag u
  obtain ⟨y, hy⟩ := h.exists_outside ({u, w} : Finset V) (by
    have := Finset.card_le_two (a := u) (b := w); have := h.card8; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  obtain ⟨Φ, hΦ, -⟩ := h.fib y
  have e1 : Φ.mat u w = S u w := hΦ u w (Ne.symm hy.1) (Ne.symm hy.2)
  have e2 : Φ.mat w u = S w u := hΦ w u (Ne.symm hy.2) (Ne.symm hy.1)
  have b1 := Φ.mat_le_two u w
  have b2 := Φ.mat_le_two w u
  rw [e1] at b1; rw [e2, h.skew] at b2
  have n2 : S u w ≠ 2 := fun h2 => h.no_double h2
  have n2' : S u w ≠ -2 := fun h2 => h.no_double (u := w) (w := u) (by rw [h.skew, h2]; rfl)
  omega

end MND

end QuiverMutation.FeST

import QuiverMutation.COQ.ProperMut

/-!
# All placements allowed by [FN, Def 6.1] give the same proper mutation class

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

[FN, Def 6.1]: in a proper mutation at a proper vertex `j`, "the placement of all vertices besides
`j` remains the same, whereupon `j` moves clockwise past all the vertices in `Out(j)` without passing
any vertices in `In(j)`". Listing the vertices clockwise after `j` as `x₁, …, x_{n-1}` (`rotTo`:
the rotation with `j` first), the new cyclic orderings are `(x₁, …, x_q, j, x_{q+1}, …)`
(`fnPlace o j q`) for every `q` with `Out(j) ⊆ {x₁, …, x_q}` and `In(j) ∩ {x₁, …, x_q} = ∅`
(`FNValid`).

`FNStep` / `FNClass` is the proper mutation class with all these placements. **`pmClass_iff_fnClass`**:
it coincides with `PMClass` (one canonical placement), so the definition of `TotallyProper` etc. is
faithful to [FN].
-/

namespace QuiverMutation.COQ

open Matrix QuiverMutation

variable {n : ℕ}

/-- Clockwise distance from `j`: the key of the rotation of `o` with `j` first. -/
def rotKey (o : Equiv.Perm (Fin n)) (j v : Fin n) : ℕ :=
  if opos o j ≤ opos o v then opos o v - opos o j else opos o v + n - opos o j

lemma rotKey_injective (o : Equiv.Perm (Fin n)) (j : Fin n) : Function.Injective (rotKey o j) := by
  intro v w h
  by_contra hne
  have hp := opos_injective' o hne
  unfold rotKey at h
  have hv := opos_lt o v; have hw := opos_lt o w; have hj := opos_lt o j
  split_ifs at h <;> omega

lemma rotKey_lt (o : Equiv.Perm (Fin n)) (j v : Fin n) : rotKey o j v < n := by
  unfold rotKey; have := opos_lt o v; have := opos_lt o j; split_ifs <;> omega

lemma rotKey_self (o : Equiv.Perm (Fin n)) (j : Fin n) : rotKey o j j = 0 := by simp [rotKey]

/-- The rotation of `o` with `j` first. -/
noncomputable def rotTo (o : Equiv.Perm (Fin n)) (j : Fin n) : Equiv.Perm (Fin n) :=
  ofKey (rotKey o j) (rotKey_injective o j)

lemma rotKey_rot (o : Equiv.Perm (Fin n)) (j v : Fin n) : rotKey (rot o) j v = rotKey o j v := by
  unfold rotKey
  rw [opos_rot, opos_rot]
  have hv := opos_lt o v; have hj := opos_lt o j
  split_ifs <;> omega

lemma rotKey_rot_iter (o : Equiv.Perm (Fin n)) (j v : Fin n) (s : ℕ) :
    rotKey (rot^[s] o) j v = rotKey o j v := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', rotKey_rot, ih]

/-- The FN placement: `j` inserted after its first `q` clockwise successors. -/
def placeKey (o : Equiv.Perm (Fin n)) (j : Fin n) (q : ℕ) (v : Fin n) : ℕ :=
  if v = j then 2 * q + 1 else 2 * rotKey o j v

lemma placeKey_injective (o : Equiv.Perm (Fin n)) (j : Fin n) (q : ℕ) :
    Function.Injective (placeKey o j q) := by
  intro v w h
  unfold placeKey at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · omega
  · omega
  · exact rotKey_injective o j (by omega)

/-- **[FN, Def 6.1]** The new cyclic ordering in which `j` has moved clockwise past its first `q`
successors (as a linear order). -/
noncomputable def fnPlace (o : Equiv.Perm (Fin n)) (j : Fin n) (q : ℕ) : Equiv.Perm (Fin n) :=
  ofKey (placeKey o j q) (placeKey_injective o j q)

/-- **[FN, Def 6.1]** The placement after passing the first `q` successors is allowed: it passes all
of `Out(j)` and none of `In(j)`. -/
def FNValid (B : Mat n) (o : Equiv.Perm (Fin n)) (j : Fin n) (q : ℕ) : Prop :=
  (∀ v, 0 < B j v → rotKey o j v ≤ q) ∧ (∀ v, 0 < B v j → q < rotKey o j v)

/-- **[FN, Def 6.1, 6.7]** A proper mutation with any allowed placement, or a wiggle/rotation. -/
inductive FNStep : Mat n × Equiv.Perm (Fin n) → Mat n × Equiv.Perm (Fin n) → Prop
  | mutation (B : Mat n) (o : Equiv.Perm (Fin n)) (j : Fin n) (q : ℕ) (hj : IsProperAt B o j)
      (hq : FNValid B o j q) : FNStep (B, o) (mutate j B, fnPlace o j q)
  | wig (B : Mat n) (o o' : Equiv.Perm (Fin n)) (h : WMove B o o') : FNStep (B, o) (B, o')

/-- The proper mutation class with all placements of [FN, Def 6.1]. -/
def FNClass (p q : Mat n × Equiv.Perm (Fin n)) : Prop := Relation.ReflTransGen FNStep p q

lemma fnPlace_lt_iff (o : Equiv.Perm (Fin n)) (j : Fin n) (q : ℕ) (v w : Fin n) :
    opos (fnPlace o j q) v < opos (fnPlace o j q) w ↔ placeKey o j q v < placeKey o j q w :=
  opos_ofKey_lt_iff _ _ v w

/-- Two allowed placements are wiggle equivalent (for `μ_j B`). -/
lemma fnPlace_wEquiv {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {j : Fin n} {q q' : ℕ}
    (hq : FNValid B o j q) (hq' : FNValid B o j q') :
    WEquiv (mutate j B) (fnPlace o j q) (fnPlace o j q') := by
  refine (swaps_of_sameOr (mutate_isSkew hB) ?_).mono fun _ _ h => Or.inr h
  intro v w hvw
  rw [fnPlace_lt_iff, fnPlace_lt_iff]
  unfold placeKey
  have hne : v ≠ w := ne_of_joined (mutate_isSkew hB) hvw
  by_cases hv : v = j
  · subst hv
    have hw : w ≠ v := Ne.symm hne
    rw [if_pos rfl, if_neg hw, if_pos rfl, if_neg hw]
    have hBw : B v w ≠ 0 := by rw [mutate_apply_k_left] at hvw; exact neg_ne_zero.1 hvw
    rcases lt_or_gt_of_ne hBw with h | h
    · have h1 := hq.2 w (by rw [hB]; linarith); have h2 := hq'.2 w (by rw [hB]; linarith)
      omega
    · have h1 := hq.1 w h; have h2 := hq'.1 w h; omega
  by_cases hw : w = j
  · subst hw
    rw [if_neg hv, if_pos rfl, if_neg hv, if_pos rfl]
    have hBv : B v w ≠ 0 := by rw [mutate_apply_k_right] at hvw; exact neg_ne_zero.1 hvw
    rcases lt_or_gt_of_ne hBv with h | h
    · have h1 := hq.1 v (by rw [hB]; linarith); have h2 := hq'.1 v (by rw [hB]; linarith)
      omega
    · have h1 := hq.2 v h; have h2 := hq'.2 v h; omega
  · rw [if_neg hv, if_neg hw, if_neg hv, if_neg hw]

/-- The canonical placement: for `o` with `In(j)` before `j` before `Out(j)`, the placement after
passing everything that follows `j` in `o` is allowed, and it is a rotation of `moveLast o j`. -/
lemma canonical_place {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {j : Fin n}
    (hj : IsLinProperAt B o j) :
    FNValid B o j (n - 1 - opos o j) ∧
      WEquiv (mutate j B) (fnPlace o j (n - 1 - opos o j)) (moveLast o j) := by
  have hjn := opos_lt o j
  set q := n - 1 - opos o j with hq
  refine ⟨⟨fun v hv => ?_, fun v hv => ?_⟩, ?_⟩
  · have := hj.2 v hv; have := opos_lt o v
    unfold rotKey; split_ifs <;> omega
  · have := hj.1 v hv; have := opos_lt o v
    unfold rotKey; split_ifs <;> omega
  · -- potential `1_{C ∪ {j}}`, `C` the vertices after `j`
    refine wEquiv_of_pot (mutate_isSkew hB)
      (g := fun v => if opos o j ≤ opos o v then 1 else 0) (fun v w hvw => ?_)
    have hne : v ≠ w := ne_of_joined (mutate_isSkew hB) hvw
    have hpne := opos_injective' o hne
    have hv := opos_lt o v; have hw := opos_lt o w
    unfold eta
    simp only [moveLast_lt_iff, fnPlace_lt_iff, moveLastKey, placeKey, rotKey]
    by_cases hvj : v = j <;> by_cases hwj : w = j
    · exact absurd (hvj.trans hwj.symm) hne
    · subst hvj
      have h2 := opos_injective' o hwj
      simp only [if_true, if_neg hwj, le_refl]
      split_ifs <;> omega
    · subst hwj
      have h2 := opos_injective' o hvj
      simp only [if_true, if_neg hvj, le_refl]
      split_ifs <;> omega
    · have h1 := opos_injective' o hvj; have h2 := opos_injective' o hwj
      simp only [if_neg hvj, if_neg hwj]
      split_ifs <;> omega

lemma rotKey_eq_of_rot {o o1 : Equiv.Perm (Fin n)} {p s : ℕ} (h : o1 = rot^[s] (rot^[p] o))
    (j v : Fin n) : rotKey o1 j v = rotKey o j v := by
  rw [h, rotKey_rot_iter, rotKey_rot_iter]

lemma fnPlace_congr {o o1 : Equiv.Perm (Fin n)} {j : Fin n}
    (h : ∀ v, rotKey o1 j v = rotKey o j v) (q : ℕ) : fnPlace o1 j q = fnPlace o j q := by
  apply eq_of_opos_iff
  intro v w
  rw [fnPlace_lt_iff, fnPlace_lt_iff]
  simp only [placeKey, h]

/-- **The proper mutation class does not depend on the allowed placement** ([FN, Def 6.1]: "this
placement of `j` is defined canonically up to wiggle equivalence"): `PMClass = FNClass`. -/
theorem pmClass_iff_fnClass {p q : Mat n × Equiv.Perm (Fin n)} (hp : IsSkew p.1) :
    PMClass p q ↔ FNClass p q := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail hpq hs ih =>
      have hsk := PMClass.isSkew hp hpq
      cases hs with
      | wig B o o' hm => exact ih.tail (FNStep.wig B o o' hm)
      | mutation B o j hj =>
        obtain ⟨hv, hw⟩ := canonical_place hsk hj
        have h1 : FNClass (B, o) (mutate j B, fnPlace o j (n - 1 - opos o j)) :=
          Relation.ReflTransGen.single (FNStep.mutation B o j _ hj.isProperAt hv)
        have h2 : FNClass (mutate j B, fnPlace o j (n - 1 - opos o j)) (mutate j B, moveLast o j) :=
          hw.lift (fun o => (mutate j B, o)) (fun a b h => FNStep.wig _ a b h)
        exact (ih.trans h1).trans h2
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hpq hs ih =>
      have hsk : IsSkew b.1 := PMClass.isSkew hp ih
      cases hs with
      | wig B o o' hm => exact ih.tail (PMStep.wig B o o' hm)
      | mutation B o j q hj hq =>
        obtain ⟨s, t, ht⟩ := exists_rot_linProper hsk hj
        set o1 := rot^[t] (rot^[s] o)
        have hrk : ∀ v, rotKey o1 j v = rotKey o j v := rotKey_eq_of_rot rfl j
        have hwe : WEquiv B o o1 := (wEquiv_rot_iter B o s).trans (wEquiv_rot_iter B _ t)
        obtain ⟨hv, hw⟩ := canonical_place hsk ht
        have hv' : FNValid B o j (n - 1 - opos o1 j) := by
          refine ⟨fun v h => ?_, fun v h => ?_⟩
          · rw [← hrk]; exact hv.1 v h
          · rw [← hrk]; exact hv.2 v h
        have h1 : PMClass (B, o) (mutate j B, moveLast o1 j) :=
          (PMClass.of_wEquiv hwe).tail (PMStep.mutation B o1 j ht)
        have h2 : WEquiv (mutate j B) (moveLast o1 j) (fnPlace o j q) := by
          have e := fnPlace_congr hrk (n - 1 - opos o1 j)
          rw [e] at hw
          exact (WEquiv.symm (mutate_isSkew hsk) hw).trans (fnPlace_wEquiv hsk hv' hq)
        exact ih.trans (h1.trans (PMClass.of_wEquiv h2))

end QuiverMutation.COQ

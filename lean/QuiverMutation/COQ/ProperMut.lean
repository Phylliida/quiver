import QuiverMutation.COQ.WiggleClass

/-!
# Proper mutations: placement, well-definedness, involutivity

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

* `exists_rot_linProper` ([FN, Rem 5.8]): if `j` is proper in the COQ `(B, o)`, some rotation of `o`
  (a linear ordering compatible with the same cyclic ordering) has `In(j)` before `j` before `Out(j)`.
* `isProperAt_rot_iff`: properness of a vertex depends only on the cyclic ordering.
* `isProperAt_mutate` ([FN, Rem 6.2], first claim): after a proper mutation at `k`, `k` is proper.
* `isPot_moveLast`, **`fn_prop_6_4`** ([FN, Prop 6.4]): proper mutation is well defined on wiggle
  classes. The proof is a coboundary computation: a potential for `(o, o')` (`IsPot`) is also a
  potential for the mutated pair (it is constant on the neighbours of `j`).
* **`PMClass.symm`** ([FN, Rem 6.2], second claim): a proper mutation is undone by a proper mutation
  at the same vertex, up to wiggles; hence the proper mutation class is an equivalence class.
-/

namespace QuiverMutation.COQ

open Matrix QuiverMutation

variable {n : ℕ}

/-! ### Rotations -/

lemma opos_rot (o : Equiv.Perm (Fin n)) (v : Fin n) :
    opos (rot o) v = if opos o v = 0 then n - 1 else opos o v - 1 := by
  rcases n with _ | m
  · exact isEmptyElim v
  · rw [rot_eq_rotO, opos_rotO]
    simp only [opos, Fin.ext_iff, Fin.val_zero, Nat.add_sub_cancel]

lemma opos_rot_iter (o : Equiv.Perm (Fin n)) (v : Fin n) {p : ℕ} (hp : p ≤ n) :
    opos (rot^[p] o) v = if p ≤ opos o v then opos o v - p else opos o v + n - p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply', opos_rot, ih (by omega)]
    have := opos_lt o v
    split_ifs <;> omega

lemma cycOrd_rot_iff (o : Equiv.Perm (Fin n)) (a b c : Fin n) :
    CycOrd (rot o) a b c ↔ CycOrd o a b c := by
  have ha := opos_lt o a; have hb := opos_lt o b; have hc := opos_lt o c
  simp only [CycOrd, opos_rot]
  split_ifs <;> omega

lemma isProperAt_rot_iff (B : Mat n) (o : Equiv.Perm (Fin n)) (j : Fin n) :
    IsProperAt B (rot o) j ↔ IsProperAt B o j := by
  simp only [IsProperAt, cycOrd_rot_iff]

lemma isProperAt_rot_iter_iff (B : Mat n) (o : Equiv.Perm (Fin n)) (j : Fin n) (p : ℕ) :
    IsProperAt B (rot^[p] o) j ↔ IsProperAt B o j := by
  induction p with
  | zero => rfl
  | succ p ih => rw [Function.iterate_succ_apply', isProperAt_rot_iff, ih]

lemma ne_of_pos {B : Mat n} (hB : IsSkew B) {v w : Fin n} (h : 0 < B v w) : v ≠ w := by
  rintro rfl; have := hB v v; omega

/-- A linearly proper vertex is proper. -/
lemma IsLinProperAt.isProperAt {B : Mat n} {o : Equiv.Perm (Fin n)} {j : Fin n}
    (h : IsLinProperAt B o j) : IsProperAt B o j := fun i k hi hk =>
  Or.inl ⟨h.1 i hi, h.2 k hk⟩

/-- **[FN, Rem 5.8]** If `j` is proper in `(B, o)`, then some rotation of `o` (a linear ordering
compatible with the cyclic ordering) has all of `In(j)` before `j` and all of `Out(j)` after `j`. -/
theorem exists_rot_linProper {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {j : Fin n}
    (h : IsProperAt B o j) : ∃ p q : ℕ, IsLinProperAt B (rot^[q] (rot^[p] o)) j := by
  set p := opos o j
  set o1 := rot^[p] o with ho1
  have hp : p ≤ n := (opos_lt o j).le
  have hpos1 : ∀ v, opos o1 v = if p ≤ opos o v then opos o v - p else opos o v + n - p :=
    fun v => opos_rot_iter o v hp
  have hj1 : opos o1 j = 0 := by rw [hpos1]; simp [p]
  have h1 : IsProperAt B o1 j := (isProperAt_rot_iter_iff B o j p).2 h
  -- in `o1`, every out-neighbour precedes every in-neighbour
  have hsep : ∀ i k, 0 < B i j → 0 < B j k → opos o1 k < opos o1 i := by
    intro i k hi hk
    have := h1 i k hi hk
    simp only [CycOrd, hj1] at this
    omega
  by_cases hin : ∃ i, 0 < B i j
  · -- rotate to the first in-neighbour
    classical
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => 0 < B i j)
      (opos o1) (by obtain ⟨i, hi⟩ := hin; exact ⟨i, by simp [hi]⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hmin
    set c := opos o1 i0
    have hc : c ≤ n := (opos_lt o1 i0).le
    have hpos2 : ∀ v, opos (rot^[c] o1) v = if c ≤ opos o1 v then opos o1 v - c else
        opos o1 v + n - c := fun v => opos_rot_iter o1 v hc
    have hci : 0 < c := by
      have hne : i0 ≠ j := ne_of_pos hB hi0
      have := opos_injective' o1 hne
      rw [hj1] at this; omega
    refine ⟨p, c, fun i hi => ?_, fun k hk => ?_⟩
    · rw [hpos2, hpos2, hj1]
      have := hmin i hi; have := opos_lt o1 i
      split_ifs <;> omega
    · rw [hpos2, hpos2, hj1]
      have h1 := hsep i0 k hi0 hk; have h2 := opos_lt o1 k
      have hne : k ≠ j := (ne_of_pos hB hk).symm
      have h3 := opos_injective' o1 hne
      rw [hj1] at h3
      split_ifs <;> omega
  · push Not at hin
    refine ⟨p, 0, fun i hi => absurd hi (not_lt.2 (hin i)), fun k hk => ?_⟩
    show opos o1 j < opos o1 k
    rw [hj1]
    have hne : k ≠ j := (ne_of_pos hB hk).symm
    have h3 := opos_injective' o1 hne
    rw [hj1] at h3; omega

/-- A proper vertex in the class can be made linearly proper by wiggles and rotations. -/
lemma exists_linProper_of_properInClass {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    {j : Fin n} (h : ProperInClass B o j) : ∃ o', WEquiv B o o' ∧ IsLinProperAt B o' j := by
  obtain ⟨o1, h1, hp⟩ := h
  obtain ⟨p, q, hq⟩ := exists_rot_linProper hB hp
  exact ⟨_, (h1.trans (wEquiv_rot_iter B o1 p)).trans (wEquiv_rot_iter B _ q), hq⟩

/-! ### The wrap cochain after a proper mutation -/

lemma eta_moveLast_of_ne (B' : Mat n) (o : Equiv.Perm (Fin n)) {j v w : Fin n} (hv : v ≠ j)
    (hw : w ≠ j) : eta B' (moveLast o j) v w = eta B' o v w := by
  unfold eta; simp only [moveLast_lt_iff_of_ne o hw hv, moveLast_lt_iff_of_ne o hv hw]

lemma eta_linProper_j {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {j : Fin n}
    (hj : IsLinProperAt B o j) (w : Fin n) : eta B o j w = 0 := by
  unfold eta
  rcases lt_trichotomy (B j w) 0 with h | h | h
  · have := hj.1 w (by rw [hB]; linarith)
    simp only [h, not_lt.2 h.le, false_and, if_false, true_and]
    rw [if_neg (by omega)]; simp
  · simp [h]
  · have := hj.2 w h
    simp only [h, true_and, not_lt.2 h.le, false_and, if_false]
    rw [if_neg (by omega)]; simp

lemma eta_moveLast_j (B : Mat n) (o : Equiv.Perm (Fin n)) {j w : Fin n} (hw : w ≠ j) :
    eta (mutate j B) (moveLast o j) j w = if B j w < 0 then 1 else 0 := by
  unfold eta
  have hlt := moveLast_lt_k o hw
  rw [mutate_apply_k_left]
  simp only [neg_pos, neg_lt_zero, hlt, and_true, not_lt.2 hlt.le, and_false, if_false, sub_zero]

lemma mutate_eq_of_no_path (B : Mat n) {j v w : Fin n} (hv : v ≠ j) (hw : w ≠ j)
    (h1 : ¬ (0 < B v j ∧ 0 < B j w)) (h2 : ¬ (B v j < 0 ∧ B j w < 0)) : mutate j B v w = B v w := by
  simp only [mutate, hv, hw, or_self, if_false]
  have e1 : pos (B v j) * pos (B j w) = 0 := by
    simp only [pos]
    by_cases a : 0 < B v j
    · have : B j w ≤ 0 := by by_contra hh; exact h1 ⟨a, by omega⟩
      rw [max_eq_right this]; ring
    · rw [max_eq_right (by omega)]; ring
  have e2 : pos (-B v j) * pos (-B j w) = 0 := by
    simp only [pos]
    by_cases a : B v j < 0
    · have : 0 ≤ B j w := by by_contra hh; exact h2 ⟨a, by omega⟩
      rw [max_eq_right (by omega : -B j w ≤ 0)]; ring
    · rw [max_eq_right (by omega : -B v j ≤ 0)]; ring
  rw [e1, e2]; ring

/-- A potential for two linear orders in which `j` is linearly proper is a potential for the
mutated orders, with respect to `μ_j B`. -/
theorem isPot_moveLast {B : Mat n} (hB : IsSkew B) {o1 o2 : Equiv.Perm (Fin n)} {j : Fin n}
    {g : Fin n → ℤ} (hg : IsPot B o1 o2 g) (h1 : IsLinProperAt B o1 j)
    (h2 : IsLinProperAt B o2 j) : IsPot (mutate j B) (moveLast o1 j) (moveLast o2 j) g := by
  have hB' : IsSkew (mutate j B) := mutate_isSkew hB
  -- `g` is constant on the neighbours of `j`
  have hnb : ∀ w, B j w ≠ 0 → g w = g j := by
    intro w hw
    have := hg j w hw
    rw [eta_linProper_j hB h1, eta_linProper_j hB h2] at this; omega
  have hnb' : ∀ v, B v j ≠ 0 → g v = g j := fun v hv =>
    hnb v (by rw [hB]; exact neg_ne_zero.2 hv)
  intro v w hvw
  by_cases hv : v = j
  · subst hv
    have hw : w ≠ v := by rintro rfl; have := hB' w w; omega
    have hBw : B v w ≠ 0 := by rw [mutate_apply_k_left] at hvw; exact neg_ne_zero.1 hvw
    rw [eta_moveLast_j B o1 hw, eta_moveLast_j B o2 hw, hnb w hBw]; ring
  by_cases hw : w = j
  · subst hw
    have hBv : B v w ≠ 0 := by rw [mutate_apply_k_right] at hvw; exact neg_ne_zero.1 hvw
    rw [eta_anti hB' _ w v, eta_anti hB' _ w v, eta_moveLast_j B o1 hv, eta_moveLast_j B o2 hv,
      hnb' v hBv]; ring
  rw [eta_moveLast_of_ne _ o1 hv hw, eta_moveLast_of_ne _ o2 hv hw]
  by_cases hA : 0 < B v j ∧ 0 < B j w
  · -- `v ∈ In(j)`, `w ∈ Out(j)`: `v` precedes `w` in both orders
    have a1 := h1.1 v hA.1; have a2 := h1.2 w hA.2
    have b1 := h2.1 v hA.1; have b2 := h2.2 w hA.2
    rw [hnb' v hA.1.ne', hnb w hA.2.ne']
    unfold eta
    split_ifs <;> omega
  by_cases hC : B v j < 0 ∧ B j w < 0
  · -- `v ∈ Out(j)`, `w ∈ In(j)`: `w` precedes `v` in both orders
    have hvj : 0 < B j v := by rw [hB]; linarith
    have hwj : 0 < B w j := by rw [hB]; linarith
    have a1 := h1.1 w hwj; have a2 := h1.2 v hvj
    have b1 := h2.1 w hwj; have b2 := h2.2 v hvj
    rw [hnb' v hC.1.ne, hnb w hC.2.ne]
    unfold eta
    split_ifs <;> omega
  · have he := mutate_eq_of_no_path B hv hw hA hC
    have hvw' : B v w ≠ 0 := by rwa [he] at hvw
    have := hg v w hvw'
    unfold eta at this ⊢
    rw [he]; exact this

/-- **[FN, Prop 6.4]** Proper mutation is well defined on wiggle classes: if `(B, o)` and `(B, o')`
are wiggle equivalent and `j` is proper in both (with linear representatives in which `In(j)`
precedes `j` and `Out(j)` follows `j`, [FN, Rem 5.8]), then the proper mutations `μ_j(B, o)` and
`μ_j(B, o')` are wiggle equivalent. -/
theorem fn_prop_6_4 {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} (h : WEquiv B o o')
    {j : Fin n} (h1 : IsLinProperAt B o j) (h2 : IsLinProperAt B o' j) :
    WEquiv (mutate j B) (moveLast o j) (moveLast o' j) := by
  obtain ⟨g, hg⟩ := h.exists_pot hB
  exact wEquiv_of_pot (mutate_isSkew hB) (isPot_moveLast hB hg h1 h2)

/-! ### Involutivity -/

/-- **[FN, Rem 6.2]** After a proper mutation at `k`, the vertex `k` is again proper. -/
theorem isProperAt_mutate {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k : Fin n}
    (hk : IsLinProperAt B o k) : IsProperAt (mutate k B) (moveLast o k) k := by
  intro i l hi hl
  rw [mutate_apply_k_right] at hi
  rw [mutate_apply_k_left] at hl
  have hik : 0 < B k i := by rw [hB]; linarith
  have hlk : 0 < B l k := by rw [hB]; linarith
  have hine : i ≠ k := (ne_of_pos hB hik).symm
  have hlne : l ≠ k := ne_of_pos hB hlk
  have a := hk.1 l hlk; have b := hk.2 i hik
  have c := moveLast_lt_k o hine; have d := moveLast_lt_k o hlne
  have e := (moveLast_lt_iff_of_ne o hlne hine).2 (by omega)
  right; right; exact ⟨e, c⟩

lemma eta_mutate_moveLast_k_B {B : Mat n} {o : Equiv.Perm (Fin n)} {k w : Fin n} (hw : w ≠ k) :
    eta B (moveLast o k) k w = if 0 < B k w then 1 else 0 := by
  unfold eta
  have hlt := moveLast_lt_k o hw
  simp only [hlt, and_true, not_lt.2 hlt.le, and_false, if_false, sub_zero]

/-- In an order where `k` is linearly proper for `μ_k B`, the out-neighbours of `k` in `B` precede
`k` and the in-neighbours follow it. -/
lemma eta_of_linProper_mutate {B : Mat n} (hB : IsSkew B) {r : Equiv.Perm (Fin n)} {k w : Fin n}
    (hr : IsLinProperAt (mutate k B) r k) (hw : B k w ≠ 0) :
    eta B r k w = if 0 < B k w then 1 else -1 := by
  unfold eta
  rcases lt_or_gt_of_ne hw with h | h
  · have := hr.2 w (by rw [mutate_apply_k_left]; linarith)
    split_ifs <;> omega
  · have := hr.1 w (by rw [mutate_apply_k_right, hB]; linarith)
    split_ifs <;> omega

/-- **[FN, Rem 6.2]** A proper mutation at `k` followed by a proper mutation at `k` returns to the
original COQ up to wiggles: every step of the proper mutation class can be reversed inside the
class. -/
theorem PMStep.reverse {p q : Mat n × Equiv.Perm (Fin n)} (hp : IsSkew p.1) (h : PMStep p q) :
    PMClass q p := by
  cases h with
  | wig B o o' hm =>
    have hB : IsSkew B := hp
    have hsymm := WEquiv.symm hB (Relation.ReflTransGen.single hm)
    exact hsymm.lift (fun o => (B, o)) (fun a b h => PMStep.wig B a b h)
  | mutation B o k hk =>
    have hB : IsSkew B := hp
    have hB' : IsSkew (mutate k B) := mutate_isSkew hB
    set o' := moveLast o k with ho'
    -- `k` is proper in `(μ_k B, o')`; a rotation `r` of `o'` is a linear representative
    obtain ⟨p, q, hrk⟩ := exists_rot_linProper hB' (isProperAt_mutate hB hk)
    set r := rot^[q] (rot^[p] o') with hr
    have hrB' : WEquiv (mutate k B) o' r :=
      (wEquiv_rot_iter _ o' p).trans (wEquiv_rot_iter _ _ q)
    have hrB : WEquiv B o' r := (wEquiv_rot_iter _ o' p).trans (wEquiv_rot_iter _ _ q)
    have hstep1 : PMClass (mutate k B, o') (mutate k B, r) :=
      hrB'.lift (fun o => (mutate k B, o)) (fun a b h => PMStep.wig _ a b h)
    have hstep2 : PMStep (mutate k B, r) (mutate k (mutate k B), moveLast r k) :=
      PMStep.mutation _ r k hrk
    rw [mutate_mutate] at hstep2
    -- `moveLast r k` is wiggle equivalent to `o`, with potential `h + [· = k]`
    obtain ⟨h, hh⟩ := hrB.exists_pot hB
    have hpot : IsPot B (moveLast r k) o (-(h + fun v => if v = k then 1 else 0)) := by
      apply IsPot.symm
      intro v w hvw
      have hne : v ≠ w := by rintro rfl; have := hB v v; omega
      by_cases hv : v = k
      · subst hv
        have hw : w ≠ v := Ne.symm hne
        have e1 := hh v w hvw
        rw [eta_of_linProper_mutate hB hrk hvw, ho', eta_mutate_moveLast_k_B hw] at e1
        rw [eta_mutate_moveLast_k_B hw, eta_linProper_j hB hk]
        simp only [Pi.add_apply, if_true, if_neg hw]
        split_ifs at e1 ⊢ <;> omega
      by_cases hw : w = k
      · subst hw
        have hvw' : B w v ≠ 0 := by rw [hB]; exact neg_ne_zero.2 hvw
        have e1 := hh w v hvw'
        rw [eta_of_linProper_mutate hB hrk hvw', ho', eta_mutate_moveLast_k_B hv] at e1
        rw [eta_anti hB _ w v, eta_anti hB o w v, eta_mutate_moveLast_k_B hv,
          eta_linProper_j hB hk]
        simp only [Pi.add_apply, if_true, if_neg hv]
        split_ifs at e1 ⊢ <;> omega
      · have e1 := hh v w hvw
        rw [ho', eta_moveLast_of_ne _ o hv hw] at e1
        rw [eta_moveLast_of_ne _ r hv hw]
        simp only [Pi.add_apply, if_neg hv, if_neg hw]
        omega
    have hwe : WEquiv B (moveLast r k) o := wEquiv_of_pot hB hpot
    have hstep3 : PMClass (B, moveLast r k) (B, o) :=
      hwe.lift (fun o => (B, o)) (fun a b h => PMStep.wig _ a b h)
    exact (hstep1.tail hstep2).trans hstep3

lemma pmStep_isSkew {p q : Mat n × Equiv.Perm (Fin n)} (hp : IsSkew p.1) (h : PMStep p q) :
    IsSkew q.1 := by
  cases h with
  | mutation B o k hk => exact mutate_isSkew hp
  | wig B o o' hm => exact hp

lemma PMClass.isSkew {p q : Mat n × Equiv.Perm (Fin n)} (hp : IsSkew p.1) (h : PMClass p q) :
    IsSkew q.1 := by
  induction h with
  | refl => exact hp
  | tail _ hs ih => exact pmStep_isSkew ih hs

/-- **[FN, Rem 6.2]** The proper mutation class is symmetric (hence an equivalence relation). -/
theorem PMClass.symm {p q : Mat n × Equiv.Perm (Fin n)} (hp : IsSkew p.1) (h : PMClass p q) :
    PMClass q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hpq hs ih => exact (hs.reverse (PMClass.isSkew hp hpq)).trans ih

lemma PMClass.trans {p q r : Mat n × Equiv.Perm (Fin n)} (h1 : PMClass p q) (h2 : PMClass q r) :
    PMClass p r := Relation.ReflTransGen.trans h1 h2

lemma PMClass.of_wEquiv {B : Mat n} {o o' : Equiv.Perm (Fin n)} (h : WEquiv B o o') :
    PMClass (B, o) (B, o') := h.lift (fun o => (B, o)) (fun a b h => PMStep.wig _ a b h)

end QuiverMutation.COQ

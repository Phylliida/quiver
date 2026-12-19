import QuiverMutation.Paper.TimeD.Defs

/-!
# The costed crossing computes Definition 5.1

`crossC_val`: on the kept state of a basis `st` (heights `ht w st`, contacts `con U st`), the costed crossing
returns exactly the crossing of `Paper/Descent/Defs.lean` (Definition 5.1), with its heights and contacts:
`(crossC mb (liftT U w st) p q).val = (crossing U w st p q).map (liftT U w)`.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.LinAlg (bits addC subC)
open QuiverMutation.DyadicDescent (bitLen)

variable {n : ℕ}

/-! ### Values of the costed operations -/

@[simp] lemma val_mulT (mb : ℕ → ℕ → ℕ) (a b : ℤ) : (mulT mb a b).val = a * b := rfl
@[simp] lemma val_divT (mb : ℕ → ℕ → ℕ) (a b : ℤ) : (divT mb a b).val = a / b := rfl
@[simp] lemma val_ltT (a b : ℤ) : (ltT a b).val = decide (a < b) := rfl
@[simp] lemma val_eqT (a b : ℤ) : (eqT a b).val = decide (a = b) := rfl
@[simp] lemma val_combT (mb : ℕ → ℕ → ℕ) (α β x y : ℤ) : (combT mb α β x y).val = α * x - β * y := rfl
@[simp] lemma val_famC (f : Fin n → Fin n → Costed ℤ) : (famC f).val = fun i j => (f i j).val := rfl
@[simp] lemma val_vecT (f : Fin n → Costed ℤ) : (vecT f).val = fun i => (f i).val := rfl

@[simp] lemma val_rowUpdC (mb : ℕ → ℕ → ℕ) (upd : Upd n) (M : Fin n → Fin n → ℤ) :
    (rowUpdC mb upd M).val = rowUpd upd M := by
  funext i j; simp only [rowUpdC, val_famC, rowUpd]; cases upd i <;> rfl

@[simp] lemma val_colUpdC (mb : ℕ → ℕ → ℕ) (upd : Upd n) (M : Fin n → Fin n → ℤ) :
    (colUpdC mb upd M).val = colUpd upd M := by
  funext i j; simp only [colUpdC, val_famC, colUpd]; cases upd j <;> rfl

@[simp] lemma val_vecUpdC (mb : ℕ → ℕ → ℕ) (upd : Upd n) (x : Fin n → ℤ) :
    (vecUpdC mb upd x).val = vecUpd upd x := by
  funext i; simp only [vecUpdC, val_vecT, vecUpd]; cases upd i <;> rfl

/-! ### Updates and bilinearity -/

lemma pair_comb_left (U : Mat n) (α β : ℤ) (x y z : Vec n) :
    pair U (α • x - β • y) z = α * pair U x z - β * pair U y z := by
  unfold pair
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]

lemma pair_comb_right (U : Mat n) (α β : ℤ) (x y z : Vec n) :
    pair U z (α • x - β • y) = α * pair U z x - β * pair U z y := by
  unfold pair
  rw [mulVec_sub, mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]

/-- The rows of the updated family, as vectors. -/
lemma rowUpd_apply_vec (upd : Upd n) (x : Fin n → Vec n) (i : Fin n) :
    rowUpd upd x i = match upd i with
      | none => x i
      | some (α, β, p, q) => α • x p - β • x q := by
  funext j
  rcases h : upd i with _ | ⟨α, β, p, q⟩
  · simp only [rowUpd, h]
  · simp only [rowUpd, h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Heights of the updated family. -/
lemma ht_rowUpd (w : Vec n) (upd : Upd n) (x : Fin n → Vec n) (i : Fin n) :
    w ⬝ᵥ rowUpd upd x i = vecUpd upd (fun ℓ => w ⬝ᵥ x ℓ) i := by
  rw [rowUpd_apply_vec]
  rcases h : upd i with _ | ⟨α, β, p, q⟩
  · simp only [vecUpd, h]
  · simp only [vecUpd, h]
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

/-- Contacts of the updated family: the row update, then the column update. -/
lemma pair_rowUpd (U : Mat n) (upd : Upd n) (x : Fin n → Vec n) :
    (fun i j => pair U (rowUpd upd x i) (rowUpd upd x j)) =
      colUpd upd (rowUpd upd fun i j => pair U (x i) (x j)) := by
  have hrow : ∀ i j, rowUpd upd (fun i j => pair U (x i) (x j)) i j = pair U (rowUpd upd x i) (x j) := by
    intro i j
    rw [rowUpd_apply_vec upd x i]
    rcases h : upd i with _ | ⟨α, β, p, q⟩
    · simp only [rowUpd, h]
    · simp only [rowUpd, h]; rw [pair_comb_left]
  funext i j
  rw [rowUpd_apply_vec upd x j]
  rcases h : upd j with _ | ⟨α, β, p, q⟩
  · simp only [colUpd, h]; rw [hrow]
  · simp only [colUpd, h]; rw [hrow, hrow, pair_comb_right]

/-! ### The crossing -/

section Cross

variable (U : Mat n) (w : Vec n) (st : DState n)

/-- The update of the crossing of `u`, `v` (heights `a < b`, contact `c`, after the test (5.1)). -/
def updOf (a b c : ℤ) (u v : Fin n) : Upd n :=
  if IsDiv a b c then divUpd u v (a / (b - a)) (a / (b - a) + 1) (a / (b - a) + 2)
  else reflUpd u v c (decide (a * c < b))

lemma crossVecs_eq {u v : Fin n} (huv : u ≠ v) :
    crossVecs U w st u v = rowUpd (updOf (st.ht w u) (st.ht w v) (st.con U u v) u v) st.v := by
  funext i
  rw [rowUpd_apply_vec]
  unfold crossVecs updOf
  by_cases hd : IsDiv (st.ht w u) (st.ht w v) (st.con U u v)
  · simp only [if_pos hd, divUpd]
    by_cases hiv : i = v
    · subst hiv; simp only [Function.update_self, if_true]
    · by_cases hiu : i = u
      · subst hiu; simp only [Function.update_of_ne hiv, Function.update_self, if_neg hiv, if_true]
      · simp only [Function.update_of_ne hiv, Function.update_of_ne hiu, if_neg hiv, if_neg hiu]
  · simp only [if_neg hd, reflUpd]
    by_cases hiv : i = v
    · subst hiv
      simp only [Function.update_self, if_true, eta]
      by_cases he : st.con U u i * st.ht w u < st.ht w i
      · have he' : st.ht w u * st.con U u i < st.ht w i := by rwa [mul_comm]
        simp only [if_pos he, decide_eq_true he', if_true, one_smul]
      · have he' : ¬ st.ht w u * st.con U u i < st.ht w i := by rwa [mul_comm]
        simp only [if_neg he, decide_eq_false he', Bool.false_eq_true, if_false]
        funext j; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    · simp only [Function.update_of_ne hiv, if_neg hiv]

/-- The candidate state of a crossing, lifted: its heights and contacts are the updates of the old ones. -/
lemma liftT_crossCand {p q : Fin n} (hpq : p ≠ q) :
    liftT U w (crossCand U w st p q) =
      let upd := updOf (st.ht w (crossU w st p q)) (st.ht w (crossV w st p q))
        (st.con U (crossU w st p q) (crossV w st p q)) (crossU w st p q) (crossV w st p q)
      ⟨⟨(st.swapSlots p q).slot, rowUpd upd st.v⟩, vecUpd upd (st.ht w),
        colUpd upd (rowUpd upd (st.con U))⟩ := by
  have hv := crossVecs_eq U w st (crossU_ne_crossV w st hpq)
  simp only [liftT, crossCand, hv]
  congr 1
  · funext i; exact ht_rowUpd w _ st.v i
  · exact pair_rowUpd U _ st.v

@[simp] lemma val_gapC (mb : ℕ → ℕ → ℕ) (a b c : ℤ) : (gapC mb a b c).val = decide (gapOK a b c) := by
  unfold gapC gapOK
  have e : b * (a * c) = c * a * b := by ring
  simp only [Costed.val_bind, val_ltT, val_mulT, LinAlg.val_addC, Costed.val_pure, e, sq, Bool.decide_and]

lemma isDiv_iff' (a b c : ℤ) : IsDiv a b c ↔ (c = 2 ∧ b < a + a) := by
  unfold IsDiv; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

@[simp] lemma val_updC (mb : ℕ → ℕ → ℕ) (a b c : ℤ) (u v : Fin n) :
    (updC mb a b c u v).val = updOf a b c u v := by
  unfold updC updOf
  simp only [isDiv_iff']
  by_cases h1 : c = 2 <;> by_cases h2 : b < a + a <;>
    simp [h1, h2, Costed.val_bind, val_eqT, LinAlg.val_addC, val_ltT, LinAlg.val_subC, val_divT]

/-- The crossing with `u`, `v` given. -/
lemma crossUVC_val (mb : ℕ → ℕ → ℕ) {p q : Fin n} (hpq : p ≠ q) :
    (crossUVC mb (liftT U w st) p q (crossU w st p q) (crossV w st p q)).val =
      (crossing U w st p q).map (liftT U w) := by
  have hL := liftT_crossCand U w st hpq
  simp only [liftT] at hL
  set upd := updOf (st.ht w (crossU w st p q)) (st.ht w (crossV w st p q))
    (st.con U (crossU w st p q) (crossV w st p q)) (crossU w st p q) (crossV w st p q) with hupd
  have hH : (crossCand U w st p q).ht w = vecUpd upd (st.ht w) := congrArg TSt.h hL
  simp only [crossUVC, liftT, Costed.val_bind, val_gapC]
  unfold crossing
  by_cases hg : gapOK (st.ht w (crossU w st p q)) (st.ht w (crossV w st p q))
      (st.con U (crossU w st p q) (crossV w st p q))
  · simp only [hg, decide_true, if_true, Costed.val_bind, val_updC, val_vecUpdC, val_ltT, ← hupd]
    rw [hH]
    by_cases hp : 0 < vecUpd upd (st.ht w) (crossU w st p q) ∧ 0 < vecUpd upd (st.ht w) (crossV w st p q)
    · rw [if_pos hp, Option.map_some]
      simp only [liftT]
      rw [hL]
      simp only [decide_eq_true hp.1, decide_eq_true hp.2, Bool.and_self, if_true, Costed.val_bind,
        val_rowUpdC, val_colUpdC, Costed.val_pure, arrMat_matArr, arrVec_vecArr]
    · rw [if_neg hp]
      have : (decide (0 < vecUpd upd (st.ht w) (crossU w st p q)) &&
          decide (0 < vecUpd upd (st.ht w) (crossV w st p q))) = false := by
        simpa [Bool.decide_and] using hp
      simp [this]
  · simp [hg]

/-- **The costed crossing computes Definition 5.1**, with the heights and contacts of the new basis. -/
theorem crossC_val (mb : ℕ → ℕ → ℕ) {p q : Fin n} (hpq : p ≠ q) :
    (crossC mb (liftT U w st) p q).val = (crossing U w st p q).map (liftT U w) := by
  rw [← crossUVC_val U w st mb hpq]
  by_cases hs : st.ht w q < st.ht w p
  · have hu : crossU w st p q = q := by simp [crossU, hs]
    have hv : crossV w st p q = p := by simp [crossV, hs]
    simp [crossC, liftT, hs, hu, hv]
  · have hu : crossU w st p q = p := by simp [crossU, hs]
    have hv : crossV w st p q = q := by simp [crossV, hs]
    simp [crossC, liftT, hs, hu, hv]

end Cross

end QuiverMutation.Paper

import QuiverMutation.Paper.TimeD.CostOps
import QuiverMutation.Paper.TimeD.Move

/-!
# The cost of one crossing and of one move

`Sized T H K`: the heights of the kept state `T` lie in `(0, H]` and its vector entries and contacts have at most
`K` bits. With `Z = size H` (the bit length of the heights), `M = mb (Z + 2) (K + Z + 3)` (the largest multiplication
of a move: a coefficient or a height of at most `Z + 1` bits by an entry or a contact) and `L = K + Z + 3`:

* `cost_crossUVC_le`: a crossing costs at most `9M + 40L + n (12M + 20L + 6)`: the test (5.1), the update, the two
  new heights, and two vectors and two rows and two columns of contacts (`n` entries each, two multiplications
  each);
* `cost_moveC_le`: a move costs at most `moveBill mb cap n Z K`.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.LinAlg (bits addC subC)
open QuiverMutation.DyadicDescent (bitLen)

variable {n : ℕ}

/-- The kept state has heights in `(0, H]` and vector entries and contacts of at most `K` bits. -/
structure Sized (T : TSt n) (H K : ℕ) : Prop where
  hpos : ∀ ℓ, 0 < T.h ℓ
  hle : ∀ ℓ, T.h ℓ ≤ H
  vb : ∀ ℓ i, bits (T.st.v ℓ i) ≤ K
  cb : ∀ ℓ ℓ', bits (T.C ℓ ℓ') ≤ K

lemma Sized.hb {T : TSt n} {H K : ℕ} (hS : Sized T H K) (ℓ : Fin n) : bits (T.h ℓ) ≤ Nat.size H :=
  bits_le_of_abs (by rw [abs_of_pos (hS.hpos ℓ)]; exact hS.hle ℓ)

lemma Sized.one_le {T : TSt n} {H K : ℕ} (hS : Sized T H K) (ℓ : Fin n) : 1 ≤ H := by
  have := hS.hpos ℓ; have := hS.hle ℓ; omega

/-- The bill of a crossing. -/
def crossBill (mb : ℕ → ℕ → ℕ) (n Z K : ℕ) : ℕ :=
  9 * mb (Z + 2) (K + Z + 3) + 40 * (K + Z + 3) + n * (12 * mb (Z + 2) (K + Z + 3) + 20 * (K + Z + 3) + 6)

lemma crossUVC_val_some {mb : ℕ → ℕ → ℕ} {T T' : TSt n} {p q u v : Fin n}
    (h : (crossUVC mb T p q u v).val = some T') :
    gapOK (T.h u) (T.h v) (T.C u v) ∧
      T'.st.v = rowUpd (updOf (T.h u) (T.h v) (T.C u v) u v) T.st.v ∧
      T'.h = vecUpd (updOf (T.h u) (T.h v) (T.C u v) u v) T.h ∧
      T'.C = colUpd (updOf (T.h u) (T.h v) (T.C u v) u v) (rowUpd (updOf (T.h u) (T.h v) (T.C u v) u v) T.C) := by
  simp only [crossUVC, Costed.val_bind, val_gapC] at h
  by_cases hg : gapOK (T.h u) (T.h v) (T.C u v)
  · simp only [hg, decide_true, if_true, Costed.val_bind, val_updC, val_vecUpdC, val_ltT] at h
    split_ifs at h
    simp only [Costed.val_bind, val_rowUpdC, val_colUpdC, Costed.val_pure, Option.some.injEq] at h
    subst h
    simp [arrMat_matArr, arrVec_vecArr, hg]
  · simp [hg] at h

/-- **The cost of a crossing.** -/
lemma cost_crossUVC_le {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {T : TSt n} {H K : ℕ} (hS : Sized T H K)
    {p q u v : Fin n} (hc : 0 < T.C u v) :
    (crossUVC mb T p q u v).cost ≤ crossBill mb n (Nat.size H) K := by
  have hH := hS.one_le u
  have hA := size_add_two_le hH
  have hau := hS.hb u
  have hbv := hS.hb v
  have hcK := hS.cb u v
  have hgap := cost_gapC_le hmb (c := T.C u v) hau hbv hcK
  simp only [crossUVC, Costed.cost_bind, val_gapC]
  by_cases hg : gapOK (T.h u) (T.h v) (T.C u v)
  swap
  · simp only [hg, decide_false, Bool.false_eq_true, if_false, Costed.cost_pure]
    unfold crossBill; nlinarith [Nat.zero_le (mb (Nat.size H + 2) (K + Nat.size H + 3))]
  simp only [hg, decide_true, if_true, Costed.cost_bind, val_updC, val_vecUpdC, cost_ltT, val_ltT]
  have hupd := cost_updC_le hmb (hS.hpos u) hg.1 hau hbv hcK u v
  have hok := updOf_ok hg (hS.hpos u) hc (hS.hle v) u v
  set upd := updOf (T.h u) (T.h v) (T.C u v) u v
  have hvec := cost_vecUpdC_le hmb hok (x := T.h) (X := Nat.size H) hS.hb
  have hh'u := bits_vecUpd_le hok (x := T.h) (X := Nat.size H) hS.hb u
  have hh'v := bits_vecUpd_le hok (x := T.h) (X := Nat.size H) hS.hb v
  have hrv := cost_rowUpdC_le hmb hok (M := T.st.v) hS.vb
  have hrc := cost_rowUpdC_le hmb hok (M := T.C) hS.cb
  have hcc := cost_colUpdC_le hmb hok (M := rowUpd upd T.C) (bits_rowUpd_le hok hS.cb)
  have m1 := hmb (Nat.size (H + 2) + 1) (Nat.size H + 2) (Nat.size H + 1) (K + Nat.size H + 3) (by omega) (by omega)
  have m2 := hmb (Nat.size (H + 2) + 1) (Nat.size H + 2) (K + 1) (K + Nat.size H + 3) (by omega) (by omega)
  have m3 := hmb (Nat.size (H + 2) + 1) (Nat.size H + 2) (Nat.size (H + 2) + K + 1 + 1) (K + Nat.size H + 3) (by omega) (by omega)
  have e1 : n * (2 * mb (Nat.size (H + 2) + 1) (K + 1) + 2 * (Nat.size (H + 2) + K) + 1) ≤
      n * (2 * mb (Nat.size H + 2) (K + Nat.size H + 3) + 2 * (K + Nat.size H + 3) + 1) := Nat.mul_le_mul_left _ (by omega)
  have e2 : n * (2 * mb (Nat.size (H + 2) + 1) (Nat.size (H + 2) + K + 1 + 1) +
      2 * (Nat.size (H + 2) + (Nat.size (H + 2) + K + 1)) + 1) ≤
      n * (2 * mb (Nat.size H + 2) (K + Nat.size H + 3) + 4 * (K + Nat.size H + 3) + 1) := Nat.mul_le_mul_left _ (by omega)
  have e3 : n * (12 * mb (Nat.size H + 2) (K + Nat.size H + 3) + 20 * (K + Nat.size H + 3) + 6) =
      2 * (n * (2 * mb (Nat.size H + 2) (K + Nat.size H + 3) + 2 * (K + Nat.size H + 3) + 1)) * 2 +
      2 * (n * (2 * mb (Nat.size H + 2) (K + Nat.size H + 3) + 4 * (K + Nat.size H + 3) + 1)) + n * (4 * (K + Nat.size H + 3)) := by ring
  have e4 : 0 ≤ n * (4 * (K + Nat.size H + 3)) := Nat.zero_le _
  unfold crossBill
  split_ifs
  · simp only [Costed.cost_bind, Costed.cost_pure, val_rowUpdC]
    rw [e3]
    simp only [bits_zero] at *
    omega
  · simp only [Costed.cost_pure, bits_zero]
    rw [e3]
    omega

/-- Bounds for the state produced by a crossing. -/
lemma crossUVC_some_sized {mb : ℕ → ℕ → ℕ} {T T' : TSt n} {H K : ℕ} (hS : Sized T H K)
    {p q u v : Fin n} (hc : 0 < T.C u v) (h : (crossUVC mb T p q u v).val = some T') :
    (∀ ℓ, bits (T'.h ℓ) ≤ 2 * Nat.size H + 2) ∧ (∀ ℓ i, bits (T'.st.v ℓ i) ≤ K + Nat.size H + 2) ∧
      ∀ ℓ ℓ', bits (T'.C ℓ ℓ') ≤ K + 2 * Nat.size H + 4 := by
  obtain ⟨hg, hv, hh, hC⟩ := crossUVC_val_some h
  have hH := hS.one_le u
  have hA := size_add_two_le hH
  have hok := updOf_ok hg (hS.hpos u) hc (hS.hle v) u v
  refine ⟨fun ℓ => ?_, fun ℓ i => ?_, fun ℓ ℓ' => ?_⟩
  · rw [hh]; have := bits_vecUpd_le hok hS.hb ℓ; omega
  · rw [hv]; have := bits_rowUpd_le hok hS.vb ℓ i; omega
  · rw [hC]; have := bits_colUpd_le hok (bits_rowUpd_le hok hS.cb) ℓ ℓ'; omega

/-- The cost of a crossing, with the choice of `u` and `v`; bounds for the new state. -/
lemma cost_crossC_le {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) {T : TSt n} {H K : ℕ} (hS : Sized T H K)
    {p q : Fin n} (hpq : 0 < T.C p q) (hqp : 0 < T.C q p) :
    (crossC mb T p q).cost ≤ 2 * Nat.size H + 1 + crossBill mb n (Nat.size H) K ∧
      ∀ T', (crossC mb T p q).val = some T' →
        (∀ ℓ, bits (T'.h ℓ) ≤ 2 * Nat.size H + 2) ∧ (∀ ℓ i, bits (T'.st.v ℓ i) ≤ K + Nat.size H + 2) ∧
          ∀ ℓ ℓ', bits (T'.C ℓ ℓ') ≤ K + 2 * Nat.size H + 4 := by
  have h1 := hS.hb p
  have h2 := hS.hb q
  simp only [crossC, Costed.cost_bind, Costed.val_bind, cost_ltT, val_ltT]
  split_ifs
  · exact ⟨by have := cost_crossUVC_le hmb hS (p := p) (q := q) hqp; omega,
      fun T' h => crossUVC_some_sized hS hqp h⟩
  · exact ⟨by have := cost_crossUVC_le hmb hS (p := p) (q := q) hpq; omega,
      fun T' h => crossUVC_some_sized hS hpq h⟩

/-- The bill of the cap test after a crossing. -/
def capBill (cap : Option ℕ) (n Z K : ℕ) : ℕ :=
  match cap with
  | none => 0
  | some K₀ => n * (6 * (K + 2 * Z + 4) + 6 * (Nat.size K₀ + 1))

/-- **The bill of one move**: slot bookkeeping, the sign of the contact, the crossing, the cap test and the
bit-loss test. -/
def moveBill (mb : ℕ → ℕ → ℕ) (cap : Option ℕ) (n Z K : ℕ) : ℕ :=
  4 * (Nat.size n + 1) + 2 * (K + 1) + (2 * Z + 1) + crossBill mb n Z K + capBill cap n Z K + n * (6 * Z + 6)

lemma cost_capChkC_le (cap : Option ℕ) {T : TSt n} {Z K : ℕ} (hv : ∀ ℓ i, bits (T.st.v ℓ i) ≤ K + Z + 2)
    (hC : ∀ ℓ ℓ', bits (T.C ℓ ℓ') ≤ K + 2 * Z + 4) (p q : Fin n) :
    (capChkC cap T p q).cost ≤ capBill cap n Z K := by
  cases cap with
  | none => simp [capChkC, capBill]
  | some K₀ =>
    simp only [capChkC, capBill]
    calc ∑ i, (bits (T.st.v p i) + bits (T.st.v q i) + bits (T.C p i) + bits (T.C q i) + bits (T.C i p) +
          bits (T.C i q) + 6 * (Nat.size K₀ + 1)) ≤
          ∑ _i : Fin n, (6 * (K + 2 * Z + 4) + 6 * (Nat.size K₀ + 1)) := by
          apply Finset.sum_le_sum; intro i _
          have := hv p i; have := hv q i; have := hC p i; have := hC q i; have := hC i p; have := hC i q
          omega
      _ = _ := by simp

lemma cost_lossC_le {h h' : Fin n → ℤ} {Z : ℕ} (hh : ∀ ℓ, bits (h ℓ) ≤ Z) (hh' : ∀ ℓ, bits (h' ℓ) ≤ 2 * Z + 2) :
    (lossC h h').cost ≤ n * (6 * Z + 6) := by
  simp only [lossC]
  calc ∑ ℓ, 2 * (bits (h ℓ) + bits (h' ℓ) + 1) ≤ ∑ _ℓ : Fin n, (6 * Z + 6) := by
        apply Finset.sum_le_sum; intro ℓ _; have := hh ℓ; have := hh' ℓ; omega
    _ = _ := by simp

/-- **The cost of one move** from the kept state of a basis `st`. -/
theorem cost_moveC_le {U : Mat n} {w : Vec n} {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) (cap : Option ℕ)
    (t g : Fin n) {st : DState n} {H K : ℕ} (hS : Sized (liftT U w st) H K) :
    (moveC mb cap t g (liftT U w st)).cost ≤ moveBill mb cap n (Nat.size H) K := by
  unfold moveC moveBill
  simp only [Costed.cost_bind, cost_tick, Costed.val_bind]
  split_ifs with hg
  · simp only [Costed.cost_pure]; omega
  set z := (liftT U w st).st.slot (nbSlot ((liftT U w st).st.pos t) g)
  have hcK := hS.cb t z
  simp only [cost_ltT, val_ltT, bits_zero, Costed.cost_bind, Costed.val_bind]
  split_ifs with hneg
  · simp only [Costed.cost_pure]; omega
  simp only [cost_eqT, val_eqT, bits_zero, Costed.cost_bind, Costed.val_bind]
  split_ifs with h0
  · simp only [Costed.cost_pure]; omega
  have hc : 0 < (liftT U w st).C t z := by
    simp only [decide_eq_true_eq] at hneg h0; omega
  have hc' : 0 < (liftT U w st).C z t := by
    have : (liftT U w st).C z t = (liftT U w st).C t z := pair_comm U _ _
    rw [this]; exact hc
  obtain ⟨hcr, hout⟩ := cost_crossC_le hmb hS hc hc'
  simp only [Costed.cost_bind]
  rcases hr : (crossC mb (liftT U w st) t z).val with _ | T'
  · simp only [Costed.cost_pure]; omega
  obtain ⟨hh', hv', hC'⟩ := hout T' hr
  have hcap := cost_capChkC_le cap hv' hC' t z
  have hloss := cost_lossC_le (h := (liftT U w st).h) hS.hb hh'
  simp only [Costed.cost_bind, Costed.val_bind]
  split_ifs
  · simp only [Costed.cost_bind]
    split_ifs <;> simp only [Costed.cost_pure] <;> omega
  · simp only [Costed.cost_pure]; omega

end QuiverMutation.Paper

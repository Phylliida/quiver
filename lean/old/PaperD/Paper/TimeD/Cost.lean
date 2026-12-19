import QuiverMutation.Paper.TimeD.CostMove
import QuiverMutation.Paper.TimeD.Val

/-!
# The cost of the run: the general lemma

`descentG_cost_le`: if every state reached by Algorithm 5.2 (and passing the cap, if any) has vector entries and
contacts of at most `K` bits, then the costed run costs at most

  `initBill + (Ω + 1) · (stepBill n Z K + n · moveBill mb cap n Z K)`,

with `Z = bl(h̄)` (`h̄ = max |w_ℓ|`), `s = bl(ū)`: the set-up of the contacts, then at most `Ω + 1` rounds of
step 2, each with a sweep of at most `n` calls of a move (Theorem 5.8: at most `Ω` sweeps of at most `n - 1`
moves). The heights are at most `h̄` on every input (Theorem 5.8), so they and the coefficients of the crossings
have `O(Z)` bits; only the bit length `K` of vector entries and contacts depends on the run.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.LinAlg (bits addC subC)
open QuiverMutation.DyadicDescent (bitLen)

variable {n : ℕ} {U : Mat n} {w : Vec n}

/-- The bill of a round outside the sweep: step 2, and the comparison of the heights of the chosen pair. -/
def stepBill (n Z K : ℕ) : ℕ := 3 * (n * (n * (K + 2 * Z + 2 * Nat.size n + 3))) + n * (4 * Z + 2)

/-- The bill of the cap test of the initial state. -/
def capInitBill (cap : Option ℕ) (n s : ℕ) : ℕ :=
  match cap with
  | none => 0
  | some K₀ => n * (n * (s + 3 + 2 * (Nat.size K₀ + 1)))

/-- The bill of step 1: the signs and absolute values of the entries of `w`, the `n²` initial contacts
`sgn(w_i) sgn(w_j)(U_ij + U_ji)` (`s` bounds the bit lengths of the entries of `U`), and the cap test. -/
def initBill (mb : ℕ → ℕ → ℕ) (cap : Option ℕ) (n Z s : ℕ) : ℕ :=
  2 * n * (Z + 1) + n * (n * (2 * s + 1 + mb 2 2 + mb 2 (s + 2))) + capInitBill cap n s

/-- The bound of the general lemma. -/
def runBill (mb : ℕ → ℕ → ℕ) (cap : Option ℕ) (n Ω Z s K : ℕ) : ℕ :=
  initBill mb cap n Z s + (Ω + 1) * (stepBill n Z K + n * moveBill mb cap n Z K)

/-- The size hypothesis of the general lemma: every reached state that passes the cap has vector entries and
contacts of at most `K` bits. -/
def BitsBound (U : Mat n) (w : Vec n) (cap : Option ℕ) (K : ℕ) : Prop :=
  ∀ c st, Reach U w c → c.state = some st → CapInv U cap st →
    (∀ ℓ i, bits (st.v ℓ i) ≤ K) ∧ ∀ ℓ ℓ', bits (st.con U ℓ ℓ') ≤ K

lemma sized_of_reach (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {cap : Option ℕ} {K : ℕ}
    (hK : BitsBound U w cap K) {c : Cfg n} {st : DState n} (hc : Reach U w c) (hst : c.state = some st)
    (hcap : CapInv U cap st) : Sized (liftT U w st) (hbar w) K := by
  obtain ⟨s, m, k, hr⟩ := reach_runC hc
  obtain ⟨hle, -⟩ := entry_inv hU hw hr hst
  obtain ⟨hpos, -⟩ := reach_inv hU hw hc hst
  obtain ⟨hv, hC⟩ := hK c st hc hst hcap
  exact ⟨hpos, hle, hv, hC⟩

/-! ### Step 2 -/

lemma cost_chooseC_le {st : DState n} {H K : ℕ} (hS : Sized (liftT U w st) H K) :
    (chooseC (liftT U w st)).cost ≤ 3 * (n * (n * (K + 2 * Nat.size H + 2 * Nat.size n + 3))) := by
  simp only [chooseC, Costed.cost_bind, cost_tick, Costed.cost_pure, Nat.add_zero, chooseBill]
  apply Nat.mul_le_mul_left
  calc ∑ x, ∑ y, (bits ((liftT U w st).C x y) + bits ((liftT U w st).h x) + bits ((liftT U w st).h y) +
        2 * Nat.size n + 3) ≤ ∑ _x : Fin n, ∑ _y : Fin n, (K + 2 * Nat.size H + 2 * Nat.size n + 3) := by
        apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro y _
        have := hS.cb x y; have := hS.hb x; have := hS.hb y; omega
    _ = _ := by simp

/-! ### Sweeps and rounds -/

theorem cost_sweepC_le (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb)
    (cap : Option ℕ) {K : ℕ} (hK : BitsBound U w cap K) (t g : Fin n) :
    ∀ f st s m k, RunC U w (.sweep st t g) s m k → CapInv U cap st →
      (sweepC mb cap t g f (liftT U w st)).cost ≤ f * moveBill mb cap n (Nat.size (hbar w)) K := by
  intro f
  induction f with
  | zero => intro st s m k _ _; simp [sweepC]
  | succ f ih =>
    intro st s m k hr hcap
    have hS := sized_of_reach hU hw hK (runC_reach hr) rfl hcap
    have hmove := cost_moveC_le (U := U) (w := w) hmb cap t g hS
    have hrel := moveC_rel (U := U) (w := w) mb cap t g st
    simp only [sweepC, Costed.cost_bind]
    generalize hx : (moveC mb cap t g (liftT U w st)).val = x at hrel
    generalize hy : moveRes U w t g st = y at hrel
    rw [Nat.succ_mul]
    cases hrel with
    | next st' hprop =>
      have hr' := hr.move (Step.moveNext _ _ _ _ hy)
      have := ih st' s (m + 1) (k + 1) hr' fun K' hK' => hprop K' hK' (hcap K' hK')
      dsimp only
      omega
    | arrive => simp only [Costed.cost_pure]; omega
    | fail => simp only [Costed.cost_pure]; omega
    | stop st' _ => simp only [Costed.cost_pure]; omega
    | abandonNext => simp only [Costed.cost_pure]; omega
    | abandonStop => simp only [Costed.cost_pure]; omega

theorem cost_loopC_le (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb)
    (cap : Option ℕ) {K : ℕ} (hK : BitsBound U w cap K) :
    ∀ f st s m k, RunC U w (.choose st) s m k → CapInv U cap st →
      (loopC mb cap f (liftT U w st)).cost ≤
        f * (stepBill n (Nat.size (hbar w)) K + n * moveBill mb cap n (Nat.size (hbar w)) K) := by
  intro f
  induction f with
  | zero => intro st s m k _ _; simp [loopC]
  | succ f ih =>
    intro st s m k hr hcap
    have hS := sized_of_reach hU hw hK (runC_reach hr) rfl hcap
    have hcost := cost_chooseC_le hS
    simp only [loopC, Costed.cost_bind, chooseC_val]
    rw [Nat.succ_mul]
    unfold stepBill
    rcases hp : pickPair st (st.ht w) (st.con U) with _ | ⟨x, y⟩
    · simp only [Costed.cost_pure]
      have : 0 ≤ f * (3 * (n * (n * (K + 2 * Nat.size (hbar w) + 2 * Nat.size n + 3))) +
          n * (4 * Nat.size (hbar w) + 2) + n * moveBill mb cap n (Nat.size (hbar w)) K) := Nat.zero_le _
      omega
    have hchs := pickPair_chosen st hp
    have hn : 1 ≤ n := by have := x.isLt; omega
    have hx := hS.hb x
    have hy := hS.hb y
    have hcmp : 4 * Nat.size (hbar w) + 2 ≤ n * (4 * Nat.size (hbar w) + 2) := Nat.le_mul_of_pos_left _ hn
    simp only [liftT, cost_eqT, val_eqT, Costed.cost_bind, Costed.val_bind]
    simp only [liftT] at hx hy hcost
    by_cases he : st.ht w x = st.ht w y
    · simp only [he, decide_true, if_true, Costed.cost_pure]
      have : 0 ≤ f * (3 * (n * (n * (K + 2 * Nat.size (hbar w) + 2 * Nat.size n + 3))) +
          n * (4 * Nat.size (hbar w) + 2) + n * moveBill mb cap n (Nat.size (hbar w)) K) := Nat.zero_le _
      omega
    simp only [he, decide_false, Bool.false_eq_true, if_false, Costed.cost_bind, cost_ltT, Costed.val_bind,
      val_ltT]
    have hr1 := hr.start (Step.start st x y hchs he)
    have key : ∀ t₀ g₀ : Fin n, trav w st x y = t₀ → goalL w st x y = g₀ →
        (sweepC mb cap t₀ (st.pos g₀) n ⟨st, st.ht w, st.con U⟩).cost ≤
          n * moveBill mb cap n (Nat.size (hbar w)) K ∧
        ∀ T', (sweepC mb cap t₀ (st.pos g₀) n ⟨st, st.ht w, st.con U⟩).val = some T' →
          (loopC mb cap f T').cost ≤ f * (3 * (n * (n * (K + 2 * Nat.size (hbar w) + 2 * Nat.size n + 3))) +
            n * (4 * Nat.size (hbar w) + 2) + n * moveBill mb cap n (Nat.size (hbar w)) K) := by
      intro t₀ g₀ e3 e4
      rw [e3, e4] at hr1
      refine ⟨cost_sweepC_le hU hw hmb cap hK t₀ (st.pos g₀) n st (s + 1) m 0 hr1 hcap, fun T' hT' => ?_⟩
      have hsim := sweepC_sim hU hw mb cap t₀ (st.pos g₀) n st (s + 1) m 0 hr1 (by omega) hcap
      rcases hsim with ⟨st', hv, ⟨m', k', hr'⟩, hcap'⟩ | ⟨hv, -⟩
      · have hv' : (sweepC mb cap t₀ (st.pos g₀) n ⟨st, st.ht w, st.con U⟩).val = some (liftT U w st') := hv
        rw [hv', Option.some.injEq] at hT'
        subst hT'
        have := ih st' (s + 1) m' k' hr' hcap'
        unfold stepBill at this
        exact this
      · have hv' : (sweepC mb cap t₀ (st.pos g₀) n ⟨st, st.ht w, st.con U⟩).val = none := hv
        rw [hv'] at hT'; cases hT'
    have hf0 : 0 ≤ f * (3 * (n * (n * (K + 2 * Nat.size (hbar w) + 2 * Nat.size n + 3))) +
        n * (4 * Nat.size (hbar w) + 2) + n * moveBill mb cap n (Nat.size (hbar w)) K) := Nat.zero_le _
    split_ifs with hs
    · have hs' : st.ht w y < st.ht w x := by simpa using hs
      obtain ⟨h1, h2⟩ := key y x (by simp [trav, hs']) (by simp [goalL, hs'])
      rcases hv : (sweepC mb cap y (st.pos x) n ⟨st, st.ht w, st.con U⟩).val with _ | T'
      · dsimp only; simp only [Costed.cost_pure]; omega
      · have := h2 T' hv; dsimp only; omega
    · have hs' : ¬ st.ht w y < st.ht w x := by simpa using hs
      obtain ⟨h1, h2⟩ := key x y (by simp [trav, hs']) (by simp [goalL, hs'])
      rcases hv : (sweepC mb cap x (st.pos y) n ⟨st, st.ht w, st.con U⟩).val with _ | T'
      · dsimp only; simp only [Costed.cost_pure]; omega
      · have := h2 T' hv; dsimp only; omega

/-! ### Step 1 -/

lemma bits_sign_le (a : ℤ) : bits (Int.sign a) ≤ 1 := by
  rcases Int.sign_trichotomy a with h | h | h <;> rw [h] <;> decide

lemma cost_initC_le {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) (cap : Option ℕ) (U : Mat n) (w : Vec n)
    {ub : ℕ} (hUb : ∀ i j, |U i j| ≤ ub) :
    (initC mb cap U w).cost ≤ initBill mb cap n (Nat.size (hbar w)) (Nat.size ub) := by
  set s := Nat.size ub
  have hU : ∀ i j, bits (U i j) ≤ s := fun i j => bits_le_of_abs (hUb i j)
  have hw : ∀ ℓ, bits (w ℓ) ≤ Nat.size (hbar w) := fun ℓ => bits_le_of_abs (abs_le_hbar w ℓ)
  have hg : ∀ i j, bits (U i j + U j i) ≤ s + 1 := fun i j => bits_add_le' _ _ (hU i j) (hU j i)
  have he : ∀ i j, bits (Int.sign (w i) * Int.sign (w j)) ≤ 1 := fun i j => by
    rw [← Int.sign_mul]; exact bits_sign_le _
  have m1 : mb 2 2 ≤ mb 2 (s + 2) := hmb 2 2 2 (s + 2) le_rfl (by omega)
  simp only [initC, Costed.cost_bind, cost_tick, cost_famC, val_famC, LinAlg.cost_addC, LinAlg.val_addC,
    cost_mulT, val_mulT, Costed.val_bind]
  have h1 : ∑ ℓ, 2 * (bits (w ℓ) + 1) ≤ 2 * n * (Nat.size (hbar w) + 1) := by
    calc ∑ ℓ, 2 * (bits (w ℓ) + 1) ≤ ∑ _ℓ : Fin n, 2 * (Nat.size (hbar w) + 1) :=
          Finset.sum_le_sum fun ℓ _ => by have := hw ℓ; omega
      _ = _ := by simp; ring
  have h2 : ∑ i, ∑ j, (bits (U i j) + bits (U j i) + 1 +
      (mb (bits (Int.sign (w i)) + 1) (bits (Int.sign (w j)) + 1) +
        mb (bits (Int.sign (w i) * Int.sign (w j)) + 1) (bits (U i j + U j i) + 1))) ≤
      n * (n * (2 * s + 1 + mb 2 2 + mb 2 (s + 2))) := by
    calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * s + 1 + mb 2 2 + mb 2 (s + 2)) := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
          have := hU i j; have := hU j i
          have := hmb (bits (Int.sign (w i)) + 1) 2 (bits (Int.sign (w j)) + 1) 2
            (by have := bits_sign_le (w i); omega) (by have := bits_sign_le (w j); omega)
          have := hmb (bits (Int.sign (w i) * Int.sign (w j)) + 1) 2 (bits (U i j + U j i) + 1) (s + 2)
            (by have := he i j; omega) (by have := hg i j; omega)
          omega
      _ = _ := by simp
  have h3 : ∀ T : TSt n, (∀ ℓ i, bits (T.st.v ℓ i) ≤ 1) → (∀ ℓ ℓ', bits (T.C ℓ ℓ') ≤ s + 2) →
      (capAllC cap T).cost ≤ capInitBill cap n s := by
    intro T hv hC
    cases cap with
    | none => simp [capAllC, capInitBill]
    | some K₀ =>
      simp only [capAllC, capInitBill]
      calc ∑ ℓ, ∑ i, (bits (T.st.v ℓ i) + bits (T.C ℓ i) + 2 * (Nat.size K₀ + 1)) ≤
            ∑ _ℓ : Fin n, ∑ _i : Fin n, (s + 3 + 2 * (Nat.size K₀ + 1)) := by
            apply Finset.sum_le_sum; intro ℓ _; apply Finset.sum_le_sum; intro i _
            have := hv ℓ i; have := hC ℓ i; omega
        _ = _ := by simp
  have hv0 : ∀ ℓ i, bits ((initState w).v ℓ i) ≤ 1 := fun ℓ i =>
    (bits_mono (a := (initState w).v ℓ i) (b := 1) (by rw [abs_one]; exact entry_init w ℓ i)).trans le_rfl
  have hC0 : ∀ ℓ ℓ', bits ((arrMat (matArr fun i j => Int.sign (w i) * Int.sign (w j) * (U i j + U j i)) :
      Mat n) ℓ ℓ') ≤ s + 2 := by
    intro ℓ ℓ'
    rw [arrMat_matArr]
    exact (bits_mul_le _ _).trans (by have := he ℓ ℓ'; have := hg ℓ ℓ'; omega)
  have h3' := h3 ⟨initState w, fun ℓ => |w ℓ|, arrMat (matArr fun i j =>
    Int.sign (w i) * Int.sign (w j) * (U i j + U j i))⟩ hv0 hC0
  unfold initBill
  split_ifs <;> simp only [Costed.cost_pure] <;> omega

/-! ### The general lemma -/

/-- **The general cost lemma.** If every state reached by Algorithm 5.2 (passing the cap, if any) has vector
entries and contacts of at most `K` bits, the costed run costs at most
`initBill + (Ω + 1)(stepBill n Z K + n · moveBill mb cap n Z K)`, for every monotone multiplication bill `mb`. -/
theorem descentG_cost_le (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb)
    (cap : Option ℕ) {K : ℕ} (hK : BitsBound U w cap K) {ub : ℕ} (hUb : ∀ i j, |U i j| ≤ ub) :
    (descentG mb cap U w).cost ≤ runBill mb cap n (Omega w) (Nat.size (hbar w)) (Nat.size ub) K := by
  have hinit := cost_initC_le hmb cap U w hUb
  simp only [descentG, Costed.cost_bind, initC_val_T]
  unfold runBill
  split_ifs with hc
  · have hcap : CapInv U cap (initState w) := by
      intro K' hK'; subst hK'; exact within_init_of_capAll hc
    have := cost_loopC_le hU hw hmb cap hK (Omega w + 1) (initState w) 0 0 0 RunC.init hcap
    dsimp only
    omega
  · simp only [Costed.cost_pure]; omega

end QuiverMutation.Paper

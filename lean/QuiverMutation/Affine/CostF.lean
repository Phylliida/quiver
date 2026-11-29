import QuiverMutation.Affine.MacroF
import QuiverMutation.Affine.Cost
import QuiverMutation.Affine.CorrectF

/-!
# The cost of the fueled affine macro on every input

Unit-cost model; oracle calls on vectors with entries `≤ V` cost `≤ Co` (`hO`), whatever the oracle answers.
For an input `Γ` with entries `≤ E` and `|A_ij| ≤ a`, every state the macro tests is the input with the
`y`-vector replaced by `Γ y − Σ F_σ Γ σ`, `Σ |F_σ| ≤ 2^X` (`WB`), so its entries are `≤ E (2^X + 1)`, and every
queried vector has entries `≤ Vq n a E X`.

* `WB.fire`, `WB.stateOf`: the invariant along firings and computed end states within the budget;
* the parameter bounds of the fast path (`U ≤ (2^X + 3) b(δ)`, `bisectLen`, word lengths, `|cv| ≤ cvB`);
* **`cost_affMacroF_le`**: `(affMacroF A O S y X Γ P).cost ≤ CF n a E X Co`.
-/

namespace QuiverMutation

namespace Affine

open Matrix Accel UGFinite

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- All entries of `v` are at most `V` in absolute value. -/
def SmallV (V : ℕ) (v : Vec n) : Prop := ∀ i, |v i| ≤ (V : ℤ)

lemma bil_abs_le' {A : Mat n} {a : ℕ} (hA : ∀ i j, |A i j| ≤ (a : ℤ)) {E : ℕ} {x y : Vec n}
    (hx : SmallV E x) (hy : SmallV E y) : |bil A x y| ≤ ((n * n * a * E * E : ℕ) : ℤ) := by
  unfold bil
  simp only [dotProduct, mulVec]
  have hrow : ∀ i, |∑ j, A i j * y j| ≤ (n * a * E : ℤ) := fun i => by
    calc |∑ j, A i j * y j| ≤ ∑ j, |A i j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (a * E : ℤ) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul (hA i j) (hy j) (abs_nonneg _) (by positivity)
      _ = n * a * E := by simp [Finset.sum_const, Finset.card_univ]; ring
  calc |∑ i, x i * ∑ j, A i j * y j| ≤ ∑ i, |x i * ∑ j, A i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (E * (n * a * E) : ℤ) := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul (hx i) (hrow i) (abs_nonneg _) (by positivity)
    _ = ((n * n * a * E * E : ℕ) : ℤ) := by simp [Finset.sum_const, Finset.card_univ]; ring

variable (A : Mat n) {φ : Fin n → ℝ} (O : Oracle φ) (S : Finset (Fin n)) (y : Fin n) {Co V a : ℕ}
  (hO : ∀ v : Vec n, SmallV V v → (O.lin v).cost ≤ Co) (hA : ∀ i j, |A i j| ≤ (a : ℤ))

/-- The bound on queried vectors from states with entries `≤ W`. -/
def Vw (n a W : ℕ) : ℕ := n * n * a * W * W * W + W

include hO hA

lemma cost_tposC_small {W : ℕ} {Γ : Fin n → Vec n} (hW : ∀ i, SmallV W (Γ i)) (hV : Vw n a W ≤ V) :
    (tposC O A S y Γ).cost ≤ cTp n Co := by
  unfold tposC cTp
  simp only [Costed.cost_bind, cost_tick]
  split_ifs
  · simp
  · have hlen : ((List.finRange n).filter fun σ => decide (σ ∈ S ∧ 0 < posR A Γ y σ)).length ≤ n :=
      (List.length_filter_le _ _).trans (by simp)
    have := anyC_cost_le ((List.finRange n).filter fun σ => decide (σ ∈ S ∧ 0 < posR A Γ y σ))
      (fun σ => do
        let s ← O.lin (posR A Γ y σ • Γ σ - Γ y)
        tick (2 * n)
        pure (decide (s ≠ SignType.neg))) (c := Co + 2 * n) (fun σ => by
      simp only [Costed.cost_bind, Costed.cost_pure, cost_tick]
      have hq : SmallV V (posR A Γ y σ • Γ σ - Γ y) := by
        intro j
        have hb := bil_abs_le' hA (hW y) (hW σ)
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : |posR A Γ y σ * Γ σ j| ≤ ((n * n * a * W * W : ℕ) : ℤ) * W := by
          rw [abs_mul]; exact mul_le_mul hb (hW σ j) (abs_nonneg _) (by positivity)
        have h2 := hW y j
        have h3 : ((n * n * a * W * W : ℕ) : ℤ) * W + W ≤ (V : ℤ) := by
          have : (Vw n a W : ℤ) ≤ V := by exact_mod_cast hV
          unfold Vw at this; push_cast at this ⊢; linarith
        calc |posR A Γ y σ * Γ σ j - Γ y j| ≤ |posR A Γ y σ * Γ σ j| + |Γ y j| := abs_sub _ _
          _ ≤ _ := by linarith
      have := hO _ hq; omega)
    have h2 := Nat.mul_le_mul_right (Co + 2 * n) hlen
    omega

lemma cost_flagC_small {W : ℕ} {Γ : Fin n → Vec n} (hW : ∀ i, SmallV W (Γ i)) (hV : Vw n a W ≤ V) :
    (flagC A O S y Γ).cost ≤ cFl n Co := by
  unfold flagC cFl
  simp only [Costed.cost_bind, Costed.cost_pure]
  have h1 := cost_tposC_small A O S y hO hA hW hV
  have h2 := hO (Γ y) (fun j => (hW y j).trans (by
    have : W ≤ Vw n a W := Nat.le_add_left _ _
    exact_mod_cast this.trans hV))
  omega

omit hO hA

/-! ### The budget invariant -/

/-- Within the budget: the vectors other than `y` are those of the input, and the `y`-vector has entries
`≤ E (1 + (2^X − bud))`. -/
def WB (Γin : Fin n → Vec n) (E X : ℕ) (Γ : Fin n → Vec n) (bud : ℕ) : Prop :=
  (∀ i, i ≠ y → Γ i = Γin i) ∧ bud ≤ 2 ^ X ∧ ∀ j, |Γ y j| ≤ ((E * (1 + (2 ^ X - bud)) : ℕ) : ℤ)

variable {Γin : Fin n → Vec n} {E X : ℕ} (hin : ∀ i, SmallV E (Γin i))
include hin

lemma WB.small {Γ : Fin n → Vec n} {bud : ℕ} (h : WB y Γin E X Γ bud) :
    ∀ i, SmallV (E * (2 ^ X + 1)) (Γ i) := by
  intro i j
  by_cases hi : i = y
  · subst hi
    refine (h.2.2 j).trans ?_
    have : E * (1 + (2 ^ X - bud)) ≤ E * (2 ^ X + 1) :=
      Nat.mul_le_mul_left _ (by have := Nat.sub_le (2 ^ X) bud; omega)
    exact_mod_cast this
  · rw [h.1 i hi]
    refine (hin i j).trans ?_
    have : E ≤ E * (2 ^ X + 1) := Nat.le_mul_of_pos_right _ (by positivity)
    exact_mod_cast this

lemma WB.init : WB y Γin E X Γin (2 ^ X) :=
  ⟨fun _ _ => rfl, le_rfl, fun j => by simpa using hin y j⟩

lemma WB.fire {Γ : Fin n → Vec n} {bud : ℕ} (h : WB y Γin E X Γ bud) {σ : Fin n} (hσ : σ ≠ y)
    (hpos : 0 < posR A Γ y σ) (hp : (posR A Γ y σ).toNat ≤ bud) :
    WB y Γin E X (fireAt A Γ y σ) (bud - (posR A Γ y σ).toNat) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi => by rw [fireAt_ne A hi]; exact h1 i hi, by omega, fun j => ?_⟩
  rw [fireAt_self]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hσE := hin σ j
  rw [← h1 σ hσ] at hσE
  set k := (posR A Γ y σ).toNat with hk
  have hkz : (k : ℤ) = posR A Γ y σ := Int.toNat_of_nonneg hpos.le
  have hnat : E * (1 + (2 ^ X - bud)) + k * E = E * (1 + (2 ^ X - (bud - k))) := by
    have e : 2 ^ X - (bud - k) = (2 ^ X - bud) + k := by omega
    rw [e]; ring
  have hcast : ((E * (1 + (2 ^ X - bud)) : ℕ) : ℤ) + (k : ℤ) * E = ((E * (1 + (2 ^ X - (bud - k))) : ℕ) : ℤ) := by
    rw [← hnat]; push_cast; ring
  calc |Γ y j - posR A Γ y σ * Γ σ j| ≤ |Γ y j| + |posR A Γ y σ * Γ σ j| := abs_sub _ _
    _ ≤ ((E * (1 + (2 ^ X - bud)) : ℕ) : ℤ) + (k : ℤ) * E := by
        refine add_le_add (h3 j) ?_
        rw [abs_mul, ← hkz, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hσE (by positivity)
    _ = _ := hcast

lemma WB.endState {Γ : Fin n → Vec n} {bud : ℕ} (h : WB y Γin E X Γ bud) {cs : List (Fin n)}
    (hcs : ∀ a, cs.get a ≠ y) {X' : EMat (Fin cs.length)} (hf : firedSum X' (posV A Γ y cs) ≤ bud) :
    WB y Γin E X (stateOf A Γ y cs X') (bud - firedSum X' (posV A Γ y cs)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi => by unfold stateOf; rw [Function.update_of_ne hi]; exact h1 i hi, by omega, fun j => ?_⟩
  unfold stateOf
  rw [Function.update_self]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  set F := actR X' (posV A Γ y cs)
  set fs := firedSum X' (posV A Γ y cs)
  have hsum : |∑ a, F a * Γ (cs.get a) j| ≤ (fs : ℤ) * E := by
    calc |∑ a, F a * Γ (cs.get a) j| ≤ ∑ a, |F a * Γ (cs.get a) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, |F a| * E := Finset.sum_le_sum fun a _ => by
          rw [abs_mul, h1 _ (hcs a)]
          exact mul_le_mul_of_nonneg_left (hin _ j) (abs_nonneg _)
      _ = (fs : ℤ) * E := by
          rw [← Finset.sum_mul]; congr 1
          simp only [fs, firedSum, Nat.cast_sum, Int.natCast_natAbs]; rfl
  have hnat : E * (1 + (2 ^ X - bud)) + fs * E = E * (1 + (2 ^ X - (bud - fs))) := by
    have e : 2 ^ X - (bud - fs) = (2 ^ X - bud) + fs := by omega
    rw [e]; ring
  have hcast : ((E * (1 + (2 ^ X - bud)) : ℕ) : ℤ) + (fs : ℤ) * E =
      ((E * (1 + (2 ^ X - (bud - fs))) : ℕ) : ℤ) := by
    rw [← hnat]; push_cast; ring
  calc |Γ y j - ∑ a, F a * Γ (cs.get a) j| ≤ |Γ y j| + |∑ a, F a * Γ (cs.get a) j| := abs_sub _ _
    _ ≤ _ := add_le_add (h3 j) hsum
    _ = _ := hcast

omit hin

/-! ### Parameter bounds -/

lemma chooseB_le_two {m : ℕ} (p δ : Fin m → ℤ) (i : Fin m) : chooseB p δ i ≤ 2 := by
  have hc : ∀ b ∈ bCands m, b i ≤ 2 := by
    intro b hb
    simp only [bCands, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hb
    rcases hb with rfl | ⟨k, rfl⟩
    · norm_num
    · show (if i = k then (2 : ℤ) else 1) ≤ 2
      split_ifs <;> norm_num
  unfold chooseB
  rcases h : (bCands m).find? (fun b => decide (vvec p b δ ≠ 0)) with _ | b
  · simp
  · simp only [Option.getD_some]; exact hc b (List.mem_of_find?_eq_some h)

lemma classBound_mono {m m' : ℕ} (h : m ≤ m') : classBound m ≤ classBound m' := by
  unfold classBound; gcongr

lemma length_playList {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    ∀ (s : ℕ) (q : Fin m → ℤ), (playList M q s).length ≤ s := by
  intro s
  induction s with
  | zero => intro q; simp [playList]
  | succ s ih =>
    intro q
    simp only [playList]
    split
    · simp
    · rename_i a _
      simp only [List.length_cons]; have := ih (fireG M q a); omega

lemma length_stepWord {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (p c : Fin m) : (stepWord M p c).length ≤ 2 := by
  unfold stepWord; split_ifs <;> simp

lemma pathsStep_some {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (paths : Fin m → Option (List (Fin m)))
    {c : Fin m} {π : List (Fin m)} (h : pathsStep M paths c = some π) :
    paths c = some π ∨ ∃ p π', paths p = some π' ∧ M p c ≠ 0 ∧ π = stepWord M p c ++ π' := by
  unfold pathsStep at h
  split at h
  · rename_i π' hπ'
    simp only [Option.some.injEq] at h; subst h
    exact Or.inl hπ'
  · split at h
    · simp at h
    · rename_i p hp
      have hp' := List.find?_some hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
      rcases hq : paths p with _ | π'
      · rw [hq] at h; simp at h
      · rw [hq] at h
        simp only [Option.map_some, Option.some.injEq] at h
        exact Or.inr ⟨p, π', hq, hp'.2, h.symm⟩

lemma length_pathWords {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (a : Fin m) :
    ∀ k (c : Fin m) (π : List (Fin m)),
      ((pathsStep M)^[k] fun c => if c = a then some [] else none) c = some π → π.length ≤ 2 * k := by
  intro k
  induction k with
  | zero =>
    intro c π h
    simp only [Function.iterate_zero, id] at h
    by_cases hc : c = a
    · simp only [hc, if_true, Option.some.injEq] at h; subst h; simp
    · simp [hc] at h
  | succ k ih =>
    intro c π h
    rw [Function.iterate_succ_apply'] at h
    rcases pathsStep_some M _ h with h' | ⟨p, π', hp, -, rfl⟩
    · have := ih c π h'; omega
    · have h1 := ih p π' hp
      have h2 := length_stepWord M p c
      simp only [List.length_append]; omega

/-- The bound on the shear word lengths. -/
def LwB (m : ℕ) : ℕ := 4 * m + 6 * (classBound m + 1) + 8

lemma length_shearF_words {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (a0 : Fin m) {sd : ShearF m}
    (h : shearF M a0 = some sd) (c : Fin m) : (sd.words c).length ≤ LwB m := by
  unfold shearF at h
  split at h
  · simp at h
  rename_i δ wu au wu' au' hdisc
  split_ifs at h with hall
  simp only [Option.some.injEq] at h
  subst h
  simp only
  -- the discrepancy words are prefixes of the play
  have hw : wu.length ≤ classBound m + 1 ∧ wu'.length ≤ classBound m + 1 := by
    unfold discF at hdisc
    simp only at hdisc
    split at hdisc
    · simp at hdisc
    have hl := length_playList M (classBound m + 1) (fun _ => 1)
    split_ifs at hdisc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hdisc
      obtain ⟨-, rfl, -, rfl, -⟩ := hdisc
      exact ⟨(List.length_take_le' _ _).trans hl, (List.length_take_le' _ _).trans hl⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at hdisc
      obtain ⟨-, rfl, -, rfl, -⟩ := hdisc
      exact ⟨(List.length_take_le' _ _).trans hl, (List.length_take_le' _ _).trans hl⟩
  have hπ : ((pathWords M au c).getD []).length ≤ 2 * m := by
    rcases hp : pathWords M au c with _ | π
    · simp
    · simp only [Option.getD_some]; exact length_pathWords M au m c π hp
  simp only [List.length_append, List.length_reverse, reflWord, List.length_singleton]
  unfold LwB; omega

/-! ### The explicit bounds -/

/-- Entries of tested states. -/
def EsB (E X : ℕ) : ℕ := E * (2 ^ X + 1)
/-- The bound on queried vectors. -/
def Vq (n a E X : ℕ) : ℕ := Vw n a (EsB E X)
/-- Positions. -/
def pBnd (n a E X : ℕ) : ℕ := n * n * a * EsB E X * EsB E X
/-- Entries of `δ`. -/
def δBnd (n : ℕ) : ℕ := 2 * (1 + 2 * classBound n)
/-- `b(δ)`. -/
def bdBnd (n : ℕ) : ℕ := 2 * n * δBnd n
/-- The level. -/
def lBnd (n a E X : ℕ) : ℕ := n * δBnd n * pBnd n a E X
/-- The upper end. -/
def UBnd (n X : ℕ) : ℕ := (2 ^ X + 3) * bdBnd n
/-- The separation bound. -/
def HBnd (n a E X : ℕ) : ℕ :=
  (bdBnd n * (n * pBnd n a E X) + 2 * n * lBnd n a E X) * (1 + 2 * classBound n) + 1
/-- The bisection length. -/
def nbBnd (n a E X : ℕ) : ℕ := Nat.log2 ((UBnd n X + 1) * HBnd n a E X ^ 2) + 2
/-- The numerators of `v`. -/
def BvBnd (n a E X : ℕ) : ℕ := n * (bdBnd n * pBnd n a E X + 2 * lBnd n a E X)
/-- The coefficient cap. -/
def cvBnd (n a E X : ℕ) : ℕ := n.factorial * (max 2 (BvBnd n a E X)) ^ n
/-- The bit length of the rounding exponents. -/
def eBnd (n a E X : ℕ) : ℕ := Nat.log2 (UBnd n X * cvBnd n a E X + 2)
/-- The tail fuel. -/
def fuelBnd (n : ℕ) : ℕ := classBound n * (n * bdBnd n + 1) + 1
/-- One random access. -/
def RBnd (n a E X : ℕ) : ℕ :=
  n * (LwB n + 1) * 5 * n ^ 3 + n * (2 * eBnd n a E X + 3) * 5 * n ^ 3 + 5 * n ^ 3 +
    fuelBnd n * (5 * n ^ 3 + 5 * n)
/-- The capped flag of a computed state. -/
def cXBnd (n Co : ℕ) : ℕ := 2 * n * n + cFl n Co
/-- The final block. -/
def blkBnd (n Co : ℕ) : ℕ := (classBound n + 1) * (2 * n * n + 6 * n + 8 * n + 2 + cFl n Co)
/-- The fast path. -/
def fastBnd (n a E X Co : ℕ) : ℕ :=
  preCostF n n + cFl n Co + RBnd n a E X + cXBnd n Co + nbBnd n a E X * (RBnd n a E X + 4 + cXBnd n Co) +
    blkBnd n Co
/-- One component. -/
def compBnd (n a E X Co : ℕ) : ℕ :=
  ((n + 1) ^ 3 + 1) * (cTp n Co + 4 * n * n * n + 4) + fastBnd n a E X Co
/-- **The cost bound of the fueled macro.** -/
def CF (n a E X Co : ℕ) : ℕ := n * (4 * n ^ 5 + n * n + compBnd n a E X Co)

/-! ### Bounds on the computed parameters -/

lemma classBound_pos (m : ℕ) : 1 ≤ classBound m := by
  unfold classBound; have := Nat.one_le_pow 3 (m + 1) (by omega); omega

lemma bdel_le {m : ℕ} {p δ : Fin m → ℤ} {D : ℕ} (hδ : ∀ i, 0 < δ i ∧ δ i ≤ D) :
    bdel (chooseB p δ) δ ≤ (2 * m * D : ℕ) := by
  unfold bdel
  calc ∑ j, chooseB p δ j * δ j ≤ ∑ _j : Fin m, (2 * D : ℤ) := Finset.sum_le_sum fun j _ =>
        mul_le_mul (chooseB_le_two p δ j) (hδ j).2 (hδ j).1.le (by norm_num)
    _ = (2 * m * D : ℕ) := by simp [Finset.sum_const, Finset.card_univ]; ring

lemma abs_lev_le {m : ℕ} {p δ : Fin m → ℤ} {D Pb : ℕ} (hδ : ∀ i, 0 < δ i ∧ δ i ≤ D)
    (hp : ∀ i, |p i| ≤ Pb) : |lev p δ| ≤ (m * D * Pb : ℕ) := by
  unfold lev
  calc |∑ j, δ j * p j| ≤ ∑ j, |δ j * p j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, (D * Pb : ℤ) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_pos (hδ j).1]; exact mul_le_mul (hδ j).2 (hp j) (abs_nonneg _) (by positivity)
    _ = (m * D * Pb : ℕ) := by simp [Finset.sum_const, Finset.card_univ]; ring

lemma Uf_le {m : ℕ} {p b δ : Fin m → ℤ} (hbd : 0 < bdel b δ) (N : ℕ) :
    0 ≤ Uf (vvec p b δ) N ∧ Uf (vvec p b δ) N ≤ (2 + N) * bdel b δ := by
  unfold Uf
  split
  · constructor
    · norm_num
    · have : (1 : ℚ) ≤ bdel b δ := by exact_mod_cast hbd
      nlinarith
  · rename_i i0 hi0
    have hne := List.find?_some hi0
    simp only [ne_eq, decide_eq_true_eq] at hne
    have hbd' : (0 : ℚ) < bdel b δ := by exact_mod_cast hbd
    -- `|v i0| ≥ 1 / b(δ)`: the numerator is a nonzero integer
    have hnum : vvec p b δ i0 = ((bdel b δ * p i0 - lev p δ * b i0 : ℤ) : ℚ) / bdel b δ := by
      unfold vvec; field_simp; push_cast; ring
    have hz : (bdel b δ * p i0 - lev p δ * b i0 : ℤ) ≠ 0 := by
      intro hz; apply hne; rw [hnum, hz]; simp
    have h1 : (1 : ℚ) ≤ |((bdel b δ * p i0 - lev p δ * b i0 : ℤ) : ℚ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
    have hv : 1 / (bdel b δ : ℚ) ≤ |vvec p b δ i0| := by
      rw [hnum, abs_div, abs_of_pos hbd']
      exact div_le_div_of_nonneg_right h1 hbd'.le
    have hvpos : 0 < |vvec p b δ i0| := lt_of_lt_of_le (by positivity) hv
    refine ⟨div_nonneg (by positivity) hvpos.le, ?_⟩
    rw [div_le_iff₀ hvpos]
    calc (2 + (N : ℚ)) = (2 + N) * bdel b δ * (1 / bdel b δ) := by field_simp
      _ ≤ (2 + N) * bdel b δ * |vvec p b δ i0| := by
          apply mul_le_mul_of_nonneg_left hv; positivity

lemma raCostF_le {m : ℕ} (hm : m ≤ n) {T : Fin m → List (Fin m)} (hT : ∀ c, (T c).length ≤ LwB n)
    {cv : Fin (m - 1) → ℚ} {Cb : ℚ} (hcv : ∀ i, |cv i| ≤ Cb) {fuel : ℕ} (hfuel : fuel ≤ fuelBnd n)
    {t U' : ℚ} (ht : 0 ≤ t) (htU : t ≤ U') {UB cvBB eB : ℕ} (hU : U' ≤ UB) (hC : Cb ≤ cvBB)
    (heB : Nat.log2 (UB * cvBB + 2) ≤ eB) :
    raCostF T cv fuel t ≤
      n * (LwB n + 1) * 5 * n ^ 3 + n * (2 * eB + 3) * 5 * n ^ 3 + 5 * n ^ 3 + fuelBnd n * (5 * n ^ 3 + 5 * n) := by
  unfold raCostF
  have hm3 : m ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hm 3
  have hcard : Fintype.card (Fin (m - 1)) ≤ n := by simp; omega
  have h1 : ∑ i : Fin (m - 1), ((T (emb i)).length + 1) * 5 * m ^ 3 ≤ n * (LwB n + 1) * 5 * n ^ 3 := by
    calc _ ≤ ∑ _i : Fin (m - 1), (LwB n + 1) * 5 * n ^ 3 := Finset.sum_le_sum fun i _ => by
            have := hT (emb i)
            have : ((T (emb i)).length + 1) * 5 ≤ (LwB n + 1) * 5 := by omega
            exact Nat.mul_le_mul this hm3
      _ = Fintype.card (Fin (m - 1)) * ((LwB n + 1) * 5 * n ^ 3) := by simp
      _ ≤ n * ((LwB n + 1) * 5 * n ^ 3) := Nat.mul_le_mul_right _ hcard
      _ = _ := by ring
  have hlog : ∀ i, Nat.log2 (round (t * cv i)).natAbs ≤ eB := by
    intro i
    have hr := natAbs_round_le (c := cv i) ht htU
    have hc : U' * |cv i| ≤ (UB * cvBB : ℕ) := by
      have hU0 : 0 ≤ U' := ht.trans htU
      push_cast
      exact mul_le_mul hU ((hcv i).trans hC) (abs_nonneg _) (by positivity)
    have hceil : ⌈U' * |cv i|⌉₊ ≤ UB * cvBB := Nat.ceil_le.2 hc
    refine le_trans ?_ heB
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  have h2 : ∑ i : Fin (m - 1), (2 * Nat.log2 (round (t * cv i)).natAbs + 3) * 5 * m ^ 3 ≤
      n * (2 * eB + 3) * 5 * n ^ 3 := by
    calc _ ≤ ∑ _i : Fin (m - 1), (2 * eB + 3) * 5 * n ^ 3 := Finset.sum_le_sum fun i _ => by
            have := hlog i
            have : (2 * Nat.log2 (round (t * cv i)).natAbs + 3) * 5 ≤ (2 * eB + 3) * 5 := by omega
            exact Nat.mul_le_mul this hm3
      _ = Fintype.card (Fin (m - 1)) * ((2 * eB + 3) * 5 * n ^ 3) := by simp
      _ ≤ n * ((2 * eB + 3) * 5 * n ^ 3) := Nat.mul_le_mul_right _ hcard
      _ = _ := by ring
  have h3 : fuel * (5 * m ^ 3 + 5 * m) ≤ fuelBnd n * (5 * n ^ 3 + 5 * n) :=
    Nat.mul_le_mul hfuel (by omega)
  omega

lemma log2_le_of_le {x y : ℕ} (h : x ≤ y) : Nat.log2 x ≤ Nat.log2 y := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right h

lemma cvB_le {m B n B' : ℕ} (hm : m ≤ n) (hB : B ≤ B') : cvB m B ≤ (n.factorial * (max 2 B') ^ n : ℕ) := by
  unfold cvB
  have h1 : m.factorial ≤ n.factorial := Nat.factorial_le hm
  have h2 : (max 2 B) ^ m ≤ (max 2 B') ^ n :=
    (Nat.pow_le_pow_left (max_le_max le_rfl hB) m).trans (Nat.pow_le_pow_right (by omega) hm)
  exact_mod_cast Nat.mul_le_mul h1 h2

lemma LwB_mono {m n : ℕ} (h : m ≤ n) : LwB m ≤ LwB n := by
  unfold LwB; have := classBound_mono h; omega

lemma preCostF_mono {m n : ℕ} (h : m ≤ n) : preCostF n m ≤ preCostF n n := by
  unfold preCostF
  have h1 := classBound_mono h
  have : m ^ 2 * n ^ 2 ≤ n ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
  have : (classBound m + 2) ^ 4 * (m + 1) ^ 4 ≤ (classBound n + 2) ^ 4 * (n + 1) ^ 4 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 4) (Nat.pow_le_pow_left (by omega) 4)
  nlinarith

lemma sum_natAbs_le {m : ℕ} {p : Fin m → ℤ} {Pb : ℕ} (hp : ∀ i, |p i| ≤ Pb) :
    ∑ a, (p a).natAbs ≤ m * Pb := by
  calc ∑ a, (p a).natAbs ≤ ∑ _a : Fin m, Pb := Finset.sum_le_sum fun a _ => by
        have := hp a; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    _ = m * Pb := by simp

lemma bdel_natAbs_le {m : ℕ} (hm : m ≤ n) {p δ : Fin m → ℤ} (hδ : ∀ i, 0 < δ i ∧ δ i ≤ δBnd n) :
    (bdel (chooseB p δ) δ).natAbs ≤ bdBnd n := by
  have hb0 : 0 ≤ bdel (chooseB p δ) δ :=
    Finset.sum_nonneg fun j _ => mul_nonneg (chooseB_pos p δ j).le (hδ j).1.le
  have h1 := bdel_le (p := p) hδ
  have h2 : 2 * m * δBnd n ≤ bdBnd n := by unfold bdBnd; gcongr
  have h3 : ((bdel (chooseB p δ) δ).natAbs : ℤ) = bdel (chooseB p δ) δ := Int.natAbs_of_nonneg hb0
  have : ((bdel (chooseB p δ) δ).natAbs : ℤ) ≤ (bdBnd n : ℤ) := by
    rw [h3]; exact h1.trans (by exact_mod_cast h2)
  exact_mod_cast this

lemma lev_natAbs_le {m : ℕ} (hm : m ≤ n) {p δ : Fin m → ℤ} {a E X : ℕ}
    (hδ : ∀ i, 0 < δ i ∧ δ i ≤ δBnd n) (hp : ∀ i, |p i| ≤ pBnd n a E X) :
    (lev p δ).natAbs ≤ lBnd n a E X := by
  have h1 := abs_lev_le hδ hp
  have h2 : m * δBnd n * pBnd n a E X ≤ lBnd n a E X := by unfold lBnd; gcongr
  have : ((lev p δ).natAbs : ℤ) ≤ (lBnd n a E X : ℤ) := by
    rw [Int.natCast_natAbs]; exact h1.trans (by exact_mod_cast h2)
  exact_mod_cast this

lemma sepBound_le' {m : ℕ} (hm : m ≤ n) {p δ : Fin m → ℤ} {a E X : ℕ}
    (hδ : ∀ i, 0 < δ i ∧ δ i ≤ δBnd n) (hp : ∀ i, |p i| ≤ pBnd n a E X) :
    sepBound p (chooseB p δ) δ ≤ HBnd n a E X := by
  unfold sepBound HBnd
  have h1 := bdel_natAbs_le hm (p := p) hδ
  have h2 : ∑ a, (p a).natAbs ≤ n * pBnd n a E X :=
    (sum_natAbs_le hp).trans (Nat.mul_le_mul_right _ hm)
  have h3 := lev_natAbs_le hm hδ hp
  have h4 := classBound_mono hm
  have : ((bdel (chooseB p δ) δ).natAbs * ∑ a, (p a).natAbs + 2 * m * (lev p δ).natAbs) ≤
      (bdBnd n * (n * pBnd n a E X) + 2 * n * lBnd n a E X) := by
    have := Nat.mul_le_mul h1 h2
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) h3
    omega
  have := Nat.mul_le_mul this (show 1 + 2 * classBound m ≤ 1 + 2 * classBound n by omega)
  omega

lemma bisectLen_le' {m : ℕ} (hm : m ≤ n) {p δ : Fin m → ℤ} {a E X : ℕ}
    (hδ : ∀ i, 0 < δ i ∧ δ i ≤ δBnd n) (hp : ∀ i, |p i| ≤ pBnd n a E X) {U : ℚ}
    (hU : U ≤ UBnd n X) : bisectLen U p (chooseB p δ) δ ≤ nbBnd n a E X := by
  unfold bisectLen nbBnd
  have h1 : ⌈U⌉₊ ≤ UBnd n X + 1 := (Nat.ceil_le.2 (by exact_mod_cast hU)).trans (by omega)
  have h2 := sepBound_le' hm hδ hp
  have h3 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2)
  have := log2_le_of_le h3
  omega

lemma bvBound_le' {m : ℕ} (hm : m ≤ n) {p δ : Fin m → ℤ} {a E X : ℕ}
    (hδ : ∀ i, 0 < δ i ∧ δ i ≤ δBnd n) (hp : ∀ i, |p i| ≤ pBnd n a E X) :
    bvBound p (chooseB p δ) δ ≤ BvBnd n a E X := by
  unfold bvBound BvBnd
  have h1 := bdel_natAbs_le hm (p := p) hδ
  have h3 := lev_natAbs_le hm hδ hp
  have hterm : ∀ j, (bdel (chooseB p δ) δ * p j - lev p δ * chooseB p δ j).natAbs ≤
      bdBnd n * pBnd n a E X + 2 * lBnd n a E X := by
    intro j
    have hb := chooseB_le_two p δ j
    have hb0 := (chooseB_pos p δ j).le
    have hpj : (p j).natAbs ≤ pBnd n a E X := by
      have := hp j; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    have hbj : (chooseB p δ j).natAbs ≤ 2 := by omega
    calc _ ≤ (bdel (chooseB p δ) δ * p j).natAbs + (lev p δ * chooseB p δ j).natAbs := Int.natAbs_sub_le _ _
      _ = (bdel (chooseB p δ) δ).natAbs * (p j).natAbs + (lev p δ).natAbs * (chooseB p δ j).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_mul]
      _ ≤ bdBnd n * pBnd n a E X + lBnd n a E X * 2 := Nat.add_le_add (Nat.mul_le_mul h1 hpj)
          (Nat.mul_le_mul h3 hbj)
      _ = _ := by ring
  calc _ ≤ ∑ _j : Fin m, (bdBnd n * pBnd n a E X + 2 * lBnd n a E X) := Finset.sum_le_sum fun j _ => hterm j
    _ = m * (bdBnd n * pBnd n a E X + 2 * lBnd n a E X) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hm

lemma tailFuelF_le {m : ℕ} (hm : m ≤ n) {p δ : Fin m → ℤ} (hδ : ∀ i, 0 < δ i ∧ δ i ≤ δBnd n) :
    tailFuelF m (bdel (chooseB p δ) δ) ≤ fuelBnd n := by
  unfold tailFuelF fuelBnd
  have h1 := bdel_natAbs_le hm (p := p) hδ
  have h2 := classBound_mono hm
  have := Nat.mul_le_mul h2 (show m * (bdel (chooseB p δ) δ).natAbs + 1 ≤ n * bdBnd n + 1 by
    have := Nat.mul_le_mul hm h1; omega)
  omega

/-! ### The cost lemmas -/

section Costs

variable (hV : Vq n a E X ≤ V)
include hO hA hin hV

lemma WB.flagC_le {Γ : Fin n → Vec n} {bud : ℕ} (h : WB y Γin E X Γ bud) :
    (flagC A O S y Γ).cost ≤ cFl n Co :=
  cost_flagC_small A O S y hO hA (WB.small y hin h) hV

lemma WB.tposC_le {Γ : Fin n → Vec n} {bud : ℕ} (h : WB y Γin E X Γ bud) :
    (tposC O A S y Γ).cost ≤ cTp n Co :=
  cost_tposC_small A O S y hO hA (WB.small y hin h) hV

lemma cost_simPB_le' {P : Finset (Fin n)} (hPy : ∀ σ ∈ P, σ ≠ y) :
    ∀ (f bud : ℕ) (Γ : Fin n → Vec n), WB y Γin E X Γ bud →
      (simPB A O S y P f bud Γ).cost ≤ f * (cTp n Co + 4 * n * n * n + 4) ∧
        WB y Γin E X (simPB A O S y P f bud Γ).val.1 (simPB A O S y P f bud Γ).val.2.2 := by
  intro f
  induction f with
  | zero => intro bud Γ h; simp [simPB]; exact h
  | succ f ih =>
    intro bud Γ h
    have hT := WB.tposC_le A O S y hO hA hin hV h
    have hs : (f + 1) * (cTp n Co + 4 * n * n * n + 4) = f * (cTp n Co + 4 * n * n * n + 4) + (cTp n Co + 4 * n * n * n + 4) := by
      ring
    simp only [simPB, Costed.cost_bind, Costed.val_bind]
    split_ifs
    · simp only [Costed.cost_pure, Costed.val_pure]; exact ⟨by omega, h⟩
    · rcases hsel : selC A P y Γ with _ | σ
      · simp only [Costed.cost_pure, Costed.val_pure]; exact ⟨by omega, h⟩
      · obtain ⟨hσ, hp⟩ := selC_some' A hsel
        simp only [Costed.cost_bind, cost_tick, Costed.val_bind]
        split_ifs with hb
        · obtain ⟨h1, h2⟩ := ih _ _ (WB.fire A y hin h (hPy σ hσ) hp hb)
          exact ⟨by omega, h2⟩
        · simp only [Costed.cost_pure, Costed.val_pure]
          exact ⟨by omega, h⟩

lemma cost_flagX_le {Γ : Fin n → Vec n} {bud : ℕ} (h : WB y Γin E X Γ bud) {cs : List (Fin n)}
    (hcs : ∀ a, cs.get a ≠ y) (hm : cs.length ≤ n) (X' : EMat (Fin cs.length)) :
    (flagX A O S y bud Γ cs X').cost ≤ cXBnd n Co := by
  unfold flagX cXBnd
  simp only [Costed.cost_bind, cost_tick]
  have : 2 * cs.length * cs.length ≤ 2 * n * n := by
    have := Nat.mul_le_mul hm hm; nlinarith
  split_ifs with hf
  · have := WB.flagC_le A O S y hO hA hin hV (WB.endState A y hin h hcs hf); omega
  · simp only [Costed.cost_pure]; omega

lemma cost_blockB_le' {m : ℕ} (hm : m ≤ n) (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin n)
    (hc : ∀ a, c a ≠ y) :
    ∀ (f : ℕ) (R : Fin m → LQ) (Γc : Fin n → Vec n) (rem used : ℕ), WB y Γin E X Γc rem →
      (blockB A O S y M c R Γc rem used f).cost ≤ f * (2 * n * n + 6 * n + 8 * n + 2 + cFl n Co) ∧
      ∀ r, (blockB A O S y M c R Γc rem used f).val = some r →
        WB y Γin E X r.1 (rem + used - r.2) ∧ used ≤ r.2 ∧ r.2 ≤ rem + used := by
  intro f
  induction f with
  | zero => intro R Γc rem used _; simp [blockB]
  | succ f ih =>
    intro R Γc rem used h
    have hs : (f + 1) * (2 * n * n + 6 * n + 8 * n + 2 + cFl n Co) =
        f * (2 * n * n + 6 * n + 8 * n + 2 + cFl n Co) + (2 * n * n + 6 * n + 8 * n + 2 + cFl n Co) := by
      ring
    simp only [blockB]
    rcases hR : firstPos R with _ | a
    · simp
    · simp only [Costed.cost_bind, cost_tick, Costed.val_bind]
      split_ifs with hb
      · obtain ⟨hpos, hb⟩ := hb
        have hW' := WB.fire A y hin h (hc a) hpos hb
        have hfl := WB.flagC_le A O S y hO hA hin hV hW'
        simp only [Costed.cost_bind, Costed.val_bind]
        split_ifs
        · simp only [Costed.cost_pure, Costed.val_pure, Option.some.injEq]
          refine ⟨by omega, fun r hr => ?_⟩
          subst hr
          refine ⟨?_, by simp, by simp; omega⟩
          have e : rem + used - (used + (posR A Γc y (c a)).toNat) = rem - (posR A Γc y (c a)).toNat := by
            omega
          simp only; rw [e]; exact hW'
        · obtain ⟨h1, h2⟩ := ih (fireG M R a) _ _ (used + (posR A Γc y (c a)).toNat) hW'
          refine ⟨by omega, fun r hr => ?_⟩
          obtain ⟨g1, g2, g3⟩ := h2 r hr
          have e : rem - (posR A Γc y (c a)).toNat + (used + (posR A Γc y (c a)).toNat) = rem + used := by
            omega
          rw [e] at g1 g3
          exact ⟨g1, by omega, g3⟩
      · simp only [Costed.cost_pure, Costed.val_pure, Option.some.injEq]
        refine ⟨by omega, fun r hr => ?_⟩
        subst hr
        simp only [Nat.add_sub_cancel]
        exact ⟨h, le_rfl, by omega⟩

lemma posV_bound {Γ : Fin n → Vec n} {bud : ℕ} (h : WB y Γin E X Γ bud) (cs : List (Fin n)) (i : Fin cs.length) :
    |posV A Γ y cs i| ≤ (pBnd n a E X : ℤ) := by
  have hs := WB.small y hin h
  have := bil_abs_le' hA (hs y) (hs (cs.get i))
  unfold posV posR pBnd; exact this

omit hO hA hin hV in
lemma firedSum_one {m : ℕ} (p : Fin m → ℤ) : firedSum (1 : EMat (Fin m)) p = 0 := by
  simp [firedSum, actR_one]

set_option maxHeartbeats 2000000 in
lemma cost_fastB_le' {bud : ℕ} {Γ : Fin n → Vec n} (h : WB y Γin E X Γ bud) {cs : List (Fin n)}
    (hcs : ∀ a, cs.get a ≠ y) (hm : cs.length ≤ n) :
    (fastB A O S y X bud cs Γ).cost ≤ fastBnd n a E X Co ∧
      ∀ r, (fastB A O S y X bud cs Γ).val = some r → WB y Γin E X r.1 (bud - r.2) ∧ r.2 ≤ bud := by
  have hF0 := WB.flagC_le A O S y hO hA hin hV h
  have hpre := preCostF_mono (n := n) hm
  unfold fastB
  by_cases hm0 : 0 < cs.length
  swap
  · simp only [dif_neg hm0, Costed.cost_pure, Costed.val_pure]; exact ⟨Nat.zero_le _, fun r hr => by simp at hr⟩
  simp only [dif_pos hm0, Costed.cost_bind, cost_tick, Costed.val_bind]
  have hbig : preCostF n cs.length + cFl n Co ≤ fastBnd n a E X Co := by unfold fastBnd; omega
  by_cases hf0 : (flagC A O S y Γ).val = true
  · simp only [hf0, if_true, Costed.cost_pure, Costed.val_pure, Option.some.injEq]
    exact ⟨by omega, fun r hr => by subst hr; simpa using h⟩
  simp only [hf0, Bool.false_eq_true, if_false]
  by_cases hnp : decide (∀ a, posR A Γ y (cs.get a) ≤ 0) = true
  · simp only [if_pos hnp, Costed.cost_pure, Costed.val_pure, Option.some.injEq]
    exact ⟨by omega, fun r hr => by subst hr; simpa using h⟩
  simp only [if_neg hnp]
  rcases hsd : shearF (compM A Γ cs) ⟨0, hm0⟩ with _ | sd
  · simp only [Costed.cost_pure, Costed.val_pure]; exact ⟨by omega, fun r hr => by simp at hr⟩
  simp only
  by_cases hchk : (gcmCheck (compM A Γ cs) && connCheck (compM A Γ cs) && nullCheck (compM A Γ cs) sd.δ &&
      decide (∀ i, sd.δ i ≤ 2 * (1 + 2 * (classBound cs.length : ℤ)))) = true
  swap
  · simp only [hchk, Bool.not_false, if_true, Costed.cost_pure, Costed.val_pure]
    exact ⟨by omega, fun r hr => by simp at hr⟩
  simp only [hchk, Bool.not_true, Bool.false_eq_true, if_false]
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨-, -⟩, hn⟩, hδc⟩ := hchk
  have hnull := of_decide_eq_true hn
  have hδcap := of_decide_eq_true hδc
  have hδ : ∀ i, 0 < sd.δ i ∧ sd.δ i ≤ δBnd n := fun i => ⟨hnull.1 i, (hδcap i).trans (by
    unfold δBnd; have := classBound_mono hm; push_cast; omega)⟩
  have hp : ∀ i, |posV A Γ y cs i| ≤ (pBnd n a E X : ℤ) := fun i =>
    posV_bound (A := A) (O := O) (y := y) hO hA hin hV h cs i
  by_cases hcv : (!decide (∀ i, |coeffF (compM A Γ cs) (vvec (posV A Γ y cs)
      (chooseB (posV A Γ y cs) sd.δ) sd.δ) i| ≤ cvB cs.length (bvBound (posV A Γ y cs)
      (chooseB (posV A Γ y cs) sd.δ) sd.δ))) = true
  · simp only [hcv, if_true, Costed.cost_pure, Costed.val_pure]
    exact ⟨by omega, fun r hr => by simp at hr⟩
  simp only [hcv, Bool.false_eq_true, if_false]
  have hcv' := of_decide_eq_true (by simpa using hcv)
  have hb := chooseB_pos (posV A Γ y cs) sd.δ
  have hbd := bdel_pos hm0 hb hnull.1
  have hwl : ∀ c, (sd.words c).length ≤ LwB n := fun c =>
    (length_shearF_words _ _ hsd c).trans (LwB_mono hm)
  have hfuel := tailFuelF_le hm (p := posV A Γ y cs) hδ
  have hbv := bvBound_le' hm hδ hp
  have hcvB : cvB cs.length (bvBound (posV A Γ y cs) (chooseB (posV A Γ y cs) sd.δ) sd.δ) ≤
      (cvBnd n a E X : ℚ) := by unfold cvBnd; exact cvB_le hm hbv
  have hbdn := bdel_natAbs_le hm (p := posV A Γ y cs) hδ
  generalize hbdef : chooseB (posV A Γ y cs) sd.δ = b at *
  set U : ℚ := if lev (posV A Γ y cs) sd.δ < 0 then 1 / (-(lev (posV A Γ y cs) sd.δ : ℚ))
    else Uf (vvec (posV A Γ y cs) b sd.δ) (2 ^ X + 1) with hUdef
  have hUb : 0 ≤ U ∧ U ≤ UBnd n X := by
    rw [hUdef]; split_ifs with hl
    · have h1 : (1 : ℚ) ≤ -(lev (posV A Γ y cs) sd.δ : ℚ) := by
        have : (1 : ℤ) ≤ -lev (posV A Γ y cs) sd.δ := by omega
        exact_mod_cast this
      have h2 : (1 : ℚ) ≤ UBnd n X := by
        have hn1 : 0 < n := by omega
        have : 0 < UBnd n X := by
          unfold UBnd bdBnd δBnd
          exact Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by norm_num) hn1) (by positivity))
        exact_mod_cast this
      refine ⟨by positivity, ?_⟩
      calc 1 / (-(lev (posV A Γ y cs) sd.δ : ℚ)) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
        _ ≤ _ := h2
    · obtain ⟨u1, u2⟩ := Uf_le (p := posV A Γ y cs) hbd (2 ^ X + 1)
      refine ⟨u1, u2.trans ?_⟩
      have hbn : (bdel b sd.δ : ℚ) ≤ bdBnd n := by
        have : ((bdel b sd.δ).natAbs : ℤ) = bdel b sd.δ := Int.natAbs_of_nonneg hbd.le
        have h' : (bdel b sd.δ : ℤ) ≤ bdBnd n := by rw [← this]; exact_mod_cast hbdn
        exact_mod_cast h'
      have e : ((UBnd n X : ℕ) : ℚ) = (2 + ((2 ^ X + 1 : ℕ) : ℚ)) * (bdBnd n : ℚ) := by
        unfold UBnd; push_cast; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hbn (by positivity)
  have hrc : ∀ t, 0 ≤ t → t ≤ U → raCostF sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ))
      (tailFuelF cs.length (bdel b sd.δ)) t ≤ RBnd n a E X := fun t ht htU =>
    raCostF_le hm hwl hcv' hfuel ht htU (UB := UBnd n X) (cvBB := cvBnd n a E X) (eB := eBnd n a E X)
      (by exact_mod_cast hUb.2) hcvB le_rfl
  have hRU := hrc U hUb.1 le_rfl
  have hnb := bisectLen_le' hm (p := posV A Γ y cs) hδ hp hUb.2
  rw [hbdef] at hnb
  have hfX := cost_flagX_le A O S y hO hA hin hV h hcs hm
  have hblk := cost_blockB_le' A O S y hO hA hin hV hm (compM A Γ cs) cs.get hcs
  have hcb : (classBound cs.length + 1) * (2 * n * n + 6 * n + 8 * n + 2 + cFl n Co) ≤ blkBnd n Co := by
    unfold blkBnd; exact Nat.mul_le_mul_right _ (by have := classBound_mono hm; omega)
  simp only [Costed.cost_bind, cost_tick, Costed.val_bind]
  split
  · simp only [Costed.cost_pure, Costed.val_pure]
    exact ⟨by unfold fastBnd; omega, fun r hr => by simp at hr⟩
  rename_i XU hXU
  simp only [Costed.cost_bind, Costed.val_bind]
  have hfU := hfX XU
  by_cases hfU' : (flagX A O S y bud Γ cs XU).val = true
  swap
  · have hfa : (flagX A O S y bud Γ cs XU).val = false := by simpa using hfU'
    simp only [hfa, Bool.not_false, if_true, Costed.cost_pure, Costed.val_pure]
    refine ⟨by unfold fastBnd; omega, fun r hr => ?_⟩
    split_ifs at hr
    simp only [Option.some.injEq] at hr
    subst hr
    have hfs := (flagX_false A O hfa).2
    exact ⟨WB.endState A y hin h hcs hfs, hfs⟩
  simp only [hfU', Bool.not_true, Bool.false_eq_true, if_false, Costed.cost_bind, Costed.val_bind]
  have hbis := cost_bisectC_le
    (fun t : ℚ => raF (compM A Γ cs) sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ))
      (tailFuelF cs.length (bdel b sd.δ)) t (Qfam (posV A Γ y cs) b sd.δ t))
    (raCostF sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ)) (tailFuelF cs.length (bdel b sd.δ)))
    (flagX A O S y bud Γ cs) (Rb := RBnd n a E X) (Cf := cXBnd n Co) (lo := 0) (hi := U) hrc hfX
    (bisectLen U (posV A Γ y cs) b sd.δ) 0 1 U le_rfl hUb.1 le_rfl
  have hinv := bisectC_inv
    (fun t : ℚ => raF (compM A Γ cs) sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ))
      (tailFuelF cs.length (bdel b sd.δ)) t (Qfam (posV A Γ y cs) b sd.δ t))
    (raCostF sd.words (coeffF (compM A Γ cs) (vvec (posV A Γ y cs) b sd.δ)) (tailFuelF cs.length (bdel b sd.δ)))
    (flagX A O S y bud Γ cs) (fun _ XL _ => firedSum XL (posV A Γ y cs) ≤ bud)
    (fun _ _ _ _ hI _ _ => hI) (fun _ _ _ _ _ _ hf => (flagX_false A O hf).2)
  have hnbX : bisectLen U (posV A Γ y cs) b sd.δ * (RBnd n a E X + 4 + cXBnd n Co) ≤
      nbBnd n a E X * (RBnd n a E X + 4 + cXBnd n Co) := Nat.mul_le_mul_right _ hnb
  split
  · simp only [Costed.cost_pure, Costed.val_pure]
    exact ⟨by unfold fastBnd; omega, fun r hr => by simp at hr⟩
  rename_i r0 XL tR hr0
  have hfsL : firedSum XL (posV A Γ y cs) ≤ bud :=
    hinv _ 0 1 U _ (show firedSum 1 (posV A Γ y cs) ≤ bud by rw [firedSum_one]; omega) hr0
  have hWL := WB.endState A y hin h hcs hfsL
  obtain ⟨hc1, hc2⟩ := hblk (classBound cs.length + 1) (actS XL (Qfam (posV A Γ y cs) b sd.δ tR))
    (stateOf A Γ y cs XL) (bud - firedSum XL (posV A Γ y cs)) (firedSum XL (posV A Γ y cs)) hWL
  refine ⟨by unfold fastBnd; omega, fun r hr => ?_⟩
  obtain ⟨g1, -, g3⟩ := hc2 r hr
  have e : bud - firedSum XL (posV A Γ y cs) + firedSum XL (posV A Γ y cs) = bud := by omega
  rw [e] at g1 g3
  exact ⟨g1, g3⟩

lemma cost_compRunB_le' {bud : ℕ} {Γ : Fin n → Vec n} (h : WB y Γin E X Γ bud) {cs : List (Fin n)}
    (hcs : ∀ a, cs.get a ≠ y) (hm : cs.length ≤ n) :
    (compRunB A O S y X bud cs Γ).cost ≤ compBnd n a E X Co ∧
      WB y Γin E X (compRunB A O S y X bud cs Γ).val.1 (compRunB A O S y X bud cs Γ).val.2 := by
  have hPy : ∀ σ ∈ cs.toFinset, σ ≠ y := fun σ hσ => by
    obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcs a
  obtain ⟨h1, h2⟩ := cost_simPB_le' A O S y hO hA hin hV hPy ((cs.length + 1) ^ 3 + 1) bud Γ h
  have hf : ((cs.length + 1) ^ 3 + 1) * (cTp n Co + 4 * n * n * n + 4) ≤
      ((n + 1) ^ 3 + 1) * (cTp n Co + 4 * n * n * n + 4) :=
    Nat.mul_le_mul_right _ (by have := Nat.pow_le_pow_left (show cs.length + 1 ≤ n + 1 by omega) 3; omega)
  unfold compRunB
  simp only [Costed.cost_bind, Costed.val_bind]
  split_ifs
  · simp only [Costed.cost_pure, Costed.val_pure]
    exact ⟨by unfold compBnd; omega, h2⟩
  · simp only [Costed.cost_bind, Costed.val_bind]
    obtain ⟨g1, g2⟩ := cost_fastB_le' A O S y hO hA hin hV h2 hcs hm
    split
    · simp only [Costed.cost_pure, Costed.val_pure]
      exact ⟨by unfold compBnd; omega, h2⟩
    · rename_i Γ' used hres
      simp only [Costed.cost_pure, Costed.val_pure]
      exact ⟨by unfold compBnd; omega, (g2 _ hres).1⟩

omit hO hA hin hV in
lemma length_compOf_le (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) : (compOf A Γ P i).length ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

lemma cost_phase1B_le' {P : Finset (Fin n)} (hPy : y ∉ P) :
    ∀ (l : List (Fin n)) (bud : ℕ) (Γ : Fin n → Vec n), WB y Γin E X Γ bud →
      (phase1B A O S y X P l bud Γ).cost ≤ l.length * (4 * n ^ 5 + n * n + compBnd n a E X Co) := by
  intro l
  induction l with
  | nil => intro bud Γ _; simp [phase1B]
  | cons i l ih =>
    intro bud Γ h
    simp only [phase1B, Costed.cost_bind, cost_tick, List.length_cons]
    have hcs : ∀ a, (compOf A Γ P i).get a ≠ y := fun a e => hPy (e ▸ compOf_sub A Γ P i a)
    obtain ⟨h1, h2⟩ := cost_compRunB_le' A O S y hO hA hin hV h hcs (length_compOf_le A Γ P i)
    have h3 := ih _ _ h2
    have hs : (l.length + 1) * (4 * n ^ 5 + n * n + compBnd n a E X Co) =
        l.length * (4 * n ^ 5 + n * n + compBnd n a E X Co) + (4 * n ^ 5 + n * n + compBnd n a E X Co) := by
      ring
    omega

end Costs

/-- **The cost of the fueled affine macro on every input.** For an input with entries `≤ E`, `|A_ij| ≤ a`, and
an oracle whose calls on vectors with entries `≤ V` cost `≤ Co`, with `Vq n a E X ≤ V`: whatever the oracle
answers, the macro costs at most `CF n a E X Co`. -/
theorem cost_affMacroF_le (hO : ∀ v : Vec n, SmallV V v → (O.lin v).cost ≤ Co)
    (hA : ∀ i j, |A i j| ≤ (a : ℤ)) {E X : ℕ} (hV : Vq n a E X ≤ V) {Γ : Fin n → Vec n}
    (hΓ : ∀ i, SmallV E (Γ i)) (P : Finset (Fin n)) :
    (affMacroF A O S y X Γ P).cost ≤ CF n a E X Co := by
  unfold affMacroF
  split_ifs with hy
  · simp
  · have h := cost_phase1B_le' A O S y hO hA hΓ hV hy (nodesOf P) (2 ^ X) Γ (WB.init y hΓ)
    have hlen : (nodesOf P).length ≤ n := (List.length_filter_le _ _).trans (by simp)
    unfold CF
    exact h.trans (Nat.mul_le_mul_right _ hlen)

end Affine

end QuiverMutation

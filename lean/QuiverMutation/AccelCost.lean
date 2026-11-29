import QuiverMutation.AccelLoop

/-!
# The cost of the computable ACCEL-R on every input

The loop checks the cap test before it uses a state (`accelC`, `reduceC`, `simBlock`), so with a cap test
`cap Γ = true → |Γ i j| ≤ E` every vector the loop hands to the oracle has entries
`≤ qV = (n²a + 8)(E + 1)³`, where `a` bounds the entries of the pairing matrix. With oracle calls on such vectors
costing `≤ C_o` and the affine macro on capped states costing `≤ C_a`:
* `cost_reduceC_le`: REDUCE with a budget of `b` macros costs `≤ b · cRedStep`;
* `cost_accelC_le`: the main loop with budget `b` on `I` costs `≤ K · ((b + 1)(|I| + 1) + |I|)`, where `K` is the
  cost of one iteration (`cIter`). The bound holds on every input, whatever the oracle answers.

Every quantity here is a polynomial in `n`, `log E`, `C_o`, `C_a` and `Ub`. The tests `¬∃ positive pair` and
`cap` are not charged; they cost `O(n⁴)` unit operations per call, and a run makes at most twice as many calls as
it makes charged iterations, plus one.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace Accel

/-! ### Small vectors -/

/-- All entries of `v` are at most `V` in absolute value. -/
def Small (V : ℕ) (v : Vec n) : Prop := ∀ i, |v i| ≤ (V : ℤ)

lemma Small.mono {V W : ℕ} {v : Vec n} (h : Small V v) (hVW : V ≤ W) : Small W v :=
  fun i => (h i).trans (by exact_mod_cast hVW)

lemma Small.sub {V W : ℕ} {v w : Vec n} (hv : Small V v) (hw : Small W w) : Small (V + W) (v - w) :=
  fun i => by
    simp only [Pi.sub_apply]; push_cast
    exact (abs_sub _ _).trans (add_le_add (hv i) (hw i))

lemma Small.smul {V : ℕ} {v : Vec n} (hv : Small V v) {c : ℤ} {k : ℕ} (hc : |c| ≤ k) :
    Small (k * V) (c • v) := fun i => by
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; push_cast
  exact mul_le_mul hc (hv i) (abs_nonneg _) (by positivity)

lemma Small.neg {V : ℕ} {v : Vec n} (hv : Small V v) : Small V (-v) := fun i => by simpa using hv i

lemma bil_abs_le {A : Mat n} {a : ℕ} (hA : ∀ i j, |A i j| ≤ (a : ℤ)) {E : ℕ} {x y : Vec n}
    (hx : Small E x) (hy : Small E y) : |bil A x y| ≤ ((n * n * a * E * E : ℕ) : ℤ) := by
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

/-- The algorithm's cap test bounds the entries. -/
lemma capOK_small {E : ℕ} {Γ : Fin n → Vec n} (h : capOK E Γ = true) (i : Fin n) : Small E (Γ i) :=
  fun j => (of_decide_eq_true h) i j

/-- The bound on the vectors queried from capped states. -/
def qV (n a E : ℕ) : ℕ := (n * n * a + 8) * (E + 1) ^ 3

lemma cube_eq (E : ℕ) : (E + 1) ^ 3 = E * E * E + 3 * (E * E) + 3 * E + 1 := by ring

lemma le_qV_cube (n a E : ℕ) : n * n * a * E * E * E + E ≤ qV n a E := by
  unfold qV
  have h1 : E * E * E ≤ (E + 1) ^ 3 := by rw [cube_eq]; omega
  have h2 : E ≤ 8 * (E + 1) ^ 3 := by rw [cube_eq]; omega
  have h3 := Nat.mul_le_mul_left (n * n * a) h1
  calc n * n * a * E * E * E + E = n * n * a * (E * E * E) + E := by ring
    _ ≤ n * n * a * (E + 1) ^ 3 + 8 * (E + 1) ^ 3 := by omega
    _ = (n * n * a + 8) * (E + 1) ^ 3 := by ring

lemma le_qV_quad (n a E : ℕ) : 4 * E * E + 5 * E ≤ qV n a E := by
  unfold qV
  have : 4 * E * E + 5 * E ≤ 8 * (E + 1) ^ 3 := by
    rw [cube_eq]; nlinarith [Nat.zero_le (E * E * E)]
  calc 4 * E * E + 5 * E ≤ 8 * (E + 1) ^ 3 := this
    _ ≤ (n * n * a + 8) * (E + 1) ^ 3 := Nat.mul_le_mul_right _ (by omega)

/-! ### Binary search -/

lemma cost_floorSearchC_le' (P : ℤ → Costed Bool) {c : ℕ} {lo0 hi0 : ℤ}
    (hc : ∀ b, lo0 ≤ b → b ≤ hi0 → (P b).cost ≤ c) :
    ∀ fuel lo hi, lo0 ≤ lo → hi ≤ hi0 → (floorSearchC P lo hi fuel).cost ≤ fuel * c := by
  intro fuel
  induction fuel with
  | zero => intro lo hi _ _; simp [floorSearchC]
  | succ f ih =>
    intro lo hi hlo hhi
    simp only [floorSearchC]
    split_ifs with h
    · simp
    · simp only [Costed.cost_bind]
      have h1 := hc ((lo + hi + 1) / 2) (by omega) (by omega)
      split_ifs
      · have := ih ((lo + hi + 1) / 2) hi (by omega) hhi; rw [Nat.succ_mul]; omega
      · have := ih lo ((lo + hi + 1) / 2 - 1) hlo (by omega); rw [Nat.succ_mul]; omega

lemma floorSearchC_mem (P : ℤ → Costed Bool) :
    ∀ fuel lo hi, lo ≤ hi → lo ≤ (floorSearchC P lo hi fuel).val ∧ (floorSearchC P lo hi fuel).val ≤ hi := by
  intro fuel
  induction fuel with
  | zero => intro lo hi h; simp [floorSearchC, h]
  | succ f ih =>
    intro lo hi hle
    simp only [floorSearchC]
    split_ifs with h
    · simp only [Costed.val_pure]; omega
    · simp only [Costed.val_bind]
      split_ifs
      · have := ih ((lo + hi + 1) / 2) hi (by omega); omega
      · have := ih lo ((lo + hi + 1) / 2 - 1) (by omega); omega

/-! ### The primitives -/

variable {φ : Fin n → ℝ} (O : Oracle φ) {Co V : ℕ}

lemma divKC_mem (E : ℕ) (x y : Vec n) : 0 ≤ (divKC O E x y).val ∧ (divKC O E x y).val ≤ 2 * E + 1 :=
  floorSearchC_mem _ _ _ _ (by positivity)

variable (hlin : ∀ v : Vec n, Small V v → (O.lin v).cost ≤ Co)
  (hquad : ∀ x y a b : Vec n, Small V x → Small V y → Small V a → Small V b → (O.quad x y a b).cost ≤ Co)

include hlin

lemma cost_ltC {x y : Vec n} (h : Small V (y - x)) : (ltC O x y).cost ≤ Co + n := by
  simp only [ltC, Costed.cost_bind, Costed.cost_pure, cost_tick]; have := hlin _ h; omega

lemma cost_normPosC {v : Vec n} (h : Small V v) : (normPosC O v).cost ≤ Co + n := by
  simp only [normPosC, Costed.cost_bind, Costed.cost_pure, cost_tick]; have := hlin _ h; omega

/-- The cost of the Euclidean quotient. -/
def cDiv (n Co E : ℕ) : ℕ := divFuel E * (Co + 2 * n)

lemma cost_divKC {a E : ℕ} {x y : Vec n} (hx : Small E x) (hy : Small E y) (hV : qV n a E ≤ V) :
    (divKC O E x y).cost ≤ cDiv n Co E := by
  unfold divKC cDiv
  refine cost_floorSearchC_le' _ (lo0 := 0) (hi0 := 2 * E + 1) (fun b hb0 hb1 => ?_) _ _ _ le_rfl le_rfl
  simp only [Costed.cost_bind, Costed.cost_pure, cost_tick]
  have hq : Small V (x - b • (y - x)) := by
    have h1 : Small ((2 * E + 1) * (E + E)) (b • (y - x)) :=
      (hy.sub hx).smul (by rw [abs_of_nonneg hb0]; push_cast; omega)
    refine (hx.sub h1).mono (le_trans ?_ hV)
    have := le_qV_quad n a E
    nlinarith
  have := hlin _ hq; omega

variable {A : Mat n} {a : ℕ} (hA : ∀ i j, |A i j| ≤ (a : ℤ))

/-- The cost of the macro-move. -/
def cMac (n Co E : ℕ) : ℕ := 2 * n * n + 6 * n + 2 * Co + cDiv n Co E

omit hlin in
include hA in
lemma small_bil_sub {E : ℕ} {x y : Vec n} (hx : Small E x) (hy : Small E y) (hV : qV n a E ≤ V) :
    Small V (y - bil A y x • x) := by
  have h1 : Small ((n * n * a * E * E) * E) (bil A y x • x) := hx.smul (bil_abs_le hA hy hx)
  refine (hy.sub h1).mono (le_trans ?_ hV)
  calc E + n * n * a * E * E * E = n * n * a * E * E * E + E := by ring
    _ ≤ qV n a E := le_qV_cube n a E

include hA in
lemma cost_macroNewC {E : ℕ} {x y : Vec n} (hx : Small E x) (hy : Small E y) (hV : qV n a E ≤ V) :
    (macroNewC O A E x y).cost ≤ cMac n Co E := by
  have h2 : Small V ((2 : ℤ) • x - y) := by
    have h1 : Small (2 * E) ((2 : ℤ) • x) := hx.smul (by norm_num)
    refine (h1.sub hy).mono (le_trans ?_ hV)
    have := le_qV_quad n a E; nlinarith
  have hc2 := hlin _ h2
  have hd := cost_divKC O hlin hx hy hV
  have hn := cost_normPosC O hlin (small_bil_sub hA hx hy hV)
  unfold macroNewC cMac
  simp only [Costed.cost_bind, cost_tick]
  split_ifs
  · simp only [Costed.cost_bind, Costed.cost_pure, cost_tick]; omega
  · simp only [Costed.cost_bind, Costed.cost_pure, cost_tick]; omega

omit hlin in
include hA in
lemma small_macroNewC {E : ℕ} {x y : Vec n} (hx : Small E x) (hy : Small E y) (hV : qV n a E ≤ V) :
    Small V (macroNewC O A E x y).val.1 ∧ Small V (macroNewC O A E x y).val.2 := by
  have hxV : Small V x := hx.mono (le_trans (by have := le_qV_quad n a E; nlinarith) hV)
  obtain ⟨hk0, hk1⟩ := divKC_mem O E x y
  set k := (divKC O E x y).val
  have hp1 : Small (E + (2 * E + 1) * (E + E)) (x - k • (y - x)) :=
    hx.sub ((hy.sub hx).smul (by rw [abs_of_nonneg hk0]; push_cast; omega))
  unfold macroNewC
  simp only [Costed.val_bind]
  split_ifs
  · simp only [Costed.val_bind, Costed.val_pure]
    refine ⟨hp1.mono (le_trans ?_ hV), ((hy.sub hx).sub hp1).mono (le_trans ?_ hV)⟩
    · have := le_qV_quad n a E; nlinarith
    · have := le_qV_quad n a E; nlinarith
  · simp only [Costed.val_bind, Costed.val_pure]
    refine ⟨hxV, ?_⟩
    have hs := small_bil_sub hA hx hy hV
    simp only [normPosC, Costed.val_bind, Costed.val_pure]
    split_ifs
    · exact hs.neg
    · exact hs

include hquad hA in
lemma cost_thickC {E : ℕ} {x y : Vec n} (hx : Small E x) (hy : Small E y) (hV : qV n a E ≤ V) :
    (thickC O A E x y).cost ≤ cMac n Co E + Co := by
  have hEV : E ≤ V := le_trans (by have := le_qV_quad n a E; nlinarith) hV
  obtain ⟨h1, h2⟩ := small_macroNewC O hA hx hy hV
  have hq := hquad _ _ _ _ (hx.mono hEV) (hy.mono hEV) h1 h2
  have hm := cost_macroNewC O hlin hA hx hy hV
  simp only [thickC, Costed.cost_bind, Costed.cost_pure]
  omega

/-- The cost of the test of one ordered pair. -/
def cPair (n Co E : ℕ) : ℕ := Co + n + (cMac n Co E + Co)

include hquad hA in
lemma cost_thickPairC {E : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n} (hΓ : ∀ i, Small E (Γ i))
    (hV : qV n a E ≤ V) (p : Fin n × Fin n) : (thickPairC O A E I Γ p).cost ≤ cPair n Co E := by
  have hd : Small V (Γ p.2 - Γ p.1) :=
    ((hΓ p.2).sub (hΓ p.1)).mono (le_trans (by have := le_qV_quad n a E; nlinarith) hV)
  have hl := cost_ltC O hlin hd
  have ht := cost_thickC O hlin hquad hA (hΓ p.1) (hΓ p.2) hV
  unfold thickPairC cPair
  split_ifs
  · simp only [Costed.cost_bind]
    split_ifs
    · omega
    · simp only [Costed.cost_pure]; omega
  · simp

omit hlin in
lemma cost_findC_le {α : Type} (l : List α) (p : α → Costed Bool) {c : ℕ} (hc : ∀ a, (p a).cost ≤ c) :
    (findC l p).cost ≤ l.length * c := by
  induction l with
  | nil => simp [findC]
  | cons x l ih =>
    simp only [findC, Costed.cost_bind, List.length_cons]
    have := hc x
    split_ifs
    · simp only [Costed.cost_pure]; nlinarith
    · nlinarith

omit hlin in
lemma length_allPairs (n : ℕ) : (allPairs n).length = n * n := by
  simp [allPairs, List.length_flatMap, List.sum_replicate]

/-- The cost of the search for a thick pair. -/
def cFind (n Co E : ℕ) : ℕ := n * n * cPair n Co E

include hquad hA in
lemma cost_findThickC {E : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n} (hΓ : ∀ i, Small E (Γ i))
    (hV : qV n a E ≤ V) : (findThickC O A E I Γ).cost ≤ cFind n Co E := by
  unfold findThickC cFind
  rw [← length_allPairs n]
  exact cost_findC_le _ _ (cost_thickPairC O hlin hquad hA hΓ hV)

omit hlin in
lemma cost_foldl_le {α β : Type} (F : Costed β → α → Costed β) {c : ℕ}
    (hF : ∀ acc a, (F acc a).cost ≤ acc.cost + c) :
    ∀ (l : List α) (acc : Costed β), (l.foldl F acc).cost ≤ acc.cost + l.length * c
  | [], acc => by simp
  | a :: l, acc => by
    have h1 := cost_foldl_le F hF l (F acc a)
    have h2 := hF acc a
    simp only [List.foldl_cons, List.length_cons]
    nlinarith

/-- The cost of the search for a top element. -/
def cTop (n Co : ℕ) : ℕ := n * (Co + n)

lemma cost_topC {E : ℕ} {I : Finset (Fin n)} {Γ : Fin n → Vec n} (hΓ : ∀ i, Small E (Γ i))
    (hV : qV n a E ≤ V) : (topC O I Γ).cost ≤ cTop n Co := by
  unfold topC cTop
  have hlen : ((List.finRange n).filter (· ∈ I)).length ≤ n :=
    (List.length_filter_le _ _).trans (by simp)
  refine le_trans (cost_foldl_le _ (c := Co + n) ?_ _ _) ?_
  · intro acc j
    simp only [Costed.cost_bind]
    rcases acc.val with _ | y
    · simp
    · simp only [Costed.cost_bind, Costed.cost_pure, add_zero]
      have := cost_ltC O hlin (((hΓ j).sub (hΓ y)).mono
        (le_trans (by have := le_qV_quad n a E; nlinarith) hV))
      omega
  · simp only [Costed.cost_pure, zero_add]
    exact Nat.mul_le_mul_right _ hlen

/-! ### REDUCE -/

omit hlin in
lemma cost_anyC_le {α : Type} (l : List α) (p : α → Costed Bool) {c : ℕ} (hc : ∀ a, (p a).cost ≤ c) :
    (anyC l p).cost ≤ l.length * c := by
  induction l with
  | nil => simp [anyC]
  | cons x l ih =>
    simp only [anyC, Costed.cost_bind, Costed.cost_pure, List.length_cons]
    have := hc x
    nlinarith

/-- The cost of the T-test. -/
def cTpos (n Co : ℕ) : ℕ := 2 * n * n * n + n * (Co + 2 * n)

include hA in
lemma cost_tposC {E : ℕ} (S : Finset (Fin n)) (y : Fin n) {Γ : Fin n → Vec n} (hΓ : ∀ i, Small E (Γ i))
    (hV : qV n a E ≤ V) : (tposC O A S y Γ).cost ≤ cTpos n Co := by
  unfold tposC cTpos
  simp only [Costed.cost_bind, cost_tick]
  split_ifs
  · simp
  · have hlen : ((List.finRange n).filter fun σ => decide (σ ∈ S ∧ 0 < posR A Γ y σ)).length ≤ n :=
      (List.length_filter_le _ _).trans (by simp)
    have := cost_anyC_le ((List.finRange n).filter fun σ => decide (σ ∈ S ∧ 0 < posR A Γ y σ))
      (fun σ => do
        let s ← O.lin (posR A Γ y σ • Γ σ - Γ y)
        tick (2 * n)
        pure (decide (s ≠ SignType.neg))) (c := Co + 2 * n) (fun σ => by
      simp only [Costed.cost_bind, Costed.cost_pure, cost_tick]
      have hq : Small V (posR A Γ y σ • Γ σ - Γ y) := by
        have h1 : Small ((n * n * a * E * E) * E) (posR A Γ y σ • Γ σ) :=
          (hΓ σ).smul (bil_abs_le hA (hΓ y) (hΓ σ))
        refine (h1.sub (hΓ y)).mono (le_trans ?_ hV)
        exact le_qV_cube n a E
      have := hlin _ hq; omega)
    have h2 := Nat.mul_le_mul_right (Co + 2 * n) hlen
    omega

variable {cap : (Fin n → Vec n) → Bool} {E : ℕ} (hcapE : ∀ Γ, cap Γ = true → ∀ i, Small E (Γ i))

/-- The cost of a simulated block with fuel `f`. -/
def cSim (n Co f : ℕ) : ℕ := f * (cTpos n Co + 2 * n * n * n)

include hA hcapE in
lemma cost_simBlock (hV : qV n a E ≤ V) (S P : Finset (Fin n)) (y : Fin n) :
    ∀ (f : ℕ) (Γ : Fin n → Vec n), (simBlock O A cap S P y f Γ).cost ≤ cSim n Co f := by
  intro f
  induction f with
  | zero => intro Γ; simp [simBlock, cSim]
  | succ f ih =>
    intro Γ
    unfold simBlock
    split_ifs with hc
    · simp
    · have hcap : cap Γ = true := by simpa using hc
      have ht := cost_tposC O hlin hA S y (hcapE Γ hcap) hV
      have hX : cSim n Co (f + 1) = cSim n Co f + (cTpos n Co + 2 * n * n * n) := by
        unfold cSim; rw [Nat.succ_mul]
      simp only [Costed.cost_bind]
      split_ifs
      · simp only [Costed.cost_pure]; omega
      · rcases selC A P y Γ with _ | σ
        · simp only [Costed.cost_pure]; omega
        · simp only [Costed.cost_bind, cost_tick]
          have := ih (fireAt A Γ y σ)
          omega

omit hlin in
lemma simBlock_cap (S P : Finset (Fin n)) (y : Fin n) :
    ∀ (f : ℕ) (Γ : Fin n → Vec n), (simBlock O A cap S P y f Γ).val.2 = false →
      cap (simBlock O A cap S P y f Γ).val.1 = true := by
  intro f
  induction f with
  | zero => intro Γ h; simpa [simBlock] using h
  | succ f ih =>
    intro Γ h
    by_cases hc : cap Γ = true
    · have hc' : (!cap Γ) = false := by simp [hc]
      simp only [simBlock, hc', Bool.false_eq_true, if_false, Costed.val_bind] at h ⊢
      split_ifs at h ⊢ with ht
      rcases hs : selC A P y Γ with _ | σ
      · simp [hs] at h
      · simp only [hs, Costed.val_bind] at h ⊢
        exact ih _ h
    · have hc' : (!cap Γ) = true := by simpa using hc
      simp [simBlock, hc'] at h

omit hlin in
lemma psdCost_mono {r s : ℕ} (h : r ≤ s) : psdCost r ≤ psdCost s := by
  unfold psdCost; gcongr

/-- The cost of one macro of REDUCE. -/
def cRedStep (n Co Ca : ℕ) : ℕ :=
  cTpos n Co + 2 * n * n * n + psdCost n + cSim n Co ((n + 1) ^ 3 + 1) + Ca

variable {affM : (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)} {Ca : ℕ}
  (haffC : ∀ Γ P, cap Γ = true → (affM Γ P).cost ≤ Ca)

include hA hcapE haffC in
/-- **REDUCE costs at most `b · cRedStep`** with a budget of `b` macros, on every input. -/
lemma cost_reduceC_le (hV : qV n a E ≤ V) (S : Finset (Fin n)) (y : Fin n) :
    ∀ (b : ℕ) (P : Finset (Fin n)) (Γ : Fin n → Vec n) (k : ℕ),
      (reduceC O A affM cap S y b P Γ k).cost ≤ b * cRedStep n Co Ca := by
  have hS : S.card ≤ n := by simpa using Finset.card_le_univ S
  have hpsd := psdCost_mono hS
  have hsim : ∀ P' Γ', (simBlock O A cap S P' y ((S.card + 1) ^ 3 + 1) Γ').cost ≤
      cSim n Co ((n + 1) ^ 3 + 1) := fun P' Γ' => by
    refine (cost_simBlock O hlin hA hcapE hV S P' y _ Γ').trans ?_
    unfold cSim
    exact Nat.mul_le_mul_right _ (by gcongr)
  intro b
  induction b with
  | zero => intro P Γ k; simp [reduceC]
  | succ b ih =>
    intro P Γ k
    unfold reduceC
    split_ifs with hc
    · simp
    · have hcap : cap Γ = true := by simpa using hc
      have ht := cost_tposC O hlin hA S y (hcapE Γ hcap) hV
      have hX : (b + 1) * cRedStep n Co Ca = b * cRedStep n Co Ca + cRedStep n Co Ca := Nat.succ_mul _ _
      have hR : cRedStep n Co Ca = cTpos n Co + 2 * n * n * n + psdCost n + cSim n Co ((n + 1) ^ 3 + 1) + Ca :=
        rfl
      simp only [Costed.cost_bind]
      split_ifs
      · simp only [Costed.cost_pure]; omega
      · rcases selC A S y Γ with _ | i
        · simp only [Costed.cost_pure]; omega
        · simp only [Costed.cost_bind, cost_tick]
          split_ifs
          · simp only [Costed.cost_bind]
            have h1 := hsim (insert i P) (fireAt A Γ y i)
            set r := (simBlock O A cap S (insert i P) y ((S.card + 1) ^ 3 + 1) (fireAt A Γ y i)).val
              with hr
            by_cases hr2 : r.2 = true
            · simp only [hr2, if_true, Costed.cost_bind, Costed.cost_pure, Costed.val_pure, zero_add]
              have h3 := ih (insert i P) r.1 (k + 1)
              omega
            · simp only [hr2, Bool.false_eq_true, if_false, Costed.cost_bind]
              have h2 : (affM r.1 (insert i P)).cost ≤ Ca :=
                haffC _ _ (simBlock_cap O S (insert i P) y _ _ (by simpa using hr2))
              have h3 := ih (insert i P) (affM r.1 (insert i P)).val (k + 1)
              omega
          · have h3 := ih ∅ (fireAt A Γ y i) (k + 1)
            omega

/-! ### The main loop -/

omit hlin in
lemma K_add {K c d X Y : ℕ} (hc : c ≤ K) (hd : d ≤ K * X) (hXY : 1 + X ≤ Y) : c + d ≤ K * Y :=
  calc c + d ≤ K + K * X := add_le_add hc hd
    _ = K * (1 + X) := by ring
    _ ≤ K * Y := Nat.mul_le_mul_left K hXY

omit hlin in
lemma le_K_mul {K c X : ℕ} (hc : c ≤ K) (hX : 1 ≤ X) : c ≤ K * X :=
  hc.trans (Nat.le_mul_of_pos_right K hX)

omit hlin in
lemma K_add2 {K c d1 d3 X1 X3 Y : ℕ} (hc : c ≤ K) (h1 : d1 ≤ K * X1) (h3 : d3 ≤ K * X3)
    (hY : 1 + X1 + X3 ≤ Y) : c + d1 + d3 ≤ K * Y :=
  calc c + d1 + d3 ≤ K + K * X1 + K * X3 := add_le_add (add_le_add hc h1) h3
    _ = K * (1 + X1 + X3) := by ring
    _ ≤ K * Y := Nat.mul_le_mul_left K hY

omit hlin in
lemma ar_thick_any {b m : ℕ} (hb : b ≠ 0) : 1 + ((b - 1 + 1) * (m + 1) + m) ≤ (b + 1) * (m + 1) + m := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; nlinarith

omit hlin in
lemma ar_thick_succ {b m p : ℕ} (hp : p ≤ b - 1) (hb : b ≠ 0) :
    1 + ((b - 1 - p) * (m + 1) + m) ≤ (b - p) * (m + 1) + m := by
  obtain ⟨c, rfl⟩ : ∃ c, b = p + c + 1 := ⟨b - 1 - p, by omega⟩
  have h1 : p + c + 1 - 1 - p = c := by omega
  have h2 : p + c + 1 - p = c + 1 := by omega
  rw [h1, h2]; nlinarith

omit hlin in
lemma ar_ep0 (b m : ℕ) : 1 + ((b + 1) * (m + 1) + m) ≤ (b + 1) * (m + 1 + 1) + (m + 1) := by nlinarith

omit hlin in
lemma ar_ep1 {b b1 m : ℕ} (_h : b1 ≤ b) : 1 + ((b - b1) * (m + 1) + m) ≤ (b + 1) * (m + 1 + 1) + (m + 1) := by
  have : b - b1 ≤ b := Nat.sub_le b b1
  nlinarith

omit hlin in
lemma ar_ep2 {b b1 k m : ℕ} (h1 : b1 ≤ b) (h2 : k + 1 ≤ b1) :
    1 + ((b - b1) * (m + 1) + m) + ((b1 - k - 1 + 1) * (m + 1 + 1) + (m + 1)) ≤
      (b + 1) * (m + 1 + 1) + (m + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = b1 + d := ⟨b - b1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, b1 = k + 1 + e := ⟨b1 - k - 1, by omega⟩
  have h3 : k + 1 + e + d - (k + 1 + e) = d := by omega
  have h4 : k + 1 + e - k - 1 + 1 = e + 1 := by omega
  rw [h3, h4]; nlinarith

omit hlin in
lemma ar_ep3 {b b1 k m p : ℕ} (h1 : b1 ≤ b) (h2 : k + 1 ≤ b1) (h3 : p ≤ b1 - k - 1) :
    1 + ((b - b1) * (m + 1) + m) + ((b1 - k - 1 - p) * (m + 1 + 1) + (m + 1)) ≤
      (b - p) * (m + 1 + 1) + (m + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = b1 + d := ⟨b - b1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, b1 = k + 1 + p + e := ⟨b1 - k - 1 - p, by omega⟩
  have h4 : k + 1 + p + e + d - (k + 1 + p + e) = d := by omega
  have h5 : k + 1 + p + e - k - 1 - p = e := by omega
  have h6 : k + 1 + p + e + d - p = k + 1 + e + d := by omega
  rw [h4, h5, h6]; nlinarith

/-- The cost of one iteration of the main loop, including a whole reduction. -/
def cIter (n Co E Ca Ub : ℕ) : ℕ :=
  n * n * n + cFind n Co E + cMac n Co E + cTop n Co + (Ub + 1) * cRedStep n Co Ca

include hquad hA hcapE in
/-- **The cost of the main loop on every input.** With budget `b` on `I`, the loop costs at most
`cIter · ((b + 1)(|I| + 1) + |I|)`; when it returns with `b'` budget left, at most
`cIter · ((b − b')(|I| + 1) + |I|)`. -/
theorem cost_accelC_le {affA : Finset (Fin n) → Fin n → (Fin n → Vec n) → Finset (Fin n) → Costed (Fin n → Vec n)}
    (haffA : ∀ S y Γ P, cap Γ = true → (affA S y Γ P).cost ≤ Ca) (hV : qV n a E ≤ V) (Ub : ℕ) :
    ∀ (budget : ℕ) (I : Finset (Fin n)) (Γ : Fin n → Vec n),
      (accelC O A affA cap E Ub budget I Γ).cost ≤
          cIter n Co E Ca Ub * ((budget + 1) * (I.card + 1) + I.card) ∧
        ∀ p, (accelC O A affA cap E Ub budget I Γ).val = some p →
          (accelC O A affA cap E Ub budget I Γ).cost ≤
            cIter n Co E Ca Ub * ((budget - p.1.2) * (I.card + 1) + I.card) := by
  set K := cIter n Co E Ca Ub with hK
  intro budget
  induction budget using Nat.strong_induction_on with
  | _ b ihb =>
  intro I
  induction hI : I.card using Nat.strong_induction_on generalizing I with
  | _ m ihI =>
  intro Γ
  rw [accelC.eq_1]
  split_ifs with h0 hb hc <;> try (simp; done)
  have hcap : cap Γ = true := by simpa using hc
  have hΓ := hcapE Γ hcap
  have hfind := cost_findThickC O hlin hquad hA (I := I) hΓ hV
  have htop := cost_topC O hlin (I := I) hΓ hV
  have hX1 : 1 ≤ (b + 1) * (m + 1) + m := by nlinarith
  have hK0 : n * n * n + ((findThickC O A E I Γ).cost + (topC O I Γ).cost) ≤ K := by
    simp only [hK, cIter]; omega
  simp only [Costed.cost_bind, Costed.val_bind, cost_tick]
  rcases hth : (findThickC O A E I Γ).val with _ | ⟨i, j⟩
  · -- an episode
    dsimp only
    simp only [Costed.cost_bind, Costed.val_bind]
    rcases hto : (topC O I Γ).val with _ | y
    · simp only [Costed.cost_pure, Costed.val_pure, add_zero]
      exact ⟨le_K_mul hK0 hX1, fun p hp => by simp at hp⟩
    dsimp only
    split_ifs with hy
    swap
    · simp only [Costed.cost_pure, add_zero]
      exact ⟨le_K_mul hK0 hX1, fun p hp => by simp at hp⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := Finset.card_pos.2 ⟨y, hy⟩; omega⟩
    have hcard : (I.erase y).card = m' := by rw [Finset.card_erase_of_mem hy, hI]; rfl
    obtain ⟨hany1, hsucc1⟩ := ihI m' (by omega) (I.erase y) hcard Γ
    simp only [Costed.cost_bind, Costed.val_bind]
    rcases hr1 : (accelC O A affA cap E Ub b (I.erase y) Γ).val with _ | ⟨⟨Γ1, b1⟩, hb1⟩
    · refine ⟨?_, fun p hp => by simp at hp⟩
      simp only [Costed.cost_pure, add_zero]
      have := K_add (c := n * n * n + ((findThickC O A E I Γ).cost + (topC O I Γ).cost)) (by omega) hany1
        (ar_ep0 b m')
      omega
    have hs1 := hsucc1 _ hr1
    have hb1' : b1 ≤ b := hb1
    dsimp only
    simp only [Costed.cost_bind, Costed.val_bind]
    have hred := cost_reduceC_le O hlin hA hcapE (haffA (I.erase y) y) hV (I.erase y) y (Ub + 1) ∅ Γ1 0
    have hc1 : n * n * n + ((findThickC O A E I Γ).cost + (topC O I Γ).cost) +
        (reduceC O A (affA (I.erase y) y) cap (I.erase y) y (Ub + 1) ∅ Γ1 0).cost ≤ K := by
      simp only [hK, cIter]; omega
    rcases hr2 : (reduceC O A (affA (I.erase y) y) cap (I.erase y) y (Ub + 1) ∅ Γ1 0).val with _ | ⟨Γ2, k⟩
    · refine ⟨?_, fun p hp => by simp at hp⟩
      simp only [Costed.cost_pure, add_zero]
      have := K_add hc1 hs1 (ar_ep1 hb1')
      omega
    dsimp only
    split_ifs with hk
    swap
    · refine ⟨?_, fun p hp => by simp at hp⟩
      simp only [Costed.cost_pure, add_zero]
      have := K_add hc1 hs1 (ar_ep1 hb1')
      omega
    obtain ⟨hany3, hsucc3⟩ := ihb (b1 - k - 1) (by omega) I Γ2
    rw [hI] at hany3 hsucc3
    simp only [Costed.cost_bind, Costed.cost_pure, add_zero]
    refine ⟨?_, fun p hp => ?_⟩
    · have := K_add2 hc1 hs1 hany3 (ar_ep2 hb1' hk)
      omega
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
      have hq2 : q.1.2 ≤ b1 - k - 1 := q.2
      have := K_add2 hc1 hs1 (hsucc3 q hq) (ar_ep3 hb1' hk hq2)
      simp only
      omega
  · -- a thick macro-move
    dsimp only
    have hmac := cost_macroNewC O hlin hA (hΓ i) (hΓ j) hV
    have hc0 : n * n * n + (findThickC O A E I Γ).cost + (macroNewC O A E (Γ i) (Γ j)).cost ≤ K := by
      simp only [hK, cIter]; omega
    simp only [Costed.cost_bind, Costed.val_bind, Costed.cost_pure, Costed.val_pure, add_zero]
    obtain ⟨hany, hsucc⟩ := ihb (b - 1) (by omega) I
      (Function.update (Function.update Γ i (macroNewC O A E (Γ i) (Γ j)).val.1) j
        (macroNewC O A E (Γ i) (Γ j)).val.2)
    rw [hI] at hany hsucc
    refine ⟨?_, fun p hp => ?_⟩
    · have := K_add hc0 hany (ar_thick_any hb)
      omega
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
      have hq2 : q.1.2 ≤ b - 1 := q.2
      have := K_add hc0 (hsucc q hq) (ar_thick_succ hq2 hb)
      simp only
      omega

end Accel

end QuiverMutation

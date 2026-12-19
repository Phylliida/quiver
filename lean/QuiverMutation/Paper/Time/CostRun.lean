import QuiverMutation.Paper.Time.Bill

/-!
# The costed implementation of Algorithm 8.1 (`algMainCB mb`)

The programs below compute the values of `Paper/Time/Run.lean` (`runV`, `algV`, `algMainV`) and charge the costs
of `Paper/Time/Bill.lean`:

* `hvalC` (Horner at the grid points, charged at the actual operand sizes), `VatC`, `bisectC`, `pprsC`,
  `sturmSeqC`, `rootLoC` (step 3, isolation and simplicity test);
* `runCB mb row B`: steps 1 and 3–6 (step 6: the procedure `row` on each trial row with no zero entry);
* `algCB mb row B`: step 2 (the leaf quivers when `S` is positive semidefinite);
* `componentsCB mb row n B`: Algorithm 8.1 on each connected component (§8.1);
* `algMainCB mb`: with `row = runCheckCB mb` (Algorithm 5.2 and the check of step 6, PAPG/PAPH);
  `algMainC = algMainCB mulBill`.

`*_val` lemmas: the values are those of `Run.lean`, hence correct (`algMainCB_val`).
-/

namespace QuiverMutation.Paper

open Matrix Polynomial LPoly Costed

variable {n m : ℕ}

/-! ### Generic combinators -/

/-- Map with costs. -/
def mapCo {α β : Type} (f : α → Costed β) : List α → Costed (List β)
  | [] => pure []
  | a :: l => do
    let b ← f a
    let r ← mapCo f l
    pure (b :: r)

lemma mapCo_val {α β : Type} (f : α → Costed β) : ∀ l : List α, (mapCo f l).val = l.map fun a => (f a).val
  | [] => rfl
  | a :: l => by simp [mapCo, mapCo_val f l]

lemma mapCo_cost {α β : Type} (f : α → Costed β) : ∀ l : List α,
    (mapCo f l).cost = (l.map fun a => (f a).cost).sum
  | [] => rfl
  | a :: l => by simp [mapCo, mapCo_cost f l]

/-- `l.any p`, running every test. -/
def anyCo {α : Type} (l : List α) (p : α → Costed Bool) : Costed Bool := do
  let r ← mapCo p l
  pure (r.any id)

lemma anyCo_val {α : Type} (l : List α) (p : α → Costed Bool) : (anyCo l p).val = l.any fun a => (p a).val := by
  simp [anyCo, mapCo_val, List.any_map]

lemma anyCo_cost {α : Type} (l : List α) (p : α → Costed Bool) :
    (anyCo l p).cost = (l.map fun a => (p a).cost).sum := by
  simp [anyCo, mapCo_cost]

/-! ### Step 3: Sturm sequences and bisection -/

/-- Horner's rule for `hval`, charged at the actual sizes. -/
def hvalC (mb : ℕ → ℕ → ℕ) (N : ℤ) (P : ℕ) : List ℤ → Costed ℤ
  | [] => pure 0
  | c :: l => do
    let h ← hvalC mb N P l
    tick (mb (Nat.size N.natAbs + 1) (Nat.size h.natAbs + 1) +
      2 * (Nat.size c.natAbs + P * l.length + Nat.size N.natAbs + Nat.size h.natAbs + 2))
    pure (c * 2 ^ (P * l.length) + N * h)

lemma hvalC_val (mb : ℕ → ℕ → ℕ) (N : ℤ) (P : ℕ) : ∀ l : List ℤ, (hvalC mb N P l).val = hval N P l
  | [] => rfl
  | c :: l => by simp [hvalC, hval, hvalC_val mb N P l]

/-- The sign variations at the grid point `x(b)`. -/
def VatC (mb : ℕ → ℕ → ℕ) (ss : List (List ℤ)) (P b : ℕ) : Costed ℕ := do
  tick (P + Nat.size b + 3)
  let hs ← mapCo (hvalC mb (gridN P b) P) ss
  tick (ss.length + 1)
  pure (Sturm.svar (hs.map sgnI))

lemma VatC_val (mb : ℕ → ℕ → ℕ) (ss : List (List ℤ)) (P b : ℕ) : (VatC mb ss P b).val = Vat ss P b := by
  simp [VatC, Vat, mapCo_val, hvalC_val, List.map_map, Function.comp_def]

/-- The bisection (costed). -/
def bisectC (mb : ℕ → ℕ → ℕ) (ss : List (List ℤ)) (P : ℕ) : ℕ → ℕ → ℕ → ℕ → Costed (ℕ × ℕ)
  | 0, lo, hi, _ => pure (lo, hi)
  | f + 1, lo, hi, vhi => do
    tick (Nat.size hi + Nat.size lo + 2)
    if hi ≤ lo + 1 then pure (lo, hi) else do
      let vm ← VatC mb ss P ((lo + hi) / 2)
      if vhi < vm then bisectC mb ss P f ((lo + hi) / 2) hi vhi
      else bisectC mb ss P f lo ((lo + hi) / 2) vm

lemma bisectC_val (mb : ℕ → ℕ → ℕ) (ss : List (List ℤ)) (P : ℕ) :
    ∀ (f lo hi vhi : ℕ), (bisectC mb ss P f lo hi vhi).val = bisect ss P f lo hi vhi
  | 0, lo, hi, vhi => rfl
  | f + 1, lo, hi, vhi => by
    by_cases h1 : hi ≤ lo + 1
    · simp [bisectC, bisect, h1]
    · by_cases h2 : vhi < Vat ss P ((lo + hi) / 2)
      · simp [bisectC, bisect, h1, h2, VatC_val, bisectC_val mb ss P f]
      · simp [bisectC, bisect, h1, h2, VatC_val, bisectC_val mb ss P f]

/-- The primitive Sturm sequence (costed). -/
def pprsC (mb : ℕ → ℕ → ℕ) : ℕ → List ℤ → List ℤ → Costed (List (List ℤ))
  | 0, a, _ => pure [a]
  | f + 1, a, b => do
    tick (b.length + 1)
    if trim b = [] then pure [a] else do
      tick (nextRemBill mb a.length b.length (maxBits a) (maxBits b))
      let r ← pprsC mb f b (nextRem a b)
      pure (a :: r)

lemma pprsC_val (mb : ℕ → ℕ → ℕ) : ∀ (f : ℕ) (a b : List ℤ), (pprsC mb f a b).val = pprs f a b
  | 0, a, b => rfl
  | f + 1, a, b => by
    simp only [pprsC, pprs, val_bind, val_tick]
    split_ifs
    · rfl
    · simp [pprsC_val mb f]

/-- The Sturm sequence of `F` (costed). -/
def sturmSeqC (mb : ℕ → ℕ → ℕ) (F : List ℤ) : Costed (List (List ℤ)) := do
  tick (derivBill mb F.length (maxBits F) + F.length + 1)
  pprsC mb (trim F).length F (Dyadic.derivL F)

lemma sturmSeqC_val (mb : ℕ → ℕ → ℕ) (F : List ℤ) : (sturmSeqC mb F).val = sturmSeq F := by
  simp [sturmSeqC, sturmSeq, pprsC_val]

/-- **Step 3 (costed)**: isolation of the largest real root and the simplicity test. -/
def rootLoC (mb : ℕ → ℕ → ℕ) (F : List ℤ) (P : ℕ) : Costed (Option ℕ) := do
  let ss ← sturmSeqC mb F
  tick (F.length * (maxBits F + 1) + P + Nat.size (bTop F P) + 2)
  let v0 ← VatC mb ss P 0
  let vB ← VatC mb ss P (bTop F P)
  if v0 ≤ vB then pure none else do
    let r ← bisectC mb ss P (Nat.size (bTop F P)) 0 (bTop F P) vB
    let sg ← sturmSeqC mb (gcdL F)
    let a ← VatC mb sg P r.1
    let b ← VatC mb sg P r.2
    pure (if a = b then some r.1 else none)

lemma rootLoC_val (mb : ℕ → ℕ → ℕ) (F : List ℤ) (P : ℕ) : (rootLoC mb F P).val = rootLo F P := by
  simp only [rootLoC, rootLo, isoPair, val_bind, val_tick, sturmSeqC_val, VatC_val]
  split_ifs <;> simp [bisectC_val, sturmSeqC_val, VatC_val, *]

/-! ### Steps 1 and 3–6 -/

/-- The bit length of `β`. -/
def sB' (B : Mat n) : ℕ := Nat.size (betaB B)

/-- The bit length of `𝓗^{4n+8}`. -/
def SPB (n β : ℕ) : ℕ := Nat.size (Hn n β ^ (4 * n + 8))

/-- Step 6 (costed): for each `j = 1, …, n + 1` with `w_j` free of zeros, the procedure `row`. -/
def step6C (row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool) (U : Mat (m + 1)) (θ t Mq : ℚ) : Costed Bool :=
  anyCo (List.range' 1 (m + 2)) fun j => do
    tick ((m + 1) * (maxBits (List.ofFn (trialQ U θ t Mq j)) + 1))
    if (List.finRange (m + 1)).all (fun i => decide (trialQ U θ t Mq j i ≠ 0)) then row U (trialQ U θ t Mq j)
    else pure false

lemma step6C_val (D : DescOps) (U : Mat (m + 1)) (θ t Mq : ℚ) :
    (step6C D.row U θ t Mq).val = step6V D U θ t Mq := by
  simp only [step6C, anyCo_val, step6V, val_bind, val_tick]
  congr 1; funext j
  cases hc : (List.finRange (m + 1)).all (fun i => decide (trialQ U θ t Mq j i ≠ 0)) <;> simp [hc]

/-- **Steps 1 and 3–6 of Algorithm 8.1 (costed)**, with the procedure `row` for step 6. -/
def runCB (mb : ℕ → ℕ → ℕ) (row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool) (B : Mat (m + 1)) : Costed Bool := do
  tick (fBill mb (m + 1) (sB' B))
  if fCheck B = false then pure false else do
  tick (precBill mb (m + 1) (betaB B))
  let lo? ← rootLoC mb (fList B) (PB B)
  match lo? with
  | none => pure false
  | some lo => do
    tick (adjBill mb (m + 1) (sB' B) (PB B) (Nat.size (gridN (PB B) lo).natAbs) (SPB (m + 1) (betaB B)))
    match colQ (thB B) (adjMQ B (tB B lo)) with
    | none => pure false
    | some c =>
      if (List.finRange (m + 1)).any (fun i => decide (sgnQ (thB B) (adjMQ B (tB B lo) i c) = 0)) then
        pure false
      else do
      tick (orderBill mb (m + 1) (sB' B))
      match topoOrd (relZ B (sB B lo c)) with
      | none => pure false
      | some o => do
        tick (detCheckBill mb (m + 1) (sB' B) (maxBits (fList B)))
        if detCheck (companionAt B o) (fList B) = false then pure false else do
        tick (step5Bill mb (m + 1) (sB' B) (PB B) (Nat.size (gridN (PB B) lo).natAbs) (SPB (m + 1) (betaB B)))
        if step5Q (companionAt B o) (thB B) (tB B lo) = false then pure false else do
        tick (trialBill mb (m + 1) (sB' B) (PB B) (Nat.size (gridN (PB B) lo).natAbs) (SPB (m + 1) (betaB B)))
        step6C row (companionAt B o) (thB B) (tB B lo) (Mn (m + 1) (betaB B))

/-- What a yes of the costed run means (as for `runV`, `runV_eq_true`). -/
theorem runCB_eq_true {mb : ℕ → ℕ → ℕ} {D : DescOps} {B : Mat (m + 1)} : (runCB mb D.row B).val = true ↔
    fCheck B = true ∧ ∃ lo c o, rootLo (fList B) (PB B) = some lo ∧ colQ (thB B) (adjMQ B (tB B lo)) = some c ∧
      (∀ i, sgnQ (thB B) (adjMQ B (tB B lo) i c) ≠ 0) ∧ topoOrd (relZ B (sB B lo c)) = some o ∧
      detCheck (companionAt B o) (fList B) = true ∧ step5Q (companionAt B o) (thB B) (tB B lo) = true ∧
      step6V D (companionAt B o) (thB B) (tB B lo) (Mn (m + 1) (betaB B)) = true := by
  constructor
  · intro h
    unfold runCB at h
    simp only [val_bind, val_tick] at h
    split_ifs at h with h1
    refine ⟨by simpa using h1, ?_⟩
    simp only [val_bind, val_tick, rootLoC_val] at h
    split at h
    · simp at h
    · rename_i lo hlo
      simp only [val_bind, val_tick] at h
      split at h
      · simp at h
      · rename_i c hc
        split_ifs at h with h2
        simp only [val_bind, val_tick] at h
        split at h
        · simp at h
        · rename_i o ho
          simp only [val_bind, val_tick] at h
          split_ifs at h with h3 h4
          simp only [val_bind, val_tick, step6C_val] at h
          refine ⟨lo, c, o, hlo, hc, fun i => ?_, ho, by simpa using h3, by simpa using h4, h⟩
          intro h0
          apply h2
          rw [List.any_eq_true]
          exact ⟨i, List.mem_finRange i, by simpa using h0⟩
  · rintro ⟨h1, lo, c, o, hlo, hc, hz, ho, h3, h4, h5⟩
    unfold runCB
    simp only [val_bind, val_tick]
    rw [if_neg (by simpa using h1)]
    simp only [val_bind, val_tick, rootLoC_val, hlo, hc]
    rw [if_neg (by
      rw [List.any_eq_true]; rintro ⟨i, -, hi⟩; exact hz i (by simpa using hi))]
    simp only [val_bind, val_tick, ho]
    rw [if_neg (by simpa using h3)]
    simp only [val_bind, val_tick]
    rw [if_neg (by simpa using h4)]
    simp only [val_bind, val_tick, step6C_val]
    exact h5

/-- **The costed run computes `runV`.** -/
theorem runCB_val (mb : ℕ → ℕ → ℕ) (D : DescOps) (B : Mat (m + 1)) : (runCB mb D.row B).val = runV D B := by
  rw [Bool.eq_iff_iff, runCB_eq_true, runV_eq_true]

/-! ### Step 2 and the components -/

/-- **Algorithm 8.1 (costed)**: the semidefiniteness test of step 2, then the leaf runs or the run on `B`. -/
def algCB (mb : ℕ → ℕ → ℕ) (row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool) (B : Mat (m + 1)) : Costed Bool := do
  tick (psdBill mb (m + 1) (sB' B))
  if PSD.psdQ (m + 1) (smatQ B) then anyCo (List.finRange (m + 1)) fun v => runCB mb row (leaf B v)
  else runCB mb row B

theorem algCB_val (mb : ℕ → ℕ → ℕ) (D : DescOps) (B : Mat (m + 1)) : (algCB mb D.row B).val = algV D B := by
  unfold algCB algV
  simp only [val_bind, val_tick]
  split_ifs
  · simp [anyCo_val, runCB_val]
  · exact runCB_val mb D B

/-- Algorithm 8.1 on a connected quiver (costed); quivers with at most one vertex are acyclic. -/
def algConnCB (mb : ℕ → ℕ → ℕ) (row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool) : ∀ {k : ℕ}, Mat k → Costed Bool
  | 0, _ => pure true
  | 1, _ => pure true
  | _ + 2, B => algCB mb row B

lemma algConnCB_val (mb : ℕ → ℕ → ℕ) (D : DescOps) : ∀ {k : ℕ} (B : Mat k), (algConnCB mb D.row B).val = algConnV D B
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, B => algCB_val mb D B

/-- **Algorithm 8.1 on each connected component (costed)** (§8.1): split off the component of vertex `0`, decide
it, and recurse on the rest. -/
def componentsCB (mb : ℕ → ℕ → ℕ) (row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool) : (n : ℕ) → Mat n → Costed Bool
  | 0, _ => pure true
  | n + 1, B => do
    tick (splitBill (n + 1) (sB' B))
    let y ← algConnCB mb row (Comp.subM B (Comp.closure B 0))
    if y then componentsCB mb row _ (Comp.subM B (Comp.closure B 0)ᶜ) else pure false
termination_by n => n
decreasing_by exact Comp.length_compl_lt B

theorem componentsCB_val (mb : ℕ → ℕ → ℕ) (D : DescOps) :
    ∀ (n : ℕ) (B : Mat n), (componentsCB mb D.row n B).val = Dyadic.decideCompD (algConnV D) n B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B
    cases n with
    | zero => rw [componentsCB, Dyadic.decideCompD]; rfl
    | succ n =>
      rw [componentsCB, Dyadic.decideCompD]
      simp only [val_bind, val_tick, algConnCB_val]
      cases algConnV D (Comp.subM B (Comp.closure B 0)) with
      | false => rfl
      | true => exact ih _ (Comp.length_compl_lt B) _

/-- The descent of step 6 with bill `mb` (PAPG's `runCheckCB`), as a `DescOps`. -/
def descOpsB (mb : ℕ → ℕ → ℕ) : DescOps where
  row := runCheckCB mb
  row_val := fun hU hw => runCheckCB_val hU hw mb

/-- **The algorithm of Theorem 1.1 with multiplication bill `mb`**: Algorithm 8.1 (with Algorithm 5.2 in step 6) on
each connected component. -/
def algMainCB (mb : ℕ → ℕ → ℕ) (B : Mat n) : Costed Bool := componentsCB mb (runCheckCB mb) n B

/-- **The algorithm of Theorem 1.1, schoolbook bill** (Theorem 8.3). -/
def algMainC (B : Mat n) : Costed Bool := algMainCB mulBill B

/-- **Algorithm 8.1 on a connected quiver, schoolbook bill.** -/
def algC (B : Mat (m + 1)) : Costed Bool := algCB mulBill (runCheckCB mulBill) B

theorem algMainCB_eq (mb : ℕ → ℕ → ℕ) (B : Mat n) :
    (algMainCB mb B).val = algMainV (descOpsB mb) B :=
  componentsCB_val mb (descOpsB mb) n B

/-- **Correctness of the costed algorithm**, for every multiplication bill. -/
theorem algMainCB_val (mb : ℕ → ℕ → ℕ) {B : Mat n} (hB : IsSkew B) :
    (algMainCB mb B).val = true ↔ MutationAcyclic B := by
  rw [algMainCB_eq]; exact algMainV_iff _ hB

/-- **Correctness of `algMainC`** (the algorithm of Theorem 1.1 and Theorem 8.3). -/
theorem algMainC_val {B : Mat n} (hB : IsSkew B) : (algMainC B).val = true ↔ MutationAcyclic B :=
  algMainCB_val mulBill hB

/-- **Correctness of `algC`** on connected quivers. -/
theorem algC_val {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) :
    (algC B).val = true ↔ MutationAcyclic B := by
  have h : (algC B).val = algV (descOpsB mulBill) B := algCB_val mulBill (descOpsB mulBill) B
  rw [h]; exact algV_iff _ hB hconn

/-- **`algC` is Algorithm 8.1**: on connected quivers it gives the answer of `alg81` for every admissible choice. -/
theorem algC_eq_alg81 (C : Choices) {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) :
    (algC B).val = alg81 C B := by
  rw [Bool.eq_iff_iff, algC_val hB hconn, thm_8_2 C hB hconn]

end QuiverMutation.Paper

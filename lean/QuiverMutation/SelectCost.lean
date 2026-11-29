import QuiverMutation.DecideWildCost

/-!
# The costed SELECT stage

`candidatesC B' : Costed (List (Equiv.Perm (Fin n)))` computes `candidates B'` (`val_candidatesC`) with a step
counter, in the tick convention of `DecideCost.lean` (unit-cost integer RAM: one tick per arithmetic operation or
comparison, a `tick k` next to a computation of at most `k` naive steps, loops whose length depends on the data written
as loops of the monad). The exact signs are charged `Exact.signCost` (as in `Exact.rawOracle`), Berkowitz and the
adjugate data by the bit costs of `LinAlg.berkC` / `LinAlg.adjC`.

Main results (standard axioms only), `s = Nat.size (maxAbs B')`:
* `val_candidatesC : (candidatesC B').val = candidates B'`;
* `cost_candidatesC_le : (candidatesC B').cost ≤ SelP n s`, with `SelP = lamP + psP + extP` explicit, and
  `cost_candidatesC_le_monomial : (candidatesC B').cost ≤ 2¹⁹ (n+1)¹⁸ (s+1)³` (`SelP_le`);
* `select_bits`: every integer handled has absolute value `≤ 2^(SelBits n s)`, `SelBits n s = 4 (n+1)³ (s+1)`, so at
  most `SelBits n s + 1` bits (`bits_le_SelBits`);
* `val_decidePWS`, `cost_decidePWS_le`: `decidePW` with SELECT charged costs `≤ SelP n s + costW n β`.

The pieces:
* **Closed-walk targets** (`cwTgtC`, `cwTgtC_spec`): the recursion of `cwTgt`, one `tick (nodeC L)` per node. A split
  at a repeated vertex gives walks of `L₁ + L₂ = L` vertices (`L₁, L₂ ≥ 1`), a split at a chord `L₁ + L₂ = L + 2`
  (`L₁, L₂ ≥ 3`); so the recursion has at most `L³ + 1` nodes (`dup_ineq`, `chord_ineq`), all on walks of at most
  `L` vertices (each child is shorter, so the depth is `< L`), and `|cwTgt| ≤ L − 2`. The walks of `κ` have at most
  `2n + 1` vertices (`walk_length_le`), so `|κ| ≤ 2n` (`kapC_spec`).
* **Bellman–Ford** (`bfIterC`, a loop of the monad): `|windW| ≤ wB n = (n+1)(2n+1)` hence the fuel
  `bfFuel w ≤ fuelB n = 2n⁴ wB n` (`bfFuel_le`): polynomial in `n` alone. The vectors after `t` rounds lie in
  `[−t·W, 0]` (`bfRound_iter_bounds`) and the loop ends at one of them (`bfIter_eq_iter`).
* **Exact Perron signs** (`perronSignC`): `Φ`, `berkC`, `adjC`, `rowS Φ`, `n²` signs for the good row and `n` signs for
  `z`. Each query polynomial has length `≤ n` and norm `≤ 2^(cZ n s)` (`adjEntry_lnorm`, `zPoly_lnorm`,
  `abs_companionInv_le`), and `rowS Φ ≤ Sb n β ≤ 2^(aS n s)`; `Exact.signCost_le` and `signCostB_le_sigB` bound each
  charge by `sigP n s`.
-/

namespace QuiverMutation

namespace SelC

open Matrix Costed Sel

variable {n : ℕ}

/-! ### Generic helpers -/

/-- A tuple of costed values, all computed. -/
def tupG {α : Type} (f : Fin n → Costed α) : Costed (Fin n → α) :=
  ⟨fun a => (f a).val, ∑ a, (f a).cost⟩

@[simp] lemma val_tupG {α : Type} (f : Fin n → Costed α) : (tupG f).val = fun a => (f a).val := rfl

lemma cost_tupG_le {α : Type} (f : Fin n → Costed α) {c : ℕ} (h : ∀ a, (f a).cost ≤ c) :
    (tupG f).cost ≤ n * c := by
  unfold tupG
  calc ∑ a, (f a).cost ≤ ∑ _a : Fin n, c := Finset.sum_le_sum fun a _ => h a
    _ = n * c := by simp

/-! ### The closed-walk targets -/

/-- Steps of one node of the closed-walk recursion on a walk of `L` vertices. `findDup` and `findChord`
enumerate the `≤ L` decompositions `A ++ x :: R` and, for each, the `≤ L` decompositions of `R`, building lists of
length `≤ L`: `≤ 2(L + 1)³` steps each, with one vertex comparison resp. one index test, two emptiness tests and one
sign test per pair; `windTarget` tests `2L` signs; the two new walks have `≤ L + 2` cells. -/
def nodeC (L : ℕ) : ℕ := 8 * (L + 1) ^ 3

/-- The bound for the whole recursion on a walk of `L` vertices: at most `L³ + 1` nodes, each on a walk of at most
`L` vertices. -/
def cwB (L : ℕ) : ℕ := (L ^ 3 + 1) * nodeC L

-- the match hypotheses `hd`, `hc` are used in the termination proof
set_option linter.unusedVariables false in
/-- **`cwTgt` with steps**: the same recursion, one `tick (nodeC L)` per node. -/
def cwTgtC (B : Mat n) : List (Fin n) → Fin n → Costed ℤ
  | [], _ => pure 0
  | t :: T', v0 =>
    tick (nodeC (T'.length + 1)) >>= fun _ =>
    match hd : findDup (t :: T') with
    | some (A, M, Z, x) =>
      cwTgtC B (M ++ [x]) x >>= fun a => cwTgtC B (A ++ x :: Z) v0 >>= fun b => pure (a + b)
    | none =>
      if T'.length < 2 then pure 0 else
      match hc : findChord B (t :: T') with
      | some (A, M, Z, a, b) =>
        cwTgtC B (M ++ [b, a]) a >>= fun c1 => cwTgtC B (A ++ a :: b :: Z) v0 >>= fun c2 => pure (c1 + c2)
      | none => pure (windTarget B (fun i : Fin (T'.length + 1) => (t :: T').get i))
termination_by T _ => T.length
decreasing_by
  · have h := congrArg List.length (findDup_some hd)
    simp only [List.length_cons, List.length_append, List.length_nil] at h ⊢; omega
  · have h := congrArg List.length (findDup_some hd)
    simp only [List.length_cons, List.length_append] at h ⊢; omega
  · obtain ⟨h0, -, hAZ, -⟩ := findChord_some hc
    have h := congrArg List.length h0
    have hAZ' : 1 ≤ A.length + Z.length := by
      rcases hAZ with h' | h'
      · have := List.length_pos_iff.2 h'; omega
      · have := List.length_pos_iff.2 h'; omega
    simp only [List.length_cons, List.length_append, List.length_nil] at h ⊢; omega
  · obtain ⟨h0, hM, -, -⟩ := findChord_some hc
    have h := congrArg List.length h0
    have := List.length_pos_iff.2 hM
    simp only [List.length_cons, List.length_append] at h ⊢; omega

lemma nodeC_mono {a b : ℕ} (h : a ≤ b) : nodeC a ≤ nodeC b := by
  unfold nodeC; gcongr

lemma abs_windTarget_le (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : |windTarget B w| ≤ 1 := by
  unfold windTarget; split_ifs <;> simp

/-- The node count inequality for a split at a repeated vertex. -/
lemma dup_ineq (L1 L2 : ℕ) (h1 : 1 ≤ L1) (h2 : 1 ≤ L2) :
    1 + (L1 ^ 3 + 1) + (L2 ^ 3 + 1) ≤ (L1 + L2) ^ 3 + 1 := by
  have : 1 ≤ L1 * L2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e : (L1 + L2) ^ 3 = L1 ^ 3 + L2 ^ 3 + 3 * (L1 * L2) * (L1 + L2) := by ring
  rw [e]; nlinarith

/-- The node count inequality for a split at a chord. -/
lemma chord_ineq (a b : ℕ) :
    1 + ((a + 3) ^ 3 + 1) + ((b + 3) ^ 3 + 1) ≤ (a + b + 4) ^ 3 + 1 := by
  have e : (a + b + 4) ^ 3 = (a + 3) ^ 3 + (b + 3) ^ 3 + (3 * a ^ 2 * b + 3 * a * b ^ 2 + 3 * a ^ 2 +
      3 * b ^ 2 + 24 * a * b + 21 * a + 21 * b + 10) := by ring
  rw [e]; omega


/-! #### Equations of `cwTgt` -/

lemma cwTgt_dup (B : Mat n) {t v0 x : Fin n} {T' A M Z : List (Fin n)}
    (h : findDup (t :: T') = some (A, M, Z, x)) :
    cwTgt B (t :: T') v0 = cwTgt B (M ++ [x]) x + cwTgt B (A ++ x :: Z) v0 := by
  rw [cwTgt]
  split
  · rename_i A' M' Z' x' h'
    rw [h] at h'
    simp only [Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
    rfl
  · rename_i h'; rw [h] at h'; cases h'

lemma cwTgt_short (B : Mat n) {t v0 : Fin n} {T' : List (Fin n)} (h : findDup (t :: T') = none)
    (hT : T'.length < 2) : cwTgt B (t :: T') v0 = 0 := by
  rw [cwTgt]
  split
  · rename_i A' M' Z' x' h'; rw [h] at h'; cases h'
  · rw [if_pos hT]

lemma cwTgt_chord (B : Mat n) {t v0 a b : Fin n} {T' A M Z : List (Fin n)} (h : findDup (t :: T') = none)
    (hT : ¬ T'.length < 2) (hc : findChord B (t :: T') = some (A, M, Z, a, b)) :
    cwTgt B (t :: T') v0 = cwTgt B (M ++ [b, a]) a + cwTgt B (A ++ a :: b :: Z) v0 := by
  rw [cwTgt]
  split
  · rename_i A' M' Z' x' h'; rw [h] at h'; cases h'
  · rw [if_neg hT]
    split
    · rename_i A' M' Z' a' b' h'
      rw [hc] at h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h'
      rfl
    · rename_i h'; rw [hc] at h'; cases h'

lemma cwTgt_leaf (B : Mat n) {t v0 : Fin n} {T' : List (Fin n)} (h : findDup (t :: T') = none)
    (hT : ¬ T'.length < 2) (hc : findChord B (t :: T') = none) :
    cwTgt B (t :: T') v0 = windTarget B (fun i : Fin (T'.length + 1) => (t :: T').get i) := by
  rw [cwTgt]
  split
  · rename_i A' M' Z' x' h'; rw [h] at h'; cases h'
  · rw [if_neg hT]
    split
    · rename_i A' M' Z' a' b' h'; rw [hc] at h'; cases h'
    · rfl

/-- **`cwTgtC` computes `cwTgt`**, in at most `cwB L` steps, and `|cwTgt| ≤ L - 2`. -/
theorem cwTgtC_spec (B : Mat n) : ∀ (T : List (Fin n)) (v0 : Fin n),
    (cwTgtC B T v0).val = cwTgt B T v0 ∧ (cwTgtC B T v0).cost ≤ cwB T.length ∧
      |cwTgt B T v0| ≤ ((T.length - 2 : ℕ) : ℤ) := by
  intro T
  induction hT : T.length using Nat.strong_induction_on generalizing T with
  | _ N ih =>
  intro v0
  rcases T with _ | ⟨t, T'⟩
  · simp [cwTgtC, cwTgt]
  simp only [List.length_cons] at hT
  subst hT
  rw [cwTgtC]
  split
  · rename_i A M Z x hd
    rw [cwTgt_dup B hd]
    have hC := findDup_some hd
    have hlen := congrArg List.length hC
    simp only [List.length_cons, List.length_append] at hlen
    obtain ⟨v1, c1, a1⟩ := ih (M ++ [x]).length (by simp; omega) (M ++ [x]) rfl x
    obtain ⟨v2, c2, a2⟩ := ih (A ++ x :: Z).length (by simp; omega) (A ++ x :: Z) rfl v0
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at c1 c2 a1 a2
    refine ⟨by simp [v1, v2], ?_, ?_⟩
    · simp only [cost_bind, cost_tick, cost_pure]
      have m1 := nodeC_mono (show M.length + 1 ≤ T'.length + 1 by omega)
      have m2 := nodeC_mono (show A.length + (Z.length + 1) ≤ T'.length + 1 by omega)
      have key := dup_ineq (M.length + 1) (A.length + (Z.length + 1)) (by omega) (by omega)
      rw [show M.length + 1 + (A.length + (Z.length + 1)) = T'.length + 1 by omega] at key
      unfold cwB at c1 c2 ⊢
      calc nodeC (T'.length + 1) + ((cwTgtC B (M ++ [x]) x).cost + ((cwTgtC B (A ++ x :: Z) v0).cost + 0))
          ≤ 1 * nodeC (T'.length + 1) + ((M.length + 1) ^ 3 + 1) * nodeC (T'.length + 1) +
            ((A.length + (Z.length + 1)) ^ 3 + 1) * nodeC (T'.length + 1) := by
            have := Nat.mul_le_mul_left ((M.length + 1) ^ 3 + 1) m1
            have := Nat.mul_le_mul_left ((A.length + (Z.length + 1)) ^ 3 + 1) m2
            omega
        _ = (1 + ((M.length + 1) ^ 3 + 1) + ((A.length + (Z.length + 1)) ^ 3 + 1)) *
            nodeC (T'.length + 1) := by ring
        _ ≤ ((T'.length + 1) ^ 3 + 1) * nodeC (T'.length + 1) := Nat.mul_le_mul_right _ key
    · refine (abs_add_le _ _).trans ?_
      have : ((M.length + 1 - 2 : ℕ) : ℤ) + ((A.length + (Z.length + 1) - 2 : ℕ) : ℤ) ≤
          ((T'.length + 1 - 2 : ℕ) : ℤ) := by omega
      linarith
  · rename_i hd
    by_cases hT2 : T'.length < 2
    · rw [cwTgt_short B hd hT2]
      simp only [hT2, if_true]
      refine ⟨rfl, ?_, by simp⟩
      simp only [cost_bind, cost_tick, cost_pure, add_zero]
      unfold cwB
      exact Nat.le_mul_of_pos_left _ (by positivity)
    simp only [hT2, if_false]
    split
    · rename_i A M Z a b hc
      rw [cwTgt_chord B hd hT2 hc]
      obtain ⟨hC, hM, hAZ, hab⟩ := findChord_some hc
      have hlen := congrArg List.length hC
      simp only [List.length_cons, List.length_append] at hlen
      have hMpos : 1 ≤ M.length := List.length_pos_iff.2 hM
      have hAZpos : 1 ≤ A.length + Z.length := by
        rcases hAZ with h | h
        · have := List.length_pos_iff.2 h; omega
        · have := List.length_pos_iff.2 h; omega
      obtain ⟨v1, c1, a1⟩ := ih (M ++ [b, a]).length (by simp; omega) (M ++ [b, a]) rfl a
      obtain ⟨v2, c2, a2⟩ := ih (A ++ a :: b :: Z).length (by simp; omega) (A ++ a :: b :: Z) rfl v0
      simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at c1 c2 a1 a2
      refine ⟨by simp [v1, v2], ?_, ?_⟩
      · simp only [cost_bind, cost_tick, cost_pure]
        obtain ⟨p, hp⟩ : ∃ p, M.length = p + 1 := ⟨M.length - 1, by omega⟩
        obtain ⟨q, hq⟩ : ∃ q, A.length + Z.length = q + 1 := ⟨A.length + Z.length - 1, by omega⟩
        have key := chord_ineq p q
        have e1 : M.length + (1 + 1) = p + 3 := by omega
        have e2 : A.length + (Z.length + 1 + 1) = q + 3 := by omega
        have e3 : T'.length + 1 = p + q + 4 := by omega
        have m1 := nodeC_mono (show p + 3 ≤ p + q + 4 by omega)
        have m2 := nodeC_mono (show q + 3 ≤ p + q + 4 by omega)
        rw [e1] at c1; rw [e2] at c2; rw [e3]
        unfold cwB at c1 c2 ⊢
        calc nodeC (p + q + 4) + ((cwTgtC B (M ++ [b, a]) a).cost +
              ((cwTgtC B (A ++ a :: b :: Z) v0).cost + 0))
            ≤ 1 * nodeC (p + q + 4) + ((p + 3) ^ 3 + 1) * nodeC (p + q + 4) +
              ((q + 3) ^ 3 + 1) * nodeC (p + q + 4) := by
              have := Nat.mul_le_mul_left ((p + 3) ^ 3 + 1) m1
              have := Nat.mul_le_mul_left ((q + 3) ^ 3 + 1) m2
              omega
          _ = (1 + ((p + 3) ^ 3 + 1) + ((q + 3) ^ 3 + 1)) * nodeC (p + q + 4) := by ring
          _ ≤ ((p + q + 4) ^ 3 + 1) * nodeC (p + q + 4) := Nat.mul_le_mul_right _ key
      · refine (abs_add_le _ _).trans ?_
        have : ((M.length + (1 + 1) - 2 : ℕ) : ℤ) + ((A.length + (Z.length + 1 + 1) - 2 : ℕ) : ℤ) ≤
            ((T'.length + 1 - 2 : ℕ) : ℤ) := by omega
        linarith
    · rename_i hc
      rw [cwTgt_leaf B hd hT2 hc]
      refine ⟨rfl, ?_, ?_⟩
      · simp only [cost_bind, cost_tick, cost_pure, add_zero]
        unfold cwB
        exact Nat.le_mul_of_pos_left _ (by positivity)
      · have := abs_windTarget_le B (fun i : Fin (T'.length + 1) => (t :: T').get i)
        have : (1 : ℤ) ≤ ((T'.length + 1 - 2 : ℕ) : ℤ) := by omega
        linarith

lemma cwB_mono {a b : ℕ} (h : a ≤ b) : cwB a ≤ cwB b := by
  unfold cwB; exact Nat.mul_le_mul (by gcongr) (nodeC_mono h)

/-! ### Breadth-first search -/

/-- Steps of one search round: for each of the `n` vertices, the test of its entry (`1`); for each of the `n`
candidate neighbours a sign test and a test of the neighbour's entry (`2`); at most one copy of a walk of length
`≤ n` extended by one vertex (`n + 1`). -/
def bfsRoundC (n : ℕ) : ℕ := n * (3 * n + 2)

/-- `bfs` with steps: the initial table (`n` tests), then `k` rounds. -/
def bfsC (B : Mat n) (r : Fin n) : ℕ → Costed (Fin n → Option (List (Fin n)))
  | 0 => tick n >>= fun _ => pure (bfs B r 0)
  | k + 1 => bfsC B r k >>= fun P => tick (bfsRoundC n) >>= fun _ => pure (memo (Sel.bfsStep B P))

lemma bfsC_spec (B : Mat n) (r : Fin n) :
    ∀ k, (bfsC B r k).val = bfs B r k ∧ (bfsC B r k).cost ≤ n + k * bfsRoundC n
  | 0 => by simp [bfsC]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := bfsC_spec B r k
    refine ⟨by simp only [bfsC, val_bind, val_pure, h1]; rfl, ?_⟩
    simp only [bfsC, cost_bind, cost_tick, cost_pure]
    rw [Nat.succ_mul]; omega

lemma walk_length_le (B : Mat n) (r v : Fin n) : (walk B r v).length ≤ n := by
  unfold walk
  rcases h : bfs B r n v with _ | p
  · simp
  · simpa using (bfs_sound B r n v p h).2

/-! ### The cochain `κ` -/

/-- `κ₀(u,v)` from the search table `P`: the walk `r ⇝ u` followed by the reversed walk `v ⇝ r`
(`≤ 2n + 1` cells, `2n + 2` steps), then the closed-walk recursion. -/
def kap0C (B : Mat n) (r : Fin n) (P : Fin n → Option (List (Fin n))) (u v : Fin n) : Costed ℤ :=
  tick (2 * n + 2) >>= fun _ => cwTgtC B ((P u).getD [] ++ (r :: (P v).getD []).reverse) r

/-- `κ(u,v)`: two index comparisons, `κ₀`, and possibly a negation. -/
def kapC (B : Mat n) (r : Fin n) (P : Fin n → Option (List (Fin n))) (u v : Fin n) : Costed ℤ :=
  tick 2 >>= fun _ =>
  if u < v then kap0C B r P u v
  else if v < u then kap0C B r P v u >>= fun x => tick 1 >>= fun _ => pure (-x)
  else pure 0

/-- The steps of one entry of `κ`. -/
def kapB (n : ℕ) : ℕ := 2 + (2 * n + 2) + cwB (2 * n + 1) + 1

lemma kap0C_spec (B : Mat n) (r u v : Fin n) :
    (kap0C B r (bfs B r n) u v).val = kap0 B r u v ∧ (kap0C B r (bfs B r n) u v).cost ≤
      (2 * n + 2) + cwB (2 * n + 1) ∧ |kap0 B r u v| ≤ 2 * n := by
  have hu := walk_length_le B r u
  have hv := walk_length_le B r v
  obtain ⟨h1, h2, h3⟩ := cwTgtC_spec B (walk B r u ++ (r :: walk B r v).reverse) r
  have hlen : (walk B r u ++ (r :: walk B r v).reverse).length ≤ 2 * n + 1 := by
    simp only [List.length_append, List.length_reverse, List.length_cons]; omega
  refine ⟨h1, ?_, ?_⟩
  · simp only [kap0C, cost_bind, cost_tick]
    exact Nat.add_le_add_left (h2.trans (cwB_mono hlen)) _
  · unfold kap0
    refine h3.trans ?_
    have : (walk B r u ++ (r :: walk B r v).reverse).length - 2 ≤ 2 * n := by omega
    exact_mod_cast this

/-- **`kapC` computes `κ`** (from the search table of `n` rounds), in at most `kapB n` steps, and
`|κ| ≤ 2n`. -/
lemma kapC_spec (B : Mat n) (r u v : Fin n) :
    (kapC B r (bfs B r n) u v).val = kap B r u v ∧ (kapC B r (bfs B r n) u v).cost ≤ kapB n ∧
      |kap B r u v| ≤ 2 * n := by
  obtain ⟨a1, a2, a3⟩ := kap0C_spec B r u v
  obtain ⟨b1, b2, b3⟩ := kap0C_spec B r v u
  unfold kapC kap kapB
  by_cases h : u < v
  · simp only [h, if_true, val_bind, cost_bind, cost_tick]
    exact ⟨a1, by omega, a3⟩
  · by_cases h' : v < u
    · simp only [h, h', if_false, if_true, val_bind, val_pure, cost_bind, cost_tick, cost_pure, b1]
      exact ⟨by simp, by omega, by rw [abs_neg]; exact b3⟩
    · simp only [h, h', if_false, cost_bind, cost_tick, cost_pure]
      exact ⟨by simp, by omega, by simp⟩

/-! ### Bellman–Ford -/

/-- Steps of one Bellman–Ford round: for each of the `n` vertices `j` and each of the `n` vertices `i`, a sign test,
an addition and a `min` (`3n²`); the comparison of the new and old vectors (`n`). -/
def bfRoundC (n : ℕ) : ℕ := n * (3 * n) + n

/-- `bfIter` with steps (a loop of the monad: the number of rounds depends on the data). -/
def bfIterC (B : Mat n) (w : Fin n → Fin n → ℤ) : ℕ → (Fin n → ℤ) → Costed (Fin n → ℤ)
  | 0, d => pure d
  | k + 1, d => tick (bfRoundC n) >>= fun _ =>
    if bfRound B w d = d then pure d else bfIterC B w k (bfRound B w d)

lemma bfIterC_spec (B : Mat n) (w : Fin n → Fin n → ℤ) :
    ∀ k d, (bfIterC B w k d).val = bfIter B w k d ∧ (bfIterC B w k d).cost ≤ k * bfRoundC n
  | 0, d => by simp [bfIterC, bfIter]
  | k + 1, d => by
    obtain ⟨h1, h2⟩ := bfIterC_spec B w k (bfRound B w d)
    simp only [bfIterC, bfIter, memo_eq, val_bind, cost_bind, cost_tick]
    split_ifs
    · simp only [val_pure, cost_pure, add_zero, true_and]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    · refine ⟨h1, ?_⟩; rw [Nat.succ_mul]; omega

/-- A round lowers no entry by more than `W` below the minimum. -/
lemma bfRound_ge (B : Mat n) (w : Fin n → Fin n → ℤ) {d : Fin n → ℤ} {M W : ℤ}
    (hd : ∀ i, -M ≤ d i) (hw : ∀ i j, -W ≤ w i j) (hW : 0 ≤ W) (j : Fin n) :
    -(M + W) ≤ bfRound B w d j :=
  le_foldl_min _ _ _ _ _ (by have := hd j; linarith) fun i _ _ => by
    have := hd i; have := hw i j; linarith

/-- **The Bellman–Ford iterates from `0`**: `-(t W) ≤ d_t ≤ 0` after `t` rounds, if `w ≥ -W`. -/
lemma bfRound_iter_bounds (B : Mat n) (w : Fin n → Fin n → ℤ) {W : ℤ} (hw : ∀ i j, -W ≤ w i j)
    (hW : 0 ≤ W) : ∀ (t : ℕ) (j : Fin n), -(t * W) ≤ (bfRound B w)^[t] 0 j ∧ (bfRound B w)^[t] 0 j ≤ 0
  | 0, j => by simp
  | t + 1, j => by
    rw [Function.iterate_succ_apply']
    have ih := bfRound_iter_bounds B w hw hW t
    refine ⟨?_, (bfRound_le B w _ j).trans (ih j).2⟩
    have := bfRound_ge B w (M := t * W) (fun i => (ih i).1.trans' (by simp)) hw hW j
    push_cast; linarith

/-- The Bellman–Ford loop ends at one of its iterates. -/
lemma bfIter_eq_iter (B : Mat n) (w : Fin n → Fin n → ℤ) :
    ∀ (k : ℕ) (d : Fin n → ℤ), ∃ t ≤ k, bfIter B w k d = (bfRound B w)^[t] d
  | 0, d => ⟨0, le_rfl, rfl⟩
  | k + 1, d => by
    simp only [bfIter, memo_eq]
    split_ifs
    · exact ⟨0, by omega, rfl⟩
    · obtain ⟨t, ht, he⟩ := bfIter_eq_iter B w k (bfRound B w d)
      exact ⟨t + 1, by omega, by rw [he, Function.iterate_succ_apply]⟩

/-! ### The computable element of `Λ(B)` -/

/-- The bound for the weights `windW` with `|κ| ≤ 2n`, `N = n + 1`. -/
def wB (n : ℕ) : ℕ := (n + 1) * (2 * n + 1)

/-- The bound for the fuel `bfFuel w`. -/
def fuelB (n : ℕ) : ℕ := 2 * n * (n * (n * (n * wB n)))

lemma abs_windW_le (B : Mat n) {κ : Fin n → Fin n → ℤ} (hκ : ∀ u v, |κ u v| ≤ 2 * n) (i j : Fin n) :
    |windW B κ ((n : ℤ) + 1) i j| ≤ wB n := by
  have h := abs_le.1 (hκ i j)
  unfold windW wB
  push_cast
  split_ifs <;> rw [abs_le] <;> constructor <;> nlinarith

lemma bfFuel_le (B : Mat n) {κ : Fin n → Fin n → ℤ} (hκ : ∀ u v, |κ u v| ≤ 2 * n) :
    bfFuel (windW B κ ((n : ℤ) + 1)) ≤ fuelB n := by
  unfold bfFuel fuelB
  have hs : (∑ i, ∑ j, |windW B κ ((n : ℤ) + 1) i j|) ≤ ((n * (n * wB n) : ℕ) : ℤ) := by
    calc (∑ i, ∑ j, |windW B κ ((n : ℤ) + 1) i j|) ≤ ∑ _i : Fin n, ∑ _j : Fin n, (wB n : ℤ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_windW_le B hκ i j
      _ = ((n * (n * wB n) : ℕ) : ℤ) := by simp
  have : (∑ i, ∑ j, |windW B κ ((n : ℤ) + 1) i j|).toNat ≤ n * (n * wB n) := by omega
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

/-- Steps of the weights and the fuel: per pair a sign test, a product `N κ` and two subtractions (`4n²`); then
`n²` absolute values and additions, `toNat` and three products (`2n² + 4`). -/
def wTick (n : ℕ) : ℕ := 6 * n * n + 4

/-- Steps of the sort: `n` residues; the rank of each vertex, `n` comparisons of `(key, index)` (`3` each) and a
count (`1`); the inverse of the rank table, by search (`n²`). -/
def sortTick (n : ℕ) : ℕ := n + n * (5 * n)

/-- **`lambdaOrder` with steps.** -/
def lambdaOrderC (B : Mat n) (r : Fin n) : Costed (Equiv.Perm (Fin n)) :=
  bfsC B r n >>= fun P =>
  LinAlg.matC (fun u v => kapC B r P u v) >>= fun κ =>
  tick (wTick n) >>= fun _ =>
  bfIterC B (windW B κ ((n : ℤ) + 1)) (bfFuel (windW B κ ((n : ℤ) + 1))) 0 >>= fun Y =>
  tick (sortTick n) >>= fun _ =>
  pure (sortBy fun v => Y v % ((n : ℤ) + 1))

/-- The steps of `lambdaOrderC`. -/
def lamP (n : ℕ) : ℕ :=
  (n + n * bfsRoundC n) + n * (n * kapB n) + wTick n + fuelB n * bfRoundC n + sortTick n

lemma matC_kapC (B : Mat n) (r : Fin n) :
    (LinAlg.matC fun u v => kapC B r (bfs B r n) u v).val = kap B r := by
  ext u v
  simp [(kapC_spec B r u v).1]

theorem lambdaOrderC_spec (B : Mat n) (r : Fin n) :
    (lambdaOrderC B r).val = lambdaOrder B r ∧ (lambdaOrderC B r).cost ≤ lamP n := by
  obtain ⟨hP, hPc⟩ := bfsC_spec B r n
  have hκ := matC_kapC B r
  have hκc : (LinAlg.matC fun u v => kapC B r (bfs B r n) u v).cost ≤ n * (n * kapB n) :=
    LinAlg.cost_matC_le _ fun u v => (kapC_spec B r u v).2.1
  have hb : ∀ u v, |kap B r u v| ≤ 2 * n := fun u v => (kapC_spec B r u v).2.2
  set w := windW B (kap B r) ((n : ℤ) + 1)
  obtain ⟨hY, hYc⟩ := bfIterC_spec B w (bfFuel w) 0
  have hf : bfFuel w ≤ fuelB n := bfFuel_le B hb
  constructor
  · simp only [lambdaOrderC, val_bind, val_pure, hP, hκ]
    rw [lambdaOrder_eq]
    show sortBy (fun v => (bfIterC B w (bfFuel w) 0).val v % ((n : ℤ) + 1)) = _
    rw [hY]
  · simp only [lambdaOrderC, cost_bind, cost_tick, cost_pure, hP, hκ]
    have := Nat.mul_le_mul_right (bfRoundC n) hf
    unfold lamP
    change (bfsC B r n).cost + ((LinAlg.matC fun u v => kapC B r (bfs B r n) u v).cost +
      (wTick n + ((bfIterC B w (bfFuel w) 0).cost + (sortTick n + 0)))) ≤ _
    omega

/-! ### The Perron-rule linear extension -/

/-- Steps of the Perron-rule weights: per pair two positions, a comparison, a sign comparison and the `iff`
(`5n²`). -/
def extTick (n : ℕ) : ℕ := 5 * n * n

/-- **`perronExt` with steps.** -/
def perronExtC (B' : Mat n) (o0 : Equiv.Perm (Fin n)) (s : Fin n → SignType) : Costed (Equiv.Perm (Fin n)) :=
  tick (extTick n) >>= fun _ =>
  bfIterC B' (extW o0 s) (n * n) 0 >>= fun Y =>
  tick (sortTick n) >>= fun _ =>
  pure (sortBy Y)

/-- The steps of `perronExtC`. -/
def extP (n : ℕ) : ℕ := extTick n + n * n * bfRoundC n + sortTick n

theorem perronExtC_spec (B' : Mat n) (o0 : Equiv.Perm (Fin n)) (s : Fin n → SignType) :
    (perronExtC B' o0 s).val = perronExt B' o0 s ∧ (perronExtC B' o0 s).cost ≤ extP n := by
  obtain ⟨h1, h2⟩ := bfIterC_spec B' (extW o0 s) (n * n) 0
  constructor
  · simp only [perronExtC, val_bind, val_pure, h1]; rfl
  · simp only [perronExtC, cost_bind, cost_tick, cost_pure]
    unfold extP; omega

/-! ### The exact Perron signs -/

/-- `Exact.signOf`, charged `Exact.signCost` (as in `Exact.rawOracle`). -/
def signOfC (fch : List ℤ) (d q : ℕ) (S lo hi : ℚ) (m : ℕ) (G : List ℤ) : Costed SignType :=
  ⟨Exact.signOf fch d q S lo hi m G, Exact.signCost d q S lo hi m G⟩

/-- Steps of the coefficient list of `adj(XI − Φ)_{ra}` from the `n` matrices `B_k`: per `k` a monomial (`≤ n`
cells) and a list addition (`≤ n` additions), `2n + 1`. -/
def adjTick (n : ℕ) : ℕ := n * (2 * n + 1)

/-- Steps of `zPoly`: per `k` the sum `Σ_a Ci_{ai} (B_k)_{ra}` (`2n`), a monomial and a list addition
(`2n + 1`). -/
def zTick (n : ℕ) : ℕ := n * (4 * n + 1)

/-- Steps of `companionInv (relabel o B')`: the strict upper part (`n²` tests), the powers `N^k`, `k < n` (`n`
products of `2n³`) and their sum (`n · n²`). -/
def ciTick (n : ℕ) : ℕ := n * n + n * (2 * n * n * n) + n * (n * n)

/-- Steps of `rowS Φ`: `n²` absolute values and additions, `n` maxima, one increment. -/
def rowTick (n : ℕ) : ℕ := 2 * n * n + n + 1

/-- The sign of `G(ρ)` at the order `o`, from the characteristic polynomial `fch` of `Φ = phiIn B' o`
(`Sel.sgnAt` with the characteristic polynomial computed once). -/
def sgnC (B' : Mat n) (o : Equiv.Perm (Fin n)) (fch : List ℤ) (G : List ℤ) : Costed SignType :=
  signOfC fch n 1 (rowS (phiIn B' o) : ℚ) 0 (rowS (phiIn B' o) : ℚ) (1 * n - 1) G

/-- The first row with a nonzero sign in the table `sg` (`d` if there is none). -/
def firstRow (sg : Fin n → Fin n → SignType) (d : Fin n) : Fin n :=
  ((List.finRange n).find? fun r => (List.finRange n).any fun a => sg r a != 0).getD d

/-- **`perronSign` with steps.** `U`, `U + Uᵀ`, `Φ` (`cPre`); Berkowitz and the adjugate data (`LinAlg.berkC`,
`LinAlg.adjC`, bit costs); `rowS Φ`; the `n²` exact signs of the entries of `adj(ρI − Φ)` (each charged
`Exact.signCost`); the scan for the first good row (`n²`); `companionInv`; the `n` exact signs of `z`. -/
def perronSignC (B' : Mat n) (o : Equiv.Perm (Fin n)) (d : Fin n) : Costed (Fin n → SignType) :=
  tick (DecideW.cPre n) >>= fun _ =>
  LinAlg.berkC n (phiIn B' o) >>= fun fch =>
  LinAlg.adjC n (phiIn B' o) >>= fun Bs =>
  tick (rowTick n) >>= fun _ =>
  tupG (fun r => tupG fun a => tick (adjTick n) >>= fun _ => sgnC B' o fch (adjEntry Bs r a)) >>= fun sg =>
  tick (n * n) >>= fun _ =>
  tick (ciTick n) >>= fun _ =>
  tupG fun x => tick (zTick n) >>= fun _ =>
    sgnC B' o fch (zPoly Bs (companionInv (relabel o B')) (firstRow sg d) (o.symm x))

theorem val_perronSignC (B' : Mat n) (o : Equiv.Perm (Fin n)) (d : Fin n) :
    (perronSignC B' o d).val = perronSign B' o d := by
  funext x
  simp only [perronSignC, val_bind, val_tupG, LinAlg.val_berkC]
  rfl

/-- The steps of `perronSignC`, given a bound `σ` for every charge `Exact.signCost`. -/
lemma cost_perronSignC_le (B' : Mat n) (o : Equiv.Perm (Fin n)) (d : Fin n) {E σ : ℕ}
    (hA : ∀ i j, |phiIn B' o i j| ≤ E)
    (hsig : ∀ G : List ℤ, (∃ r a, G = adjEntry (LinAlg.adjC n (phiIn B' o)).val r a) ∨
      (∃ r i, G = zPoly (LinAlg.adjC n (phiIn B' o)).val (companionInv (relabel o B')) r i) →
      Exact.signCost n 1 (rowS (phiIn B' o) : ℚ) 0 (rowS (phiIn B' o) : ℚ) (1 * n - 1) G ≤ σ) :
    (perronSignC B' o d).cost ≤ DecideW.cPre n + 384 * (n + 1) ^ 8 * (E.size + 1) ^ 2 +
      576 * (n + 1) ^ 8 * (E.size + 1) ^ 2 + rowTick n + n * (n * (adjTick n + σ)) + n * n + ciTick n +
      n * (zTick n + σ) := by
  have h1 := LinAlg.cost_berkC_poly (phiIn B' o) hA
  have h2 := LinAlg.cost_adjC_poly (phiIn B' o) hA
  simp only [perronSignC, cost_bind, cost_tick]
  set Bs := (LinAlg.adjC n (phiIn B' o)).val
  set fch := (LinAlg.berkC n (phiIn B' o)).val
  have h3 : (tupG fun r => tupG fun a => tick (adjTick n) >>= fun _ =>
      sgnC B' o fch (adjEntry Bs r a)).cost ≤ n * (n * (adjTick n + σ)) := by
    refine cost_tupG_le _ fun r => cost_tupG_le _ fun a => ?_
    simp only [cost_bind, cost_tick, sgnC, signOfC]
    exact Nat.add_le_add_left (hsig _ (Or.inl ⟨r, a, rfl⟩)) _
  have h4 : ∀ sg : Fin n → Fin n → SignType, (tupG fun x => tick (zTick n) >>= fun _ =>
      sgnC B' o fch (zPoly Bs (companionInv (relabel o B')) (firstRow sg d) (o.symm x))).cost ≤
      n * (zTick n + σ) := fun sg => by
    refine cost_tupG_le _ fun x => ?_
    simp only [cost_bind, cost_tick, sgnC, signOfC]
    exact Nat.add_le_add_left (hsig _ (Or.inr ⟨_, _, rfl⟩)) _
  have := h4 (tupG fun r => tupG fun a => tick (adjTick n) >>= fun _ =>
      sgnC B' o fch (adjEntry Bs r a)).val
  omega

/-! ### Sizes of the query polynomials -/

/-- The entry bound of `companionInv (relabel o B')`. -/
def ciB (n β : ℕ) : ℕ := n * (n * β) ^ n

lemma abs_strictUpper_relabel_le (B' : Mat n) (o : Equiv.Perm (Fin n)) (i j : Fin n) :
    |strictUpper (relabel o B') i j| ≤ (DecideW.betaW B' : ℤ) := by
  unfold strictUpper
  split_ifs
  · rw [relabel_apply]
    exact (abs_le_maxAbs B' _ _).trans (by unfold DecideW.betaW; push_cast; exact le_max_right _ _)
  · simp

lemma abs_strictUpper_pow_le (B' : Mat n) (o : Equiv.Perm (Fin n)) (k : ℕ) (i j : Fin n) :
    |(strictUpper (relabel o B') ^ k) i j| ≤ (((n * DecideW.betaW B') ^ k : ℕ) : ℤ) := by
  have := DecideW.abs_list_prod_le (List.replicate k (strictUpper (relabel o B'))) (R := DecideW.betaW B')
    (fun M hM i j => by rw [List.eq_of_mem_replicate hM]; exact abs_strictUpper_relabel_le B' o i j) i j
  simpa [List.prod_replicate] using this

/-- **The entries of `companionInv (relabel o B')`** are at most `ciB n β`. -/
lemma abs_companionInv_le (B' : Mat n) (o : Equiv.Perm (Fin n)) (a i : Fin n) :
    |companionInv (relabel o B') a i| ≤ (ciB n (DecideW.betaW B') : ℤ) := by
  have hn : 0 < n := Fin.pos a
  have hβ : 1 ≤ DecideW.betaW B' := le_max_left _ _
  have hnβ : 0 < n * DecideW.betaW B' := Nat.mul_pos hn hβ
  rw [companionInv, Matrix.sum_apply]
  calc |∑ k ∈ Finset.range n, (strictUpper (relabel o B') ^ k) a i|
      ≤ ∑ k ∈ Finset.range n, |(strictUpper (relabel o B') ^ k) a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, (((n * DecideW.betaW B') ^ n : ℕ) : ℤ) := Finset.sum_le_sum fun k hk =>
        (abs_strictUpper_pow_le B' o k a i).trans (by
          exact_mod_cast Nat.pow_le_pow_right hnβ (le_of_lt (Finset.mem_range.1 hk)))
    _ = ciB n (DecideW.betaW B') := by simp [ciB]

lemma length_adjC (A : Mat n) : (LinAlg.adjC n A).val.length = n := by
  rw [LinAlg.val_adjC]; simp

lemma adjEntry_length (Bs : List (Mat n)) (r a : Fin n) : (adjEntry Bs r a).length ≤ Bs.length :=
  Exact.length_sumL _ _ fun k hk => by rw [Exact.length_mono]; omega

lemma zPoly_length (Bs : List (Mat n)) (Ci : Mat n) (r i : Fin n) : (zPoly Bs Ci r i).length ≤ Bs.length :=
  Exact.length_sumL _ _ fun k hk => by rw [Exact.length_mono]; omega

lemma adjEntry_lnorm (Bs : List (Mat n)) (r a : Fin n) {β : ℕ} (hB : ∀ k, |(Bs.getD k 0) r a| ≤ β) :
    Exact.lnorm (adjEntry Bs r a) ≤ ((Bs.length * β : ℕ) : ℤ) := by
  refine (Exact.lnorm_sumL _ _).trans ?_
  calc ∑ k ∈ Finset.range Bs.length, Exact.lnorm (Exact.mono k ((Bs.getD k 0) r a))
      ≤ ∑ _k ∈ Finset.range Bs.length, (β : ℤ) := Finset.sum_le_sum fun k _ => by
        rw [Exact.lnorm_mono]; exact hB k
    _ = ((Bs.length * β : ℕ) : ℤ) := by simp

lemma zPoly_lnorm (Bs : List (Mat n)) (Ci : Mat n) (r i : Fin n) {β C : ℕ}
    (hB : ∀ k a, |(Bs.getD k 0) r a| ≤ β) (hC : ∀ a, |Ci a i| ≤ C) :
    Exact.lnorm (zPoly Bs Ci r i) ≤ ((Bs.length * (n * (C * β)) : ℕ) : ℤ) := by
  refine (Exact.lnorm_sumL _ _).trans ?_
  calc ∑ k ∈ Finset.range Bs.length, Exact.lnorm (Exact.mono k (∑ a, Ci a i * (Bs.getD k 0) r a))
      ≤ ∑ _k ∈ Finset.range Bs.length, ((n * (C * β) : ℕ) : ℤ) := Finset.sum_le_sum fun k _ => by
        rw [Exact.lnorm_mono]
        calc |∑ a, Ci a i * (Bs.getD k 0) r a| ≤ ∑ a, |Ci a i * (Bs.getD k 0) r a| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a : Fin n, ((C * β : ℕ) : ℤ) := Finset.sum_le_sum fun a _ => by
              rw [abs_mul]; push_cast
              exact mul_le_mul (hC a) (hB k a) (abs_nonneg _) (by positivity)
          _ = ((n * (C * β) : ℕ) : ℤ) := by simp
    _ = ((Bs.length * (n * (C * β)) : ℕ) : ℤ) := by simp

/-! ### The charge of one exact sign -/

/-- The bound for `signCostB d 1 S 0 S m ℓ λ` with `S ≤ 2^a`, `λ ≤ 2^c`. -/
def sigB (d ℓ m a c : ℕ) : ℕ :=
  (a + 2 + ℓ + (m + 1) * (c + a * ℓ) + 3) * (d + 2) ^ 2 *
      ((d + 1) * (a + 2 + ℓ + (m + 1) * (c + a * ℓ) + a + c + 6)) ^ 2 +
    (ℓ + 1) ^ 2 * (ℓ * (a + 2 + ℓ + (m + 1) * (c + a * ℓ) + a + c + 6)) ^ 2

lemma size_le_of_le_two_pow {x e : ℕ} (h : x ≤ 2 ^ e) : x.size ≤ e + 1 :=
  Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self e)))

lemma signCostB_le_sigB (d ℓ m : ℕ) {S lam a c : ℕ} (hS : S ≤ 2 ^ a) (hlam : lam ≤ 2 ^ c) :
    Exact.signCostB d 1 (S : ℚ) 0 (S : ℚ) m ℓ lam ≤ sigB d ℓ m a c := by
  have hceil : ⌈((S : ℚ) - 0) * 4 * ℓ * (((lam : ℚ) * (S : ℚ) ^ ℓ) * ((lam : ℚ) * (S : ℚ) ^ ℓ) ^ m)⌉.toNat =
      S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m) := by
    have : ((S : ℚ) - 0) * 4 * ℓ * (((lam : ℚ) * (S : ℚ) ^ ℓ) * ((lam : ℚ) * (S : ℚ) ^ ℓ) ^ m) =
        ((S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m) : ℕ) : ℚ) := by push_cast; ring
    rw [this, Int.ceil_natCast, Int.toNat_natCast]
  have hS' : ⌈(S : ℚ)⌉.toNat = S := by rw [Int.ceil_natCast, Int.toNat_natCast]
  have hQ : S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m) ≤ 2 ^ (a + 2 + ℓ + (m + 1) * (c + a * ℓ)) := by
    have hl : ℓ ≤ 2 ^ ℓ := Nat.lt_two_pow_self.le
    calc S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m)
        ≤ 2 ^ a * 2 ^ 2 * 2 ^ ℓ * ((2 ^ c * (2 ^ a) ^ ℓ) * (2 ^ c * (2 ^ a) ^ ℓ) ^ m) := by gcongr; norm_num
      _ = 2 ^ (a + 2 + ℓ + (m + 1) * (c + a * ℓ)) := by ring
  have hk := size_le_of_le_two_pow hQ
  have hsS := size_le_of_le_two_pow hS
  have hsl := size_le_of_le_two_pow hlam
  unfold Exact.signCostB sigB
  simp only [hceil, hS']
  set e := a + 2 + ℓ + (m + 1) * (c + a * ℓ)
  have hb : Nat.size (S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m)) + 1 + S.size + lam.size + 2 ≤
      e + a + c + 6 := by omega
  have hk1 : Nat.size (S * 4 * ℓ * ((lam * S ^ ℓ) * (lam * S ^ ℓ) ^ m)) + 1 + 1 ≤ e + 3 := by omega
  rw [one_mul]
  gcongr

/-! ### Powers of two -/

/-- `ePhi n β ≤ 2^(ePhiE n s)`. -/
def ePhiE (n s : ℕ) : ℕ := n * (n + s + 2)
/-- `Sb n β ≤ 2^(aS n s)`. -/
def aS (n s : ℕ) : ℕ := n * (n + s + 3) + 1
/-- `betaB n β ≤ 2^(bB n s)`. -/
def bB (n s : ℕ) : ℕ := (n * (n + s + 3) + 2) * n
/-- The norms of all query polynomials are `≤ 2^(cZ n s)`. -/
def cZ (n s : ℕ) : ℕ := 3 * n + (n + s) * n + bB n s

lemma betaW_le_two_pow (B' : Mat n) : DecideW.betaW B' ≤ 2 ^ Nat.size (maxAbs B') :=
  max_le Nat.one_le_two_pow (Nat.lt_size_self _).le

section pow
variable {β s : ℕ} (hβ : β ≤ 2 ^ s)
include hβ

lemma ePhi_le_two_pow : DecideW.ePhi n β ≤ 2 ^ ePhiE n s := by
  have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h1 : 1 + DecideW.aW β ≤ 2 ^ (s + 2) := by
    unfold DecideW.aW
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    rw [pow_add]; omega
  unfold DecideW.ePhi ePhiE
  calc (n * (1 + DecideW.aW β)) ^ n ≤ (2 ^ n * 2 ^ (s + 2)) ^ n := by gcongr
    _ = 2 ^ (n * (n + s + 2)) := by simp only [← pow_add, ← pow_mul]; congr 1; ring

lemma ePhi_succ_le : DecideW.ePhi n β + 1 ≤ 2 ^ (ePhiE n s + 1) := by
  have := ePhi_le_two_pow (n := n) hβ
  have : 1 ≤ 2 ^ ePhiE n s := Nat.one_le_two_pow
  rw [pow_succ]; omega

lemma Sb_le_two_pow : DecideW.Sb n β ≤ 2 ^ aS n s := by
  have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h := ePhi_le_two_pow (n := n) hβ
  have h1 : n * DecideW.ePhi n β ≤ 2 ^ (n + ePhiE n s) := by rw [pow_add]; exact Nat.mul_le_mul hn h
  have h2 : 1 ≤ 2 ^ (n + ePhiE n s) := Nat.one_le_two_pow
  have e : aS n s = (n + ePhiE n s) + 1 := by unfold aS ePhiE; ring
  unfold DecideW.Sb; rw [e, pow_succ]; omega

lemma betaB_le_two_pow : DecideW.betaB n β ≤ 2 ^ bB n s := by
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h := ePhi_succ_le (n := n) hβ
  unfold DecideW.betaB bB
  calc (2 * (n + 1) * (DecideW.ePhi n β + 1)) ^ n ≤ (2 ^ 1 * 2 ^ n * 2 ^ (ePhiE n s + 1)) ^ n := by
        gcongr; norm_num
    _ = 2 ^ ((n * (n + s + 3) + 2) * n) := by
        simp only [← pow_add, ← pow_mul]; congr 1; unfold ePhiE; ring

lemma ciB_le_two_pow : ciB n β ≤ 2 ^ (n + (n + s) * n) := by
  have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  unfold ciB
  calc n * (n * β) ^ n ≤ 2 ^ n * (2 ^ n * 2 ^ s) ^ n := by gcongr
    _ = 2 ^ (n + (n + s) * n) := by ring

lemma lamZ_le_two_pow : n * (n * (ciB n β * DecideW.betaB n β)) ≤ 2 ^ cZ n s := by
  have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  calc n * (n * (ciB n β * DecideW.betaB n β)) ≤ 2 ^ n * (2 ^ n * (2 ^ (n + (n + s) * n) * 2 ^ bB n s)) := by
        gcongr
        · exact ciB_le_two_pow hβ
        · exact betaB_le_two_pow hβ
    _ = 2 ^ cZ n s := by unfold cZ; ring

lemma lamA_le_two_pow : n * DecideW.betaB n β ≤ 2 ^ cZ n s := by
  have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  calc n * DecideW.betaB n β ≤ 2 ^ n * 2 ^ bB n s := Nat.mul_le_mul hn (betaB_le_two_pow hβ)
    _ = 2 ^ (n + bB n s) := by ring
    _ ≤ 2 ^ cZ n s := Nat.pow_le_pow_right (by norm_num) (by unfold cZ; omega)

end pow

/-! ### The cost of the exact Perron signs -/

/-- The bound for one charge `Exact.signCost` in `perronSignC`. -/
def sigP (n s : ℕ) : ℕ := sigB n n (1 * n - 1) (aS n s) (cZ n s)

/-- **The steps of `perronSignC`**, polynomial in `n` and `s = Nat.size (maxAbs B')`. -/
def psP (n s : ℕ) : ℕ :=
  DecideW.cPre n + 384 * (n + 1) ^ 8 * (ePhiE n s + 2) ^ 2 + 576 * (n + 1) ^ 8 * (ePhiE n s + 2) ^ 2 +
    rowTick n + n * (n * (adjTick n + sigP n s)) + n * n + ciTick n + n * (zTick n + sigP n s)

theorem cost_perronSignC_le_psP (B' : Mat n) (o : Equiv.Perm (Fin n)) (d : Fin n) :
    (perronSignC B' o d).cost ≤ psP n (Nat.size (maxAbs B')) := by
  set s := Nat.size (maxAbs B')
  set β := DecideW.betaW B'
  have hβ : β ≤ 2 ^ s := betaW_le_two_pow B'
  have hU := DecideW.abs_companionAt_le B' o
  have hA : ∀ i j, |phiIn B' o i j| ≤ (DecideW.ePhi n β : ℤ) := fun i j => DecideW.abs_Phi_le hU i j
  have hE : (DecideW.ePhi n β).size + 1 ≤ ePhiE n s + 2 :=
    Nat.add_le_add_right (size_le_of_le_two_pow (ePhi_le_two_pow hβ)) 1
  have hS1 : (1 : ℚ) ≤ (rowS (phiIn B' o) : ℚ) := by
    exact_mod_cast (show 1 ≤ rowS (phiIn B' o) by unfold rowS; omega)
  have hS0 : (0 : ℚ) ≤ (rowS (phiIn B' o) : ℚ) := by linarith
  have hSb : rowS (phiIn B' o) ≤ 2 ^ aS n s := (DecideW.rowS_Phi_le hU).trans (Sb_le_two_pow hβ)
  have hlen := length_adjC (phiIn B' o)
  have hBs : ∀ k r a, |((LinAlg.adjC n (phiIn B' o)).val.getD k 0) r a| ≤ (DecideW.betaB n β : ℤ) :=
    fun k r a => DecideW.abs_adjC_le hU k r a
  have hsig : ∀ G : List ℤ, (∃ r a, G = adjEntry (LinAlg.adjC n (phiIn B' o)).val r a) ∨
      (∃ r i, G = zPoly (LinAlg.adjC n (phiIn B' o)).val (companionInv (relabel o B')) r i) →
      Exact.signCost n 1 (rowS (phiIn B' o) : ℚ) 0 (rowS (phiIn B' o) : ℚ) (1 * n - 1) G ≤ sigP n s := by
    intro G hG
    obtain ⟨hl, hlam⟩ : G.length ≤ n ∧ Exact.lnorm G ≤ ((2 ^ cZ n s : ℕ) : ℤ) := by
      rcases hG with ⟨r, a, rfl⟩ | ⟨r, i, rfl⟩
      · refine ⟨(adjEntry_length _ r a).trans hlen.le, ?_⟩
        refine (adjEntry_lnorm _ r a (fun k => hBs k r a)).trans ?_
        rw [hlen]; exact_mod_cast lamA_le_two_pow hβ
      · refine ⟨(zPoly_length _ _ r i).trans hlen.le, ?_⟩
        refine (zPoly_lnorm _ _ r i (fun k a => hBs k r a)
          (fun a => abs_companionInv_le B' o a i)).trans ?_
        rw [hlen]; exact_mod_cast lamZ_le_two_pow hβ
    refine (Exact.signCost_le n 1 (1 * n - 1) G hS1 hS0 hl hlam).trans ?_
    exact signCostB_le_sigB n n (1 * n - 1) hSb le_rfl
  refine (cost_perronSignC_le B' o d hA hsig).trans ?_
  unfold psP
  have h8 : ∀ c, c * (n + 1) ^ 8 * ((DecideW.ePhi n β).size + 1) ^ 2 ≤ c * (n + 1) ^ 8 * (ePhiE n s + 2) ^ 2 :=
    fun c => by gcongr
  have := h8 384
  have := h8 576
  omega

/-! ### The costed SELECT -/

/-- **The costed SELECT stage**: `[σ₊]` for `n ≥ 1`, with `σ₊` computed by `lambdaOrderC`, `perronSignC` and
`perronExtC`. -/
def candidatesC : {n : ℕ} → Mat n → Costed (List (Equiv.Perm (Fin n)))
  | 0, _ => pure []
  | _ + 1, B' =>
    lambdaOrderC B' 0 >>= fun o0 => perronSignC B' o0 0 >>= fun s => perronExtC B' o0 s >>= fun σ => pure [σ]

/-- **`candidatesC` computes `candidates`.** -/
theorem val_candidatesC (B' : Mat n) : (candidatesC B').val = candidates B' := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [candidatesC, val_bind, val_pure, (lambdaOrderC_spec B' 0).1, val_perronSignC,
      (perronExtC_spec _ _ _).1]
    rfl

/-- **The polynomial step bound of SELECT**, in `n` and `s = Nat.size (maxAbs B')`. -/
def SelP (n s : ℕ) : ℕ := lamP n + psP n s + extP n

/-- **The cost of SELECT.** -/
theorem cost_candidatesC_le (B' : Mat n) : (candidatesC B').cost ≤ SelP n (Nat.size (maxAbs B')) := by
  cases n with
  | zero => simp [candidatesC]
  | succ m =>
    simp only [candidatesC, cost_bind, cost_pure, add_zero]
    have h1 := (lambdaOrderC_spec B' 0).2
    have h2 := cost_perronSignC_le_psP B' (lambdaOrderC B' 0).val 0
    have h3 := (perronExtC_spec B' (lambdaOrderC B' 0).val (perronSignC B' (lambdaOrderC B' 0).val 0).val).2
    unfold SelP; omega

/-! ### Bit sizes of the integers handled

The unit charges above are justified by the following bounds: every integer that the costed procedure handles has
absolute value at most `2^(SelBits n s)`, hence at most `SelBits n s + 1` bits (`bits_le_SelBits`). The three
families: `LamBits` (closed-walk targets, `κ`, weights, fuel, the Bellman–Ford vectors and the candidates
`d_i + w_ij` of every round, the sort keys), `ExtBits` (the Perron-rule weights and its Bellman–Ford vectors),
`SignBits` (`U`, `U + Uᵀ`, the partial products of reflections, `Φ`, `rowS Φ`, the characteristic polynomial and the
adjugate data, the operand bound `linW` of `LinAlg`, the powers of the strict upper part, `companionInv`, and the
coefficients and norms of the query polynomials). -/

/-- The bit bound of SELECT. -/
def SelBits (n s : ℕ) : ℕ := 4 * (n + 1) ^ 3 * (s + 1)

/-- The integers of the `Λ(B)` stage. -/
def LamBits (B : Mat n) (r : Fin n) (X : ℤ) : Prop :=
  (∀ (T : List (Fin n)) (v0 : Fin n), T.length ≤ 2 * n + 1 → |cwTgt B T v0| ≤ X) ∧
  (∀ u v, |kap B r u v| ≤ X ∧ |((n : ℤ) + 1) * kap B r u v| ≤ X) ∧
  (∀ i j, |windW B (kap B r) ((n : ℤ) + 1) i j| ≤ X) ∧
  (∑ i, ∑ j, |windW B (kap B r) ((n : ℤ) + 1) i j| ≤ X) ∧
  ((bfFuel (windW B (kap B r) ((n : ℤ) + 1)) : ℤ) ≤ X) ∧
  (∀ t ≤ bfFuel (windW B (kap B r) ((n : ℤ) + 1)), ∀ i j,
    |(bfRound B (windW B (kap B r) ((n : ℤ) + 1)))^[t] 0 j| ≤ X ∧
    |(bfRound B (windW B (kap B r) ((n : ℤ) + 1)))^[t] 0 i + windW B (kap B r) ((n : ℤ) + 1) i j| ≤ X) ∧
  (∀ v, 0 ≤ bfIter B (windW B (kap B r) ((n : ℤ) + 1)) (bfFuel (windW B (kap B r) ((n : ℤ) + 1))) 0 v %
      ((n : ℤ) + 1) ∧
    bfIter B (windW B (kap B r) ((n : ℤ) + 1)) (bfFuel (windW B (kap B r) ((n : ℤ) + 1))) 0 v %
      ((n : ℤ) + 1) ≤ X)

/-- The integers of the Perron-rule linear extension. -/
def ExtBits (B : Mat n) (o : Equiv.Perm (Fin n)) (sg : Fin n → SignType) (X : ℤ) : Prop :=
  (∀ i j, |extW o sg i j| ≤ X) ∧
  (∀ t ≤ n * n, ∀ i j, |(bfRound B (extW o sg))^[t] 0 j| ≤ X ∧
    |(bfRound B (extW o sg))^[t] 0 i + extW o sg i j| ≤ X)

/-- The reflections whose product is `Φ = phiIn B' o`. -/
def reflList (B' : Mat n) (o : Equiv.Perm (Fin n)) : List (Mat n) :=
  (List.finRange n).map fun k => reflMat (companionAt B' o + (companionAt B' o)ᵀ) (simple k)

/-- The integers of the exact Perron signs. Products of matrices are covered with the sums of the absolute values of
the terms of each entry (which bound all partial sums), for every sublist of the reflections (prefix or suffix
evaluation order). -/
def SignBits (B' : Mat n) (o : Equiv.Perm (Fin n)) (X : ℤ) : Prop :=
  (∀ i j, |companionAt B' o i j| ≤ X) ∧
  (∀ i j, |(companionAt B' o + (companionAt B' o)ᵀ) i j| ≤ X) ∧
  (∀ l : List (Mat n), l.Sublist (reflList B' o) → ∀ i j, |l.prod i j| ≤ X) ∧
  (∀ l : List (Mat n), l.Sublist (reflList B' o) → l.length < n → ∀ M ∈ reflList B' o, ∀ i j,
    ∑ k, |l.prod i k * M k j| ≤ X ∧ ∑ k, |M i k * l.prod k j| ≤ X) ∧
  (∀ i j, |phiIn B' o i j| ≤ X) ∧
  ((rowS (phiIn B' o) : ℤ) ≤ X) ∧
  (∀ k, |(LinAlg.berkC n (phiIn B' o)).val.getD k 0| ≤ X) ∧
  (∀ k i j, |((LinAlg.adjC n (phiIn B' o)).val.getD k 0) i j| ≤ X) ∧
  ((LinAlg.linW n (DecideW.ePhi n (DecideW.betaW B')) : ℤ) ≤ X) ∧
  (∀ k ≤ n, ∀ i j, |(strictUpper (relabel o B') ^ k) i j| ≤ X) ∧
  (∀ k < n, ∀ i j, ∑ l, |(strictUpper (relabel o B') ^ k) i l * strictUpper (relabel o B') l j| ≤ X) ∧
  (∀ i j, ∑ k ∈ Finset.range n, |(strictUpper (relabel o B') ^ k) i j| ≤ X) ∧
  (∀ i j, |companionInv (relabel o B') i j| ≤ X) ∧
  (∀ k r i, ∑ a, |companionInv (relabel o B') a i * ((LinAlg.adjC n (phiIn B' o)).val.getD k 0) r a| ≤ X) ∧
  (∀ r a, Exact.lnorm (adjEntry (LinAlg.adjC n (phiIn B' o)).val r a) ≤ X ∧
    ∀ c ∈ adjEntry (LinAlg.adjC n (phiIn B' o)).val r a, |c| ≤ X) ∧
  (∀ r i, Exact.lnorm (zPoly (LinAlg.adjC n (phiIn B' o)).val (companionInv (relabel o B')) r i) ≤ X ∧
    ∀ c ∈ zPoly (LinAlg.adjC n (phiIn B' o)).val (companionInv (relabel o B')) r i, |c| ≤ X)

lemma abs_le_lnorm : ∀ (l : List ℤ) (c : ℤ), c ∈ l → |c| ≤ Exact.lnorm l
  | [], c, h => absurd h List.not_mem_nil
  | a :: l, c, h => by
    rw [Exact.lnorm_cons]
    rcases List.mem_cons.1 h with rfl | h
    · linarith [Exact.lnorm_nonneg l]
    · linarith [abs_le_lnorm l c h, abs_nonneg a]

lemma polyN_le (n : ℕ) : 16 * (n + 1) ^ 8 ≤ 2 ^ (4 * (n + 1) ^ 3) := by
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : 8 * n + 4 ≤ 4 * (n + 1) ^ 3 := by nlinarith [sq_nonneg n]
  calc 16 * (n + 1) ^ 8 ≤ 2 ^ 4 * (2 ^ n) ^ 8 := by gcongr; norm_num
    _ = 2 ^ (8 * n + 4) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ 2 ^ (4 * (n + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) h2

lemma le_SelBits_base (n s : ℕ) : 4 * (n + 1) ^ 3 ≤ SelBits n s := by
  unfold SelBits; exact Nat.le_mul_of_pos_right _ (by omega)

lemma cZ_le_SelBits (n s : ℕ) : cZ n s ≤ SelBits n s := by
  unfold cZ bB SelBits
  nlinarith [Nat.zero_le (n * s), Nat.zero_le (n * n * s), Nat.zero_le (n * n * n * s), Nat.zero_le (n * n),
    Nat.zero_le (n * n * n)]

lemma linW_exp_le_SelBits (n s : ℕ) : (n * (n + s + 3) + 2) * (2 * n + 2) ≤ SelBits n s := by
  unfold SelBits
  nlinarith [Nat.zero_le (n * s), Nat.zero_le (n * n * s), Nat.zero_le (n * n * n * s), Nat.zero_le (n * n),
    Nat.zero_le (n * n * n)]

lemma lam_nums (n : ℕ) : wB n ≤ 2 * (n + 1) ^ 2 ∧ fuelB n ≤ 4 * (n + 1) ^ 6 := by
  have hw : wB n ≤ 2 * (n + 1) ^ 2 := by unfold wB; nlinarith
  refine ⟨hw, ?_⟩
  unfold fuelB
  have hn : n ≤ n + 1 := Nat.le_succ n
  calc 2 * n * (n * (n * (n * wB n))) ≤ 2 * (n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * (2 * (n + 1) ^ 2)))) := by
        gcongr
    _ = 4 * (n + 1) ^ 6 := by ring

lemma ePhiE_le_cZ (n s : ℕ) : ePhiE n s ≤ cZ n s := by
  have e : ePhiE n s = (n + s) * n + 2 * n := by unfold ePhiE; ring
  unfold cZ; omega

lemma succ_le_SelBits (n s : ℕ) : s + 1 ≤ SelBits n s := by
  have e2 : SelBits n s = 4 * (n * n * n * s) + 12 * (n * n * s) + 12 * (n * s) + 4 * s +
      4 * (n * n * n) + 12 * (n * n) + 12 * n + 4 := by unfold SelBits; ring
  omega

lemma aS_le_SelBits (n s : ℕ) : aS n s ≤ SelBits n s := by
  have e1 : aS n s = n * n + n * s + 3 * n + 1 := by unfold aS; ring
  have e2 : SelBits n s = 4 * (n * n * n * s) + 12 * (n * n * s) + 12 * (n * s) + 4 * s +
      4 * (n * n * n) + 12 * (n * n) + 12 * n + 4 := by unfold SelBits; ring
  omega

/-- **The integers of the `Λ(B)` stage** are at most `16 (n+1)⁸`. -/
theorem lamBits_le (B : Mat n) (r : Fin n) : LamBits B r ((16 * (n + 1) ^ 8 : ℕ) : ℤ) := by
  obtain ⟨hw, hf⟩ := lam_nums n
  have p2 : (n + 1) ^ 2 ≤ (n + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p6 : (n + 1) ^ 6 ≤ (n + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p1 : n + 1 ≤ (n + 1) ^ 8 := Nat.le_self_pow (by norm_num) _
  have hκ : ∀ u v, |kap B r u v| ≤ 2 * n := fun u v => (kapC_spec B r u v).2.2
  set w := windW B (kap B r) ((n : ℤ) + 1) with hwdef
  have hwij : ∀ i j, |w i j| ≤ (wB n : ℤ) := abs_windW_le B hκ
  have hfuel : bfFuel w ≤ fuelB n := bfFuel_le B hκ
  have hW0 : (0 : ℤ) ≤ wB n := by positivity
  have hit : ∀ t ≤ bfFuel w, ∀ j, |(bfRound B w)^[t] 0 j| ≤ (fuelB n * wB n : ℕ) := by
    intro t ht j
    have := bfRound_iter_bounds B w (W := wB n) (fun i j => (abs_le.1 (hwij i j)).1) hW0 t j
    have ht' : (t : ℤ) * wB n ≤ (fuelB n * wB n : ℕ) := by
      push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht.trans hfuel) hW0
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hB16 : ((fuelB n * wB n + wB n : ℕ) : ℤ) ≤ ((16 * (n + 1) ^ 8 : ℕ) : ℤ) := by
    have : fuelB n * wB n + wB n ≤ 16 * (n + 1) ^ 8 := by
      calc fuelB n * wB n + wB n = (fuelB n + 1) * wB n := by ring
        _ ≤ (4 * (n + 1) ^ 6 + (n + 1) ^ 6) * (2 * (n + 1) ^ 2) := by
            gcongr; exact Nat.one_le_pow _ _ (by omega)
        _ = 10 * (n + 1) ^ 8 := by ring
        _ ≤ 16 * (n + 1) ^ 8 := by gcongr; norm_num
    exact_mod_cast this
  refine ⟨fun T v0 hT => ?_, fun u v => ⟨?_, ?_⟩, fun i j => ?_, ?_, ?_, fun t ht i j => ⟨?_, ?_⟩,
    fun v => ⟨?_, ?_⟩⟩
  · refine (cwTgtC_spec B T v0).2.2.trans ?_
    have : T.length - 2 ≤ 16 * (n + 1) ^ 8 := by omega
    exact_mod_cast this
  · refine (hκ u v).trans ?_
    have : 2 * n ≤ 16 * (n + 1) ^ 8 := by omega
    exact_mod_cast this
  · rw [abs_mul]
    have h1 : |((n : ℤ) + 1)| = ((n + 1 : ℕ) : ℤ) := by push_cast; exact abs_of_nonneg (by positivity)
    rw [h1]
    refine (mul_le_mul_of_nonneg_left (hκ u v) (by positivity)).trans ?_
    have : (n + 1) * (2 * n) ≤ 16 * (n + 1) ^ 8 := by
      calc (n + 1) * (2 * n) ≤ 2 * (n + 1) ^ 2 := by nlinarith
        _ ≤ 16 * (n + 1) ^ 8 := by omega
    exact_mod_cast this
  · refine (hwij i j).trans ?_
    have : wB n ≤ 16 * (n + 1) ^ 8 := by omega
    exact_mod_cast this
  · calc ∑ i, ∑ j, |w i j| ≤ ∑ _i : Fin n, ∑ _j : Fin n, (wB n : ℤ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hwij i j
      _ = ((n * (n * wB n) : ℕ) : ℤ) := by simp
      _ ≤ _ := by
          have : n * (n * wB n) ≤ 16 * (n + 1) ^ 8 := by
            calc n * (n * wB n) ≤ (n + 1) * ((n + 1) * (2 * (n + 1) ^ 2)) := by gcongr <;> omega
              _ = 2 * (n + 1) ^ 4 := by ring
              _ ≤ 16 * (n + 1) ^ 8 := by
                  have : (n + 1) ^ 4 ≤ (n + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
                  omega
          exact_mod_cast this
  · have : bfFuel w ≤ 16 * (n + 1) ^ 8 := by omega
    exact_mod_cast this
  · refine (hit t ht j).trans (le_trans ?_ hB16); push_cast; linarith
  · refine (abs_add_le _ _).trans ?_
    have := hit t ht i
    have := hwij i j
    refine le_trans ?_ hB16; push_cast at *; linarith
  · exact Int.emod_nonneg _ (by positivity)
  · have := Int.emod_lt_of_pos (bfIter B w (bfFuel w) 0 v) (show (0 : ℤ) < (n : ℤ) + 1 by positivity)
    have h2 : ((n : ℤ) + 1) ≤ ((16 * (n + 1) ^ 8 : ℕ) : ℤ) := by exact_mod_cast (show n + 1 ≤ 16 * (n + 1) ^ 8 by omega)
    linarith

/-- **The integers of the Perron-rule extension** are at most `16 (n+1)⁸`. -/
theorem extBits_le (B : Mat n) (o : Equiv.Perm (Fin n)) (sg : Fin n → SignType) :
    ExtBits B o sg ((16 * (n + 1) ^ 8 : ℕ) : ℤ) := by
  have hw : ∀ i j, |extW o sg i j| ≤ (n : ℤ) := fun i j => by
    have hn : 0 < n := Fin.pos i
    unfold extW
    split_ifs
    · simp
    · simp; omega
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hbig : ((n * n * n + n : ℕ) : ℤ) ≤ ((16 * (n + 1) ^ 8 : ℕ) : ℤ) := by
    have : n * n * n + n ≤ 16 * (n + 1) ^ 8 := by
      have h3 : n * n * n ≤ (n + 1) ^ 8 := by
        calc n * n * n ≤ (n + 1) * (n + 1) * (n + 1) := by gcongr <;> omega
          _ = (n + 1) ^ 3 := by ring
          _ ≤ (n + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have : n ≤ (n + 1) ^ 8 := (Nat.le_succ n).trans (Nat.le_self_pow (by norm_num) _)
      omega
    exact_mod_cast this
  have hit : ∀ t ≤ n * n, ∀ j, |(bfRound B (extW o sg))^[t] 0 j| ≤ ((n * n * n : ℕ) : ℤ) := by
    intro t ht j
    have := bfRound_iter_bounds B (extW o sg) (W := n) (fun i j => (abs_le.1 (hw i j)).1) hn0 t j
    have ht' : (t : ℤ) * n ≤ ((n * n * n : ℕ) : ℤ) := by
      push_cast; exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hn0
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  refine ⟨fun i j => ?_, fun t ht i j => ⟨?_, ?_⟩⟩
  · refine (hw i j).trans (le_trans ?_ hbig); push_cast; nlinarith
  · refine (hit t ht j).trans (le_trans ?_ hbig); push_cast; linarith
  · refine (abs_add_le _ _).trans (le_trans ?_ hbig)
    have := hit t ht i; have := hw i j; push_cast at *; linarith

/-- **The integers of the exact Perron signs** are at most `2^(cZ n s)` (and `linW ≤ 2^(SelBits n s)`). -/
theorem signBits_le (B' : Mat n) (o : Equiv.Perm (Fin n)) :
    SignBits B' o ((2 ^ SelBits n (Nat.size (maxAbs B')) : ℕ) : ℤ) := by
  set s := Nat.size (maxAbs B')
  set β := DecideW.betaW B'
  have hβ : β ≤ 2 ^ s := betaW_le_two_pow B'
  have hβ1 : 1 ≤ β := le_max_left _ _
  have hX : 2 ^ cZ n s ≤ 2 ^ SelBits n s := Nat.pow_le_pow_right (by norm_num) (cZ_le_SelBits n s)
  have hcz : ∀ e ≤ cZ n s, ((2 ^ e : ℕ) : ℤ) ≤ ((2 ^ SelBits n s : ℕ) : ℤ) := fun e he => by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) he).trans hX
  have hU := DecideW.abs_companionAt_le B' o
  have hUU := DecideW.abs_add_transpose_le hU
  have hA : ∀ i j, |phiIn B' o i j| ≤ (DecideW.ePhi n β : ℤ) := fun i j => DecideW.abs_Phi_le hU i j
  have hePhi : ((DecideW.ePhi n β : ℕ) : ℤ) ≤ ((2 ^ SelBits n s : ℕ) : ℤ) :=
    (by exact_mod_cast ePhi_le_two_pow (n := n) hβ : ((DecideW.ePhi n β : ℕ) : ℤ) ≤ ((2 ^ ePhiE n s : ℕ) : ℤ)).trans
      (hcz _ (ePhiE_le_cZ n s))
  have hbetaB : ((DecideW.betaB n β : ℕ) : ℤ) ≤ ((2 ^ SelBits n s : ℕ) : ℤ) :=
    (by exact_mod_cast betaB_le_two_pow (n := n) hβ : ((DecideW.betaB n β : ℕ) : ℤ) ≤ ((2 ^ bB n s : ℕ) : ℤ)).trans
      (hcz _ (by unfold cZ; omega))
  have hci : ((ciB n β : ℕ) : ℤ) ≤ ((2 ^ SelBits n s : ℕ) : ℤ) :=
    (by exact_mod_cast ciB_le_two_pow (n := n) hβ : ((ciB n β : ℕ) : ℤ) ≤ ((2 ^ (n + (n + s) * n) : ℕ) : ℤ)).trans
      (hcz _ (by unfold cZ; omega))
  have hZ : ((2 ^ cZ n s : ℕ) : ℤ) ≤ ((2 ^ SelBits n s : ℕ) : ℤ) := hcz _ le_rfl
  have hlen := length_adjC (phiIn B' o)
  have hBs : ∀ k r a, |((LinAlg.adjC n (phiIn B' o)).val.getD k 0) r a| ≤ (DecideW.betaB n β : ℤ) :=
    fun k r a => DecideW.abs_adjC_le hU k r a
  have hlamA : ∀ r a, Exact.lnorm (adjEntry (LinAlg.adjC n (phiIn B' o)).val r a) ≤ ((2 ^ cZ n s : ℕ) : ℤ) :=
    fun r a => (adjEntry_lnorm _ r a (fun k => hBs k r a)).trans (by
      rw [hlen]; exact_mod_cast lamA_le_two_pow hβ)
  have hlamZ : ∀ r i, Exact.lnorm (zPoly (LinAlg.adjC n (phiIn B' o)).val (companionInv (relabel o B')) r i) ≤
      ((2 ^ cZ n s : ℕ) : ℤ) :=
    fun r i => (zPoly_lnorm _ _ r i (fun k a => hBs k r a) (fun a => abs_companionInv_le B' o a i)).trans (by
      rw [hlen]; exact_mod_cast lamZ_le_two_pow hβ)
  have hβX : (β : ℤ) ≤ ((2 ^ SelBits n s : ℕ) : ℤ) := by
    have : β ≤ 2 ^ SelBits n s :=
      hβ.trans (Nat.pow_le_pow_right (by norm_num) (by have := succ_le_SelBits n s; omega))
    exact_mod_cast this
  have hR : ∀ M ∈ reflList B' o, ∀ i j, |M i j| ≤ ((1 + DecideW.aW β : ℕ) : ℤ) := fun M hM i j => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hM
    exact DecideW.abs_reflMat_simple_le hUU k i j
  have hsub : ∀ l : List (Mat n), l.Sublist (reflList B' o) → ∀ i j,
      |l.prod i j| ≤ ((((n * (1 + DecideW.aW β)) ^ l.length) : ℕ) : ℤ) := fun l hl i j =>
    DecideW.abs_list_prod_le l (fun M hM => hR M (hl.subset hM)) i j
  have hpowE : ∀ m ≤ n, 0 < n → ((((n * (1 + DecideW.aW β)) ^ m) : ℕ) : ℤ) ≤ ((2 ^ SelBits n s : ℕ) : ℤ) :=
    fun m hm hn => le_trans (by
      unfold DecideW.ePhi
      exact_mod_cast Nat.pow_le_pow_right (Nat.mul_pos hn (by omega)) hm) hePhi
  have hpowC : ∀ m ≤ n, 0 < n → ((((n * β) ^ m) : ℕ) : ℤ) ≤ ((2 ^ SelBits n s : ℕ) : ℤ) :=
    fun m hm hn => le_trans (by
      have : (n * β) ^ m ≤ ciB n β := by
        unfold ciB
        calc (n * β) ^ m ≤ (n * β) ^ n := Nat.pow_le_pow_right (Nat.mul_pos hn hβ1) hm
          _ ≤ n * (n * β) ^ n := Nat.le_mul_of_pos_left _ hn
      exact_mod_cast this) hci
  refine ⟨fun i j => (hU i j).trans hβX, fun i j => (hUU i j).trans ?_,
    fun l hl i j => (hsub l hl i j).trans (hpowE _ (hl.length_le.trans (by simp [reflList])) (Fin.pos i)),
    fun l hl hln M hM i j => ⟨?_, ?_⟩,
    fun i j => (hA i j).trans hePhi, ?_, fun k => ?_, fun k i j => (hBs k i j).trans hbetaB, ?_,
    fun k hk i j => (abs_strictUpper_pow_le B' o k i j).trans (hpowC k hk (Fin.pos i)),
    fun k hk i j => ?_, fun i j => ?_,
    fun i j => (abs_companionInv_le B' o i j).trans hci, fun k r i => ?_,
    fun r a => ⟨(hlamA r a).trans hZ, fun c hc => ((abs_le_lnorm _ c hc).trans (hlamA r a)).trans hZ⟩,
    fun r i => ⟨(hlamZ r i).trans hZ, fun c hc => ((abs_le_lnorm _ c hc).trans (hlamZ r i)).trans hZ⟩⟩
  · -- `U + Uᵀ`
    have : DecideW.aW β ≤ 2 ^ SelBits n s := by
      unfold DecideW.aW
      calc 2 * β ≤ 2 * 2 ^ s := by omega
        _ = 2 ^ (s + 1) := by ring
        _ ≤ 2 ^ SelBits n s := Nat.pow_le_pow_right (by norm_num) (succ_le_SelBits n s)
    exact_mod_cast this
  · -- a partial product times a reflection
    refine le_trans ?_ (hpowE (l.length + 1) hln (Fin.pos i))
    calc ∑ k, |l.prod i k * M k j| ≤ ∑ _k : Fin n,
          ((((n * (1 + DecideW.aW β)) ^ l.length) : ℕ) : ℤ) * ((1 + DecideW.aW β : ℕ) : ℤ) :=
          Finset.sum_le_sum fun k _ => by
            rw [abs_mul]; exact mul_le_mul (hsub l hl i k) (hR M hM k j) (abs_nonneg _) (by positivity)
      _ = ((((n * (1 + DecideW.aW β)) ^ (l.length + 1)) : ℕ) : ℤ) := by simp; ring
  · -- a reflection times a partial product
    refine le_trans ?_ (hpowE (l.length + 1) hln (Fin.pos i))
    calc ∑ k, |M i k * l.prod k j| ≤ ∑ _k : Fin n,
          ((1 + DecideW.aW β : ℕ) : ℤ) * ((((n * (1 + DecideW.aW β)) ^ l.length) : ℕ) : ℤ) :=
          Finset.sum_le_sum fun k _ => by
            rw [abs_mul]; exact mul_le_mul (hR M hM i k) (hsub l hl k j) (abs_nonneg _) (by positivity)
      _ = ((((n * (1 + DecideW.aW β)) ^ (l.length + 1)) : ℕ) : ℤ) := by simp; ring
  · -- `rowS Φ`
    have := (DecideW.rowS_Phi_le hU).trans (Sb_le_two_pow hβ)
    have h2 : 2 ^ aS n s ≤ 2 ^ SelBits n s := Nat.pow_le_pow_right (by norm_num) (aS_le_SelBits n s)
    exact_mod_cast this.trans h2
  · -- the characteristic polynomial
    rw [LinAlg.val_berkC, LinAlg.berk_getD]
    refine (LinAlg.abs_charpoly_coeff_le_nat hA k).trans ?_
    simpa [Fintype.card_fin, DecideW.betaB] using hbetaB
  · -- the operand bound of `LinAlg`
    have h1 := ePhi_succ_le (n := n) hβ
    have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have : LinAlg.linW n (DecideW.ePhi n β) ≤ 2 ^ SelBits n s := by
      unfold LinAlg.linW
      calc (2 * (n + 1) * (DecideW.ePhi n β + 1)) ^ (2 * n + 2)
          ≤ (2 ^ 1 * 2 ^ n * 2 ^ (ePhiE n s + 1)) ^ (2 * n + 2) := by gcongr; norm_num
        _ = 2 ^ ((n * (n + s + 3) + 2) * (2 * n + 2)) := by
            simp only [← pow_add, ← pow_mul]; congr 1; unfold ePhiE; ring
        _ ≤ 2 ^ SelBits n s := Nat.pow_le_pow_right (by norm_num) (linW_exp_le_SelBits n s)
    exact_mod_cast this
  · -- the products `N^k N`
    refine le_trans ?_ (hpowC (k + 1) hk (Fin.pos i))
    calc ∑ l, |(strictUpper (relabel o B') ^ k) i l * strictUpper (relabel o B') l j|
        ≤ ∑ _l : Fin n, ((((n * β) ^ k) : ℕ) : ℤ) * (β : ℤ) := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_strictUpper_pow_le B' o k i l) (abs_strictUpper_relabel_le B' o l j)
            (abs_nonneg _) (by positivity)
      _ = ((((n * β) ^ (k + 1)) : ℕ) : ℤ) := by simp; ring
  · -- the sum of the powers
    have hn : 0 < n := Fin.pos i
    refine le_trans ?_ hci
    calc ∑ k ∈ Finset.range n, |(strictUpper (relabel o B') ^ k) i j|
        ≤ ∑ _k ∈ Finset.range n, (((n * β) ^ n : ℕ) : ℤ) := Finset.sum_le_sum fun k hk =>
          (abs_strictUpper_pow_le B' o k i j).trans (by
            exact_mod_cast Nat.pow_le_pow_right (Nat.mul_pos hn hβ1) (le_of_lt (Finset.mem_range.1 hk)))
      _ = ciB n β := by simp [ciB]
  · -- the coefficients of `z`
    refine le_trans ?_ hZ
    calc ∑ a, |companionInv (relabel o B') a i * ((LinAlg.adjC n (phiIn B' o)).val.getD k 0) r a|
        ≤ ∑ _a : Fin n, ((ciB n β * DecideW.betaB n β : ℕ) : ℤ) := Finset.sum_le_sum fun a _ => by
          rw [abs_mul]; push_cast
          exact mul_le_mul (abs_companionInv_le B' o a i) (hBs k r a) (abs_nonneg _) (by positivity)
      _ = ((n * (ciB n β * DecideW.betaB n β) : ℕ) : ℤ) := by simp
      _ ≤ ((2 ^ cZ n s : ℕ) : ℤ) := by
          have h1 := lamZ_le_two_pow (n := n) hβ
          have h2 : n * (ciB n β * DecideW.betaB n β) ≤ n * (n * (ciB n β * DecideW.betaB n β)) := by
            rcases Nat.eq_zero_or_pos n with h | h
            · simp [h]
            · exact Nat.le_mul_of_pos_left _ h
          exact_mod_cast h2.trans h1

/-- **Bit sizes of SELECT.** For every input `B'`, root `r`, order `o` and sign vector `sg` (in particular for those
used by `candidatesC`: `r = 0`, `o = lambdaOrder B' 0`, `sg = perronSign B' o 0`), every integer of the three families
has absolute value at most `2^(SelBits n s)`, `s = Nat.size (maxAbs B')`. -/
theorem select_bits (B' : Mat n) (r : Fin n) (o : Equiv.Perm (Fin n)) (sg : Fin n → SignType) :
    LamBits B' r ((2 ^ SelBits n (Nat.size (maxAbs B')) : ℕ) : ℤ) ∧
      ExtBits B' o sg ((2 ^ SelBits n (Nat.size (maxAbs B')) : ℕ) : ℤ) ∧
      SignBits B' o ((2 ^ SelBits n (Nat.size (maxAbs B')) : ℕ) : ℤ) := by
  have h16 : ((16 * (n + 1) ^ 8 : ℕ) : ℤ) ≤ ((2 ^ SelBits n (Nat.size (maxAbs B')) : ℕ) : ℤ) := by
    exact_mod_cast (polyN_le n).trans (Nat.pow_le_pow_right (by norm_num) (le_SelBits_base n _))
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lamBits_le B' r
  obtain ⟨e1, e2⟩ := extBits_le B' o sg
  refine ⟨⟨fun T v0 hT => (l1 T v0 hT).trans h16, fun u v => ⟨(l2 u v).1.trans h16, (l2 u v).2.trans h16⟩,
    fun i j => (l3 i j).trans h16, l4.trans h16, l5.trans h16,
    fun t ht i j => ⟨(l6 t ht i j).1.trans h16, (l6 t ht i j).2.trans h16⟩,
    fun v => ⟨(l7 v).1, (l7 v).2.trans h16⟩⟩,
    ⟨fun i j => (e1 i j).trans h16, fun t ht i j => ⟨(e2 t ht i j).1.trans h16, (e2 t ht i j).2.trans h16⟩⟩,
    signBits_le B' o⟩

/-- An integer bounded by `2^(SelBits n s)` has at most `SelBits n s + 1` bits. -/
lemma bits_le_SelBits {x : ℤ} {n s : ℕ} (h : |x| ≤ ((2 ^ SelBits n s : ℕ) : ℤ)) :
    LinAlg.bits x ≤ SelBits n s + 1 :=
  (LinAlg.bits_le_size h).trans (size_le_of_le_two_pow le_rfl)

/-! ### A monomial form of `SelP` -/

lemma npow_le (n : ℕ) {a b : ℕ} (h : a ≤ b) : (n + 1) ^ a ≤ (n + 1) ^ b := Nat.pow_le_pow_right (by omega) h

lemma lamP_le (n : ℕ) : lamP n ≤ 549 * (n + 1) ^ 8 := by
  have hn : n ≤ n + 1 := Nat.le_succ n
  have h1 : 1 ≤ n + 1 := by omega
  have p2 := npow_le n (show 2 ≤ 8 by norm_num)
  have p3 := npow_le n (show 3 ≤ 8 by norm_num)
  have p6 := npow_le n (show 6 ≤ 8 by norm_num)
  have p0 : 1 ≤ (n + 1) ^ 8 := Nat.one_le_pow _ _ (by omega)
  have p1 : n + 1 ≤ (n + 1) ^ 8 := Nat.le_self_pow (by norm_num) _
  have hbfs : n + n * bfsRoundC n ≤ 4 * (n + 1) ^ 3 := by unfold bfsRoundC; nlinarith
  have hcw : cwB (2 * n + 1) ≤ 512 * (n + 1) ^ 6 := by
    unfold cwB nodeC
    have a1 : (2 * n + 1) ^ 3 + 1 ≤ 8 * (n + 1) ^ 3 := by nlinarith
    calc ((2 * n + 1) ^ 3 + 1) * (8 * (2 * n + 1 + 1) ^ 3) ≤ (8 * (n + 1) ^ 3) * (8 * (2 * (n + 1)) ^ 3) := by
          gcongr; omega
      _ = 512 * (n + 1) ^ 6 := by ring
  have hkap : n * (n * kapB n) ≤ 517 * (n + 1) ^ 8 := by
    have : kapB n ≤ 517 * (n + 1) ^ 6 := by
      unfold kapB
      have : 2 * n + 5 ≤ 5 * (n + 1) ^ 6 := by
        have := npow_le n (show 1 ≤ 6 by norm_num); simp at this; omega
      omega
    calc n * (n * kapB n) ≤ (n + 1) * ((n + 1) * (517 * (n + 1) ^ 6)) := by gcongr
      _ = 517 * (n + 1) ^ 8 := by ring
  have hw : wTick n ≤ 10 * (n + 1) ^ 2 := by unfold wTick; nlinarith
  have hf : fuelB n * bfRoundC n ≤ 12 * (n + 1) ^ 8 := by
    have h1 : fuelB n ≤ 4 * (n + 1) ^ 6 := by
      unfold fuelB wB
      calc 2 * n * (n * (n * (n * ((n + 1) * (2 * n + 1))))) ≤
          2 * (n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * ((n + 1) * (2 * (n + 1)))))) := by gcongr; omega
        _ = 4 * (n + 1) ^ 6 := by ring
    have h2 : bfRoundC n ≤ 3 * (n + 1) ^ 2 := by unfold bfRoundC; nlinarith
    calc fuelB n * bfRoundC n ≤ (4 * (n + 1) ^ 6) * (3 * (n + 1) ^ 2) := Nat.mul_le_mul h1 h2
      _ = 12 * (n + 1) ^ 8 := by ring
  have hs : sortTick n ≤ 6 * (n + 1) ^ 2 := by unfold sortTick; nlinarith
  unfold lamP
  omega

lemma extP_le (n : ℕ) : extP n ≤ 14 * (n + 1) ^ 4 := by
  have p2 := npow_le n (show 2 ≤ 4 by norm_num)
  have h2 : bfRoundC n ≤ 3 * (n + 1) ^ 2 := by unfold bfRoundC; nlinarith
  have h3 : n * n * bfRoundC n ≤ 3 * (n + 1) ^ 4 := by
    calc n * n * bfRoundC n ≤ (n + 1) * (n + 1) * (3 * (n + 1) ^ 2) := by gcongr <;> omega
      _ = 3 * (n + 1) ^ 4 := by ring
  have h4 : extTick n ≤ 5 * (n + 1) ^ 2 := by unfold extTick; nlinarith
  have h5 : sortTick n ≤ 6 * (n + 1) ^ 2 := by unfold sortTick; nlinarith
  unfold extP; omega

lemma sigB_le {d ℓ m a c N S : ℕ} (hN1 : 1 ≤ N) (hS1 : 1 ≤ S) (hd : d + 2 ≤ 2 * N) (hd1 : d + 1 ≤ N)
    (hl : ℓ + 1 ≤ N) (hm : m + 1 ≤ N) (ha : a ≤ 4 * (N ^ 2 * S)) (hc : c ≤ 4 * (N ^ 3 * S)) :
    sigB d ℓ m a c ≤ 2 ^ 17 * (N ^ 16 * S ^ 3) := by
  have q1 : N ^ 2 * S ≤ N ^ 4 * S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN1 (by norm_num))
  have q2 : N ^ 3 * S ≤ N ^ 4 * S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN1 (by norm_num))
  have q0 : 1 ≤ N ^ 4 * S := Nat.mul_le_mul (Nat.one_le_pow _ _ hN1) hS1
  have qN : N ≤ N ^ 4 * S := (Nat.le_self_pow (by norm_num) N).trans (Nat.le_mul_of_pos_right _ hS1)
  have he : a + 2 + ℓ + (m + 1) * (c + a * ℓ) ≤ 15 * (N ^ 4 * S) := by
    have h1 : (m + 1) * (c + a * ℓ) ≤ N * (4 * (N ^ 3 * S) + 4 * (N ^ 2 * S) * N) := by
      gcongr; omega
    have e : N * (4 * (N ^ 3 * S) + 4 * (N ^ 2 * S) * N) = 8 * (N ^ 4 * S) := by ring
    omega
  unfold sigB
  generalize a + 2 + ℓ + (m + 1) * (c + a * ℓ) = e at he
  have hE : e + a + c + 6 ≤ 29 * (N ^ 4 * S) := by omega
  have hE3 : e + 3 ≤ 29 * (N ^ 4 * S) := by omega
  generalize e + a + c + 6 = E at hE
  generalize hX : N ^ 4 * S = X at hE hE3
  have hl' : ℓ ≤ N := by omega
  calc (e + 3) * (d + 2) ^ 2 * ((d + 1) * E) ^ 2 + (ℓ + 1) ^ 2 * (ℓ * E) ^ 2
      ≤ (29 * X) * (2 * N) ^ 2 * (N * (29 * X)) ^ 2 + N ^ 2 * (N * (29 * X)) ^ 2 := by gcongr
    _ = 97556 * (N ^ 4 * X ^ 3) + 841 * (N ^ 4 * X ^ 2) := by ring
    _ ≤ 2 ^ 17 * (N ^ 16 * S ^ 3) := by
        rw [← hX]
        have e1 : N ^ 4 * (N ^ 4 * S) ^ 3 = N ^ 16 * S ^ 3 := by ring
        have e2 : N ^ 4 * (N ^ 4 * S) ^ 2 = N ^ 12 * S ^ 2 := by ring
        have h : N ^ 12 * S ^ 2 ≤ N ^ 16 * S ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hN1 (by norm_num)) (Nat.pow_le_pow_right hS1 (by norm_num))
        rw [e1, e2]; norm_num; omega

lemma aS_le_mono (n s : ℕ) : aS n s ≤ 4 * ((n + 1) ^ 2 * (s + 1)) := by
  have e1 : aS n s = n * n + n * s + 3 * n + 1 := by unfold aS; ring
  have e2 : 4 * ((n + 1) ^ 2 * (s + 1)) = 4 * (n * n * s) + 8 * (n * s) + 4 * s + 4 * (n * n) + 8 * n + 4 := by
    ring
  omega

lemma sigP_le (n s : ℕ) : sigP n s ≤ 2 ^ 17 * (n + 1) ^ 16 * (s + 1) ^ 3 := by
  rw [mul_assoc]
  refine sigB_le (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (aS_le_mono n s) ?_
  have := cZ_le_SelBits n s
  unfold SelBits at this
  linarith

lemma psP_le (n s : ℕ) : psP n s ≤ 277526 * (n + 1) ^ 18 * (s + 1) ^ 3 := by
  obtain ⟨N, hN⟩ : ∃ N, N = n + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = s + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by omega
  have hS1 : 1 ≤ S := by omega
  have hnN : n ≤ N := by omega
  have hsig := sigP_le n s
  rw [← hN, ← hS] at hsig
  have hsig' : sigP n s ≤ 2 ^ 17 * (N ^ 16 * S ^ 3) := by rw [← mul_assoc]; exact hsig
  have X : ∀ k j, k ≤ 18 → j ≤ 3 → N ^ k * S ^ j ≤ N ^ 18 * S ^ 3 := fun k j hk hj =>
    Nat.mul_le_mul (Nat.pow_le_pow_right hN1 hk) (Nat.pow_le_pow_right hS1 hj)
  have hcp : DecideW.cPre n ≤ 7 * (N ^ 4 * S ^ 0) := by
    unfold DecideW.cPre; rw [pow_zero, mul_one]
    calc 3 * n * n + n * (2 * n * n + 2 * n * n * n) ≤ 3 * N * N + N * (2 * N * N + 2 * N * N * N) := by gcongr
      _ ≤ 7 * N ^ 4 := by nlinarith [Nat.pow_le_pow_right hN1 (show 2 ≤ 4 by norm_num),
            Nat.pow_le_pow_right hN1 (show 3 ≤ 4 by norm_num)]
  have hph : ePhiE n s + 2 ≤ 4 * (N ^ 2 * S) := by
    unfold ePhiE
    have : n * (n + s + 2) + 2 ≤ N * (N + S) + 2 := by subst hN hS; nlinarith
    have e : N * (N + S) = N ^ 2 + N * S := by ring
    have h1 : N ^ 2 ≤ N ^ 2 * S := Nat.le_mul_of_pos_right _ hS1
    have h2 : N * S ≤ N ^ 2 * S := by rw [sq, mul_assoc]; exact Nat.le_mul_of_pos_left _ hN1
    have h3 : 1 ≤ N ^ 2 * S := Nat.mul_le_mul (Nat.one_le_pow _ _ hN1) hS1
    omega
  have hbig : 384 * (n + 1) ^ 8 * (ePhiE n s + 2) ^ 2 + 576 * (n + 1) ^ 8 * (ePhiE n s + 2) ^ 2 ≤
      15360 * (N ^ 12 * S ^ 2) := by
    rw [← hN]
    calc 384 * N ^ 8 * (ePhiE n s + 2) ^ 2 + 576 * N ^ 8 * (ePhiE n s + 2) ^ 2
        ≤ 384 * N ^ 8 * (4 * (N ^ 2 * S)) ^ 2 + 576 * N ^ 8 * (4 * (N ^ 2 * S)) ^ 2 := by gcongr
      _ = 15360 * (N ^ 12 * S ^ 2) := by ring
  have hrow : rowTick n ≤ 4 * (N ^ 2 * S ^ 0) := by unfold rowTick; rw [pow_zero, mul_one]; subst hN; nlinarith
  have hadj : n * (n * (adjTick n + sigP n s)) ≤ 2 * (N ^ 4 * S ^ 0) + 2 ^ 17 * (N ^ 18 * S ^ 3) := by
    have h1 : adjTick n ≤ 2 * N ^ 2 := by unfold adjTick; subst hN; nlinarith
    calc n * (n * (adjTick n + sigP n s)) ≤ N * (N * (2 * N ^ 2 + 2 ^ 17 * (N ^ 16 * S ^ 3))) := by gcongr
      _ = 2 * (N ^ 4 * S ^ 0) + 2 ^ 17 * (N ^ 18 * S ^ 3) := by ring
  have hz : n * (zTick n + sigP n s) ≤ 4 * (N ^ 3 * S ^ 0) + 2 ^ 17 * (N ^ 17 * S ^ 3) := by
    have h1 : zTick n ≤ 4 * N ^ 2 := by unfold zTick; subst hN; nlinarith
    calc n * (zTick n + sigP n s) ≤ N * (4 * N ^ 2 + 2 ^ 17 * (N ^ 16 * S ^ 3)) := by gcongr
      _ = 4 * (N ^ 3 * S ^ 0) + 2 ^ 17 * (N ^ 17 * S ^ 3) := by ring
  have hnn : n * n ≤ 1 * (N ^ 2 * S ^ 0) := by rw [pow_zero, mul_one, one_mul, sq]; exact Nat.mul_le_mul hnN hnN
  have hci : ciTick n ≤ 4 * (N ^ 4 * S ^ 0) := by
    unfold ciTick; rw [pow_zero, mul_one]
    calc n * n + n * (2 * n * n * n) + n * (n * n) ≤ N * N + N * (2 * N * N * N) + N * (N * N) := by gcongr
      _ ≤ 4 * N ^ 4 := by nlinarith [Nat.pow_le_pow_right hN1 (show 2 ≤ 4 by norm_num),
            Nat.pow_le_pow_right hN1 (show 3 ≤ 4 by norm_num)]
  have x1 := X 4 0 (by norm_num) (by norm_num)
  have x2 := X 12 2 (by norm_num) (by norm_num)
  have x3 := X 2 0 (by norm_num) (by norm_num)
  have x4 := X 3 0 (by norm_num) (by norm_num)
  have x5 := X 17 3 (by norm_num) (by norm_num)
  have e : 277526 * (n + 1) ^ 18 * (s + 1) ^ 3 = 277526 * (N ^ 18 * S ^ 3) := by rw [hN, hS]; ring
  rw [e]
  unfold psP
  omega

/-- **`SelP` is at most `2¹⁹ (n+1)¹⁸ (s+1)³`.** -/
theorem SelP_le (n s : ℕ) : SelP n s ≤ 2 ^ 19 * (n + 1) ^ 18 * (s + 1) ^ 3 := by
  have h1 := lamP_le n
  have h2 := psP_le n s
  have h3 := extP_le n
  have p8 : (n + 1) ^ 8 * 1 ≤ (n + 1) ^ 18 * (s + 1) ^ 3 :=
    Nat.mul_le_mul (npow_le n (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have p4 : (n + 1) ^ 4 * 1 ≤ (n + 1) ^ 18 * (s + 1) ^ 3 :=
    Nat.mul_le_mul (npow_le n (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have e1 : 277526 * (n + 1) ^ 18 * (s + 1) ^ 3 = 277526 * ((n + 1) ^ 18 * (s + 1) ^ 3) := by ring
  have e2 : 2 ^ 19 * (n + 1) ^ 18 * (s + 1) ^ 3 = 524288 * ((n + 1) ^ 18 * (s + 1) ^ 3) := by ring
  rw [e1] at h2; rw [e2]
  unfold SelP
  omega

/-- **The cost of SELECT, monomial form.** -/
theorem cost_candidatesC_le_monomial (B' : Mat n) :
    (candidatesC B').cost ≤ 2 ^ 19 * (n + 1) ^ 18 * (Nat.size (maxAbs B') + 1) ^ 3 :=
  (cost_candidatesC_le B').trans (SelP_le n _)

/-! ### The decision procedure with SELECT charged -/

/-- `DecideW.decidePW` with the SELECT stage charged. -/
def decidePWS (B' : Mat n) : Costed Bool :=
  candidatesC B' >>= fun cs => DecideW.anyL cs (DecideW.runSeed B')

theorem val_decidePWS (B' : Mat n) : (decidePWS B').val = (DecideW.decidePW B').val := by
  simp only [decidePWS, val_bind, val_candidatesC, DecideW.decidePW]

/-- **The cost of the decision procedure on connected wild inputs, SELECT included.** -/
theorem cost_decidePWS_le (B' : Mat n) :
    (decidePWS B').cost ≤ SelP n (Nat.size (maxAbs B')) + DecideW.costW n (DecideW.betaW B') := by
  simp only [decidePWS, cost_bind, val_candidatesC]
  exact Nat.add_le_add (cost_candidatesC_le B') (DecideW.cost_decidePW_le B')

end SelC

end QuiverMutation

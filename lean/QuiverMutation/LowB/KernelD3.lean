import QuiverMutation.KDesc.Descent

/-!
# Greedy kernel descent needs `Θ(max entry)` steps (the 5-vertex example D3)

`docs/kernel-descent/PROVER-PROMPT-DECIDE.md`, D3, and DESCENT.md ("Cost"): for the corank-1 strict source
`S₁ = [[0,−2,4,−4,−4],[2,0,−4,−2,4],[−4,4,0,4,4],[4,2,−4,0,−4],[4,−4,−4,4,0]]`, `v = (5,2,4,1,2)`, the greedy
ascent (mutate at the strict-increase index `≠` the previous one minimizing `S_k − 2v_k`) alternates the vertices
`0, 1` (a Kronecker pair, `b₀₁ = −2`), and entries grow linearly.

* `stD3 N`: the state after the `N` alternating mutations `0, 1, 0, 1, …` (`St.run`); closed forms `stD3_even`,
  `stD3_odd`;
* `maxEntry_stD3`: for `N ≥ 3` the largest absolute entry of the matrix is exactly `8N − 4`;
* `kd3_descent_length`: from `stD3 N`, **every** maximal kernel descent (any order of descents; KDesc Theorem A)
  has exactly `N` steps and returns to `(S₁, v)`, and no descent path is longer.
So greedy kernel descent from an input with largest entry `M = 8N − 4` takes exactly `(M + 4)/8` steps: `Θ(M)`.
-/

namespace QuiverMutation.LowB

open Matrix QuiverMutation KDesc Tang

/-- The strict source `S₁` of D3. -/
def S1 : Mat 5 := !![0, -2, 4, -4, -4; 2, 0, -4, -2, 4; -4, 4, 0, 4, 4; 4, 2, -4, 0, -4; 4, -4, -4, 4, 0]

/-- Its kernel vector `v = (5, 2, 4, 1, 2)`. -/
def v1 : Vec 5 := ![5, 2, 4, 1, 2]

lemma isStrictSource_S1 : IsStrictSource S1 v1 := by decide

/-- The alternating word `0, 1, 0, 1, …` of length `N`. -/
def altW (N : ℕ) : List (Fin 5) := (List.range N).map fun i => if i % 2 = 0 then 0 else 1

/-- The state after `N` alternating mutations. -/
def stD3 (N : ℕ) : St (Fin 5) := (⟨S1, v1⟩ : St (Fin 5)).run (altW N)

/-- The matrix at time `2m` (`m ≥ 1`). -/
def Bev (m : ℤ) : Mat 5 := !![0, -2, 4, 12 * m - 8, 16 * m - 4;
  2, 0, -4, 14 - 12 * m, 12 - 16 * m;
  -4, 4, 0, -20, -12;
  8 - 12 * m, 12 * m - 14, 20, 0, 4;
  4 - 16 * m, 16 * m - 12, 12, -4, 0]

/-- The matrix at time `2m + 1` (`m ≥ 1`). -/
def Bod (m : ℤ) : Mat 5 := !![0, 2, -4, 8 - 12 * m, 4 - 16 * m;
  -2, 0, 4, 12 * m - 2, 16 * m + 4;
  4, -4, 0, -20, -12;
  12 * m - 8, 2 - 12 * m, 20, 0, 4;
  16 * m - 4, -16 * m - 4, 12, -4, 0]

/-- The kernel vector at time `2m`. -/
def vev (m : ℤ) : Vec 5 := ![22 * m - 11, 22 * m, 4, 1, 2]

/-- The kernel vector at time `2m + 1`. -/
def vod (m : ℤ) : Vec 5 := ![22 * m + 11, 22 * m, 4, 1, 2]

lemma altW_succ (N : ℕ) : altW (N + 1) = altW N ++ [if N % 2 = 0 then 0 else 1] := by
  simp [altW, List.range_succ]

lemma stD3_succ (N : ℕ) : stD3 (N + 1) = (stD3 N).mut (if N % 2 = 0 then 0 else 1) := by
  rw [stD3, altW_succ, St.run_concat]; rfl

lemma budget_ev (m : ℤ) (hm : 1 ≤ m) : budget (Bev m) (vev m) 0 = 44 * m := by
  simp [budget, Fin.sum_univ_five, Bev, vev, pos]
  rw [max_eq_left (by omega), max_eq_left (by omega)]; ring

lemma budget_od (m : ℤ) (hm : 1 ≤ m) : budget (Bod m) (vod m) 1 = 44 * m + 22 := by
  simp [budget, Fin.sum_univ_five, Bod, vod, pos]
  rw [max_eq_left (by omega), max_eq_left (by omega)]; ring

lemma mut_ev (m : ℤ) (hm : 1 ≤ m) : (⟨Bev m, vev m⟩ : St (Fin 5)).mut 0 = ⟨Bod m, vod m⟩ := by
  ext i j
  · simp only [St.mut_B, ← mutate_eq_gmutate]
    fin_cases i <;> fin_cases j <;> simp [mutate, Bev, Bod, pos] <;>
      (try simp (disch := omega) only [max_eq_left, max_eq_right]) <;> (try ring_nf) <;> omega
  · rw [St.mut_v, transport, budget_ev m hm]
    fin_cases i <;> simp [vev, vod] <;> ring

lemma mut_od (m : ℤ) (hm : 1 ≤ m) : (⟨Bod m, vod m⟩ : St (Fin 5)).mut 1 = ⟨Bev (m + 1), vev (m + 1)⟩ := by
  ext i j
  · simp only [St.mut_B, ← mutate_eq_gmutate]
    fin_cases i <;> fin_cases j <;> simp [mutate, Bev, Bod, pos] <;>
      (try simp (disch := omega) only [max_eq_left, max_eq_right]) <;> (try ring_nf) <;> omega
  · rw [St.mut_v, transport, budget_od m hm]
    fin_cases i <;> simp [vev, vod] <;> ring

lemma stD3_two : stD3 2 = ⟨Bev 1, vev 1⟩ := by
  ext i j <;> fin_cases i <;> (try fin_cases j) <;> decide

/-- Closed forms along the walk. -/
theorem stD3_closed (m : ℕ) :
    stD3 (2 * (m + 1)) = ⟨Bev (m + 1), vev (m + 1)⟩ ∧ stD3 (2 * (m + 1) + 1) = ⟨Bod (m + 1), vod (m + 1)⟩ := by
  induction m with
  | zero =>
    refine ⟨stD3_two, ?_⟩
    rw [stD3_succ, stD3_two, if_pos (by decide)]
    exact_mod_cast mut_ev 1 le_rfl
  | succ m ih =>
    have h1 : stD3 (2 * (m + 1 + 1)) = ⟨Bev (m + 1 + 1), vev (m + 1 + 1)⟩ := by
      rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 1 + 1 by ring, stD3_succ, ih.2,
        if_neg (by omega)]
      exact mut_od _ (by omega)
    refine ⟨h1, ?_⟩
    rw [stD3_succ, h1, if_pos (by omega)]
    push_cast
    exact mut_ev _ (by omega)

/-- Every step of the alternating walk strictly increases the transported coordinate. -/
lemma sInc_stD3 (N : ℕ) : SInc (stD3 N) (if N % 2 = 0 then 0 else 1) := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · interval_cases N <;> (unfold SInc; decide)
  · obtain ⟨m, hm | hm⟩ : ∃ m, N = 2 * (m + 1) ∨ N = 2 * (m + 1) + 1 := ⟨N / 2 - 1, by omega⟩
    · subst hm
      rw [(stD3_closed m).1, if_pos (by omega)]
      unfold SInc
      rw [show (⟨Bev (↑m + 1), vev (↑m + 1)⟩ : St (Fin 5)).B = Bev (↑m + 1) from rfl,
        show (⟨Bev (↑m + 1), vev (↑m + 1)⟩ : St (Fin 5)).v = vev (↑m + 1) from rfl, budget_ev _ (by omega)]
      simp [vev]; omega
    · subst hm
      rw [(stD3_closed m).2, if_neg (by omega)]
      unfold SInc
      rw [show (⟨Bod (↑m + 1), vod (↑m + 1)⟩ : St (Fin 5)).B = Bod (↑m + 1) from rfl,
        show (⟨Bod (↑m + 1), vod (↑m + 1)⟩ : St (Fin 5)).v = vod (↑m + 1) from rfl, budget_od _ (by omega)]
      simp [vod]; omega

/-- **Linear growth**: for `N ≥ 3` the largest absolute entry of the matrix of `stD3 N` is exactly `8N − 4`. -/
theorem maxEntry_stD3 (N : ℕ) (hN : 3 ≤ N) :
    (∀ i j, |(stD3 N).B i j| ≤ 8 * N - 4) ∧ ∃ i j, |(stD3 N).B i j| = 8 * N - 4 := by
  obtain ⟨m, hm | hm⟩ : ∃ m, N = 2 * (m + 1) ∨ N = 2 * (m + 1) + 1 := ⟨N / 2 - 1, by omega⟩
  · subst hm
    rw [(stD3_closed m).1]
    refine ⟨fun i j => ?_, 0, 4, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Bev, abs_le] <;> omega
    · simp [Bev]; rw [abs_of_nonneg (by omega)]; ring
  · subst hm
    rw [(stD3_closed m).2]
    refine ⟨fun i j => ?_, 1, 4, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Bod, abs_le] <;> omega
    · simp [Bod]; rw [abs_of_nonneg (by omega)]; ring

/-! ### The descent length -/

lemma descPath_append {act : Fin 5 → Prop} :
    ∀ (l₁ l₂ : List (Fin 5)) (s : St (Fin 5)), DescPath act l₁ s → DescPath act l₂ (s.run l₁) →
      DescPath act (l₁ ++ l₂) s
  | [], _, _, _, h => h
  | _ :: l₁, l₂, _, ⟨h1, h2, h3⟩, h => ⟨h1, h2, descPath_append l₁ l₂ _ h3 h⟩

/-- Reversing a strict path from a good state gives a descent path back. -/
lemma descPath_reverse_of_strict :
    ∀ (ks : List (Fin 5)) (s : St (Fin 5)), Good allAct s → StrictPath allAct ks s →
      DescPath allAct ks.reverse (s.run ks)
  | [], _, _, _ => trivial
  | k :: ks, s, hs, ⟨_, hk, hp⟩ => by
    rw [List.reverse_cons]
    refine descPath_append _ _ _ (descPath_reverse_of_strict ks (s.mut k) (hs.mut trivial) hp) ?_
    rw [St.run_cons, St.run_reverse (hs.mut trivial) (allAct_mem ks)]
    exact ⟨trivial, isDesc_mut_of_sInc hs trivial hk, trivial⟩

lemma strictPath_altW (N : ℕ) : StrictPath allAct (altW N) (⟨S1, v1⟩ : St (Fin 5)) := by
  induction N with
  | zero => trivial
  | succ N ih =>
    rw [altW_succ, StrictPath.append_iff]
    refine ⟨ih, ?_⟩
    rw [StrictPath.singleton_iff]
    exact ⟨trivial, sInc_stD3 N⟩

/-- **Greedy kernel descent needs exactly `N` steps from `stD3 N`.** Every descent path from `stD3 N` (any choice of
descents) has at most `N` steps; every maximal one has exactly `N` steps and ends at the strict source `(S₁, v)`;
one exists. With `maxEntry_stD3`, from an input with largest entry `M = 8N − 4` (`N ≥ 3`) the descent takes exactly
`(M + 4)/8` steps. -/
theorem kd3_descent_length (N : ℕ) :
    (∀ ds, DescPath allAct ds (stD3 N) → ds.length ≤ N) ∧
    (∀ ds, DescPath allAct ds (stD3 N) → NoDesc allAct ((stD3 N).run ds) →
      ds.length = N ∧ (stD3 N).run ds = ⟨S1, v1⟩) ∧
    (∃ ds, DescPath allAct ds (stD3 N) ∧ NoDesc allAct ((stD3 N).run ds)) := by
  obtain ⟨L, h1, h2, h3, -⟩ := descent_theorem isStrictSource_S1 (altW N)
  have hrev := descPath_reverse_of_strict (altW N) _ isStrictSource_S1.good (strictPath_altW N)
  have hno : NoDesc allAct ((stD3 N).run (altW N).reverse) := by
    rw [stD3, St.run_reverse isStrictSource_S1.good (allAct_mem _)]
    exact fun k _ => not_isDesc_of_sInc (isStrictSource_S1.sInc k)
  have hL : L = N := by
    have := (h2 _ hrev hno).1
    simp [altW] at this
    omega
  subst hL
  exact ⟨h1, h2, h3⟩

end QuiverMutation.LowB

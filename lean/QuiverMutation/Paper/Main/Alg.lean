import QuiverMutation.Paper.Heights.Setting
import QuiverMutation.Paper.Heights.SizesM
import QuiverMutation.Paper.Descent.Complete
import QuiverMutation.Paper.Descent.Sound
import QuiverMutation.Paper.Leaf.Defs

/-!
# Paper §8.2: Algorithm 8.1

"Recognizing mutation-acyclic quivers in polynomial time", Algorithm 8.1 (alg:main). Input: the
exchange matrix `B` of a connected quiver (`B : Mat (m + 1)`).

1. Compute the exponents `k_ij` of Lemma 4.3 (`coeff B`), the matrix `M(t)` (`pencilM B (coeff B) t`),
   `S = M(1)` (`Smat B`, `text_4_S`) and `f = det M(t)` (`fPen B t`).
2. If `S` is positive semidefinite, then for `v = 1, …, n` run steps 1 and 3–6 on the quiver `B̂_v`
   (`leaf B v`), and answer yes if one of these runs answers yes, no otherwise.
3. Otherwise, if `f` is not a monic polynomial of degree `n`, answer no. Isolate the largest real root
   `ρ` of `f`. If `ρ ≤ 1` or `ρ` is a multiple root, answer no. Compute the signs of the entries of a
   nonzero column `z` of `adj M(ρ)`; if there is no nonzero column or `z` has a zero entry, answer no.
4. Form `U_* = ½(J_z S J_z - B)` (`Ustar B z`). If the relation "`i` before `j` when `(U_*)_ij ≠ 0`"
   (`UstarRel B z`) has a cycle, answer no. Otherwise choose a linear order `o` extending it; `U` is the
   companion in this order (`companionAt B o`). If `det(U + tUᵀ) ≠ f(t)`, answer no.
5. Compute `K(U)` of (6.1) (`KU U ρ`). If `K(U)₁₁ = 0` or the row `x` (`xRow U ρ`) has a zero entry,
   answer no. Otherwise check the sign test for this order with `λ = x`; if it fails, answer no.
6. For each `j = 1, …, n + 1` such that the row `w_j` of (6.3) has no zero entry, run Algorithm 5.2 on
   `U` and `w_j`. If some run outputs `W` such that the acyclic quiver of `V = WᵀUW` is connected and
   `G_V` is indefinite, answer yes. Otherwise answer no.

The paper leaves four choices to the implementation: which nonzero column of `adj M(ρ)`, which linear
extension, the rational approximation `ρ̂` of §6.3, and the rounding in (6.3). They are the fields of
`Choices` (each with the property the paper requires); `Choices.canon` is one choice. The exact
real-algebraic steps (`ρ`, the signs) are taken over `ℝ` (the definitions are noncomputable; the bit
cost is Theorem 8.3, not formalized here).

(Step 6 skips the rows `w_j` with a zero entry, since Algorithm 5.2 requires a row with no zero entry.
This was added to the paper on 2026-12-18 after it was found during this formalization.)
-/

namespace QuiverMutation.Paper

open Matrix Polynomial

variable {n m : ℕ}

/-! ### The implementation choices -/

/-- The choices Algorithm 8.1 leaves to the implementation, with the properties the paper requires. -/
structure Choices where
  /-- Step 3: "a nonzero column `z` of `adj M(ρ)`": the index of a nonzero column, or `none`. -/
  col : ∀ {k : ℕ}, Matrix (Fin k) (Fin k) ℝ → Option (Fin k)
  col_some : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (c : Fin k), col A = some c → ∃ i, A i c ≠ 0
  col_none : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ), col A = none → A = 0
  /-- Step 4: "choose a linear order extending it" (position `a` holds vertex `o a`; `opos o i` is the
  position of `i`). -/
  ext : ∀ {k : ℕ}, (Fin k → Fin k → Prop) → Equiv.Perm (Fin k)
  ext_spec : ∀ {k : ℕ} (r : Fin k → Fin k → Prop),
    (∀ i, ¬ Relation.TransGen r i i) → ∀ i j, r i j → opos (ext r) i < opos (ext r) j
  /-- §6.3: "a rational number `ρ̂ ≤ ρ` with `ρ - ρ̂ ≤ ε`". -/
  approx : ℝ → ℝ → ℚ
  approx_le : ∀ ρ ε : ℝ, (approx ρ ε : ℝ) ≤ ρ
  approx_close : ∀ ρ ε : ℝ, 0 < ε → ρ - approx ρ ε ≤ ε
  /-- (6.3): "an integer `w` with `|w - r| ≤ 1`". -/
  rnd : ℝ → ℤ
  rnd_close : ∀ r : ℝ, |(rnd r : ℝ) - r| ≤ 1

/-- The first nonzero column. -/
noncomputable def firstCol {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Option (Fin k) := by
  classical exact (List.finRange k).find? fun c => decide (∃ i, A i c ≠ 0)

lemma firstCol_some {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (c : Fin k) (h : firstCol A = some c) :
    ∃ i, A i c ≠ 0 := by
  classical
  unfold firstCol at h
  have := List.find?_some h
  simpa using this

lemma firstCol_none {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (h : firstCol A = none) : A = 0 := by
  classical
  unfold firstCol at h
  rw [List.find?_eq_none] at h
  ext i c
  have := h c (List.mem_finRange c)
  simp only [decide_eq_true_eq, not_exists, not_not] at this
  exact this i

/-- **An acyclic relation on a finite set has a linear extension**: sort the vertices by the number of their
strict predecessors (ties broken by the label). -/
theorem exists_linExt {k : ℕ} (r : Fin k → Fin k → Prop) (h : ∀ i, ¬ Relation.TransGen r i i) :
    ∃ o : Equiv.Perm (Fin k), ∀ i j, r i j → opos o i < opos o j := by
  classical
  set ht : Fin k → ℕ := fun i => (Finset.univ.filter fun j => Relation.TransGen r j i).card
  have hlt : ∀ i j, r i j → ht i < ht j := by
    intro i j hij
    apply Finset.card_lt_card
    refine ⟨fun a ha => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha.tail hij
    · have : i ∈ Finset.univ.filter fun a => Relation.TransGen r a i :=
        hsub (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact .single hij)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact h i this
  set key : Fin k → ℕ := fun i => ht i * k + i.val
  have hkey : ∀ i j, r i j → key i < key j := by
    intro i j hij
    have h1 := hlt i j hij
    have hi := i.isLt
    simp only [key]
    nlinarith
  refine ⟨Tuple.sort key, fun i j hij => ?_⟩
  by_contra hle
  push Not at hle
  have hm := Tuple.monotone_sort key (show (Tuple.sort key).symm j ≤ (Tuple.sort key).symm i from hle)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hm
  exact absurd (hkey i j hij) (not_lt.2 hm)

/-- Some linear extension, if one exists. -/
noncomputable def someExt {k : ℕ} (r : Fin k → Fin k → Prop) : Equiv.Perm (Fin k) := by
  classical exact
    if h : ∃ o : Equiv.Perm (Fin k), ∀ i j, r i j → opos o i < opos o j then h.choose else 1

/-- **One admissible set of choices**: the first nonzero column; some linear extension; `ρ̂ = ⌊ρN⌋/N`
with `N = ⌈1/ε⌉₊ + 1`; rounding to the nearest integer. -/
noncomputable def Choices.canon : Choices where
  col := firstCol
  col_some := firstCol_some
  col_none := firstCol_none
  ext := someExt
  ext_spec := fun r h => by
    classical
    have he := exists_linExt r h
    unfold someExt; rw [dif_pos he]; exact he.choose_spec
  approx := fun ρ ε => (⌊ρ * (⌈1 / ε⌉₊ + 1 : ℕ)⌋ : ℚ) / ((⌈1 / ε⌉₊ + 1 : ℕ) : ℚ)
  approx_le := fun ρ ε => by
    have hN : (0 : ℝ) < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by positivity
    push_cast
    rw [div_le_iff₀ (by exact_mod_cast hN)]
    exact_mod_cast Int.floor_le _
  approx_close := fun ρ ε hε => by
    set N : ℕ := ⌈1 / ε⌉₊ + 1
    have hN : (0 : ℝ) < (N : ℝ) := by positivity
    have hN' : 1 / ε < (N : ℝ) := by
      have := Nat.le_ceil (1 / ε)
      simp only [N]; push_cast; linarith
    have hfl := Int.lt_floor_add_one (ρ * N)
    push_cast
    have h1 : ρ - (⌊ρ * N⌋ : ℝ) / N < 1 / N := by
      have e : ρ - (⌊ρ * N⌋ : ℝ) / N = (ρ * N - ⌊ρ * N⌋) / N := by field_simp
      rw [e]; exact div_lt_div_of_pos_right (by linarith) hN
    have h2 : 1 / (N : ℝ) ≤ ε := by
      rw [div_le_iff₀ hN]
      rw [div_lt_iff₀ hε] at hN'
      linarith
    linarith
  rnd := round
  rnd_close := fun r => by
    have := abs_sub_round r
    rw [abs_sub_comm]; linarith

/-! ### The data of the steps -/

/-- Step 3: `f = det M(t)` is the monic integer polynomial `F` of degree `n` (as functions of `t ≠ 0`;
`M(t)` has Laurent polynomial entries). -/
def FIsPoly (B : Mat (m + 1)) (F : ℤ[X]) : Prop :=
  F.Monic ∧ F.natDegree = m + 1 ∧ ∀ t : ℝ, t ≠ 0 → fPen B t = (realP F).eval t

/-- `β`: the largest absolute value of an entry of `B`, at least `1` (§6.2: `β ≥ 1` bounds the
absolute values of the entries of `B`). -/
def betaB (B : Mat n) : ℕ := max 1 (Finset.univ.sup fun p : Fin n × Fin n => (B p.1 p.2).natAbs)

/-- The precision `𝓗^{-n}/(2D)` of `ρ̂` in §6.3. -/
noncomputable def epsRho (n β : ℕ) : ℝ := (Hn n β : ℝ) ^ (-(n : ℤ)) / (2 * Dn n β)

/-- **The trial rows (6.3)** with the choices `C`: `ρ̂ = C.approx ρ (𝓗^{-n}/(2D))`,
`t_j = 1 + (2j - 1)δ̂`, and `w_j` the entrywise rounding of `𝓜(x - t_j y)`. -/
noncomputable def trialRow (C : Choices) (U : Mat (m + 1)) (β : ℕ) (ρ : ℝ) (j : ℕ) : Vec (m + 1) :=
  fun i => C.rnd ((Mn (m + 1) β : ℝ) *
    (xRow U ρ i - (tj (m + 1) (C.approx ρ (epsRho (m + 1) β)) j : ℝ) * yRow U ρ i))

/-- The check of step 6 on `V = WᵀUW`: the acyclic quiver `Vᵀ - V` of `V` is connected and `G_V = V + Vᵀ`
is indefinite. -/
def GoodV (V : Mat n) : Prop := IsConnected (Vᵀ - V) ∧ Indefinite (V + Vᵀ)

/-- The checks of step 5 for the companion `U` and `ρ`: `K(U)₁₁ ≠ 0`, no entry of `x` vanishes, and the
sign test (Definition 4.5) with `λ = x`: after possibly replacing `x` by `-x` (the sign `η`), the signs
satisfy the sign condition (2.4) (`StOk`). -/
def Step5 (U : Mat (m + 1)) (ρ : ℝ) : Prop :=
  KU U ρ 0 0 ≠ 0 ∧ (∀ i, xRow U ρ i ≠ 0) ∧
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ StOk U fun i => η * sgnZ (xRow U ρ i)

/-- Step 6 answers yes: for some `j ∈ {1, …, n+1}` the row `w_j` has no zero entry and the run of
Algorithm 5.2 on `U` and `w_j` outputs `W` with `GoodV (WᵀUW)`. -/
def Step6 (C : Choices) (B U : Mat (m + 1)) (ρ : ℝ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ m + 2 ∧ (∀ i, trialRow C U (betaB B) ρ j i ≠ 0) ∧
    ∃ W : Mat (m + 1), Outputs U (trialRow C U (betaB B) ρ j) W ∧ GoodV (Wᵀ * U * W)

/-- `adj M(ρ)`. -/
noncomputable def adjM (B : Mat (m + 1)) (ρ : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (pencilM B (Plane.Laurent.coeff B) ρ).adjugate

/-- The column `z` of `adj M(ρ)` with index `c`. -/
noncomputable def zCol (B : Mat (m + 1)) (ρ : ℝ) (c : Fin (m + 1)) : Fin (m + 1) → ℝ := fun i => adjM B ρ i c

/-- Step 4: the linear order chosen by `C` for the relation of `U_*` (for the column `c`). -/
noncomputable def ordOf (C : Choices) (B : Mat (m + 1)) (ρ : ℝ) (c : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  C.ext (UstarRel B (zCol B ρ c))

/-! ### Algorithm 8.1 -/

open Classical in
/-- **Algorithm 8.1, steps 1 and 3–6** (with the choices `C`). This is the run performed on the input
when `S` is not positive semidefinite, and on each quiver `B̂_v` in step 2. -/
noncomputable def runCore (C : Choices) (B : Mat (m + 1)) : Bool :=
  -- step 3: `f` must be a monic polynomial of degree `n`
  if hF : ∃ F : ℤ[X], FIsPoly B F then
    -- the largest real root `ρ` of `f`
    if hρ : ∃ ρ : ℝ, IsLargestRealRoot hF.choose ρ then
      if hρ.choose ≤ 1 ∨ (realP hF.choose).rootMultiplicity hρ.choose ≠ 1 then false
      else
        -- a nonzero column `z` of `adj M(ρ)`
        match C.col (adjM B hρ.choose) with
        | none => false
        | some c =>
          if ∃ i, zCol B hρ.choose c i = 0 then false
          else
            -- step 4
            if ∃ i, Relation.TransGen (UstarRel B (zCol B hρ.choose c)) i i then false
            else
              if ∀ t : ℝ, (pen (companionAt B (ordOf C B hρ.choose c)) t).det = (realP hF.choose).eval t then
                -- step 5
                if Step5 (companionAt B (ordOf C B hρ.choose c)) hρ.choose then
                  -- step 6
                  decide (Step6 C B (companionAt B (ordOf C B hρ.choose c)) hρ.choose)
                else false
              else false
    else false
  else false

open Classical in
/-- **Algorithm 8.1** (with the choices `C`): if `S` is positive semidefinite, run steps 1 and 3–6 on
`B̂_v` for every vertex `v` and answer yes iff one of them does (step 2); otherwise run steps 1 and 3–6
on `B`. -/
noncomputable def alg81 (C : Choices) (B : Mat (m + 1)) : Bool :=
  if (toReal (Smat B)).PosSemidef then (List.finRange (m + 1)).any fun v => runCore C (leaf B v)
  else runCore C B

/-- **Algorithm 8.1** with the canonical choices. -/
noncomputable def alg_8_1 (B : Mat (m + 1)) : Bool := alg81 Choices.canon B

/-! ### Unfolding the run -/

lemma FIsPoly.unique {B : Mat (m + 1)} {F F' : ℤ[X]} (h : FIsPoly B F) (h' : FIsPoly B F') : F = F' := by
  have hR : realP F = realP F' := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.Ioi_infinite (0 : ℝ))
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    simp only [Set.mem_setOf_eq]
    rw [← h.2.2 t ht0, ← h'.2.2 t ht0]
  exact Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective hR

lemma IsLargestRealRoot.unique' {F : ℤ[X]} {ρ ρ' : ℝ} (h : IsLargestRealRoot F ρ) (h' : IsLargestRealRoot F ρ') :
    ρ = ρ' := le_antisymm (h'.2 ρ h.1) (h.2 ρ' h'.1)

/-- What a yes of steps 1 and 3–6 means. -/
theorem runCore_eq_true {C : Choices} {B : Mat (m + 1)} :
    runCore C B = true ↔ ∃ (F : ℤ[X]) (ρ : ℝ) (c : Fin (m + 1)),
      FIsPoly B F ∧ IsLargestRealRoot F ρ ∧ 1 < ρ ∧ (realP F).rootMultiplicity ρ = 1 ∧
      C.col (adjM B ρ) = some c ∧ (∀ i, zCol B ρ c i ≠ 0) ∧
      (∀ i, ¬ Relation.TransGen (UstarRel B (zCol B ρ c)) i i) ∧
      (∀ t : ℝ, (pen (companionAt B (ordOf C B ρ c)) t).det = (realP F).eval t) ∧
      Step5 (companionAt B (ordOf C B ρ c)) ρ ∧ Step6 C B (companionAt B (ordOf C B ρ c)) ρ := by
  classical
  constructor
  · intro h
    unfold runCore at h
    split_ifs at h with hF hρ h3
    split at h
    · simp at h
    · next c hc =>
      split_ifs at h with h4 h5 h6 h7
      refine ⟨hF.choose, hρ.choose, c, hF.choose_spec, hρ.choose_spec, ?_, ?_, hc, ?_, ?_, h6, h7, ?_⟩
      · push Not at h3; exact h3.1
      · push Not at h3; exact h3.2
      · push Not at h4; exact h4
      · push Not at h5; exact h5
      · simpa using h
  · rintro ⟨F, ρ, c, hF, hρ, h1, hmult, hc, hz, hacyc, hdet, h5, h6⟩
    have hFe : ∃ F : ℤ[X], FIsPoly B F := ⟨F, hF⟩
    have e1 : hFe.choose = F := FIsPoly.unique hFe.choose_spec hF
    unfold runCore
    rw [dif_pos hFe]
    have hρe : ∃ ρ' : ℝ, IsLargestRealRoot hFe.choose ρ' := ⟨ρ, e1 ▸ hρ⟩
    rw [dif_pos hρe]
    have e2 : hρe.choose = ρ := IsLargestRealRoot.unique' hρe.choose_spec (e1 ▸ hρ)
    rw [e2, e1, if_neg (by push Not; exact ⟨h1, hmult⟩), hc]
    dsimp only
    rw [if_neg (by push Not; exact hz), if_neg (by push Not; exact hacyc), if_pos hdet, if_pos h5]
    exact decide_eq_true h6

end QuiverMutation.Paper

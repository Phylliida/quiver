import QuiverMutation.Basic

/-!
# Self-cancelling control blocks (wiki INVARIANTS C5, C6; CONSTRUCTIONS "five-coordinate self-cancelling
block", "four-coordinate weighted controller")

Source: `prover-logs/collatz quiver.txt` lines 7946–8160 (eleventh batch) and 8530–8700 (twelfth batch);
`docs/collatz/IDEAS.md`.

* `mutateSeq_nonadj_apply`: mutating along a list of distinct, pairwise nonadjacent vertices not containing
  `f, g` changes `b_fg` by the sum of the individual corrections.
* `complete_block_bfg`: if the rows of `f, g` on the block are `α·u_{c(k)}`, `β·v_{c(k)}` and every coordinate
  occurs equally often (a *complete* block), and `Σ uᵢ|vᵢ| = Σ |uᵢ|vᵢ = 0`, then `b_fg` is unchanged — for
  all integers `α, β` (data value `x`, scalings `ρ`, control sign `ε`) and every initial `b_fg`.
* `self_cancel5`, `no_zero_sum5`: the identities for `u = (2,−3,−1,4,−2)`, `v = (−6,−4,2,3,5)` and the
  absence of zero-sum proper subsets of `v` (C6); `T5_u`, `T5_v`, `uD5`, `vD5`: the interaction matrix.
* `self_cancel4`, `no_zero_sum4`: the weighted controller `h = (1,3,2,4)`, `u = (6,−2,6,−3)`,
  `v = (1,3,−1,−2)` with weighted control `(1,9,−2,−8)`.
-/

namespace FinChecks

open QuiverMutation Matrix

variable {n : ℕ}

/-- The correction of mutation at `k` to an entry, from `b_ik = a`, `b_kj = b`. -/
def corr (a b : ℤ) : ℤ := pos a * pos b - pos (-a) * pos (-b)

lemma mutate_apply_of_ne' {k i j : Fin n} (hi : i ≠ k) (hj : j ≠ k) (B : Mat n) :
    mutate k B i j = B i j + corr (B i k) (B k j) := by
  simp [mutate, hi, hj, corr]; ring

/-- Mutating along distinct pairwise nonadjacent vertices adds up the corrections to `b_fg`. -/
theorem mutateSeq_nonadj_apply (ks : List (Fin n)) (hnd : ks.Nodup) (B : Mat n)
    (hadj : ∀ k ∈ ks, ∀ k' ∈ ks, k ≠ k' → B k k' = 0) (f g : Fin n) (hf : f ∉ ks) (hg : g ∉ ks) :
    mutateSeq ks B f g = B f g + (ks.map fun k => corr (B f k) (B k g)).sum := by
  induction ks generalizing B with
  | nil => simp [mutateSeq]
  | cons k ks ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.mem_cons, not_or] at hf hg
    have hB' : ∀ a ∈ ks, ∀ b ∈ ks, a ≠ b → mutate k B a b = 0 := by
      intro a ha b hb hab
      have hak : a ≠ k := fun h => hnd.1 (h ▸ ha)
      have hbk : b ≠ k := fun h => hnd.1 (h ▸ hb)
      rw [mutate_apply_of_ne' hak hbk, hadj a (by simp [ha]) b (by simp [hb]) hab,
        hadj a (by simp [ha]) k (by simp) hak]
      simp [corr, pos]
    have e1 := ih hnd.2 (mutate k B) hB' hf.2 hg.2
    simp only [mutateSeq, List.foldl_cons] at e1 ⊢
    rw [e1, mutate_apply_of_ne' hf.1 hg.1]
    simp only [List.map_cons, List.sum_cons]
    have hsum : (ks.map fun k' => corr (mutate k B f k') (mutate k B k' g)) =
        ks.map fun k' => corr (B f k') (B k' g) := by
      apply List.map_congr_left
      intro k' hk'
      have hk'k : k' ≠ k := fun h => hnd.1 (h ▸ hk')
      rw [mutate_apply_of_ne' hf.1 hk'k, mutate_apply_of_ne' hk'k hg.1,
        hadj k (by simp) k' (by simp [hk']) (Ne.symm hk'k),
        hadj k' (by simp [hk']) k (by simp) hk'k]
      simp [corr, pos]
    rw [hsum]; ring

/-- `2 corr(a, −c) = a|c| − |a|c`. -/
lemma two_corr_neg (a c : ℤ) : 2 * corr a (-c) = a * |c| - |a| * c := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 c with hc | hc <;>
    simp [corr, pos, ha, hc, abs_of_nonneg, abs_of_nonpos] <;> ring

lemma list_sum_map_count {d : ℕ} (l : List (Fin d)) (F : Fin d → ℤ) :
    (l.map F).sum = ∑ j, (l.count j : ℤ) * F j := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, beq_iff_eq]
    simp
    ring

/-- **Complete blocks leave `b_fg` unchanged.** `ks`: the block (distinct, pairwise nonadjacent, avoiding
`f, g`); `c k`: the coordinate of `k`; a complete block uses every coordinate equally often (`m` times);
the rows of `f`, `g` on the block are `α u`, `β v`. If `Σ uⱼ|vⱼ| = Σ |uⱼ|vⱼ = 0` then `b_fg` is unchanged. -/
theorem complete_block_bfg {d : ℕ} (u v : Fin d → ℤ) (h1 : ∑ j, u j * |v j| = 0)
    (h2 : ∑ j, |u j| * v j = 0) (B : Mat n) (hB : IsSkew B) (ks : List (Fin n)) (hnd : ks.Nodup)
    (hadj : ∀ k ∈ ks, ∀ k' ∈ ks, k ≠ k' → B k k' = 0) (f g : Fin n) (hf : f ∉ ks) (hg : g ∉ ks)
    (c : Fin n → Fin d) (m : ℕ) (hc : ∀ j, (ks.map c).count j = m) (α β : ℤ)
    (hfrow : ∀ k ∈ ks, B f k = α * u (c k)) (hgrow : ∀ k ∈ ks, B g k = β * v (c k)) :
    mutateSeq ks B f g = B f g := by
  rw [mutateSeq_nonadj_apply ks hnd B hadj f g hf hg]
  set F : Fin d → ℤ := fun j => corr (α * u j) (-(β * v j)) with hF
  have hmap : (ks.map fun k => corr (B f k) (B k g)) = (ks.map c).map F := by
    rw [List.map_map]
    apply List.map_congr_left
    intro k hk
    simp only [Function.comp, hF]
    rw [hfrow k hk, hB g k, hgrow k hk]
  have hsumF : ∑ j, F j = 0 := by
    have : 2 * ∑ j, F j = α * |β| * ∑ j, u j * |v j| - |α| * β * ∑ j, |u j| * v j := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [hF, two_corr_neg, abs_mul, abs_mul]; ring
    rw [h1, h2] at this
    linarith
  rw [hmap, list_sum_map_count]
  simp only [hc, ← Finset.mul_sum, hsumF, mul_zero, add_zero]

/-! ### The five-coordinate block (C5, C6) -/

def u5 : Fin 5 → ℤ := ![2, -3, -1, 4, -2]
def v5 : Fin 5 → ℤ := ![-6, -4, 2, 3, 5]

/-- `Σu = Σv = u·v = Σu|v| = Σ|u|v = 0`. -/
theorem self_cancel5 : ∑ j, u5 j = 0 ∧ ∑ j, v5 j = 0 ∧ ∑ j, u5 j * v5 j = 0 ∧
    ∑ j, u5 j * |v5 j| = 0 ∧ ∑ j, |u5 j| * v5 j = 0 := by
  simp [u5, v5, Fin.sum_univ_five]

/-- **C6.** No nonempty proper subset of the control vector `v` sums to zero. -/
theorem no_zero_sum5 (S : Finset (Fin 5)) (h1 : S.Nonempty) (h2 : S ≠ Finset.univ) :
    ∑ j ∈ S, v5 j ≠ 0 := by
  revert S; decide

/-- **C5.** A complete five-coordinate block (each coordinate used `m` times, e.g. `m = 2` for the
duplicated architecture) leaves `b_fg` unchanged, for every data value and control sign. -/
theorem complete_block5 (B : Mat n) (hB : IsSkew B) (ks : List (Fin n)) (hnd : ks.Nodup)
    (hadj : ∀ k ∈ ks, ∀ k' ∈ ks, k ≠ k' → B k k' = 0) (f g : Fin n) (hf : f ∉ ks) (hg : g ∉ ks)
    (c : Fin n → Fin 5) (m : ℕ) (hc : ∀ j, (ks.map c).count j = m) (α β : ℤ)
    (hfrow : ∀ k ∈ ks, B f k = α * u5 (c k)) (hgrow : ∀ k ∈ ks, B g k = β * v5 (c k)) :
    mutateSeq ks B f g = B f g :=
  complete_block_bfg u5 v5 self_cancel5.2.2.2.1 self_cancel5.2.2.2.2 B hB ks hnd hadj f g hf hg c m hc
    α β hfrow hgrow

/-- The interaction matrix `T` of the five-coordinate block. -/
def T5 : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-11, 10, -10, 8, -6; 10, -4, 9, -3, 7; -10, 9, 0, 7, -9; 8, -3, 7, -1, 5; -6, 7, -9, 5, -1]

theorem T5_symm : T5ᵀ = T5 := by decide
theorem T5_u : T5 *ᵥ u5 = u5 := by decide
theorem T5_v : T5 *ᵥ v5 = 0 := by decide

/-- `D = −H 𝟏𝟏ᵀ + 2I + (A − 2)T`. -/
def D5blk (H A : ℤ) : Matrix (Fin 5) (Fin 5) ℤ :=
  (-H) • Matrix.of (fun _ _ => (1 : ℤ)) + Matrix.diagonal (fun _ => (2 : ℤ)) + (A - 2) • T5

/-- `u D = A u` and `v D = 2 v` for all `H, A`. -/
theorem uD5 (H A : ℤ) : u5 ᵥ* D5blk H A = A • u5 := by
  funext j
  fin_cases j <;> simp [D5blk, u5, T5, vecMul, dotProduct, Fin.sum_univ_five, Matrix.diagonal_apply] <;> ring

theorem vD5 (H A : ℤ) : v5 ᵥ* D5blk H A = 2 • v5 := by
  funext j
  fin_cases j <;> simp [D5blk, v5, T5, vecMul, dotProduct, Fin.sum_univ_five, Matrix.diagonal_apply] <;> ring

/-! ### The four-coordinate weighted controller -/

def h4 : Fin 4 → ℤ := ![1, 3, 2, 4]
def u4 : Fin 4 → ℤ := ![6, -2, 6, -3]
def v4 : Fin 4 → ℤ := ![1, 3, -1, -2]

theorem self_cancel4 : ∑ j, h4 j * u4 j = 0 ∧ ∑ j, h4 j * v4 j = 0 ∧ ∑ j, u4 j * v4 j = 0 ∧
    ∑ j, u4 j * |v4 j| = 0 ∧ ∑ j, |u4 j| * v4 j = 0 := by
  simp [h4, u4, v4, Fin.sum_univ_four]

theorem weighted_control4 : (fun j => h4 j * v4 j) = ![1, 9, -2, -8] := by decide

/-- No nonempty proper subset of the weighted control `(1,9,−2,−8)` sums to zero. -/
theorem no_zero_sum4 (S : Finset (Fin 4)) (h1 : S.Nonempty) (h2 : S ≠ Finset.univ) :
    ∑ j ∈ S, h4 j * v4 j ≠ 0 := by
  revert S; decide

theorem complete_block4 (B : Mat n) (hB : IsSkew B) (ks : List (Fin n)) (hnd : ks.Nodup)
    (hadj : ∀ k ∈ ks, ∀ k' ∈ ks, k ≠ k' → B k k' = 0) (f g : Fin n) (hf : f ∉ ks) (hg : g ∉ ks)
    (c : Fin n → Fin 4) (m : ℕ) (hc : ∀ j, (ks.map c).count j = m) (α β : ℤ)
    (hfrow : ∀ k ∈ ks, B f k = α * u4 (c k)) (hgrow : ∀ k ∈ ks, B g k = β * v4 (c k)) :
    mutateSeq ks B f g = B f g :=
  complete_block_bfg u4 v4 self_cancel4.2.2.2.1 self_cancel4.2.2.2.2 B hB ks hnd hadj f g hf hg c m hc
    α β hfrow hgrow

def T4 : Matrix (Fin 4) (Fin 4) ℤ := !![-10, 6, 12, -2; 6, 1, -3, 6; 12, -3, -9, 6; -2, 6, 6, 5]

theorem T4_symm : T4ᵀ = T4 := by decide
theorem T4_u : T4 *ᵥ u4 = u4 := by decide
theorem T4_v : T4 *ᵥ v4 = 0 := by decide

/-- `D = −H hᵀh + 2I + (A − 2)T`. -/
def D4blk (H A : ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  (-H) • Matrix.of (fun a b => h4 a * h4 b) + Matrix.diagonal (fun _ => (2 : ℤ)) + (A - 2) • T4

theorem uD4 (H A : ℤ) : u4 ᵥ* D4blk H A = A • u4 := by
  funext j
  fin_cases j <;> simp [D4blk, h4, u4, T4, vecMul, dotProduct, Fin.sum_univ_four, Matrix.diagonal_apply] <;>
    ring

theorem vD4 (H A : ℤ) : v4 ᵥ* D4blk H A = 2 • v4 := by
  funext j
  fin_cases j <;> simp [D4blk, h4, v4, T4, vecMul, dotProduct, Fin.sum_univ_four, Matrix.diagonal_apply] <;>
    ring

end FinChecks

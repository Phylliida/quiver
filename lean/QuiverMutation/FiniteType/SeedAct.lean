import QuiverMutation.ClusterAlg

/-!
# Relabelling seeds (FZFT, Theorem 2b infrastructure)

`Seed.perm σ t` and `CSeed.perm σ t`: the seed with label `i` carrying the old label `σ i` (exchange
matrix `relabel σ B`, `C`-columns and cluster permuted, the frozen rows of `C` fixed). Mutation commutes with
relabelling: `(t.perm σ).mutate k = (t.mutate (σ k)).perm σ`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- Relabel a seed: new label `i` is old label `σ i`. -/
def Seed.perm (σ : Equiv.Perm (Fin n)) (t : Seed n) : Seed n := ⟨relabel σ t.B, fun i j => t.C i (σ j)⟩

@[simp] lemma Seed.perm_B (σ : Equiv.Perm (Fin n)) (t : Seed n) : (t.perm σ).B = relabel σ t.B := rfl
@[simp] lemma Seed.perm_C (σ : Equiv.Perm (Fin n)) (t : Seed n) (i j : Fin n) :
    (t.perm σ).C i j = t.C i (σ j) := rfl

@[simp] lemma Seed.perm_one (t : Seed n) : t.perm 1 = t := rfl

lemma Seed.perm_perm (σ τ : Equiv.Perm (Fin n)) (t : Seed n) : (t.perm σ).perm τ = t.perm (σ * τ) := rfl

lemma Seed.mutate_perm (σ : Equiv.Perm (Fin n)) (k : Fin n) (t : Seed n) :
    (t.perm σ).mutate k = (t.mutate (σ k)).perm σ := by
  cases t with
  | mk B C =>
  simp only [Seed.mutate, Seed.perm, Seed.mk.injEq]
  refine ⟨(relabel_mutate σ k B).symm, ?_⟩
  funext i j
  simp only [relabel_apply, σ.injective.eq_iff]

/-- Relabel a seed with cluster. -/
def CSeed.perm (σ : Equiv.Perm (Fin n)) (t : CSeed n) : CSeed n := ⟨t.s.perm σ, fun i => t.x (σ i)⟩

@[simp] lemma CSeed.perm_s (σ : Equiv.Perm (Fin n)) (t : CSeed n) : (t.perm σ).s = t.s.perm σ := rfl
@[simp] lemma CSeed.perm_x (σ : Equiv.Perm (Fin n)) (t : CSeed n) (i : Fin n) :
    (t.perm σ).x i = t.x (σ i) := rfl

@[simp] lemma CSeed.perm_one (t : CSeed n) : t.perm 1 = t := rfl

lemma CSeed.perm_perm (σ τ : Equiv.Perm (Fin n)) (t : CSeed n) : (t.perm σ).perm τ = t.perm (σ * τ) := rfl

lemma CSeed.exch_perm (σ : Equiv.Perm (Fin n)) (k : Fin n) (t : CSeed n) :
    (t.perm σ).exch k = t.exch (σ k) := by
  simp only [CSeed.exch, CSeed.perm_s, Seed.perm_B, Seed.perm_C, relabel_apply, CSeed.perm_x]
  congr 2
  · exact Equiv.prod_comp σ (fun i => t.x i ^ pos (t.s.B i (σ k)))
  · exact Equiv.prod_comp σ (fun i => t.x i ^ pos (-t.s.B i (σ k)))

lemma CSeed.mutate_perm (σ : Equiv.Perm (Fin n)) (k : Fin n) (t : CSeed n) :
    (t.perm σ).mutate k = (t.mutate (σ k)).perm σ := by
  simp only [CSeed.mutate, CSeed.perm, Seed.mutate_perm, CSeed.mk.injEq, true_and]
  funext i
  rw [show (CSeed.mk (t.s.perm σ) fun i => t.x (σ i)) = t.perm σ from rfl, CSeed.exch_perm]
  by_cases h : i = k
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne (fun e => h (σ.injective e))]

end QuiverMutation

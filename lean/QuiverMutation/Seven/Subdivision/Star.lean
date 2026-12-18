import QuiverMutation.Seven.Subdivision.Triple

/-! # Independent neighbors of a vertex missing the null support -/
namespace QuiverMutation.Seven
variable {n : ℕ} {S M : Mat n} {k : Fin n} {ι : Type} {I : Finset ι}

lemma star_sum (S : Mat n) (x : ι → Vec n) (y : Vec n) (I : Finset ι) :
    bil S y (∑ i ∈ I, x i) = ∑ i ∈ I, bil S y (x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [bil]
  | @insert i I h ih => rw [Finset.sum_insert h,Finset.sum_insert h,bil_add_right',ih]

lemma independent_bound (t : Thin M S) (no : ¬ RadAt S k) {f : ι → Fin n}
    (adj : ∀ i ∈ I, f i ≠ k ∧ M k (f i) ≠ 0)
    (separated : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i ≠ f j ∧ M (f i) (f j) = 0) : I.card ≤ 3 := by
  classical
  let a (i : ι) : ℤ := if S k (f i) < 0 then 1 else -1
  let x i := a i • simple (f i)
  let y := ∑ i ∈ I, x i
  let z := (2:ℤ) • simple k + y
  have entry (i) (u : i ∈ I) : x i k = 0 := by
    have ne := (adj i u).1
    simp [x,simple,ne.symm]
  have yz : y k = 0 := by
    unfold y;rw [Finset.sum_apply];exact Finset.sum_eq_zero entry
  have zk : z k ≠ 0 := by simp [z,yz,simple]
  have one (i) (u : i ∈ I) : bil S (simple k) (x i) ≤ -1 := by
    have h := spoke_ne t.adm (adj i u).1 (adj i u).2
    unfold x a;rw [bil_smul_right',bil_simple_simple'];split <;> omega
  have side : bil S (simple k) y ≤ -(I.card:ℤ) := by
    rw [show y = _ from (rfl : y = ∑ i ∈ I, x i),star_sum]
    exact (Finset.sum_le_sum one).trans (by simp)
  have each (i) (u : i ∈ I) : bil S y (x i) = 2 := by
    rw [bil_symm_of t.sym];unfold y;rw [star_sum,Finset.sum_eq_single_of_mem i u]
    · unfold x;rw [bil_smul_left',bil_smul_right',bil_simple_simple',t.adm.1];unfold a;split <;> norm_num
    intro j v d;obtain ⟨ne,e⟩ := separated i u j v (Ne.symm d)
    have q : S (f i) (f j) = 0 := by rw [←abs_eq_zero,t.adm.2.1 _ _ ne,e,abs_zero]
    unfold x;rw [bil_smul_left',bil_smul_right',bil_simple_simple',q,mul_zero,mul_zero]
  have norm : bil S y y = I.card * 2 := by
    have := star_sum S x y I
    rw [Finset.sum_congr rfl each] at this;simpa [y] using this
  by_contra! big
  have ez : bil S z z = 0 := by
    refine le_antisymm ?_ (t.psd _)
    unfold z;rw [bil_add_left',bil_add_right',bil_add_right',bil_smul_left',bil_smul_left',bil_smul_right',
      bil_smul_right',bil_simple_simple',t.adm.1,bil_symm_of t.sym y (simple k),norm];omega
  obtain ⟨_,r⟩ := t.regular
  exact no (r.transfer t.sym t.psd ez zk)

namespace Subdivision
open Patterns
variable {m : ℕ} {Q : Mat m} {H : Finset (Fin m)} {L : Layout m n}
lemma Stage.outer (s : Stage M k Q H L) (out : k ∉ L.used H) {f : ι → Fin n}
    (adj : ∀ i ∈ I, f i ≠ k ∧ M k (f i) ≠ 0)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i ≠ f j ∧ M (f i) (f j) = 0) : I.card ≤ 3 := by
  obtain ⟨A,t⟩ : ∃ A, Thin M A := by simpa using s.input.thin_step (mutate_isSkew s.sk) k
  apply independent_bound t _ adj sep
  intro r;apply t.no_forbidden_deletion s.sk r (ks:=[]) (by simp);apply s.pack
  apply s.fit.transport id (Function.injective_id.injOn)
  intro x hx y hy; have xm : x ≠ k := fun e => out (e ▸ hx)
  have ym : y ≠ k := fun e => out (e ▸ hy)
  simp [omitVertex,restrictM,xm,ym]
end Subdivision
end QuiverMutation.Seven

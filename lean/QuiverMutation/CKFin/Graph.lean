import QuiverMutation.CKFin.Cyc
import QuiverMutation.UnitBase

/-!
# Connected positive semidefinite quivers: forests or one cycle (CKFin)

`cycle_of_not_forest`: if `Q` is connected, `cartan Q` is positive semidefinite and the underlying
graph is not a forest, then `n ≥ 3` and `Q` is, after relabelling, a cycle quiver `cycQ n s` (all
weights `1`). Proof: the indicator `u` of the vertices of a cycle has
`uᵀ (cartan Q) u = −2 Σ_k (|b_k| − 1) − Σ(chords) ≤ 0`; so `u` is isotropic, every weight on the cycle is
`1`, there are no chords, and by `isotropic_full_support` the cycle passes through every vertex.
-/

namespace QuiverMutation

namespace CKFin

open Matrix

variable {n : ℕ}

lemma bilss (S : Mat n) (a b : Fin n) : bil S (simple a) (simple b) = S a b := by
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

/-- Splitting a sum over `l ≠ k` at the two neighbours of `k` on a cycle of length `≥ 3`. -/
lemma sum_erase_split {m : ℕ} (hm : 3 ≤ m) (F : Fin m → ℤ) (k : Fin m) :
    ∑ l ∈ Finset.univ.erase k, F l =
      F (finRotate m k) + F ((finRotate m).symm k) +
        ∑ l ∈ ((Finset.univ.erase k).erase (finRotate m k)).erase ((finRotate m).symm k), F l := by
  have h1 : finRotate m k ∈ Finset.univ.erase k :=
    Finset.mem_erase.2 ⟨finRotate_ne_self (by omega) k, Finset.mem_univ _⟩
  have h2 : (finRotate m).symm k ∈ (Finset.univ.erase k).erase (finRotate m k) := by
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
    · intro h
      have := congrArg (finRotate m) h
      rw [Equiv.apply_symm_apply] at this
      exact finRotate_finRotate_ne hm k this.symm
    · intro h
      have := congrArg (finRotate m) h
      rw [Equiv.apply_symm_apply] at this
      exact finRotate_ne_self (by omega) k this.symm
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
  ring

/-- **A connected positive semidefinite quiver whose graph is not a forest is one cycle.** -/
theorem cycle_of_not_forest {Q : Mat n} (hQ : IsSkew Q) (hconn : IsConnected Q)
    (hpsd : ∀ x : Vec n, 0 ≤ bil (cartan Q) x x) (hnf : ¬ (ugraph Q).IsAcyclic) :
    3 ≤ n ∧ ∃ (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool), relabel σ Q = cycQ n s := by
  classical
  unfold SimpleGraph.IsAcyclic at hnf
  push Not at hnf
  obtain ⟨v, c, hc⟩ := hnf
  have hm3 : 3 ≤ c.length := hc.three_le_length
  set m := c.length with hmdef
  have hinj : ∀ a b : ℕ, a < m → b < m → c.getVert a = c.getVert b → a = b := by
    intro a b ha hb h
    exact hc.getVert_injOn' (by simp only [Set.mem_setOf_eq]; omega)
      (by simp only [Set.mem_setOf_eq]; omega) h
  have hadj : ∀ a : ℕ, a < m → Q (c.getVert a) (c.getVert (a + 1)) ≠ 0 := by
    intro a ha
    exact (ugraph_adj_iff hQ).1 (c.adj_getVert_succ ha)
  have hfm : c.getVert m = c.getVert 0 := by simp [hmdef]
  set g : Fin m → Fin n := fun k => c.getVert k.val with hg
  have hginj : Function.Injective g := fun a b h => Fin.ext (hinj _ _ a.isLt b.isLt h)
  have hgrot : ∀ k : Fin m, g (finRotate m k) = c.getVert (k.val + 1) := by
    intro k
    simp only [hg]
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    by_cases hk : k.val + 1 = m
    · have : (finRotate m k).val = 0 := by
        rcases m with _ | m
        · omega
        · have hkl : k = Fin.last m := Fin.ext (by simp; omega)
          rw [hkl, finRotate_last]; rfl
      rw [this, hk, hfm]
    · have : (finRotate m k).val = k.val + 1 := by
        rcases m with _ | m
        · omega
        · have hkl : k ≠ Fin.last m := fun h => hk (by rw [h]; simp)
          exact coe_finRotate_of_ne_last hkl
      rw [this]
  -- the cycle edges and their weights
  set w : Fin m → ℤ := fun k => |Q (g k) (g (finRotate m k))| with hw
  have hw1 : ∀ k, 1 ≤ w k := by
    intro k
    simp only [hw, hgrot]
    exact Int.one_le_abs (hadj k.val k.isLt)
  -- the chord sum
  set chord : Fin m → ℤ := fun k => ∑ l ∈ ((Finset.univ.erase k).erase (finRotate m k)).erase
      ((finRotate m).symm k), |Q (g k) (g l)| with hchord
  have hchord0 : ∀ k, 0 ≤ chord k := fun k => Finset.sum_nonneg fun l _ => abs_nonneg _
  -- the indicator vector
  set u : Vec n := ∑ k, simple (g k) with hu
  have hbil : bil (cartan Q) u u = -2 * ∑ k, (w k - 1) - ∑ k, chord k := by
    have e0 : bil (cartan Q) u u = ∑ k, ∑ l, cartan Q (g k) (g l) := by
      simp only [hu, bil, mulVec_sum, dotProduct_sum, sum_dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      have := bilss (cartan Q) (g k) (g l)
      simpa [bil] using this
    rw [e0]
    have e2 : ∀ k : Fin m, ∑ l, cartan Q (g k) (g l) = 2 - ∑ l ∈ Finset.univ.erase k, |Q (g k) (g l)| := by
      intro k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [cartan, if_true]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [if_neg (fun h => (Finset.ne_of_mem_erase hl) (hginj h).symm)]
    simp only [e2, sum_erase_split hm3]
    have e3 : ∑ k : Fin m, |Q (g k) (g ((finRotate m).symm k))| = ∑ k, w k := by
      rw [← Equiv.sum_comp (finRotate m)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hw, Equiv.symm_apply_apply]
      rw [hQ, abs_neg]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, e3]
    simp only [hw, hchord]
    ring
  have hbil0 : bil (cartan Q) u u = 0 := by
    refine le_antisymm ?_ (hpsd u)
    rw [hbil]
    have h1 : 0 ≤ ∑ k, (w k - 1) := Finset.sum_nonneg fun k _ => by linarith [hw1 k]
    have h2 : 0 ≤ ∑ k, chord k := Finset.sum_nonneg fun k _ => hchord0 k
    linarith
  have hsum0 : ∑ k, (w k - 1) = 0 ∧ ∑ k, chord k = 0 := by
    have h1 : 0 ≤ ∑ k, (w k - 1) := Finset.sum_nonneg fun k _ => by linarith [hw1 k]
    have h2 : 0 ≤ ∑ k, chord k := Finset.sum_nonneg fun k _ => hchord0 k
    rw [hbil] at hbil0
    constructor <;> linarith
  have hwone : ∀ k, w k = 1 := by
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by linarith [hw1 k])).1 hsum0.1 k
      (Finset.mem_univ _)
    linarith
  have hnochord : ∀ k l, l ≠ k → l ≠ finRotate m k → l ≠ (finRotate m).symm k → Q (g k) (g l) = 0 := by
    intro k l h1 h2 h3
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hchord0 k)).1 hsum0.2 k
      (Finset.mem_univ _)
    simp only [hchord] at hk
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => abs_nonneg _)).1 hk l
      (Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩⟩⟩)
    exact abs_eq_zero.1 this
  -- the cycle passes through every vertex
  have hucoord : ∀ i, u i = if ∃ k, g k = i then 1 else 0 := by
    intro i
    simp only [hu, Finset.sum_apply, simple, Pi.single_apply]
    split_ifs with h
    · obtain ⟨k, hk⟩ := h
      rw [Finset.sum_eq_single k (fun l _ hl => if_neg (fun e => hl (hginj (e.symm.trans hk.symm))))
        (by simp)]
      simp [hk]
    · exact Finset.sum_eq_zero fun l _ => if_neg (fun e => h ⟨l, e.symm⟩)
  have hu0 : u ≠ 0 := by
    intro h
    have := congrFun h (g ⟨0, by omega⟩)
    rw [hucoord, if_pos ⟨_, rfl⟩] at this
    exact one_ne_zero this
  have hfull := isotropic_full_support hQ hconn hpsd hu0 hbil0
  have hsurj : Function.Surjective g := by
    intro i
    by_contra h
    push Not at h
    exact hfull i (by rw [hucoord, if_neg (fun ⟨k, hk⟩ => h k hk)])
  have hmn : m = n := by
    have := Fintype.card_of_bijective ⟨hginj, hsurj⟩
    simpa using this
  clear_value m g
  subst hmn
  refine ⟨hm3, Equiv.ofBijective g (hginj.bijective_of_finite),
    fun a => decide (0 < Q (g a) (g (finRotate m a))), ?_⟩
  ext a b
  simp only [relabel_apply, Equiv.ofBijective_apply, cycQ]
  by_cases h1 : b = finRotate m a
  · rw [if_pos h1, h1]
    have := hwone a
    simp only [hw] at this
    rcases abs_eq (zero_le_one) |>.1 this with h | h <;> simp only [h] <;> norm_num
  · by_cases h2 : a = finRotate m b
    · rw [if_neg h1, if_pos h2, h2]
      have := hwone b
      simp only [hw] at this
      rw [hQ]
      rcases abs_eq (zero_le_one) |>.1 this with h | h <;> simp only [h] <;> norm_num
    · rw [if_neg h1, if_neg h2]
      by_cases h3 : b = a
      · rw [h3]; have := hQ (g a) (g a); omega
      · refine hnochord a b h3 h1 ?_
        intro h; apply h2; rw [h, Equiv.apply_symm_apply]

end CKFin

end QuiverMutation

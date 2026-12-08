import QuiverMutation.COQ.Neville
import QuiverMutation.FiniteType.Theorem1
import QuiverMutation.DecideComp

/-!
# Quivers of finite type are totally proper ([FN, Thm 15.3])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).
[FZII] S. Fomin, A. Zelevinsky, *Cluster algebras II: Finite type classification*.
[Ne] S. Neville, *Mutation-acyclic quivers are totally proper*, arXiv:2409.17832.

"Finite type" is taken in the sense of the Fomin–Zelevinsky classification [FZII, Thm 1.8 and §8]: the
quiver is 2-finite (`TwoFiniteFZ B`: every mutation equivalent `B'` has `|b'_ij b'_ji| ≤ 3`),
equivalently (for connected quivers, `FiniteType.twoFinite_iff_dynkin`) it is mutation equivalent to an
orientation of a Dynkin diagram `A_n`, `D_n`, `E_6`, `E_7`, `E_8`; disconnected quivers are allowed.

Proof (different from [FN], whose argument covers `A_n` by hand, `E_n` by computer and omits `D_n`):
a 2-finite quiver is mutation-acyclic (`mutationAcyclic_of_twoFinite`: split off connected components
with `Comp.mutationAcyclic_iff_split`, and apply `FiniteType.dynkin_of_twoFinite` to each component),
and mutation-acyclic quivers are totally proper ([Ne, Thm 1.1], `COQ.neville_thm_1_1`).
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ QuiverMutation.FiniteType

/-- A 2-finite quiver (possibly disconnected) is mutation-acyclic. -/
theorem mutationAcyclic_of_twoFinite : ∀ (n : ℕ) (B : Mat n), IsSkew B → TwoFinite B → MutationAcyclic B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB h2
  classical
  by_cases hconn : IsConnected B
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨[], ⟨1, fun i => i.elim0⟩⟩
    · obtain ⟨X, hX, ks, π, hks⟩ := dynkin_of_twoFinite n B hB hconn hn h2
      exact ⟨ks, by rw [hks, isAcyclic_relabel_iff]; exact (X.quiver_upper n).isAcyclic⟩
  · unfold IsConnected at hconn
    push_neg at hconn
    obtain ⟨i, j, hij⟩ := hconn
    set C : Finset (Fin n) := Finset.univ.filter fun v => Relation.ReflTransGen (Adj B) i v
    have hC : Comp.Closed B C := by
      intro x y hxy
      by_contra hne
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      by_cases hx : Relation.ReflTransGen (Adj B) i x
      · exact (hxy.1 hx) (hx.tail hne)
      · have hy : Relation.ReflTransGen (Adj B) i y := by
          by_contra hy; exact hx (hxy.2 hy)
        have hyx : Adj B y x := by
          show B y x ≠ 0; rw [hB]; exact neg_ne_zero.2 hne
        exact hx (hy.tail hyx)
    rw [Comp.mutationAcyclic_iff_split hB hC]
    have hiC : i ∈ C := by simp [C, Relation.ReflTransGen.refl]
    have hjC : j ∉ C := by simp [C, hij]
    have hlen1 : (Comp.vlist C).length < n := by
      rw [Comp.vlist, Finset.length_sort]
      calc C.card < (Finset.univ : Finset (Fin n)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _,
              fun e => hjC (e ▸ Finset.mem_univ j)⟩)
        _ = n := by simp
    have hlen2 : (Comp.vlist Cᶜ).length < n := by
      rw [Comp.vlist, Finset.length_sort]
      calc Cᶜ.card < (Finset.univ : Finset (Fin n)).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _,
              fun e => (Finset.mem_compl.1 (e ▸ Finset.mem_univ i)) hiC⟩)
        _ = n := by simp
    exact ⟨ih _ hlen1 _ (Comp.subM_skew hB C) (h2.submatrix (Comp.emb_injective C)),
      ih _ hlen2 _ (Comp.subM_skew hB Cᶜ) (h2.submatrix (Comp.emb_injective Cᶜ))⟩

/-- **[FN, Thm 15.3]** Any quiver of finite type is totally proper [FN, Def 14.18]. Finite type in the
sense of Fomin–Zelevinsky: `B` is 2-finite (every mutation equivalent `B'` has `|b'_ij b'_ji| ≤ 3`),
equivalently `B` is mutation equivalent to an orientation of a disjoint union of Dynkin diagrams of
types `A`, `D`, `E` (`fn_thm_15_3_dynkin`, `FiniteType.twoFinite_iff_dynkin`). -/
theorem fn_thm_15_3 {n : ℕ} {B : Mat n} (hB : IsSkew B) (h : TwoFiniteFZ B) : IsTotallyProperQuiver B :=
  neville_thm_1_1 hB (mutationAcyclic_of_twoFinite n B hB ((twoFiniteFZ_iff hB).1 h))

/-- **[FN, Thm 15.3]**, Dynkin form: a quiver mutation equivalent to an orientation of one of the
Dynkin diagrams `A_n`, `D_n`, `E_6`, `E_7`, `E_8` is totally proper. -/
theorem fn_thm_15_3_dynkin {n : ℕ} {B : Mat n} (hB : IsSkew B) {X : DynkinFamily} (hX : X.Valid n)
    {Q : Mat n} (hQ : IsOrientationOf X Q) (hm : MutEquiv B Q) : IsTotallyProperQuiver B := by
  obtain ⟨ks, π, hks⟩ := hm.trans (hQ.mutEquiv_quiver hX)
  exact neville_thm_1_1 hB
    ⟨ks, by rw [hks, isAcyclic_relabel_iff]; exact (X.quiver_upper n).isAcyclic⟩

end QuiverMutation.COQ2

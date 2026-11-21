import QuiverMutation.ClusterAlg

/-!
# Axiom: Fu–Keller, Theorem 6.3(e)

[FK] C. Fu, B. Keller, *On cluster algebras with coefficients and 2-Calabi-Yau categories*,
Trans. Amer. Math. Soc. 362 (2010), 859–895; arXiv:0710.3152. LaTeX source on hand:
`docs/papers/fu-keller-0710.3152/FuKellerClusterCoeff.tex`, theorem `thm3` (l. 2166–2236), part e),
and §6.6 "Acyclic cluster algebras with principal coefficients" (l. 2640–2690), which states that
Theorem 6.3 holds for the cluster algebra with principal coefficients of every acyclic
antisymmetric `B` (via the principal gluing `C_{Q̃} ⊃ add kQ̃`).

The statement [FK, Thm 6.3(e)] (= [FZ IV, Conj. 7.12]): if `(g_1, …, g_r)` and `(g'_1, …, g'_r)`
are the `g`-vectors of one and the same cluster variable with respect to two clusters `t` and `t'`
related by the mutation at `l`, then `g'_l = -g_l` and `g'_j = g_j + [b_jl]_+ g_l - b_jl min(g_l, 0)`
for `j ≠ l`, where the `b_ij` are the entries of the exchange matrix associated with `t`.

Formalization. The cluster algebra, its seeds and the `g`-vectors are the concrete objects of
`ClusterAlg.lean` ([FZ IV, Def. 7.10] verbatim). By [FZ IV, §7] every cluster variable has a
`g`-vector `g_t(z)` with respect to every seed `t` and it is unique [FZ IV, Prop. 7.8], so the
equation `g_{t'}(z) = φ(g_t(z))` of [FK] says exactly: whenever `g` is the `g`-vector of `z` with
respect to `t`, then `φ(g)` is its `g`-vector with respect to `t'`. The seed `t'` is
`clusOf B0 (ks ++ [l])`, the mutation at `l` of `t = clusOf B0 ks`, and `b = (clusOf B0 ks).s.B`.
-/

namespace QuiverMutation

variable {n : ℕ}

/-- The piecewise-linear transformation of [FK, Thm 6.3(e)]. -/
def gMut (b : Mat n) (l : Fin n) (g : Vec n) : Vec n := fun j =>
  if j = l then -g l else g j + pos (b j l) * g l - b j l * min (g l) 0

/-- **Fu–Keller, Theorem 6.3(e)** (for acyclic `B⁰`, by [FK, §6.6]); see the module docstring. -/
axiom fuKeller_gvec_mutation {n : ℕ} (B0 : Mat n) (hskew : IsSkew B0) (hacyc : IsAcyclic B0)
    (ks : List (Fin n)) (l : Fin n) (z : Amb n) (hz : IsClusterVar B0 z) (g : Vec n)
    (hg : HasGVecAt (clusOf B0 ks) z g) :
    HasGVecAt (clusOf B0 (ks ++ [l])) z (gMut (clusOf B0 ks).s.B l g)

end QuiverMutation

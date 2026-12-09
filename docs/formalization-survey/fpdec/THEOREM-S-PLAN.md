# FPDEC: formalization plan for Theorem S (tropical-loop invariant), 2026-12-08

Source: astraprover P1 (docs/prover-prompts-2026-12-08/P1-RESPONSE.md summary; full text requested from coordinator).
Conventions: B : Mat n skew; relabel π B a b = B (π a) (π b) (vertex a of relabel π B = vertex π a of B).

## A. Tropical maps (Trop.lean)
trop B k x j = if j = k then -x k else x j + pos(x k) pos(B k j) - pos(-x k) pos(-B k j)
 (= row rule of Seed.mutate's C).  tropSeq B [] = id; tropSeq B (k::ks) x = tropSeq (mutate k B) ks (trop B k x).
* involutive: trop (mutate k B) k (trop B k x) = x; fixes x with x k = 0.
* linear on P (x >= 0): tropSeq B ks x j = sum_i x i * (seedOf B ks).C i j   [RootSC from SignCoh.rootSC_of_isSkew;
  induction via seedOf_append_singleton; column k sign-coherent]. (C-rows evolve by trop.)
* negation: tropSeq B ks (-x) = - tropSeq (-B) ks x  (mutate_neg).
* relabel: tropSeq (relabel π B) ks (x ∘ π) = (tropSeq B (ks.map π) x) ∘ π.
* det (seedOf B ks).C = (-1)^|ks| (NZ.mutate_C_eq_mul, det(1+rowE) = -1).
## B. Path maps and loops
PathMap B B' φ := ∃ ks π, mutateSeq ks B = relabel π B' ∧ ∀ x, φ x = tropSeq B ks x ∘ π.symm.
closure: id, single mutation, relabel, composition, inverse (reversed path). matP φ i r = φ (single r 1) i.
On P: φ x = matP φ *ᵥ x; rows of matP sign-coherent; det matP = sign π (-1)^|ks|. On -P via (-B).
## C. Conjugation lemma (σ = ±1)
u loop at B with u = σ id on P; h = trop B k. Then g = h u h⁻¹ (loop at μ_k B, len+2, same π) is σ id on P:
G := matP g; G e_i = σ e_i (i ≠ k) since h fixes x_k = 0; det G = det matP u = σ^n ⇒ G_kk = σ; rows of G
sign-coherent ⇒ σ G_ik >= 0. σ=1: G P ⊆ P, matP g⁻¹ = G⁻¹ = I - u e_k^T, rows ⇒ u = 0. σ=-1: G P ⊆ -P,
g⁻¹ on -P has matrix G⁻¹ = -I - u e_k^T with sign-coherent rows (−B-path) ⇒ u = 0.
General φ by induction along the path (+ relabel step trivially).
## D. Invariant
HasOrd B k := ∃ f loop, f = -id on P, f^[k] = id on P, ∀ 0<j<k, f^[j] ≠ id on P (k ≥ 1).
Uniqueness: f, f' (-id on P) ⇒ f'^[j] = f^[j] ∘ w_j with w_j id on P (w_{j+1} = (f^j)⁻¹ u f^j ∘ w_j, u = f⁻¹f').
Invariance under PathMap B B' (conjugate f).
## E. Square grid B0(a,b), vertices (i,j) i∈[1,a-1], j∈[1,b-1]; i+j even: horizontal source, vertical sink.
Stages: S_t = mutate parity t (mod 2) w.r.t. B_t = (-1)^t B0 (non-adjacent, commute). M_{s,t} = S_{t-1}∘..∘S_s.
* S_t(-x) = -S_t⁻¹(x);  R_i S_t R_i = S_{t+a}, R_j S_t R_j = S_{t+b}  (R_i: i↦a-i; R_i B0 = (-1)^a B0).
* On P, mutated coords >= 0 ⇒ only horizontal neighbours contribute: rows = independent A_{a-1} chains
  (bipartite belt); reduced word for w0 (length a(a-1)/2) ⇒ positivity for stages < a; M_{0,a} = -R_i on P.
* On -P: vertical chains: M_{0,b}(-x) = R_j x.  ⇒ M_{0,n} = R_i M_{0,b} R_i (-R_i x)... = R x, n = a+b.
* f := R_i ∘ M_{0,a} loop at B0, f = -id on P; f^k = R_i^k M_{0,ka}; M_{0,qn+r}|P = R^q M_{0,r}|P.
* 0<r<n: M_{0,r} e_v has a negative coordinate (some v) ⇒ not a permutation.
* order: 2(a+b)/g (b ≥ 3), a+2 (b = 2)  [R_i, R_j nontrivial iff a ≥ 3, b ≥ 3].
## F. Fence → grid; class
F_{a,b} = FQ(σL(alt b 0 (2a))) (= (P0P1)^a). Family by orientations of horizontal path; source/sink flips =
batches (p1_check.py: source_flip: even t then odd s; sink_flip: odd s then even t); reach orientation odd->even,
then mutate (i odd, j even) ⇒ B0. Lissajous/wiring ~ F_{a,b}: FPSTConj quiver_qequiv_beta + liss_beta_qequiv
(+ wiring_qequiv). B0(a,b) ≅ -B0(b,a) (transpose) = μ_even B0(b,a) ⇒ (a,b)~(b,a).
## G. Recovery: μ, g (rank: FPST.rankQ_eq_of_mutEquiv; rank B0 = μ - g + 1 to prove), o ⇒ {a,b}.

## E'. Concrete design of the grid dynamics (decided 2026-12-08, after reading P1-PROOF.md)
* Grid functions G : ℕ × ℕ → ℤ, box = {1≤i≤p, 1≤j≤q} (p = a-1, q = b-1), zero outside.
* bat p q c hs G (i,j): 0 outside box; -G if (i+j)%2 = c%2; else G + fh(G(i-1,j)) + fh(G(i+1,j))
  + fv(G(i,j-1)) + fv(G(i,j+1)), fh = pos if hs else (z ↦ -pos(-z)), fv = the other.
  Forward stage t: S_t = bat c=t, hs=true (parity-t vertices are horizontal sources in B_t = (-1)^t B0).
  Backward step t→t-1: S_{t-1}⁻¹ = bat c=t-1, hs=false. Transpose τ(i,j)=(j,i) swaps hs.
* HEIGHT MODEL (row j, start class c0, par0 = c0 + j): Z_j(u) = Σ_{s<u} x(s,j) (u ∈ [1,a]).
  Invariant for m ≤ a: X^{(m)}(r,j) = Z_j(E(r+1,m)) - Z_j(E(r,m)), with explicit element-at-position
  E(r,m) = if r ≡ par0+m then (if r > m then r-m else m+1-r) else (if r+m ≤ a then r+m else 2a+1-r-m).
  Facts (omega): E(r,0) = r; E(r,a) = a+1-r; E ∈ [1,a]; swap rule E(r,m+1) = E(r+1,m) if r ≡ par0+m ∧ r<a,
  E(r-1,m) if r ≢ par0+m ∧ r>1, else E(r,m); positivity E(r,m) < E(r+1,m) if r ≡ par0+m, r < a, m < a.
  Update check: mutated r: -X = swap; unmutated r: X(r-1)+X(r)+X(r+1) telescopes; vertical nbrs are
  mutated with X ≥ 0 so -pos(-X) = 0.
* M_{0,a} = -R_i on P; M_{0,-b} = -R_j on P (transpose + start class shift); M_{0,n} = R via equivariance;
  negative coordinate: last batch coords = -(Z(E(r+1)) - Z(E(r))) < 0 for strictly positive x.
* Batch lemma (Fin n): ks pairwise distinct & non-adjacent ⇒ tropSeq/mutateSeq simultaneous formulas;
  mutateSeq (class) B_t = -B_t (diagonals cancel).

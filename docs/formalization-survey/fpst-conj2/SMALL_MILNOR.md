# Positive isotopy through Milnor number six, and for \(E_7,E_8,X_9\)

Any two link-equivalent scannable algebraic divides of Milnor number at most six have positive-isotopic scan braids, with the positive Markov moves at the top. The same holds for the exceptional simple types \(E_7,E_8\) and the ordinary quadruple point \(X_9\), with arbitrary strand counts. The proof uses the endpoint-fold reduction for a core with a full twist at a cyclic cut and a finite set of verified Artin and Markov move sequences.

## The bound on the core

A positive braid with nonsplit closure uses every generator on its stated strand count. Its canonical braid surface is a fibre surface, so a positive scan braid for a singularity of Milnor number \(\mu\) has length \(n+\mu-1\) on \(n\) strands. In particular, there are \(\mu\) crossings in excess of one per generator.

If \(\sigma_i\) appears once, rotate the word to start with it and commute the remaining letters into the lower block on \(i\) strands and the upper block on \(n-i\) strands. The two blocks use disjoint alphabets separated by the missing level. The braid surface is the boundary connected sum of the two block surfaces along the band of \(\sigma_i\). A basis for first homology is obtained by joining the bases from the two separated block surfaces. Its symmetrized Seifert form is an orthogonal direct sum. A block has nonzero first homology if it has a repeated generator, since it uses every generator in its block and its first Betti number is its length minus its strand count plus one.

For the nonzero Milnor numbers in this range the singularities are \(A_\mu\), \(D_\mu\) for \(\mu\ge4\), and \(E_6\). Up to overall sign, their symmetrized Seifert forms are the corresponding simply laced Cartan lattices. Such a lattice is even and positive definite. Any vector of norm two belongs wholly to one summand in an integral orthogonal decomposition, since nonzero vectors in either summand have norm at least two. The simple roots form a basis of norm-two vectors with connected graph of nonzero pairings. They must all belong to the same summand. Therefore a singleton level cannot separate two blocks that each have a repeated generator. [Baader, Theorem 2](https://arxiv.org/abs/1211.4824)

For \(X_9\), the closure is four unknots with every pair linked once. If a singleton generator gives a connected sum with extra components on both sides, a pair coming from opposite sides has linking number zero. Thus one side must be a knot. It must be an unknot, since the component formed by the connected sum is unknotted and knot genus is additive. Its canonical positive braid surface then has first Betti number zero, so its block has no repeated generator.

In either case the repeated levels form an interval. The singleton levels above this interval are successive top destabilizations. The singleton levels below this interval are a stack of bottom folds over the core obtained by erasing them and lowering the other indices. As ordinary braid Markov moves the folds preserve the link. For positive top-only moves, group their letters at the unique highest letter of the stack, using the fact that all its other letters commute with every core letter. The grouped marker commutes with every shifted core letter of old index at least two.

The resulting core is still of the form \(L W R\operatorname{rev}(W)\), since projection onto an interval of levels respects this word form and preserves the cap condition. Every one of its levels is repeated, so its strand count is at most \(\mu+1\). If \(\mu=0\), the original positive word has exactly one crossing at every level and successive top deletions reach the one-strand unknot.

## Exact verification of the finite reduction

The canonical braids used in the comparison are \(\sigma_1^{\mu+1}\) for \(A_\mu\), \(\Delta_3^2\sigma_1^{\mu-4}\) for \(D_\mu\), and \((\sigma_1\sigma_2)^4\), \(\Delta_3^3\), and \((\sigma_1\sigma_2)^5\) for \(E_6,E_7,E_8\), respectively. The four transverse branches of \(X_9\) give the full twist \(\Delta_4^2\). The \(D_\mu\) braid follows by taking a transverse line together with the two sheets of \(y^2=x^{\mu-2}\). The common factor of \(x\) in the three transverse projection roots gives one full twist, and the two remaining sheets contribute exponent \(\mu-4\). At \(\mu=4\) all three branches are transverse lines and the braid is just the full twist. For \(E_7\), the three roots of \(y(y^2-x^3)=0\) rotate through three half-turns around one base circuit.

For each \(\mu\) and each rank between two and \(\mu+1\), the verifier enumerates the two commuting cap sets and all possible bulk words of the required length. Each level must appear in the bulk unless it appears in both caps. The remaining length of the bulk is distributed by weak compositions, and the verifier enumerates every ordering of the resulting multiset. It discards any core whose component count or absolute Alexander evaluations at two and three disagree with the canonical target. For \(X_9\) it also checks that each pair of distinct components crosses exactly twice. These are necessary tests. For the Alexander evaluations, the polynomial used for a full-support positive word has constant coefficient one. In the unreduced Burau representation the generator block at zero is lower triangular with diagonal \((1,0)\). The whole matrix at zero therefore has diagonal \((1,0,\ldots,0)\). Removing the invariant all-ones line gives \(\det(I-B_{\rm red})(0)=1\), and the normalizing denominator \(1+t+\cdots+t^{n-1}\) has constant coefficient one. Thus the usual Laurent-polynomial unit ambiguity does not affect the absolute evaluations.

A retained core at the target rank is checked to be in the canonical positive cyclic class and to exhibit a literal full-twist cut after linear Artin relations. For every other retained word, including the six rank-seven Coxeter squares, the certificate lists every intermediate cyclic word. At equal rank the verifier checks a single Artin relation after cycling. Each relation avoids the direction \(121\to212\) on the lowest levels. A decrease in rank is checked by deleting the sole top generator. The last state is checked for the canonical positive cyclic class and a literal full-twist cut. [Verifier](scripts/verify_small_mu.py) [Move certificates](scripts/small_mu_paths.txt)

| \(\mu\) | Already at the target rank | Checked move sequence | Coxeter square |
|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 |
| 2 | 1 | 1 | 0 |
| 3 | 1 | 4 | 0 |
| 4 | 4 | 8 | 0 |
| 5 | 7 | 33 | 0 |
| 6 | 13 | 104 | 6 |
| 7, \(E_7\) | 6 | 134 | 0 |
| 8, \(E_8\) | 10 | 147 | 0 |
| 9, \(X_9\) | 35 | 76 | 0 |

The \(X_9\) row has sixty nonminimal cores on five strands and sixteen on six strands. The filters exclude cores on seven through ten strands.

The six rank-seven words retained for \(A_6\) each use every level twice and alternate on every pair of adjacent levels. Move all first occurrences ahead of the second occurrences by far commutations. Any second occurrence preceding a first occurrence at an adjacent level would violate alternation. The resulting two passes give the same order for each pair of adjacent levels and hence commute to the same Coxeter word. A Coxeter square can be taken to the square of \(F_p=\sigma_{p-1}\cdots\sigma_1\) using far commutations and cyclic shifts. Indeed source and sink flips connect all orientations of the path of generator indices, and they are realized by cycling a first or last letter in the two copies.

For \(p>2\), let \(a=\sigma_{p-2}\) and \(b=\sigma_{p-1}\). The elementary identities
\[
F_p^2=F_p b F_{p-1}\equiv aF_p F_{p-1}=ab F_{p-1}^2,\qquad b^j ab\equiv ab a^j
\]
show that \(b^j F_p^2\) reduces by one top deletion to \(a^{j+1}F_{p-1}^2\). For the first identity, commute \(b\) across the generators below \(a\) in \(F_p b\), and use \(bab\to aba\). The second identity follows by repeating this same braid relation. At \(p=3\) it is \(212\to121\). Iterating from \(p=7,j=0\) yields \(\sigma_1^7\) at rank two. This accounts for the Coxeter-square row.

## Lifting to the full braid

Keep the grouped bottom marker in the cyclic core while following its certified moves. If a far commutation crosses the marker, one of its old letters has index at least two, so the marker can move out of the pair. It also moves out of a braid triple above the lowest level. In the allowed lowest-level direction \(212\to121\), the marker can move past the bordering \(2\) to the nearer end of the triple. Because the whole path uses these directions, the marked word reaches a fold stack over a core with a full twist at a cyclic cut. Core top deletions lift by shifting the top index by the length of the stack. The all-rank full-twist stack reduction then removes the marker. Both input scans consequently reduce to the canonical positive cyclic class for their link.

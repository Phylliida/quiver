# Collatz cycles on 198 vertices with 20-digit weights

The source and target have 198 vertices each and maximum absolute entry
\(97\,687\,749\,488\,984\,708\,918\). They are mutation equivalent if and
only if there is a positive Collatz cycle other than \(\{1,2,4\}\).
Lean verifies the clock graph and the generalizations of the two-row frame and
relabelling lemmas. The group reduction is proved below. The exporter and
checker use exact integers.

## The program relations

Use the clock-doubling version of the affine graph. The starting point is
\((3,3,1)\) and the goal is \((3,3,2)\). The graph and its equivalence with
the positive cycle statement are in `ClockGraph.powerConnected_iff_cycle`.
See [ClockGraph.lean](../../lean/QuiverMutation/CollatzCycle/ClockGraph.lean).

Let \(a,x,h\) be the translations of the candidate, current value and clock.
Write \(d=ax\), let \(b\) be the start label, and use \(b_w=w^{-1}bw\).
Represent the point \((m,v,t)\) by the label with
\(w=h^{t-1}a^{m-3}x^{v-3}\). The program uses the single translation
commutator \([a,x]\). Both other translation commutators can be omitted
because the letters in this point word are ordered.

The two candidate rules act on \(d\) by doubling and take \(b\) to \(b\)
or \(b_d\). For the even and odd rules, choose the source and target
parameter origins \((K_s,H_s),(K_t,H_t)\) in the current-value and clock
coordinates relative to the starting point. The even rule uses \((1,1)\)
and \((-1,0)\), and the odd rule uses \((0,0)\) and \((2,1)\). At a source
point with parameters \(u,v,z\) and multipliers \(\beta,\gamma\), its word
factors as

\[
h^{H_s+\gamma z}a^u x^{K_s+\beta v}
 = (h^{H_s}x^{K_s})(x^{-K_s}h^\gamma x^{K_s})^z a^u(x^\beta)^v.
\]

The target has the same factorization with its own offsets and multipliers.
Thus a rule transports the base label and three translation generators.
The relator on \(a\) is written on \(ax^{\beta q}\) and transports it to
\(ax^{\beta' q}\), with \(q=-1\) for even and \(q=1\) for odd. The
relator on \(x^\beta\) then gives the relation on \(a\).
The separate relator on the conjugate of the clock translation handles the
third factor. This argument uses the coordinate ordering and \([a,x]=1\).

The clock rule takes \(h^2\) to \(h^4\) and fixes \(d\) and \(b_{h^{-1}}\).
The diagonal rule fixes \(d\) and takes \(b_h\) to \(b_{hd}\). The goal
marking relator is \([c,b_h]\). Together these are 19 relators. In any
group satisfying them where \(c\) commutes with the rules, commutation of a
label with \(c\) propagates backward along every graph edge. Thus a cycle
implies \([c,b]=1\). The fixed table is in `graph_relators`.
See [twenty_digit_quivers.py](twenty_digit_quivers.py).

## The witnesses in the norm quotient

Use the free group \(L=F(S,R,Y_1,Y_2,Y_3,B)\). The translation words are
\(d=Y_3\), \(x=Y_1^{-1}\), \(a=dx^{-1}\), and \(h=Y_2^{-1}\). Use
\(b=RBR^{-1}\) and \(c=S^{13}\). The six rule words are
\(S^{p_i}R^{\varepsilon_i}S^{-p_i}\) with \(p_i\) a permutation of
\(-1,\ldots,-6\). The relator \([c,R]\) supplies all six marking
commutators because \(c\) commutes with \(S\).

Adjoin a letter \(T\) with \(T^4=1\) and \([T^2,L]=1\), and call this
ambient group \(G\). Its central element \(T^2\) has order two, and the
quotient by it is \(L*C_2\). The automorphism \(\theta\) inverting each
letter has order two. Use the 49 normals consisting of the identity, the
seven letters, 21 cross-commutation normals, one norm word \(T[c,R]\),
and 19 program normals. A cross-commutation normal for \(Y,Z\) in the
six-letter alphabet of \(L\) has the form \(Y^{\pm1}T Z^{\pm1}T^{-1}\).
Its norm is a commutator up to inversion and conjugation because \(T^2\)
is central. For each unordered pair, this makes one cross-commutator
vanish. Conjugating by \(T\) supplies the transpose cases. Thus the two
copies \(L\) and \(TLT^{-1}\) commute in the norm quotient.

For a relator \(r\) in \(L\), the norm of \(Tr\) makes \(r\) equal to a
word in the other copy of \(L\). Its image is therefore central in the
first copy. The exporter rotates each substituted relator before forming
\(Tr\), and then uses a shorter representative of its norm relation.
Twisted conjugation \(g\mapsto\theta(u)^{-1}gu\) conjugates the norm
\(\theta(g)g\) by \(u\). The checker verifies conjugacy up to inversion
of each of the 19 norm relators as a free-word identity. The normal closure
is therefore the same in \(G\).

If a cycle exists, the previous section applied modulo the center of the
computational copy gives \([c,b]\) central. Also \([c,R]\) is central.
Since \(b=RBR^{-1}\), it follows that \([c,B]\) is central. In particular
\(w=T[B,[c,B]]T^{-1}\) belongs to the normal closure \(N\) of the norms.

### The model in the absence of a cycle

Start with the labelled free group on two families of indices in
\(\mathbb Z^4\), with the usual translation action of \(\mathbb Z^4\).
Three coordinates describe the program and the fourth is spare. The two
families run the graph and its reflection in the program coordinates.
Attach a separate HNN letter for each rule of each family. Use the affine
HNN data of the graph, with spare coordinate zero throughout. The rules
in the reflected family use negated indices and translation generators.
Adjoin \(c\) centralizing the subgroup generated by all twelve rule letters
and both goals. The lattice translations commute in this witness group.

The affine-graph goodness argument puts the base intersection of the
marking subgroup inside the free subgroup on the two goal components.
The start labels \(b_+,b_-\) are outside these components under the
no-cycle assumption. Their shifts by any nonzero spare translation are
also outside because every graph edge has spare coordinate zero. Let
\(B_0\) denote the spare translation. The subgroup \(\langle B_0,b_+,b_-\rangle\)
is free on these three generators. Indeed its kernel under projection to
the spare coordinate is free on the shifts of the two labels. It meets
the marking subgroup trivially since these shifts are disjoint from the
marked basis. Britton's lemma gives freeness after adjoining \(c\) to
these three generators. We can then adjoin an HNN letter \(Z\) fixing
\(c\) and taking \(b_-\mapsto B_0\mapsto b_+\). This extension preserves
the original model. See
[AffineReach.lean](../../lean/QuiverMutation/WordProblem/AffineReach.lean).

Use the wreath product over thirteen sites. Make \(S\) rotate the sites
with coefficient \(c\) at one site and identity elsewhere, so \(S^{13}\)
is constant \(c\). Support the three translation values and \(B_0\) at
site zero, assigning the values of \(Y_i\) via the translation words.
Put \(Z\) in \(R\) at site zero. At site \(-p_i\) put the positive
program's rule with sign \(\varepsilon_i\), and at site \(p_i\) put the
negative program's rule with sign \(-\varepsilon_i\). These sites are all
distinct. The assignments to \(R\) commute with \(c\), so the coefficient
of \(S\) leaves the rule assignment under rotation as prescribed.

At site zero the encoded relators hold in the positive program. Inverting
all the ambient letters evaluates them in the reflected program, with
translation indices negated, label values inverted, and \(c\) replaced
by \(c^{-1}\). At other sites the translations and labels disappear, and
the marking commutator holds by the values of \(R\). Thus the assignment
from \(L\) to this wreath product kills both \(r\) and \(\theta(r)\).
Putting it in the first factor of two copies of the wreath product and
mapping \(T\) to the factor swap kills all the norms. The model kills
\(T^2\), and the image of \(w\) is nontrivial because \([B_0,[c,B_0]]\)
is a reduced word in a free group on \(B_0,c\).

## The reflection representation

The parent matrices are

\[
U=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
J=\begin{pmatrix}-1&1\\-2&1\end{pmatrix}.
\]

Projectively they generate \(\mathbb Z*C_2\). For ping-pong take
\((0,1)\) and its projective exterior \(\mathbb{RP}^1\setminus[0,1]\).
Every nonidentity power of \(U\) sends the first into the second,
and \(J\) sends the second into the first. The finite check rewrites
both lifts of each of the six words in the index-two free subgroup
with basis \(U,J U J^{-1}\). Their folded graph has rank twelve. They
freely generate the even subgroup of the subgroup selected by the six
words and \(J\). Conjugation by \(J\) swaps the paired Schreier generators.
The selected group is therefore \(F_6*C_2\) projectively. Since its matrix
lift has \(J^2=-I\), the lift is faithful on the specified group \(G\).

For completeness, let \(M\le G\times G\) be generated by \((g,g^{-1})\)
for the normals. It contains every \((a,\theta(a))\) by the letter normals.
Comparing this pair at \(a=g\) to the normal pair gives the norm in one
factor. Conjugation by the graph of \(\theta\) yields its normal closure,
and swapping the two factors is an automorphism of \(M\). In particular
\(w\in N\) implies \((w,1)\in M\). In any model killing the norms,
for \((A,B)\in M\) the images of \(A\) and \(\theta(B)\) agree. This
holds on the generators and hence on all of \(M\).

Reflection in the normal matrix \(g\) is the product of the action
\(Z\mapsto gZg\) and reflection at the identity. Reflection at the
identity sends \(Z\) to \(-\operatorname{adj}(Z)\) and exchanges the two
factors of the left-right action. Thus even products induce actions
\(Z\mapsto AZB^{-1}\) with \((A,B)\in M\), and every such pair has a
reflection product. An odd product exchanges the types of the maximal
isotropic planes.

## The two-row mutation test

All computed Gram entries are even. The proof of the two-row frame theorem
uses the unit norms and the span of the normals. Its row-action hypotheses
hold here with the same offset formula
\(L_{ij}=|A_{ij}|/2+4+2\kappa(i,j)\). The off-block values \(L_{ij}\pm A_{ij}/2\)
are positive even integers. Their difference gives the Gram entry and
their sum is independent of the two signs, as required by `DHyp`. The
pairing matrix with the triangle sign pattern is invertible modulo 5. Lean checks the
frame theorem under the resulting norm, span and row-action hypotheses
in `frame2_iff_core`.

The row-orbit extraction for the main component uses magnitudes to fix
the blocks and mate pairs. Every block has a nonzero Gram entry with
block 2, except block 2 itself. In the mate-identification step one uses
a distinct block with unequal magnitudes at the two signs. The blocks are
then fixed by the distinct minimum weights of the unordered block pairs.
Each block's sign flip must agree with that of block 2 because the two
magnitudes differ on that pair. Thus the extracted orbit still agrees
with the two prescribed data rows up to a common sign. This is the hub
case of the usual automorphism argument, verified in `aut_B0_of_hub` and
`rowOrbit_pm_of_mutEquivFixG_of_aut`. See
[SC2Core.lean](../../lean/QuiverMutation/Tang/SC2Core.lean) and
[Stage3/Frame2.lean](../../lean/QuiverMutation/Tang/Stage3/Frame2.lean).

The data matrices use the line \(p=(1,2)\) on the right and the two
left columns in the exporter. These columns have nonzero determinant.
Right multiplication by \(U^{-2}\) takes their plane to the standard
plane without changing pairings. The source pairing coefficients have
gcd 1 in each row, and the target row coefficients have the prescribed
scales. Every principal row has a nonzero entry of absolute value at
most 100 by using block 0 as a neighbor, or block 1 for block 0. The
scales 27 and 29 give frozen-row gcds that distinguish those rows from
the principal rows and from each other. The mate-constant rows annihilate
the principal block and are independent. This gives the same exclusion
of mutations of the data vertices as in the two-row gcd argument. See
[Stage3/Freeze3.lean](../../lean/QuiverMutation/Tang/Stage3/Freeze3.lean).

An even product agreeing on the plane up to common sign has
\(pB^{-1}=\pm p\), since \(p\) is primitive. Hence the conjugate of \(B\)
by \(U^2\) is projectively a power of the lower shear of size two. This
shear is \(J^{-1}U\) projectively. It has \(U\)-exponent 1 in the parent
free product. Also \(A\) is projectively the matrix of \(w\), whose
\(U\)-exponent is zero since it is a conjugate of a commutator. The
\(U\)-exponents of \(A,B\) add to zero on every generating pair of \(M\).
The power is therefore zero and \(B=\pm I\). An odd product cannot agree
on the plane since its image has a fixed left line, whereas the target
plane has a fixed right line and two independent left columns.

If there is no cycle the witness group kills \(-I\) and detects \(w\).
Consequently \(A=\pm w\) and \(B=\pm I\) contradict the agreement of the
images of \(A\) and \(\theta(B)\) for pairs in \(M\). This proves the
reverse implication. If a cycle exists, \((w,1)\in M\) gives the desired
exact reflection action and therefore the forward mutation equivalence.

## Exact matrices

The committed matrices are [source](examples/cycle_198_source.json) and
[target](examples/cycle_198_target.json).

```sh
python3 docs/collatz/check_twenty_digits.py
python3 docs/collatz/twenty_digit_quivers.py source > cycle-source-198.json
python3 docs/collatz/twenty_digit_quivers.py target > cycle-target-198.json
```

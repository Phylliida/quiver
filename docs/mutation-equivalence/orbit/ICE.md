# A Turing-degree compiler with one frozen vertex — proof draft

**Problem.** Fix a finite labelled skew integer matrix with just one index `f`
forbidden as a mutation letter. The input to the membership problem is any
matrix of the same size, not just matrices of a particular form. We still
mutate the full matrix. (There is no frozen–frozen data with just one `f`.)

**Claim.** There is an effective transformation from a finite group
presentation `P` to such a matrix `B` for which

    degree([B]_{ice, labelled}) = degree(WP(P)).

This is a claim about individual Turing degrees; the reductions back need
not be uniform. A version allowing relabelling of the mutable vertices is
explained below. In conjunction with the classical uniform degree construction
of Boone (given a c.e. set by index, produce a finite presentation with
word problem of the same degree), this gives Σ⁰₃-completeness of the index
set of recursive *full ice orbits*. The upper bound is the ordinary
complement-enumerator test; reduce REC for the lower bound. This is **not**
the upper reduction for the fully mutable problem: see `RETURN.md`.

The main issue is not encoding the word problem, but deciding arbitrary
endpoints with only that oracle. We will make a partial block followed by a
change of block grow the *principal matrix*, regardless of the data row. The
proof uses a tree for a free product of free abelian groups. It does not use
faithfulness of that product on a symplectic space.

## 1. The principal design

Take `m≥3` independent blocks of size 8. Within a block the data vectors used
below are

    ε = (+,+,+,+,−,−,−,−),     u = (1,1,−1,−1,1,1,−1,−1),
    h = (1017,985,1003,999,1009,993,1015,987),    D = diag(ε).

Important identities (the subset test takes 256 checks):

* `hᵀDh=hᵀDu=uᵀDu=0`, `1ᵀDh=1ᵀDu=0`, `hᵀu=0`, `uᵀu=8`.
* `Σ_{a∈S} ε_a h_a² ≠ 0` for every proper nonempty subset `S`.

For a fixed symmetric integer matrix `A`, diagonal 2, `A_ij ≡ 2 mod 16`, set

    M_ij = λ_ij h hᵀ − (A_ij/4) u uᵀ    (i≠j),
    P_ij = o_ij D M_ij D,

where `o_ij=−o_ji=±1` and `λ_ij=λ_ji=L+1/2+2c_ij`, `L` a large even
integer and `c_ij` fixed nonnegative integers. These blocks are all-even (use `h≡u mod 4`) and
`M` is entrywise positive. The `c_ij` can be chosen so that the maxima of
`M_ij` distinguish unordered block pairs (choose distinct multiples of
`1+max|A_ij|`). Call the matrices with the prescribed absolute values and
arbitrary `o` **base matrices**. Write `B` for the extension of `P` by the
row `q|_i = x_i uᵀ` at `f` and the negative transpose.

A whole block mutation at `i` toggles the incident `o` and sends

    x_j ↦ x_j − A_ij x_i    (including j=i).

Indeed independent mutations commute. Between external vertices the
corrections cancel by `M_ijᵀ D M_ik=0`, also when `j=k`. For the data row
use `corr(a,b)=(a|b|+|a|b)/2`, `uᵀM_ij=−2A_ij uᵀ` and `1ᵀD M_ij=0`.
This computation is independent of the signs `o` and of `x`.

## 2. Words and large chords

In this section use just the principal matrix `P`. Let `V` be free on the
initial labelled basis `e_v` and `ω(e_v,e_w)=P_vw`, without any
nondegeneracy assumption. Write `T_v z=z+ω(e_v,z)e_v`. These transvections
preserve `ω`; those within a block commute. Work with the **abstract** group

    Γ = *_{i=1}^m H_i,     H_i = ℤ^8,

represented by these transvections. We denote an element and its operator by
the same letter. `T_i(n)` denotes a whole syllable in factor `i` with exponent
vector `n`, so `T_i(n) z=z+Σ n_a ω(e_{ia},z)e_{ia}`. The coset tree has
ordinary nodes `g ∈ Γ` and block nodes `gH_i` adjacent to the ordinary nodes
in that coset. It is a tree by the reduced word theorem.

At any time each vertex originally of type `i` has a sign `s_v` and a
location `gH_i`; its vector is `s_v g e_v`. Right multiplication of `g` by
`H_i` does not matter. The current matrix is the matrix of `ω` on these
vectors. Initially all signs are positive and `g=1` for everyone. A mutation
at `v` negates its sign and moves each `w` with `b_vw>0` by the action of
`g T_v g⁻¹` on its location, leaving other vertices alone. Direct expansion
gives the mutation formula. A packet is all vertices at one location.

The internal block nodes on the tree path between two different locations
supply the syllables of the **chord** between them: in `g_y⁻¹g_z` discard
an initial syllable of the starting type and a final syllable of the ending
type. This gives the same pairing. At an internal node `p=gH_i`, write the
ordinary neighbour of `p` towards `y` as `g T_i(n_y)`, and similarly for
`z`. The oriented chord `y→z` has letter `n_z−n_y` there. Two endpoints
are in different arms at `p` iff this letter is nonzero.

Call a chord good if at every internal node the letter `n` satisfies

    |μ(n)| ≥ ||n||₁/8,   μ(n):=Σ n_a h_a²,    n ≠ 0.

Good subpaths are good. For a good chord, from `p` towards `y`, the vector
of evaluations `d_y(a)=ω(g e_{ia},s_y g_y e_y)` has all signs equal to
`ε_a` times **one** sign, called the germ of `y` at `p`. This also holds
at an end of the chord (using all eight test vectors there). It is independent
of the choice of `g` in the coset. The entries have magnitude ≥2.
More precisely, for `w=Dh`,

    d_y = t_y(w+error),   ||error||∞ ≤ δ,   |t_y| ≥ L/2,

for a sufficiently small fixed rational `δ>0`. The error bound is **uniform
in the length of the word**. At an internal `p` the sign of the pairing is

    sign b_yz = sign(t_y t_z) sign μ(n_y−n_z).                 (1)

Here and below a test vector at a block node is transported by its group
representative, not by the current sign of a resident.

**Proof and effective constants.** Take `H=max h`, `δ=1/(10000 H)`. In the
base, every distinct-block matrix is `±L w wᵀ + error` of entrywise error
at most some computable `K ≥ 1` independent of `L`. For example take the
largest absolute difference from this leading term, rounded up. Write
`C=32(H+1)` and choose `L` so large that

    CK/L ≤ δ/2,   C/L ≤ 1,    C²(H²+K)/L < 1/4.

Start with the terminal basis vector and work backwards. At a block of
the path the vector `z` coming from the rest of the word, **before** applying
the local letter, satisfies `||z||₁ ≤ C |t|/L`, and its evaluations have
the displayed form. For the first evaluation use `|t|=L h_a` for the terminal
letter. At an internal letter `n` the new vector is
`z'=z+Σ n_a d(a)e_{ia}`. Put `J=|μ(n)|≥1`. The contraction of its added
part with `w` has magnitude ≥`J|t| (1−8Hδ)>J|t|/2`. Thus in the next
block take `t'` to be this signed contraction times `±L`. The error from
applying the bounded error matrix to the added part is ≤`8K(H+1)J|t|`;
that from `z` is ≤`C(H²+K)|t|`. Increase `L` also so that twice the sum of
these two constants is ≤`δ L`. This proves the evaluation assertion; the
norm bound follows from `||z'||₁ ≤ (1+8(H+1))J|t| ≤ C|t'|/L`.
For (1), at `p` omit the local syllable from the product. The residual
pairing has absolute value at most `C²(H²+K)|t_y t_z|/L`. The term from the
syllable is `Σ(n_y−n_z)_a d_y(a)d_z(a)`; after division by `t_y t_z` its
error from `μ(n_y−n_z)` is ≤`8J(2Hδ+δ²)<J/4`. This proves (1). In particular
when creating a good letter between endpoints formerly in the same arm, the
old value is less than `|t_y t_z|/4` in magnitude, and the new value is
larger than `|t_y t_z|/2`. Take also `L≥4` throughout.

## 3. Escape after a partial block

Starting at a base, first fire a proper nonempty subset of one packet, then
continue by firing nonempty subsets of packets, never the same packet twice
in succession. The packets are updated after each such move. The last packet
fired is called the apex. We prove:

* All chords are good. Different locations have no zero entries between
  them. No packets merge; the initial partial move splits every other base
  packet in two. Thus the principal state after departure is never a base.
* After the first move, each further packet move strictly increases the sum
  of absolute principal entries above the diagonal.

Here are the details of the induction. An outside location sees a single
sign pattern across any fixed packet `p`, namely its germ times
`r_a=s_{ia} ε_a` on residents. A packet is homogeneous if `r` is constant
on residents. All packets other than the apex are homogeneous. We track the
following two auxiliary assertions at an occupied internal point `p` of the
path `y→z`:

* **Path condition.** If a resident `a` of `p` sees `y,z` with opposite
  signs, and `p` is not the apex, the triangle is transitive, i.e.
  `sign b_yz = −sign b_ay`. If the signs are equal impose no condition.
* **Apex condition after a homogeneous firing.** For every pair of outside
  vertices of opposite germs at the apex (whether or not formerly in one
  arm), the triangle is transitive for the unfired residents, cyclic for
  the fired ones. All such pairs are now in different arms. At the initial
  firing use instead the two-arm description below.

**Local move at `p`.** Firing `S` changes `n_y` by the indicator vector of
those `a∈S` with `b_ay>0`. For equal germs there is no relative change.
For opposite germs the increment of `N=n_y−n_z` on `S` is `sign b_ay`.
At the initial firing all `N` were zero, so newly created letters have mass
`±Σ_{S} ε_a h_a²`, nonzero by design, hence good by integrality. There are
just two arms, one per germ, and **every** other initial block splits between
them. Between the arms the sign is constant by (1).

At a later firing `p` is homogeneous. If an old letter is present and the
germs are opposite, (1) and the path condition imply that its mass has
the same sign as the increment. Thus `|μ|` gains `Σ_{a∈S} h_a²`, while
the one-norm gains at most `|S|`. Goodness persists, also for a new letter.
The sign in (1) gives the apex condition because the fired residents flip.
For a pair in different arms already with opposite germs, the corrections
have the sign of the old entry, so it strictly grows in magnitude. For a
new separation the last estimate of §2 gives strict growth. This includes
two vertices formerly at the same point, by using equal representatives
there. Incident entries at the pivot merely change sign.

**Tree bookkeeping.** The arm rule never identifies distinct occupied arms.
Within an arm group the vertices by their move (the two possible rotations
at `p`). Each group is translated as a unit. Paths between different groups
are the old paths to `p`, now joined at `p`; paths within a group are
unchanged up to translation. Thus all internal letters off `p` are inherited,
possibly reversed. No new occupant is introduced at an internal point of a
translated half-path: translate back the group, whose occupants are a subset
of the original ones. Every packet away from `p` is now homogeneous: at a
former point `q` the vertices staying together have the same sign towards
a given fired resident of `p`, so the germ rule gives constant `r` on that
subset. This works for the first firing too.

**Path condition away from `p`.** Let `a` be a resident at an internal point
`q≠p` of a new chord. Use the following exhaustive cases.

* If `y,z` undergo different rotations and neither is at `p`, `q` lies on one
  half-path, say towards `y`. Then `a,y` moved together. Both cross entries
  `b'_yz,b'_az` have the same sign, by the new apex condition (or the
  initial two-arm rule). This implies the desired transitivity whenever
  required. For a path ending at a pivot resident `z`, `a,y` again moved
  together. They had the same sign towards `z` and still do, even if `z`
  flipped. This gives the same conclusion.
* Otherwise all three moved together and the entries are unchanged. If `q`
  was not the old apex, use induction. If it was, and `a` sees `y,z` with
  opposite signs, take a newly fired vertex `k` at `p`. Then `b_ka,b_ky,b_kz`
  all have the same sign before the move. If `q` came from a homogeneous
  firing and `a` was fired then, `k` sees one of `y,z` through a cyclic
  triangle with `a` (choose the one of opposite germ to `k` at `q`). This
  contradicts the equal signs. An unfired `a` has transitivity already.
  In the initial two-arm case `k` shares an arm with, say, `y`. By the
  constant sign between arms, `b_yz` has the sign of `b_kz`, hence of
  `b_ka`, hence of `b_ya` as required.

Finally every subsequent packet sees both signs among the outsiders. This
holds in the base. Immediately after a move, a vertex off the pivot has
one sign towards the fired vertices, and the opposite sign towards the
outsiders of opposite germ (nonempty); this follows from the cross-update
sign for homogeneous firings. For the **first** firing use the following
check instead: if some selected control has sign agreeing with the net
signed square sum, its triangle with any two vertices in opposite arms is
cyclic. Such a control exists. Firing at the pivot itself preserves the two
signs for each pivot resident. This proves strict increase at every later
move and completes the induction.

## 4. Consequence for arbitrary ice endpoints

Compress any mutation path into packet moves, using commutativity and
involutivity on each packet. For precision one can take a shortest path
and, among those, a decomposition with fewest moves. Two consecutive moves
at the same location can be combined by symmetric difference. Read off the
prefix of whole base blocks. The remaining path is empty or starts with a
proper nonempty subset and falls under §3. In the latter case the number of
packet moves is at most one plus the target's total principal arrow count.
All have size ≤8. Hence given any target one can undo all possible tails by
**finite** search, and only has to decide reachability by whole blocks for
base endpoints (including the data row). This bound is on the tail, not the
computational prefix. The exact base shape and `q|_i=x_i uᵀ` are directly
checkable. Also, between two base states there cannot be any tail: departure
increases the number of packets, which can never go back down.

## 5. The group put into the data row

Here are details to ensure the construction preserves the **upper** degree,
not only the lower degree. We use the commutator/normal subgroup method of
Tang §§2–3, with a one-vector orbit replacing four frames. All changes of
presentation below are effective. Degrees refer to fixed presentations.

**Involutions.** Given `G=<a_i | R>` first form `G * Free(h_i)`, adjoining
enough letters to ensure at least three eventual involution generators.
Use the generating list `b_i=h_i, c_i=a_i h_i`, plus any extra free generators.
Each is infinite cyclic with membership and exponent recovery relative to
`WP(G)`: the exponent is forced by the projection onto the corresponding
`h_i` exponent sum, and then verify equality. For each listed `d` adjoin
an involution `s_d` inverting `d`. This is amalgamation with the infinite
dihedral group over that cyclic subgroup, so embeddings and the word
problem upper bound persist by the normal form theorem. The same exponent
algorithm still works for the yet-unused `d` by first testing membership
in the original free product and rewriting into it, using the same normal
forms. (The exponent homomorphism on the *whole* group need not extend.)
The resulting group `J` has a presentation on involutions `s_d, s_d d`,
with squares included among the relators. `WP(J)` and `WP(G)` have the
same degree.

**Twisted fibre product.** Let `F` be free on this alphabet and one new
letter `x`; `θ` inverts the individual generators. Put in the list `T` all
generators, each relator `r` of `J` (including squares), and all `q r` for
letters `q`. Let `N` be the normal closure of `θ(t)t`, `t∈T`, `E=F/N`.
In `E` each relator `r` is central by the two relations for `r,q r`.
The quotient killing these central elements is precisely `J * ⟨x⟩`,
since inversion on the involutions acts trivially there. In particular
`WP(E) ≤_T WP(G)`: first test in the latter free product. If trivial there,
enumerate a proof as a product of conjugated relators, now central in `E`.
Their exponent vector is tested against a **fixed** subgroup of a finite
rank free abelian group, hence decidable (a basis can be hard-coded; we
are not claiming an effective way to find that basis). Conversely `u=1`
in `J` iff `[x,u]=1` in `E`, by centrality and the free product normal form.
The subgroup `M≤F×F` generated by `(t,t⁻¹)` for `t∈T` consists exactly of
pairs `(a,b)` with `b=θ(a)` in `E`: it contains the twisted diagonal and
hence `{1}×N` by conjugating the differences of generators from it. Here
`N` is `θ`-invariant. Thus `M` membership has degree `WP(G)`.

**A one-vector orbit.** Embed `F` into `SL₂(ℤ)` by sending letter `j≥1`
to `U^j V U^(−j)` for upper and lower unitriangular elementary matrices
`U,V` with off-diagonal 4. With `d=(1,1)ᵀ`, the alternating nonzero powers
of `U,V` in a reduced product grow the infinity norm of `d` by at least
3 per syllable: each power changes the initially smaller coordinate into
the larger, starting at a tie. A reduced word of `F` in maximal same-letter
powers becomes such a product, with nonzero intervening upper powers.
Thus the representation is faithful and `d` has trivial projective stabilizer.
A primitive column can be tested for membership up to sign in this orbit,
and the unique representing word recovered, by enumerating boundedly many
alternating powers. Indeed at exponent `s` the growth factor is ≥`4|s|−1`.

On 2-by-2 matrices set `X=d (−1,1)`, `s(Z)=−adj Z`, and
`β(Y,Z)=tr(adj(Y) Z)`. Here `s(X)=X`. Use the normals `g_i` representing
`1` and the list `T`, and put `A_ij=β(g_i,g_j)`. The normals span: use
`1` and the first three generators, whose differences from the identity
have independent traceless coordinates by Vandermonde. All are congruent
to the identity mod 4, so §1 applies: a determinant-one matrix `I+4Z` has
trace `2−16 det Z`. Put `x_i=β(X,g_i)`. Its updates in
§1 are exactly the evaluations on the transforms of `X` under

    r_i(Z) = Z − β(Z,g_i) g_i = −g_i adj(Z) g_i.

`r_1=s` for the identity normal (index the list starting at 1). Products
of the reflections generate the action of `M` by `Z ↦ aZb⁻¹` together
with `s`, which normalizes it by swapping factors. Since `s` fixes `X`,
the orbit is exactly `aXb⁻¹` for `(a,b)∈M`. The two primitive factors
of such an outer product are `ad` and the row `(-(bd)₂,(bd)₁)`, unique
up to simultaneous sign. For any proposed evaluation list, solve for `Z`
by linear algebra, check all evaluations, then recover the two words via
the preceding bounded search (reject if factorization fails), check the
actual matrix equality, and test membership in `M`. The stabilizer of `X`
in `F×F` is trivial.

**Parity of block moves.** The orientations `o_ij` also record the parities
of the letters used. Given an evaluation list in the orbit, find any word
reaching it by enumeration. The attainable parity vectors are its translate
by the parity image of the stabilizer of the initial list, a fixed subgroup
of `(ℤ/2)^m`. Hard-code this finite set for the upper reduction. For the
lower reduction ask the orbit oracle about all finitely many orientations
with the given evaluation list of `aXb⁻¹`; some answer is yes iff `(a,b)∈M`.
This completes the labelled ice argument.

**Relabelling.** Try all permutations fixing `f` for the upper reduction.
For the lower one a path to a relabelled base has no partial tail by the
packet count. The zero pattern of a base identifies the blocks. Their
pairwise maximum weights fix every block since the unordered pair labels
are distinct and `m≥3`. Within a block, the eight `h` values are distinct;
for `L` large the order by largest absolute entry to any one other block
is precisely their order (increase `L` so `L>2K`). Thus even within-block
labels are fixed. Forgetting the labels does not affect the lower reduction.

## 6. A fixed target test with no frozen vertices at all

Let `S` be the following **one fixed recursive set**, not depending on any
program or group:

    S = {B : ker B contains no strictly positive vector}.

Use rational linear programming (replace strict positivity by `v≥1` by
scaling). Consider also `S₀ = {B : ker B vanishes identically at some
coordinate}`. For our instances the intersections of their *ordinary*
classes with `S` and `S₀` coincide.

In the construction take the data row multiplied by any fixed positive
even integer `p` (multiplying every initial `x_i` by `p`). The reflection
formula is linear, so all previous conclusions hold with the scale removed
when decoding. All entries of the resulting ordinary quiver `B` are even.
On every control block put the positive vector `h` and at `f` put zero.
This is a kernel vector by the identities of §1. Its budgets are strict:
every control sees large positive entries on the other blocks, and the
nonzero row at `f` pairs to zero with the positive control vector, so has
strictly positive budget too. Moreover the whole kernel vanishes at `f`:
the nonzero data row `q` annihilates `P` since `uᵀDh=uᵀDu=0`.
For `Pz−qᵀt=0`, multiplication by `q` gives `t=0`.

Apply Tang normalization (`Tang/Normalize.lean`, nonnegative version) to
any path. Transport replaces `v_k` by `Σ_j [b_kj]₊ v_j − v_k`, leaving
other coordinates fixed. A shortest path has nondecreasing transports:
if a decrease occurs, commute it back past the preceding step whose inverse
is nonincreasing, and cancel. This works since a decrease and another
nonincrease cannot be adjacent by the two budget inequalities and evenness.
Until the first mutation of `f`, all controls remain positive and `v_f=0`;
the data row stays nonzero by invertibility of the row mutation. Its scalar
product with the positive part of the kernel vector is zero (i.e., its
signed evaluation on the controls is zero), so the first mutation of `f`
turns the last coordinate positive. It stays positive from then on. On the
other hand any path avoiding `f` transports the **entire** kernel bijectively,
without changing coordinate `f`, so the endpoint is in `S₀`.

Consequently `[B] ∩ S = [B] ∩ S₀` is exactly the ice orbit closed under
relabelling. The vanishing coordinate is unique (all controls have a
simultaneously positive witness), hence recovered on any such target.
This proves, for a fixed natural target condition,

    degree([B] ∩ S) = degree(WP(G)).

In particular `{B : [B] ∩ S is recursive}` is Σ⁰₃-complete by the same
index argument, even restricting sources to `S₀` with all entries even.
The property S can equivalently be replaced here by `S₀` or by the absence
of a strictly positive *integer* kernel vector. There is no path restriction
in this statement.

**Remaining difficulty.** This does not transfer the upper bound to `[B]`.
A first firing of `f` produces a target outside S, and further mutations
can mix unlike arms of the control packets. The proof of §3 crucially needs
the single common germ on every arm: it fails for `u` in place of `Dh`.
It would suffice to bound, for reachable targets, the shortest distance
*back to S* computably in target size, or even relative to the word problem
of `G`. Then enumerate that ball and test `S` and the ice orbit. This is
also necessary for decidability of `[B]` if `WP(G)` is decidable: test
membership first, then BFS from each YES target until S is reached.

**Classical uniformity input.** The uniform construction, not just the
existence of a group for each degree, is important here. See C. F. Miller III,
[Decision problems for groups — survey and reflections](https://doi.org/10.1007/978-1-4613-9730-4_1),
discussion of word problems of prescribed degree, and W. W. Boone,
[Word problems and recursively enumerable degrees of unsolvability. A sequel](https://www.jstor.org/stable/1970530).
For REC and the complement-enumerator test see `../COMPUTABLE-FAMILIES.md`.

# What remains in passing from the ice proof to ordinary mutation

**Update:** see [GATES.md](GATES.md) for the permanent mark, LP and loop
theorems for fully mutable quivers and the remaining irrational-cone case.
The loop theorem is independently proved in Lean. See [COMMON.md](COMMON.md)
for the finite common grading argument and its compactness limitation.

Throughout, `S` means the recursive set of matrices having **no strictly
positive vector** in their kernel. Let `B=B(P)` be the ordinary matrix of
`ICE.md`, constructed from a finite group presentation `P`, and write `A=[B]`
for its full ordinary mutation class. All searches permit relabelling. The
following consequences concern *fixed* `B`, not the uniform degree of a
function of `P`.

## Exact remaining condition

The function `r(T) = min{|w| : μ_w(T) ∈ S}` is a partial computable distance,
computed by ordinary BFS with a rational LP at the vertices. It is defined on
all of `A`, and whenever defined supplies an endpoint `U` with `T ∼ U`. Put

    R_B(n) = max({ r(T) : T ∈ A, size(T) ≤ n } ∪ {0}).

Here size is any effective finite-box encoding length. `R_B` is lower
semicomputable: enumerate `A` and compute `r` for each member. The results of
`ICE.md` imply the degree identity

    deg A = deg WP(P) ∨ deg R_B .

Indeed `A` computes both terms by restriction to `S` and by testing finite
boxes. Conversely compute the return bound and search to that depth. If no
return, reject. Otherwise use the ice algorithm on the first return. This works
with **any** oracle-computable majorant of `R_B` in the upper direction.
Thus the remaining question for this compiler is whether `R_B` has a recursive
majorant whenever `WP(P)` is recursive. It is *not* necessary to bound the
computation inside the ice layer. And to prove Σ⁰₃-hardness this way one need
only do this for presentations in the range of a uniform degree construction.

One possible alternative is a positive-kernel theorem **independent** of the
compiler. If the property `r(T)↓` were decidable for connected even quivers with at least two vertices then the
BFS itself would suffice: check this property first. Even the following
weaker assertion would suffice: for every connected even `T` on at least two vertices, either `r(T)↓` or its
class contains a strictly positive weak source. The compiler outputs connected matrices, so disconnected inputs can be rejected. The alternatives are c.e. and
disjoint by Tang normalization. No proof of exhaustiveness is assumed here.

## The result is stable under *every* computable enlargement by distance

Fix **any** total computable `g(T)≥1` and define the decidable target promises

    N_g = {T : r(T)≤g(T)},      P_g = N_g ∖ S .

Then, with **ordinary** mutation and no promise on the paths,

    deg(A ∩ N_g) = deg(A ∩ P_g) = deg(A ∩ S) = deg WP(P).

Indeed, given `T ∈ N_g` compute any return and ask about the endpoint in `S`.
For the reverse reduction every YES matrix in `S` has a one-step neighbour
outside `S`: find the unique coordinate at which the kernel vanishes and
mutate there. To see this, transport the positive-on-controls vector from
`B` by the ice word of `ICE.md` §6; it remains positive on the controls and
zero at that coordinate. The nonzero data row and the kernel identity make
the new coordinate positive. Hence one may equivalently OR over the finitely
many neighbours in `P_g`. A false input cannot have a true neighbour.

Thus, for **each such fixed promise**, including the positive-kernel targets
one mutation from the boundary, the index sets testing recursiveness of these
restricted classes are Σ⁰₃-complete. The source itself may be taken to have a
positive kernel vector (replace it by `μ_f B`), even for `P_g`. Conversely,
restricting to positive-kernel targets **without** a return bound does not
simplify the problem here: `A` is Turing equivalent to `A ∖ S`, by the very
same one-step argument.

It is not legitimate to take a union of the algorithms for constant radii
to infer the unrestricted result. The failure to halt on arbitrary NO
instances not returning to `S` is precisely the remaining issue.

## Why the common-sign proof does not immediately extend

Section 3 of `ICE.md` uses a primary evaluation proportional, up to relative
error, to `w=D h` at every arm of a principal block. The data endpoint can
instead give a column proportional to `u`. There is an exact obstruction,
not just loss of margin, for the naive extension of the estimates. Let

    I = {a : sign(w_a) = sign(u_a)} = {0,1,6,7}.

Then

    Σ_{a∈I} ε_a h_a² ≠ 0,       Σ_{a∈I} ε_a w_a u_a = 0.

The second equality uses `h₀+h₁=h₆+h₇`; it also holds for the complementary
half. Thus a nondegenerate primary turn of the tree can have a vanishing
leading term for a mixed turn. In the block formula this means that firing
just one whole sign half can already implement the full, *small* data update
on one side and no update on the other, even though the principal matrix has
made a huge jump. Increasing the constant `L` does not fix this cancellation.
A proof for the ordinary class must handle these turns, avoid them by a
redesign, or use a different invariant such as the return property above.

## Status

`ICE.md` is a paper proof draft. `check_ice.py` is for small arithmetic and
mutation checks. `lean/QuiverMutation/Tang/IceSlice.lean` checks the general
labelled slice lemma of §6 (not the chord or degree arguments); the
unlabelled step in §6 is by uniqueness of the vanishing coordinate.

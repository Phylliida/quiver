# A paper in three parts · inherited from v1

[Correctness](index.html#tab=list&goal=recognize&read=recognize&sort=route&part=logic&route=orbit.published.opp.brtbridge.pivots.etrule.gamefree.rawK) · [Runtime](index.html#tab=list&goal=runtime&read=runtime&sort=route&part=cost&route=orbit.published.opp.brtbridge.pivots.etrule.gamefree.rawK) · [Semidefinite](index.html#tab=list&goal=finite&read=finite&sort=route&part=finite&route=orbit.published.opp.brtbridge.pivots.etrule.gamefree.rawK)

For the two new mathematical derivations see [CHANGES.md](CHANGES.md). The question in each part is different. The following are working paper arguments. The Lean snapshot covers the implemented scheduled algorithm, not the statement about **every** sweep policy below.

## I. The indefinite case: does this procedure decide?

**Present the simplest choice first.** Keep the Laurent front end, sign test and projected local tests. Orient the standard columns so their heights are nonnegative. Until every pair has nonpositive symmetric contact, choose a positive pair at minimum slot distance. Send the shorter endpoint toward the other one; break ties as in the local rule. Stop after the first positive crossing and choose again. Negative attempts reject. On a genuine frame the route lemma makes every intervening contact with this traveller nonnegative, and minimal distance makes each zero. So the two endpoints become neighbors by mere commutations. A division is one crossing for this purpose.

**More generally**, start with any positive pair. Walk the shorter endpoint in one direction toward its partner. Stop at the partner, whenever the traveller changes as a vector, or optionally after any positive crossing. No sweep can quit just after swaps. This describes the local sweeps for which the claim is made, **not** arbitrary choices of adjacent braid generators.

An accepting trace gives a frame by reversing its exchanges; the expanding sign test promotes it to a YES certificate. On YES inputs a selected genuine frame exists. For a local sweep its unchanged traveller has the certified contacts with every still-unvisited vector. Ties and projection checks are safe on such a frame. These two directions do not use a schedule. It remains to rule out an infinite run, especially on NO inputs.

### A reusable order lemma

Consider one moving target and fixed pivots. Pivots can pass each other only orthogonally. At a meeting of $x$ and the target $y$, contact zero permits just a swap; positive contact $c$ replaces $y$ by $y-cx$ and swaps positions; negative contact blocks. The pivots have squared length two. There are no other changes to the target.

**Claim:** a pair cannot meet twice if either meeting is strict (positive contact). Take a shortest interval of crossings whose endpoints violate this. These are consecutive meetings of this pair. Just after the first meeting the contact is negative if the first was strict and zero otherwise. For the second to be allowed and at least one of the two to be strict, this contact must change. Thus an intervening strict meeting with some pivot $z$ nonorthogonal to $x$ is necessary.

Immediately after the first meeting and before the second the target is adjacent to $x$ in the retained list. The pivot $z$ cannot pass $x$. To meet the target in between, it must enter and leave the interval between the target and $x$ by crossing the target. One such meeting was strict. This gives a shorter violation. Allowing **either** endpoint to be strict is important: the two inner meetings might occur in the opposite order of contact types from the two outer ones.

### The projected trials halt without dyadic epochs

Use the positive pre-change scale $\ell$ proved by `freeze`. The local tests include the mass check on a division direction **before** quotient search, the central-line prohibition, frozen-vector preservation, height nonincrease and the test that a flip at least halves the old taller height. The last is a local comparison, not a restart policy.

In a hypothetical infinite run a label can first drop below $\ell$ only once, and is then fixed as a vector. After the last such entry, every strictly positive height is bounded below by some $\delta>0$: take the minimum of $\ell$ and the finitely many positive fixed heights below it. This is an existential, run-dependent number, not an input cutoff.

An ordinary unflipped positive crossing with a positive pivot drops total height by at least $\delta$ by integrality of the contact. A division or flip drops it by at least $\delta/2$. A nonnegative sum admits only finitely many such drops. In the remaining tail every strict crossing uses a zero-height pivot and a positive target. Frozen pivots stay fixed; they can pass each other only at contact zero. For one positive target erase all other positive labels. Their meetings with the target were mere swaps, so the retained list satisfies the order lemma. At most one strict crossing per pivot and target remains. There are finitely many pairs, yet every completed sweep must include a strict crossing. Contradiction.

This proves qualitative termination on arbitrary projected trials. It gives **no** polynomial bound on $1/\delta$. It does not cover the old prefix-only variant without the projection tests.

## II. How to get polynomial time

The nearest-pair rule is a decision procedure here; no claim about its polynomial speed is needed. Now freeze priorities by increasing recorded height and permanent label. Pick the earliest target with an earlier positive partner, then its nearest such partner. Interrupt on halving a positive recorded height. This is a legal refinement: an uninterrupted strict crossing changes the later priority, and the intervening earlier labels are crossed orthogonally or the run rejects. A traveller cannot change before reaching its partner unless there is an interruption.

For a stage of constant target, delete later labels and reuse the order lemma. The earlier labels are fixed pivots in this projection of the list. Thus there are at most $\binom n2$ uninterrupted sweeps per epoch. Only changing columns pay for restarts. The existing bound on $\log^+(W/\ell)$ is polynomial even though the qualitative $\delta$ could have been far smaller. The coefficient and failed-proposal estimates now complete the bit argument.

## III. A standalone semidefinite result

Use the default **Seven · independent** entrance. Only parity of the tree exponents is needed. For a YES input, take any admissible companion and switch to negative tree edges. A nontree edge is positive exactly when the fundamental cycle has odd prescribed parity: split at chords and count them twice. This identifies the companion with $S=M(1)$ without a compatible order search.

At a mutation negate the pivot basis vector and reflect just the outgoing neighbors in that pivot. The resulting Gram is the plus companion mutation; compute its cross entries and use Seven's admissibility theorem on the YES orbit. This unimodular congruence can change only the pivot coordinate of a fixed radical vector. Follow a witness to an acyclic endpoint: its Gram switches to obtuse by chordless parity, hence has corank at most one in the connected PSD case. That is exactly the input for the definite-deletion and insertion proof. On arbitrary inputs the successful mutation log and the structural preflights give soundness and a cost bound. This part can be an appendix. The alternate seed entrance shares more preliminaries.

## What the Neville–Thomas draft buys

The useful observation in [spth.tex](../../../spth.tex) is the run of braid generators (`lem:run of sigmas ExceptionalSeq`, in the signed braid section). In the present convention, carry $-e_k$ over a block as a fixed pivot. Every crossed column receives the same reflection $J=s_{e_k}$. The sink reversal applies $J$ to the whole list, so all those columns return to themselves by $J^2=I$ and the pivot becomes $e_k$ at the front. Only the two Euler entries and the coefficient sign need checking. The atlas derives the run directly in `slide` and uses it in `rotate`.

The lattice notion of a root in that draft is not, by itself, a guarantee of membership in the real Weyl orbit. Nor does mapping categorical sequences to numerical ones prove a converse lift for arbitrary frames. Keep the public exceptional-sequence and signed-seed citations. No unpublished black box, skew-symmetrizable runtime claim or extra assumption is introduced by this shortcut.

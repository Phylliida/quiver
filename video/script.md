# Is This Quiver Secretly Acyclic?

Script and storyboard for an explainer video on the algorithm in `writeup/acyclicity.tex`.

- **Audience:** knows quiver mutation; no representation theory or Coxeter groups assumed.
- **Target length:** about 16 minutes at about 145 words per minute.
- **Format:** Manim animation, Piper text-to-speech narration, burned-in captions available as a separate `.srt` file.
- **Conventions on screen:** a fixed color for each object. Positive c-vectors are teal and negative ones coral. p is orange, q is blue, rho is gold, and the Coxeter axis is gold.
- **Design rules used (from the literature review):** motivate in the first 30 seconds; a concrete example before any definition; name the tempting wrong idea; pose a question and pause before each reveal; build every figure in sync with the narration; animate only what changes; end each chapter with its result on screen; state honestly what is proven.

Lines tagged `N[id]` are spoken. `[PAUSE n]` is n seconds of silence with a "Pause and think" card. `V:` describes the picture.

---

## Chapter 1: The question (about 1:45)

**1.1 Hook**

V: A four-vertex quiver appears arrow by arrow, with weights 7, 110, 5, 79 and 379. Its oriented cycles pulse.

N[hook1]: Here is a quiver with four vertices. It is full of oriented cycles, and one bundle has three hundred and seventy nine arrows. Can you mutate it until there are no oriented cycles at all?

V: Five mutations play in sequence: at vertices 2, 3, 1, 4 and 2. The weights shrink: 379 becomes 16, then 2, and the quiver ends acyclic with weights 2, 1, 3, 1 and 2.

N[hook2]: This one, yes. Five mutations, at vertices two, three, one, four, and two, and the cycles are gone.

N[hook3]: But I only knew those five moves because I built this quiver from the acyclic one. Handed it cold, you would have to search. There are hundreds of paths of length five, and nothing tells you how deep to look.

**1.2 The harder half**

V: Two four-vertex quivers side by side, labelled Q and Q prime (Fomin and Neville's example). Q has cycles. Q prime is acyclic.

N[twins1]: It gets worse. Here are two quivers from a paper of Fomin and Neville. The one on the right is already acyclic. The one on the left can never be made acyclic: no sequence of mutations, however long, removes all its cycles.

N[twins2]: How would you ever prove that? [PAUSE 3]

N[twins3]: Searching can confirm a yes, but it can never confirm a no. The other natural idea is an invariant that tells the two apart. But these two agree on the invariants of cyclically ordered quivers. Their companion matrices, which we will meet shortly, are related by braid moves.

V: Caption: "search: can prove YES, never NO" and "invariants: can't tell these apart".

N[twins4]: So we need a search that knows when it is allowed to stop. This video explains an algorithm that decides, for any quiver, whether it is mutation-acyclic. When the answer is yes, it hands you a certificate you can check by hand.

**1.3 Roadmap**

V: Four cards: 1 Receipt, 2 Search, 3 Never misses, 4 Always halts.

N[road1]: There are four parts. First, what a yes-certificate looks like, and why checking one is easy. Second, how the algorithm finds one, using some beautiful geometry. Third, why it never misses one, which is where the new theorem lives. And fourth, why it always stops.

N[road2]: One note before we start. For three vertices there is already a closed-form answer, due to Beineke, Brüstle and Hille. We will still use a three-vertex example, because in rank three the geometry fits in a single picture. The algorithm works in every rank.

---

## Chapter 2: The receipt (about 2:30)

**2.1 c-vectors**

V: The acyclic quiver with double arrows 1→2, 1→3 and 2→3. A frozen square vertex is attached to each vertex, with an arrow from the frozen copy to the vertex. One mutation plays. Each vertex's arrows to the frozen squares are tallied into a column vector, colored teal or coral by sign.

N[cvec1]: Start with an acyclic quiver, Q zero. Attach a frozen copy of each vertex, with one arrow from the copy to the vertex. Now mutate as usual, but only at the original vertices. The arrows to the frozen copies keep a record of where you have been.

N[cvec2]: For each vertex k, count the arrows between k and each frozen copy, with a sign for direction. That list of numbers is the c-vector of k. A famous theorem says every c-vector is sign-coherent: its entries are all non-negative or all non-positive.

**2.2 Speyer and Thomas**

V: Three condition cards appear one at a time.

N[st1]: Speyer and Thomas went further. They found exactly which lists of vectors are the c-vectors of a seed reachable from Q zero. There are three conditions, and each can be checked with integer arithmetic.

N[st2]: One. Each vector is a real root of Q zero. Concretely, you can reach it from a standard basis vector by a chain of reflections, which we will define in a moment.

N[st3]: Two. Any two vectors of the same sign have non-positive pairing.

N[st4]: Three. List the positive vectors first and the negative ones after. Then the product of their reflections, in that order, equals one fixed element, called the Coxeter element.

N[st5]: And once you have the c-vectors, a formula of Nakanishi and Zelevinsky recovers the exchange matrix: B of the seed equals C transpose, times B zero, times C.

**2.3 The receipt**

V: A receipt slip prints out, listing the acyclic quiver and the four-by-four matrix C for the hook quiver. Each check gets a green tick.

N[rec1]: So here is the receipt for a yes: an acyclic quiver, and an integer matrix C. Check the three conditions. Compute C transpose B zero C. If you get back your quiver, then the seed exists, and your quiver is mutation-equivalent to Q zero.

N[rec2]: For our four-vertex quiver, this is the receipt. Every check is integer arithmetic. No search, and no trust required. That is the first guarantee: every yes the algorithm prints is correct, with its proof attached.

N[rec3]: The hard part is finding C. The search space is every integer matrix. We need a map.

---

## Chapter 3: Finding the receipt (about 4:30)

**3.1 The companion**

V: The three-vertex example: a cycle 1→2→3→1 with weights 58, 10 and 574. An ordering 1, 2, 3 is chosen. The matrix U is built entry by entry: ones on the diagonal, minus the arrow counts above it, zeros below.

N[comp1]: Here is a quiver with three vertices. Put its vertices in some order, and write down this matrix. Ones on the diagonal. Above the diagonal, minus the number of arrows from the earlier vertex to the later one. Zeros below. It is called the unipotent companion of the quiver, and we will call it U.

N[comp2]: Quick check. If the quiver is acyclic, and the order follows its arrows, what do the entries above the diagonal look like? [PAUSE 3]

N[comp3]: They are all zero or negative. That is the Euler matrix of an acyclic quiver, a matrix that comes from its representation theory. A quiver with cycles always leaves a positive entry above the diagonal, whatever order you choose.

**3.2 The key fact**

V: The c-vectors of a seed are drawn as arrows. A grid shows Q zero's Euler form evaluated on each pair. The grid fills in and becomes exactly U.

N[key1]: Now the key fact. Take any seed reachable from Q zero, with exchange matrix B. Put its c-vectors in the Speyer-Thomas order. Evaluate Q zero's Euler form on every pair of them. The matrix you get is exactly the companion of B, in that order.

N[key2]: Read that backwards. The companion, which you can write down from B alone, is the Euler form of an acyclic quiver written in an unfamiliar basis. So there must be a change of basis that turns U into an honest acyclic Euler matrix. And in that new basis, the coordinates of your old standard basis vectors are the c-vectors. Finding the basis is the same as finding the receipt.

V: On screen: "find a basis Γ in which U looks acyclic ⇒ receipt = Γ-coordinates of e₁, …, eₙ".

**3.3 The allowed moves**

V: The symmetric matrix U + Uᵀ. A root v and the reflection formula. One basis vector is replaced by its reflection in another.

N[move1]: Which changes of basis are allowed? Reflections. Add U to its transpose to get a symmetric pairing. For any vector v whose pairing with itself is two, reflecting in v sends x to x minus the pairing of v and x, times v. Reflections keep the integer lattice and the pairing. Our basic move replaces one basis vector by its reflection in another.

N[move2]: There is one more character. Multiply the reflections in the standard basis vectors, in order. The product is the Coxeter matrix, c equals minus U inverse times U transpose. Single reflections preserve only the symmetric pairing. The Coxeter element also preserves U itself, the part that remembers which way the arrows point.

**3.4 The picture in rank three**

V: The cone of vectors with negative self-pairing, seen end-on, becomes a disk. The disk fills with geodesic walls: an ideal-triangle tessellation of the hyperbolic plane.

N[disk1]: In rank three, all of this fits in one picture. The vectors with negative self-pairing form a cone. Look straight down the cone and it becomes a disk, the hyperbolic plane. Each root is a wall, drawn as a geodesic. The walls cut the plane into chambers. For our example every chamber is a triangle with all three corners at infinity.

N[disk2]: Each chamber has three walls, and their roots form a basis, a candidate for our new basis. So which chamber should we pick?

**3.5 The tempting idea**

V: Every chamber is tested in turn. Passing chambers glow gold and failing ones dim.

N[tempt1]: Here is a tempting thought. Reflections preserve the pairing, so every chamber should be as good as every other. Let us test it. For each triangle, compute U on its three roots, and ask whether it is an acyclic Euler matrix. In this patch there are about fifteen hundred triangles. Make a guess: how many pass? [PAUSE 3]

N[tempt2]: Nineteen. And they line up along a single curve. Reflections preserve the symmetric pairing, but not the direction of the arrows. Only the Coxeter element preserves that.

**3.6 The Coxeter axis**

V: Two gold points appear on the boundary circle. The geodesic between them is drawn. The Coxeter element acts as a glide reflection: it slides the tessellation along the axis and flips it across, carrying each gold chamber three steps along the chain.

N[axis1]: That curve is the axis of the Coxeter element. For a wild quiver, c has a real eigenvalue rho bigger than one. Here, rho is about eighteen. Its eigenvectors for rho and for one over rho sit on the boundary circle. And c moves the whole plane along the geodesic between them, flipping it across that line at each step, like footprints along a path.

N[axis2]: From the two eigenvectors we build a family of target functions, one for each point of the axis. This is the Coxeter axis. Everything so far is computed from B and the chosen order alone.

**3.7 The descent**

V: Three walls in the disk mark the current basis, with a gold target point on the axis. Bars beside each basis vector show its height. Each step reflects one vector in another; a wall jumps and a bar shrinks. After four steps the walls bound the triangle containing the target.

N[desc1]: Now we walk there. Pick a target point on the axis. Its function gives every vector a height. Start from the standard basis, flipping signs so that every height is positive. Then repeat one move: if reflecting one basis vector in another lowers its height, do it. It is Euclid's algorithm, played out in a lattice.

N[desc2]: For our quiver, it takes four steps. Ten copies of vector two come off vector three. Six copies of vector three come off vector one. Then two, and two again. Now no move helps, and every pair of basis vectors has non-positive pairing. The three walls bound the chamber that contains our target.

N[desc3]: Read off U on the new basis. It is triangular, with minus two in every slot above the diagonal: an acyclic quiver with two arrows between each pair of vertices. And the coordinates of e one, e two, e three in this basis are twelve, six, one; one, zero, two; and minus twelve, minus one, minus twenty. Check the receipt. All three conditions hold.

**3.8 The whole algorithm**

V: A short pseudocode box.

N[alg1]: That is the whole algorithm. For each ordering of the vertices: build the companion, compute the Coxeter matrix and its largest eigenvalue, descend toward the axis, and if the final basis is triangular, test the receipt. If some ordering gives a valid receipt, the answer is yes. If none does, the answer is no.

N[alg2]: For this to be a real decision procedure, three things must hold. A yes must always be right; that is soundness, and the receipt gives it to us. Every mutation-acyclic quiver must get a yes; that is completeness, and it is what makes a no trustworthy. And the search must always stop. The next two chapters prove the last two.

---

## Chapter 4: Why it never misses (about 5:00)

**4.1 What must be shown**

N[miss1]: Suppose your quiver really is mutation-acyclic. We need at least one ordering that produces a receipt. The natural candidate is the Speyer-Thomas ordering of its c-vectors; call it a seed order. At a seed order, the companion is Q zero's Euler form in disguise. So we can translate everything back into Q zero's world: the lattice, the reflections, the Coxeter element, and the axis.

N[miss2]: Three things must go right there. The descent must not get stuck. It must stop. And the chamber where it stops must be one of the special golden ones. The third is the heart of the matter.

**4.2 The strip**

V: An infinite strip of dots, one row per vertex of Q zero, with arrows running rightward in a zigzag mesh. Columns are labelled by powers of tau.

N[strip1]: Q zero comes with a rich world of representations, but we need only one corner of it: the transjective component. Picture it as an infinite strip of real roots, with one row for each vertex. Stepping one column to the left applies the Coxeter element; this step is called tau. An arrow in the strip means there is a nonzero map between the corresponding representations.

**4.3 Two numbers per root**

V: Each dot is sent to a point (p, q) in the plane. The strip lands in the first quadrant. Rays from the origin show the ratio u = p/q. Applying tau stretches p and shrinks q.

N[pq1]: The two eigenvectors of c give two linear functions on roots, p and q. On the strip, both are positive. Applying tau multiplies p by rho and divides q by rho. So the ratio u, p over q, gets multiplied by rho squared with every step to the left.

N[pq2]: So plot each root as the point p comma q. The strip lives in the first quadrant, and u tells you which way each point leans.

**4.4 Axis chambers are cutoffs**

V: A vertical cutoff sweeps through the strip. The roots with u below the cutoff light up. An arrow leaving the lit region would flash red.

N[cut1]: Here is the translation. The axis function at parameter u is positive on exactly the strip roots whose u-value is below u, together with all the roots that live off the strip. So walking along the axis is the same as sliding a cutoff through the strip.

N[cut2]: The chamber at that point gives an acyclic quiver exactly when the lit region is closed under arrows: no arrow leaves it. A region like that is called a slice. A slice is a copy of an acyclic quiver, obtained from Q zero by reflecting at sinks and sources.

**4.5 Theorem M**

V: A statement card.

N[thm1]: So everything hinges on one statement, Theorem M. If there is a nonzero map from X to Y in the strip, and X is not Y, then u of X is greater than u of Y. The ratio strictly decreases along every map.

N[thm2]: In the disk, Theorem M is the reason only the axis triangles glow, and the reason all of them do.

**4.6 Proof of Theorem M**

V: The (p, q) plane with its four quadrants labelled: strip in the first, off-strip roots in the second, shifted strip in the third, and the fourth empty and shaded. A violation pair A → B is drawn. A meter for the ratio v rises, with a ceiling labelled Ω.

N[pf1]: The proof is a beautiful argument. Suppose there is a violation: a map from A to B with u of B at least u of A. Measure it by the ratio v, u of B over u of A, which is at least one.

N[pf2]: First, violations cannot be too big. Maps in the strip never point backward, to an earlier column. So v is at most a fixed ceiling, omega, that depends only on Q zero.

N[pf3]: Now the engine. From any violation, we will build a new one at least rho squared times bigger. Repeat, and the violations grow without limit, right through the ceiling. That is a contradiction, so there are no violations.

N[pf4]: Step one. Slide B to the left with tau as far as it can go while a map from A survives. That only increases the ratio, and it makes the pair exceptional: no maps backward, and nothing in higher degrees. If the maps from A to B formed a space of dimension two or more, the pair would generate a Kronecker quiver, whose representations march along a straight line in the p q plane. A short argument shows that line is impossible here. So the map from A to B is unique up to scaling.

N[pf5]: Step two. Complete the map from A to B to a triangle, A to B to Z. On the level of vectors, Z is B minus A. Where can Z live? Not in the second quadrant, because that would make u of B smaller than u of A. So Z lies in the first or the third quadrant. Either way, we get three strip objects where the middle one is the sum of the outer two, so its u-value lies between theirs.

N[pf6]: Step three. The third map of the triangle, shifted once by tau, gives a new map. Its ratio is at least rho squared times the old one. A bigger violation. The meter jumps, again and again, until it breaks the ceiling.

**4.7 The descent cannot get stuck, and it stops in the right place**

V: Two roots with pairing at least two generate an infinite fan of roots, all inside one cone.

N[stuck1]: The other two pieces are older ideas. The descent cannot get stuck. Being stuck means two roots with pairing at least two, where neither reflection lowers the height. Those two roots generate an infinite family of roots squeezed into a cone where every pairing is positive. But a theorem of Dyer and Deodhar says such a family always has simple roots with non-positive pairings. Contradiction.

N[stuck2]: The descent stops, because heights are positive and only finitely many roots lie below any given height. When it stops, the basis is obtuse and generates the whole reflection group, so by Dyer again it is exactly the set of simple roots of the chamber containing the target. That chamber is on the axis, so by Theorem M it is a slice. Triangular. Acyclic.

**4.8 The receipt appears**

V: The walk crosses from chamber to chamber along the axis, one wall at a time. One chamber flashes: its coordinates reproduce the seed's c-vectors.

N[walk1]: Last, the receipt. Walk along the axis, crossing one wall at a time; each period of c has n walls. Somewhere on that walk, shifted by a power of c, is a chamber in which the coordinates of e one through e n are exactly the c-vectors of the seed. That is a valid receipt by construction. This version of the search, the axis walk, is complete once Theorem M holds.

N[walk2]: The faster version in the code looks instead at powers of c applied to the basis vectors, whose signs settle into the sign pattern of an eigenvector. Its completeness also uses a lemma whose proof is so far only sketched.

N[walk3]: Put it together. If the quiver is mutation-acyclic, its seed order produces a receipt. So if no ordering produces one, the answer really is no.

---

## Chapter 5: It always halts, with a yes or a no (about 2:45)

V: A checklist of loops, each getting a finite bound: orderings, candidate quivers, target points, descent steps, chambers on the walk, powers of c. Then the logic diagram for why hitting a limit is harmless, and the final formula.

N[halt1]: Now the last guarantee: the algorithm always stops, with a yes or a no. There is a real worry here. At orderings that are not seed orders, nothing we have said so far stops the descent from running forever. So the notes give a bounded version, in which every loop has a limit you can compute in advance from B.

N[halt2]: There are n factorial orderings, so that loop is finite. The acyclic quiver we are looking for is limited too: by a trace inequality, the sum of its squared arrow counts is at most n plus the trace of c. So there are only finitely many candidates. And instead of one target point on the axis, the bounded version tries two n plus one points, spread out so that at least n plus one of them stay a safe distance from every wall.

N[halt3]: Next, the descent. At a safe target point, every simple root of the target chamber has height at least some explicit positive number. Every root met on the way is a non-negative combination of those simple roots, with height below the starting height. Only finitely many roots fit, so the descent has a step limit. The walk along the axis needs at most n plus one chambers, because each period has n walls. And far out along the powers of c, the signs of the candidate c-vectors stop changing, so only a bounded window of powers needs checking.

N[halt4]: Here is the key point. These limits are proved to be large enough at the seed order, the one place where the proof needs the search to succeed. Anywhere else, hitting a limit and giving up does no harm, because a yes never depends on the limits. So the program never needs to answer unknown. If some ordering produces a receipt, it says yes. If none does, then no receipt exists, and it says no.

N[halt5]: Multiplying the limits gives an explicit bound: n times one plus beta, raised to the power eight n to the fifth, where beta is the largest arrow count. For three vertices with single arrows, that is about ten to the fifteen hundred steps. Astronomical, but finite, and finite is all that decidability needs. The program runs this bounded version in exact arithmetic, with no floating point, and in practice it is quick: our four-vertex quiver takes about a second.

---

## Chapter 6: Status and recap (about 1:30)

V: A status table with colored tags.

| Claim | Status |
| --- | --- |
| A yes is always correct | Proved, using Speyer–Thomas and Nakanishi–Zelevinsky |
| Theorem M | New; full proof written; automated audit found no errors; not yet refereed |
| Strict dominance of rho for quivers with cycles | Used; no reference located yet |
| Lemma behind the fast variant | Sketched |
| Decidability with the explicit bound | Proved, given Theorem M |
| Tests | Agrees with independently known answers on thousands of quivers in ranks 3 to 5 |

N[stat1]: Before wrapping up, an honest status report, because these are fresh research notes. A yes is always correct: that rests only on published theorems of Speyer and Thomas, and of Nakanishi and Zelevinsky. Theorem M is new. A full proof is written, and an independent automated audit found no errors, but it has not been refereed. One spectral fact, that rho strictly dominates the other eigenvalues for quivers with cycles, still needs a reference. The lemma behind the fast variant is sketched. Decidability, with the explicit bound, holds given Theorem M. And on thousands of quivers in ranks three to five, the program agrees with independently known answers every time.

N[recap1]: To recap. The companion matrix of a quiver is an acyclic Euler form in disguise. The Coxeter element points the way, along its axis. Descending toward the axis lands in a slice, because of Theorem M. The slice hands you a receipt that anyone can check, so every yes is right. At the seed order the search always finds that receipt, so every no is right. And every loop has a computable limit, so the search always ends with one or the other.

V: The Fomin–Neville pair returns. Q prime shows YES. Q shows 24 orderings, each with a red cross.

N[recap2]: Back to the twins from the start. The right one is acyclic, so the answer is yes. For the left one, all twenty-four orderings fail to produce a receipt. Its answer is no, and now we know why that no can be trusted.

V: End card: "Is this quiver secretly acyclic? Now you can find out." Source line: "Based on the draft notes 'Deciding mutation-acyclicity of quivers via the Coxeter axis' (November 2026)."

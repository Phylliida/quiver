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

N[road1]: There are four parts. First, what a yes-certificate looks like, and why checking one is easy. Second, how the algorithm finds one, using some beautiful geometry. Third, why it never misses one, which is where the new theorem lives. And fourth, why it always stops. A final part shows how recent work makes it fast.

N[road2]: One note before we start. For three vertices there is already a closed-form answer, due to Beineke, Brüstle and Hille. We will still use a three-vertex example, because in rank three the geometry fits in a single picture. The algorithm works in every rank.

---

## Chapter 2: The receipt (about 2:30)

**2.1 c-vectors**

V: The acyclic quiver with double arrows 1→2, 1→3 and 2→3. A frozen square vertex is attached to each vertex, with an arrow from the frozen copy to the vertex. One mutation plays. Each vertex's arrows to the frozen squares are tallied into a column vector, colored teal or coral by sign.

N[cvec1]: Start with an acyclic quiver, Q zero. Attach a frozen copy of each vertex, with one arrow from the copy to the vertex. Now mutate as usual, but only at the original vertices. The arrows to the frozen copies keep a record of where you have been.

N[cvec2]: For each vertex k, count the arrows between k and each frozen copy, with a sign for direction. That list of numbers is the c-vector of k. A famous theorem says every c-vector is sign-coherent: its entries are all non-negative or all non-positive. For acyclic quivers there is a clean reason: Speyer and Thomas show that each c-vector is the dimension vector of a representation, or minus one, and dimension vectors have no negative entries.

**2.2 Speyer and Thomas**

V: Three condition cards appear one at a time.

N[st1]: Speyer and Thomas went further. They found exactly which lists of vectors are the c-vectors of a seed reachable from Q zero. There are three conditions, and each can be checked with integer arithmetic.

N[st2]: One. Each vector is a real root of Q zero. Concretely, you can reach it from a standard basis vector by a chain of reflections, which we will define in a moment. In our example, six, two, one comes from e three by two reflections.

N[st3]: Two. Any two vectors of the same sign have non-positive pairing. Our two negative vectors pair to minus two.

N[st4]: Three. List the positive vectors first and the negative ones after. Then the product of their reflections, in that order, equals one fixed element, called the Coxeter element. Here, six, two, one first, then minus e one, then minus e two, works.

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

V: The grid is split into three regions: the diagonal (all 1), below the diagonal (all 0), above the diagonal (minus the arrow counts), each labelled with its reason.

N[key1b]: Why is that true? Speyer and Thomas show that the c-vectors are the classes of an exceptional sequence of representations, listed in their order. Three things follow. On the diagonal, each class pairs with itself to give one, because each representation is exceptional. Below the diagonal, every entry is zero, because in an exceptional sequence nothing maps backwards, not even in higher degrees. And above the diagonal, their formula for the exchange matrix says the entry is minus b. That is exactly the companion.

N[key2]: Read that backwards. The companion, which you can write down from B alone, is the Euler form of an acyclic quiver written in an unfamiliar basis. So there must be a change of basis that turns U into an honest acyclic Euler matrix. And in that new basis, the coordinates of your old standard basis vectors are the c-vectors. Finding the basis is the same as finding the receipt.

V: On screen: "find a basis Γ in which U looks acyclic ⇒ receipt = Γ-coordinates of e₁, …, eₙ".

**3.3 The allowed moves**

V: The symmetric matrix U + Uᵀ. A root v and the reflection formula. One basis vector is replaced by its reflection in another.

N[move1]: Which changes of basis are allowed? Reflections. Add U to its transpose to get a symmetric pairing. For any vector v whose pairing with itself is two, reflecting in v sends x to x minus the pairing of v and x, times v. Reflections keep the integer lattice, because every pairing is an integer, and they keep the pairing, because v pairs with itself to two. Our basic move replaces one basis vector by its reflection in another. For example, gamma two and gamma three pair to ten, so reflecting gamma three in gamma two subtracts ten copies of gamma two.

N[move2]: There is one more character. Multiply the reflections in the standard basis vectors, in order. The product is the Coxeter matrix, c equals minus U inverse times U transpose. Why that formula? Apply the reflections starting from the last one. Each changes only its own coordinate, and at that moment the later coordinates are already final while the earlier ones are untouched. Writing that down gives U times the output equals minus U transpose times the input. Single reflections preserve only the symmetric pairing, but c also preserves U itself, the part that remembers which way the arrows point: c transpose times U times c equals U, a two-line check.

**3.4 The picture in rank three**

V: The cone of vectors with negative self-pairing, seen end-on, becomes a disk. The disk fills with geodesic walls: an ideal-triangle tessellation of the hyperbolic plane.

N[disk1]: In rank three, all of this fits in one picture. The vectors with negative self-pairing form a cone. Look straight down the cone and it becomes a disk, the hyperbolic plane. Each root is a wall, drawn as a geodesic. The walls cut the plane into chambers. For our example every chamber is a triangle with all three corners at infinity.

N[disk2]: Each chamber has three walls, and their roots form a basis, a candidate for our new basis. So which chamber should we pick?

**3.5 The tempting idea**

V: Every chamber is tested in turn. Passing chambers glow gold and failing ones dim.

N[tempt1]: Here is a tempting thought. Reflections preserve the pairing, so every chamber should be as good as every other. Let us test it. For each triangle, compute U on its three roots, and ask whether it is an acyclic Euler matrix. In this patch there are about fifteen hundred triangles. Make a guess: how many pass? [PAUSE 3]

N[tempt2]: Nineteen. And they line up along a single curve. Reflections preserve the symmetric pairing, but not the direction of the arrows. Only the Coxeter element preserves that.

**3.6 The Coxeter axis**

V: The eigen-equations c y± = ρ^{±1} y± appear. The one-line argument that y± has self-pairing zero is written out, and two gold points land on the boundary circle. The geodesic between them is drawn. The Coxeter element acts as a glide reflection: it slides the tessellation along the axis and flips it across, carrying each gold chamber three steps along the chain. Then a white target point moves along the axis with a live readout of s, and the height function φ_s is defined, with a perpendicular from the target to one wall showing what a height measures.

N[axis1]: That curve has a name: the Coxeter axis. Let us build it from scratch. Because c preserves U, every eigenvalue comes paired with its reciprocal. For a wild quiver, the largest one is real: rho, bigger than one, paired with one over rho. Here rho is nine plus four root five, about eighteen. Call the eigenvectors y plus, for rho, and y minus, for one over rho.

N[axis1b]: Where do these two vectors sit in the picture? c preserves the pairing, so y plus pairs with itself exactly as much as c of y plus does. But c of y plus is rho times y plus, which pairs with itself rho squared times as much. A number equal to rho squared times itself must be zero. So y plus has self-pairing zero, which puts it on the edge of the cone: the boundary circle. The same argument works for y minus. Those are the two gold points.

N[axis1c]: Join them by a geodesic. c only stretches y plus and y minus, so as points of the picture it leaves both ends fixed, and it must carry the line between them onto itself. In fact c slides the whole plane along this line, by the same distance every time, and flips it across the line, like footprints along a path. A motion of the hyperbolic plane that slides has exactly one line it slides along, called its axis. This one is the axis of c: the Coxeter axis.

N[axis2]: Next, a coordinate along the axis. Every point on it is a positive mix of the two ends: one over s times y plus, plus s times y minus, suitably scaled, for some positive number s. Small s is near the rho end, large s is near the other end, and the logarithm of s is exactly distance along the line. Applying c moves the point at s to the point at s over rho, one step along.

N[axis2b]: Each point of the axis gives every vector a height: pair the vector with that point. In formulas, the height function is phi s, equal to s times lambda plus, plus one over s times lambda minus. Lambda plus and lambda minus are row eigenvectors of c, for rho and for one over rho, so they come straight from B and the chosen order. For a root, the height has a picture: it is a fixed constant times the hyperbolic sine of the distance from the point to the root's wall. Zero on the wall, and larger the farther away the wall is. The point at s is our target.

**3.7 The descent**

V: Three walls in the disk mark the current basis γ₁, γ₂, γ₃, with the white target point at s = 1.37 on the axis. Dashed geodesics run from the target perpendicular to each of the three walls. Bars beside each basis vector show its height φ_s(γᵢ), labelled as K·sinh(distance). Each step reflects one vector in another; a wall jumps, its dashed line shortens, and its bar shrinks. After four steps the walls bound the triangle containing the target.

N[desc1]: Now we walk there. Fix s; here s is one point three seven, the white dot. We keep a basis of three vectors, gamma one, gamma two and gamma three, starting from the standard basis, with signs flipped so that every height is positive. Each bar shows the height of one of them, phi s of gamma i. So a bar tells you how far that vector's wall is from the target, and the dashed lines are those distances. Then repeat one move: if reflecting one basis vector in another lowers its height, do it. Each move subtracts a multiple of one vector from another, like a step of Euclid's algorithm.

N[desc2]: For our quiver, it takes four steps. Watch the bars: each move shortens exactly one of them, and that wall jumps closer to the target. Ten copies of vector two come off vector three. Six copies of vector three come off vector one. Then two, and two again. Now no move helps, and every pair of basis vectors has non-positive pairing. The three walls bound the chamber that contains our target.

N[desc3]: Read off U on the new basis. It is triangular, with minus two in every slot above the diagonal: an acyclic quiver with two arrows between each pair of vertices. And the coordinates of e one, e two, e three in this basis are twelve, six, one; one, zero, two; and minus twelve, minus one, minus twenty. Check the receipt. All three conditions hold.

**3.7b Why the receipt always passes (soundness)**

V: The three receipt rows for the example, the companion U, and the three conditions checked one by one with the reason beside each.

N[snd1]: Why does a receipt found this way always pass? This is the soundness theorem, and the proof is short. Call the rows of the receipt r one through r n: the coordinates, in the new basis, of c to the m applied to e one through e n. We check the three Speyer-Thomas conditions in turn.

N[snd2]: Condition one. The new basis came from the standard one by reflections, so each e k is a reflection of one of the new basis vectors, up to sign. Applying c, itself a product of reflections, keeps it a root. And in the new coordinates the new basis vectors are the simple roots, so each row is a real root of the acyclic quiver. For instance, twelve, six, one reduces to e three in three reflections.

N[snd3]: Condition two. c preserves the pairing, so the pairing of two rows equals the pairing of e a and e b, which is just the companion entry U a b. The sign test only accepts sign patterns where U a b is at most zero for every same-sign pair. In our example, the two positive rows pair to minus fifty eight.

N[snd4]: Condition three. Because c to the m commutes with c, the product of the reflections in the rows is c written in the new coordinates, and that is exactly the Coxeter element of the acyclic quiver. To put the positive rows first, we only ever move a negative row past a later positive one, and the sign test demands U a b equals zero there. So those two reflections commute, and the product does not change.

N[snd5]: All three hold, so by Speyer and Thomas some seed has exactly these c-vectors. Its exchange matrix, from the Nakanishi-Zelevinsky formula, has entries U b a minus U a b, which are exactly the entries of B. So B is in the mutation class of the acyclic quiver. Nothing about the search was used: only integer arithmetic and two published theorems.

**3.8 The whole algorithm**

V: A pseudocode box, revealed line by line as the narration names each symbol, with a muted comment on each line saying what the symbol is.

N[alg1]: That is the whole algorithm, with every symbol named. For each ordering sigma of the vertices, build the companion U and the Coxeter matrix c. Compute rho, the largest eigenvalue of c, and the row eigenvectors lambda plus and lambda minus, for rho and for one over rho. Then try n plus one fixed values of s. Each one picks a target point on the axis, with height function phi s, and we descend from the standard basis toward it. If U on the final basis, gamma, is triangular, test the receipt. If some ordering gives a valid receipt, the answer is yes. If none does, the answer is no. Why n plus one values of s? At most n of them can land exactly on a wall, so at least one target is safely inside a chamber.

N[alg1b]: One special case. If every eigenvalue of c lies on the unit circle, the acyclic quiver would be of Dynkin or affine type. Then the mutation class is finite, with every arrow count at most two, by a theorem of Felikson, Shapiro and Tumarkin, so a direct search through it decides the question.

N[alg2]: For this to be a real decision procedure, three things must hold. A yes must always be right; that is soundness, and the receipt gives it to us. Every mutation-acyclic quiver must get a yes; that is completeness, and it is what makes a no trustworthy. And the search must always stop. The next two chapters prove the last two.

---

## Chapter 4: Why it never misses (about 5:00)

**4.1 What must be shown**

N[miss1]: Suppose your quiver really is mutation-acyclic. We need at least one ordering that produces a receipt. The natural candidate is the Speyer-Thomas ordering of its c-vectors; call it a seed order. At a seed order, the companion is Q zero's Euler form in disguise. So we can translate everything back into Q zero's world: the lattice, the reflections, the Coxeter element, and the axis.

N[miss1b]: Concretely, send each standard basis vector e a to the c-vector w a; in our example, e one goes to twelve, six, one. Because U is the Euler form on the c-vectors, this map turns U into Q zero's Euler matrix, reflections into reflections, and our c into Q zero's Coxeter transformation; both have characteristic polynomial x cubed minus 17 x squared minus 17 x plus 1. The eigenvectors computed from B go to Q zero's eigenvectors, so our axis becomes Q zero's own axis, with the parameter rescaled.

N[miss2]: Three things must go right there. The descent must not get stuck. It must stop. And the chamber where it stops must be one of the special golden ones. The third is the heart of the matter.

**4.2 The strip**

V: An infinite strip of dots, one row per vertex of Q zero, with arrows running rightward in a zigzag mesh. Columns are labelled by powers of tau.

N[strip1]: Now a picture of Q zero's world. Start from the projective vectors P one to P n, the columns of U zero inverse transpose, one per vertex. Apply every power of the Coxeter element to them, and lay the results out in an infinite strip, one row per vertex. Stepping one column to the left applies c; this step is called tau. For each arrow from i to j in Q zero, the strip has an arrow from P j to P i and one from P i to tau inverse P j, and all their translates, in a zigzag mesh. In representation theory this is the transjective component, but we will only need the vectors and the arrows.

**4.3 Two numbers per root**

V: Each dot is sent to a point (p, q) in the plane. The strip lands in the first quadrant. Rays from the origin show the ratio u = p/q. Applying tau stretches p and shrinks q.

N[pq1]: The two eigenvectors of c give two linear functions on roots, p and q. Applying tau multiplies p by rho and divides q by rho, because tau acts on vectors by c. At the projective P i, p and q are positive multiples of the entries of the two eigenvectors, which are positive. So p and q are positive on the whole strip, and the ratio u, p over q, gets multiplied by rho squared with every step to the left.

N[pq2]: So plot each root as the point p comma q. The strip lives in the first quadrant, and u tells you which way each point leans.

**4.4 Axis chambers are cutoffs**

V: A vertical cutoff sweeps through the strip. The roots with u below the cutoff light up. An arrow leaving the lit region would flash red.

N[cut1]: Here is the translation. The axis function at parameter u is positive on exactly the strip roots whose u-value is below u. So walking along the axis is the same as sliding a cutoff through the strip.

N[cut1b]: Here is why. On a strip root X, the axis function at u equals q of X times u minus u of X. Since q is positive on the strip, that is positive exactly when u of X is below u.

N[cut2q]: So when does the chamber at a point of the axis give an acyclic quiver? Look at the arrows that cross the cutoff, and make a guess. [PAUSE 3]

N[cut2]: The answer: the lit region should be closed under arrows, so that no arrow leaves it. A region like that is called a slice. A slice is a copy of an acyclic quiver, obtained from Q zero by reflecting at sinks and sources.

N[cut2b]: Why a copy of an acyclic quiver? The first lit root in each row forms a section of the strip. Starting from the projectives, you can reach any section by moving one sink or source at a time. Each move reflects the quiver at that vertex, so it stays acyclic. In the lattice, each move also reflects one wall of a matching chamber, whose walls are the dual basis to the section's vectors. So every slice comes with a chamber whose Euler matrix is triangular, which is exactly what the descent checks.

**4.5 Theorem M**

V: A statement card.

N[thm1]: So everything hinges on one statement, Theorem M: the ratio u strictly decreases along every arrow of the strip. Every arrow is a translate of an arrow from P j to P i, or from P i to tau inverse P j, for an arrow from i to j in Q zero. Their u-ratios are r i over r j, and r j over rho squared r i, where r is the ratio of the two eigenvectors, y minus over y plus. So Theorem M says: for every arrow from i to j, r i is less than r j, which is less than rho squared times r i. The notes also prove a stronger version, for all maps, using the derived category; that proof is in the appendix. Here is a new proof that uses nothing but the two eigenvectors.

N[thm2]: In the disk, Theorem M is the reason only the axis triangles glow, and the reason all of them do.

**4.5c Steps**

V: The example Q zero with each arrow labelled by its step. Then a square: a path of three heavy arrows and one single arrow alongside, with steps 0.66, 0.67, 0.66 and 1.99.

N[fl1]: Measure each arrow by its step: the logarithm, base rho, of r j over r i. Theorem M says every step lies strictly between zero and two. For a tree, every step is exactly one. In our example, the two arrows of the path from 1 to 3 have step two thirds, and the direct arrow has step four thirds. Steps around a cycle must add up, so a cycle forces a compromise.

N[fl2]: And the ceiling of two is sharp. Take a path of three heavy arrows, thirty each, with a single arrow running alongside. The heavy arrows shrink to steps of about two thirds, and the single arrow sits at 1.99, pressed against the ceiling. So the proof has to be exact, with no room to spare.

**4.5d Flows**

V: The example quiver with two flows on every arrow, 72.4 and 27.6, and the total 100 through each vertex.

N[fl3]: Here is the idea: turn the two eigenvectors into a flow. Call them a, for rho, and c, for one over rho. Along each arrow from k to l, send a forward flow, rho times b times c k times a l, and a backward flow, b times a k times c l. The total flowing out of vertex k is c k times rho plus one times a k, by the eigenvector equation for a, and the total flowing in is the same, by the equation for c. So flow is conserved at every vertex. In our example, exactly one hundred units pass through each vertex.

N[fl4]: The two flows on an arrow know its step: backward over forward is rho to the power step minus one. A step of one means the flows balance. A step of two means the backward flow is rho times the forward flow, and a step of zero, the reverse. So Theorem M says: on no arrow does one flow beat the other by a factor of rho.

N[fl4q]: Before the proof, a quick check. In our example, the direct arrow has step four thirds. Which of its two flows is bigger, and by how much? [PAUSE 3]

N[fl4a]: The backward flow, by rho to the one third, about 2.6: seventy two against twenty eight. The two short arrows lean the other way, so the surplus flows around the cycle.

**4.5e The proof**

V: Vertex i on the left, vertex j on the right, the extreme arrow between them, other edges fanning out. The inequalities build up on the right.

N[fl5]: Now the proof. Let D be the largest deviation of a step from one, over all arrows, and suppose D is positive. Take an arrow from i to j where it is reached, and say its backward flow is the bigger one, rho to the D times the forward flow.

N[fl6]: Look at vertex i. Along our arrow, the big backward flow arrives and the small forward flow leaves. Conservation says the surplus must leave through the other edges at i. But none of those edges is more lopsided than ours, so to export a surplus they must also bring a matching amount in. Doing the arithmetic, the total flow through i is at least root rho, times b, times w i w j, times rho to the D over two plus rho to the minus D over two, where w is the square root of a times c. The same holds at j.

N[fl7]: But the total through a vertex is exactly rho plus one, times w squared. Multiply the two bounds, and everything about the rest of the quiver cancels. With L equal to half the log of rho, so that rho plus one is two root rho cosh L, what remains is: cosh L is at least b times cosh of L D. And b, the number of arrows, is at least one. So D is at most one.

N[fl7q]: Where exactly did we use that arrows come in whole numbers? [PAUSE 3]

N[fl7a]: Only in that last step: b is at least one. That is not a technicality. Allow fractional arrow counts below one, and the inequality really does fail, while with counts of at least one it held in every one of twelve thousand random tests.

N[fl8]: Finally, D cannot equal one. Equality would force equality everywhere: every edge at i and j would be just as lopsided, with a single arrow and equal w at both ends, and so would their neighbours, all the way through the quiver. Counting the flow at a vertex then shows that every vertex has exactly two neighbours. So the quiver is a single cycle of single arrows. That quiver is affine, not wild, so it has no rho bigger than one. This proves Theorem M.

**4.5f The axis point is in the slice's chamber**

V: The strip with a cutoff and its section circled. Three rows, one per simple root of the slice quiver: each shows a straight line over its interval, non-negative at both ends, and the cutoff u inside every interval.

N[sl1]: One more step finishes the job. Fix a point u on the axis, away from the walls, and light up the strip roots with u-value below u. By Theorem M, no arrow leaves the lit region, so it is a slice, with an acyclic quiver Q sigma and its chamber of simple roots.

N[sl2]: Is the axis point inside that chamber? Each simple root of Q sigma is a combination of section vectors, so the axis function on it is a straight-line function of u. At the left end of its interval it is a sum over the out-arrows of that vertex, and at the right end a sum over the in-arrows, and every term is positive by Theorem M. A straight line that is non-negative at both ends, and not zero, is positive in between. And our u lies inside every interval. So the axis point is in the slice's chamber, and that chamber's Euler matrix is triangular.

N[sl3]: The same picture shows that every point of the axis off the walls is a generic target, and that the two eigenvector functions p and q never vanish on a real root. Both facts used to need deeper representation theory.

**4.7 The descent cannot get stuck, and it stops in the right place**

V: Two roots with pairing at least two generate an infinite fan of roots, all inside one cone.

N[stuck1]: The other two pieces are older ideas. First, the descent cannot get stuck. Stuck would mean two basis vectors with positive pairing alpha, and heights h and h prime, where neither move lowers a height. Working it out, that forces alpha h prime to be at least 2h, and alpha h at least 2 h prime, so alpha is at least two.

N[stuck1b]: If alpha is two, gamma minus gamma prime has self-pairing zero, and reflecting back and forth produces the roots gamma plus 2k times that vector, all with the same height. Infinitely many roots of one height cannot fit in one chamber's positive cone. If alpha is three or more, the two reflections generate an infinite family of roots squeezed into a cone where every pairing is positive. But a theorem of Dyer and Deodhar says such a family always has simple roots with non-positive pairings. Contradiction either way.

N[stuck2]: The descent stops, because every positive root is a non-negative integer combination of the simple roots, each of positive height, so only finitely many roots lie below any given height. When it stops, the basis is obtuse and generates the whole reflection group, so by Dyer again it is exactly the set of simple roots of the chamber containing the target. That chamber is on the axis, so by Theorem M it is a slice. Triangular. Acyclic.

**4.8 The receipt appears**

V: The walk crosses from chamber to chamber along the axis, one wall at a time. One chamber flashes: its coordinates reproduce the seed's c-vectors.

N[walk1]: Last, the receipt. Walk along the axis, crossing one wall at a time; each period of c has n walls, one for each row of the strip, because tau multiplies u by exactly rho squared. Somewhere on that walk, shifted by a power of c, is a chamber in which the coordinates of e one through e n are exactly the c-vectors of the seed. That is a valid receipt by construction. This version of the search, the axis walk, is complete once Theorem M holds.

N[walk1b]: Why must that chamber appear? Theorem M also shows that the class of Q zero contains an acyclic quiver, Q one, reached by reflections at sinks and sources, whose own simple roots form a chamber on the axis. Measure c-vectors relative to Q one. In that chamber, the coordinates of e a are, up to a global sign, the c-vectors of our seed. The walk crosses one wall at a time, n per period of c, and one period represents every chamber on the axis up to powers of c. So it meets that chamber, or a power of c applied to it, which shows up as the power c to the m in the receipt.

N[walk2]: The faster version in the code looks instead at powers of c applied to the basis vectors, whose signs settle into the sign pattern of an eigenvector. Its completeness used to rest on a sketched lemma; that lemma is now proved, using a theorem of Fu and Keller.

N[walk3]: Put it together. If the quiver is mutation-acyclic, its seed order produces a receipt. So if no ordering produces one, the answer really is no.

---

## Chapter 5: It always halts, with a yes or a no (about 2:45)

V: A checklist of loops, each getting a finite bound: orderings, candidate quivers, target points, descent steps, chambers on the walk, powers of c. Then the logic diagram for why hitting a limit is harmless, and the final formula.

N[halt1]: Now the last guarantee: the algorithm always stops, with a yes or a no. There is a real worry here. At orderings that are not seed orders, nothing we have said so far stops the descent from running forever. So the notes give a bounded version, in which every loop has a limit you can compute in advance from B.

N[halt2]: There are n factorial orderings, so that loop is finite. The acyclic quiver we are looking for is limited too: by a trace inequality, the sum of its squared arrow counts is at most n plus the trace of c. Here is why: write the Euler matrix as the identity minus N. Its inverse is the sum of the powers of N, which has no negative entries and at least b i j above the diagonal, and multiplying out gives the bound. Since the trace of c is computed from B, there are only finitely many candidates. And instead of one target point on the axis, the bounded version tries two n plus one points, spread out so that at least n plus one of them stay a safe distance from every wall, at least delta away on a logarithmic scale.

N[halt3]: Next, the descent. At a safe target point, every simple root of the target chamber has height at least some explicit positive number. That number comes from a Liouville-type inequality: a nonzero algebraic integer whose conjugates are all bounded cannot be too close to zero, because its product with all its conjugates is a nonzero integer. Every root met on the way is a non-negative combination of those simple roots, with height below the starting height. Only finitely many roots fit, so the descent has a step limit. The walk along the axis needs at most n plus one chambers, because each period has n walls. And far out along the powers of c, the signs of the candidate c-vectors stop changing, so only a bounded window of powers needs checking.

N[halt4q]: Here is the key point. These limits are proved to be large enough only at the seed order. So why is it safe to give up whenever a limit is hit somewhere else? [PAUSE 3]

N[halt4]: Because a yes never depends on the limits: a receipt is checked exactly, however it was found. And at the seed order, the one place where the proof needs the search to succeed, the limits are big enough. So the program never needs to answer unknown. If some ordering produces a receipt, it says yes. If none does, then no receipt exists, and it says no.

N[halt5]: Multiplying the limits gives an explicit bound: n times one plus beta, raised to the power eight n to the fifth, where beta is the largest arrow count. For three vertices with single arrows, that is about ten to the fifteen hundred steps. Astronomical, but finite, and finite is all that decidability needs. The program runs this bounded version in exact arithmetic, with no floating point, and in practice it is quick: our four-vertex quiver takes about a second.

---

## Chapter 6: Making it fast (about 6 minutes)

V: Two bottleneck cards (n! orderings; descent steps proportional to the arrow counts), then the meaning of "polynomial".

N[fast1]: Decidable is not the same as fast. Two things make the algorithm slow. It tries every ordering of the vertices, and there are n factorial of them. And the descent itself can take a number of steps proportional to the arrow counts, rather than to their number of digits. Polynomial time here means polynomial in n and in the number of digits of the largest arrow count. Recent work removes the first problem completely, and the second assuming one conjecture.

V: The five-vertex quiver (a triangle with arrows 1, 2, 2 and a tail of two vertices). The vertices are placed on a circle in a candidate order; the triangle is traced along its arrows and wraps once. Then the count of classes, twelve.

N[fast2]: First, the orderings. Theorem P: close up a seed order into a circle, and you get exactly the totally proper cyclic ordering of Fomin and Neville. In such an ordering, every chordless cycle of the quiver winds around exactly once if it is oriented, and zero times if it is not. So only orderings with those winding numbers can matter. If there are none, Neville's theorem already says no. The proof matches the companion matrix with the matrix in Neville's proof of total properness.

N[fast3]: For example, in this quiver the only chordless cycle is the triangle. Place the vertices around a circle in a candidate order, follow the triangle along its arrows, and count how many times it wraps around. Here, once. Orders related by swapping neighbours that are not joined give the same companion, so what really matters is the orientation each order induces on the edges. Here there are twelve such classes. And one of them can be found in polynomial time, by solving a small system of equations over the rationals and a shortest-path problem.

V: The underlying graph oriented by one class, with a sign badge at each vertex from the Perron vector. The edges between opposite signs flash and reverse; the new signs are all positive.

N[fast4]: Twelve classes is still too many in general: a triangle with a tail of length t has three times two to the t of them. Here is the second new result. From the dominant eigenvector at any one class, solve one linear system with the companion to get a vector z, the Perron vector. Flipping a source into a sink multiplies its entry of z by minus rho, and leaves the other entries alone.

N[fast5]: The Selection theorem says that if the quiver is mutation-acyclic, exactly one class passes the sign test, and it is the unique class whose Perron vector has all its entries of one sign. So read the signs at any class, and reverse every edge between vertices of opposite sign. That lands on the passing class in one step. In our example, starting from this class, four edges flip, and the new Perron vector is all positive.

N[fast6]: Why is it true? Up to one common factor, the entries of z are the values of p on the dual basis of the c-vectors. By a theorem of Fu and Keller, that dual basis is minus the classes of the pieces of a cluster-tilting object. Measured far enough along the strip, every piece is regular or shifted, where p is negative, so all the entries share one sign. This needs no Theorem M, so whenever the rule fails, that is a new, independent certificate for no.

V: The triangle with arrow counts k + 2, 2 and k. A step counter for the plain descent runs to k/2; one basis vector slides by the same vector each step. ACCEL jumps there in one move.

N[fast7]: Selection costs only a polynomial amount of work: a characteristic polynomial, its largest root to enough precision, and a handful of signs. That leaves the descent at the one selected class. And the descent really can be slow. For the triangle with arrow counts k plus two, two, and k, every descent takes at least k over two steps. That matches the mutation distance, but it is linear in k, so it is exponential in the number of digits.

N[fast8]: Watch where the time goes. One basis vector slides along by the same isotropic vector, one step at a time, like subtracting when you could divide. ACCEL, an accelerated descent, spots these stretches. A move that at least halves the heights is called thick, and there can only be logarithmically many of those. The rest come in thin runs, which are short unless the vectors sit inside an affine piece, such as a pair with pairing minus two, where the motion is periodic. There ACCEL jumps to the end in closed form, like a Euclidean division. On the triangle it needs one or two macro-steps for every k up to four hundred thousand.

N[fast9]: In rank three this is a theorem: ACCEL reaches the end in at most 6 X squared plus 20 X plus 5 macro-steps, where X is the logarithm of the ratio between the largest starting height and the smallest simple-root height, and X is polynomial in the number of digits. In higher rank, a recursive version reduces everything to one statement about the numbers game of Mozes and Eriksson.

V: A numbers game on three nodes with pairing minus three: two firings and it stops. Then an affine pair: about a thousand firings from height one million, collapsed into one jump. The conjecture card and the evidence.

N[fast10]: Conjecture UG. Take r roots whose pairings form a symmetric generalized Cartan matrix, a height function, and a vector y. A firing reflects y in one root, when that lowers its height but keeps it positive. Played naively, the game can take exponentially many firings. The conjecture says that if you may jump through each affine piece in closed form, a number of steps polynomial in r, times the number of digits, always suffices. It is proved for two roots, which is what makes rank three polynomial. In six thousand random games it never needed more than about six times the number of digits, and in twenty five thousand descents ACCEL never needed more than 124 macro-steps, where the plain descent needed up to twelve thousand moves. These reduction results have not yet been independently checked.

V: Four reasons with ticks, then the final statement in a box.

N[fast11]: Why is the fast version still correct? Four reasons. Every macro-step of ACCEL is a composition of ordinary moves, so a yes still comes with a receipt that is checked exactly. An obtuse basis is still the set of simple roots of the chamber containing the target, so ACCEL ends exactly where the plain descent ends, in a slice chamber, by Theorem M. If the quiver is mutation-acyclic, the selected class passes its sign test, and its receipt appears at the end of the descent, so a no from the selected class alone is trustworthy. And the conjecture only bounds the running time: ACCEL never takes more macro-steps than the plain descent takes moves, so the proven step limits still apply, and every no would stay correct even if the conjecture failed.

N[fast12]: The numbers stay small too: every vector met has coordinates with polynomially many digits, and so does the receipt, computed with repeated squaring. Putting it together: assuming Conjecture UG, and Theorem M for correctness, mutation-acyclicity can be decided in time polynomial in n and in the number of digits of the arrow counts. In practice, a triangle with a tail on eighteen vertices, with about a hundred thousand classes, is decided in two and a half seconds.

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

N[stat1]: Before wrapping up, an honest status report, because these are fresh research notes. A yes is always correct: that rests only on published theorems of Speyer and Thomas, and of Nakanishi and Zelevinsky. Theorem M is new, and it now has two proofs: the derived-category proof in the notes, in which an independent automated audit found no errors, and the elementary flow proof, which is newer still. Neither has been refereed. The spectral fact that rho strictly dominates the other eigenvalues is traced to the literature, though one source has not been checked. The lemma behind the fast variant is now proved. Decidability holds given Theorem M. Theorem P and the Selection theorem are proved, the second without Theorem M. Polynomial time is proved in rank three, and for general n it rests on Conjecture UG. And on tens of thousands of quivers in ranks three to ten, the program agrees with independent checks every time.

N[stat2]: And the outside ingredients we took on trust. For the main line: Speyer and Thomas's description of c-vectors, the Nakanishi-Zelevinsky formula, the spectral facts about Coxeter transformations, Dyer and Deodhar, a theorem of Baumeister, Dyer, Stump and Wegener on factorizations of Coxeter elements, and Felikson, Shapiro and Tumarkin. The fast version adds Fu and Keller's cluster categories, and Neville's and Fomin and Neville's work on cyclic orderings. The appendix proof uses the derived category, Serre duality, Kac's theorem and de la Peña and Takane, but the main line no longer needs them.

N[recap1]: To recap. The companion matrix of a quiver is an acyclic Euler form in disguise. The Coxeter element points the way, along its axis. Descending toward the axis lands in a slice, because of Theorem M. The slice hands you a receipt that anyone can check, so every yes is right. At the seed order the search always finds that receipt, so every no is right. Every loop has a computable limit, so the search always ends with one or the other. And with Theorem P, the Perron rule and an accelerated descent, it even runs in polynomial time, assuming Conjecture UG.

V: The Fomin–Neville pair returns. Q prime shows YES. Q shows 24 orderings, each with a red cross.

N[recap2]: Back to the twins from the start. The right one is acyclic, so the answer is yes. For the left one, all twenty-four orderings fail to produce a receipt. Its answer is no, and now we know why that no can be trusted.

V: End card: "Is this quiver secretly acyclic? Now you can find out." Source line: "Based on the draft notes 'Deciding mutation-acyclicity of quivers via the Coxeter axis' (November 2026)."

---

## Appendix: Theorem M for all maps (derived category)

V: An appendix card: "A · Appendix — Theorem M for every map, via the derived category".

N[app1]: Appendix. The notes also prove Theorem M in a stronger form: u decreases along every nonzero map in the strip, not just along arrows. That proof uses the derived category of Q zero's representations. Here it is, for the curious.

**A.1 The toolkit**

V: Four cards: objects and shifts, triangles, Serre duality and directedness, and the four quadrants of the (p, q) plane.

N[tool1]: The proof lives in the derived category of Q zero's representations, so here is the toolkit, in plain terms. Objects are representations, possibly shifted by a degree; X shifted by one is written X bracket one. Maps between objects are what the arrows in the strip record. And every nonzero map from X to Y fits into a triangle, X to Y to Z to X shifted, where on the level of vectors, Z equals Y minus X. For example, a map from P three to P two in our strip has a cone with vector zero, one, one.

N[tool2]: Two more facts. First, Serre duality: a map from X to Y shifted by one corresponds to a map from Y to tau X. Second, the strip is directed: maps only go forward, never around a cycle, and between strip objects there are maps only in degrees zero and one.

N[tool3]: Finally, the signs of p and q. On the strip, both are positive. On the regular representations off the strip, p is negative and q positive. Here is why: regular representations stay representations under every power of tau, so their vectors stay non-negative, and comparing with the growth along the two eigenvectors forces p at most zero and q at least zero. De la Peña and Takane proved the inequalities are strict. On the shifted strip, both are negative. That cone from before, zero one one, has p negative and q positive: it is a regular representation. Anything that receives a nonzero map from a strip object lies in one of these three places, so nothing reachable ever lands where p is positive and q is negative. That empty quadrant drives the whole proof.

**A.2 Proof of Theorem M for all maps**

V: The (p, q) plane with its four quadrants labelled: strip in the first, off-strip roots in the second, shifted strip in the third, and the fourth empty and shaded. A violation pair A → B is drawn. A meter for the ratio v rises, with a ceiling labelled Ω.

N[pf1]: The proof is a beautiful argument. Suppose there is a violation: a map from A to B with u of B at least u of A. Measure it by the ratio v, u of B over u of A, which is at least one.

N[pf2]: First, violations cannot be too big. Write A as tau to the minus s of P i, and B as tau to the minus t of P j. A map from A to B is a map from P i to tau to the s minus t of P j. If s were bigger than t, that target would be a shifted module, which receives no maps from a projective. So t is at least s: maps never point to an earlier column. Then v is rho to the minus two times t minus s, times u of P j over u of P i, which is at most a fixed ceiling, omega.

N[pf3]: Now the engine. From any violation, we will build a new one at least rho squared times bigger. Repeat, and the violations grow without limit, right through the ceiling. That is a contradiction, so there are no violations.

N[pf4]: Step one. Let k be the largest number such that a map from A to tau to the k of B survives; it exists because maps never point backward. Replace B by B prime, tau to the k of B. Its u-value is rho to the 2k times bigger, so the ratio only grows. Now there are no maps back from B prime to A, because the strip is directed. There is no map from B prime to A shifted, because by Serre duality that would be a map from A to tau B prime, contradicting the choice of k. And there is no map from A to B prime shifted, because by Serre duality it would close a cycle, A to B prime to tau A to A. So the pair is exceptional, with maps only in degree zero.

N[pf4b]: Could the maps from A to B prime form a space of dimension m, at least two? Then A and B prime generate a copy of the derived category of the m-Kronecker quiver. Its preprojective representations give infinitely many objects E j, all receiving maps from A, whose vectors follow the recursion: E j plus one equals m times E j, minus E j minus one. In the p q plane they lie on rays through the line B prime minus t times A. When u of B prime is at least u of A, that line misses the second quadrant and crosses the empty one, so every E j is in the strip or in the shifted strip. Infinitely many in the strip would keep u above u of B prime, yet they march to the right, where u goes to zero. Infinitely many in the shifted strip would, by Serre duality, march left, where u goes to infinity. Both are impossible, so m equals one.

N[pf5q]: Step two. Complete the single map from A to B prime to a triangle, A to B prime to Z. Its vector is B prime minus A. Where in the p q plane can Z live? [PAUSE 3]

N[pf5]: Z is exceptional, and B prime maps to it nontrivially, so by the toolkit Z lies on the strip, among the regular representations, or on the shifted strip. Regular would put B prime minus A in the second quadrant: p dropped and q grew, so u of B prime would be less than u of A. Not allowed. So either Z is in the strip, or Z is D shifted with D in the strip, and rotating the triangle gives D to A to B prime. Either way we get three strip objects in a triangle. The middle vector is the sum of the outer two, so its u-value lies between theirs, and the ratio between the outer two is at least v.

N[pf6]: Step three. Call the three objects Z one, Z two, Z three. The map from Z three to Z one shifted is nonzero, because the middle object is indecomposable. By Serre duality that is a nonzero map from Z one to tau Z three, which is the same as a map from tau inverse Z one to Z three. That is a new violation, and since tau inverse divides u by rho squared, its ratio is at least rho squared times v. The meter jumps, again and again, until it breaks the ceiling. So there are no violations, and Theorem M holds.



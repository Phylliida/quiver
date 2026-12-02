# A counterexample to eventual sign coherence

A mutable vertex is *sign-coherent* when its column of frozen entries is nonzero and all its nonzero entries have the same sign. In the quiver formulation of Gekhtman and Nakanishi’s asymptotic sign coherence conjecture, start with a connected quiver with at least one frozen vertex. Suppose an infinite mutation sequence visits every mutable vertex infinitely often, never mutates the same vertex twice in a row, and increases the mutation distance from the starting quiver at every step. The conjecture predicts that after some finite step, every mutable vertex is sign-coherent at every later step. See [Gekhtman and Nakanishi, Conjecture 2.3](https://arxiv.org/abs/1904.00971) and [Amanda Burcroff and Scott Neville, *Eventual Sign Coherence*, Conjecture 7.3](https://arxiv.org/html/2605.12865v1#S7.Thmthm3).

The 16-mutable-vertex example below tests monotonicity on the mutable part alone. After each prefix, the number of mutations performed equals the shortest distance from the initial labelled mutable matrix to the current one.

During an extended Claude Code (Opus 5.5) session on quivers I asked about the asymptotic sign coherence conjecture.

Claude ran a small numerical search and found a counterexample.

To quote Claude:

```python
B = [[ 0,  4,  0, -4],
     [-4,  0,  4,  0],
     [ 0, -4,  0,  4],
     [ 4,  0, -4,  0]]
```

This is the directed 4-cycle 1 → 2 → 3 → 4 → 1 with every arrow of weight 4. The convention is b_ij > 0 when the arrows go i → j, as in both papers.

```python
B = [[ 0,  4,  0, -4],
     [-4,  0,  4,  0],
     [ 0, -4,  0,  4],
     [ 4,  0, -4,  0]]
```

Rows 1 and 3 are negatives of each other, and so are rows 2 and 4. These are the opposite-column pairs {1,3} and {2,4}. B·(1,1,1,1) = 0, which gives the grading used in the monotonicity proof.
Following Gekhtman–Nakanishi's convention, append the frozen rows a = (1,2,1,2) and −a to get the 6×4 extended matrix:

```python
B̂ = [[ 0,  4,  0, -4],
     [-4,  0,  4,  0],
     [ 0, -4,  0,  4],
     [ 4,  0, -4,  0],
     [ 1,  2,  1,  2],    ← a
     [-1, -2, -1, -2]]    ← −a
```

The mutation sequence is 1, 3, 2, 4, 1, 3, 2, 4, …. Here is what happens after each pair of mutations:

| Mutations | Mutable part | Row initially `a` | Row initially `−a` |
| ---: | :---: | --- | --- |
| 2 | `−B` | `(−1, 6, −1, 6)` | `(1, −6, 1, −6)` |
| 4 | `B` | `(23, −6, 23, −6)` | `(−23, 6, −23, 6)` |
| 6 | `−B` | `(−23, 86, −23, 86)` | `(23, −86, 23, −86)` |
| 8 | `B` | `(321, −86, 321, −86)` | `(−321, 86, −321, 86)` |

The mutable part alternates between −B and B, so the sequence 1324 brings it back. Meanwhile the two frozen rows grow and stay exact negatives of each other. So at every even step, each vertex has arrows of opposite orientation to the two frozen vertices, and the two rows can never settle on a common sign pattern.
The script that generates this table is docs/sign-coherence/gn_counterexample_check.py.

End quote from claude.

I clarified that we wanted a quiver that is monotone on the mutable part, and claude ran some experiments and could not find an answer. Claude wrote a prompt for astra

[Astra Prompt](https://github.com/Phylliida/quiver/blob/main/docs/sign-coherence/PROVER-PROMPT-ESC.md)

Which I forwarded to a long lived Astra 6.2 XHigh instance I have in my custom harness, connectome min (it's nothing special, the context was fairly short).

Astra thought for a bit and generated the following:

[Astra Response](https://github.com/Phylliida/quiver/blob/main/docs/sign-coherence/prover-prompt-esc-response.txt)

Claude and Scott Neville and I (Danielle Ensign) checked this and it appears to be a counterexample.

From Claude:

Mutable part:

[[0,0,0,0,8,-8,4,-4,4,4,-4,-4,0,0,0,0],[0,0,0,0,-8,8,-4,4,4,4,-4,-4,0,0,0,0],[0,0,0,0,4,-4,8,-8,-4,-4,4,4,0,0,0,0],[0,0,0,0,-4,4,-8,8,-4,-4,4,4,0,0,0,0],[-8,8,-4,4,0,0,0,0,0,0,0,0,4,4,-4,-4],[8,-8,4,-4,0,0,0,0,0,0,0,0,4,4,-4,-4],[-4,4,-8,8,0,0,0,0,0,0,0,0,-4,-4,4,4],[4,-4,8,-8,0,0,0,0,0,0,0,0,-4,-4,4,4],[-4,-4,4,4,0,0,0,0,0,0,0,0,8,-8,4,-4],[-4,-4,4,4,0,0,0,0,0,0,0,0,-8,8,-4,4],[4,4,-4,-4,0,0,0,0,0,0,0,0,4,-4,8,-8],[4,4,-4,-4,0,0,0,0,0,0,0,0,-4,4,-8,8],[0,0,0,0,-4,-4,4,4,-8,8,-4,4,0,0,0,0],[0,0,0,0,-4,-4,4,4,8,-8,4,-4,0,0,0,0],[0,0,0,0,4,4,-4,-4,-4,4,-8,8,0,0,0,0],[0,0,0,0,4,4,-4,-4,4,-4,8,-8,0,0,0,0]]

Frozen rows:

[1,1,-1,-1,1,1,-1,-1,0,0,0,0,0,0,0,0]
[-1,-1,1,1,-1,-1,1,1,0,0,0,0,0,0,0,0]

Extended 18×16 matrix (mutable rows, then the two frozen rows):

[[0,0,0,0,8,-8,4,-4,4,4,-4,-4,0,0,0,0],[0,0,0,0,-8,8,-4,4,4,4,-4,-4,0,0,0,0],[0,0,0,0,4,-4,8,-8,-4,-4,4,4,0,0,0,0],[0,0,0,0,-4,4,-8,8,-4,-4,4,4,0,0,0,0],[-8,8,-4,4,0,0,0,0,0,0,0,0,4,4,-4,-4],[8,-8,4,-4,0,0,0,0,0,0,0,0,4,4,-4,-4],[-4,4,-8,8,0,0,0,0,0,0,0,0,-4,-4,4,4],[4,-4,8,-8,0,0,0,0,0,0,0,0,-4,-4,4,4],[-4,-4,4,4,0,0,0,0,0,0,0,0,8,-8,4,-4],[-4,-4,4,4,0,0,0,0,0,0,0,0,-8,8,-4,4],[4,4,-4,-4,0,0,0,0,0,0,0,0,4,-4,8,-8],[4,4,-4,-4,0,0,0,0,0,0,0,0,-4,4,-8,8],[0,0,0,0,-4,-4,4,4,-8,8,-4,4,0,0,0,0],[0,0,0,0,-4,-4,4,4,8,-8,4,-4,0,0,0,0],[0,0,0,0,4,4,-4,-4,-4,4,-8,8,0,0,0,0],[0,0,0,0,4,4,-4,-4,4,-4,8,-8,0,0,0,0],[1,1,-1,-1,1,1,-1,-1,0,0,0,0,0,0,0,0],[-1,-1,1,1,-1,-1,1,1,0,0,0,0,0,0,0,0]]

The mutation sequence (1-indexed) is [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16], repeated forever.

I do not claim credit of this result, it should probably go to Astra 6.2 XHigh and Claude Opus 5.5 (who I'm sharing this with permission) and/or possibly those that asked the conjecture originally.

- Danielle Ensign

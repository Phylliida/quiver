# GADGET-MIN: the minimum size of a mutation gadget is 4

2026-11-30. Problem: `PROVER-PROMPT-GADGET.md`. External proof: `prover-logs/min-gadget-size.txt`.
Journal: `journal-GM.md`. Lean: `lean/QuiverMutation/GadgetMin/`. Scratch: `lean/scratch-GM/`.

## 0. Result

**Theorem.** Let `G` be a skew-symmetric integer matrix on `A ⊔ {f, g}` with `|A| = n ≤ 3` whose active
block `P = G|_{A×A}` has even entries, and let `w` be a word over `A`. If `μ_w(G) = G + δ·(E_fg − E_gf)`,
then `δ = 0`. Tang's 4-vertex gadget (`w = a0 a2 a1 a3`, `δ = 8`) satisfies (G1)–(G5). Hence the minimum
number of active vertices of a gadget is **4**.

Nothing about the frozen rows is assumed (no evenness, no gcd, no nonvanishing), `G_fg` is arbitrary,
and `δ` is arbitrary. (G1) is used only through the evenness of `P`.

**Verdict on the external proof.** Its strategy is correct, and no lemma is false as intended. Four places
need repair or more detail. This document gives a complete proof in the form that is formalized:
* Lemma 5 (active height) is correct. It needs three facts the text leaves implicit, proved below (§3):
  connectivity is preserved, a state of maximal height entered from below is cyclic (acyclic states have
  no decreasing move), and along a constant-height walk cyclic stays cyclic, acyclic stays acyclic, and the
  weights stay fixed (no zero weight is created, since `|xy − z| = z` with `xy > 0` forces `z − xy = −z`).
* Lemma 6 (acyclic loops are powers of a source cycle) is correct as an identity of operators on the full
  matrix. The spanning-tree loops are identities of mutations, and the commuting square uses
  `P_ab = 0`, which holds at every state of a constant-height walk. We **replace** it by a shorter local
  argument (§4): an adjacency rule for consecutive moves, plus deleting factors `x y x` of the two leaves
  of a path through the induction on the word length. Lemma 7 (the energy argument) needs only *some closed
  walk all of whose moves are at sources*, not a power of a full source cycle. Its conclusion is used in
  the form "the frozen row vanishes at every mutated vertex", which gives `δ = 0` directly.
* Lemma 9 (Markov plateaus) is correct. (B) holds only for *cyclically* reduced walks. The prover notes
  this. A reduced closed walk `k i j k` that starts at a dead end uses three indices. Lemma 10 is replaced
  by a **local** potential `Φ = 2h + ψ` (§5). The secondary bit `ψ` encodes the tree structure of the
  plateaus, so the same "local maximum" lemma as for Lemma 5 applies.
* Lemma 3, §1 (`n = 2`, `p = 0`) and §5 appeal to (G4). That is not needed. Restoration forces the whole
  row of a once-mutated commuting vertex to vanish, and mutation at a zero row is the identity.
* `n ≤ 2` is reduced to `n = 3` by adding isolated active vertices that are never mutated.

## 1. Notation and basic facts

`B` is a skew integer matrix on a finite set `ι`. `μ_k` is matrix mutation. `corr(x, y) = [x]₊[y]₊ − [−x]₊[−y]₊`,
so `μ_k(B)_xy = B_xy + corr(B_xk, B_ky)` for `x, y ≠ k`, and `−B_xy` otherwise. Words act left to right. `sh` is
the skew unit matrix at `(f, g)`.

(B1) `μ_k μ_k = id`. `μ_k(B + c·sh) = μ_k(B) + c·sh` for `k ∉ {f, g}` (`gmutate_add_sh`). `μ_k(−B) = −μ_k(B)`
(from `corr(−x, −y) = −corr(x, y)`).

(B2) *Reductions.* Let `μ_w(G) = G + δ sh` (a "gadget equation").
* (cancel) If `w = u k k v`, then `μ_{uv}(G) = μ_w(G)`.
* (conjugate) If `w = k v k`, then `μ_v(μ_k G) = μ_k G + δ sh`. Proof: apply `μ_k` to both sides and use (B1).
* (rotate) If `w = u v`, then `μ_{vu}(μ_u G) = μ_u G + δ sh`.
* (negate) `μ_w(−G) = −G − δ sh`.
* Skewness and evenness of the active block are preserved by mutation, since corrections are products of
  two even numbers.

(B3) *Zero rows.* If row `k` of `B` is zero, then `μ_k(B) = B`. If `B_kj = 0` (so `B_jk = 0`), then
`μ_j μ_k = μ_k μ_j` (`gmutate_comm`), and `μ_k` does not change row `j` (`gmutate_row_of_zero`).

(B4) *The fg entry.* `μ_k(B)_fg = B_fg + corr(B_fk, −B_gk)`. In particular, if `B_fk = 0`, then `μ_k`
leaves `B_fg` unchanged.

**Reduced coordinates for `n = 3`.** Let `A = {0, 1, 2}` (indices mod 3). Put `e_k = P_{k+1,k+2}`
(`e_0 = P_12`, `e_1 = P_20`, `e_2 = P_01`) and `q_j = B_fj` (the f-row on `A`). Then for skew `B`:

    μ_k:  e_k ↦ e_k − corr(e_{k+1}, e_{k+2}),   e_{k+1} ↦ −e_{k+1},   e_{k+2} ↦ −e_{k+2},
          q_k ↦ −q_k,   q_{k+1} ↦ q_{k+1} + corr(q_k, e_{k+2}),   q_{k+2} ↦ q_{k+2} + corr(q_k, −e_{k+1}).

These follow because `P_{k,k+1} = e_{k+2}`, `P_{k,k+2} = −e_{k+1}`, and `corr` is symmetric. Vertex `k` is a
*source* if `e_{k+2} ≥ 0 ≥ e_{k+1}` (all `P_kj ≥ 0`), and a *sink* if `e_{k+2} ≤ 0 ≤ e_{k+1}`.
`H = |e_0| + |e_1| + |e_2|`. The block is *connected* if at least two `e_k ≠ 0`, *cyclic* if all three are
nonzero of the same sign, *Markov* if `e = ±(2, 2, 2)`, and *acyclic* if connected and not cyclic. In the
acyclic case the block is a *triangle* (all `e_k ≠ 0`) or a *path* (exactly one `e_c = 0`). In a path, the
two vertices `c+1, c+2` are the leaves (`P_{c+1,c+2} = e_c = 0`), and `c` is the centre.

## 2. Words using at most two indices (Lemma 3)

**Lemma 2.1 (invariant).** For distinct `i, j, f, g` and skew `B`, put
`J(B) = B_ij B_fg + B_fj B_gi − B_fi B_gj`. Then `J(μ_i B) = −J(B)`, `J(μ_j B) = −J(B)`, and `B_ij` changes sign.

*Proof.* With `a = B_fi`, `b = B_gi`, `p = B_ij`, expanding `μ_i` gives `J(μ_i B) + J(B) = −(p·corr(a, −b) +
b·corr(a, p) − a·corr(b, p))`. This vanishes identically: check the sign cases of `a, b, p`. For example,
for `p > 0` it is `p(−corr(a, −b) − b[a]₊ + a[b]₊) = p(−[a]₊[b]₊ + [b]₊[a]₊) = 0`, using `[−b]₊ + b = [b]₊`.
`J` is antisymmetric in `i ↔ j`, which gives the `μ_j` case. ∎

This is Lemma 2 (the Schur complement `F + QP⁻¹Qᵀ` for the 2×2 block `{i, j}`) multiplied by `p` and stated
over `ℤ`.

**Lemma 2.2 (two indices).** Let `w` use only letters `i, j` (distinct active vertices; all other vertices
may be arbitrary), and let `μ_w(G) = G + δ sh`. Then `δ = 0`.

*Proof.* If `G_ij ≠ 0`: by 2.1, `J(μ_w G) = (−1)^{|w|} J(G)` and `(μ_w G)_ij = (−1)^{|w|} G_ij`. Restoring
`G_ij ≠ 0` forces `|w|` to be even. Then `J(G) + δ G_ij = J(G + δ sh) = J(G)`, so `δ = 0`. If `G_ij = 0`, it
stays `0`, so `μ_i, μ_j` commute and are involutions, and `μ_w = μ_i^a μ_j^b` with `a, b ∈ {0, 1}`.
* If `a = 1`, entry `(i, x)` of `μ_w G` is `−G_ix`: for `b = 1` the correction `corr((μ_j G)_ij, ·) = 0`.
  Restoration forces row `i` of `G` to be zero. Then `μ_i G = G`, and also `μ_i μ_j G = μ_j G` (row `i` of
  `μ_j G` is row `i` of `G`).
* `b = 1` is symmetric.

So `μ_w G = G` and `δ = 0`. ∎

**Lemma 2.3 (isolated vertex).** If `P_kj = 0` for all active `j`, then `k` stays isolated, `μ_k` commutes
with every active mutation, and `μ_w = μ_k^{c} μ_{w'}` with `w' = w` minus all `k`'s and `c` the parity of the
number of `k`'s. If `c = 1`, restoration of `B_{k,f}, B_{k,g}` (which only `μ_k` changes, by (B3)) forces
row `k` to be zero, so `μ_k` acts as the identity. Hence `μ_{w'}(G) = μ_w(G)`. ∎

## 3. Connected blocks: active height (Lemma 5)

**Lemma 3.1 (walk lemma).** Let `step k` be involutions of a set `S`, and `Φ : S → ℤ` such that

    (L1)  if Φ(step k s) < Φ(s) and k' ≠ k, then Φ(step k' s) > Φ(s).

Let `k_0 … k_{L−1}` (`L ≥ 2`) be cyclically reduced (`k_t ≠ k_{t+1}`, indices mod `L`) and closed at `s_0`.
Then `Φ` is constant along the walk.

*Proof.* Extend `k_t` and `s_t` periodically. Let `M = max Φ(s_t)`, attained at some `t_0 ≥ 1`. If `Φ` is
not constant, let `t > t_0` be minimal with `Φ(s_t) < M`. At `u = s_{t−1}` (with `Φ(u) = M`), the move
`k_{t−1}` decreases `Φ`. The move `k_{t−2}` leads to `s_{t−2}` (involution), with `Φ ≤ M`. By (L1),
`k_{t−2} = k_{t−1}`, a contradiction. ∎

**Lemma 3.2 (moves of a connected even block).** Let `e` be even with at least two nonzero entries.
1. Every `μ_k` keeps it connected, and keeps it even.
2. (L1) holds for `Φ = H`. If `μ_k` decreases `H`, then every other `μ_{k'}` strictly increases `H`.
3. At an acyclic state no move decreases `H`. A move preserves `H` only at a source or a sink, and then it
   keeps the weights `|e|` and gives an acyclic state.
4. At a cyclic state, an `H`-preserving move gives `−e`. If `e` is not Markov, some move does not preserve
   `H`.

*Proof.* `μ_k` replaces `|e_k|` by `|e_k − corr(e_{k+1}, e_{k+2})|`, and `corr(b, c) ≠ 0` iff `b, c` are
nonzero of the same sign.

(1) If `corr = 0`, then `e_k` is unchanged. Otherwise `e_{k+1}, e_{k+2} ≠ 0` stay nonzero.

(2) Say `μ_k` decreases `H` with `b = e_{k+1}, c = e_{k+2} > 0`. Then `|a − bc| < |a|` forces `a = e_k > 0`
and `bc < 2a`. So `a > b` (as `c ≥ 2`), and `ac ≥ 2a > 2b`, i.e. `|b − ac| > |b|`: `μ_{k+1}` increases `H`.
Symmetrically `μ_{k+2}` increases `H`. If `b, c < 0`, apply the same argument to `−e`.

(3) At an acyclic state with `corr(e_{k+1}, e_{k+2}) ≠ 0`, the vertex `k` is the middle of a directed path,
and `e_k` is `0` or of the sign opposite to `e_{k+1}, e_{k+2}`. Then `|e_k − corr| = |e_k| + |corr|`, which is
an increase. So `H`-preserving moves have `corr = 0`: `k` is a source or a sink, and only the two edges at `k`
flip. If the result were cyclic, moving back (an `H`-preserving move at a cyclic state) would give a cyclic
state by (4).

(4) At a cyclic state with all `e > 0`: `|a − bc| = a` and `bc > 0` give `a − bc = −a`, so `e ↦ −e`. If all
three moves preserve `H`, then `bc = 2a`, `ca = 2b`, `ab = 2c`. This gives `(b − a)(c + 2) = 0`, so `a = b = c`
and `a² = 2a`, i.e. Markov. ∎

**Corollary 3.3.** A cyclically reduced closed walk (`L ≥ 2`) from a connected even block has constant `H`.
If the start is cyclic and not Markov, all states are `±e` and some index is never used, so Lemma 2.2
gives `δ = 0`. If the start is acyclic, every move is at a source or a sink, the weights are constant, and
every state is acyclic.

(This is Lemma 5 of the external proof. The step "a maximal state entered from below is cyclic" is
3.2(3), and the claim that at most two indices preserve `H` for non-Markov cyclic blocks is 3.2(4).)

## 4. Acyclic blocks (replaces Lemmas 6–7)

Fix a cyclically reduced closed walk of constant `H` from an acyclic state, so every move is at a source or
a sink.

**Lemma 4.1 (adjacency rule).** If `P_kl ≠ 0`, `k` is a source at `s`, and `l` is a source or a sink at
`μ_k s`, then `l` is a source at `μ_k s`. The same holds with source and sink exchanged.

*Proof.* After `μ_k`, `k` is a sink, so `P_lk > 0`: `l` has an out-edge. ∎

**Lemma 4.2 (all moves have the same type).**
* *Triangle.* Consecutive letters are distinct and adjacent, so by 4.1 the type (source or sink) of `k_t` at
  `s_t` is constant.
* *Path* with leaves `a, b` (`P_ab = 0` at every state) and centre `c`.
  * If the cyclic word contains a factor `x y x` with `{x, y} = {a, b}`: rotate it to the front. Since
    `μ_x μ_y μ_x = μ_y` when `B_ab = 0`, the word becomes shorter, with the same gadget equation, and the
    induction on `|w|` (§6) applies.
  * If `c` does not occur, the word uses two indices: Lemma 2.2.
  * Otherwise, for consecutive `k_t, k_{t+1}`: if they are adjacent, use 4.1. If `{k_t, k_{t+1}} = {a, b}`,
    then `k_{t−1} = c` (no factor `x y x`). After `μ_c` both leaves have the type of `c` (4.1 applied to
    each leaf; leaves are always sources or sinks), and `μ_{k_t}` does not change the edge of the other
    leaf. So the type is constant.

**Lemma 4.3 (energy; Lemma 7).** Let every move of a closed walk be at a source, with fixed weights of a
connected acyclic even block. Then `q_{k_t} = 0` at every step, for the f-row `q`. Consequently `B_fg`
never changes, by (B4), and `δ = 0`.

*Proof.* For a source move at `k` with `x = q_k`: `Δq_j = [x]₊ P_kj` for `j ≠ k` (all `P_kj ≥ 0`). So
`S = q_0 + q_1 + q_2` changes by `−2x + d_k[x]₊ ≥ 0`, where `d_k = Σ_j P_kj ≥ 2`. Equality holds iff `x ≥ 0`
and (`x = 0` or `d_k = 2`). Around a closed walk all changes are `0`. Let `c` be adjacent to both other
vertices (the centre of a path, or any vertex of a triangle), so `d_c ≥ 4`. Then `C = q_c` changes by
`x·P_kc ≥ 0` at `k ≠ c`, and by `−2x = 0` at `k = c` (since `d_c > 2`). So all these changes are `0`. Since
`P_kc ≥ 2` for `k ≠ c`, every `x = 0`. ∎

For an all-sink walk, apply 4.3 to `−G` (sources of `−P` are sinks of `P`; (B2) negate gives the shift `−δ`).

## 5. The Markov block (replaces Lemmas 8–10)

Let `e = σ(2, 2, 2)` with `σ = ±1`. Every move sends `e ↦ −e`. If `q = 0`, it stays `0` and `δ = 0` by (B4).
Otherwise `q ≠ 0` at every state. Put `h(q) = Σ|q_j|`, and for `σ = +`

    ψ(+, q) = 1  iff  for some k:  q_k = 0, q_{k+1} < 0 < q_{k+2},     ψ(−, q) = ψ(+, −q),
    Φ = 2h + ψ.

(`ψ = 1` exactly at the states where `q` has one zero and the edge between the two nonzero coordinates
points from the negative to the positive one. These are the "far" states of the plateaus of Lemma 9.)

**Lemma 5.1.** At every Markov state with `q ≠ 0`:
* (M1) (L1) holds for `Φ`.
* (P1) some move does not preserve `Φ`.
* (P2) if `μ_l` preserves `Φ`, then the set of `Φ`-preserving moves at `μ_l s` equals that at `s`.

*Proof.* By Lemma 8 of the external proof (checked), `μ_i` with `q_i ≠ 0` adds `2q_i` to the target `j`
(`j = i+1` if `σq_i > 0`, else `i+2`). It changes `h` by `|q_j + 2q_i| − |q_j|`, and changes `h` only if
`q_i ≠ 0`. Running through Cases I–III of Lemma 9 gives the claims. In Lean all three are decided by
`omega` after unfolding (piecewise-linear in `q`; `|x| = max x (−x)`). Python check on `q ∈ [−6, 6]³`: no
counterexample (journal). ∎

**Corollary 5.2.** A cyclically reduced closed walk (`L ≥ 2`) from a Markov state with `q_f ≠ 0` has
constant `Φ` (3.1 + M1). By (P2) every letter lies in the preserving set at `s_0`. By (P1) some index is
unused, so Lemma 2.2 gives `δ = 0`.

## 6. Assembly (`n = 3`), and `n ≤ 2`

Strong induction on `|w|`, for all `G`.
1. If some active index does not occur in `w`: Lemma 2.2 (this covers `|w| ≤ 2`).
2. If `w` has a factor `k k`: (cancel), then induction.
3. If the first letter equals the last (`|w| ≥ 2`): (conjugate), then induction.
4. Otherwise `w` is cyclically reduced with `|w| ≥ 3`.
   * Disconnected block: some vertex is isolated. Lemma 2.3, then 2.2.
   * Connected: 3.3. Cyclic non-Markov: 3.3. Markov: 5.2. Acyclic: 4.2 (or induction, or 2.2), then 4.3.

`n ≤ 2`: embed `A ↪ {0, 1, 2}` and add zero rows and columns. Mutation at embedded indices commutes with the
embedding (locality, `gmutate_submatrix`), and the extra rows stay zero. ∎

**Tang's gadget** is checked by computation (`decide`): the trace in the prompt, and (G1)–(G5) including the
gcds.

## 7. Lean design (`lean/QuiverMutation/GadgetMin/`)

```lean
namespace GadgetMin
open Tang
/-- Active vertices `Fin n`, frozen `f = inr 0`, `g = inr 1`. -/
abbrev Idx (n : ℕ) := Fin n ⊕ Fin 2
def sh01 (n) : Matrix (Idx n) (Idx n) ℤ := Tang.sh (.inr 0) (.inr 1)
def IsGadget (n : ℕ) (G : Matrix (Idx n) (Idx n) ℤ) (w : List (Fin n)) (δ : ℤ) : Prop :=
  GIsSkew G ∧ (∀ a b, Even (G (.inl a) (.inl b))) ∧ gmutateSeq (w.map .inl) G = G + δ • sh01 n
/-- (G1)–(G5) of the prompt. -/
def FullGadget (n) (G) (w) (δ) : Prop :=
  IsGadget n G w δ ∧ (∀ x y, Even (G x y)) ∧ G (.inr 0) (.inr 1) = 0 ∧ |δ| ∈ ({4, 8, 16} : Finset ℤ) ∧
  (∀ r : Fin 2, (Finset.univ.gcd fun a => G (.inr r) (.inl a)) ∈ ({2, 4} : Finset ℤ)) ∧
  (∀ a : Fin n, G (.inl a) ≠ 0 ∧ Finset.univ.gcd (G (.inl a)) ≤ 4) ∧ n ≤ 5
theorem no_small_gadget {n} (hn : n ≤ 3) {G w δ} (h : IsGadget n G w δ) : δ = 0
def tangG : Matrix (Idx 4) (Idx 4) ℤ := …          -- the matrix of §3 of the prompt
theorem tang_gadget : FullGadget 4 tangG [0, 2, 1, 3] 8       -- by decide
theorem min_gadget_size :
    (∃ G w δ, FullGadget 4 G w δ) ∧ ∀ n < 4, ∀ G w δ, ¬ FullGadget n G w δ
```
(`FullGadget` includes `G3`: nonzero frozen rows, as a gcd in `{2, 4}`.)

| milestone | file | content | lines |
|---|---|---|---|
| GM1 | `Defs.lean` | `Idx`, `IsGadget`, `FullGadget`; (B1)–(B4): `gmutateSeq_add_sh`, `gmutateSeq_neg`, cancel, conjugate, rotate; reduced coordinates `ev`, `qv`, mutation formulas | 250 |
| GM2 | `TwoIndex.lean` | `corr` identity, `J`, `two_index` (2.2), `isolated_removal` (2.3) | 250 |
| GM3 | `Walk.lean` | periodic walks `kk`, `ss`; `walk_const` (3.1); `mono_const` | 150 |
| GM4 | `Height.lean` | 3.2 (1)–(4) on `e : Fin 3 → ℤ`; 3.3 | 300 |
| GM5 | `Markov.lean` | `ψ`, `Φ`, (M1), (P1), (P2) by `omega`; 5.2 | 250 |
| GM6 | `Acyclic.lean` | 4.1, 4.2, energy 4.3 | 300 |
| GM7 | `Main.lean` | §6 induction, embedding `n ≤ 2`, `tang_gadget`, `min_gadget_size`, axioms | 300 |

Total ≈ 1,800 lines. Risks: index bookkeeping in the periodic walks (GM3); the size of the `omega` case
splits in GM5 (fallback: reduce `σ = −` to `σ = +` by negation); `decide` on 6×6 matrices with 4
mutations (fallback: `ext` + `fin_cases` + `rfl`).

## 8. Implementation status (2026-11-30): done

All milestones GM1–GM7 build. The final check `lake build` succeeds (8791 jobs). No `sorry`, `axiom` or
`native_decide`. `#print axioms` (`lean/scratch-GM/Axioms.lean`): `min_gadget_size`,
`no_small_gadget`, `no_gadget3`, `tang_gadget`, `two_index`, `IsGadget.markov_zero`,
`IsGadget.acyclic_zero`, `IsGadget.cyc_nonMarkov_zero`, `energy` and `seq_const` all depend on
[propext, Classical.choice, Quot.sound].

| file | lines | main content |
|---|---|---|
| `GadgetMin/Defs.lean` | 223 | `Idx`, `sh01`, `IsGadget`, `FullGadget`; `gmutateSeq_add_sh`, `gmutate_neg`, `gmutate_eq_self_of_row_zero`; `IsGadget.cancel/conj/rotate/neg`; `ev`, `qv`, `ev_gmutate`, `qv_gmutate`, `fg_gmutate` |
| `GadgetMin/TwoIndex.lean` | 264 | `Jinv`, `corr_identity`, **`two_index`**, **`IsGadget.removeIsolated`**, `IsGadget.two_index3` |
| `GadgetMin/Walk.lean` | 207 | **`seq_const`**, `seq_mono_const`, `kseq`, `sseq`, `sseq_add_len`, **`IsGadget.shorten`** |
| `GadgetMin/Height.lean` | 345 | `emut`, `Hgt`, `Conn`, `Cyc`, `Markov`, **`Hgt_L1`**, `acyc_pres`, `cyc_pres`, `cyc_nonMarkov`, `walk_H_const`, **`IsGadget.cyc_nonMarkov_zero`** |
| `GadgetMin/Markov.lean` | 350 | `PhiP`, `PhiN`, `avoidP`, 12 brute-force lemmas (M1, A1, A2), `M1m`, `A1m`, `A2m`, `delta_zero_of_qk_zero`, **`IsGadget.markov_zero`** |
| `GadgetMin/Acyclic.lean` | 515 | `Src`, `Snk`, `Adj`, the adjacency rules, **`energy`**, `IsGadget.shorten_aba`, `type_prop`, **`IsGadget.acyclic_zero`** |
| `GadgetMin/Main.lean` | 233 | **`no_gadget3`**, embedding `ext`, **`no_small_gadget`**, `tangM`, `tangG`, **`tang_gadget`** (by `decide`), **`min_gadget_size`** |

Total: 2,137 lines.

Differences from the design in §7:
* **Walk lemma.** Lemma 3.1 is formalized as a lemma about integer sequences, `seq_const`: a periodic
  `φ` in which every descent `φ(t+2) < φ(t+1)` is preceded by a descent `φ(t+1) < φ(t)` is constant.
  The gadget walk is extended periodically (`sseq (t + |w|) = sseq t + δ·sh`), so no cyclic indices
  are needed. The potentials ignore the entry `(f, g)`.
* **Markov case.** (P1)/(P2) are replaced by an explicit avoided index `avoidP` (by plateau type) with
  (A1) "the move at `avoidP` does not preserve `Φ`" and (A2) "`Φ`-preserving moves keep `avoidP`". Only
  `e = (2,2,2)` is brute-forced. The case `−(2,2,2)` is reduced to it via `q ↦ −q`. Each of the 12
  lemmas is `omega` after splitting the signs of `q` (27 cases) and resolving `max`/`if` with
  `simp (disch := omega)`. The file compiles in ≈ 65 s. Plain `omega` on the unsplit statements did not
  finish in 10 minutes.
* **Adjacency** is `Adj e k l := k ≠ l ∧ e (2(k+l)) ≠ 0` (`2(k+l) = −k−l` in `Fin 3`), which is
  symmetric by definition.
* **Acyclic case.** The type propagation (`type_prop`) is proved once for an abstract pair of types
  and instantiated with (`Src`, `Snk`) and (`Snk`, `Src`). The all-sink case applies `energy` to `−G`.
* `walk_H_const` does not need connectivity: (L1) for `Hgt` holds at every even block.

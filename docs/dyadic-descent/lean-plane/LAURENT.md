# The direct Laurent selector and the single reserved vertex

The executable driver [`Plane.direct`](../../../lean/QuiverMutation/Plane/Laurent/Main.lean)
has both `direct_iff` and `direct_false_iff`. Its comparison with `staged` is
proved **after** its correctness. `Laurent.connected_iff` allows arbitrary
choices of the adjugate column `r` and the descent anchor `a`, independently.
The driver chooses `0` for both after splitting into connected components.

## Proof map

All file names below are in [Plane/Laurent](../../../lean/QuiverMutation/Plane/Laurent/).

1. **Exponents (`Cochain`, `SplitSize`).** Use a breadth-first spanning
   tree. For a nontree edge `a<b`, traverse its tree path from `a` to `b`;
   the closing step goes from `b` to `a`. Both chord pieces are visited and
   their signed sums are added. This needs neither a cycle-space basis nor a
   linear system. `coeff_spec` identifies the result with the normalized
   wrap cochain of *every* compatible order. `counted_spec` bounds the number
   of recursive calls by `2ℓ−5` and the absolute period by `ℓ−2` on a simple
   cycle of length `ℓ`. `coeff_bound` gives `n−2` on edges. Both bounds are
   independent of compatibility. Note the distinction between `−k` for a
   reverse traversal and `1−k` for the reverse entry of the pencil.
2. **Pencil (`Det`, `Gauge`, `Data`).** Compute ordinary polynomials for
   `t^n M(t)`; the executable determinant and adjugate entries use a
   division-free Berkowitz recurrence over lists of integer coefficients.
   `gauge_eq` proves diagonal similarity to the pencil of a compatible
   order for nonzero real `t`, with the appropriate index permutation.
   `characteristic` removes the `t^(n²)` determinant shift and proves
   polynomial equality. Adjugate entries retain the positive shift at `ρ`.
   `switches_spec` proves the computed signs are exact on transported orders.
   These arguments use an auxiliary compatible order only in the proof.
3. **Why any column works (`Dual`).** Write `R=U⁻¹`. Successive reflections
   prove that the columns of `L Rᵀ` are real roots. The columns of `L R`
   are their images under minus the seed Coxeter transformation. With
   `p=pF`, `q=qF`, and `c=residue sd > 0`, the identity `tri_adj` reads

   ```text
   adj(U + ρ Uᵀ)[i,j] = c · p(L R eᵢ) · q(L R eⱼ).
   ```

   Both factors are nonzero by root nonvanishing. Thus *all entries* of
   the Laurent adjugate are nonzero at a transported compatible order,
   before any passing assumption (`column_support`). At a passing order
   the column has constant sign in order coordinates (`tri_agree`).
4. **One order (`Switch`, `Order`, `Indefinite`).** The diagonal gauge signs
   at `ρ` and at `1` agree. `switchS_eq` proves that `J S J` is exactly the
   passing Gram in vertex labels. `precedes_iff` identifies the support of
   `(J S J − B)/2`, without needing to divide. A single Kahn extension
   realizes it; `order_complete` supplies transport and the sign condition
   on the resulting order. The existence input is `select_exists_lambda_cls`,
   a theorem about the seed, not a call to the earlier order-finding code.
   The root, simplicity, polynomial, anchor-column sign and connected
   endpoint checks are retained. `runOrder_sound` does not assume the
   candidate order is compatible. Thus even a bad candidate on a negative
   input cannot cause acceptance.
5. **Semidefinite branch (`Schur`, `Branch`, `Inertia`, `Seed`).** Exact
   rational Schur elimination records either indefiniteness, a possible
   reserved vertex, or excess corank. Completing one square gives the
   quadratic form identity and lifts null vectors without changing their
   coordinates off the pivot. Two independent null directions would
   contradict the seed's radical-support property. `reserved` proves that
   the computed vertex, or `0` in the positive definite case, has `RadAt`
   in the companion system. Hence only one `UnitAlgo.extC` call is needed;
   this call includes the possible pivot game. No enumeration of reserved
   vertices is performed.

## Scope and tests

The [check target](../../../lean/QuiverMutation/Plane/Laurent/Check.lean)
includes the running triangle. For upper entries `(12,−10,2)` the normalized
exponent on the nontree arrow is one, the determinant coefficients in
ascending order are `[1,−5,−5,1]`, and the three first-column polynomials,
after removing the common shift, are `(1−t)²`, `12t²−8t` and `10−14t`.
The executable signs are `[+,+,−]`, giving order `[0,1,2]` in Lean labels.
The tests also cover all four inertia outcomes. They are not proof premises.

The [Python implementation](../manuscript/v6.1/plane.py) is unchanged. Its
Laurent arithmetic uses a single large-radix evaluation, fraction-free
elimination and signed-digit unpacking rather than the list Berkowitz
implementation here. The Lean driver performs the spectral
checks on the selected companion and compares the characteristic lists
up to trailing zeros. It uses the previously verified exact-height
sweeps with a per-epoch cap and bounded binary search. Repeated oracle
queries in the reference interpreter can be very slow. The result in `Laurent` is correctness; see [COST.md](COST.md) for the
separate aggregate bit-weighted tick proof.

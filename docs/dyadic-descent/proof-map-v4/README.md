# Mutation-acyclicity proof atlas · v4

[Open v4](index.html) · [Runtime proof](index.html#tab=list&part=cost&goal=rationalrun&read=rationalrun&route=orbit.published.dual.brtbridge.pivots.latepoint.gamefree.rawK.seedtail) · [Shorter proof](index.html#tab=list&part=all&goal=main&read=main&route=orbit.published.dual.brtbridge.pivots.etrule.gamefree.rawK.seedtail) · [Previous edition](../proof-map-v3/index.html)

**The deliverable is one file, `index.html`.** Save it and open it directly with JavaScript enabled. The graph, proofs, fonts, notation, examples, archives and source browser work offline. Only links to external papers require a network connection. Nothing in the solver or earlier atlases was changed. This is a working mathematical resource for authoring a paper, not an independent referee report.

## What to read

Select **Outline → Proof order → Runtime**. The buttons there switch the arithmetic proof without changing the seed, geometry or sweep arguments. Use **Read route**, **Focus this map** or **Export this part**. The main theorem and its graph follow your choice. On the map click any card to read it, the numbered circle for its premises and the focus icon to center a subproof. `G` opens the selected card’s definitions, `/` searches the archive. Glossary links use dotted underlining. Notes stay in the browser unless you export a plan; v1–v3 JSON plans are accepted, with matching by declaration name for Lean notes.

The sharper paper argument gives **O(n⁷(s+1)) rational operations and comparisons on polynomial-bit operands**, where s is the bit length of the largest arrow multiplicity. This implies polynomial bit time but is not a bit-operation bound of that order. It applies to the three proofs of the same single threshold: One chamber (default), Single threshold and Lean grid. The other five stopping routes retain their original conclusions. In particular neither prefix-only variant proves a uniform polynomial bound.

| Runtime setting | Before the order is known | During descent |
|---|---|---|
| Post-order point (default) | Trace signatures select the cofactor signs | One certified point per indefinite component, O(n⁴(s+1)) denominator bits |
| Common point | Isolate and check simplicity, then decode even the Laurent cofactors at one point | Reuse that point, O(n⁵(s+1)) denominator bits |
| Short · cited | Cited exact real-root routines | Polynomial argument without a sharp operation count |
| Short · trace | Trace forms and rational isolation | Polynomial argument without a sharp operation count |

The default whole proof has 104 entries. **Correctness** still comes before dyadic scheduling. **Runtime** covers the indefinite trial; **Semidefinite** includes the separate cost of insertion. **Passing order** and **Mutation law** retain the two v3 derivations. **Scalar audit** and **Sample audit** are optional formal comparisons on the single-threshold routes. Their proofs are not used to assert a verified rational implementation.

Try [the exact-zero example](index.html#tab=map&goal=zeroquery&read=zeroquery). The slider bisects an interval with integer arithmetic, shows two exact residuals at the same dyadic midpoint, and withholds both answers until the error certificate applies. The decisions concern the irrational root. Only the cache keeps the residuals.

## Using this in the paper

[Guide to the argument](ARITHMETIC.md) · [Cap-free addendum, §§4–5](../manuscript/cap-free/main.pdf) · [Discounted weights and common-point variant](../CACHED-ARITHMETIC.md) · [Existence argument](../proof-map-v3/PASSING.md) · [Geometry](../proof-map-v2/CHANGES.md) · [Separation of correctness from scheduling](../proof-map/SPLIT.md).

The 20 new cards bring the catalog to 176 entries, including 9 external references. It has 58 glossary topics. All 156 prior card IDs remain. The formal explorer links to related mathematics rather than claiming that Lean follows every alternative. The earlier [editorial assessment](../proof-map/review/REPORT.md) concerns its own frozen text, not v4.

## Formal archive

[Audit of 38 endpoints](audit.txt) · [Dependency checks](closure.txt) · [Entry list](roots-v4.txt) · [Independent v3 supplement](Lean/QuiverMutation/Plane/V3.lean)

The snapshot adds 16 modules to v3, stopping at `Free.ScalarAudit` and `Free.OneSample`. With the separate V3 module this gives 141 Plane entry modules. The archive contains 616 project sources, 26,226 local declarations and 6,131 typed external frontier constants, with 111 guide landmarks. All project bodies and type edges are retained, including compiler auxiliaries, private declarations and recursive references. Diagram filters and expansion limits affect presentation, not the full closure export. The archive is not a bundled installation of Lean or Mathlib.

| Formal starting point (under `QuiverMutation.Plane`) | Exact scope |
|---|---|
| `Free.Scalar.all_descents_seven` | Same decision; the **descent charges alone** sum to at most 20000 n⁷(s+1) on the actual component traversal, including failure. This is the new explorer default. |
| `Free.Sample.one_sample` | For an admitted ordered trial, the discrepancy charge for comparison signs at one prescribed rational sample is zero. This does not measure running time. |
| `Free.projected_in_P` | Correctness and a full polynomial bit-weighted charge for the original scheduled Lean driver, not a bound on Python or hardware instructions. |
| `V3.order_complete` | The independent stable-seed proof of the actual selector contract. As in v3, the full driver still uses the original proof. |

The power-four estimate and earlier common-point option are paper arguments. The separate formal width invariant uses the fifth power, componentwise bounds and a counter. Its sign-polynomial list bounds need not produce exactly the same rational number as the paper’s precision estimates. Neither a zero discrepancy meter nor a small descent-only charge establishes the entire sharp arithmetic theorem in Lean.

## Build and check

Use the matching repository revision with the pinned `Lean 4.30.0-rc2`, Mathlib `2f9133abd9b05667d66a6f624311c5f5e6868ab7` and the earlier Plane objects, including `QuiverMutation.Plane.Free.ScalarAudit`, built. Set the project’s absolute `LEAN_PATH` and toolchain `PATH`. Run from this directory with `L` the absolute Lean directory and `W` a fresh work directory:

```bash
python3 capture-v4.py --lib "$L" --work "$W"
python3 verify-closure.py "$W"
KT=/path/to/katex RUSTF=/path/to/rustdoc/static.files python3 build.py "$W"
```

The helper privately compiles the v3 supplement and all eight ledger/sample modules. `--previous /path/to/uncompressed-v3-snapshot` uses incremental extraction with shared-source identity and coverage checks, as used for the release. The builder uses KaTeX's `dist`, fonts and license, the rustdoc typefaces and their licenses, and the sibling v1 HTML for older numeric note migration. The shipped HTML already contains the migration bridge. The working tree may continue to acquire new formalizations; the included sources are the dated snapshot, not a promise that `HEAD` is identical.

```bash
python3 -I -B check-arithmetic.py
for f in orbit transport split; do python3 -I -B check-$f.py; done
# PW = Node Playwright package path; CH = Chromium executable
for f in check check-parts check-reading test-extra check-v2 check-v3 check-v4; do node "$f.cjs"; done
```

The numerical checks use exact arithmetic; the inherited tests also need sibling repository modules. The Chromium tests can run with only the HTML in the current directory, invoking each `.cjs` file by absolute path. They check the 4,224 compatible plans, their reading orders, graph and export behavior, glossary, sampling widget, formal links and plan migration. These checks are not proofs of the algorithms or a blind writing assessment.

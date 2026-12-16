# Mutation-acyclicity proof atlas · v3

[Open the standalone atlas](index.html) · [Read the new mathematical argument](PASSING.md) · [Lean source](Lean/QuiverMutation/Plane/V3.lean) · [Previous edition](../proof-map-v2/index.html)

`index.html` is the complete offline artifact. Open it directly in a current browser with JavaScript enabled. No server or Lean installation is required. The embedded data, fonts and licenses travel with the file. Browser notes and preferences use a v3-specific key. Use Export to save a plan. V1 and v2 plans import with their earlier selector route; Lean notes are translated by declaration name.

## Finding the new results

1. **Outline → Proof order → Passing order → Read route.** The default uses stable seeds, direct adjugate rows, Euler-dual support, and the published period bridge. There are 39 entries with the default presentation choices. Every required mathematical premise has its own ordered link; the geometry argument for eventual signs remains on the route.
2. The route dialog's **Passing-order existence** control compares **Stable seeds · v3** with **Sink reversals · v2**. The earlier sink proof, all earlier cards, the one-chamber and Lean grid mass arguments, and the two fixed-rank alternatives are still available. There are 3,072 combinations across the eight principal routes and eight independent presentation choices. The two prefix-only routes do not establish uniform polynomial time.
3. **Outline → Mutation law.** This separate 40-entry argument derives the intrinsic update of the selected companion, the signed linear move, and the double-arrow chain example. It always uses the stable-seed proof, even when comparing another existence proof in the main route. It is not a hidden dependency of recognition. The extra transport corollary is not formalized.
4. The other four views are **Whole proof**, **Correctness**, **Runtime** and **Semidefinite**. Each part can be read, focused in the graph and exported separately. Optional examples are not logical premises. Read the earlier [mathematical changes](../proof-map-v2/CHANGES.md) and [local-sweep proof](../proof-map-v2/SPLIT.md) for comparison.
5. **Paper map**: arrows point to ingredients. Click a card to read it, its numbered toggle to unfold it, Shift-click to focus, or select **Full map** to expand. The side reader, wide reader, glossary (`G`), search (`/`) and Markdown export use the same data. Closing a glossary topic returns to the proof. The permanent card IDs from both earlier editions are retained.

The default proof-order export has 97 entries. The whole library contains 156 paper entries, including 9 external citations, and 53 glossary topics. This is a working proof guide for preparing the paper, not a claim of independent refereeing. Formal links compare related declarations and do not certify every version of every card.

## Formal snapshot

**Lean explorer → Guide** starts with `QuiverMutation.Plane.V3.order_complete`. It gives the same conclusion as `QuiverMutation.Plane.Laurent.order_complete` for the existing executable selector and every adjugate column. The supplement is separate, compiled and checked against the project; no original solver or formalization was modified. `V3.wall_tail` uses the finite inversion set of a generic chamber, and `V3.positive_solve` uses the two triangular systems. The [checked closure comparison](closure.txt) includes 2,687 local declarations in the new proof vs 3,718 in the older one, counting declarations rather than paper lemmas or runtime. The 14 new axiom checks and nine earlier endpoints in [audit.txt](audit.txt) show only the standard Lean axioms.

The snapshot freezes the 124 v2 Plane entry modules plus the supplemental module, not ongoing unrelated experiments in the checkout. It embeds 600 project sources, 25,836 project declarations and 6,118 external frontier records. Choose **Project refs** or **All references** for definitions and generated helpers; the theorem display initially filters for readability. The formal reader, source viewer and exports retain every project edge, including self-references. External declarations have types and provenance rather than an archive of Mathlib. The guide has 79 landmarks. This is not a standalone Lean installation.

The metered solver theorem `Free.projected_in_P` remains in the archive with the original proof dependency tree. It proves correctness and a polynomial weighted charge for the scheduled algorithm with the grid argument. Neither it nor the new selection theorem verifies Python, an actual machine instruction count, or the optional mutation-law branch.

## Checking and rebuilding

Use the pinned project environment (Lean 4.30.0-rc2, Mathlib 2f9133abd9b05667d66a6f624311c5f5e6868ab7) with the existing Plane modules built and the project's absolute `LEAN_PATH`. The helper makes a separate object overlay in a **fresh** work directory. It does not write compiled files to the project. The file `roots-v2.txt` fixes the entry-module set.

```bash
# L = absolute path to quiver-mutation/lean; W = a fresh temporary directory
python3 capture-v3.py --lib "$L" --work "$W"
python3 verify-closure.py "$W"
# KT contains dist/katex.min.js and LICENSE; RUSTF points at rustdoc static.files.
KT=/path/to/katex RUSTF=/path/to/static.files python3 build.py "$W"
```

With an unchanged, uncompressed v2 extraction, `capture-v3.py --previous /path/to/v2-capture` additionally checks shared source identity and extracts just the new constants. The distributed page used this incremental option. The v1 name-migration table is rebuilt from the sibling original if present. All the note-migration data needed by the browser is embedded in the shipped page.

```bash
# From this directory. The numeric checks use neighboring repository scripts.
python3 -I -B check-transport.py
python3 -I -B check-orbit.py
python3 -I -B check-split.py
# PW = path of Node Playwright module, CH = path of Chromium executable
for c in check check-parts check-reading test-extra check-v2 check-v3; do node "$c.cjs"; done
```

The browser tests were run on a copy containing only the HTML. All 3,072 plan combinations and six part orders were checked. V3-specific tests cover the chosen and alternate selector proofs, the mutation-law diagram, old-plan import, declaration names and the exported Lean closure. The determinant/transport experiments are exact checks on generated systems and are not the justification of the mathematical claims.

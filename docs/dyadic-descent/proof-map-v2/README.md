# Mutation-acyclicity proof atlas · v2

Open **[index.html](index.html)** directly in a current browser with JavaScript enabled. The HTML is the complete portable artifact: TeX rendering, fonts, search, and the compressed Lean snapshot are embedded. A server, the other files here, Lean and network access are not needed to read it. Links to papers use the network only when followed. The Lean data is a snapshot, not a live database.

## Version 2 · mathematical changes

[What changed, with equations](CHANGES.md) · [Original atlas](../proof-map/index.html) · [General sweeps and separate insertion](SPLIT.md)

**Outline → Proof order** now offers **Whole proof**, **Correctness**, **Runtime**, and **Semidefinite**. Read or export any part with its own prerequisites. On a projected route the first part proves termination without dyadic scheduling. Runtime then introduces priorities and epochs. The separate Seven-based semidefinite proof needs only tree signs, not the spectral selector. Optional worked examples and background travel with the reader and Markdown; they are not extra logical graph dependencies. The **Export** dialog continues to export the whole route, while **Export this part** saves just the indicated section.

The default is **One chamber · v2** with **One adjugate · direct**. This is not an abbreviated view. It uses a different derivation of the rows and a single proof of the lower threshold. All original 133 card IDs remain addressable. The spectral-projector argument, v1 single-threshold proof and formal grid argument remain selectable. Use **Full map** for the complete selected mathematical dependency graph. Neither the original proof map nor the existing solver and Lean sources have been edited.

The browser uses separate keys for v2 notes and choices. Importing a v1 plan here restores the projector derivation and translates the frozen v1 Lean note indices by declaration name. V2 notes exports include formal names. The earlier application does not read the new format.

## Reading without the manuscript

Open **Definitions & notation** just below any paper entry’s title, or press **G**. The list starts with the terms for that entry, including the local meanings of symbols. Dotted words in the prose open the relevant definition directly. Press Escape to return to the same place, even inside the full route reader. The **Glossary** (book icon) has 49 topics; type a word, symbol or a name such as `kappa` or `rho` to search across topics. The `/` search also has a Definitions tab.

The proof paragraphs and displays are shared by the side panel, expanded reader and **Outline → Proof order → Read route**. Citations remain statement-only. The Markdown and graph exports include definitions for the chosen route. Familiarity with undergraduate linear algebra and basic mathematical notation is assumed, not access to v6.1.

## Planning a paper

- A downward arrow goes **from a result to an ingredient**. Click a card to read, click its numbered control to unfold, drag or zoom the background, and Shift-click to focus on one subgraph. `F` fits the current graph; `/` searches. The large-reader button is at the right of the reading pane.
- The upper left **route** menu chooses a stopping argument and seven independent presentation choices. It shows the results added and removed before applying. The default is the single-threshold proof with shortcuts via the literature. The Lean grid proof uses the same tests with a different proof of their validity. The two prefix-only paths explicitly change the goal to fixed-rank bounds. They are not proofs of membership in P.
- **Outline → Proof order** gives a prerequisites-first ordering without duplicating a shared ingredient. All sections includes alternative proofs, examples and references outside that route. Export the paper outline as Markdown or the chosen graph as JSON. The separate editable plan export includes route choices and notes. Browser storage for `file:` pages varies; use the editable plan export rather than relying on autosave.
- The 144 entries are a hand-built proof guide to [v6.1](../manuscript/v6.1/), [the short argument](../stop-free/short.tex), [two-threshold and rank-free arguments](../stop-free/projected.tex), [the prefix-only analysis](../stop-free/THRESHOLD-LATTICE.md) and [the earlier induction](../stop-free/PREFIX-GROWTH.md). They include concise proof arguments, not a verbatim manuscript. See [publication notes](../stop-free/PUBLICATION.md) for the citation bridges. Entries for publications give the needed statements in the project's conventions and links, not proofs. Cycles and missing edges are tested structurally, **not** by machine-checking the prose.

## Checking Lean details

- **Lean explorer → Guide** collects 60 entry points with plain-language descriptions. Every local declaration, including private and generated declarations, is searchable by qualified name or type. The full module, including namespace, imports, instances, notation, non-declaration commands and tests, is available from any local card. For a goal use **All dependencies** to filter or download its complete transitive dependency set, including type references, helpers, exact source modules and external statement leaves. Or export the entire snapshot.
- The graph starts with named theorem links for readability. Choose **Project refs** for definitions and generated helpers, **All references** to include direct external references. Large diagrams display a neighborhood with expandable fans; recursion/self references are suppressed in the diagram, not removed from exports. The side panel and full closure do not depend on which diagram filter was chosen. Generated declarations often share a parent command, or have no independent source range. For these inspect the module, with the type and dependency list. Some helper names are compiler-generated and unstable across builds.
- Scope at capture (15 Dec 2026, 21:02 local): **all 124 compiled modules under `QuiverMutation/Plane/`**, including all check files, and every transitive `QuiverMutation` import: 599 module sources, 25,803 local constants. 6,113 additional distinct Core/Std/Mathlib or other external constants at the first external boundary have types only. This is intentionally a superset of each theorem's dependencies, not a count of distinct mathematical theorems or a dump of unrelated projects. The snapshot was checked for unresolved edges. Types are pretty-printed by Lean; the project source, not the pretty printer, is authoritative for original binder syntax. These are declaration references from elaborated types and bodies, not a tactic call graph.
- `QuiverMutation.Plane.Free.projected_in_P` proves correctness and the polynomial weighted charge bound for the uncapped scheduled implementation. `Free.projectedC_cost` gives the sharper constant-times-degree-211 bound. The geometry here uses the grid route. The direct rank-one derivation and one-chamber proof are mathematical alternatives, not separate Lean proofs.
- `QuiverMutation.Plane.Free.components_iff` proves the cap-free solver's correctness: `Free.realGeometry` proves the premise in `Free.iff_of_geometry`. The degree-67 bound and `Plane.direct_in_P` in this snapshot are for the **guarded** bit-tariff implementation. See [COST.md](../lean-plane/COST.md) for the modeling boundary. The mathematical paper is not certified by these links, nor is Python execution. The compiler may implement proof-erased algorithms with different runtime dependencies. A card’s “Related Lean” links are navigational; the formal dependency closure is independent of citation choices in the paper view.

## Regeneration (optional)

Run in the project’s pinned Lean environment, with its imported modules built. From `quiver-mutation/lean` use e.g. `lake build QuiverMutation.Plane.Free.Polynomial QuiverMutation.Plane.Free.Correct QuiverMutation.Plane.Free.Check QuiverMutation.Plane.FreeGame.Check QuiverMutation.Plane.Bit.Check QuiverMutation.Plane.Laurent.Check QuiverMutation.Plane.Check`. Then set `LEAN_PATH` to the output of `lake env printenv LEAN_PATH`, put the pinned `lean` on the `PATH`, set `L=$PWD`, and change to this directory.

```
python3 capture.py --lib "$L" --work /tmp/atlas-capture
# KT: KaTeX package root (dist/, LICENSE), tested with 0.16.22.
# RUSTF: rustdoc static.files directory with FiraSans, SourceSerif4,
# SourceCodePro webfonts and licenses. A local Nix fallback is supported.
KT=/path/to/katex RUSTF=/path/to/static.files python3 build.py /tmp/atlas-capture
# Optional browser QA: PW = Playwright module path, CH = Chromium binary
node check.cjs && node test-extra.cjs && node check-reading.cjs && node check-parts.cjs && node check-v2.cjs
python3 -I -B check-split.py && python3 -I -B check-orbit.py
```

`capture.py` uses `extract.lean` with generated imports. Check its missing/stale list before publication. `refresh.py` only supports incremental updates to a previously captured local tree with unchanged other dependencies. A fresh capture is preferable for releases. Change `paper.txt` to edit math cards: each body line is a paragraph, `> ` marks each proof paragraph, `**…**` marks emphasis, `$…$` is inline math, and `$$…$$` on its own line is a display. `glossary.txt` holds the definition texts and aliases, `context.txt` maps card IDs to ordered glossary keys, and `landmarks.txt` describes Lean landmarks. Regenerate to update the portable HTML. The snapshot is already embedded and does not require retaining the temporary build directory. KaTeX and font notices are embedded in the help panel.


The 1,536 plan combinations give 6,144 part-order checks. The browser QA also compares drawn edges with selected premise lists on all 16 main proof/row pairings. `check-v2.cjs` tests importing a note from the first edition. The optional regeneration of this old-ID table reads the sibling v1 page if present. The distributed HTML already has the table. No external files are needed to open it. `check-orbit.py` uses the adjacent v6.1 checker’s small exact arithmetic routines; run it from this source tree. `v1.sha256` is the read-only baseline for the sibling folder.

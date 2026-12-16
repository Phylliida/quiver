# Accessible v2

User request: accessibility as the goal; separate version. Leave parent draft and original code intact. Start with the reviewed TeX files. Plan: one running example, explain proof obligations first, move technical material out of the first read, integrate the checked shortcuts, respect Python and Lean differences, build & check.

- Created v2 and copied only the TeX. Check dependencies, in particular theorem numbering and downstream references.
- Plan for v2: integer mechanism before spectral theory, defer representation facts until route lemma; split frame/certificate logic. Review anchors, finite branch and examples.
- Structure chosen: frames in §2, integer descent §§3–4, bridge to mutation §5, spectral data and balanced chambers §§6–7 then selection, heights, extension, decision & cost. Inspect dependencies and example derivations.
- Implement front half: proof map and running example, readers can follow height updates before meeting cluster algebras. Remove unused inversion lemma. Split transfer from seeds out of preliminaries; keep route argument in place.
- Fix preview signs from u=-e3. Develop the exact algorithm as operations on a moving list before the guarded specification. Align table and inverse with Example A.
- Edit descent clarity: adjacent update table, numerical triangle labels vs slots, error propagation. Build new spectral route and balanced section.
- Verify integration boundaries: check Perron signs and rotations, critical ordered column statement. Next: §8 selection via sink changes with labelled B fixed. Keep original winding code as implementation subsection.
- Selection: put winding and order classes first; use L for the labelled frame, prove both directions of required sign implication separately. Check direct solve variant compatible on promised inputs.
- §8 integrated. For §9 derive scaling via Lemma coefficients applied to final oriented frame, spell out why numbers to bound do not depend on unknown coordinates, use explicit estimate in Appendix B. Check no stale labels.
- First complete build 51 pages; audit cross-references and equations, ensure reading progression in PDF and no stale material. Baseline intact.
- Add shared worked example for geometric and sink steps: 1→2 with 3 arrows, d=(3+√5)/2, rho=d². Show heights after rotating a source and coordinates after exceptional step. Review finite pivot and raw comparison calculations. Fix coexisting symbols.
- Second pass: verify v2 examples, remove ambiguous notation, double-check selection winding, new spectral variable conventions, and bit caps; plan final standalone build and shareable source bundle.
- Noticed changes needed in §§3–6: distinguish when descent may fail, define obtuse and contacts explicitly. Read pivot and sweep hypotheses, names, proofs in context.
- Worked checks: d=(3+sqrt5)/2, rho=d^2, y+=(d,1), y-=(1,d), u=1 gives balanced source move (d^-5,d^-3)->(d^-1,d^-3), and at sink 2 the columns (e1,-e2) give a switch (1,-d)->(1,3-d) in persistent labels.
- Editorial passes in progress: make abstract self-contained; clarify triangular crossing and distinction between early and final trial. Explain representation theory using an elementary example, directed signs and extension game. Avoid undefined variables in §8.
- Plan to connect Perron geometry, balanced slopes and sink steps with one rank-two example. Separate the sign-test implication and exceptional count; make finite branch lead with game and puzzle, before algebra supporting proof. Mark precision and crosswalk distinctions.
- Second build: 53 pages. Check proof of cap and bounds, identify final readability bottlenecks. Validate examples before packaging.
- Before packaging: separate slope notation and algebraic factor; round and exact error explanations, spell out cap estimates. Move blocked game example to first use, give a non-circular definition of terms. Recheck implementation regression and sink tests.
- Third pass: 54-page build, no TeX diagnostics. Regression 6/6, sinkcheck 480/480. Inspect typeset pages, exact arithmetic of examples and constants, lint pre-pass.
- References clean, no sparse pages. Combined pre-pass finds 85 potential adjacent formula cases, many are lists. Render overview pages in workspace temporarily for visual review and check examples in integer and quadratic ring arithmetic.
- Checked rendered pp. 3, 9, 27. Matrix products, exact triangle trace incl adjugate, rank-four rejection, pivot and rank-two example passed local checks. Last edits: index example sequence for intuition, improve D3 line breaks, remove ambiguity in trial rules, check final PDF.
- Add linked reading paths by topic, split D3 table, clarify final comparison, make the parameter and norm estimates explicit. Prepare reproducible archive and crosswalk in v2/README.md.
- Final packaging: use ragged bottom for page breaks through proofs, verify a clean independent build from the supplied TeX alone. No changes to parent, code or cutoff.
- Final v2: separate 54-page PDF. Independent clean build from 18 sources using Tectonic had identical extracted words. Final log has no unresolved references, missing characters or overfull boxes. Include README in checked source and PDF zip; leave build intermediates outside workspace. New paper arguments not Lean-checked. No claim of external review.

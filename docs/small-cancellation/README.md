# Classical free-product small cancellation (queued, 2026-11-30)

User decision: do this **after** SC stage 3 and the KLR port (backport + explicit seed).

Goal: replace Ol'shanskii's CEP in the prover's 3(r+1)-normal compression with classical C′(1/6) small cancellation
over free products (Lyndon–Schupp Ch. V). The theorem needed: if the relators identifying explicit words of
J = C₂*C₂*C₂ with the generators of K satisfy C′(1/6) over J * K, then K embeds in the quotient.

Plan:
1. Blueprint first (BLUEPRINT-SC.md):
   - choose the diagram model (planar maps vs a combinatorial "pictures" encoding);
   - state van Kampen's lemma and Greendlinger/Strebel curvature over free products;
   - state the embedding theorem and the window-uniqueness certificate (all length-17 cyclic windows distinct ⇒ C′(1/6));
   - audit the prover's 3(r+1) compression (`prover-logs/collatz quiver.txt` §2–3 of the third part,
     `improved-gadget*.txt`);
   - firm up the estimate (current guess 10–25k lines; the risk is in the diagram layer).
2. Formalize; then explicit Collatz (~100 vertices with SC2, ~98 with SC3) and KLR (~124 / ~122) instances.

Out of scope: Ol'shanskii's hyperbolic-group CEP; the 62-vertex periodic-conjugation route (needs CEP in F₂ ⋊ (C₂×C₂),
which is not a free product).

**Blueprint written 2026-11-30: [`BLUEPRINT-SC.md`](BLUEPRINT-SC.md)** (audit: the compression is sound given
LS Cor. V.9.4 for `C₂*C₂*C₂*K`; flags in §1.3; estimate 11–21k lines, diagram layer 7–13k; gate = free-group
Greendlinger first). Numerical check of the window certificate: `window_experiment.py`.

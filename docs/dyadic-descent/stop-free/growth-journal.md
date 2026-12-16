# Prefix-shadow growth investigation (separate from the strengthening). Inspect release proof and algorithm.
Read algorithm; obstruction to polynomiality is tiny positive energy and huge b when small-height prefix forms. Inspect earlier growth work, mass/normalization arguments.
Review round 7-8 previous quantitative bounds for comparison with halving scheduler.
Idea: retroactive validity on any subset that becomes obtuse; active low prefix has obtuse proper suffix wrt priority. Study failure when an entering label destabilizes various prefixes. Need quantify changing J and b.
Inspect relation of J,b over large prefix and geometric inequality. Key technical challenge: many frozen zero roots with unbounded interactions allow arbitrary growth? analyze zero subsystem and prefix coherence.
Seek lower bound on heights via cluster charging avoiding recursive multiplication across scales. Positive-height relative columns controlled by product of height decreases; zeros can resonate? inspect previous proof of product control.
- New idea: *first creation of a global gap* within a prefix. From a start with log-size S, algebraic floor for all current heights. Until first height below H/2^d, highest intact by energy/path. First gap yields a smaller fixed-span prefix but may change membership later. Need forest of splits with high events. Normalize frozen reflections before sizes.
- Side proof: induction on k free labels (n−k ≥ t at final). Until k fall below t/3 use k−1 hypothesis. Next step magnitudes Liouville. Then fixed prefix with max floor and reduce to k−1 at tinier threshold. Need linear total-coordinate propagation for frozen strata.
- Confirmed normalized positive norm bound r³ at division / flip / stationary. Draft fixed-rank theorem with recursion C(k) ≤ poly(n)*C(k−1)^2 and at most n freezes; F(n) ≤ (n+2)^{O(n2^n)}.

Independent review by elicitiditis-1530: no substantive objection. Added explicit failed-trial Euler restriction argument and simplified F(n) to (n+2)^{O(2^n)}. Side result is not Lean-verified.
- Review collaborator’s new THRESHOLD-LATTICE proof, especially large/large divisions, minor products and successive-scale order.

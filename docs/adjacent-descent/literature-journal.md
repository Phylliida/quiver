# Literature journal (correct-descent research task)

Started 2026-11-21. Goal: principled "correct descent" (terminating on every input; ends at Pi on
mutation-acyclic best-class inputs; ideally fast). Output: LITERATURE.md. Scripts: lit/.

## Log
- [1] Created journal. Next: read background docs (acyclicity.tex, PROOF.md, TERMINATION.md,
  TERMINATION-PROOF.md, user sage impl, dataset README).
- [2] Read acyclicity.tex key sections (descent, nostuck, Dyer, Lorentzian termination prop,
  depth thm, Conjecture UG / numbers game appendix) and PROOF.md. Next: TERMINATION.md.
- [3] Read TERMINATION.md fully (Thm 1 finite window; Props 2.2 pair, 2.3 triple K>0, 2.5 K=0 Euclid;
  Thm 5.1 structure; D/D'/D''/E; repair suggestion: quotient by V). Next: TERMINATION-PROOF.md.
- [4] Read TERMINATION-PROOF.md, user sage, dataset README, CAP.md/EVASION.md summaries.
  Initial theory notes (before lit search):
  * Candidate P1 "rational chamber beacon": replace psi by rational f in the open chamber of psi.
    Termination on EVERY input by integrality (sum of integer heights drops >=1 per move, any rule).
    Case A: f in chamber => f generic, Inv(f)=empty rel. Pi => nostuck + Dyer => end = Pi_psi.
    Weak point: needs precision bound (a priori from paper lemmas) for NO-soundness of stalls.
  * Sub-configuration principle: in Case A every subset S of a state generates reflection subgroup
    W_S with canonical simple system Xi in P_psi, psi in fundamental chamber of (W_S,Xi) => finite
    window for every subset. In an infinite run with |Z|>=2 the late Z-configuration has an infinite
    window => "local consistency" detectors (Tri, R1, R3, BBH triple test) are sound; completeness =
    recursion on rank.
  * psi-stuck pair (two roots in P_psi, positive pairing, no admissible move) is a sound NO
    certificate in Case A at generic psi (Lemma nostuck), independent of adjacency.
  Next: literature search (WebSearch/WebFetch).
- [5] Created scratchpad/litpapers (downloads) and docs/adjacent-descent/lit (scripts).
  Lit search 1: de Thanhoffer de Volcsey - Van den Bergh (length-4 Markov analogue); Bondal
  symplectic groupoid.
- [6] CHECKED dTdV-VdB arXiv:1607.04246 (pdf text in scratchpad/litpapers/dtvdb): exceptional bases
  of (K,<,>) with upper unitriangular Gram; signed braid group acts; Bondal's equations for rank 4
  (unipotent Serre s); Theorem A classifies orbits. KEY TOOL (S6.3): integer complexity
  M(v_1..v_n) = sum |r(v_i)|, r = rank functional (integer-valued, s-invariant); Lemma 6.3.1 [Rud88]:
  for an exceptional pair with r>0 and (w~-v~)^2<0, (w~-v~,eta)<0, one of the two mutations lowers M
  (=exact analogue of our Lemma nostuck with an INTEGRAL beacon). Minimal forms Lemma 6.5.1 by
  minimizing M (values in N => terminates). Supports candidate P1 (integral beacon).
  Next: Rudakov 1988 / Gorodentsev-Rudakov; Cecotti-Vafa; Dubrovin.
- [7] PAUSED by orchestrator (2026-11-21). STATUS:
  * Read all background; LITERATURE.md NOT yet written; no experiments run; lit/ is empty.
  * Checked: dTdV-VdB arXiv:1607.04246 S6.3 reduces exceptional bases by the INTEGER potential
    sum|r(v_i)| (r = rank functional), via Rudakov's Lemma 6.3.1 [Rud88], which is our Lemma nostuck
    with an integral beacon. Cecotti-Vafa (hep-th/9211097) located but not read.
  * Lead (P1, proof sketched in [4]): rational/integral beacon f in psi's open chamber. Any rule halts on
    EVERY input (heights in (1/D)Z, sum drops >= 1/D per move). YES/best class: end = Pi_psi (nostuck+Dyer).
    An obtuse end with exact psi>0 equals Pi_psi; NO at a stall needs a precision bound or a certificate
    (Tri / BBH triple test, R1, R3, psi-stuck pair, all sound in Case A). Pair with ACCEL macro-moves.
  * Next: test P1 on D, D', E, A, C, U8 and data_200 (min digits that still give Pi; NO step counts);
    BBH triple test as a detector; read Cecotti-Vafa, Dubrovin, Hubery-Krause, BDSW, Eriksson, Dyer.

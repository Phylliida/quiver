# Plan: canonical companions (track 2) and skew-symmetrizable P-time (track 3), 2026-11-29

Sources: `spth.tex` (Neville–Thomas; notes in `docs/spth-notes.md`), `docs/mutation-equivalence/`, the Lean
decider (`DecideFinal.lean`, `mutationAcyclic_in_P`).

---

## Track 2: canonical companions and the braid-orbit question

**Goal.** Add a canonical-forms section to the mutation-equivalence paper, and settle (or give strong evidence
on) whether, for acyclic `B`, the signed braid orbit of the companion `U_B` determines the mutation class.

### 2.1 Dictionary and canonical form (paper only, small)
* **Rotation = proper mutation at a source.** Take a connected acyclic upper-labelled `R`. Vertex 1 is a
  source, so `(+)₁` holds with `j = n`. Neville–Thomas Thm "proper mutation braid group" then gives
  `U_{μ₁R} = ρ_n σ_{n−1}⋯σ_1 U_R`, a cyclic shift followed by one sign.
* **Theorem (canonical companion).** Let `B` be connected, wild and mutation-acyclic (skew-symmetric).
  * The companions of its slope references form one orbit of `⟨ρ_nσ_{n−1}⋯σ_1⟩`, up to relabelling, with at
    most `n` members.
  * One member is computable in polynomial time.
* **Fully canonical form.** Fixing the labelling as well needs a canonical labelling of a weighted digraph:
  quasi-polynomial (Babai 2019 canonical forms), and GI-hard by our lower bound. State it that way.
* **Finite/affine components.** Trees are canonical up to relabelling. `Ã_n` cycles are canonical by
  `{p, q}`.
* **Deliverable:** a section in `PAPER-DRAFT.md`, plus one paragraph that answers the remark on l.993 of the
  NT paper.

### 2.2 Braid orbit vs mutation class (experiment, then proof attempt)
* **Question.** For acyclic `B₀, B₀′` (skew-symmetric first), does `U_{B₀′} ∈ (signed braid orbit of U_{B₀})`,
  up to relabelling, imply `B₀ ~ B₀′`?
  * The converse holds (NT, Thm "proper mutation class is in braid orbit").
  * For acyclic inputs, mutation equivalence = reflection equivalence (CK), which is easy to test at small `n`:
    same weighted graph, and flip class.
* **Rank 3.** Signed braid orbits of `3×3` unipotent matrices are Markov-type triple orbits under Vieta moves
  and signs. Check by reduction theory whether two non-equivalent acyclic triples can share an orbit. Expected
  answer: no. Small script, plus a short argument.
* **Rank 4–5.** Run a bounded BFS on the signed braid orbit of `U_{B₀}` (cap entries at `E`), and record every
  companion of acyclic type up to signs, cyclic shift and relabelling.
  * Report any `B₀′ ≁ B₀`. That would be a counterexample: the orbit is strictly coarser, which is interesting
    for Scott.
  * Otherwise, record the evidence and the bound reached.
* **Proof idea if no counterexample shows up.**
  * A complete exceptional sequence `X` in `D^b(A)` with acyclic-type Gram matrix should, after shifts, be the
    simples of a hereditary heart. Then `D^b(A) ≅ D^b(kQ′)`, so `Q ~ Q′` by reflections (Happel), so `B₀ ~ B₀′`.
  * Risk: Ext in degree `≥ 3` with the right parity. The experiment should look for exactly that.
* **Deliverable:** `docs/mutation-equivalence/BRAID-ORBIT.md` (scripts in `docs/mutation-equivalence/braid/`),
  plus a sentence for Scott.

---

## Track 3: mutation-acyclicity of skew-symmetrizable matrices is in P

**Goal.** Theorem: for a skew-symmetrizable integer matrix `B` (with symmetrizer `D`), mutation-acyclicity is
decidable in time polynomial in `n` and the bit size. First as a written proof plus a working Python decider.
Lean comes later, only if it fits (see 3.4).

**Not a shortcut.** Unfolding to a skew-symmetric matrix does not give a polynomial reduction:
* the unfolding can have size about `lcm(d_i)`, which is exponential;
* not every matrix has an unfolding;
* "unfolding is mutation-acyclic ⇒ `B` is" is unclear.

Unfolding is still useful as a test oracle where it exists.

### 3.1 Audit (me; output `docs/skew-symmetrizable/AUDIT.md`)
Classify every ingredient of the `decidePoly` correctness chain as one of:
* **(G)** generic: holds verbatim, `D` only bookkeeping;
* **(S)** needs a symmetrized restatement, with the proof unchanged in substance;
* **(N)** needs new math;
* **(L)** needs a literature input.

Expected:
| Ingredient | Expected class | Note |
|---|---|---|
| mutation formula, components, closure, cost bookkeeping | G | the formula is already the skew-symmetrizable one; `D` is preserved |
| entry/bit bounds | G | `d_i/d_j = |b_ji/b_ij|`, so `log d ≤ poly` |
| UNIT branch: Seven's admissible quasi-Cartan companions, uniqueness up to signs, finite/affine recognition | S/L | Seven and BGZ work for skew-symmetrizable; companions are symmetrizable `A` with `|a_ij| = |b_ij|`, and the form is `DA` |
| blocking cycles, `RadAt`, pivot companion `Dmat`, `DForm` | S | isotropic vectors for `DA` |
| order selection `Λ(B)`, Theorem P / `neville_fn` | L | **NT main theorem** (totally linearly proper, ≤ n orders up to wiggles) |
| certificates (Speyer–Thomas quiver `Q_Γ`), `B^t` from `U_t` | L | **NT Thm "main"** (c-vectors = non-crossing exceptional sequence, `U_t = C_tᵀU₀C_t`, `D` on the diagonal) |
| spectral data: Perron root `ρ > 1` of the Coxeter/cosquare, simplicity, eigenvectors `v±` | S | `C_U = U^{−T}U` is rational, similar to `W^{−T}W` with `W = D^{−1/2}UD^{−1/2}`; Perron–Frobenius for species (Dlab–Ringel); McMullen covers symmetrizable |
| pattern lemma (non-PSD witness, weights ≤ 231), spectral gap `ρ ≥ 1 + 1/231` | N | the witness must be redone for `DA` (diagonal `2d_i`); constants may depend on `max d` polynomially; check that the gap stays `1/poly` |
| ACCEL-R on roots: heights, thick steps, Euclidean macro (dihedral closed form), PD/affine macros | S/N | reflections `x − a_{βx}β` with a non-symmetric Cartan; rank-2 infinite dihedral needs `a_12a_21 ≥ 4`; the affine pairs are `(1,4)` and `(2,2)`; the PD play bound needs a symmetrizable version |
| root test (`RootTest*`, norm-2 precheck) | N | real roots of symmetrizable systems: `(β,β) = 2d_i` for some `i`, plus integrality of `2(β,x)/(β,β)`, plus the existing descent |
| cost exponent | G | expect the same order |

### 3.2 Python prototype (me; `mutation_acyclic_ss.py`, a copy, not an edit of existing files)
* Extend the practical decider to skew-symmetrizable input (symmetrizer computed from `B`).
* **Test oracles:**
  * rank 2: always YES;
  * rank 3: Akagi's exact Markov-constant criterion (arXiv 2411.07083, cited by NT);
  * finite-mutation-type classes: FST Table 6.3 and NT §7 record which are acyclic;
  * bounded BFS of the mutation class (YES when an acyclic member is found);
  * unfoldings, where they exist, through our skew-symmetric decider.
* **Deliverable:** a differential test report, plus the list of steps that broke (feeds 3.1).

### 3.3 Written proof (me; `docs/skew-symmetrizable/PROOF.md`)
* Go through the (S) and (N) items in the order of the audit. The hard ones are expected to be the pattern lemma
  and gap, the symmetrizable ACCEL-R macro bounds, and the root test.
* If one of them resists, I write a self-contained prover prompt for that single item. Optional: the user
  decides, since prover runs are expensive.
* State the final theorem with its exponent.

### 3.4 Lean (later, optional; needs a separate decision)
* Scale: about 200 of the 207 Lean files use `IsSkew`.
* Route: carry a symmetrizer `d : Fin n → ℕ+` through the definitions, keeping the skew-symmetric case as
  `d ≡ 1` so existing theorems become corollaries.
* This is a multi-week helper project. Decide after 3.3, once we know how much is (S) versus (N).

---

## Order and resources
1. 2.1, since it's small and mostly writing.
2. 3.1 audit, run in parallel with 2.2 rank 3.
3. 3.2 Python prototype and differential tests.
4. 2.2 rank 4–5 search.
5. 3.3 written proof.
6. Decide on 3.4.

One helper at a time (it is currently on task (3): CAP M0 plus Tier 2 rules). Tracks 2 and 3 up to 3.3 are my own
work: no helper and no prover unless the user asks.

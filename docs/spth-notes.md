# Notes on Neville–Thomas, *A skew-symmetrizable extension of the theory of cyclically ordered quivers* (`spth.tex`, read 2026-11-29)

Shared with permission. Line numbers refer to `spth.tex`.

## Summary of the paper
* **Companion.** Each linearly ordered skew-symmetrizable `(B, ≺)` gets an upper triangular companion `U_B`: the
  diagonal is `D`, and the entry `(i,j)` for `i ≺ j` is `−d_i b_ij`. This makes `DB = U^T − U`. It is the Gram matrix
  of the exceptional sequence `(e_1, …, e_n)` in the Hubery–Krause bilinear lattice `Γ_B`.
* **Braid action.** Proper mutation acts on `U_B` as a signed braid word: `U_{μ⁺_{i_k}B} = ρ_j σ_{j−1}⋯σ_k(U_B)`.
  Wiggles act as `σ_k`, and cyclic shifts as `σ_{n−1}⋯σ_1`.
  * So the braid orbit, the integral congruence class, the integral similarity class of the cosquare
    `C_U = U^{−T}U`, the Alexander polynomial `Δ(t) = det(tI − C_U)` and the Markov invariant `M_B = n − Tr C_U` are
    all proper-mutation invariants.
* **Main theorem (Thm `acyclic totally proper`, l.1734).** Every mutation-acyclic skew-symmetrizable `B` is totally
  *linearly* proper: no cyclic shifts are ever needed. The proof reproves Speyer–Thomas.
  * The c-vectors at each seed are the classes of a non-crossing exceptional sequence.
  * Mutation at a green vertex is "braid `X_i` right past `J_3(i)`, then shift". The braid word is exactly the
    proper-mutation word.
  * Linear orders come in wiggle classes (Cor. l.1832).
* **Other results.**
  * Folding: global folding preserves total properness, which gives a second proof via Demonet unfoldings.
  * The four exceptional finite-mutation-type classes are totally proper, by computation.
  * Proper `3×3` implies totally proper.
  * Mutation-acyclic implies vortex-free, and `M_B ≥ 0`.
  * There are finitely many braid orbits with fixed `M_B` and `D`.

## Relevance to our work

1. **Our Lean `neville_fn` is the skew-symmetric case of their main theorem.**
   * `ProperOrders.lean` / `SevenCycles.lean` say that for a seed `t` of acyclic `Q₀`, some order making
     `U_t = C_tᵀU₀C_t` unitriangular lies in `Λ(B^t)`. It is proved by Seven's chordless-cycle argument with signs,
     not by categorification.
   * Their version has `U_t = C_tᵀU₀C_t` upper triangular with diagonal `D`. This is the same statement with `D`
     on the diagonal.
   * **Possible deliverable for Scott:** a Lean proof of their main theorem, by generalizing our Lean proof. Seven's
     admissible quasi-Cartan companions were originally defined for skew-symmetrizable matrices, so the argument
     may extend. This needs a scoping pass first.
2. **Extending `mutationAcyclic_in_P` to skew-symmetrizable matrices.**
   * Their theorem supplies the structural input that our wild branch uses: c-vectors form non-crossing exceptional
     sequences, `B^t` is recovered from `U_t`, and `Λ` has at most `n` linear orders up to wiggles.
   * What would change:
     * `IsSkew` becomes skew-symmetrizable with `D`;
     * the companion is non-unipotent;
     * the cosquare/Coxeter matrix is rational;
     * spectral data comes from the symmetrized `W_B = D^{−1/2}U_BD^{−1/2}` (their Example `HM eg`);
     * root tests are for symmetrizable GCMs.
   * Kac–Moody theory and McMullen's bound cover the symmetrizable case. Scoping needed.
3. **Mutation-equivalence paper (`docs/mutation-equivalence/`).**
   * **Their open point (l.993):** "We do not know of any algorithms or canonical representatives of the signed
     braid group orbit of an upper triangular matrix."
   * **What our results give.** For connected wild mutation-acyclic skew-symmetric `B`, the slope references are
     canonical up to rotation and relabelling and computable in polynomial time (`SLOPEREF-PROOF.md`).
   * **Rotations in their language.** A rotation reflects a source of an acyclic upper-labelled `R`. By their
     Thm `proper mutation braid group` (l.915), with `(+)` at the first vertex and `j = n`, it acts on the companion
     as `ρ_n σ_{n−1}⋯σ_1`: a cyclic shift followed by one sign. So **the mutation class has a canonical companion up
     to cyclic shift, sign and relabelling.**
   * Mutation equivalence for such inputs is GI-equivalent (`PAPER-DRAFT.md`).
   * **Caveat.** This decides mutation equivalence, which is finer than braid-orbit equality. A braid orbit contains
     companions of all complete exceptional sequences, not only of seeds.
   * **Question for Scott:** for acyclic `B`, does the braid orbit of `U_B` determine the mutation class? It does if
     every exceptional sequence in the orbit is braid-equivalent, up to signs, to a non-crossing one of the same
     class. That seems unlikely in general.
   * The paper's invariants could be cited in our paper as fast necessary tests.
4. **Practical decider.**
   * **Cheap necessary tests now hold for skew-symmetrizable inputs:** `Λ(B) ≠ ∅` (LP candidate cyclic order plus
     properness), vortex-free, `M_B ≥ 0` (`≥ n−1` when connected and skew-symmetric).
   * `mutation_acyclic.py` already uses `Λ(B) = ∅ ⇒ NO` (l.1344).
   * **In Lean, `Λ(B) = ∅ ⇒ NO` already follows from Theorem P,** so it could be a cheap early exit in
     `decidePoly`. It does not catch the Markov quiver: `M = 4` there, and it is totally proper.
5. **Descent (speculative).** c-vector mutations are braid moves on non-crossing exceptional sequences. The DESCENT
   abstraction forgets the order and the one-sided Euler form. The `J_1…J_4` structure (Lemma l.1760: `J_1 ⊔ J_3`
   are out-arrows, `J_2 ⊔ J_4` are in-arrows) is extra information that ACCEL-R does not use.

## Small issues to pass on (checked)

| Place | Issue |
|---|---|
| l.2020, `B_n`/`C_n` example | `Δ(t) = tⁿ + (−1)ⁿ`, not `tⁿ − 1`. For example `B₂ = C(1,2)` gives `(t−1)² + 2t = t² + 1` by their own `C(a,b)` formula. Computed from the displayed companions for `n = 2..6`. `F₄` and `G₂` are correct. |
| l.717, Lemma `run of sigmas ExceptionalSeq` | It should read `v_i′ = v_i + b_ki v_k` with `−b_ki = 2⦃v_k,v_i⦄/⦃v_k,v_k⦄` (denominator `v_k`, not `v_i`). Check: their Example `braiding seqs of roots` has `σ₂(e₁,e₂,e₃) = (e₁, e₃ + 8e₂, e₂)` with `b₂₃ = 8`. |
| l.747, Lemma `run of sigmas U` | `F(k,j)_ki = −b_ki`, but Example `run of sigmas` (`(I+F(1,2))ᵀ` has entry `+1 = b₁₂`) and the matrix `G` in Prop `cyclic shifts` (first column `b₁₂,…,b₁ₙ`) use `+b_ki`. The proof of the main theorem (l.~1885) repeats `−b_ki`. Probably a sign convention to unify. |
| l.1861 (main proof), l.1661 (Example `companion`) | For `X_i ∈ mod A`, mutation should give `Σ⁻¹X_i`, not `ΣX_i`. Non-crossing requires `mod A ∪ Σ⁻¹(mod A)`, and with `Σ(X)_i = X_{i+1}` the object `ΣS₂` lies in `Σ(mod A)`. The earlier commented-out version (l.~1695) has `Σ⁻¹`, and there is an open `\cS` note about directions. |
| l.1855 | `[X_k^t] = c_i^t` should be `c_k^t`. |
| l.1842 | "simple undirected (acyclic) graph `K(B^{t₀})`" should be "directed". |
| l.559, l.562 | Braid relations: `σ_iσ_j = σ_jσ_i` for `|i−j| ≥ 2` (not `> 2`). `ρ_iσ_j = σ_jρ_i` for `j ∉ {i−1, i}` (this includes `j = i+1`). |
| l.161 | "only nonzero entries are in the `k`th row, where `F_ik = max(0, εb_ik)`": the indices should be `F_ki`, or "`k`th column". |
| l.2060, 2072, 2087 | `μ_o = μ_{i₁}∘μ_{i_k}` is missing `⋯`. `μ_{J_1}` should be `μ_{o_1}`. `μ⁺_{i_i}` should be `μ⁺_{i₁}`. |
| l.1138 | Stray `x` after the displayed matrix. |
| l.43, l.86 | "these invariants becomes"; "was discovered by in". |
| Thm l.2302 | "orbits of exceptional sequences from a finite dimensional path algebra": since one algebra has a single orbit, presumably "from finite dimensional hereditary algebras of rank `n`" is meant. |

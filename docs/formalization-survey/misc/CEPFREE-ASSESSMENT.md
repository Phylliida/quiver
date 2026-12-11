# Assessment: can the (r+3)-norm presentation theorem be proved without the CEP? (agent MISC3, 2026-12-11)

**Short answer: yes. It is already proved without the CEP, in Lean, with standard axioms only.** The norm route
did this on 2026-12-01 (milestone N2, `docs/size-reduction/journal-NORM.md`), and its corollaries already supply the
verified 56/54 (Collatz), 64/62 (KLR) and 40/38 (Ren) undecidable quivers. So the queue item "CEP-free (r+3)-norm
theorem" (OPEN-PROBLEMS row "in progress", REPORT §3 item 8, QUEUE row MISC) is **stale**.

MISC3 added one small file that removes the last hypothesis for presentations on at most 5 generators. The only CEP
use left in the project is in a different theorem, the 35-vertex selector route (§4). §4 gives a proposed CEP-free
route for it, with its exact gaps; that route is **not proved**.

## 1. The theorem and where it is proved

**Setting** (`NORM-ROUTE-BRIEF.md`):
- F = F(T, G) is free, and θ inverts both letters. Write N(w) = θ(w)w, a = G, c = TGT⁻¹ and d = T⁻¹GT.
- κ : F(c, d) → F is the substitution c ↦ TGT⁻¹, d ↦ T⁻¹GT.
- For a presentation ⟨y₁..y_k | R₁..R_r⟩ and certificate words ξ, the words h live in R = ⟨cd, dc⟩. Here
  `hFn ξ` twists the generators: x ↦ ξ_x and y_j ↦ ξ_j ξ_x⁻¹. Then q_i = κ(R_i(h)) and z_u = κ([h_x, u(h)]).

**(r+3)-norm theorem.** u = 1 in U ⟺ z_u ∈ ⟨⟨N(T⁴G), N(acd), N(adc), N(q_1T), …, N(q_rT)⟩⟩.

| statement | Lean | file |
|---|---|---|
| the theorem, assuming a window certificate `WinHyp (hh (hJn ξ)) n L` and reduced words | `NormRoute.normThm` | `NormRoute/NormFwd.lean:323` |
| forward direction (no hypothesis) | `NormRoute.norm_fwd` | `NormRoute/NormFwd.lean:308` |
| reverse direction | `NormRoute.norm_rev` | `NormRoute/NormRev.lean:293` |
| **the CEP replacement**: σ-symmetric explicit embedding | `NormRoute.symm_twist_mem_iff` | `NormRoute/SymCEP.lean:209` |
| the underlying C′(1/6) window lemma for J₀ = C₂*C₂*C₂ | `SmallCancel.Embed.subst_mem_iff` | `SmallCancel/Embed.lean:139` |
| certificates | `winHyp_col` (k+1 = 6), `winHyp_klrN` (4), `winHyp_renN` (3) | `NormRoute/Cert.lean`, `Ren/QuiverN.lean` |
| **new: unconditional for k ≤ 5, with exactly the r + 3 norms** | `CMatDichotomy.normThm_le5` | `CMatDichotomy/CEPFree.lean` |

The Lean list `TLN` also contains T and G. Their norms are trivial (θ(T)T = 1), and `nsubJ_TLN_eq` shows that the
normal closure is the same as for the r + 3 genuine norms `TL3`. All of these depend only on `[propext,
Classical.choice, Quot.sound]` (`CMatDichotomy/CheckAxioms.lean`).

## 2. How the CEP was removed (proof outline of what is formalized)

1. **Forward** (elementary, `norm_fwd`).
   - N(T⁴G) = 1 is equivalent to [T⁴, G] = 1, and N(acd) = N(adc) = 1 give [a, cd] = [a, dc] = 1.
   - Conjugating by T² gives [L, R] = 1 with L = ⟨a, b⟩.
   - η = Int(T)∘θ maps R into L, so N(qT) = 1 makes q central in R.
   - So u = 1 ⇒ ũ ∈ ⟨⟨q_i⟩⟩ commutes with h_x ⇒ z_u = 1.
2. **Reverse** (`norm_rev`). Map F onto the auxiliary group (C × C) ⋊ ℤ, where C = J₀/⟨⟨ψ(R) ∪ σψ(R)⟩⟩ and
   ψ = subst(h) ∘ twist.
   - The generator acts by (x, y) ↦ (σy, x). σ is the letter swap s₁ ↔ s₂ of J₀ = ⟨s₀, s₁, s₂⟩, which realises
     F(c, d) ⋊ ⟨ι⟩.
   - Every norm relator dies (`N_le_ker`), and z_u ↦ (1, ψ[x, u]).
   - Ol'shanskii's CEP was needed only to embed U * ⟨x⟩ in C. `symm_twist_mem_iff` replaces it:
     ψ(w) ∈ ⟨⟨ψR ∪ σψR⟩⟩_{J₀} ⟺ w ∈ ⟨⟨R⟩⟩.
   - Proof of `symm_twist_mem_iff`: apply the free-product C′(1/6) window lemma to the σ-closed family hh(h), whose
     2(k+1) words are identified with two copies of K = U * ⟨x⟩. The θ-symmetry is handled the same way as in
     Theorem J.
   - The twist keeps every identified generator nontrivial, which the window lemma needs.
3. **Certificate.** Six XY-words (n = 146, L = 23) have pairwise distinct cyclic windows across the σ-closed family
   and its inverses (`decide +kernel` on a sorted list of window codes). Any subfamily inherits the certificate:
   `winHyp_comp` (new).

## 3. What is proved vs not (precise)

- **Proved (Lean, unconditional):**
  - the CEP-free (r+3)-norm theorem for every presentation on k ≤ 5 generators with any number r of relators
    (`normThm_le5`);
  - for any k, given a window certificate for k + 1 words (`normThm`).
  - Every application (Collatz k = 5, KLR k = 3, Ren k = 2) is covered.
- **Not formalized, and not used by the pipeline:**
  - (a) A uniform certificate family for every k. `normThm` holds for all k, but its hypothesis `WinHyp` has been
    discharged only for k + 1 ≤ 6. Proving it for all k needs a parametric family of reduced XY-words, with a
    general proof that the windows are distinct (combinatorics on words; not attempted).
  - (b) The prover's variant with z_u² instead of z_u. Its reverse direction would also need [x, u]² ≠ 1 in U * ⟨x⟩
    for u ≠ 1, a free-product normal-form fact that is not formalized here. The SC2/stage-3 layers consume z_u, so
    (b) is not needed.

## 4. The remaining CEP use: the 35-vertex route (`PROVER-PROMPT-CEPFREE-35.md`, OPEN-PROBLEMS row 24)

This is a **different theorem** (★):
- Setting: F₀ = F/⟨⟨G²⟩⟩ = ℤ * C₂ and H = ⟨G₋₁, G₀, G₁⟩ ≅ J₀.
- Helpers g_i = R̃_i with constraints θ(g_i)g_i = 1 and [g_i, G_j] = 1.
- Claim: u = 1 ⟺ z_u² ∈ N.

The prompt's suggested route works in F₀ * K * K′. The normal closure in F₀ involves **all** T-shifts of the
relators, which gives an infinite free product ∗_{j∈ℤ} C₂. **Proposed reduction to the formalized setting (MISC3; a
proof sketch, not a result):**

- **Quotient by T³.** C₃ * C₂ ≅ J₀ ⋊ C₃, since the kernel of C₃ * C₂ → C₃ is the free product of the three
  conjugates of C₂. Under this isomorphism:
  - G₋₁, G₀, G₁ ↦ s₂, s₀, s₁, so H maps isomorphically onto J₀;
  - T acts as the 3-cycle ρ of the letters;
  - θ acts as σ, because θ(G_j) = G_{−j}.
  - So ⟨ρ, σ⟩ = S₃ acts on J₀ by all letter permutations.
- **Evaluation.** Map F → (J₀/⟨⟨S⟩⟩) ⋊ ℤ by T ↦ t (acting as ρ) and G ↦ s₀, where S = {πψ(R_i) : π ∈ S₃}.
  - This kills G², θ(g_i)g_i (image σψ(R_i)) and [g_i, G_j]. So E = F/N surjects onto it, with z_u ↦ ψ([x, u]).
- **Embedding.** Apply the window lemma to the **S₃-closed** family: 6(k+1) words, 18 for Ren's k = 2, identified
  with six copies of K. Then K embeds in J₀/⟨⟨S⟩⟩, so z_u² ≠ 1 when u ≠ 1, given (b) above.
- **Forward.** As in the prompt: each R̃_i commutes with H in E, and ℓ_j, x ∈ H.
- **Exact gaps:**
  - (G1) a 6-copy version of `symm_twist_mem_iff` (adapt `SymCEP.lean`: two copies become an S₃-orbit);
  - (G2) a `decide +kernel` certificate for an S₃-closed family. Numerically, `misc/scripts/s3_window_search.py`
    finds W = 3 base words with all 36(n+1) windows distinct at n = 90, L = 14 and at n = 102, L = 16. n = 78,
    L = 12 was not reached. These numbers are evidence only.
  - (G3) the free-product fact (b): [x, u] has infinite order, or at least order ≠ 2, in U * ⟨x⟩;
  - (G4) the elementary forward direction and the evaluation map in Lean.
  - Even with (★), the 35-vertex quiver also needs the **selector soundness audit**, which this route does not
    touch.
  - The twisted ℓ_j = h_j h_x⁻¹ have length about 2n ≈ 180, above the prompt's "50–110" wish; this affects quiver
    entry sizes, not correctness.

## 5. Proposed doc updates (coordinator)

- OPEN-PROBLEMS row "CEP-free (r+3)-norm theorem (in progress …)": mark **done** (`NormRoute.normThm`, 2026-12-01;
  `CMatDichotomy.normThm_le5`, unconditional for k ≤ 5). The quoted figures "Collatz 60, KLR 68, Ren 44" are
  superseded by 56/54, 64/62 and 40/38.
- REPORT §3 item 8, bullet "the CEP-free (r+3)-norm theorem": done. Item 7 and V35 "blocked on the CEP-free
  version": that refers to (★) of §4, which is still open.

# Prover prompt: positive isotopy of the braids of link-equivalent scannable algebraic divides

This prompt is self-contained.
* **[cited]** marks a published theorem you may use as stated.
* **[proved]** marks a statement whose proof is complete (machine-checked); use it freely.

## 0. The task

**Prove Conjecture P (§2)** (Fomin–Pylyavskyy–Shustin–Thurston, *Morsifications and mutations*, J. LMS 2022,
Conjecture 13.2).

**Only a complete proof is wanted**, for all link-equivalent scannable algebraic divides, with any numbers of strands.

**Not wanted:**
* the minimal-index case only, the irreducible case only, quasi-homogeneous singularities only, or other subfamilies;
* numerical or computer evidence;
* reformulations, or descriptions of where an argument stops.

If an approach leaves a case open, keep working on that case, then write up the complete argument.

**Why it matters.** [proved] If D₁, D₂ are scannable divides whose braids β(D₁), β(D₂) are positive-isotopic, then
their A'Campo–Gusein-Zade quivers are mutation equivalent. Conjecture P therefore gives "same topological type ⇒
mutation-equivalent quivers" (one direction of the FPST main conjecture) for all scannable algebraic divides.

## 1. Definitions

**1.1 Divides and links.** A *divide* D is the image of a generic immersion of finitely many closed intervals and
circles into the closed unit disk 𝔻 ⊂ ℝ², with interval endpoints on ∂𝔻 and only transverse double points.
Its *link* (A'Campo) is L(D) = {(x, u) ∈ T𝔻 = ℝ²×ℝ² : x ∈ D, u ∈ T_xD, |x|² + |u|² = 1} ⊂ S³. Divides are
*link equivalent* if their links are isotopic in S³. A divide is *algebraic* if it is the real zero set, inside a
Milnor disk, of a real morsification of a real isolated plane curve singularity (a real deformation f_t, t > 0 small,
all of whose critical points are real nondegenerate, with critical values 0 at the saddles); then L(D) is the link
of the singularity [cited: A'Campo, Gusein-Zade]. Algebraic divides are link equivalent iff the singularities are
topologically equivalent [cited].

**1.2 Scannable divides and their braids.** A divide in a rectangle [a₀, a] × [b₀, b] is *scannable* if there are
a₀ < a₁ < a₂ < a such that every point where a local branch has a vertical tangent is a smooth point with
x-coordinate a₁ (branch to the right of the tangent) or a₂ (branch to the left). Every vertical line strictly between
a₁ and a₂ meets D in the same number k of points, the *strands*, numbered bottom up. Let left(D) (resp. right(D)) be the
product of the commuting σ_i over the pairs of adjacent strands (i, i+1) joined at the left (resp. right) end; let
bulk(D) be the product of the σ_i, left to right, over the crossings met as one scans from left to right (a crossing
of strands i, i+1 gives σ_i), and klub(D) the same generators multiplied right to left. Then
**β(D) = left(D)·bulk(D)·right(D)·klub(D)**, a positive braid on k strands. [cited, Couture–Perron] The closure of
β(D) is isotopic in S³ to L(D).

**1.3 Positive isotopy.** Two positive braid words are *positive-isotopic* if they are related by a sequence of:
(i) Artin braid relations applied within positive words (σ_iσ_{i+1}σ_i = σ_{i+1}σ_iσ_{i+1}, σ_iσ_j = σ_jσ_i for
|i−j| ≥ 2); (ii) cyclic shifts (moving the last letter to the front); (iii) positive Markov moves and their inverses
(add a strand at the top of a k-strand braid and insert σ_k at one arbitrary position). If only (i)–(ii) are used, they
are *positive-isotopic inside the solid torus* (then they have the same number of strands and are conjugate).

## 2. Conjecture P

**Conjecture P.** If D₁ and D₂ are link-equivalent scannable algebraic divides, then β(D₁) and β(D₂) are
positive-isotopic.

## 3. What is known

* **[cited] Orevkov's observation** (Fiedler, §3.2): if a positive braid β is positive-isotopic inside the solid torus
  to γΔ with γ positive and Δ the positive half twist, then every braid conjugate to β is positive-isotopic to β inside
  the solid torus.
* **[cited] Orevkov / R. Williams (Prop. II):** for a singularity f, cut its link in a bi-disk {|x| ≤ ε, |y| ≤ ε}
  (curve close to y = 0) by a plane x = x₀, |x₀| = ε: this gives a positive braid β_f of minimal index (= multiplicity)
  whose closure is L_f inside the solid torus {|x| = ε, |y| ≤ ε}; **β_f contains the positive full twist Δ²**
  (Δ⁻²β_f is the braid of the blown-up singularity f(x, xy)).
* **[cited] Franks–Williams:** a positive braid on n strands containing Δ² has braid index n.
* **[cited] FPST, Proposition "conjugate implies positive isotopy" (§13):** the minimal-index version of Conjecture P (positive isotopy inside the solid torus, for
  link-equivalent scannable algebraic divides of the same minimal index) holds whenever the closure of β(D) is
  isotopic **inside the solid torus** to L_f (i.e. β(D) is conjugate to β_f). The known isotopy L(D) ≅ L_f is only in S³.
* **[cited] Transverse Markov theorem** (Orevkov–Shevchishin; Wrinkle): two braids have transversely isotopic closures
  iff they are related by braid isotopy, conjugation and positive Markov (de)stabilisations; for closures of positive
  braids and for links of singularities, transverse isotopy coincides with isotopy (as FPST note).
* **Barriers.** Conjugate positive braids need not be positive-isotopic inside the solid torus (in general); the paths
  produced by Markov's theorem pass through non-positive braids; link-equivalent scannable divides may have different
  numbers of strands, and β(D) need not have minimal index.

## 4. Examples [cited, FPST]
The two Lissajous divides of x^a + y^b (checkerboard colourings of a (b−1)×(a−1) grid of b horizontal and a vertical
segments, black squares replaced by crossings) have β = (P_c P_{c+1})^a, c ∈ {0, 1}, with P_q = ∏_{l ≡ q mod 2}
σ_l; these are positive-isotopic inside the solid torus [proved]. Wiring-diagram divides give
β = A(c+1, a)·A(c+a, a) (A(p, m) = P_pP_{p+1}⋯P_{p+m−1}), positive-isotopic to the Lissajous braids when b | a [proved].

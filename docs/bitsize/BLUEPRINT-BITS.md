# BLUEPRINT-BITS: small entries for the slim Tang quivers

Design document, 2026-11-30. Journal: `journal-bits-blueprint.md` (this directory). Probes and scripts:
`lean/scratch-BITS/`. Everything goes into **new files**. No committed theorem changes. The only committed file that may
be touched is `lean/lakefile.lean`, and only to add one `lean_exe group2quiverB` line (milestone B-E3).

Notation. `q` = number of modular-machine quadruples, `r` = number of relators, `mT = 8(1+r)` = number of reflection
normals, `N = 50 mT + 52` = number of vertices of the slim quiver, `M` = modulus (`nS + Q + 3` for a standard machine),
`A_ij = bil(v_i, v_j)` = Gram matrix of the normals. A "(a,t)-letter" is a letter of the two-generator word,
a "Gen letter" a letter after Tang's substitution `a ↦ t₀s₀`, `t ↦ t₁s₁`. "Bits" = `Int.natAbs.log2 + 1`.
"Dump" = the decimal text format of `group2quiverS` (one line `i j b` per nonzero entry above the diagonal).

---

## 0. Summary

**Where the bits come from today (Antihydra, measured).** 99% of the 15.1M nonzero entries are in the dense main block.
Each main entry is `±(Lodd ± A_ij/2)` with a **single global** `Lodd = 2 max|A| + 3`, so *every* main entry has
≈ 51,409 bits, although the mean bit size of `A_ij` is 20,577. `max|A|` is about twice the largest normal (27,716
bits). Normals are matrices of relator words at ≈ 8.5 bits per (a,t)-letter. The reason is that `φ(a) = gmat4·gmat5`
and `φ(t) = gmat6·gmat7` are hyperbolic (`|tr| = 254`), so even powers `a^i` cost `8i` bits. Relators have up to 3,252
(a,t)-letters, because the two-generator words cost `4i+10` letters per generator (and `32i+100` bits) and because
the relators contain `y^{121}`. The frozen scales `p_f > K*` copy the 51k-bit size into the border, and the triangle
weights `4p_f²` give the largest entry (102,820 bits). The border has only `O(mT)` entries.

**Four reductions** (all proved on paper below; the new mathematical pieces are compiled as probes):

| | reduction | why it is correct | Lean (new files) | Antihydra dump | largest entry |
|---|---|---|---|---|---|
| — | committed | — | — | **234 GB** | 102,820 bits |
| **R1** | per-pair offset `L_ij = \|A_ij\|/2 + 4` instead of `Lodd` | `Frame.lean` uses `D` only through seven local facts (§2.1), and all of them hold per pair (Probe2) | `FrameG` (generic copy of the frame argument, 650), `FrameP` (160) | (with R2) **46.8 GB** | 51,408 |
| **R2** | small scales `p_f = 2mT + 5 + idx f` | with R1 every main row has an entry `±4`, so `RowHyp … 4` holds and the committed generic Q6 (`gMutEquiv_M7G_iff`) needs only `p_f > 4` | in `InstanceB` (60) | (with R1) | (25-bit triangles) |
| **R3** | letters by a Nielsen move: `φ(a) = !![1,0;4,1]`, `φ(t) = !![9,-16;4,-7]` (parabolic), from the half-spaced ping-pong family `U'^j V U'^{-j}`, `U' = !![1,2;0,1]` | the substituted generators `t_i s_i` map to single parabolics; injectivity is ping-pong composed with an involutive automorphism of `F(Gen k)` (Probe1, compiles); `Membership.lean` uses `φ` only through injectivity, `Γ(4)` and the span | `PingPongN` (200), `LetterRep` (150), `MembershipN` (260) | **9.70 GB** | 11,631 |
| **R4** | power compression (Tietze): generators `x_e = x^{2^e}`, `y_e`, `x^M`, `x^{M²}`, `y^M`, `y^{M²}` | the generic Tietze lemma (Probe3, compiles) plus "`x_e = x^{2^e}`, so `x^c` = product over the bits of `c`" | `Tietze` (90), `PowerPres` (350) | **2.04 GB** | 2,196 |

Then `PerProgramB` (140) combines them, and `ExportB` + `Group2QuiverB` (530) give the verified exporter.
**Total ≈ 2,700 lines, of which ≈ 1,100 are mechanical copies** (frame argument, membership tail, CLI).

Result for Antihydra: `N = 74,852` (was 68,452), **dump ≈ 2.0 GB (115× smaller), largest entry ≈ 2,200 bits
(47× smaller)**, mean bit size of the large main entries ≈ 660 (was 51,409). Half of the main entries are `±4`.
Optional extras: signed binary digits (1.90 GB), Sanov letters `U, V` (1.66 GB), and the size reduction (C+) of
BLUEPRINT-S (about −38% entries).

The one-state machine `1RA---`: 7.40 GB (measured) → **0.20 GB**, largest entry 35,776 → 1,914 bits, `N = 26,052`.

Not needed: (b) shorter two-generator words. After R3 a generator letter costs `38 + 4 log₂ i` bits instead of
`32 i + 100` (§2.3), so the `O(i)` word length no longer matters. (c) is realised as R3 (half-spaced `gmat`).
The Sanov variant is optional (§2.5).

---

## 1. Measured breakdown (committed pipeline)

### 1.1 Method and validation

`lean/scratch-BITS/pipeline.py` re-implements the committed chain std TM → `simStd` → `presRels` → `twoGenRels` →
`substW` → `wmat` → `Amat`/`Lodd`/`Emat`/`Kstar`/`pT` → `M7S` entry sizes. It follows the Lean definitions line by
line (digit layout of `SimulateStd.lean`, `quads` order, `wW`, `Gen.idx`, `TW` order, `idxFr`, slim gadgets).
`measure.py` and `variants.py` compute all entry sizes, and they compute `A_ij` exactly for all `i < j`.
Validation against the committed binary:

| | binary (`group2quiverS --tm … --stats --count`) | Python |
|---|---|---|
| `1RA---`: largest entry | 35,776 bits | 35,776 bits |
| `1RA---`: dump | 7,396,389,428 bytes (1,375,860 entries above diag.) | 7.46 GB estimate |
| Antihydra: largest entry | 102,820 bits (task statement) | 102,820 bits |
| Antihydra: dump | ≈ 234 GB (task statement) | 234 GB estimate |

The dump estimate counts decimal digits plus ≈ 14 index characters per line. It is within 1% of the binary.

### 1.2 Where the entries are

The slim quiver (`InstanceS.lean`) has the main block `Kp = (Fin mT × Bool) × Bool` (`4mT` vertices), slim gadgets
(`32mT+24`), frozen vertices (`2mT+4`) and triangles (`12mT+24`). The nonzero entries above the diagonal are:

| block | count | entry | Antihydra (`mT = 1368`) |
|---|---|---|---|
| main (`B0 E`) | `8 mT (mT−1)` (every off-block `E` entry is nonzero, ×4 for `Kp`) | `±E_st = ±(Lodd ± A_ij/2)` | 14,960,448 = **99.0%** |
| data rows | `16 mT` | `8 p_f · bil(z, v_t)` | 21,888 |
| markers | `4 mT` | `±8 p_f` | 5,472 |
| gadgets | ≈ `10 (8mT+6)` | `±2`, `±4 p_f` | ≈ 109,500 |
| triangles | `8 (2mT+4)` | `4 p_f²`, `±4 p_f²` | 21,920 |

So the dump size is essentially `Σ_{main} digits(E)`.

### 1.3 Bit sizes, block by block

| quantity | `1RA---` (`q = 12`, `r = 50`, `mT = 408`) | Antihydra (`q = 42`, `r = 170`, `mT = 1368`) |
|---|---|---|
| relator length, original generators: max / sum | 48 / 1,120 | 134 / 9,032 |
| relator length, (a,t)-letters: max / sum | 1,072 / 25,976 | 3,252 / 229,600 |
| normal `v_i` bits: max / mean | 9,043 / 4,274 | 27,716 / 11,277 |
| `A_ij` bits: max / **mean over `i<j`** | 17,886 / **7,867** | 51,408 / **20,577** |
| `Lodd`, `K*`, `p_f` bits | 17,887 | 51,409 |
| **every** main entry | 17,887 bits | 51,409 bits |
| data rows X / Y | 26,932 / 33,298 | 79,128 / 89,328 |
| triangle `4 p_f²` (largest entry) | 35,776 | 102,820 |
| input target `W = [x, subst u]` | 6,369 | 10,203 |

Per relator class (Antihydra, committed). "bits/letter" is matrix bits per original-generator letter:

| class | count | orig. letters (mean) | matrix bits (mean / max) | share | bits / orig. letter |
|---|---|---|---|---|---|
| T: `r t(a,b) r⁻¹ = t(c,0)` | 42 | 62.9 | 12,321 / 17,556 | 27% | 196 |
| X: `r x^M r⁻¹ = x^{M²}` or `x` | 42 | 54.0 | 9,892 / 23,765 | 22% | 183 |
| Y: `r y^M r⁻¹ = y` or `y^{M²}` | 42 | 94.0 | 19,098 / 27,712 | 42% | 203 |
| kComm `[k, r_j]` | 43 | 4.0 | 4,467 / 5,476 | 10% | 1,117 |

### 1.4 The factors

1. **Uniform offset.** `Dmat` adds the same `Lodd = 2 max|A| + 3` to every off-block entry, so every main entry
   has `bits(max|A|) + 1` bits. Per pair, `|E| ≥ |A_ij|/2` is all that is needed (R1). The mean of `bits(A_ij)`
   is 2.5× smaller than the max. With `L_ij = |A_ij|/2 + 4` half of the entries become `±4`, which is another 2×.
2. **Scales.** `p_f > K* ≈ max|E|` (`phyp_pT`). Only `O(mT)` entries are affected, but they include the largest
   entry (`4 p_f²`) (R2).
3. **Letters.** `φ(a) = gmat4·gmat5`, `φ(t) = gmat6·gmat7`. Every product `gmat j · gmat j'` is hyperbolic with
   `|tr| = 256(j−j')² − 2 ≥ 254`, so an (a,t)-letter costs ≈ 8.5 bits and **powers `a^i` cost `8i` bits**. Hence
   `w_i` (length `4i+10`, containing `a^{±i}` four times) costs `32 i + 100` bits:
   `w_1` 132, `w_2` 164, `w_8` 356, `w_64` 2,145. The stable letters `r_j` (`i = j+4 ≤ 45`) and `k` (`i = 46`)
   are the most expensive letters (R3).
4. **Powers.** `x^{M²}`, `y^{M²}`, `t(c,0) = x^{−c} t x^c` (`c < M² = 121`). After two generators,
   `x ↦ w_2` is hyperbolic (`|tr| ≈ 2^{157}`), so `x^n` costs `157 n` bits (R4).
5. **Not a factor:** cyclic rotation of relators. The entries are within 4% of the trace
   (`Σ bits(entries)` 63,171 vs `Σ bits(tr)` 60,902 after R1–R4).

---

## 2. Reductions

### 2.1 R1: per-pair offsets in Tang's `D`

**Construction.** For normals `v` with `FrameHyp m v` set `L_ij := |A_ij| / 2 + 4` and

    DmatP (i,b) (j,c) = if i = j then (if b = c then 2 else 0)
                        else (if b = c then −L_ij + A_ij/2 else −L_ij − A_ij/2),
    EmatP s t = −DmatP s t (s.1 < t.1),  DmatP s t (t.1 < s.1),  0 (same block).

Since `A_ij ≡ 2 (mod 4)`, `A_ij/2` is odd and `L_ij` is odd. The two off-block values are `−4` and `−(|A_ij|+4)`.
**Each block `(i±, j±)` has two entries of absolute value 4 and two of absolute value `|A_ij| + 4`.**

**Why the frame argument survives.** `Frame.lean` uses exactly these facts about `Dmat v` (by `grep`, lines 216–827):

| fact | used in | per-pair version |
|---|---|---|
| `D s s = 2`, mates `D (i,±)(i,∓) = 0` | `rowRefl_invol`, `sylAct_block`, `rowAct_reverse_rowAct` | same |
| symmetric | `adjoint` | `L_ij = L_ji` |
| off-block `≤ −3` | `inv_core` (Tang's positivity step: `2x ≤ −D x`), `Emat_ne_zero`, `abs_Emat` | `max(−4, −(\|A\|+4)) = −4` |
| `D(i,+)t − D(i,−)t = sgn · A_{i,t.1}` | `vecMul_u`, `rowAct_pairOf_fRow` | `L` cancels |
| `D(i,+)(j,b) + D(i,−)(j,b)` independent of `b` | `sylAct_full_sym` | `= −2 L_ij` |
| column sums `< 0` (`x₀ = −𝟙ᵀD > 0`) | `x0_pos` (through `sum_Dmat_col`) | `2 − 2 Σ_{j≠i} L_ji ≤ 2 − 8(m−1) < 0` |
| off-block even | `ehyp_Emat` only | `L_ij`, `A_ij/2` odd |

`frame_iff` is proved from these facts only (the global `Lodd` appears only in `Dmat_sum`, `sum_Dmat_col`,
`x0_apply`, `x0_pos`). Prop 5.1 and Q2–Q6 use only `EHyp E` (`skew`, `even`, `budget > 2`, `conn`, `card`),
which `EmatP` satisfies. **All per-pair facts are compiled** in `lean/scratch-BITS/Probe2.lean`: `DmatP_symm`,
`DmatP_self`, `DmatP_mate`, `DmatP_off_le`, `DmatP_off_even`, `DmatP_diff`, `DmatP_sum`, `DmatP_colsum_neg`,
`EmatP_four`.

**Lean design.** Copy the frame argument once with an abstract `D`. Then both `Dmat` and `DmatP` are instances.

`Tang/FrameG.lean` (copy of `Frame.lean` lines 216–827 with `Dmat v` replaced by `D` and the `Dmat_*` lemmas
by `DHyp` fields; names suffixed `G`):
```lean
namespace Tang
open QuiverMutation Matrix
variable {m : ℕ} (v : Fin m → V4 → ℤ)

/-- The properties of Tang's matrix `D` used by the frame argument (§3). -/
structure DHyp (D : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) : Prop where
  self : ∀ s, D s s = 2
  mate : ∀ i, D (i, false) (i, true) = 0
  symm : ∀ s t, D s t = D t s
  off_le : ∀ s t, s.1 ≠ t.1 → D s t ≤ -3
  diff : ∀ i t, D (i, false) t - D (i, true) t = sgn t.2 * Amat v i t.1
  sum : ∀ i j, D (i, false) (j, false) + D (i, true) (j, false) =
    D (i, false) (j, true) + D (i, true) (j, true)
  colsum : ∀ t, ∑ u, D u t < 0

def sylActG (D : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) (i : Fin m) (p : Bool × Bool)
    (x : Fin m × Bool → ℤ) : Fin m × Bool → ℤ := rowAct D (sylLetters (i, p)) x
-- … the syllable/stack/invariant/x₀/adjoint lemmas of Frame.lean, for `D` with `hD : DHyp v D`
-- (`sylLetters`, `Frame.sylStack`, `syl`, `SylReduced`, `IsSymRow`, `IsAntiRow`, `fRow_*`, `adjoint_gen`,
--  `colRefl`, `colAct` are reused from Frame.lean, since they do not mention `Dmat`)

theorem frame_iffG {D : Matrix (Fin m × Bool) (Fin m × Bool) ℤ} (hv : FrameHyp m v) (hD : DHyp v D)
    (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1) (h2 : L' * L = 1) :
    RowOrbit D (fun a : V4 => fRow v (Pi.single a 1)) (fun a => fRow v (L *ᵥ Pi.single a 1)) ↔
      ∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L

/-- Cross-check: the committed `Dmat` satisfies `DHyp` (so `frame_iffG` re-proves `frame_iff`). -/
theorem dhyp_Dmat (hv : FrameHyp m v) : DHyp v (Dmat v)
```
`Tang/FrameP.lean` (Probe2 plus 3 short theorems):
```lean
def Lp (i j : Fin m) : ℤ := |Amat v i j| / 2 + 4
def DmatP : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := …   -- as above (Probe2)
def EmatP : Matrix (Fin m × Bool) (Fin m × Bool) ℤ := …
theorem dhyp_DmatP (hv : FrameHyp m v) : DHyp v (DmatP v)
theorem DmatP_eq_Dof (hv : FrameHyp m v) : DmatP v = Dof (EmatP v)     -- as `Dmat_eq_Dof`
theorem ehyp_EmatP (hv : FrameHyp m v) : EHyp (EmatP v)                -- as `ehyp_Emat`
theorem EmatP_four (hv : FrameHyp m v) (s : Fin m × Bool) : ∃ t, |EmatP v s t| = 4
theorem frame_iffP (hv : FrameHyp m v) (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1) (h2 : L' * L = 1) :
    RowOrbit (DmatP v) (fun a : V4 => fRow v (Pi.single a 1)) (fun a => fRow v (L *ᵥ Pi.single a 1)) ↔
      ∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L :=
  frame_iffG v hv (dhyp_DmatP hv) L L' h1 h2
```
**Effect** (with R2; committed letters and presentation): main entries `bits(Lodd)` → half 3 bits, half
`bits(A_ij) + ε`. `1RA---`: 7.46 → **1.62 GB**. Antihydra: 234 → **46.8 GB** (5.0×).

### 2.2 R2: small frozen scales

**Claim.** With R1, `RowHyp (M6S S (EmatP v) d) 4` holds. Hence the committed generic Q6
`gMutEquiv_M7G_iff (hB hB' : RowHyp _ Kst) (hK : 2 ≤ Kst) hinj (hbig : ∀ f, Kst < p f) hsq` applies with
`Kst = 4`, so any injective `p` with `p_f > 4` and `p_f ≠ p_g²` works.

*Proof.* `RowHyp` asks: skew, all-even, a frozen entry `±2` in each frozen row, and in each active row a nonzero
active entry of absolute value `≤ Kst`. The first three are `rowHyp_M6S`'s proofs verbatim (they do not use
`Kstar`). Main row `kp a`: by `EmatP_four` there is `t` with `|EmatP a.1 t| = 4`, and `B0 E a (t, false) = ±E a.1 t`.
Gadget rows: `gadP i (i+1) = 2`. ∎ (The row gcds are then `≤ 4` on old active rows, `4 p_f` on frozen rows and
`4 p_f²` on triangles. These are the three classes of the committed argument.)

**Choice.** `pTB f := (2 mT + 5) + idxFr f` (`idxFr f < 2 mT + 4`). Injective. `> 4`. And
`p_g² ≥ (2mT+5)² > 4mT + 8 > p_f`. Antihydra after R4: `p_f ≤ 4mT + 8 = 5,992` (13 bits), triangles
`4p_f² < 2^{28}`. (The Python tables use the least admissible base, which gives 12 bits. The difference is
negligible.)

```lean
theorem rowHyp_M6S_four [Fintype K] [Fintype R] (S : SlimData K R P) {E : Matrix K K ℤ} (hE : EHyp E)
    (h4 : ∀ s, ∃ t, |E s t| = 4) (d : R → K → ℤ) : RowHyp (M6S S E d) 4
theorem rowOrbit_iff_mutEquivS4 [Fintype K] [Fintype R] [Fintype P] [DecidableEq P]
    (S : SlimData K R P) {E : Matrix K K ℤ} {p : Fr K R → ℕ} (hE : EHyp E) (h4 : ∀ s, ∃ t, |E s t| = 4)
    (hinj : Function.Injective p) (hbig : ∀ f, 4 < p f) (hsq : ∀ f g, p f ≠ p g ^ 2)
    {N : ℕ} (e : I7S K R P ≃ Fin N) (X Y : R → K → ℤ) :
    RowOrbit (Dof E) X Y ↔ MutEquiv (reindex e e (M7S S E p X)) (reindex e e (M7S S E p Y))
-- proof: mutEquiv_reindex_iff, gMutEquiv_M7G_iff (rowHyp_M6S_four …) (rowHyp_M6S_four …) (by norm_num)
--   hinj hbig hsq, mutEquivFixS_iff_rowOrbit S hE   (as rowOrbit_iff_gMutEquivS / rowOrbit_iff_mutEquivS)
```
**Effect.** Border entries: data rows `8 p_f d` (`bits(v) + 16`), markers 16 bits, gadgets 15 bits, triangles
≤ 28 bits. Antihydra largest entry with R1+R2: 102,820 → 51,408 bits, which is now a main entry. After R3+R4 the
largest entry is a Y data row (2,196 bits). Border share of the dump: 1%.

### 2.3 R3: parabolic letters (Nielsen move + half-spaced ping-pong)

**Observation.** `φ` only matters through the four Gen letters `t₀, s₀, t₁, s₁` (relator words are words in
`a, t`, substituted to `t₀s₀`, `t₁s₁`; `x` and the pads occur only in the 7 generator normals, in `q·R` and in
`commW u = [x, subst u]`). So relator matrices are words in `φ(a) = φ(t₀)φ(s₀)` and `φ(t) = φ(t₁)φ(s₁)`. **We may
make these any two members of a free basis**, through the involutive automorphism

    ν : F(Gen k) → F(Gen k),  t_i ↦ t_i s_i,  s_i ↦ s_i⁻¹,  x ↦ x,  pad e ↦ pad e   (ν ∘ ν = id).

If `ψ = lift σ` is injective, then `φN := ψ ∘ ν` is injective and `φN(t_i s_i) = σ(t_i)`.

**The half-spaced family.** `gmatH j := U'^j V U'^{−j} = !![1+8j, −16j²; 4, 1−8j]`, with `U' = !![1,2;0,1]`
and `V = !![1,0;4,1]`. It lies in `Γ(4)` because `Γ(4)` is normal in `SL(2,ℤ)`. In the coordinates
`(p', w) = (v₀ − 2j v₁, v₁)` it acts as `(p', w) ↦ (p', w + 4p')`, the same shear as `gmat` in `PingPong.lean`.
The ping-pong sets `|p'| < |w|` (split by the sign of `p'w`) are pairwise disjoint for distinct `j`, because
`p'_j − p'_{j'} = 2(j'−j) v₁`. So the committed proof goes through with `4j` replaced by `2j`, for **any injective
index map** `f : ι → ℤ`. `tr(gmatH 0 · gmatH 1) = 2 − 64 = −62`, against `−254` for any two `gmat`'s. The
spacing 2 is the minimum for this family, since the sets need half-width `> 1/2`.

**Choice.** `idxN : t i ↦ i`, `x ↦ −1`, `pad e ↦ −2−e`, `s i ↦ −4−i`. So
`φN(a) = gmatH 0 = V`, `φN(t) = gmatH 1 = !![9,−16;4,−7]`, and the fixed normals are `1, gmatH(−1), gmatH(−2),
gmatH(−3)`, independent of `k`.

**Compiled** (`lean/scratch-BITS/Probe1.lean`, 176 lines, no sorry): `gmatH`, `det_gmatH`, `pcH_gmatH`,
`snd_gmatH`, `near_uniqueH`, `genH_injective` (any `ι : Type`, `[Nontrivial ι]`, injective `f`), `nielsen`,
`nielsen_nielsen`, `nielsen_injective`, `idxN_injective`, `phiN`, **`phiN_injective`**, `phiN_ts` (`φN(t_i s_i) =
gmatH i`), `genH_mem_gamma4`, **`phiN_mem_gamma4`**, **`spanH`** ((F4) for `1, gmatH(−1), gmatH(−2), gmatH(−3)`).

**Why `Membership.lean` survives.** `isTrivial_iff_mem_N`, `mem_N_iff_mem_M`, `Msub`, `faithful_A`, `faithful_B`,
`Lam_mul`, `Smat_*`, `refl_vec2` do not mention `φ`. The `φ`-dependent tail (lines 446–685: `Lhat`, `Lhat_gen`,
`refl_vT_eq`, `prod_mem_Omega`, `mem_M_iff_refl`, `isTrivial_iff_refl`, `wmat_invW`, `LT_*`) uses `φ` only through
`phi_injective`, `phi_mem_gamma4` and `wmat_eq_phi`. `frameHyp_vT` uses `det = 1`, `Γ(4)`, and the span of the
first four normals. So a copy of that tail for an abstract faithful `Γ(4)` representation gives the theorem.

**Lean design** (generic, so that the Sanov variant §2.5 is a drop-in):

`Tang/PingPongN.lean`: Probe1 as is.

`Tang/LetterRep.lean`:
```lean
/-- A faithful `Γ(4)` representation of `F(Gen k)` with computable letter matrices and spanning
fixed normals. -/
structure LetterRep (k : ℕ) where
  mat : Gen k → Matrix (Fin 2) (Fin 2) ℤ
  det : ∀ q, (mat q).det = 1
  inj : Function.Injective (FreeGroup.lift fun q => (⟨mat q, det q⟩ : SpecialLinearGroup (Fin 2) ℤ))
  gamma4 : ∀ q, (⟨mat q, det q⟩ : SpecialLinearGroup (Fin 2) ℤ) ∈ CongruenceSubgroup.Gamma 4
  span : ∀ z : V4 → ℤ, bil z (fun q => (1 : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2) = 0 →
    bil z (fun q => mat .x q.1 q.2) = 0 → bil z (fun q => mat (.pad 0) q.1 q.2) = 0 →
    bil z (fun q => mat (.pad 1) q.1 q.2) = 0 → z = 0

namespace LetterRep
variable {k : ℕ} (ρ : LetterRep k) (rels : List (WordProblem.Word k))
def phi : FreeGroup (Gen k) →* SpecialLinearGroup (Fin 2) ℤ := FreeGroup.lift fun q => ⟨ρ.mat q, ρ.det q⟩
def wletter (q : Gen k × Bool) : Matrix (Fin 2) (Fin 2) ℤ := if q.2 then ρ.mat q.1 else adj2 (ρ.mat q.1)
def wmat (w : GWord k) : Matrix (Fin 2) (Fin 2) ℤ := (w.map ρ.wletter).prod
theorem wmat_eq_phi (w : GWord k) : ρ.wmat w = ((ρ.phi (FreeGroup.mk w) : SpecialLinearGroup _ ℤ) : Matrix _ _ ℤ)
def vT (i : Fin (mT rels)) : V4 → ℤ := fun q => ρ.wmat ((gList rels).get i) q.1 q.2
theorem frameHyp_vT : FrameHyp (mT rels) (ρ.vT rels)
def LT (u : WordProblem.Word k) : Matrix V4 V4 ℤ := Lam (ρ.wmat (commW u)) 1
theorem LT_mul_inv (u) : ρ.LT rels u * Lam (adj2 (ρ.wmat (commW u))) 1 = 1
theorem LT_inv_mul (u) : Lam (adj2 (ρ.wmat (commW u))) 1 * ρ.LT rels u = 1
end LetterRep

/-- R3: `t i ↦ gmatH i · gmatH (−4−i)`, `s i ↦ gmatH (−4−i)⁻¹`, `x ↦ gmatH (−1)`, `pad e ↦ gmatH (−2−e)`. -/
def matN {k : ℕ} : Gen k → Matrix (Fin 2) (Fin 2) ℤ
  | .t i => gmatH i * gmatH (-4 - i)
  | .s i => adj2 (gmatH (-4 - i))
  | .x => gmatH (-1)
  | .pad e => gmatH (-2 - e)
def repN (k : ℕ) : LetterRep k      -- inj: lift = phiN (ext on generators) + phiN_injective; span: spanH
def repTang (k : ℕ) : LetterRep k   -- the committed matrices (cross-check; phi_injective, frameHyp_vT's span)
```
`Tang/MembershipN.lean` (copy of `Membership.lean` lines 446–685 with `phi k` → `ρ.phi`, `wmat` → `ρ.wmat`):
```lean
theorem LetterRep.isTrivial_iff_refl (ρ : LetterRep k) (rels) (u : WordProblem.Word k) :
    WordProblem.IsTrivial rels u ↔
      ∃ l : List (Fin (mT rels)), (l.map fun i => refl (ρ.vT rels i)).prod = ρ.LT rels u
```

#### Effect of R3, and why (b) is not needed

Matrix bits of the two-generator word `w_i` (`wW i`):

| `i` | 1 | 2 | 4 | 8 | 16 | 32 | 64 |
|---|---|---|---|---|---|---|---|
| committed letters | 132 | 164 | 228 | 356 | 612 | 1,059 (`i=30`) | 2,145 |
| R3 (`gmatH 0`, `gmatH 1`) | 38 | 42 | 46 | 50 | 54 | 58 | 62 |
| Sanov (`U`, `V`) | 26 | 30 | 34 | 38 | 42 | 46 | 50 |

The 12 syllables of `w_i` cost ≈ 3 bits each, and the four powers `a^{±i}` cost `log₂ i` each (parabolic). An
`O(log i)`-length embedding (option (b)) would save at most the `4 log₂ i` term and would need a new freeness proof.
The `BaseGroup` retraction trick needs single-letter images, so it forces length `Ω(i)` once `a` must be in the
family. A matrix ping-pong for `W_i a W_i^{−1}` families would be ≈ 500 lines. So (b) is rejected.

**Effect of R3** (with R1+R2, committed presentation): `1RA---` 1.62 → **0.376 GB**, largest entry 4,066 bits.
Antihydra 46.8 → **9.70 GB**, largest entry 11,631. R3 alone (uniform `Lodd`, big `p_f`): Antihydra 53.2 GB.

### 2.4 R4: power compression by a verified Tietze transformation

**Generic Tietze lemma** (compiled, `lean/scratch-BITS/Probe3.lean`, 78 lines). Two presentations `rels` on
`Fin k`, `rels'` on `Fin k'`. Substitutions `ι : Fin k → Word k'` and `π : Fin k' → Word k`.
`substGen σ w = w.flatMap (p ↦ σ p.1 or its inverse)`.
```lean
theorem isTrivial_tietze (rels : List (Word k)) (rels' : List (Word k'))
    (ι : Fin k → Word k') (π : Fin k' → Word k)
    (h1 : ∀ r ∈ rels, IsTrivial rels' (substGen ι r))
    (h2 : ∀ r ∈ rels', IsTrivial rels (substGen π r))
    (h3 : ∀ j : Fin k', IsTrivial rels' (substGen ι (π j) ++ [(j, false)]))
    (w : Word k') : IsTrivial rels' w ↔ IsTrivial rels (substGen π w)
```
*Proof.* `π` and `ι` induce `Π : G' → G` (by h2) and `I : G → G'` (by h1). By h3, `I ∘ Π = id` on the
generators of `G'`. (⟹) apply `Π`. (⟸) apply `I`. ∎

**The compressed Aanderaa–Cohen presentation** `presRelsP mm` on `Fin (kP mm)`, `kP = n + 4 + (2E + 4)`,
`n = mm.quads.length`, `E = Nat.log 2 (cmax mm)`, `cmax mm = max (M²) (max over quads of c)`. Old generators keep
their indices (`liftG = Fin.castAdd`). New generators are appended: `x_e` (`1 ≤ e ≤ E`), `y_e`, `X_M`, `X_{M²}`,
`Y_M`, `Y_{M²}`. Level words `powW lev c = c.bitIndices.map (fun e => (lev e, true))` (Mathlib
`Nat.bitIndices`, `Nat.twoPowSum_bitIndices`, `Nat.two_pow_le_of_mem_bitIndices`). `levX 0 = x`.

| relator | words |
|---|---|
| `[x,y]` | `liftW xyComm` |
| defining (`2E + 4`) | `x_e⁻¹ x_{e−1} x_{e−1}`, `y_e⁻¹ y_{e−1} y_{e−1}`, `X_M⁻¹ powW levX M`, `X_{M²}⁻¹ powW levX M²`, `Y_M⁻¹ …`, `Y_{M²}⁻¹ …` |
| quadruple T | `conjW r_j (tWordP a b) (tWordP c 0)` (R) / `(tWordP 0 c)` (L), `tWordP α β = (powW levX α)⁻¹ (powW levY β)⁻¹ t powW levY β powW levX α` |
| quadruple X | `conjW r_j [X_M] [X_{M²}]` (R) / `[x]` (L) |
| quadruple Y | `conjW r_j [Y_M] [y]` (R) / `[Y_{M²}]` (L) |
| `[k,t]`, `[k,r_j]` | `liftW (kComm …)` |

`|presRelsP mm| = 4q + 2E + 6`. The input word is **not** compressed: `liftW (commWord n α β)`. For the blank tape
`β = 0` and `α = nS + 1`.

```lean
namespace WordProblem
variable (mm : ModMachine)
def cmax : ℕ := max (mm.M ^ 2) (mm.quads.foldr (fun q a => max q.2.2.1 a) 0)
def nE : ℕ := Nat.log 2 (cmax mm)
def kP : ℕ := mm.quads.length + 4 + (2 * nE mm + 4)
def liftG (i : Fin (mm.quads.length + 4)) : Fin (kP mm) := Fin.castAdd _ i
def liftW (w : Word (mm.quads.length + 4)) : Word (kP mm) := w.map fun p => (liftG mm p.1, p.2)
def levX (e : ℕ) : Fin (kP mm)   -- 0 ↦ liftG gX; 1 ≤ e ≤ nE ↦ ⟨n + 4 + (e − 1)⟩; otherwise liftG gX
def levY (e : ℕ) : Fin (kP mm)   -- 0 ↦ liftG gY; 1 ≤ e ≤ nE ↦ ⟨n + 4 + nE + (e − 1)⟩
def gXM gXM2 gYM gYM2 : Fin (kP mm)   -- ⟨n + 4 + 2 nE⟩, …, ⟨n + 7 + 2 nE⟩
def powW (lev : ℕ → Fin (kP mm)) (c : ℕ) : Word (kP mm) := c.bitIndices.map fun e => (lev e, true)
def tWordP (α β : ℕ) : Word (kP mm)
def defRelsP : List (Word (kP mm))
def quadRelsP (j : Fin mm.quads.length) : List (Word (kP mm))
def presRelsP : List (Word (kP mm)) :=
  liftW mm xyComm :: (defRelsP mm ++ (List.finRange mm.quads.length).flatMap (quadRelsP mm) ++
    (liftW mm (kComm gT) :: (List.finRange mm.quads.length).map fun j => liftW mm (kComm (gR j))))
theorem presRelsP_length : (presRelsP mm).length = 4 * mm.quads.length + 2 * nE mm + 6
theorem isTrivial_presRelsP_iff (w : Word (mm.quads.length + 4)) :
    IsTrivial (presRelsP mm) (liftW mm w) ↔ IsTrivial (presRels mm) w
theorem isTrivial_commWordP (α β : ℕ) :
    IsTrivial (presRelsP mm) (liftW mm (commWord mm.quads.length α β)) ↔ ((α : ℤ), (β : ℤ)) ∈ mm.Halting :=
  (isTrivial_presRelsP_iff mm _).trans (isTrivial_commWord mm α β)
```
*Proof of `isTrivial_presRelsP_iff`.* Apply `isTrivial_tietze` with `ι i = [(liftG i, true)]` and `π` (old letter
↦ itself; `x_e ↦ x^{2^e}`, `y_e ↦ y^{2^e}`, `X_M ↦ x^M`, `X_{M²} ↦ x^{M²}`, …, as `List.replicate`). Then
`substGen ι w = liftW w` and `substGen π (liftW w) = w` (two lemmas, `List.flatMap` of singletons).
* Power lemma: if `g (lev e) = g₀^{2^e}` for all `e ≤ nE` and `c ≤ cmax`, then `evalW g (powW lev c) = g₀^c`
  (induction over `bitIndices`; every index `e` has `2^e ≤ c ≤ cmax`, so `e ≤ nE`).
* In `G' = PresentedGroup (presRelsP)`: `levX e = x^{2^e}` (induction on `e`, defining relators),
  `X_M = x^M`, `X_{M²} = x^{M²}` (power lemma). This gives **h3**.
* **h1**: for each `r ∈ presRels mm` (`mem_presRels_cases`; T/X/Y × direction): `evalW gP' (liftW r)` equals
  the evaluation of the corresponding compressed relator, which is `1`.
* **h2**: for each `r' ∈ presRelsP`, `evalW gP (substGen π r')` is `x^{−2^e} x^{2^{e−1}} x^{2^{e−1}} = 1`,
  `x^{−M} x^M = 1`, or the evaluation of the corresponding old relator (`= 1`). ∎

`c ≤ cmax` holds by definition of `cmax`, so there are no hypotheses on `mm`. For standard machines
`cmax (simStd T) = MS²` follows from `simStd_c_lt : ∀ q ∈ (simStd T).quads, q.2.2.1 < MS T ^ 2` (case split
on `δS`, `dig`).

**Effect** (with R1–R3). `1RA---` (`M = 6`, `E = 5`): `N` 20,452 → 26,052, dump 0.376 → **0.201 GB**, largest entry
1,914 bits. Antihydra (`M = 11`, `E = 6`): `N` → 74,852, dump 9.70 → **2.04 GB**, largest entry 2,196.
After R4 the per-class shares (Antihydra) are T 51%, X 14%, Y 15%, kComm 15%, defining 5%, at 52–56 bits per
original letter.

**R4 needs R3.** With committed letters, a generator of index `i` costs `32i+100` bits, and the appended power
generators have `i ≈ 47–62`. R4 alone makes Antihydra *worse* (249 GB).

Variants measured (Antihydra, with R1–R3):

| variant | `N` | dump |
|---|---|---|
| binary levels only (no `X_M`, `X_{M²}`, …), appended | 73,252 | 2.42 GB |
| **binary levels + `X_M`, `X_{M²}`, `Y_M`, `Y_{M²}`, appended (chosen)** | 74,852 | **2.04 GB** |
| same, power generators placed before `r_j` | 74,852 | 1.94 GB |
| signed binary digits (NAF, `E+1` levels), appended | 75,652 | 1.90 GB |

Base `M` (only `x^M`, `x^{M²}`, digits as plain powers) is worse than binary: 3.14 vs 2.72 GB, both measured with
`gmat 0`/`gmat 1` letters and `k` placed first.

The appended layout keeps every old index (`ι = castAdd`), which makes h1/h3 simplest. The 5% of the
"before `r_j`" layout is not worth a second generator layout. NAF is optional milestone B-W3.

### 2.5 Optional and rejected

* **Sanov letters (optional B-L3, −19%).** `φ(a) = U = !![1,4;0,1]`, `φ(t) = V = !![1,0;4,1]`
  (`tr(UV) = 18`). Antihydra 2.04 → **1.66 GB**, largest entry 1,694 bits. `U` and `V` occupy the slope regions
  `|x| > 2−ε` and `|x| < 1/2+ε`, so the other five free generators must be parabolics at cusps in
  `1/2 < |x| < 2` with shrunken regions. A feasible family: `T V³ T⁻¹` at 1, its mirror at −1, conjugates of `V`
  at `±3/2` and `2/3` (`T = !![1,1;0,1]`, `W = !![2,3;1,2]`, …). This needs a heterogeneous ping-pong:
  7 coordinate changes and 21 interval-disjointness facts. ≈ 600 lines, medium risk. It is a `LetterRep`, so
  nothing else changes.
* **Signed digits (optional B-W3, −7%).** `powW` over a list of signed levels with value `Σ ±2^e` and a NAF digit
  function with a value lemma (strong induction). ≈ 80 lines on top of B-W2.
* **(C+) direction pruning** (BLUEPRINT-S §4): Antihydra `q` 42 → 33. Count reduction (≈ −38% entries).
  Table-dependent closed form, separate project.
* **Cyclic rotation of relators.** ≤ 4% (entries vs trace). Rejected.
* **Index/format.** After R1–R4, ≈ 12% of the Antihydra dump is line indices (17.9M lines). A hex or binary
  format, or gzip, would roughly halve the file. This is outside the verified exporter.
* **Smaller `±4` entries (`L_ij = |A_ij|/2 + 2`, entries `±2`).** Saves nothing (one digit either way) and changes
  the `≤ −3` bound used by `ehyp`'s budget. Rejected.
* **Structural multiplicities** (`B0` repeats each `E` entry 4 times, `K = Fin mT × Bool` doubles the normals):
  Tang §5 and §3. Not touched.

---

## 3. Combined result

### 3.1 Closed forms

`r' = 4q + 2E + 6`, `mT = 8(1 + r') = 8(4q + 2E + 7)`, `N = 50 mT + 52 = 1600 q + 800 E + 2852`. For a standard
machine (`q = 2(Q+1)(nS+1)`, `M = nS + Q + 3`, `E = ⌊log₂ M²⌋`):

    N = 3200 (Q+1)(nS+1) + 800 ⌊log₂ (nS+Q+3)²⌋ + 2852.

Antihydra (`Q = 6`, `nS = 2`, `E = 6`): **74,852**. `1RA---` (`E = 5`): 26,052. K211 (`Q = 212`, `E = 15`): 2,059,652.

### 3.2 Cumulative table (Python, `lean/scratch-BITS/table-*.txt`)

| machine | step | `N` | normal bits max | `A_ij` mean bits | main max bits | `p_f` bits | largest entry | dump |
|---|---|---|---|---|---|---|---|---|
| `1RA---` | committed | 20,452 | 9,043 | 7,867 | 17,887 (all) | 17,887 | 35,776 | 7.46 GB (bin.: 7.40) |
| | +R1+R2 | 20,452 | 9,043 | 7,867 | 17,886 | 10 | 17,886 | 1.62 GB |
| | +R3 | 20,452 | 2,098 | 1,750 | 4,066 | 10 | 4,066 | 0.376 GB |
| | **+R4** | **26,052** | 847 | 510 | 1,482 | 11 | **1,914** | **0.201 GB** |
| | (+NAF) | 26,852 | 651 | 475 | 1,233 | 11 | 1,659 | 0.201 GB |
| | (+Sanov) | 26,052 | 641 | 392 | 1,121 | 11 | 1,437 | 0.162 GB |
| Antihydra | committed | 68,452 | 27,716 | 20,577 | 51,409 (all) | 51,409 | 102,820 | 234 GB |
| | +R1+R2 | 68,452 | 27,716 | 20,577 | 51,408 | 12 | 51,408 | 46.8 GB |
| | +R3 | 68,452 | 5,979 | 4,194 | 11,631 | 12 | 11,631 | 9.70 GB |
| | **+R4** | **74,852** | 1,068 | 658 | 2,110 | 12 | **2,196** | **2.04 GB** |
| | (+NAF) | 75,652 | 789 | 593 | 1,539 | 12 | 1,857 | 1.90 GB |
| | (+Sanov) | 74,852 | 838 | 518 | 1,653 | 12 | 1,694 | 1.66 GB |
| | R3 alone | 68,452 | 5,979 | 4,194 | 11,632 | 11,632 | 23,265 | 53.2 GB |
| | R4 alone | 74,852 | 23,818 | 13,694 | 45,731 | 45,731 | 91,463 | 249 GB |

"main max bits" is the largest `|E|`. With R1 only half of the main entries are large. The dump numbers are
estimates (digits + ≈ 14 index characters per line), validated on the committed pipeline (§1.1).

Final Antihydra dump: 17.9M lines (8.95M of them `±4`), ≈ 1.77 GB of digits + ≈ 0.25 GB of indices + 0.02 GB
border ≈ **2.0 GB**. That is practical on one disk. Expected exporter time: minutes. The entries are ≈ 25× shorter
than today's, where `--count` took 46 min.

---

## 4. Milestones

| id | file(s) | content | lines | depends on |
|---|---|---|---|---|
| **B-F1** | `Tang/FrameG.lean` | `DHyp`, the frame argument for abstract `D` (copy of `Frame.lean` 216–827), `frame_iffG`, `dhyp_Dmat` | 650 | committed Q7 |
| **B-F2** | `Tang/FrameP.lean` | `Lp`, `DmatP`, `EmatP` (Probe2), `dhyp_DmatP`, `DmatP_eq_Dof`, `ehyp_EmatP`, `EmatP_four`, `frame_iffP` | 160 | B-F1 |
| **B-L1** | `Tang/PingPongN.lean` | Probe1: `gmatH`, `genH_injective`, `nielsen`, `idxN`, `phiN`, `phiN_injective`, `phiN_mem_gamma4`, `phiN_ts`, `spanH` | 200 | committed `PingPong` |
| **B-L2** | `Tang/LetterRep.lean` | `LetterRep`, `phi`, `wmat`, `wmat_eq_phi`, `vT`, `frameHyp_vT`, `LT`, `LT_mul_inv`, `LT_inv_mul`, `matN`, `repN`, `repTang` | 150 | B-L1 |
| **B-L3** | `Tang/MembershipN.lean` | `LetterRep.isTrivial_iff_refl` (copy of `Membership.lean` 446–685 for `ρ.phi`) | 260 | B-L2, committed Q9 |
| **B-W1** | `WordProblem/Tietze.lean` | Probe3: `substGen`, `evalW_substGen`, `isTrivial_iff_evalW_of`, `isTrivial_tietze` | 90 | committed `TwoGen` (helpers) |
| **B-W2** | `WordProblem/PowerPres.lean` | `cmax`, `nE`, `kP`, `liftW`, `powW`, `presRelsP`, `presRelsP_length`, `isTrivial_presRelsP_iff`, `isTrivial_commWordP` | 350 | B-W1, committed N7 |
| **B-I1** | `Tang/InstanceB.lean` | `rowHyp_M6S_four`, `rowOrbit_iff_mutEquivS4`; for `ρ : LetterRep k`: `ETB`, `XTB`, `YTB`, `pTB` (+ inj/big/notSq), `quiverOfB`, `quiverOfB_skew`, **`isTrivial_iff_mutEquivB`** | 180 | B-F2, B-L3, committed S-A2–S-A5 |
| **B-E1** | `Exec/PerProgramB.lean` | `simStd_c_lt`, `relsB`, `srcQuiverB`, `tgtQuiverB`, **`std_halts_iff_mutEquivB`**, **`NB_eq`**, Antihydra/K211/K215 instances | 140 | B-I1 (with `repN 2`), B-W2 |
| **B-E2** | `Exec/ExportB.lean` | `letterN4`, `w4N`, normals, `EFP` (per-pair `E` closed form), `pFB`, `prepB`, `prepB_M7S`, `dumpB`, `mem_dumpB`, `mem_dumpStdB_B`, `mem_dumpStdX_B` | 250 | B-E1, committed `ExportS` |
| **B-E3** | `Exec/Group2QuiverB.lean`, lakefile line | CLI `group2quiverB --tm … [-o OUT] [--stats] [--count]` (copy of `Group2QuiverS`'s standard-machine path) + smoke tests on `1RA---` and Antihydra | 280 | B-E2 |
| B-W3 (opt.) | `WordProblem/PowerPresNAF.lean` | signed digits | 80 | B-W2 |
| B-L4 (opt.) | `Tang/PingPongSanov.lean` | `repSanov : LetterRep k` with `φ(a) = U`, `φ(t) = V` | 600 | B-L2 |

Three independent tracks: **F** (B-F1 → B-F2), **L** (B-L1 → B-L2 → B-L3), **W** (B-W1 → B-W2). Then B-I1 → B-E1 →
B-E2 → B-E3. With two agents: agent 1 does F then I1, agent 2 does L then W, then E1–E3 in sequence.

### 4.1 Final statements (B-I1, B-E1)

```lean
namespace Tang
variable {k : ℕ} (ρ : LetterRep k) (rels : List (WordProblem.Word k))
def ETB : Matrix (KT rels) (KT rels) ℤ := EmatP (ρ.vT rels)
def XTB : V4 → KT rels → ℤ := fun a => fRow (ρ.vT rels) (Pi.single a 1)
def YTB (u : WordProblem.Word k) : V4 → KT rels → ℤ := fun a => fRow (ρ.vT rels) (ρ.LT rels u *ᵥ Pi.single a 1)
def pTB : Fr (KT rels) V4 → ℕ := fun f => (2 * mT rels + 5) + idxFr rels f
def quiverOfB (d : V4 → KT rels → ℤ) : Mat (NTS rels) :=
  Matrix.reindex (eTS rels) (eTS rels) (M7S (slimT rels) (ETB ρ rels) (pTB rels) d)
theorem isTrivial_iff_mutEquivB (u : WordProblem.Word k) :
    WordProblem.IsTrivial rels u ↔ MutEquiv (quiverOfB ρ rels (XTB ρ rels)) (quiverOfB ρ rels (YTB ρ rels u))
-- proof: ρ.isTrivial_iff_refl, ← frame_iffP (ρ.frameHyp_vT rels) (ρ.LT rels u) _ (ρ.LT_mul_inv …) (ρ.LT_inv_mul …),
--   DmatP_eq_Dof, rowOrbit_iff_mutEquivS4 (slimT rels) (ehyp_EmatP hv) (EmatP_four hv) pTB_inj pTB_big
--   pTB_notSq (eTS rels)   (as isTrivial_iff_mutEquivS)
end Tang

namespace Exec
open WordProblem Tang StdSim
def relsB (T : StdTM) : List (Word 2) := twoGenRels (presRelsP (simStd T))
def stdWordB (T : StdTM) (l : List ℕ) : Word 2 :=
  twoGenWord (liftW (simStd T) (commWord (simStd T).quads.length (stD T 0) (tapeValS T l)))
def srcQuiverB (T : StdTM) : Mat (NTS (relsB T)) := quiverOfB (repN 2) (relsB T) (XTB (repN 2) _)
def tgtQuiverB (T : StdTM) (l : List ℕ) : Mat (NTS (relsB T)) :=
  quiverOfB (repN 2) (relsB T) (YTB (repN 2) _ (stdWordB T l))
/-- **A standard machine halts iff its two small-entry quivers are mutation equivalent.** -/
theorem std_halts_iff_mutEquivB (T : StdTM) (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    T.Halts l ↔ MutEquiv (srcQuiverB T) (tgtQuiverB T l)
-- (simStd_halts_iff).symm.trans ((isTrivial_commWordP _ _ _).symm.trans
--   ((isTrivial_twoGen_iff _ _).symm.trans (isTrivial_iff_mutEquivB _ _ _)))
theorem NB_eq (T : StdTM) : NTS (relsB T) =
    3200 * ((T.nQ + 1) * (T.nS + 1)) + 800 * Nat.log 2 ((T.nS + T.nQ + 3) ^ 2) + 2852
theorem antihydraB_halts_iff :
    antihydraTM.Halts [] ↔ MutEquiv (srcQuiverB antihydraTM) (tgtQuiverB antihydraTM [])
theorem antihydraB_N : NTS (relsB antihydraTM) = 74852
end Exec
```
All final theorems are unconditional, with standard axioms only.

### 4.2 Exporter notes (B-E2)

`ExportS`'s `rowGS`, `dumpGS`, `mem_dumpGS`, `candS`, `mem_candS_of_ne` are generic in `E p d`, and `quiverOfB`
uses the same index type and numbering `eTSg` as `quiverOfS`. So only the cached arguments change:
`E := EFP m (fun i j => bil4 (V i) (V j))` (per-pair closed form: off-block `−(|A|/2+4) ± A/2`, oriented by
`i < j`; `EmatP_eq_EFP`), `p := pFB m` (`pTB_eq`), `d := dF m V zq` with `V` the normals of `repN` (`Q4` products
of `letterN4`, `toMat_letterN4 : (letterN4 q).toMat = (repN k).wletter q`). Optional speed-up: `gmatH j ^ n =
!![1+8jn, −16j²n; 4n, 1−8jn]` for run-length syllables. No global maximum (`SF`, `KF`) is needed any more.

---

## 5. Risks

1. **FrameG is a 610-line copy.** `Dmat v` occurs in `simp` sets (`simp [Dmat]` in `Dmat_ft`) and in statements.
   Mitigation: replace by `DHyp` fields first (`hD.mate`, `hD.self`, …), keep lemma order, and prove
   `dhyp_Dmat` plus the re-derivation of `frame_iff` as a cross-check.
2. **MembershipN copy.** `Lhat` and its lemmas mention `phi k`. Mechanical, but long `simp` calls. Mitigation:
   state `wmat_eq_phi` and the `coe_phi_*` lemmas for `ρ` first.
3. **PowerPres h1/h2 case analysis.** `quadRels` matches on the direction, and the level words go through
   `Nat.bitIndices`. Mitigation: prove `evalW_powW` (value `g₀^c`) once, and state `evalW_tWordP` analogous to
   `evalW_tWord_hom`. Then each case is a `rw` chain.
4. **`cmax` / `Nat.log`.** `NB_eq` needs `simStd_c_lt` (bounds from `δS`, `dig` macro). `antihydraB_N` needs
   `Nat.log 2 121 = 6` (`decide`).
5. **Python estimates.** The re-implementation matches the committed binary exactly on the largest entries and
   within 1% on the dump. The new numbers are estimates of the same kind. B-E3 must re-measure with
   `group2quiverB --stats --count` on `1RA---` (expected 0.20 GB, largest entry 1,914 bits) before dumping
   Antihydra.
6. **Non-blank input tapes.** The input word keeps plain powers `y^β`, with `β = tapeValS l ≈ M^{|l|}`. That is
   exponential in the tape length, as today. Fine for the blank-tape instances (Antihydra, K211, K215).
7. **Index arithmetic in `PowerPres`** (`Fin (n + 4 + (2E+4))`, levels out of range map to a junk letter).
   Mitigation: state `levX_val`/`levY_val` simp lemmas and only use levels `≤ nE` (from `two_pow_le_of_mem_bitIndices`).
8. **Scope.** Large machines stay impractical. A K211-sized machine (random 212-state table,
   `estimate_big.py`) has `N = 2,059,652`, `mT = 41,192` and ≈ 1.4·10¹⁰ main entries, so after R1–R4 the dump
   is ≈ 2.6 TB (2.2 TB with Sanov letters). It needs the count reductions of BLUEPRINT-S §8 (B2 relator
   sharing, pads).

---

## Appendix: artefacts in `lean/scratch-BITS/` (scratch only)

| file | content | status |
|---|---|---|
| `pipeline.py` | Python re-implementation of the committed chain | matches the binary (§1.1) |
| `measure.py` | per-class breakdown, all-pairs `A_ij` | `antihydra-allpairs.txt` |
| `variants.py` | R1–R4 and variants (letters `committed`/`g01`/`g01h`/`sanov`, powers `none`/`bin`/`binM`/`nafM`/`baseM`, orders, frame `uniform`/`pair`, scales `big`/`small`) | `antihydra-variants*.txt` |
| `breakdown.py` | relator classes after reductions | — |
| `table.py` | cumulative tables | `table-1RA.txt`, `table-AH.txt` |
| `estimate_big.py` | K211-sized estimate (normals only, `mean A ≈ 2 · mean relator bits`) | `estimate-K211size.txt` |
| `stats-1RA.txt` | committed binary `--stats --count` on `1RA---` | 7,396,389,428 bytes, 35,776 bits |
| `Probe1.lean` | R3: half-spaced ping-pong, Nielsen involution, `phiN_injective`, `phiN_mem_gamma4`, `spanH` | compiles |
| `Probe2.lean` | R1: `DmatP`/`EmatP` and all `DHyp` facts, `EmatP_four` | compiles |
| `Probe3.lean` | R4: generic Tietze lemma `isTrivial_tietze` | compiles |

Probes were compiled with `lake env lean scratch-BITS/ProbeN.lean`. The toolchain is
`~/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin`, which is not on the default `PATH`.

---

## Status and handoff (2026-11-30, implementation agent for tracks F and W)

Journal: `docs/bitsize/journal-F.md`. Scratch: `lean/scratch-BF/` (axiom checks, smoke tests).
All files are new and uncommitted. None contains `sorry`, `axiom` or `native_decide`. Every exported theorem
depends only on `[propext, Classical.choice, Quot.sound]` (or a subset). Each file was checked with a targeted
`lake build <module>`.

| milestone | file | lines | main results | status |
|---|---|---|---|---|
| **B-F1** | `Tang/FrameG.lean` | 468 | `DHyp` (the 7 facts), `dhyp_Dmat`, `rowAct_eq_sylG`, `adjointG`, **`frame_iffG`**, plus an `example` re-deriving the committed `frame_iff` | done |
| **B-F2** | `Tang/FrameP.lean` | 266 | `Lp`, `DmatP`, `EmatP`, **`dhyp_DmatP`**, `DmatP_eq_Dof`, `ehyp_EmatP`, **`EmatP_four`**, `abs_EmatP_le`, **`frame_iffP`**, `frame_iffP'` (with `Dof EmatP`) | done |
| **B-W1** | `WordProblem/Tietze.lean` | 125 | `substGen`, `evalW_substGen`, `isTrivial_iff_evalW_of`, **`isTrivial_tietze`**, `substGen_single`, `substGen_invWord` | done |
| **B-W2** | `WordProblem/PowerPres.lean` | 556 | `cmax`, `nE`, `kP`, `liftP`, `liftWP`, `levX`/`levY`, `gXM`…`gYM2`, `powW`, `tWordP`, `presRelsP`, `presRelsP_length`, `PowCons`, `quad_corr`, `piP`, **`isTrivial_presRelsP_iff`**, **`isTrivial_commWordP`** | done |
| part of B-E1 | `WordProblem/PowerPresStd.lean` | 105 | `simStd_c_lt`, `cmax_simStd`, `nE_simStd`, **`presRelsP_simStd_length`** (`4(2Q+2)(nS+1) + 2⌊log₂(nS+Q+3)²⌋ + 6`), `isTrivial_commWordP_std` | done |
| part of B-I1 | `Tang/SlimBound.lean` | 93 | **`rowHyp_M6S_le`** / **`rowOrbit_iff_mutEquivS_le`** (any bound `Kst ≥ 2` instead of `K*`, scales `p_f > Kst`), `rowHyp_M6S_EmatP`, `rowOrbit_iff_mutEquivS_EmatP` (bound 4) | done |
| R1+R2 intermediate | `Tang/InstancePair.lean` | 81 | `ETP`, `pTP` (`= 2mT+5+idx`, `≤ 4mT+8`), `quiverOfP`, `quiverOfP_skew`, **`isTrivial_iff_mutEquivP`**, all with the committed letters | done |

Deviations from the plan above:
* **Renaming.** `liftG`/`liftW` became `liftP`/`liftWP`, because `WordProblem.liftG` already exists (`BaseGroup`).
* **`cmax` is used instead of `M²`.** `nE = log₂ cmax` with `cmax = max M² (max c)`, so `PowerPres` needs no
  hypotheses on `mm`. For standard machines `cmax = MS²` (`cmax_simStd`).
* **`defRelsP` order.** Levels come first, then `X_M, X_{M²}, Y_M, Y_{M²}`.
* **Extra relator.** `presRelsP` starts with `liftWP xyComm`.
* **Input word.** It is `liftWP (commWord …)`, not compressed (§2.4).
* **Smoke tests.** Antihydra has `kP = 62` generators and 186 relators, and its longest relator has 20 letters
  (was 134). These numbers match `variants.py` (`binM, append`). `quiverOfP []` has main entries `±4, ±6`
  (committed: 8198).
* **`Tang/PingPongN.lean` (B-L1, 197 lines, compiles, axioms standard).** I created it before the coordinator moved
  track L to another agent. I have not touched it since. It is Probe1 with a docstring: `gmatH`,
  `genH_injective`, `nielsen`, `nielsen_injective`, `idxN`, `phiN`, `phiN_injective`, `phiN_ts`,
  `phiN_mem_gamma4`, `spanH`. The track-L agent may adopt it or retire it to `old/`.

Remaining (per §4):
* B-L2, B-L3 (track-L agent).
* B-I1 proper, i.e. `InstancePair` generic in `ρ : LetterRep k`. It is a copy of `InstancePair.lean` with `vT` →
  `ρ.vT`, `isTrivial_iff_refl` → `ρ.isTrivial_iff_refl`, `LT` → `ρ.LT`. Everything else (`frame_iffP`,
  `rowOrbit_iff_mutEquivS_EmatP`, `pTP`) is ready.
* B-E1 per-program theorem: `isTrivial_commWordP_std` + `isTrivial_twoGen_iff` + B-I1. The size formula
  follows from `presRelsP_simStd_length`, `mT_eq`, `twoGenRels_length`, `NTS_eq`.
* B-E2, B-E3 exporter.

For the trims agent: `rowOrbit_iff_mutEquivS_le` and `rowHyp_M6S_le` take the bound as a parameter. With
R1, `EmatP_row_four` gives the bound 4, so `Q > K*` in TRIM.md can become `Q > 4`.

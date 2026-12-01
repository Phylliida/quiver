# The band route: digit-weighted mutation lower bound for the ternary Collatz family

Status: blueprint (2026-12-01). The work is split between two agents:

* **DIST agent** (this document's §2–§6): the ternary group `G_tern` and its Collatz correspondence, `λ` and `Δ`,
  the SC2 quiver family, the transfer from mutation words to derivations, and the final assembly.
* **Small-cancellation agent:** generic corridor/band theory over HNN presentations (on
  `SmallCancel/Diagram/`), and the band count `A_joint(u_n) ≥ 2Δ(n) + 2δ(n) + 1`.

Sources: `prover-logs/collatz quiver.txt` (ll. 3807–4222, the weighted theorem; the third and sixth batches),
`docs/collatz/IDEAS.md`, and `DISTANCE-BLUEPRINT.md` §8 (why the binary families cannot work).

**Headline target:**

> For every `n` whose Collatz orbit reaches `1`, every mutation word (with endpoint relabelling) from the ternary
> source to the ternary target of `n` has length at least `8 Δ(n) + 8 δ(n) + 4`.

Here `Δ(n) = Θ(𝒮(n))` is the `λ`-weighted Collatz distance and `δ(n) = cdist n`.


## 0. Status (DIST side, 2026-12-01)

Everything listed here builds and `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`. The axiom
check files are `lean/scratch-DIST/AxiomsT1.lean`, `AxiomsT2.lean`, `AxiomsB2.lean`, `AxiomsB4.lean` and
`AxiomsB4b.lean`.

| Part | File | Main results |
|---|---|---|
| B1 | `Collatz/Tern/{Defs,Graph,Base,Group,Presentation}.lean` | `isTrivial_ternWord_iff`, `collatz3_ac`, `ternHom`, `gens3_inf`, `ext_comp_iff` |
| B3 | `Collatz/Tern/Quiver.lean` | `tern_size : NSC2 ternRels = 620`, `tern_iff` |
| B4 | `Collatz/AreaTransfer.lean` (generic) | `area_of_mutateSeq` |
| B4 | `Collatz/Tern/Transfer.lean` (ternary instance) | `tern_transfer` |
| B2 | `Collatz/Tern/Lambda.lean` | `lam3_le_log`, `lam3_ge_log`, `cdist_le_deltaW`, `exists_wwithin_iff` |
| B5 | `Collatz/Tern/DistanceMain.lean` | `BandLower`, `tern_distance_lower_of_band`, `tern_distance_lower_stop_of_band` |
| B5 | `Collatz/Tern/Digits.lean` | `phi_le_deltaW`, `digits_le_deltaW` (`𝒮(n) ≤ Δ(n) + 6`), `tern_distance_digits_of_band` (`8 𝒮(n) ≤ d + 44`) |

* **Input for the band count:** `Collatz/Tern/ExtWalk.lean` proves **`deltaW_le_ext`**.
  - Setting: a weighted walk `EWWithin wt w x` in the extended graph on `ℤ[1/3]`, where the edge `y → Cext y`
    weighs `wt y`.
  - Statement: if every integer edge weighs at least `2 λ(m/2) + 1`, then a walk starting at the integer `n` has
    weight `≥ DeltaW n`.
  - Proof: project each node to the first integer on its forward orbit. This is the "separating edge" step listed
    under risks in §8.
* **Once `band_lower` exists**, the headline is the one-line instance `tern_distance_lower_of_band band_lower`.

---

## 1. INTERFACE (fixed names; the other agent instantiates against these)

All of these live in **`lean/QuiverMutation/Collatz/Tern/Defs.lean`**, namespace `Collatz.Tern`, with
`open WordProblem`.

| Object | Lean name and type | Meaning |
|---|---|---|
| generators | `Fin 6`: `a = 0, b = 1, t = 2, s = 3, c = 4, p = 5` | the five-generator indices are kept, and `p` is last |
| lift of 5-gen words | `liftW : Word 5 → Word 6` | `Fin.castSucc` on letters |
| carry relator | `carryRel : Word 6` | `p a p⁻¹ a⁻³` |
| relators (10) | `ternRels : List (Word 6)` | `collatzRels.map liftW ++ [carryRel, pComm 2, pComm 3]`, where `pComm j = p g_j p⁻¹ g_j⁻¹` |
| charged relators | `charged : Word 6 → Bool`, `charged r = decide (r ≠ carryRel)` | only the carry is free |
| ternary spelling | `ternA : ℕ → Word 6` | `W₃(n)`: `a^{n%3} · p W₃(n/3) p⁻¹` (empty for `0`); evaluates to `a^n` under the carry |
| `b_n` | `ternBn n : Word 6 := ternA n ++ (1, true) :: invWord (ternA n)` | |
| target word `u_n` | `ternWord n : Word 6 := commC6 (ternBn n)` | `[c, b_n]`, with `commC6 u = (4,true) :: u ++ (4,false) :: invWord u` |
| `ℤ[1/3]` | `Z3 : Subring ℚ` (`q ∈ Z3 ↔ ∃ j m, q * 3^j = m`) | |
| `BS(1,3)` model | `Γ := Multiplicative Z3 ⋊[sc3] Multiplicative ℤ`, `aΓ := inl (ofAdd 1)`, `pΓ := inr (ofAdd 1)` | `pΓ aΓ pΓ⁻¹ = aΓ³` |
| `λ` | `lam3 (k : ℤ) : ℕ` | least length of a `w : Word 2` (letters `0 = a`, `1 = p`) with `evalW ![aΓ, pΓ] w = aΓ ^ k`; `lam3_le` and `lam3_spec` |
| weighted step | `CStepW (m n : ℤ) (e : ℕ) : Prop` | `(m = 2n ∧ e = 2 lam3 n + 1) ∨ (∃ k, m = 2k+1 ∧ n = 6k+4 ∧ e = 2 lam3 k + 1)` |
| weighted distance | `WWithin : ℕ → ℤ → Prop` (base `WWithin 0 1`; `mono`; `step : WWithin w n → (CStepW n n' e ∨ CStepW n' n e) → WWithin (w + e) n'`); `DeltaW (n : ℤ) : ℕ` | `Δ(n)`: least `w` with `WWithin w n` (`0` off the component of `1`); `deltaW_spec`, `deltaW_le` |
| `δ` | `Collatz.cdist (n : ℤ) : ℕ` (existing, `Collatz/Distance.lean`) | undirected distance to `1` |
| derivations | `Tang.dval (D : List (Word 6 × Word 6 × Bool)) : FreeGroup (Fin 6)` (existing, `Tang/CompileN.lean`) | `∏ mk c · (mk r)^{±1} · (mk c)⁻¹` |

**The band theorem the other agent proves** (expected file `lean/QuiverMutation/SmallCancel/...` or
`Collatz/Tern/Band.lean`, their choice; name fixed):

```lean
theorem Collatz.Tern.band_lower (n : ℕ) (hn : ∃ k, collatz^[k] n = 1)
    (D : List (Word 6 × Word 6 × Bool)) (hD : ∀ q ∈ D, q.2.1 ∈ ternRels)
    (hv : Tang.dval D = FreeGroup.mk (ternWord n)) :
    2 * DeltaW n + 2 * cdist n + 1 ≤ D.countP (fun q => charged q.2.1)
```

(`D.length` on the right is also fine for the assembly; the charged count is the natural statement.)

**The model of `G_tern` the other agent may use for side-word arguments** (`Collatz/Tern/Group.lean`, built by
DIST):
* `B3 := FreeGroup Γ ⋊ Γ` (`Γ` acting on the basis by left multiplication) is `BS(1,3) ∗ ⟨b⟩`.
  Projecting `B3 → Γ` kills `b`.
* `tern3Tower` is the tower of the `t`, `s` data, with `tGen3 = ⟨b₁, t, s⟩` and `CG3` the `c`-extension.
* `ternHom : PresentedGroup (relSet ternRels) →* CG3`. A word equality in `G_tern` therefore maps to `CG3`. For
  words in `{a, p}` it lands in `B3`, and after projection gives `evalW ![aΓ, pΓ]`-equalities in `Γ`. This is how a
  band-side prefix representing `a^k` is charged at least `lam3 k`.

---

## 2. B1: the ternary group and its Collatz correspondence (DIST)

Files: `Collatz/Tern/Defs.lean` (interface), `Collatz/Tern/Graph.lean`, `Collatz/Tern/Base.lean`,
`Collatz/Tern/Group.lean`, `Collatz/Tern/Presentation.lean`.

1. **Extended graph** (`Graph.lean`). On `Z3`: `x` is even iff `x/2 ∈ Z3`; every element is exactly one of
   even/odd. `EStep m n`: `m = 2n` or `m = 2k+1 ∧ n = 6k+4` (`k ∈ Z3`). It is functional:
   `n = Cext m`, with `Cext x = x/2` or `3x+1`. Hence `EqvGen EStep x y ↔ ∃ i j, Cext^[i] x = Cext^[j] y`.
   `Cext` agrees with the integer map on `ℤ` and preserves `ℤ`, so
   **`ext_comp_iff : (n : Z3) ∈ C₁ ↔ n ∈ compOne`** for `n : ℤ`, where `C₁` is the `EStep`-component of `1`.
2. **Base** (`Base.lean`). `Γ`, `B3 = FreeGroup Γ ⋊ Γ`, `b_γ = inl (of γ)`, `A3 = inr aΓ`, `P3 = inr pΓ`,
   `B3₀ = b_1`.
   * `θ3 M c : B3 →* B3` is `a ↦ a^M`, `p ↦ p`, `b ↦ b_{(c,0)}`. On the basis it is `γ ↦ θΓ M γ · (c, 0)`, i.e.
     `(v, k) ↦ (M v + 3^k c, k)`. It is injective for `M ≠ 0`.
   * `Cl`/`retr`/`TS` are generalized from `Collatz/Base.lean` to the index type `Γ`, with the goodness criterion
     `θ3_mem_TS_iff_of_preimage`.
3. **Tower** (`Group.lean`). `tDatum3 : θ3 1 0 ↦ θ3 2 0` and `sDatum3 : θ3 6 4 ↦ θ3 2 1`, via the generic
   `WordProblem/Tower.lean`. Then `tGen3`, `CG3`, `t_comm_iff`. Goodness holds for
   `S = {(x, 0) : x ∈ C₁}`; level `k ≠ 0` is trivially fine, and level `0` is the `EStep` invariance. Result:
   **`collatz3_ac : [c, b_n] = 1 in CG3 ↔ n ∈ compOne`**.
4. **Presentation** (`Presentation.lean`). `ternHom` checks the 10 relators in `CG3`. Then `ternA_eval`
   (`W₃(n) = a^n` under the carry) and **`isTrivial_ternWord_iff : IsTrivial ternRels (ternWord n) ↔ ∃ k,
   collatz^[k] n = 1`**.
   * (⇐) maps the 5-gen certificate along `liftW`, using `isTrivial_collatzWord_iff'`.
   * (⇒) goes through `ternHom` and `collatz3_ac`.
5. **Infinite order** of the six generator images in `CG3`. `a`, `p` go via `B3 → Γ`, `b` via `FreeGroup`, and
   `t`, `s` via `towerLift` to `ℤ`; `c` uses `HNNExtension.lift` to `ℤ`. This is needed by B4.

## 3. B2: `λ` and `Δ` (DIST)

`Defs.lean` holds the definitions; `Collatz/Tern/Lambda.lean` holds the theorems.
* `lam3_le_ternary`: the explicit spelling gives `lam3 k ≤ 4 ⌊log₃ |k|⌋ + 2` (using the balanced or plain ternary
  word).
* `lam3_ge`: `2 ⌊log₃ |k|⌋ + 1 ≤ lam3 k` for `k ≠ 0`. Heights: a word whose prefix `p`-exponents stay in
  `[−h', h]` and that returns to height `0` has `≥ 2(h + h')` `p`-letters, and its `a`-letters contribute
  `|Σ ε_i 3^{h_i}| ≤ (#a)·3^h`.
* Optional: the exact formula `lam3 k = min_{h, c} (2h + Σ |c_j|)`.
* `deltaW` basics: `deltaW_spec`, `exists_wwithin_iff : (∃ w, WWithin w n) ↔ n ∈ compOne`, and
  `cdist_le_deltaW` (every edge weighs `≥ 1`).

## 4. B3: the 620-vertex SC2 family (DIST)

`Collatz/Tern/Quiver.lean`, with letters `repNP 5` (`k + 1 = 6`):
* `NSC2 ternRels = 4 · ((2·6 + 2)(10 + 1)) + 4 = 620` (`tern_size`).
* `srcT : Mat 620`, `tgtT n : Mat 620` (casts of `quiverOfSC2 (repNP 5) ternRels (XTP …)` / `(YTP … (ternWord n))`).
* **`tern_iff : (∃ k, collatz^[k] n = 1) ↔ MutEquiv srcT (tgtT n)`**, via the generic
  `isTrivial_iff_mutEquivSC2` and `isTrivial_ternWord_iff`.

The target entries have `O(log n)` bits, because `ternA` has length `O(log₃ n)`.

## 5. B4: the transfer, mutation words to derivations (DIST)

`Collatz/AreaTransfer.lean` (**done**, 577 lines; instantiated in `Collatz/Tern/Transfer.lean` as `tern_transfer`), generic in the presentation. The statement:

```lean
theorem area_of_mutateSeq (ρ : LetterRep k) (rels : List (Word (k+1))) (u : Word (k+1))
    {P : Type*} [Group P] (g : Fin (k+1) → P) (hrel : ∀ r ∈ rels, evalW g r = 1)
    (hinf : ∀ j (n : ℤ), g j ^ n = 1 → n = 0)
    {ks : List (Fin (NSC2 rels))} {π}
    (h : mutateSeq ks (quiverOfSC2 ρ rels (XTP ρ rels)) = relabel π (quiverOfSC2 ρ rels (YTP ρ rels u))) :
    ∃ D, (∀ q ∈ D, q.2.1 ∈ rels) ∧ Tang.dval D = FreeGroup.mk u ∧ 4 * D.length ≤ ks.length
```

Proof:
1. D1 (`refl_len_of_mutateSeq`) gives `ℓ` reflections with `4ℓ ≤ d`, and `pairsOf_eq_of_prod` gives the
   free-group identity `[x, subst u] = ∏_{i<ℓ} c_i n_i^{±2} c_i⁻¹` over the normals `n_i ∈ gListP rels`.
2. *Action.* Take `Ω = Bool × P` and `X = Ω → F(k+1)`, with maps of "wreath" form `z ↦ (q ↦ y(q) · z(σ q))`, where
   `σ` permutes `Ω` and acts on the `Bool` sheet by `id` or `not`:
   * `x` swaps the sheets.
   * The letters of generator `j` act on sheet `tt` only: `J_j z (tt, ā^m r) = a_j^{2m} z(tt, ā^{−m} r)` (the
     coset reversal of `⟨ā_j⟩`, twisted by `a_j^{2m}`), and `J_j A_j`, where `A_j z (tt, ω) = a_j z(tt, ā_j⁻¹ ω)`.
   * `J_j` and `J_j A_j` are involutions, since `J A J = A⁻¹` forces exactly the multipliers `a^{2m}`. This needs
     `ā_j` of infinite order, so the exponent `m` is unique.
   * Then `ψ(subst w) z (tt, ω) = w · z(tt, w̄⁻¹ ω)`, and `ψ(subst r)` is pointwise left multiplication by `r` on
     sheet `tt` (because `r̄ = 1`).
3. *Cheapness.* `Cheap β Φ` means `Φ` is pointwise left multiplication by elements of area `≤ β(sheet)`. It is
   closed under products (`β + β'`), and under conjugation by wreath maps (`β ∘ sheet-perm`, which preserves
   `β ff + β tt`). Each `ψ(n_i)²` is cheap with total budget `≤ 2`, so `ψ([x, subst u])` is cheap with
   `β ff + β tt ≤ 2ℓ` (the D4 `pairsOf` recursion).
4. *Read-off.* On the constant function `1`, `ψ([x, subst u])` gives `u` on sheet `ff` and `u⁻¹` on sheet `tt`.
   So `area(u) ≤ min(β ff, β tt) ≤ ℓ ≤ d/4`.

Unlike the affine invariant of D4, this transfer loses nothing: it returns an actual derivation, so any area lower
bound (the band theorem) applies directly.

## 6. B5: assembly (DIST)

`Collatz/Tern/DistanceMain.lean`:

```lean
theorem tern_distance_lower (n : ℕ) (h : ∃ k, collatz^[k] n = 1) (ks : List (Fin 620)) (π)
    (hw : mutateSeq ks srcT = relabel π (tgtT n)) :
    8 * DeltaW n + 8 * cdist n + 4 ≤ ks.length
```

This is `area_of_mutateSeq` (with `P = CG3`, `hrel` from `ternHom`, `hinf` from B1.5) plus `band_lower`.

Corollaries: `8 T(n) − 4 ≤ …` (`Δ ≥ δ`), and with B2's `lam3_ge`, `d = Ω(𝒮(n))`.

## 7. Risks

* B1.2–B1.3 redo `Collatz/Base` and `Group` over `Γ`. The tower machinery is generic, so this is mostly
  volume.
* B4 is new but elementary. The delicate parts are the infinite-order requirement and the sheet bookkeeping.
* `band_lower` (other agent) is the crux.
* Interface fragility: if the other agent's argument needs `λ` in different coordinates (e.g. words in
  `{a², p}`), note that `⟨a², p⟩ ≅ BS(1,3)` via `a² ↦ a`. I will add `lam3_sub` (length in the generators
  `a^M, p`, with `M ∈ {2, 6}`) on request.

---

## 8a. Interface for the diagram-free half (DIST; coordinator split of 2026-12-01)

**Status: all done** (2026-12-01; standard axioms, `lean/scratch-DIST/Axioms8a.lean`). The files are `Tern/Britton.lean`,
`Tern/CUses.lean` and `Tern/KStruct.lean`. The one change from the text below: `K3` is a `noncomputable def`.

There is also `Tern/BandSplit.lean`, which proves **`bandLower_of_ts`**. It says `band_lower` follows from the
`t,s`-count alone:

```lean
(∀ n, (∃ k, collatz^[k] n = 1) → ∀ D, (∀ q ∈ D, q.2.1 ∈ ternRels) → dval D = mk (ternWord n) →
   2 * DeltaW n ≤ D.countP (fun q => charged q.2.1 && !isCRel q.2.1)) → BandLower
```

So the diagram half only has to prove the `t,s` region bound.

DIST proves the items below and the diagram half targets them. All of them are in namespace `Collatz.Tern`, with
`open WordProblem Multiplicative Collatz`. Names and signatures are fixed; arguments may be added only if the
diagram half asks.

### (I) `|b_n|_H ≥ 2δ(n) + 1` on the ternary tower — `Collatz/Tern/Britton.lean`

This is the D3 graded-Britton argument (`Collatz/BrittonCount.lean`, `GradedHNN.lean`, which are generic) instantiated
at `tern3Tower`. The radius sets are level-0 extended balls; extended distance is compared with `cdist` by the
first-integer projection.

```lean
noncomputable def hgen3 : Fin 3 → tern3Tower.P := ![tern3Tower.emb (bx 1), tL3, sL3]   -- b₁, t, s
noncomputable def heval3 (w : List (Fin 3 × Bool)) : tern3Tower.P :=
  (w.map fun p => if p.2 then hgen3 p.1 else (hgen3 p.1)⁻¹).prod
noncomputable def hlen3 (k : tern3Tower.P) : ℕ          -- least length of a heval3-word for k; 0 off tGen3
theorem heval3_length_ge {n : ℤ} {w : List (Fin 3 × Bool)} (hw : heval3 w = tern3Tower.emb (bx n)) :
    2 * cdist n + 1 ≤ w.length
theorem hlen3_bx_ge {n : ℤ} (hn : n ∈ compOne) : 2 * cdist n + 1 ≤ hlen3 (tern3Tower.emb (bx n))
theorem hlen3_gen_mul_bound (p : Fin 3 × Bool) (k : tern3Tower.P) :
    hlen3 ((if p.2 then hgen3 p.1 else (hgen3 p.1)⁻¹) * k) ≤ hlen3 k + 1 ∧
      hlen3 k ≤ hlen3 ((if p.2 then hgen3 p.1 else (hgen3 p.1)⁻¹) * k) + 1
```

The file also contains the unweighted extended ball `EWithin` and `cdist_le_ext` (an extended walk of length `ℓ`
from the integer `n` gives `cdist n ≤ ℓ`).

### (II) c-uses `≥ 2δ(n) + 1`, diagram-free — `Collatz/Tern/CUses.lean`

The proof uses an affine action of `F(a,b,t,s,c,p)` on `ℤ^{tern3Tower.P}`: `a, b, t, s, p` act by left translation and
`c` by translation by `hlen3`. The carry, the `t,s`-relators and `[p,t]`, `[p,s]` act trivially; a `c`-relator is a
translation bounded by `1`; and `[c, b_n]` translates the coordinate `b_n` by `hlen3 b_n`.

```lean
def cRels3 : List (Word 6) :=
  [liftW (commC [(gt, true)]), liftW (commC [(gs, true)]), liftW (commC (bnWord 1))]  -- [c,t], [c,s], [c,b₁]
def isCRel (r : Word 6) : Bool := decide (r ∈ cRels3)
theorem isCRel_charged {r : Word 6} (h : isCRel r = true) : charged r = true
theorem c_uses_ge (n : ℕ) (hn : ∃ k, collatz^[k] n = 1) (D : List (Word 6 × Word 6 × Bool))
    (hD : ∀ q ∈ D, q.2.1 ∈ ternRels) (hv : Tang.dval D = FreeGroup.mk (ternWord n)) :
    2 * cdist n + 1 ≤ D.countP (fun q => isCRel q.2.1)
```

So `band_lower` reduces to the `t,s`-count: `2 * DeltaW n ≤ D.countP (fun q => charged q.2.1 && !isCRel q.2.1)`.

### (III) The `K`-structure — `Collatz/Tern/KStruct.lean`

Everything here is in the model `B3 = FreeGroup Γ ⋊ Γ ≅ BS(1,3) ∗ ⟨b⟩` (`Collatz/Tern/Base.lean`). A word over
`a, b, p` maps there by `evalW`, and `ternHom` followed by projection carries `G_tern`-equalities of base words.

```lean
-- K = ker(B3 → Γ) is inl (FreeGroup Γ): free on the letters b_γ = bb3 γ
def K3 : Subgroup B3 := SemidirectProduct.rightHom.ker
theorem mem_K3_iff (x : B3) : x ∈ K3 ↔ x.right = 1
theorem mem_K3_iff' (x : B3) : x ∈ K3 ↔ ∃ f : FreeGroup Γ, x = SemidirectProduct.inl f
-- reduced forms: letters of a product come from the factors (signs kept)
theorem mem_toWord_mul {x y : FreeGroup Γ} {q : Γ × Bool} (h : q ∈ (x * y).toWord) :
    q ∈ x.toWord ∨ q ∈ y.toWord
theorem mem_toWord_prod (l : List (FreeGroup Γ)) {q : Γ × Bool} (h : q ∈ l.prod.toWord) :
    ∃ x ∈ l, q ∈ x.toWord
-- the associated subgroups act on K-letters by the index maps eaff (p-exponent preserved: eaff_right;
-- on level 0, x ↦ M x + c: eaff_inl); reduced-letter descent through θ3:
theorem toWord_map_of_injective {e : Γ → Γ} (he : Function.Injective e) (f : FreeGroup Γ) :
    (FreeGroup.map e f).toWord = f.toWord.map (fun q => (e q.1, q.2))
theorem mem_toWord_θ3 {M : ℤ} (c : ℤ) (hM : M ≠ 0) (g : B3) (γ : Γ) (s : Bool) :
    (γ, s) ∈ (θ3 M c g).left.toWord ↔ ∃ δ, eaff M c δ = γ ∧ (δ, s) ∈ g.left.toWord
-- corridor sides: words in the generators (a^M, p, b_c) of the associated subgroup θ3 M c (B3);
-- (M, c) = (1,0), (2,0) for t and (2,1), (6,4) for s
noncomputable def sideGen (M c : ℤ) : Fin 3 → B3 := ![A3 ^ M, P3, bb3 (cΓ c)]
theorem sideGen_eq (M c : ℤ) (j : Fin 3) : sideGen M c j = θ3 M c (![A3, P3, b3] j)
-- the cost bound: placing the level-0 letter b_{Mk+c} and returning to K costs ≥ 2 λ(k) + 1
theorem side_cost_ge {M : ℤ} (c : ℤ) (hM : M ≠ 0) (w : List (Fin 3 × Bool)) (k : ℤ) (s : Bool)
    (hK : (evalW (sideGen M c) w).right = 1)
    (hb : (SemidirectProduct.inl (ofAdd (((M * k + c : ℤ)) : Z3)), s) ∈ (evalW (sideGen M c) w).left.toWord) :
    2 * lam3 k + 1 ≤ w.length
```

For the integer edge `m → C(m)`, the weight `wtI m = 2 lam3 (m/2) + 1` used in `deltaW_le_ext` is exactly the bound
of `side_cost_ge`: take `k = m/2`, with `(M, c) = (1,0)/(2,0)` for even `m` and `(2,1)/(6,4)` for odd `m`.

---

## 8. The band theorem `band_lower` (small-cancellation agent): plan, estimate, risks

Target: `Collatz.Tern.band_lower` exactly as in §1. Notation: `B = BS(1,3)`, `A' = B * ⟨b⟩`, `G₁` = the `c`-free
group, `H = ⟨b₁,t,s⟩`. `K = ker(A' → B)` is free on `b_γ = γbγ⁻¹` (`γ ∈ B`). Associated subgroups:
`X_t = ⟨a²,p,b⟩ → A'`; `X_s = ⟨a²,p,b₁⟩ → Y_s = ⟨a⁶,p,b₄⟩`. Both act on `K`-letters by index maps that preserve
the `p`-exponent; on the slice `ℤ[1/3]` these are the extended Collatz edges.

**Decomposition.** Charged = (`c`-relator uses) + (`t,s`-relator uses, including `[p,t]`, `[p,s]`), and the two
bounds add.
1. **`c`-uses ≥ 2δ(n)+1, diagram-free** (log, sixth batch §2). Use the semidirect product `(G₁ → ℤ) ⋊ G₁`, with
   `c ↦ (f, 1)`, `f = min(|·|_H, D)`, and every other letter mapped to its image.
   - The carry and the `t,s`-relators map to `1`; each `c`-relator maps to a translation that is at most 1 in
     every coordinate.
   - Evaluating at coordinate 1 gives `#c-uses ≥ D = |b_n|_H`.
2. **Corridor lemma (CL).** Let `w` be a cyclic word with stable letters, and fix a derivation of `w` with charged
   count `N`.
   - Then `w` has a rotation `x^{−ε} u x^{ε} α`, with `u` stable-free and `v` a word over the associated generators,
     such that `u = v` in the base group.
   - Moreover there are derivations of `u v⁻¹` and of `θ(v) α` whose counts, plus `|v|`, are `≤ N`.
   - Proof: van Kampen with face weights, with the boundary folded to `w`. Two cyclically consecutive stable
     letters are joined by a corridor. Cut along it (merge chain, then a φ-split, which disconnects by genus ≥ 0).
     Then apply converse van Kampen with face count.
   - Annuli never need to be removed.
3. **`t,s`-uses ≥ 2Δ(n).**
   - Apply CL to `c` on `u_n`. This gives two pieces with boundaries `b_n σ⁻¹` and `σ b_n⁻¹`, with `σ` an `H`-word.
     Killing `c` is a homomorphism under which the `c`-relators become trivial.
   - **Region bound:** `Area_ts(b_n σ⁻¹) ≥ Δ(n)`.
     - Iterating CL gives the excursion tree. Each tree edge's value lies in `K ∩ X_e`, and the area is at least
       `Σ ℓ_{X_e}(value)`.
     - The letter `b_{a^n}^{±1}` of the root relation occurs in the reduced form of one factor (a free-group fact).
       It descends a tree path through `θ`-relabelled letters down to a `b₁`-block.
     - Each tree edge costs `≥ 2|γ|_{⟨a²,p⟩} + 1`: the word must place a `b`-letter at projection `γ` and return to 1.
       This is `2 lam3 k + 1`.
     - Distinct tree edges are distinct corridors, so the sum is at least the extended weighted distance.
     - The extended graph is functional, hence unicyclic on the component of `1`. Every edge off the cycle on the
       forward orbit of `n` separates, so the extended distance is `≥ DeltaW n`.
   - *Note:* the log's "the tracked occurrence crosses each band at most once" does not exclude a walk that uses two
     `b`-letters of the same corridor, where the λ-bound fails. Descending along a single letter of the
     **reduced** forms excludes this.
4. **`|b_n|_H ≥ 2δ(n)+1`:** the same descent, counting two stable letters per tree edge plus one `b₁`-block.

**Estimate** (new files `SmallCancel/Corridor/*.lean`, `SmallCancel/Band/*.lean`):

| part | lines | risk |
|---|---|---|
| face weights; van Kampen from `dval`; boundary folding keeps weight | 0.8–1.2k | low |
| genus ≥ 0 for rotation systems (deletion never raises genus) | 0.4–0.7k | medium |
| corridor pairing (two involutions on stable darts); consecutive matched pair | 0.8–1.2k | medium |
| cutting along a corridor (merge chain + φ-split, readings, disconnection) | 1.5–2.5k | **high** |
| converse van Kampen with face count | 0.8–1.5k | medium |
| CL assembly; excursion trees | 0.6–1k | medium |
| `K`-structure of `A'`, index maps, reduced-letter descent, `ℓ_X ≥ 2|γ|+1` | 1.5–2.5k | medium |
| extended graph weights, unicyclic ⇒ `≥ DeltaW` | 0.5–0.9k | medium |
| affine action, `|b_n|_H`, assembly of `band_lower` | 0.8–1.2k | low |
| **total** | **8–13k** | |

**Risks.**
- (high) Cutting and disconnection: the face-reading bookkeeping through L merges, and genus ≥ 0 by induction over
  deletions.
- (medium) Identifying `X_e ∩ K` as free factors on index sets in DIST's model `B3 = FreeGroup Γ ⋊ Γ`, with `θ3`
  acting letterwise. It should be direct in that model.
- (medium) Non-integer indices: the comparison with `DeltaW` (integer walks) needs the separating-edge argument in
  the extended functional graph. DIST's `Cext` and `ext_comp_iff` are the inputs.
- Order: the generic layer first (weights → genus → corridors → cutting → converse van Kampen → CL), then the
  instantiation against `Collatz/Tern/Defs.lean`.

### 8.9 Status (small-cancellation agent, 2026-12-01): DONE

`band_lower : BandLower` is proved, sorry-free, axioms `propext, Classical.choice, Quot.sound`
(`lean/scratch-SC2/AxiomsBand.lean`). Files (new, uncommitted): `lean/QuiverMutation/SmallCancel/Corridor/*`
(generic corridor layer, 2399 lines) and `lean/QuiverMutation/SmallCancel/Band/*` (instance, 1800 lines):

* `Band/Top.lean`: **`ts_bound`** (`2 * DeltaW n ≤ D.countP (fun q => charged q.2.1 && !isCRel q.2.1)` for
  every derivation of `ternWord n`, no convergence hypothesis needed), **`band_lower := bandLower_of_ts …`**,
  **`tern_distance_lower`** (`8 Δ(n) + 8 δ(n) + 4 ≤ d`), **`tern_distance_lower_stop`** (`16 T(n) ≤ d + 12`).
* Route: `ternWord n` is reduced (`CCut.isReduced_ternWord`); diagram by `bouquet_tok` + `fold_reduce_tok`;
  `cut_corridor` along the `c`-corridor (side pieces `t^±, s^±, a b^± a⁻¹`, table `cface_table`, decided);
  killing `c` (`ckill`, `region_word`) leaves two regions with `c`-free relators, boundaries `sideB · b_n` and
  `b_n⁻¹ · sideA`; `region_bound` (Loop.lean, induction on the number of `t,s`-letters) pinches an innermost
  `t,s`-corridor after the first segment (`pinch_linear`), values the pinched arc in the tower via `gT6`
  (`valB_eq_one`), certifies the new side letters (`cert_side`: `side_cost_ge` pays the extended edge weight
  `wtE`), keeps `SegOK (Cert R) β` (`segOK_replace`, `segOK_red`), and pays the corridor length out of the token
  count (`PinchTok`, `sum_le_costL`); at the end `β ∈ KC (Cert N)`, so `n` has an extended walk of weight `≤ N`
  and `deltaW_le_ext` gives `Δ(n) ≤ N`. The two regions use disjoint face tokens, so `N₁ + N₂ ≤ #t,s-uses`.

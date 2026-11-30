# Slope references are unique up to rotation: a proof (2026-11-29, draft for checking)

Target: `PROVER-PROMPT-SLOPEREF.md`, Theorem (a) and (b). We use the facts listed there: Theorem M, the transport of
slopes, the source step, the existence lemma, and Caldero–Keller with the reflection–slice correspondence.

## Setting
* `Q` is connected wild acyclic, and `𝒯` is the transjective component of `D^b(mod kQ)`, a translation quiver
  `ℤQ^op` whose τ-orbits are bi-infinite.
* For `X ∈ 𝒯` put `u(X) = p(X)/q(X) > 0`, the ratio of the Perron functionals (`p(X)q(X) > 0` on `𝒯`).
* `[τX] = Φ[X]` in `K₀`, and the functionals scale under `Φ`, so `u(τX) = ρ²u(X)` for every `X ∈ 𝒯`. This
  matches `u(τ^{−m}P_i) = ρ^{−2m}u(P_i)`.
* **Theorem M:** if `X ≇ Y` and `Hom(X,Y) ≠ 0`, then `u(X) > u(Y)`. In particular every arrow `X → Y` of `𝒯`
  (an irreducible map) has `u(X) > u(Y)`.

## Step 1. Window cuts are sections
For `c > 0` let `W(c) = {X ∈ 𝒯 : c ≤ u(X) < ρ²c}`.
* **One object per τ-orbit.** Along an orbit, `u(τ^kX) = ρ^{2k}u(X)` is a two-sided geometric progression with
  ratio `ρ² > 1`. So exactly one `k` puts it in `[c, ρ²c)`.
* **Section property.** Let `X ∈ W(c)` and let `X → Y` be an arrow. In `ℤQ^op` the mesh gives `Y → τ⁻¹X`, so by
  Theorem M, `u(X) > u(Y) > u(τ⁻¹X) = ρ⁻²u(X)`.
  * If `u(Y) ≥ c`, then `Y ∈ W(c)`, since `u(Y) < u(X) < ρ²c`.
  * Otherwise `c > u(Y) > ρ⁻²u(X) ≥ ρ⁻²c`, so `u(τY) = ρ²u(Y) ∈ (c, ρ²c)`, and `τY ∈ W(c)`.
  * The symmetric statement holds for arrows `Y → X`, using `τX → Y`.
* **Conclusion.** `W(c)` meets every τ-orbit once and is closed under "for an arrow at `X`, the neighbour or its
  τ-translate", so it is a section (slice) of `ℤQ^op`. Connectedness follows from connectedness of `Q` and
  the arrow property.
* **Its quiver.** The full subquiver of `𝒯` on `W(c)`, made opposite, is an acyclic quiver `R(c)` in the
  reflection class of `Q`. Its projectives correspond to the objects of `W(c)`.
* **It is a slope reference.** Transport of slopes gives `u_{R(c)}(P′_a) = C·u(X_a)` for the objects `X_a` of
  `W(c)` and one constant `C > 0`. These lie in `[Cc, ρ²Cc)`.

## Step 2. Consecutive window cuts differ by rotations
* **Where the cut changes.** As `c` increases through one period `[c₀, ρ²c₀)`, `W(c)` changes only when `c`
  passes a value `u(X)` with `X ∈ W(c)`, which is then a minimal element of the window. At that moment `X`
  leaves and `τX` enters (`u(τX) = ρ²u(X)`, just at the top of the new window). Exactly the objects with
  `u = u(X)` (ties) are replaced simultaneously.
* **This is a rotation.** In `R(c)` the minimal-slope vertex `X` is a source: arrows of `R(c)` are opposite to
  arrows of `𝒯`, and those go from larger to smaller `u` (Theorem M). Replacing `X` by `τX` in the slice is the
  reflection at that source (reflection–slice correspondence).
* **Ties.** Two objects with equal `u` are not joined, since an arrow forces strict inequality. So their
  simultaneous replacement is a composition of commuting rotations, in any order.
* **The period.** After a full period `W(ρ²c) = τW(c)`, whose quiver is the same up to relabelling.
* So the window cuts within one period give at most `n` quivers up to relabelling (one per residue of `log u`
  modulo `2 log ρ`), each obtained from the previous one by rotations.

## Step 3. Every slope reference is a window cut
* Let `R` be a slope reference in the mutation class of `Q`.
* By Caldero–Keller, `R` is obtained from `Q` by sink/source reflections and a relabelling. By the
  reflection–slice correspondence, starting from the slice of projectives of `Q`, the projectives of `R`
  correspond to a slice `S_R ⊂ 𝒯`, with `R` the opposite of the quiver of `S_R`.
* Transport of slopes, with the frame sending the projectives of `R` to the objects of `S_R`, gives
  `u_R(P′_a) = C·u(X_a)` for `X_a ∈ S_R` and one constant `C > 0`.
* `R` is a slope reference, so the `u_R(P′_a)` lie in a window `[d, ρ²d)`, and the `u(X_a)` lie in
  `[d/C, ρ²d/C)`. The slice `S_R` has one object per τ-orbit, all in that window, so `S_R = W(d/C)` by the
  uniqueness in Step 1.
* So `R` is (a relabelling of) `R(d/C)`. By Step 2, any two slope references are related by rotations and a
  relabelling, and there are at most `n` up to relabelling. **This proves (a).**

## Step 4. Polynomial computation (b)
* **Existence.** From `Q`, repeat: sort by slope, and if the window condition fails, mutate at the minimal-slope
  vertex (a source). At most `n²` steps (potential argument, proved). Each step:
  * computes the order of the slopes, which are ratios of adjugate entries at `ρ`. That is `O(n²)` exact sign
    tests in `ℚ(ρ)`, each polynomial;
  * does a source mutation, which changes signs only, so all entries stay bounded by the input's.
* **Rotations.** `n` further rotations list all slope references up to relabelling. The slopes after a step need
  not be recomputed from scratch: the moved vertex's slope is multiplied by `ρ²` (source step).
* **Total.** Polynomial in `n` and `s`. **This proves (b).**

## Points to double-check
1. ~~`u(τX) = ρ²u(X)` on all of `𝒯`.~~ **Checked.** The writeup's Lemma `axis`(c),
   `φ_{ρ⁻²u} = ρ⁻¹φ_u∘Φ`, gives `q(Φx) = ρ⁻¹q(x)` and `p(Φx) = ρp(x)` by comparing coefficients of `u`. So
   `u(Φx) = ρ²u(x)` for every class. This also covers the junction `τP_i = I_i[−1]`, since `u` is a ratio and
   is unchanged by the sign of the class.
2. The section characterization in `ℤQ^op`: "one per orbit plus the arrow property" implies a section, and its
   opposite quiver is the reflected quiver. This is standard, but cite precisely (e.g. Happel, ASS IX.5 or
   VIII.1).
3. The reflection–slice correspondence for acyclic quivers in the mutation class: CK06 plus APR tilting
   (Happel's derived equivalences send slices to slices).
4. The transport constant `C` is the same for all vertices (`ratY_transport` in Lean: "one constant c > 0").

If these hold, the SLOPEREF prover prompt is answered. It can still be sent as an independent check.

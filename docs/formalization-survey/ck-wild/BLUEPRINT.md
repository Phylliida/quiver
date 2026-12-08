# Caldero–Keller for connected wild acyclic quivers: blueprint (agent CKW, 2026-12-07)

**Goal.** In Lean, with standard axioms only and no extra hypotheses:

> **Theorem CK-wild.** Let `Q` be skew, acyclic and connected, with `cartan Q` not positive
> semidefinite, and let `Q'` be acyclic with `MutEquiv Q Q'`. Then `ReflEquiv Q Q'`.

This is the wild half of Caldero–Keller, *From triangulated categories to cluster algebras II*,
Ann. Sci. ENS 39 (2006), Thm 4. The positive semidefinite (Dynkin/affine) half is agent CKF's task.

> **Status (2026-12-07): formalized.** `QuiverMutation.CKWild.calderoKeller_wild`
> (`lean/QuiverMutation/CKWild/Main.lean`) and the by-product
> `QuiverMutation.CKWild.braidOrbit_theoremA_wild` (§6, `CKWild/TheoremA.lean`). Both depend only on
> `propext`, `Classical.choice`, `Quot.sound` (`CKWild/CheckAxioms.lean`). 1257 new lines in
> `CKWild/` (`Refl`, `Core`, `Main`, `BraidOrbit`, `SliceTransport`, `TheoremA`, `CheckAxioms`).
> The Lean proof of the main theorem follows §4 step by step. §6 uses the variant "slice to slice"
> (§6.1), which needs no slope references and proves that `Q'` is connected instead of assuming it.

**Verdict.** The proof below needs **no new mathematics beyond results that are already formalized in
the library**. The point that the 2026-11-14 assessment ("research level: acyclic seeds are slices")
missed: one should not try to prove anything about the `c`-vectors of the acyclic seed itself. Their
Gram matrix is the companion of `Q'` in the Speyer–Thomas order, which is in general **not** a
topological order of `Q'` (example in §2.1), and nothing forces the `c`-vectors to be pairwise obtuse.
Instead, Proposition `anyclass` of the decidability paper (Lean: `isTransport_of_inLambda'`) moves the
`c`-vectors, by rotations and swaps of the order, to a basis of real roots whose Euler Gram matrix is
the companion of `Q'` in **any** order of `Λ(Q')`. For acyclic `Q'` a topological order lies in `Λ(Q')`.
That basis is a "root basis of type `Q'`". After source steps that make `Q'` a slope reference, the
window lemma and the transport of the Perron functionals show that this basis lies in an axis chamber,
and Theorem M (every axis chamber is a slice chamber) together with Dyer's theorem identifies it with a
slice basis. Its quiver `Q'` is then a section quiver of `ℤQ`, and section quivers are reached by
sink/source reflections.

Estimated new Lean: **600–1000 lines** in `lean/QuiverMutation/CKWild/` (milestones in §7).

---

## 1. Conventions (as in the library)

* A quiver is a skew matrix `B ∈ ℤ^{n×n}`, `b_ij > 0` arrows `i → j`. `UpperLabelled B`: `b_ij ≥ 0` for
  `i < j`. `IsAcyclic B`: some relabelling is upper labelled.
* `ReflStep B B'`: `B' = μ_k B` for a sink or source `k` of `B`; `ReflEquiv B B'`:
  `ReflTransGen ReflStep B (relabel π B')` for some `π`. `ReflWithin L Y X` (`RelCert.lean`): `X` is a
  relabelling of the end of a sink/source path of length `≤ L` from `Y`.
* For upper labelled `B⁰`: `U₀ = companion B⁰` (upper unitriangular, `(U₀)_ij = −b_ij`, `i<j`),
  `χ₀(x,y) = xᵀU₀y`, `⟨x,y⟩₀ = χ₀(x,y)+χ₀(y,x)` (the Cartan form `cartan B⁰`), `s_v(x) = x − ⟨x,v⟩₀ v`,
  `W = ⟨s_1,…,s_n⟩`, `Δ = W·{e_i}` the real roots, `Φ = s_1⋯s_n = −U₀⁻¹U₀ᵀ` (`coxeter`).
* `companionAt B σ = companion (relabel σ B)`: the companion of `B` in the linear order `σ`.
* Spectral data (`SpectralData`, Ringel's theorem `spectralData_nonempty`, for `B⁰` connected, wild,
  upper labelled): simple dominant eigenvalue `ρ > 1` of `Φ`, eigenvectors `y^± > 0`,
  `Φy^± = ρ^{±1}y^±`. Perron functionals `ℓ⁺ = χ₀(y⁻,·)` (`ellP`), `ℓ⁻ = χ₀(y⁺,·)` (`ellM`),
  `p = −ℓ⁺`, `q = −ℓ⁻`, `φ_u = u q − p` (`phiU`). Transjective classes `T = {Φ^m[P_i]}` (`tclass`),
  slopes `t(m,i) = p/q (Φ^m[P_i])` (`tu`); `u > 0` is *generic* if `u ∉ {t(m,i)}`.
* `ratY sd a = y⁻_a/y⁺_a`; `B⁰` is a **slope reference** if `ratY b < ρ²·ratY a` for all `a, b`
  (equivalently the window `(max_a t(0,a), min_a t(1,a))` is nonempty).
* Sections (`IsSection B k`, `Derived.lean`): `k : Q₀ → ℤ` with `k_i − k_j ∈ {0,1}` for every arrow
  `i → j`; the section quiver `secQ B k` has the arrows of `B`, reversed exactly across level changes.

## 2. Routes

### 2.1 Why the `c`-vectors themselves do not work

Let `t` be a seed with `B^t = Q'` acyclic and `σ` its Speyer–Thomas order (positive `c`-vectors first).
Then `(χ₀(c_{σa}, c_{σb}))_{ab} = U(Q', σ)` (`seedOrder`(a)). If `σ` were a topological order of `Q'`,
the `c`-vectors would be a root basis of type `Q'`. It is not in general: for `B⁰` upper labelled and
`n` a sink, the seed `μ_n(t₀)` has `c`-vectors `(e_1,…,e_{n−1},−e_n)` and `B^t = μ_n B⁰` (acyclic, `n` a
source), but `χ₀(e_j, −e_n) = b_jn > 0` for the arrows `j → n`. Equivalently, the `c`-vectors are
pairwise obtuse ("pure") only in special positions. I spent a long time on proving purity in a
`τ`-shifted position: it is equivalent (by a Neumann-series argument, "Lemma P" in the journal) to
`χ₀(d_a, d_b) ≥ 0` for the dual (`d`-)vectors, i.e. to the rigidity of the cluster-tilting object,
which has no class-level proof in sight. **This is avoided entirely below.**

### 2.2 Route (a): Hurwitz orbit + braid-orbit Theorem A

`c`-vectors in seed order give a reflection factorization of `Φ` (`seedOrder`(c), `transport_coxeter`),
hence lie in the Hurwitz orbit of the simples up to signs (`hurwitz_transitive`). Theorem A of
`docs/note-braid-orbit-acyclic.md` would then need `U_{Q'}` itself in the `B_n^±`-orbit, i.e. a
basis of the orbit whose Gram matrix is the companion of `Q'` in a topological order. Getting from the
seed order to a topological order is exactly the step done by Fomin–Neville wiggles (`fn_wiggle`) and the
rotation formula (§3.4). After that, the derived-categorical proof of Theorem A (A∞ parity lemma +
Happel) is replaced by Steps 3–7 below. **So route (a), completed, is the route of this blueprint**, and
as a by-product we get Theorem A for connected wild `Q` and connected `Q'` (§6).

### 2.3 Route (b): slope reference + axis chamber + Theorem M

The prompt's version ("the `c`-vector chamber of the acyclic seed is an axis chamber") is false as
stated in impure positions (the `c`-vectors need not be pairwise obtuse, so they do not span a
chamber of `W` at all). The correct version: the chamber of the **transported** basis `L e` (§3.4,
Step 2) is an axis chamber once `Q'` is a slope reference (Steps 3–5). Then Theorem M + Dyer (Lemma R1,
Step 6) make it a slice chamber. **This is the route chosen**; it uses route (a)'s transport.

## 3. Ingredients already in Lean (all proved, standard axioms)

Each item lists the Lean name; proofs are in the indicated files (and in `writeup/acyclicity.tex`,
`writeup/readable-decidability.tex`, `docs/combinatorial-M/PROOF.md`).

**3.1 Speyer–Thomas and seed orders** (`speyerThomas'`, `ST/`; `seedOrder`, `SeedOrder.lean`). For a seed
`t = seedOf B⁰ ks` there is an order `σ` such that `w_a = c^t_{σa}` are real roots, `(χ₀(w_a,w_b)) =
companionAt B^t σ`, positive vectors come first, and the reflections `s_{w_a}` generate `W`
(`cvec_generate`). Packaged as `IsTransport B⁰ (companionAt B^t σ) (colMat w)` (`isTransport_seedOrder`,
`AnyClass.lean`), where

`IsTransport B U L :⇔ Lᵀ U₀ L = U ∧ ∀a, L e_a ∈ Δ ∧ ∀k, s_k ∈ ⟨s_{L e_a}⟩`.

**3.2 Theorem P** (`thmP`, `ProperOrders.lean`, via `neville_fn` in `SevenCycles.lean`): every order in which
the `c`-vector Gram matrix is unitriangular lies in `Λ(B^t)`: every chordless cycle of `B^t` has
winding number `1`, `−1`, `0` according as it is forward oriented, backward oriented, or neither.
(Seven's argument with signs kept; inputs only `seedOrder`.)

**3.3 Fomin–Neville, Thm 2.14** (`fn_wiggle`, `Wiggle.lean`): two linear orders with equal winding
numbers on all chordless cycles are related by rotations (first vertex to the end) and exchanges of
adjacent vertices not joined by an arrow. (Proof: winding numbers are sums of a `{0,±1}` cochain; equal
sums on chordless cycles give equal sums on all closed walks, so the difference is a coboundary `δg`;
rotating a vertex of maximal potential, after moving it to the front by exchanges, lowers `Σg`.)

**3.4 Rotation formula and Proposition `anyclass`** (`transport_of_moves`, `isTransport_of_inLambda`,
`isTransport_of_inLambda'`). If `(v_a)` has Gram matrix `U(B,o)` and `x = o(1)` is first, then
`v'_u = s_{v_x}(v_u)` (`u ≠ x`), `v'_x = v_x` has Gram matrix `U(B, rot o)`. *Proof:* for `u,w ≠ x`,
`χ(v_u + b_{xu}v_x, v_w + b_{xw}v_x) = U_uw − b_{xu}b_{xw} + b_{xu}b_{xw} = U_uw` (as `χ(v_u,v_x) = 0`,
`χ(v_x,v_w) = −b_{xw}`, `χ(v_x,v_x)=1`), `χ(v'_u, v_x) = b_{xu} = −b_{ux}`, `χ(v_x, v'_u) = 0`; and
`s_{v_x}v_u = v_u − ⟨v_x,v_u⟩v_x = v_u + b_{xu}v_x` since `⟨v_x, v_u⟩ = χ(v_x,v_u) = −b_{xu}`. Exchanges of
unjoined adjacent vertices permute the basis and do not change the Gram matrix. Moves keep real roots
(`s_{s_x v} = s_x s_v s_x`, `W`-stable `Δ`), keep the generated group, and keep unimodularity. Hence:

> **(3.4)** If `B⁰` is upper labelled, `mutateSeq ks B⁰ = relabel π B'` and `o ∈ Λ(B')`, then
> `IsTransport B⁰ (companionAt B' o) L` for some `L` (`isTransport_of_inLambda'`).

**3.5 Kac / Tits / Dyer.** Real roots are sign-coherent (`realRoot_nonneg_or_nonpos`, `Kac.lean`). Tits
cone lemma (`tits`, `Functional.lean`): a generic functional `φ` with finite inversion set has positive
system `P_φ = wΔ⁺` (`PosSys B φ = WPos B w`). Deodhar–Dyer for bases (`dyer_simple_system`,
`Axioms/Dyer.lean`, now a theorem): `n` real roots in `wΔ⁺` forming a `ℤ`-basis, pairwise `⟨,⟩₀ ≤ 0`,
whose reflections generate `W`, are `{w e_i}` up to order. `simple_system_unique`: equal positive systems
`wΔ⁺ = w'Δ⁺` have equal simple systems.

**3.6 Arrow inequality and Theorem M** (`arrow_ineq`; `axis_chamber`, `GenSection.lean`, = writeup
Theorem `slice` / `combinatorial-M` Theorem 2). For `B⁰` connected wild upper labelled and generic `u>0`
there are a section `k` and a frame `w ∈ W` (`SecFrame B⁰ k w`) with `φ_u(w e_a) > 0` for all `a`,
`P_{φ_u} = wΔ⁺`, and `φ_u` generic. `SecFrame.sliceChamber`: in the order `σ' = sort(secKey k)`, the Euler
Gram matrix of `(w e_{σ'a})` is upper unitriangular with nonpositive entries and its quiver is
`relabel σ' (secQ B⁰ k)`. Genericity and finiteness of inversion sets: `phiU_generic'`,
`invSet_phiU_finite'` (`DescentT.lean`).

**3.7 Standard chamber of a slope reference** (`axis_of_window`, `WildSmall.lean`; `phi_simple_pos`,
`StdChamber.lean`). If `R` is a slope reference with spectral data `sd_R`, there is `u₁ > 0`, generic for
`R`, with `t_R(m,i) < u₁ ⇔ m ≤ 0`, and then `φ^R_{u₁}(e_a) > 0` for all `a`. (Proof of the latter: the
window lemma; `φ_t(e_k)` is affine in `t` and is `≥ 0` at `t = t(0,k)` and `t = t(1,k)` by the expansions
`e_k = P_k − Σ_l N_kl P_l = I_k − Σ_l N_lk I_l` and the arrow inequality, not both zero.)

**3.8 Slope references exist within `n²` source steps** (`slopeRef_within`, `RelCert.lean`).

**3.9 Transport of the Perron functionals** (`TF.transport`, `DescentT.lean`). Let
`Lᵀ U₀ L = U` (unitriangular), `Φ L = L c_U`, and let `l₊, l₋` be left eigenvectors of `c_U` for
`ρ, ρ⁻¹` with `l₊ + l₋ = χ_U(x₀, ·)` and `χ_U(x₀,x₀) > 0`. Then `l₊ = κ₊ (ℓ⁺∘L)`, `l₋ = κ₋ (ℓ⁻∘L)`
with `κ₊κ₋ < 0`. (Left eigenspaces of simple eigenvalues are lines; the sign comes from
`χ₀(y⁺,y⁺) = χ₀(y⁻,y⁻) = 0`, `χ₀(y⁺,y⁻) = −ρ χ₀(y⁻,y⁺)` and `ℓ⁺(y⁺) = χ₀(y⁻,y⁺) > 0`
(`ellP_yp_pos_comb`), which give `χ_U(x₀,x₀) = κ₊κ₋(1−ρ)χ₀(y⁻,y⁺)`.)

**3.10 Lemma R1 without a derived model** (`TF.generic_of_obtuse`, `TF.prop_descent_terminal`,
`PortsT.lean`, `DescentT.lean`). In the setting of 3.9 with `IsTransport B⁰ U L`, `ψ = η·(φ_u∘L)`,
`η > 0`, `u > 0`: if a basis `Γ` reached by the descent from `normPos ψ ∘ e` is terminal, has positive
`ψ`-heights and is pairwise obtuse for `U + Uᵀ`, then `u` is generic, and `LΓ_i = w e_{π i}` with
`P_{φ_u} = wΔ⁺`. (Genericity: at a generic `u'` close to `u` the heights stay positive; Tits and Dyer at
`u'` make `LΓ = w'{e}`; so every real root is `±` a nonnegative combination of `LΓ`, on which `φ_u > 0`;
hence `φ_u` vanishes on no real root, in particular on no transjective class.)

## 4. The proof

Throughout, `n ≥ 1`. Write `B⁰` for an upper labelled relabelling of `Q`.

**Step 0 (normalizations).**
(a) `ReflEquiv` is unchanged by relabelling either argument, is symmetric and transitive (reverse a
sink/source path: if `k` is a sink (source) of `X` then it is a source (sink) of `μ_k X` and
`μ_k μ_k X = X`; relabelling commutes with mutation and preserves sinks/sources,
`isSinkOrSource_relabel`).
(b) `cartan (relabel τ Q) = relabel τ (cartan Q)`, and positive semidefiniteness is invariant under
simultaneous permutation, so `cartan B⁰` is not PSD; `B⁰` is connected (`isConnected_relabel`), hence wild
(`isWild_of_not_psd`).
(c) `Q'` is connected (`isConnected_of_mutateSeq_eq` along `MutEquiv`); let `Q₁` be an upper labelled
relabelling of `Q'`.

**Step 1 (transport for `Q₁`; `Q₁` is wild).** By Lemma 1 below, the identity order lies in `Λ(Q₁)`.
By (3.4) there is `L₁` with `IsTransport B⁰ (companion Q₁) L₁`. Hence `coxPoly B⁰ = coxPoly Q₁`
(`coxPoly_eq_of_gram`) and `Q₁` is wild (`isWild_of_coxPoly_eq`).

> **Lemma 1.** If `R` is skew and upper labelled, then `Equiv.refl ∈ Λ(R)`.
>
> *Proof.* For the identity order `opos v = v`. If `0 < R v w` then `v < w` (if `w < v`, upper
> labelling gives `R w v ≥ 0`, i.e. `R v w ≤ 0`; `R v v = 0`). So in the winding number
> `Σ_i [R(w_i,w_{i+1}) > 0 ∧ w_{i+1} < w_i] − [R(w_i,w_{i+1}) < 0 ∧ w_i < w_{i+1}]` every summand
> vanishes (`R(w_i,w_{i+1}) < 0` means `R(w_{i+1},w_i) > 0`, so `w_{i+1} < w_i`). A forward oriented
> cycle would give `w_0 < w_1 < ⋯ < w_{ℓ−1} < w_0`, impossible (the differences `w_{i+1} − w_i` are
> positive and sum to `0`); similarly backward. So winding number and target are both `0`. ∎

**Step 2 (slope reference).** By 3.8 there is an upper labelled, connected, wild slope reference `R`
with `ReflWithin (n²) Q₁ R`. Then `MutEquiv B⁰ R`, and, as in Step 1, there is `L` with

`(T)  Lᵀ U₀ L = U_R := companion R,  L e_a ∈ Δ (all a),  s_k ∈ ⟨s_{L e_a}⟩ (all k).`

Also `coxPoly B⁰ = coxPoly R`, so the spectral data `sd₀` of `B⁰` and `sd_R` of `R` have the same `ρ`
(`rho_eq_of_coxPoly_eq`), and `Φ L = L Φ_R` (`coxeter_conj_of_gram`, `cartan_eq_companion_add`).

**Step 3 (transport of the axis).**

> **Lemma 2.** There are `κ ≠ 0` and `λ > 0` such that for every `u₁ > 0` and every `z`:
> `φ^R_{u₁}(z) = κ · φ_{λu₁}(L z)`.
>
> *Proof.* Apply 3.9 with `l₊ = ℓ⁺_R`, `l₋ = −ℓ⁻_R`, `x₀ = y⁻_R − y⁺_R`. These are left eigenvectors of
> `Φ_R = c_{U_R}` (`ellP_coxeter`, `ellM_coxeter` for `R`, with `ρ_R = ρ`); `l₊ + l₋ =
> χ_R(y⁻_R,·) − χ_R(y⁺_R,·) = χ_R(x₀,·)`; and
> `χ_R(x₀,x₀) = −χ_R(y⁻_R,y⁺_R) − χ_R(y⁺_R,y⁻_R) = (ρ−1)χ_R(y⁻_R,y⁺_R) > 0` by 3.9's identities for `R`.
> So `ℓ⁺_R = κ₊ ℓ⁺∘L`, `−ℓ⁻_R = κ₋ ℓ⁻∘L`, `κ₊κ₋ < 0`. Then
> `φ^R_{u₁} = ℓ⁺_R − u₁ℓ⁻_R = κ₊ ℓ⁺∘L + u₁κ₋ ℓ⁻∘L = κ₊ (ℓ⁺ − λu₁ ℓ⁻)∘L = κ₊ φ_{λu₁}∘L` with
> `λ = −κ₋/κ₊ > 0`. ∎

Replacing `L` by `−L` keeps (T) (`(−L)ᵀU₀(−L) = LᵀU₀L`, `−x ∈ Δ` and `s_{−x} = s_x`) and changes the
sign of `κ`; so **assume `κ > 0`**.

**Step 4 (the axis meets the chamber of `L e`).** By 3.7 choose `u₁ > 0` with
`φ^R_{u₁}(e_a) > 0` for all `a`. Put `u = λu₁ > 0` and `ψ = φ^R_{u₁}`, so `ψ(z) = κ φ_u(Lz)` with
`κ > 0`, and `ψ(e_a) > 0`. Hence `normPos ψ e_a = e_a`.

**Step 5 (the start basis is terminal and obtuse).** `Γ = (e_a)`. Its Gram matrix for `U_R + U_Rᵀ =
cartan R` has off-diagonal entries `−|r_ab| ≤ 0`. A descent step `DStep` requires a pair with positive
pairing, so `Γ` is terminal; `ReflTransGen` holds by reflexivity; heights `ψ(e_a) > 0`.

**Step 6 (Lemma R1: the transported basis is a slice basis).** By 3.10, `u` is generic for `B⁰` and
`L e_a = w e_{π a}` with `P_{φ_u} = wΔ⁺`. By 3.6 at `u`, there are a section `k` and a frame `w'` with
`P_{φ_u} = w'Δ⁺`. By `simple_system_unique`, `{w e_i} = {w' e_i}`, so `L e_{π'(a)} = w' e_{σ'(a)}` for a
permutation `π'`, where `σ' = sort(secKey k)`.

**Step 7 (read off the quiver).** For all `a,b`:
`(U_R)_{π'a,π'b} = χ₀(Le_{π'a}, Le_{π'b}) = χ₀(w'e_{σ'a}, w'e_{σ'b}) = G_ab`, where `G` is the slice Gram
matrix of 3.6, upper unitriangular with quiver `relabel σ' (secQ B⁰ k)`. As `G` is unitriangular,
`quiverOfGram G = Gᵀ − G` (`quiverOfGram_eq`), and `Gᵀ − G = relabel π' (U_Rᵀ − U_R) = relabel π' R`
(`skew_eq_companion`). Hence

`relabel π' R = relabel σ' (secQ B⁰ k)`.

**Step 8 (section quivers are reflections of `B⁰`).**

> **Lemma 3.** If `B` is skew and upper labelled and `IsSection B k`, then
> `ReflTransGen ReflStep B (secQ B k)`.
>
> *Proof.* `secQ B 0 = B` (`secQ_zero`). Sections are connected by moves (`section_induction`): `k'`
> differs from `k` at one vertex `i` by `±1`, both sections (`IsMove B k k' i`). For such a move,
> `secQ B k' = μ_i(secQ B k)` (`IsMove.secQ_mutate`), and `i` is a source (if `k'_i = k_i + 1`) or a
> sink (if `k'_i = k_i − 1`) of `secQ B k`: by `IsMove.levels`, if `k'_i = k_i + 1` then every
> neighbour `b` with an arrow `b → i` of `B` has `k_b = k_i + 1`, so `secQ_{ib} = −b_{ib} = b_{bi} > 0`,
> and every `b` with `i → b` has `k_b = k_i`, so `secQ_{ib} = b_{ib} > 0`; non-neighbours give `0`.
> The case `k'_i = k_i − 1` is symmetric (all `secQ_{ib} ≤ 0`). So each move is a `ReflStep`. ∎

**Step 9 (assembly).** By Steps 7–8, `R = relabel (π'⁻¹σ') (secQ B⁰ k)` is reflection equivalent to
`B⁰`, hence to `Q` (Step 0(a)). `R` is reflection equivalent to `Q₁` (Step 2) and so to `Q'`. By
symmetry and transitivity, `ReflEquiv Q Q'`. ∎

### Remarks on the proof
* Where acyclicity of `Q'` enters: only in Lemma 1 (a topological order exists and lies in `Λ(Q')`).
  For a non-acyclic `B` in the class the same Steps 2–5 fail at Step 5 (the start basis is not
  obtuse) — as they must.
* Where wildness enters: spectral data (Ringel), the arrow inequality, Theorem M and slope references.
* No cluster category, no derived category, no tilting theory, no A∞ structures. The deep inputs are
  Speyer–Thomas (formalized in `ST/` via quiver representations and Igusa–Schiffler's Hurwitz
  transitivity), Seven's cycle argument (Theorem P), and the combinatorial Theorem M.

## 5. Why this is a complete proof (dependency audit)

Every step is either (i) a library theorem listed in §3 (all proved without axioms; `AXIOMS.md` says
zero axioms since 2026-11-20), or (ii) one of Lemmas 1–3 and the elementary manipulations in
Steps 0, 2, 3, 7, 9, proved above in full. The only facts used about `Q'` are: skew, acyclic,
mutation equivalent to `Q` (hence connected and wild).

## 6. Corollary: braid-orbit Theorem A for connected wild quivers (formalized)

Steps 5–9 use the `c`-vectors only through the transport data (T). Hence:

> **Theorem A, wild case** (`braidOrbit_theoremA_wild`). Let `Q, Q'` be upper labelled acyclic
> quivers, `Q` connected with `cartan Q` not positive semidefinite. If `U_{Q'} ∈ B_n^± · U_Q`, then
> `Q'` is reflection equivalent to `Q`. (No assumption on `Q'` beyond acyclicity.)

The orbit is formalized as `InBraidOrbit (companion Q) (companion Q')`: Gram matrices
`(χ(v_a, v_b))` of sequences reached from the standard basis by `σ_i` (`braidSig`), `σ_i⁻¹`
(`braidSigInv`, new) and `ρ_a` (`braidRho`) — the group orbit of Fomin–Neville's action.

*Proof.*
1. **Orbit ⇒ (T)** (`isTransport_of_braidOrbit`). Every move replaces a vector by `±` itself or by
   `s_v(x)` with `v, x` in the sequence, so all vectors stay real roots; and the reflections of the
   new sequence generate those of the old one (`s_x = s_v s_{s_v x} s_v`), so they generate `W`. The
   Gram matrix is `U_{Q'}` by hypothesis.
2. **`Q'` is connected** (`isConnected_of_transport`). Suppose `Q'` splits as `P ⊔ P^c` with no
   arrows across. Then `U_{Q'}` is block diagonal. Put `Y = L⁻¹y⁻` (real), so
   `χ'(z, Y) = −ρ χ'(Y, z)` for all `z` (from `χ₀(x, y⁻) = −ρ χ₀(y⁻, x)`, `chiR_mulVec_coxeter`).
   The block projection `Y_P` satisfies the same identity (cross terms vanish), so `χ₀(L Y_P, ·)`
   is a left `ρ`-eigenvector of `Φ`, hence `c·ℓ⁺` (`left_eig_eq_smul_ellP`), hence `L Y_P = c y⁻`
   (`eq_zero_of_chiR_forall`), i.e. `Y_P = cY`. As `Y ≠ 0`, `c ∈ {0,1}`: `Y` is supported in one
   block. For `z` in the other block, `ℓ⁺(L e_z) = χ'(Y, e_z) = 0`, i.e. `p(L e_z) = 0`, although
   `L e_z` is a real root (`axisFacts`: `p, q ≠ 0` on real roots). Contradiction.
3. `Q'` is wild (equal Coxeter polynomials, `coxPoly_eq_of_gram`).
4. **Slice to slice** (`slice_to_slice`), replacing the slope reference of Step 2: in the frame of
   `Q'`, Theorem M at a generic `u'` (`exists_generic_pos`, `axis_chamber`) gives a slice frame
   `w' ∈ W(Q')`, a section `k'` of `Q'` and the slice Gram matrix `G'` with quiver
   `R = relabel σ' (secQ Q' k')` (`sliceChamber`), and `φ^{Q'}_{u'}(w' e_a) > 0`. Then
   `L w' e_{σ' a}` is transport data for `companion R` (`isTransport_frame`: `L w' L⁻¹ ∈ W(Q)` by
   `transport_isW`, and conjugation by an element of the generated group permutes generating
   reflections). With `κ₊, κ₋` from Lemma 2 (applied to `X := Q'`, sign normalized by `L ↦ −L`),
   `ψ := φ^{Q'}_{u'} ∘ W = κ₊ φ_u ∘ (L W)` with `u = −u'κ₋/κ₊ > 0`, and `ψ(e_a) > 0`. So
   `transport_secQ` (Steps 5–7) gives `R = relabel τ (secQ Q k)`.
5. `Q ~ secQ Q k ≅ R ≅ secQ Q' k' ~ Q'` by Lemma 3 twice. ∎

**Remark.** The same step 4 gives a second proof of the main theorem without slope references:
transport data for `Q₁` (Step 1) and `slice_to_slice`. The Lean proof of `calderoKeller_wild`
follows §4 as written.

**What remains of the survey's item BRAID (§3.3).** Theorem A for `Q` of finite or affine type, and
for disconnected `Q`; and Corollary 1 of the note (which also needs Fomin–Neville's uniqueness of
totally proper COQs and the braid invariance of proper mutations). Not attempted here.

## 7. Milestones (all in `lean/QuiverMutation/CKWild/`)

| # | content | Lean ingredients | size |
|---|---|---|---|
| M1 | `inLambda_refl_of_upper` (Lemma 1) | `InLambda`, `wind`, `IsFwd/IsBwd` | 50–80 |
| M2 | `ReflEquiv`/`ReflWithin` algebra: reversal of reflection paths, relabelling, symmetry, transitivity; `reflEquiv_of_reflWithin` | `reflPathOK`, `reach_iff`, `mutateSeq_reverse`, `isSinkOrSource_relabel` | 100–200 |
| M3 | Lemma 3: `reflTrans_secQ` | `section_induction`, `IsMove.levels`, `IsMove.secQ_mutate`, `secQ_zero` | 60–100 |
| M4 | transport data for an upper labelled `R` in the class; `R` wild; `ρ` equal; `Φ L = L Φ_R` | `isTransport_of_inLambda'`, `coxPoly_eq_of_gram`, `rho_eq_of_coxPoly_eq` | 60–100 |
| M5 | Lemma 2 (axis transport) and the `−L` normalization | `TF.transport`, `chiR_self_eig_zero`, `ellM_ym_eq`, `ellP_yp_pos_comb`, `left_eig…` | 120–200 |
| M6 | Steps 4–7: `R = relabel (secQ B⁰ k)` for a slope reference `R` | `axis_of_window`, `phi_simple_pos`, `TF.generic_of_obtuse`, `TF.prop_descent_terminal`, `axis_chamber`, `simple_system_unique`, `SecFrame.sliceChamber`, `quiverOfGram_eq`, `skew_eq_companion` | 150–250 |
| M7 | Step 0 + 9: final theorem `calderoKeller_wild` (statement of §0), PSD invariance under relabelling | `isWild_of_not_psd`, `slopeRef_within`, `isConnected_of_mutateSeq_eq` | 100–150 |
| M8 | `CheckAxioms.lean` | | 10 |

All milestones M1–M8 are done (actual sizes: `Refl` 198, `Core` 228, `Main` 120 lines; the §6
by-product adds `BraidOrbit` 200, `SliceTransport` 353, `TheoremA` 146). Headline theorem:

```lean
theorem calderoKeller_wild {n : ℕ} {Q Q' : Mat n} (hskew : IsSkew Q) (hQa : IsAcyclic Q)
    (hconn : IsConnected Q) (hnpsd : ¬ IsPSD (cartan Q)) (hQ'a : IsAcyclic Q')
    (h : MutEquiv Q Q') : ReflEquiv Q Q'
```

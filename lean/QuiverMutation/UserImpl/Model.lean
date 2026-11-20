import QuiverMutation.Descent
import Mathlib.LinearAlgebra.Matrix.ZPow
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# A faithful model of `user-impl/is_mutation_acyclic.sage`

One Lean definition per Sage function, with the same name and the same tests in the same order.
Each docstring quotes the Sage lines it models. The program runs on an integer matrix `U` (upper
unitriangular in all intended uses; the Sage code does not check this), with `A = U + Uᵀ`,
`B = Uᵀ - U` and `c = -U⁻¹Uᵀ`.

* `reflect`, `normalize` (`= normPos`), `descend` (first pair in `itertools.product` order),
  `tri_order` (the greedy loop, by well-founded recursion on `rem.card`), `st_ok`, `certify`
  (over `ℚ`, loop order `0, 1, -1, 2, -2, …`).
* The `while True` loop of `is_mutation_acyclic` is the relation `LoopEnds U ψ C`, and the program
  returns `b` when `Returns U ψ mmax b`. Sage calls `certify` with its default `mmax = 40`.
* `beacon_vector` is the relation `BeaconOK U s ψ`: the `s`-independent eigen data `EigenOK`
  (real eigenvectors, strict dominance, the asserts), Sage's echelon normalization `IsEchelon`, and
  `ψ = beaconOf U s v₊ v₋` (the sign rule, `s v₊ + s⁻¹ v₋`); `is_mutation_acyclic U s b` puts the
  two together.

Faithfulness lemmas: `descend_eq_some_iff` (first passing pair in `itertools.product` order),
`descend_some_dstep`, `descend_none_iff`, `tri_order_sound`, `tri_order_complete`,
`certify_sound`, `certify_complete` (with `_gram` forms of the `tri_order` lemmas, in the shape
`theoremA` takes), `normalize_eq_normPos`, `st_ok_iff_stOk`, `coxQ_zpow` (`c^m = coxPow`),
`mem_mList` (the window is `|m| ≤ mmax`), `LoopEnds.unique` / `Returns.unique` (determinism).

Extension points for later milestones: the loop (`LoopEnds`, via `iterDescend`) and the final test
(`finalTest U C mmax`) are separate, so a step cap (bound `k`), a computed `certify` window (pass
`mmax := f U`), a finite-type branch or a split into connected components can be added as new
wrappers around them without changing these definitions.

Modelling choices (see also `user-impl/lean-journal.md`):
* The beacon `ψ` is a real vector (`Fin n → ℝ`); Sage computes it exactly in `QQbar` when `s` is
  rational (`s = 1.12` is a float in Sage; the model takes `s : ℚ`).
* `certify` takes the matrix `Γ` whose rows are the `C_vectors`. Sage's `Gam.inverse()` raises an
  error when `Γ` is singular; the model then uses Mathlib's `Γ⁻¹ = 0` and fails every `m`. This
  never happens on reachable families (they are unimodular), and `certify_sound` assumes
  `IsUnit (colMat γ).det`.
* Python's `for … else` with `break` in `certify` is modelled by `certEps`: the row loop breaks at
  the first failing row, and the result ("this `m` fails") is the same as "some row fails".
* Exceptions and failed asserts mean "no return value"; in the relational model the corresponding
  condition is simply not satisfied. Edge cases of the Sage code: for `n = 1` (and whenever `c` has
  a single distinct eigenvalue) `Vs[-2]` raises `IndexError`, so `BeaconOK` requires a second root;
  the `print` and the `ClusterQuiver` in `is_mutation_acyclic` do not affect the result.
-/

namespace QuiverMutation.UserImpl

open Matrix

variable {n : ℕ}

/-! ### `reflect` and `normalize` -/

/-- Sage:
```
def reflect(x,y,A):
    return x - y*(x * A * y)
```
`x * A * y` (vector, matrix, vector) is `(x A) · y = x ⬝ᵥ (A *ᵥ y) = bil A x y`, and `y * t` is
`t • y`. -/
def reflect (A : Mat n) (x y : Vec n) : Vec n := x - bil A x y • y

/-- Sage:
```
def normalize(c, beacon_vector):
    if c*beacon_vector < 0:
        c = -c
    return c
```
`c*beacon_vector` is the dot product `ev ψ c = ∑ ψ i * c i`. -/
noncomputable def normalize (ψ : Fin n → ℝ) (c : Vec n) : Vec n := if ev ψ c < 0 then -c else c

/-! ### `descend` -/

/-- `itertools.product(range(n), repeat=2)`: all pairs `(i, j)`, `i` in the outer loop and `j` in
the inner loop. -/
def pairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)

/-- The tests in the body of `descend`'s loop at `(i, j)`:
```
        if i == j: continue
        r = reflect(C_vectors[i], C_vectors[j], A)
        if abs(r*beacon_vector) < C_vectors[i]*beacon_vector:
```
-/
def DescTest (A : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) (p : Fin n × Fin n) : Prop :=
  p.1 ≠ p.2 ∧ |ev ψ (reflect A (C p.1) (C p.2))| < ev ψ (C p.1)

noncomputable instance (A : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) (p : Fin n × Fin n) :
    Decidable (DescTest A ψ C p) := by
  unfold DescTest; infer_instance

/-- Sage:
```
def descend(C_vectors, beacon_vector, A):
    n = A.dimensions()[0]
    for i,j in itertools.product(range(n),repeat=2):
        if i == j: continue
        r = reflect(C_vectors[i], C_vectors[j], A)
        if abs(r*beacon_vector) < C_vectors[i]*beacon_vector:
            r = normalize(r, beacon_vector)
            C_vectors[i] = r
            return (i,j)
    return False
```
The first pair `(i, j)` passing the tests, together with the updated family (row `i` replaced by
`normalize(r)`); `none` models `return False`. The in-place update of `C_vectors` is returned as
the new family. -/
noncomputable def descend (A : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) :
    Option (Fin n × Fin n × (Fin n → Vec n)) :=
  ((pairs n).find? fun p => decide (DescTest A ψ C p)).map fun p =>
    (p.1, p.2, Function.update C p.1 (normalize ψ (reflect A (C p.1) (C p.2))))

/-! ### `tri_order` -/

/-- `cand = [v for v in rem if all(G[x,v] == 0 for x in rem if x != v)]` -/
def cand (G : Mat n) (rem : Finset (Fin n)) : Finset (Fin n) :=
  rem.filter fun v => ∀ x ∈ rem, x ≠ v → G x v = 0

/-- The `while rem:` loop of `tri_order` (it terminates because `rem` loses an element each
round):
```
    while rem:
        cand = [v for v in rem if all(G[x,v] == 0 for x in rem if x != v)]
        if not cand: return None
        order.append(min(cand)); rem.remove(min(cand))
```
-/
def triLoop (G : Mat n) (rem : Finset (Fin n)) (order : List (Fin n)) : Option (List (Fin n)) :=
  if rem.Nonempty then
    if hc : (cand G rem).Nonempty then
      triLoop G (rem.erase ((cand G rem).min' hc)) (order ++ [(cand G rem).min' hc])
    else none
  else some order
termination_by rem.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.mem_filter.1 ((cand G rem).min'_mem hc)).1

/-- Sage:
```
def tri_order(G):
    n = G.nrows(); rem = set(range(n)); order = []
    if any(G[i,i] != 1 for i in range(n)): return None
    while rem:
        ...
    if any(G[order[a],order[b]] > 0 for a in range(n) for b in range(a+1,n)): return None
    return order
```
After the loop `order` has length `n` (`triLoop_sound`), so `range(n)` indexes `order`. -/
def tri_order (G : Mat n) : Option (List (Fin n)) :=
  if ∃ i, G i i ≠ 1 then none
  else (triLoop G Finset.univ []).bind fun order =>
    if ∃ a b : Fin order.length, a < b ∧ 0 < G order[a] order[b] then none else some order

/-! ### `st_ok` and `certify` -/

/-- Sage:
```
def st_ok(U, eps):
    n = U.nrows()
    for a in range(n):
        for b in range(a+1, n):
            if eps[a] == eps[b] and U[a,b] > 0: return False
            if eps[a] == -1 and eps[b] == 1 and U[a,b] != 0: return False
    return True
```
-/
def st_ok (U : Mat n) (eps : Fin n → ℤ) : Prop :=
  ∀ a b : Fin n, a < b → ¬ (eps a = eps b ∧ 0 < U a b) ∧ ¬ (eps a = -1 ∧ eps b = 1 ∧ U a b ≠ 0)

instance (U : Mat n) (eps : Fin n → ℤ) : Decidable (st_ok U eps) := by
  unfold st_ok; infer_instance

/-- An integer matrix over `ℚ` (Sage promotes `ZZ` matrices to `QQ` when inverting). -/
def toQ (M : Mat n) : Matrix (Fin n) (Fin n) ℚ := M.map (Int.castRingHom ℚ)

/-- `c = -U**-1 * U.T` (Python's `**` binds tighter than unary `-`). -/
noncomputable def coxQ (U : Mat n) : Matrix (Fin n) (Fin n) ℚ := -(toQ U)⁻¹ * (toQ U)ᵀ

/-- `[0] + [k*t for k in range(1, mmax+1) for t in (1, -1)]` -/
def mList (mmax : ℕ) : List ℤ :=
  0 :: (List.range' 1 mmax).flatMap fun k : ℕ => [(k : ℤ) * 1, (k : ℤ) * (-1)]

/-- The tests on one row of `Cm`:
```
            if row == 0: break
            if all(x >= 0 for x in row): eps.append(1)
            elif all(x <= 0 for x in row): eps.append(-1)
            else: break
```
`none` is `break`. -/
def rowSign (row : Fin n → ℚ) : Option ℤ :=
  if row = 0 then none
  else if ∀ x, 0 ≤ row x then some 1
  else if ∀ x, row x ≤ 0 then some (-1)
  else none

/-- The loop `for row in Cm.rows(): …` with its `else:` branch: it reaches the `else:` (no
`break`) iff every row passes, and then `eps` lists the row signs. -/
def certEps (Cm : Matrix (Fin n) (Fin n) ℚ) : Option (Fin n → ℤ) :=
  if h : ∀ k, (rowSign (Cm k)).isSome then some fun k => (rowSign (Cm k)).get (h k) else none

/-- The body of `certify`'s loop for one `m`:
```
        Cm = (c**m).T * Ginv
        eps = []
        for row in Cm.rows():
            ...
        else:
            if st_ok(U, eps) or st_ok(U, [-e for e in eps]): return m
```
with `c = -U**-1 * U.T` and `Ginv = Gam.inverse()`. -/
noncomputable def certTest (U Γ : Mat n) (m : ℤ) : Bool :=
  match certEps ((coxQ U ^ m)ᵀ * (toQ Γ)⁻¹) with
  | none => false
  | some eps => decide (st_ok U eps ∨ st_ok U fun k => -eps k)

/-- Sage (`Gam` is the matrix whose rows are the `C_vectors`):
```
def certify(U, Gam, mmax=40):
    # row k of Cm = coordinates of c^m e_k in the basis given by the rows of Gam
    c = -U**-1 * U.T
    Ginv = Gam.inverse()
    for m in [0] + [k*t for k in range(1, mmax+1) for t in (1, -1)]:
        ...
    return None
```
-/
noncomputable def certify (U Γ : Mat n) (mmax : ℕ) : Option ℤ := (mList mmax).find? (certTest U Γ)

/-! ### The main loop -/

/-- ```
    C_vectors = identity_matrix(n)
    ...
    for i in range(n):
        C_vectors[i] = normalize(C_vectors[i], beacon)
```
-/
noncomputable def initFamily (ψ : Fin n → ℝ) : Fin n → Vec n := fun i => normalize ψ (simple i)

/-- `k` successful calls of `descend`, starting from the family `C` (`none` if one of them
returns `False`). -/
noncomputable def iterDescend (A : Mat n) (ψ : Fin n → ℝ) : ℕ → (Fin n → Vec n) → Option (Fin n → Vec n)
  | 0, C => some C
  | k + 1, C => (descend A ψ C).bind fun r => iterDescend A ψ k r.2.2

/-- The loop
```
    A = U + U.T
    ...
    while True:
        result = descend(C_vectors, beacon, A)
        if print_reflections:
            print(result)
        if not result:
            break
```
exits with `C_vectors = C`. (A pair `(i, j)` is a nonempty tuple, hence truthy; only `False`
stops the loop.) -/
def LoopEnds (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) : Prop :=
  ∃ k, iterDescend (U + Uᵀ) ψ k (initFamily ψ) = some C ∧ descend (U + Uᵀ) ψ C = none

/-- The loop terminates. -/
def Halts (U : Mat n) (ψ : Fin n → ℝ) : Prop := ∃ C, LoopEnds U ψ C

/-- ```
    ok = tri_order(C_vectors * U * C_vectors.T) is not None and certify(U, C_vectors) is not None
```
(`C_vectors` is the matrix `Matrix.of C` whose rows are the `C i`.) Sage calls `certify` with its
default `mmax = 40`; here `mmax` is a parameter. The quiver `R = ClusterQuiver(…)` built before this
line does not enter `ok` (and its construction never fails: the matrix is skew-symmetric). -/
noncomputable def finalTest (U : Mat n) (C : Fin n → Vec n) (mmax : ℕ) : Bool :=
  (tri_order (Matrix.of C * U * (Matrix.of C)ᵀ)).isSome && (certify U (Matrix.of C) mmax).isSome

/-- `is_mutation_acyclic` with beacon `ψ` (and `certify` window `mmax`) returns `b`. -/
def Returns (U : Mat n) (ψ : Fin n → ℝ) (mmax : ℕ) (b : Bool) : Prop :=
  ∃ C, LoopEnds U ψ C ∧ finalTest U C mmax = b

/-! ### `beacon_vector` -/

/-- An integer matrix over `ℝ`. -/
def toR (M : Mat n) : Matrix (Fin n) (Fin n) ℝ := M.map (Int.castRingHom ℝ)

/-- The quantity `w * x` of `beacon_vector`, with `x = (U.T).inverse() * w`: `w·U⁻ᵀw`. -/
noncomputable def signForm (U : Mat n) (w : Fin n → ℝ) : ℝ := w ⬝ᵥ (((toR U)ᵀ)⁻¹ *ᵥ w)

/-- Sage's eigenvectors are echelonized: the first nonzero entry is `1`.
(`eigenvectors_left()` takes, for each irreducible factor `h` of `charpoly c` over `ℚ`, the basis
of the left kernel of `c - α` over the number field `ℚ[α]`; Sage returns kernel bases in
echelon form, and maps them into `QQbar` by each embedding of `ℚ[α]`, which keeps the echelon
form.) -/
def IsEchelon (v : Fin n → ℝ) : Prop := ∃ k, v k = 1 ∧ ∀ j, j < k → v j = 0

/-- The part of `beacon_vector` that does not depend on `s` (Sage computes it before reading `s`):
```
    Vs = Companion.eigenvectors_left()
    Vs = sorted(Vs, key=lambda x: abs(x[0]))
    lam_plus = Vs[-1][0]
    v_plus = Vs[-1][1][0]
    lam_minus = Vs[0][0]
    v_minus = Vs[0][1][0]
    assert abs(Vs[-2][0]) < abs(Vs[-1][0]), "Eigen tie"
    assert abs(abs(lam_plus) - abs(1/lam_minus)) < 0.0001, "unexpected eigenvalues"
    assert all([RR(x) == x for x in v_plus]), "unexpected entry"
    w = v_plus + v_minus
    x = (U.T).inverse() * w
    ...
    assert w*x != 0, ...
```
(`Companion = -U**-1 * U.T` is `coxQ U`.) `eigenvectors_left()` lists the DISTINCT eigenvalues
(roots in `ℂ` of `charpoly c`) with a basis of left eigenvectors (`v c = λ v`) for each;
`Vs[-1]` has the largest modulus and `Vs[0]` the smallest. Conventions:
* `Vs[-2]` exists (otherwise Python raises `IndexError`): `c` has a root `≠ λ₊`;
* "Eigen tie": every root `μ ≠ λ₊` has `|μ| < |λ₊|`;
* "unexpected entry": `v₊` is real, so `λ₊` is real. The model also takes `λ₋` and `v₋` real. Sage
  does not assert this, but it follows from "Eigen tie" (the roots are closed under `μ ↦ μ⁻¹`, so
  the unique root of smallest modulus is `λ₊⁻¹`, and Sage's echelonized eigenvector for a real
  eigenvalue is real);
* the tolerance `0.0001` is read as the exact rational `1/10000`;
* `w` and `x` are NOT recomputed after the sign flip: the assert tests the old `w·x`.
The echelon normalization is NOT part of `EigenOK` (it is added in `BeaconOK`), so that results
proved for every `EigenOK` choice hold for any eigenvector algorithm that does not look at `s`. -/
def EigenOK (U : Mat n) (lp lm : ℝ) (vp vm : Fin n → ℝ) : Prop :=
  vp ≠ 0 ∧ vp ᵥ* (coxQ U).map (Rat.cast : ℚ → ℝ) = lp • vp ∧
  vm ≠ 0 ∧ vm ᵥ* (coxQ U).map (Rat.cast : ℚ → ℝ) = lm • vm ∧
  (∃ μ : ℂ, Polynomial.aeval μ (coxQ U).charpoly = 0 ∧ μ ≠ (lp : ℂ)) ∧
  (∀ μ : ℂ, Polynomial.aeval μ (coxQ U).charpoly = 0 → μ ≠ (lp : ℂ) → ‖μ‖ < |lp|) ∧
  (∀ μ : ℂ, Polynomial.aeval μ (coxQ U).charpoly = 0 → |lm| ≤ ‖μ‖) ∧
  |(|lp| - |1 / lm|)| < 1 / 10000 ∧
  signForm U (vp + vm) ≠ 0

/-- The rest of `beacon_vector`:
```
    if w * x < 0:
        v_minus = -v_minus
    ...
    beacon_vector = s*v_plus + (1/s)*v_minus
    return beacon_vector
```
-/
noncomputable def beaconOf (U : Mat n) (s : ℚ) (vp vm : Fin n → ℝ) : Fin n → ℝ :=
  (s : ℝ) • vp + (1 / (s : ℝ)) • (if signForm U (vp + vm) < 0 then -vm else vm)

/-- Sage:
```
def beacon_vector(Companion, s, U):
    Vs = Companion.eigenvectors_left()
    Vs = sorted(Vs, key=lambda x: abs(x[0]))
    lam_plus = Vs[-1][0]
    v_plus = Vs[-1][1][0]
    lam_minus = Vs[0][0]
    v_minus = Vs[0][1][0]
    assert abs(Vs[-2][0]) < abs(Vs[-1][0]), "Eigen tie"
    assert abs(abs(lam_plus) - abs(1/lam_minus)) < 0.0001, "unexpected eigenvalues"
    assert all([RR(x) == x for x in v_plus]), "unexpected entry"
    w = v_plus + v_minus
    x = (U.T).inverse() * w
    if w * x < 0:
        v_minus = -v_minus
    assert w*x != 0, ...
    beacon_vector = s*v_plus + (1/s)*v_minus
    return beacon_vector
```
`ψ` is a possible return value: `EigenOK` (the eigen data and the asserts), the echelon form of
Sage's eigenvectors (`IsEchelon`), and `ψ = beaconOf U s v₊ v₋`. `s` is a positive rational (the
docstring's precondition; Sage does not check it).

The echelon normalization matters for (N): the descent with `s v₊ + s⁻¹ v₋` and with
`s a v₊ + s⁻¹ b v₋` (`a b > 0`) are the descents at the effective parameters `s` and
`s √(a/b)`, so without a fixed normalization every `s` would allow a bad effective parameter. -/
def BeaconOK (U : Mat n) (s : ℚ) (ψ : Fin n → ℝ) : Prop :=
  0 < s ∧ ∃ (lp lm : ℝ) (vp vm : Fin n → ℝ),
    EigenOK U lp lm vp vm ∧ IsEchelon vp ∧ IsEchelon vm ∧ ψ = beaconOf U s vp vm

/-- `is_mutation_acyclic(U, s)` returns `b` (for some eigenvector choice Sage can make), with
`certify` window `mmax`. -/
def RunsWith (U : Mat n) (s : ℚ) (mmax : ℕ) (b : Bool) : Prop :=
  ∃ ψ, BeaconOK U s ψ ∧ Returns U ψ mmax b

/-- Sage:
```
def is_mutation_acyclic(U, s=1.12, print_reflections=False, return_Cs=False):
    n = U.dimensions()[0]
    A = U + U.T
    C_vectors = identity_matrix(n)
    beacon = beacon_vector(-U**-1 * U.T, s, U)
    ...
    return ok
```
returns `b` (`certify` uses its default `mmax = 40`). -/
def is_mutation_acyclic (U : Mat n) (s : ℚ) (b : Bool) : Prop := RunsWith U s 40 b

/-! ## Faithfulness lemmas -/

/-! ### `reflect`, `normalize` -/

lemma normalize_eq_normPos (ψ : Fin n → ℝ) (c : Vec n) : normalize ψ c = normPos ψ c := rfl

lemma ev_normalize (ψ : Fin n → ℝ) (c : Vec n) : ev ψ (normalize ψ c) = |ev ψ c| :=
  ev_normPos ψ c

lemma ev_reflect (A : Mat n) (ψ : Fin n → ℝ) (x y : Vec n) :
    ev ψ (reflect A x y) = ev ψ x - bil A x y * ev ψ y := by
  rw [reflect, sub_eq_add_neg, ← neg_smul, ev_add, ev_smul]; push_cast; ring

/-- For a symmetric `A`, `reflect A x y` is the reflection `s_y(x)` of `Moves.lean`. -/
lemma reflect_eq_reflMat {A : Mat n} (hA : IsCartanLike A) (x y : Vec n) :
    reflect A x y = reflMat A y *ᵥ x := by
  rw [reflMat_mulVec, bil_comm hA]; rfl

/-! ### `descend` -/

lemma mem_pairs (i j : Fin n) : (i, j) ∈ pairs n := by
  simp [pairs]

lemma descend_eq_some {A : Mat n} {ψ : Fin n → ℝ} {C : Fin n → Vec n} {i j : Fin n}
    {C' : Fin n → Vec n} (h : descend A ψ C = some (i, j, C')) :
    DescTest A ψ C (i, j) ∧ C' = Function.update C i (normalize ψ (reflect A (C i) (C j))) := by
  unfold descend at h
  obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.1 h
  have hp' := List.find?_some hp
  simp only [Prod.mk.injEq] at hpe
  obtain ⟨h1, h2, h3⟩ := hpe
  have : p = (i, j) := Prod.ext h1 h2
  subst this
  exact ⟨of_decide_eq_true hp', h3.symm⟩

lemma descend_eq_none_iff {A : Mat n} {ψ : Fin n → ℝ} {C : Fin n → Vec n} :
    descend A ψ C = none ↔ ∀ i j, ¬ DescTest A ψ C (i, j) := by
  unfold descend
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro h i j ht; exact h _ (mem_pairs i j) (decide_eq_true ht)
  · intro h p _ ht; exact h p.1 p.2 (of_decide_eq_true ht)

/-- **`descend` is a descent step**: a successful `descend` is a `DStep A ψ` step of
`Descent.lean`, provided the heights `ψ(C_j)` are `≥ 0` (which `normalize` maintains). The
positivity `0 < bil A (C i) (C j)` required by `DStep` follows from the decrease test: if
`bil ≤ 0` then `ψ(r) = ψ(C_i) - bil · ψ(C_j) ≥ ψ(C_i)`. (If `ψ(C_j) = 0` the test
`|ψ(C_i)| < ψ(C_i)` fails, so no step uses such a `j`.) -/
theorem descend_some_dstep {A : Mat n} {ψ : Fin n → ℝ} {C : Fin n → Vec n}
    (hC : ∀ j, 0 ≤ ev ψ (C j)) {i j : Fin n} {C' : Fin n → Vec n}
    (h : descend A ψ C = some (i, j, C')) : DStep A ψ C C' := by
  obtain ⟨⟨hij, hdec⟩, rfl⟩ := descend_eq_some h
  simp only at hij hdec
  rw [ev_reflect] at hdec
  have hα : 0 < bil A (C i) (C j) := by
    by_contra hneg
    push Not at hneg
    have h1 : ((bil A (C i) (C j) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hneg
    have h2 : (bil A (C i) (C j) : ℝ) * ev ψ (C j) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (hC j)
    have h3 := le_abs_self (ev ψ (C i) - (bil A (C i) (C j) : ℝ) * ev ψ (C j))
    linarith
  exact .step C i j hij hα hdec

/-- A descent step passes `descend`'s test at its pair. -/
lemma dstep_descTest {A : Mat n} {ψ : Fin n → ℝ} {C C' : Fin n → Vec n} (h : DStep A ψ C C') :
    ∃ i j, DescTest A ψ C (i, j) := by
  cases h with
  | step i j hij hα hdec => exact ⟨i, j, hij, by rw [ev_reflect]; exact hdec⟩

/-- **`descend` fails iff there is no descent step** (heights `≥ 0`). -/
theorem descend_none_iff {A : Mat n} {ψ : Fin n → ℝ} {C : Fin n → Vec n}
    (hC : ∀ j, 0 ≤ ev ψ (C j)) : descend A ψ C = none ↔ ∀ C', ¬ DStep A ψ C C' := by
  constructor
  · intro h C' hs
    obtain ⟨i, j, ht⟩ := dstep_descTest hs
    exact descend_eq_none_iff.1 h i j ht
  · intro h
    by_contra hne
    obtain ⟨⟨i, j, C'⟩, hs⟩ := Option.ne_none_iff_exists'.1 hne
    exact h C' (descend_some_dstep hC hs)

/-- `normalize` keeps the heights `≥ 0`. -/
lemma descend_heights {A : Mat n} {ψ : Fin n → ℝ} {C : Fin n → Vec n}
    (hC : ∀ j, 0 ≤ ev ψ (C j)) {i j : Fin n} {C' : Fin n → Vec n}
    (h : descend A ψ C = some (i, j, C')) : ∀ l, 0 ≤ ev ψ (C' l) := by
  obtain ⟨-, rfl⟩ := descend_eq_some h
  intro l
  by_cases hl : l = i
  · subst hl; rw [Function.update_self, ev_normalize]; exact abs_nonneg _
  · rw [Function.update_of_ne hl]; exact hC l

lemma initFamily_heights (ψ : Fin n → ℝ) : ∀ i, 0 ≤ ev ψ (initFamily ψ i) := by
  intro i; rw [initFamily, ev_normalize]; exact abs_nonneg _

/-- `k` calls of `descend` are a chain of `k` descent steps, and keep the heights `≥ 0`. -/
lemma iterDescend_spec {A : Mat n} {ψ : Fin n → ℝ} :
    ∀ (k : ℕ) {C C' : Fin n → Vec n}, (∀ j, 0 ≤ ev ψ (C j)) → iterDescend A ψ k C = some C' →
      Relation.ReflTransGen (DStep A ψ) C C' ∧ ∀ j, 0 ≤ ev ψ (C' j)
  | 0, C, C', hC, h => by
    simp only [iterDescend, Option.some.injEq] at h
    subst h; exact ⟨.refl, hC⟩
  | k + 1, C, C', hC, h => by
    simp only [iterDescend] at h
    obtain ⟨⟨i, j, C1⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have hs := descend_some_dstep hC h1
    obtain ⟨hch, hpos⟩ := iterDescend_spec k (descend_heights hC h1) h2
    exact ⟨.head hs hch, hpos⟩

/-- At the exit of the loop: the family is reached by descent steps from the normalized simple
family, its heights are `≥ 0`, and no descent step applies. -/
theorem LoopEnds.spec {U : Mat n} {ψ : Fin n → ℝ} {C : Fin n → Vec n} (h : LoopEnds U ψ C) :
    Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (initFamily ψ) C ∧ (∀ j, 0 ≤ ev ψ (C j)) ∧
      ∀ C', ¬ DStep (U + Uᵀ) ψ C C' := by
  obtain ⟨k, hk, hnone⟩ := h
  obtain ⟨hch, hpos⟩ := iterDescend_spec k (initFamily_heights ψ) hk
  exact ⟨hch, hpos, (descend_none_iff hpos).1 hnone⟩

lemma iterDescend_add (A : Mat n) (ψ : Fin n → ℝ) :
    ∀ (k d : ℕ) (C : Fin n → Vec n),
      iterDescend A ψ (k + d) C = (iterDescend A ψ k C).bind (iterDescend A ψ d)
  | 0, d, C => by simp [iterDescend]
  | k + 1, d, C => by
    rw [Nat.succ_add]
    simp only [iterDescend, Option.bind_assoc]
    congr 1; funext r
    exact iterDescend_add A ψ k d r.2.2

/-- The program is deterministic: the loop exits with at most one family. -/
lemma LoopEnds.unique {U : Mat n} {ψ : Fin n → ℝ} {C C' : Fin n → Vec n} (h1 : LoopEnds U ψ C)
    (h2 : LoopEnds U ψ C') : C = C' := by
  obtain ⟨k, hk, hn⟩ := h1
  obtain ⟨k', hk', hn'⟩ := h2
  wlog hle : k ≤ k' generalizing k k' C C'
  · exact (this k' hk' hn' k hk hn (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [iterDescend_add, hk, Option.bind_some] at hk'
  cases d with
  | zero => simpa [iterDescend] using hk'
  | succ d => simp [iterDescend, hn] at hk'

/-- The program returns at most one value. -/
lemma Returns.unique {U : Mat n} {ψ : Fin n → ℝ} {mmax : ℕ} {b b' : Bool}
    (h1 : Returns U ψ mmax b) (h2 : Returns U ψ mmax b') : b = b' := by
  obtain ⟨C, hC, rfl⟩ := h1
  obtain ⟨C', hC', rfl⟩ := h2
  rw [hC.unique hC']

lemma Halts.returns {U : Mat n} {ψ : Fin n → ℝ} (h : Halts U ψ) (mmax : ℕ) :
    ∃ b, Returns U ψ mmax b := by
  obtain ⟨C, hC⟩ := h; exact ⟨_, C, hC, rfl⟩


/-! ### `descend` takes the first pair in `itertools.product` order -/

/-- The order of `itertools.product(range(n), repeat=2)`: lexicographic, `i` first. -/
def LexLt (p q : Fin n × Fin n) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

lemma pairs_pairwise (n : ℕ) : (pairs n).Pairwise LexLt := by
  unfold pairs
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange n).imp fun h => Or.inr ⟨rfl, h⟩
  · refine (List.pairwise_lt_finRange n).imp fun {a b} h => ?_
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact Or.inl h

lemma lexLt_asymm {p q : Fin n × Fin n} (h : LexLt p q) : ¬ LexLt q p := by
  unfold LexLt at *
  simp only [Fin.lt_def, Fin.ext_iff] at *
  omega

lemma lexLt_irrefl (p : Fin n × Fin n) : ¬ LexLt p p := fun h => lexLt_asymm h h

lemma find?_pairs_eq_some {p : Fin n × Fin n → Bool} {b : Fin n × Fin n} :
    (pairs n).find? p = some b ↔ p b = true ∧ ∀ a, LexLt a b → p a = false := by
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hb, as, bs, hl, has⟩
    refine ⟨hb, fun a ha => ?_⟩
    have hmem : a ∈ pairs n := mem_pairs a.1 a.2
    have hpw := pairs_pairwise n
    rw [hl] at hmem hpw
    rw [List.pairwise_append, List.pairwise_cons] at hpw
    rcases List.mem_append.1 hmem with h | h
    · simpa using has a h
    · rcases List.mem_cons.1 h with rfl | h
      · exact absurd ha (lexLt_irrefl _)
      · exact absurd ha (lexLt_asymm (hpw.2.1.1 a h))
  · rintro ⟨hb, hmin⟩
    obtain ⟨as, bs, hl⟩ := List.append_of_mem (mem_pairs b.1 b.2)
    refine ⟨hb, as, bs, hl, fun a ha => ?_⟩
    have hpw := pairs_pairwise n
    rw [hl, List.pairwise_append] at hpw
    simp [hmin a (hpw.2.2 a ha b List.mem_cons_self)]

/-- **`descend` is the first passing pair**: it returns `(i, j)` iff `(i, j)` passes the tests and
no pair before it in `itertools.product` order does; row `i` is then replaced by
`normalize(reflect(C_i, C_j))`. -/
theorem descend_eq_some_iff {A : Mat n} {ψ : Fin n → ℝ} {C : Fin n → Vec n} {i j : Fin n}
    {C' : Fin n → Vec n} :
    descend A ψ C = some (i, j, C') ↔
      DescTest A ψ C (i, j) ∧ (∀ p, LexLt p (i, j) → ¬ DescTest A ψ C p) ∧
        C' = Function.update C i (normalize ψ (reflect A (C i) (C j))) := by
  unfold descend
  constructor
  · intro h
    obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨h1, h2, h3⟩ := hpe
    have : p = (i, j) := Prod.ext h1 h2
    subst this
    obtain ⟨ht, hmin⟩ := find?_pairs_eq_some.1 hp
    refine ⟨of_decide_eq_true ht, fun q hq hq' => ?_, h3.symm⟩
    have := hmin q hq
    simp [hq'] at this
  · rintro ⟨ht, hmin, rfl⟩
    rw [Option.map_eq_some_iff]
    refine ⟨(i, j), find?_pairs_eq_some.2 ⟨decide_eq_true ht, fun q hq => ?_⟩, rfl⟩
    simpa using hmin q hq

/-! ### `tri_order` -/

/-- Invariant of the `while rem:` loop: `order` lists the removed vertices without repetition, the
entries below the diagonal in the order found so far vanish, and so do the entries from the
remaining vertices to the removed ones. -/
structure TriInv (G : Mat n) (rem : Finset (Fin n)) (order : List (Fin n)) : Prop where
  nodup : order.Nodup
  mem : ∀ x, x ∈ order ↔ x ∉ rem
  low : order.Pairwise fun u v => G v u = 0
  rest : ∀ u ∈ order, ∀ x ∈ rem, G x u = 0

lemma triInv_init (G : Mat n) : TriInv G Finset.univ [] :=
  ⟨List.nodup_nil, by simp, List.Pairwise.nil, by simp⟩

lemma triLoop_unfold (G : Mat n) (rem : Finset (Fin n)) (order : List (Fin n)) :
    triLoop G rem order =
      if rem.Nonempty then
        if hc : (cand G rem).Nonempty then
          triLoop G (rem.erase ((cand G rem).min' hc)) (order ++ [(cand G rem).min' hc])
        else none
      else some order := by
  rw [triLoop]

lemma TriInv.step {G : Mat n} {rem : Finset (Fin n)} {order : List (Fin n)}
    (h : TriInv G rem order) {v : Fin n} (hv : v ∈ cand G rem) :
    TriInv G (rem.erase v) (order ++ [v]) := by
  obtain ⟨hvr, hvc⟩ := Finset.mem_filter.1 hv
  have hvo : v ∉ order := fun h' => (h.mem v).1 h' hvr
  refine ⟨?_, fun x => ?_, ?_, fun u hu x hx => ?_⟩
  · rw [List.nodup_append]
    refine ⟨h.nodup, List.nodup_singleton v, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    exact fun e => hvo (e ▸ ha)
  · rw [List.mem_append, List.mem_singleton, Finset.mem_erase, h.mem]
    by_cases hx : x = v
    · simp [hx]
    · simp [hx]
  · rw [List.pairwise_append]
    refine ⟨h.low, List.pairwise_singleton _ _, fun u hu w hw => ?_⟩
    rw [List.mem_singleton] at hw; subst hw
    exact h.rest u hu w hvr
  · obtain ⟨hxv, hxr⟩ := Finset.mem_erase.1 hx
    rcases List.mem_append.1 hu with hu | hu
    · exact h.rest u hu x hxr
    · rw [List.mem_singleton] at hu; subst hu
      exact hvc x hxr hxv

/-- Soundness of the loop: its output lists every vertex once, with zeros below the diagonal. -/
lemma triLoop_sound (G : Mat n) :
    ∀ (k : ℕ) (rem : Finset (Fin n)), rem.card = k → ∀ (order l : List (Fin n)),
      TriInv G rem order → triLoop G rem order = some l →
        l.Nodup ∧ (∀ x, x ∈ l) ∧ l.Pairwise fun u v => G v u = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro rem hk order l hinv hl
    rw [triLoop_unfold] at hl
    split_ifs at hl with hrem hc
    · refine ih _ ?_ (rem.erase ((cand G rem).min' hc)) rfl _ l
        (hinv.step ((cand G rem).min'_mem hc)) hl
      rw [← hk]
      exact Finset.card_erase_lt_of_mem (Finset.mem_filter.1 ((cand G rem).min'_mem hc)).1
    · cases hl
      have hempty : rem = ∅ := Finset.not_nonempty_iff_eq_empty.1 hrem
      refine ⟨hinv.nodup, fun x => ?_, hinv.low⟩
      rw [hinv.mem, hempty]; exact Finset.notMem_empty x

/-- The loop does not fail when every nonempty `rem` has a candidate. -/
lemma triLoop_isSome (G : Mat n) (hc : ∀ rem : Finset (Fin n), rem.Nonempty → (cand G rem).Nonempty) :
    ∀ (k : ℕ) (rem : Finset (Fin n)), rem.card = k → ∀ order : List (Fin n),
      (triLoop G rem order).isSome := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro rem hk order
    rw [triLoop_unfold]
    split_ifs with hrem hc'
    · refine ih _ ?_ _ rfl _
      rw [← hk]
      exact Finset.card_erase_lt_of_mem (Finset.mem_filter.1 ((cand G rem).min'_mem hc')).1
    · exact absurd (hc rem hrem) hc'
    · rfl

/-- The permutation listing `l` (`a ↦ l[a]`), for a list with every vertex exactly once. -/
lemma exists_perm_ofFn {l : List (Fin n)} (hnd : l.Nodup) (hall : ∀ x, x ∈ l) :
    ∃ π : Equiv.Perm (Fin n), List.ofFn π = l := by
  let e : Fin l.length ≃ Fin n := hnd.getEquivOfForallMemList l hall
  have hlen : l.length = n := by simpa using Fintype.card_congr e
  refine ⟨(finCongr hlen.symm).trans e, ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  simp only [List.getElem_ofFn]
  rfl

/-- **Soundness of `tri_order`**: an output `l` is a permutation `π` of the vertices (`l[a] = π a`)
such that `G` reordered by `π` is upper unitriangular with entries `≤ 0` above the diagonal. -/
theorem tri_order_sound {G : Mat n} {l : List (Fin n)} (h : tri_order G = some l) :
    ∃ π : Equiv.Perm (Fin n), List.ofFn π = l ∧ IsUnitri (G.submatrix π π) ∧
      ∀ a b, a < b → G (π a) (π b) ≤ 0 := by
  unfold tri_order at h
  split_ifs at h with hdiag
  push Not at hdiag
  obtain ⟨l0, hl0, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with htest
  have hl : l0 = l := Option.some.inj h
  subst hl
  obtain ⟨hnd, hall, hlow⟩ := triLoop_sound G _ _ rfl [] l0 (triInv_init G) hl0
  obtain ⟨π, hπ⟩ := exists_perm_ofFn hnd hall
  subst hπ
  push Not at htest
  refine ⟨π, rfl, ⟨fun a => hdiag (π a), fun a b hba => ?_⟩, fun a b hab => ?_⟩
  · have := List.pairwise_iff_getElem.1 hlow b a (by simp) (by simp) hba
    simpa using this
  · have := htest ⟨a, by simp⟩ ⟨b, by simp⟩ hab
    simpa using this

/-- **Completeness of `tri_order`**: if some order makes `G` upper unitriangular with entries `≤ 0`
above the diagonal, `tri_order` returns an order (not necessarily the same one). -/
theorem tri_order_complete {G : Mat n}
    (h : ∃ π : Equiv.Perm (Fin n), IsUnitri (G.submatrix π π) ∧ ∀ a b, a < b → G (π a) (π b) ≤ 0) :
    (tri_order G).isSome := by
  obtain ⟨π, hU, hneg⟩ := h
  have hdiag : ∀ i, G i i = 1 := fun i => by
    have := hU.diag (π.symm i); simpa using this
  have hzero : ∀ x y, π.symm y < π.symm x → G x y = 0 := fun x y hxy => by
    have := hU.lower (π.symm x) (π.symm y) hxy; simpa using this
  have hcand : ∀ rem : Finset (Fin n), rem.Nonempty → (cand G rem).Nonempty := by
    intro rem hrem
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image rem (fun v => π.symm v) hrem
    refine ⟨v, Finset.mem_filter.2 ⟨hv, fun x hx hxv => hzero x v ?_⟩⟩
    exact lt_of_le_of_ne (hmin x hx) (fun e => hxv (π.symm.injective e).symm)
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (triLoop_isSome G hcand _ Finset.univ rfl [])
  obtain ⟨hnd, -, -⟩ := triLoop_sound G _ _ rfl [] l (triInv_init G) hl
  unfold tri_order
  rw [if_neg (by push Not; exact hdiag), hl, Option.bind_some, if_neg]
  · rfl
  push Not
  intro a b hab
  have hne : l[a] ≠ l[b] := fun e =>
    (Fin.ne_of_lt hab) (Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 e))
  rcases lt_trichotomy (π.symm l[a]) (π.symm l[b]) with h1 | h1 | h1
  · have := hneg _ _ h1; simpa using this
  · exact absurd (π.symm.injective h1) hne
  · rw [hzero _ _ h1]

/-- The Gram matrix computed by Sage, `C_vectors * U * C_vectors.T`. -/
lemma gram_rows_apply (U : Mat n) (C : Fin n → Vec n) (a b : Fin n) :
    (Matrix.of C * U * (Matrix.of C)ᵀ) a b = bil U (C a) (C b) := by
  have : Matrix.of C = (colMat C)ᵀ := by ext; simp [colMat]
  rw [this, transpose_transpose, transpose_colMat_mul_mul_apply]

lemma gram_rows_submatrix (U : Mat n) (C : Fin n → Vec n) (π : Equiv.Perm (Fin n)) :
    (Matrix.of C * U * (Matrix.of C)ᵀ).submatrix π π = (colMat (C ∘ π))ᵀ * U * colMat (C ∘ π) := by
  ext a b
  rw [submatrix_apply, gram_rows_apply, transpose_colMat_mul_mul_apply]; rfl

/-- `tri_order_sound` in the form `theoremA` takes. -/
theorem tri_order_sound_gram {U : Mat n} {C : Fin n → Vec n} {l : List (Fin n)}
    (h : tri_order (Matrix.of C * U * (Matrix.of C)ᵀ) = some l) :
    ∃ π : Equiv.Perm (Fin n), List.ofFn π = l ∧
      IsUnitri ((colMat (C ∘ π))ᵀ * U * colMat (C ∘ π)) ∧
      ∀ a b, a < b → ((colMat (C ∘ π))ᵀ * U * colMat (C ∘ π)) a b ≤ 0 := by
  obtain ⟨π, hl, hU, hneg⟩ := tri_order_sound h
  refine ⟨π, hl, gram_rows_submatrix U C π ▸ hU, fun a b hab => ?_⟩
  rw [← gram_rows_submatrix]; exact hneg a b hab

/-- `tri_order_complete` in the form `theoremA` takes. -/
theorem tri_order_complete_gram {U : Mat n} {C : Fin n → Vec n}
    (h : ∃ π : Equiv.Perm (Fin n), IsUnitri ((colMat (C ∘ π))ᵀ * U * colMat (C ∘ π)) ∧
      ∀ a b, a < b → ((colMat (C ∘ π))ᵀ * U * colMat (C ∘ π)) a b ≤ 0) :
    (tri_order (Matrix.of C * U * (Matrix.of C)ᵀ)).isSome := by
  obtain ⟨π, hU, hneg⟩ := h
  refine tri_order_complete ⟨π, gram_rows_submatrix U C π ▸ hU, fun a b hab => ?_⟩
  have := hneg a b hab
  rwa [← gram_rows_submatrix] at this


/-! ### `st_ok` and `certify` -/

/-- `st_ok` is the project's `StOk`. -/
lemma st_ok_iff_stOk (U : Mat n) (eps : Fin n → ℤ) : st_ok U eps ↔ StOk U eps := by
  unfold st_ok StOk
  refine forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun he => ?_, fun ha hb => ?_⟩
    · push Not at h1; exact h1 he
    · push Not at h2; exact h2 ha hb
  · rintro ⟨h1, h2⟩
    exact ⟨fun ⟨he, hp⟩ => absurd (h1 he) (not_le.2 hp), fun ⟨ha, hb, hne⟩ => hne (h2 ha hb)⟩

/-- The loop of `certify` runs over `m` with `|m| ≤ mmax`. -/
lemma mem_mList {mmax : ℕ} {m : ℤ} : m ∈ mList mmax ↔ m.natAbs ≤ mmax := by
  simp only [mList, List.mem_cons, List.mem_flatMap, List.mem_range', List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | ⟨k, ⟨i, hi, rfl⟩, hk⟩)
    · simp
    · omega
  · intro h
    by_cases h0 : m = 0
    · exact Or.inl h0
    · right
      exact ⟨m.natAbs, ⟨m.natAbs - 1, by omega, by omega⟩, by omega⟩

lemma toQ_mul (M N : Mat n) : toQ (M * N) = toQ M * toQ N := Matrix.map_mul

lemma toQ_one : toQ (1 : Mat n) = 1 := Matrix.map_one _ (map_zero _) (map_one _)

lemma toQ_transpose (M : Mat n) : toQ Mᵀ = (toQ M)ᵀ := Matrix.transpose_map

lemma toQ_neg (M : Mat n) : toQ (-M) = -toQ M := Matrix.map_neg _ (map_neg _) M

lemma toQ_pow (M : Mat n) (k : ℕ) : toQ (M ^ k) = toQ M ^ k :=
  map_pow (Int.castRingHom ℚ).mapMatrix M k

lemma det_toQ (M : Mat n) : (toQ M).det = (M.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) M).symm

lemma toQ_inv {P : Mat n} (hP : IsUnit P.det) : (toQ P)⁻¹ = toQ P⁻¹ :=
  inv_eq_right_inv (by rw [← toQ_mul, mul_nonsing_inv P hP, toQ_one])

/-- Sage's `c = -U**-1 * U.T` is the project's Coxeter matrix `c_U = s_1 ⋯ s_n`. -/
lemma coxQ_eq {U : Mat n} (hU : IsUnitri U) : coxQ U = toQ (reflProd (U + Uᵀ) simple) := by
  have h1 : toQ U * toQ (reflProd (U + Uᵀ) simple) = -(toQ U)ᵀ := by
    rw [← toQ_mul, mul_reflProd_simple hU, toQ_neg, toQ_transpose]
  have hdet : IsUnit (toQ U).det := by rw [det_toQ, det_eq_one_of_unitri hU]; simp
  unfold coxQ
  rw [neg_mul, ← mul_neg, ← h1, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]

lemma coxPow_natCast {U : Mat n} (hU : IsUnitri U) (k : ℕ) :
    coxPow hU k = reflProd (U + Uᵀ) simple ^ k := by
  unfold coxPow; rw [zpow_natCast, Units.val_pow_eq_pow_val]; rfl

/-- Sage's `c**m` (`m ∈ ℤ`) is the project's `coxPow`. -/
lemma coxQ_zpow {U : Mat n} (hU : IsUnitri U) (m : ℤ) : coxQ U ^ m = toQ (coxPow hU m) := by
  have hnat : ∀ k : ℕ, coxQ U ^ k = toQ (coxPow hU k) := fun k => by
    rw [coxPow_natCast, toQ_pow, coxQ_eq hU]
  rcases m with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast, hnat]
  · rw [zpow_negSucc, hnat]
    refine inv_eq_left_inv ?_
    rw [← toQ_mul, Int.negSucc_eq, ← Nat.cast_succ, (coxPow_inv hU _).1, toQ_one]

/-- `Cm = (c**m).T * Ginv` for `Gam = Matrix.of γ` (rows `γ a`): it is the integer matrix
`(P⁻¹ c^m)ᵀ`, `P = colMat γ`. -/
lemma certMat_eq {U : Mat n} (hU : IsUnitri U) {γ : Fin n → Vec n} (hγ : IsUnit (colMat γ).det)
    (m : ℤ) :
    (coxQ U ^ m)ᵀ * (toQ (Matrix.of γ))⁻¹ = toQ (((colMat γ)⁻¹ * coxPow hU m)ᵀ) := by
  have hof : Matrix.of γ = (colMat γ)ᵀ := by ext; simp [colMat]
  have hT : IsUnit ((colMat γ)ᵀ).det := by rwa [det_transpose]
  rw [hof, toQ_inv hT, coxQ_zpow hU, ← toQ_transpose, ← toQ_mul, transpose_mul,
    transpose_nonsing_inv]

lemma transpose_row (X : Mat n) (k : Fin n) : Xᵀ k = X *ᵥ simple k := by
  ext a; simp [mulVec, dotProduct, simple, Pi.single_apply]

/-- The sign that `certify` records for a nonzero sign-coherent row. -/
def sgn (v : Vec n) : ℤ := if Nonneg v then 1 else -1

lemma rowSign_cast (v : Vec n) :
    rowSign (fun a => (v a : ℚ)) =
      if v ≠ 0 ∧ (Nonneg v ∨ Nonpos v) then some (sgn v) else none := by
  have h0 : ((fun a => (v a : ℚ)) = 0) ↔ v = 0 := by
    constructor
    · intro h; funext a; simpa using congrFun h a
    · intro h; subst h; funext a; simp
  have h1 : (∀ x, (0 : ℚ) ≤ v x) ↔ Nonneg v := by simp [Nonneg]
  have h2 : (∀ x, (v x : ℚ) ≤ 0) ↔ Nonpos v := by simp [Nonpos]
  unfold rowSign
  simp only [h0, h1, h2]
  by_cases hv : v = 0 <;> by_cases hp : Nonneg v <;> by_cases hn : Nonpos v <;> simp [hv, hp, hn, sgn]

lemma certEps_toQ (R : Mat n) :
    certEps (toQ R) = if ∀ k, R k ≠ 0 ∧ (Nonneg (R k) ∨ Nonpos (R k))
      then some (fun k => sgn (R k)) else none := by
  have hrow : ∀ k, rowSign (toQ R k) =
      if R k ≠ 0 ∧ (Nonneg (R k) ∨ Nonpos (R k)) then some (sgn (R k)) else none :=
    fun k => rowSign_cast (R k)
  unfold certEps
  by_cases h : ∀ k, R k ≠ 0 ∧ (Nonneg (R k) ∨ Nonpos (R k))
  · have hs : ∀ k, (rowSign (toQ R k)).isSome := fun k => by rw [hrow, if_pos (h k)]; rfl
    rw [dif_pos hs, if_pos h]
    congr 1; funext k
    exact Option.get_of_eq_some _ (by rw [hrow, if_pos (h k)])
  · rw [if_neg h, dif_neg]
    intro hs; apply h; intro k
    have := hs k
    rw [hrow] at this
    split_ifs at this with h'
    · exact h'
    · simp at this

/-- Row `k` of `Cm`, as an integer vector: `P⁻¹ c^m e_k`. -/
noncomputable def certVec {U : Mat n} (hU : IsUnitri U) (γ : Fin n → Vec n) (m : ℤ) (k : Fin n) :
    Vec n := ((colMat γ)⁻¹ * coxPow hU m) *ᵥ simple k

/-- What `certify`'s test for one `m` checks, for a unimodular family. -/
lemma certTest_iff {U : Mat n} (hU : IsUnitri U) {γ : Fin n → Vec n} (hγ : IsUnit (colMat γ).det)
    (m : ℤ) :
    certTest U (Matrix.of γ) m = true ↔
      (∀ k, certVec hU γ m k ≠ 0 ∧ (Nonneg (certVec hU γ m k) ∨ Nonpos (certVec hU γ m k))) ∧
      (st_ok U (fun k => sgn (certVec hU γ m k)) ∨ st_ok U (fun k => -sgn (certVec hU γ m k))) := by
  unfold certTest
  rw [certMat_eq hU hγ, certEps_toQ]
  simp only [transpose_row]
  by_cases h : ∀ k, certVec hU γ m k ≠ 0 ∧
      (Nonneg (certVec hU γ m k) ∨ Nonpos (certVec hU γ m k))
  · simp only [certVec] at h
    rw [if_pos h]
    simp only [decide_eq_true_eq, certVec]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [certVec] at h
    rw [if_neg h]
    simp only [Bool.false_eq_true, false_iff, not_and, certVec]
    exact fun h' => absurd h' h

lemma colMat_comp_mulVec (γ : Fin n → Vec n) (π : Equiv.Perm (Fin n)) (v : Vec n) :
    colMat (γ ∘ π) *ᵥ (v ∘ π) = colMat γ *ᵥ v := by
  ext i
  simp only [mulVec, dotProduct, colMat, Matrix.of_apply, Function.comp]
  exact Equiv.sum_comp π (fun a => γ a i * v a)

lemma nonneg_comp (v : Vec n) (π : Equiv.Perm (Fin n)) : Nonneg (v ∘ π) ↔ Nonneg v :=
  ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩

lemma nonpos_comp (v : Vec n) (π : Equiv.Perm (Fin n)) : Nonpos (v ∘ π) ↔ Nonpos v :=
  ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩

lemma nonneg_neg (v : Vec n) : Nonneg (-v) ↔ Nonpos v :=
  ⟨fun h i => by have := h i; simp at this; omega, fun h i => by have := h i; simp; omega⟩

lemma nonpos_neg (v : Vec n) : Nonpos (-v) ↔ Nonneg v :=
  ⟨fun h i => by have := h i; simp at this; omega, fun h i => by have := h i; simp; omega⟩

lemma not_nonpos_of_nonneg {v : Vec n} (hv : v ≠ 0) (h : Nonneg v) : ¬ Nonpos v :=
  fun h' => hv (funext fun i => le_antisymm (h' i) (h i))

lemma sgn_comp (v : Vec n) (π : Equiv.Perm (Fin n)) : sgn (v ∘ π) = sgn v := by
  simp only [sgn, nonneg_comp]

lemma sgn_neg {v : Vec n} (hv : v ≠ 0) (hsc : Nonneg v ∨ Nonpos v) : sgn (-v) = -sgn v := by
  unfold sgn
  by_cases hp : Nonneg v
  · have : ¬ Nonneg (-v) := by rw [nonneg_neg]; exact not_nonpos_of_nonneg hv hp
    rw [if_neg this, if_pos hp]
  · have : Nonneg (-v) := by rw [nonneg_neg]; exact hsc.resolve_left hp
    rw [if_pos this, if_neg hp, neg_neg]

lemma comp_ne_zero {v : Vec n} (hv : v ≠ 0) (π : Equiv.Perm (Fin n)) : v ∘ π ≠ 0 := by
  intro h; apply hv; funext a; have := congrFun h (π.symm a); simpa using this

/-- **Soundness of `certify`**: an output `m` (with `|m| ≤ mmax`) gives the certificate data of
`theoremA` in any order `π` of the family: `g = ±1` and nonzero sign-coherent integer vectors
`r k` with `Σ_a r_k,a γ_{π a} = g c^m e_k` and `StOk` for their signs. (For the Sage family the
rows of `Cm` are `r k ∘ π⁻¹`, up to the sign `g`.) -/
theorem certify_sound {U : Mat n} (hU : IsUnitri U) {γ : Fin n → Vec n}
    (hγ : IsUnit (colMat γ).det) (π : Equiv.Perm (Fin n)) {mmax : ℕ} {m : ℤ}
    (h : certify U (Matrix.of γ) mmax = some m) :
    m.natAbs ≤ mmax ∧ ∃ (g : ℤ) (r : Fin n → Vec n), (g = 1 ∨ g = -1) ∧
      (∀ k, colMat (γ ∘ π) *ᵥ r k = g • (coxPow hU m *ᵥ simple k)) ∧ (∀ k, r k ≠ 0) ∧
      (∀ k, Nonneg (r k) ∨ Nonpos (r k)) ∧ StOk U (fun k => if Nonneg (r k) then 1 else -1) := by
  refine ⟨mem_mList.1 (List.mem_of_find?_eq_some h), ?_⟩
  obtain ⟨hrows, hst⟩ := (certTest_iff hU hγ m).1 (List.find?_some h)
  set r0 := certVec hU γ m with hr0
  have hP : ∀ k, colMat γ *ᵥ r0 k = coxPow hU m *ᵥ simple k := by
    intro k
    rw [hr0, certVec, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hγ, Matrix.one_mul]
  rcases hst with hst | hst
  · refine ⟨1, fun k => r0 k ∘ π, Or.inl rfl, fun k => ?_, fun k => comp_ne_zero (hrows k).1 π,
      fun k => ?_, ?_⟩
    · rw [colMat_comp_mulVec, hP, one_smul]
    · rw [nonneg_comp, nonpos_comp]; exact (hrows k).2
    · rw [← st_ok_iff_stOk]
      change st_ok U fun k => sgn (r0 k ∘ π)
      simpa only [sgn_comp] using hst
  · refine ⟨-1, fun k => -(r0 k ∘ π), Or.inr rfl, fun k => ?_, fun k => ?_, fun k => ?_, ?_⟩
    · rw [mulVec_neg, colMat_comp_mulVec, hP, neg_one_smul]
    · exact neg_ne_zero.2 (comp_ne_zero (hrows k).1 π)
    · rw [nonneg_neg, nonpos_neg, nonneg_comp, nonpos_comp]; exact (hrows k).2.symm
    · rw [← st_ok_iff_stOk]
      change st_ok U fun k => sgn (-(r0 k ∘ π))
      have : ∀ k, sgn (-(r0 k ∘ π)) = -sgn (r0 k) := fun k => by
        rw [sgn_neg (comp_ne_zero (hrows k).1 π)
          (by rw [nonneg_comp, nonpos_comp]; exact (hrows k).2), sgn_comp]
      simpa only [this] using hst

lemma colMat_comp_eq_submatrix (γ : Fin n → Vec n) (π : Equiv.Perm (Fin n)) :
    colMat (γ ∘ π) = (colMat γ).submatrix id π := by
  ext i a; simp [colMat]

lemma isUnit_det_colMat_of_comp {γ : Fin n → Vec n} {π : Equiv.Perm (Fin n)}
    (h : IsUnit (colMat (γ ∘ π)).det) : IsUnit (colMat γ).det := by
  rw [colMat_comp_eq_submatrix, det_permute'] at h
  exact isUnit_of_mul_isUnit_right h

/-- **Completeness of `certify`**: certificate data with `|m| ≤ mmax` (in any order `π` of the
family) makes `certify` succeed (with the first `m` of its loop that works). -/
theorem certify_complete {U : Mat n} (hU : IsUnitri U) {γ : Fin n → Vec n}
    (π : Equiv.Perm (Fin n)) {mmax : ℕ} {m g : ℤ} (hm : m.natAbs ≤ mmax) (hg : g = 1 ∨ g = -1)
    (r : Fin n → Vec n) (hr : ∀ k, colMat (γ ∘ π) *ᵥ r k = g • (coxPow hU m *ᵥ simple k))
    (hne : ∀ k, r k ≠ 0) (hsc : ∀ k, Nonneg (r k) ∨ Nonpos (r k))
    (hst : StOk U (fun k => if Nonneg (r k) then 1 else -1)) :
    (certify U (Matrix.of γ) mmax).isSome := by
  have hgg : g * g = 1 := by rcases hg with rfl | rfl <;> norm_num
  -- the family is unimodular
  have hmat : colMat (γ ∘ π) * colMat r = g • coxPow hU m := by
    ext i k
    have := congrFun (hr k) i
    simpa [mulVec, dotProduct, mul_apply, colMat, simple, Pi.single_apply] using this
  have hcm : IsUnit (coxPow hU m).det := by
    have := congrArg det (coxPow_inv hU m).2
    rw [det_mul, det_one] at this
    exact IsUnit.of_mul_eq_one _ this
  have hg' : IsUnit (g ^ Fintype.card (Fin n)) := by
    rcases hg with rfl | rfl
    · simp
    · exact (isUnit_neg_one (α := ℤ)).pow _
  have hγ : IsUnit (colMat γ).det := by
    have := congrArg det hmat
    rw [det_mul, det_smul] at this
    have hu : IsUnit ((colMat (γ ∘ π)).det * (colMat r).det) := by rw [this]; exact hg'.mul hcm
    exact isUnit_det_colMat_of_comp (isUnit_of_mul_isUnit_left hu)
  -- the rows of `Cm`
  have hrow : ∀ k, certVec hU γ m k = g • (r k ∘ π.symm) := by
    intro k
    have h1 : colMat γ *ᵥ (r k ∘ π.symm) = colMat (γ ∘ π) *ᵥ r k := by
      rw [← colMat_comp_mulVec γ π]; congr 1; funext a; simp
    have h2 : coxPow hU m *ᵥ simple k = g • (colMat γ *ᵥ (r k ∘ π.symm)) := by
      rw [h1, hr k, smul_smul, hgg, one_smul]
    rw [certVec, ← mulVec_mulVec, h2, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hγ,
      one_mulVec]
  have hne' : ∀ k, r k ∘ π.symm ≠ 0 := fun k => comp_ne_zero (hne k) π.symm
  have hsc' : ∀ k, Nonneg (r k ∘ π.symm) ∨ Nonpos (r k ∘ π.symm) := fun k => by
    rw [nonneg_comp, nonpos_comp]; exact hsc k
  have htest : certTest U (Matrix.of γ) m = true := by
    rw [certTest_iff hU hγ]
    rw [← st_ok_iff_stOk] at hst
    change st_ok U (fun k => sgn (r k)) at hst
    rcases hg with rfl | rfl
    · simp only [hrow, one_smul, sgn_comp]
      exact ⟨fun k => ⟨hne' k, hsc' k⟩, Or.inl hst⟩
    · simp only [hrow, neg_one_smul, sgn_neg (hne' _) (hsc' _), sgn_comp, neg_neg]
      refine ⟨fun k => ⟨neg_ne_zero.2 (hne' k), ?_⟩, Or.inr hst⟩
      rw [nonneg_neg, nonpos_neg]; exact (hsc' k).symm
  exact List.find?_isSome.2 ⟨m, mem_mList.2 hm, htest⟩


end QuiverMutation.UserImpl

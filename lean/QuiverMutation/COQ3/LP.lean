import QuiverMutation.COQ.WiggleClass
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Constructing a cyclic ordering with prescribed winding numbers ([FN, Thm 2.16])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

Let `Q` be an `n`-vertex quiver (skew-symmetric `B`), `C_1, …, C_m` cycles of the underlying simple
graph `K_Q` (with directions of traversal) spanning `H_1(K_Q, ℤ)`, and `w_1, …, w_m ∈ ℤ`.

* `lpSet B len C w` is the polyhedral set `P` of [FN, Def 3.2]: points `θ = (θ_{uv})` (one real
  coordinate for each ordered pair of vertices; `θ_{uv} = 0` off the edges, `θ_{vu} = n - θ_{uv}` on
  the edges), with `1 ≤ θ_{uv} ≤ n - 1` on every edge and `∑_j θ_{u_j u_{j+1}} = n (ℓ_i + w_i)` along
  every cycle `C_i = (u_0 - ⋯ - u_k = u_0)`, `ℓ_i = #{j | u_j ← u_{j+1}}`.
  `lpSet_eq_polyhedron`: `P` is cut out by an explicit list of at most `4 n² + 2 m` linear
  inequalities in the `n²`-dimensional real vector space `Fin n → Fin n → ℝ`.
* `lpOrder B θ` is the cyclic ordering `σ_θ` of [FN, Def 3.4]: for a vertex `v`, `ℛ(v)` is the sum of
  `θ` along a fixed path from a fixed root of the connected component of `v` to `v` (the paths of
  the spanning tree in [FN] may be replaced by any fixed choice of paths), and the vertices are
  ordered by `ℛ(v) mod n ∈ [0, n)`, ties broken by the labels.
* **`fn_thm_2_16`** ([FN, Thm 2.16]): every point `θ ∈ P` yields the cyclic ordering `σ_θ` with
  `wind(C_i, σ_θ) = w_i` for all `i`; if `P = ∅`, no cyclic ordering has these winding numbers
  ([FN, Lemma 3.3]: the distances `θ(σ, u, v)` of such an ordering form a point of `P`).

`H_1(K_Q, ℤ)` is the group of integer `1`-cycles of the graph `K_Q` (`IsCirc`: antisymmetric
integer functions on ordered pairs, supported on edges, with zero divergence), and `cycVec C` is the
`1`-cycle of a closed walk. The hypothesis `SpansH1` says that the `cycVec C_i` generate it.
-/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### Definitions -/

/-- `ℓ(C) = #{j | u_j ← u_{j+1}}` for a closed walk `C = (u_0 - u_1 - ⋯ - u_k = u_0)`
([FN, Def 2.10]). -/
def lCnt (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : ℕ :=
  (Finset.univ.filter fun j => B (w j) (w (finRotate ℓ j)) < 0).card

/-- The integer `1`-chain of the closed walk `w` (traversed in its direction): the coefficient of the
oriented edge `u → v` is the number of steps `u ↦ v` minus the number of steps `v ↦ u`. -/
def cycVec {ℓ : ℕ} (w : Fin ℓ → Fin n) (u v : Fin n) : ℤ :=
  ∑ j, ((if w j = u ∧ w (finRotate ℓ j) = v then 1 else 0) -
    (if w j = v ∧ w (finRotate ℓ j) = u then 1 else 0))

/-- Integer `1`-cycles of the simple graph `K_Q`, i.e. the elements of `H_1(K_Q, ℤ)`: antisymmetric
integer functions on ordered pairs of vertices, supported on the edges, with zero boundary. -/
def IsCirc (B : Mat n) (f : Fin n → Fin n → ℤ) : Prop :=
  (∀ u v, f v u = -f u v) ∧ (∀ u v, B u v = 0 → f u v = 0) ∧ ∀ u, ∑ v, f u v = 0

/-- The cycles `C_1, …, C_m` span `H_1(K_Q, ℤ)`. -/
def SpansH1 (B : Mat n) {m : ℕ} (len : Fin m → ℕ) (C : ∀ i, Fin (len i) → Fin n) : Prop :=
  ∀ f, IsCirc B f → ∃ a : Fin m → ℤ, ∀ u v, f u v = ∑ i, a i * cycVec (C i) u v

/-- **[FN, Def 3.2]** The polyhedral set `P`. -/
def lpSet (B : Mat n) {m : ℕ} (len : Fin m → ℕ) (C : ∀ i, Fin (len i) → Fin n) (w : Fin m → ℤ) :
    Set (Fin n → Fin n → ℝ) :=
  {θ | (∀ u v, B u v ≠ 0 → 1 ≤ θ u v ∧ θ u v ≤ n - 1 ∧ θ v u = n - θ u v) ∧
    (∀ u v, B u v = 0 → θ u v = 0) ∧
    ∀ i, ∑ j, θ (C i j) (C i (finRotate (len i) j)) = n * ((lCnt B (C i) : ℝ) + w i)}

/-! ### Sums along lists of steps -/

/-- Sum of `θ` along a list of steps. -/
def sumL (θ : Fin n → Fin n → ℝ) (l : List (Fin n × Fin n)) : ℝ := (l.map fun p => θ p.1 p.2).sum

/-- The `1`-chain of a list of steps. -/
def vecL (l : List (Fin n × Fin n)) (u v : Fin n) : ℤ :=
  (l.map fun p => (if p = (u, v) then (1 : ℤ) else 0) - (if p = (v, u) then 1 else 0)).sum

/-- The linear functional `f ↦ ∑_{u < v} f(u, v) θ(u, v)` on `1`-chains. -/
def linL (θ : Fin n → Fin n → ℝ) (f : Fin n → Fin n → ℤ) : ℝ :=
  ∑ u, ∑ v, if u < v then (f u v : ℝ) * θ u v else 0

lemma sumL_append (θ : Fin n → Fin n → ℝ) (l₁ l₂ : List (Fin n × Fin n)) :
    sumL θ (l₁ ++ l₂) = sumL θ l₁ + sumL θ l₂ := by
  simp [sumL]

lemma vecL_append (l₁ l₂ : List (Fin n × Fin n)) (u v : Fin n) :
    vecL (l₁ ++ l₂) u v = vecL l₁ u v + vecL l₂ u v := by
  simp [vecL]

lemma linL_add (θ : Fin n → Fin n → ℝ) (f g : Fin n → Fin n → ℤ) :
    linL θ (f + g) = linL θ f + linL θ g := by
  simp only [linL, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [add_mul]

lemma linL_sub (θ : Fin n → Fin n → ℝ) (f g : Fin n → Fin n → ℤ) :
    linL θ (f - g) = linL θ f - linL θ g := by
  simp only [linL, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [sub_mul]

lemma linL_sum {m : ℕ} (θ : Fin n → Fin n → ℝ) (a : Fin m → ℤ) (F : Fin m → Fin n → Fin n → ℤ) :
    linL θ (fun u v => ∑ i, a i * F i u v) = ∑ i, (a i : ℝ) * linL θ (F i) := by
  have h1 : ∀ u v : Fin n, (if u < v then ((∑ i, a i * F i u v : ℤ) : ℝ) * θ u v else 0) =
      ∑ i, (a i : ℝ) * (if u < v then (F i u v : ℝ) * θ u v else 0) := by
    intro u v
    split_ifs
    · push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    · simp
  simp only [linL, h1, Finset.mul_sum]
  conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
  exact Finset.sum_comm

lemma linL_delta (θ : Fin n → Fin n → ℝ) (a b : Fin n) :
    linL θ (fun u v => if (a, b) = (u, v) then (1 : ℤ) else 0) = if a < b then θ a b else 0 := by
  unfold linL
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro v _ hv; simp [Prod.ext_iff, Ne.symm hv]
    · simp
  · intro u _ hu; apply Finset.sum_eq_zero; intro v _; simp [Prod.ext_iff, Ne.symm hu]
  · simp

/-- Edge conditions on `θ` used below. -/
def EdgeOK (B : Mat n) (θ : Fin n → Fin n → ℝ) : Prop :=
  ∀ u v, B u v ≠ 0 → θ v u = n - θ u v

/-- **Key identity.** Along any list of steps on edges, the sum of `θ` equals the linear functional
`linL θ` of its `1`-chain, up to an integer multiple of `n`. -/
lemma sumL_eq_linL {B : Mat n} (hB : IsSkew B) {θ : Fin n → Fin n → ℝ} (hθ : EdgeOK B θ) :
    ∀ l : List (Fin n × Fin n), (∀ p ∈ l, B p.1 p.2 ≠ 0) →
      ∃ N : ℤ, sumL θ l = linL θ (vecL l) + n * N
  | [], _ => ⟨0, by simp [sumL, vecL, linL]⟩
  | (a, b) :: l, hl => by
    obtain ⟨N, hN⟩ := sumL_eq_linL hB hθ l fun p hp => hl p (List.mem_cons_of_mem _ hp)
    have hab : B a b ≠ 0 := hl (a, b) (by simp)
    have hne : a ≠ b := by rintro rfl; exact hab (by have := hB a a; omega)
    have hvec : vecL ((a, b) :: l) = vecL l + fun u v =>
        (if (a, b) = (u, v) then (1 : ℤ) else 0) - (if (a, b) = (v, u) then 1 else 0) := by
      funext u v; simp [vecL, add_comm]
    have hsingle : linL θ (fun u v =>
        (if (a, b) = (u, v) then (1 : ℤ) else 0) - (if (a, b) = (v, u) then 1 else 0)) =
        (if a < b then θ a b else 0) - (if b < a then θ b a else 0) := by
      have e2 : (fun u v => if (a, b) = (v, u) then (1 : ℤ) else 0) =
          fun u v => if (b, a) = (u, v) then (1 : ℤ) else 0 := by
        funext u v; simp only [Prod.ext_iff]; congr 1; exact propext ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
      have := linL_sub θ (fun u v => if (a, b) = (u, v) then (1 : ℤ) else 0)
        (fun u v => if (a, b) = (v, u) then (1 : ℤ) else 0)
      have h3 : linL θ (fun u v => if (a, b) = (v, u) then (1 : ℤ) else 0) =
          if b < a then θ b a else 0 := by rw [e2]; exact linL_delta θ b a
      rw [linL_delta, h3] at this
      exact this
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨N, ?_⟩
      rw [hvec, linL_add, hsingle, if_pos h, if_neg (not_lt.2 h.le)]
      simp only [sumL, List.map_cons, List.sum_cons] at hN ⊢
      rw [hN]; ring
    · refine ⟨N + 1, ?_⟩
      rw [hvec, linL_add, hsingle, if_neg (not_lt.2 h.le), if_pos h, hθ a b hab]
      simp only [sumL, List.map_cons, List.sum_cons] at hN ⊢
      rw [hN]; push_cast; ring

/-! ### The underlying simple graph and its walks -/

/-- The underlying simple graph `K_Q` ([FN, Def 1.7]). -/
def kG (B : Mat n) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u v => B u v ≠ 0

lemma kG_adj {B : Mat n} (hB : IsSkew B) {u v : Fin n} : (kG B).Adj u v ↔ B u v ≠ 0 := by
  simp only [kG, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · intro h'; apply h; rw [hB u v, h', neg_zero]
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl; exact h (by have := hB u u; omega)

/-- The list of steps of a walk. -/
def walkL {G : SimpleGraph (Fin n)} {a b : Fin n} (p : G.Walk a b) : List (Fin n × Fin n) :=
  p.darts.map (·.toProd)

lemma walkL_edges {B : Mat n} (hB : IsSkew B) {a b : Fin n} (p : (kG B).Walk a b) :
    ∀ q ∈ walkL p, B q.1 q.2 ≠ 0 := by
  intro q hq
  simp only [walkL, List.mem_map] at hq
  obtain ⟨d, _, rfl⟩ := hq
  exact (kG_adj hB).1 d.adj

lemma vecL_cons (x : Fin n × Fin n) (l : List (Fin n × Fin n)) (u v : Fin n) :
    vecL (x :: l) u v = ((if x = (u, v) then (1 : ℤ) else 0) - (if x = (v, u) then 1 else 0)) +
      vecL l u v := by
  simp [vecL]

lemma sum_vecL_single (a c u : Fin n) :
    ∑ v, ((if (a, c) = (u, v) then (1 : ℤ) else 0) - (if (a, c) = (v, u) then 1 else 0)) =
      (if u = a then 1 else 0) - (if u = c then 1 else 0) := by
  rw [Finset.sum_sub_distrib]
  simp only [Prod.mk.injEq]
  congr 1
  · by_cases h : u = a
    · subst h; simp
    · simp [Ne.symm h, h]
  · by_cases h : u = c
    · subst h; simp
    · simp [Ne.symm h, h]

/-- The boundary of the steps of a walk from `a` to `b` is `b - a`. -/
lemma div_walkL {G : SimpleGraph (Fin n)} {a b : Fin n} (p : G.Walk a b) (u : Fin n) :
    ∑ v, vecL (walkL p) u v = (if u = a then 1 else 0) - (if u = b then 1 else 0) := by
  induction p with
  | nil => simp [walkL, vecL]
  | cons h p ih =>
    rename_i a c b
    simp only [walkL, SimpleGraph.Walk.darts_cons, List.map_cons] at ih ⊢
    simp only [vecL_cons, Finset.sum_add_distrib, ih]
    rw [sum_vecL_single]
    ring

lemma vecL_anti (l : List (Fin n × Fin n)) (u v : Fin n) : vecL l v u = -vecL l u v := by
  induction l with
  | nil => simp [vecL]
  | cons x l ih => rw [vecL_cons, vecL_cons, ih]; ring

lemma vecL_zero {B : Mat n} (hB : IsSkew B) {l : List (Fin n × Fin n)}
    (hl : ∀ p ∈ l, B p.1 p.2 ≠ 0) {u v : Fin n} (huv : B u v = 0) : vecL l u v = 0 := by
  unfold vecL
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have h1 : p ≠ (u, v) := by rintro rfl; exact hl _ hp huv
  have h2 : p ≠ (v, u) := by rintro rfl; exact hl _ hp (by rw [hB u v, huv, neg_zero])
  simp [h1, h2]

/-! ### The potential `ℛ` -/

/-- A fixed root of the connected component of `v` in `K_Q`. -/
noncomputable def root (B : Mat n) (v : Fin n) : Fin n := ((kG B).connectedComponentMk v).out

lemma root_reach (B : Mat n) (v : Fin n) : (kG B).Reachable (root B v) v :=
  SimpleGraph.ConnectedComponent.exact (Quot.out_eq _)

lemma root_eq_of_adj {B : Mat n} {u v : Fin n} (h : (kG B).Adj u v) : root B u = root B v := by
  unfold root
  rw [SimpleGraph.ConnectedComponent.sound h.reachable]

/-- A fixed path from the root of the component of `v` to `v`. -/
noncomputable def rootWalk (B : Mat n) (v : Fin n) : (kG B).Walk (root B v) v := (root_reach B v).some

/-- `ℛ(v)`: the sum of `θ` along the fixed path from the root to `v` ([FN, Def 3.4]). -/
noncomputable def potR (B : Mat n) (θ : Fin n → Fin n → ℝ) (v : Fin n) : ℝ :=
  sumL θ (walkL (rootWalk B v))

/-- The list of steps of a closed walk `w : Fin ℓ → Fin n`. -/
def cycL {ℓ : ℕ} (w : Fin ℓ → Fin n) : List (Fin n × Fin n) := List.ofFn fun j => (w j, w (finRotate ℓ j))

lemma sumL_cycL (θ : Fin n → Fin n → ℝ) {ℓ : ℕ} (w : Fin ℓ → Fin n) :
    sumL θ (cycL w) = ∑ j, θ (w j) (w (finRotate ℓ j)) := by
  simp [sumL, cycL, List.sum_ofFn]

lemma vecL_cycL {ℓ : ℕ} (w : Fin ℓ → Fin n) : vecL (cycL w) = cycVec w := by
  funext u v
  simp only [vecL, cycL, List.map_ofFn, List.sum_ofFn, cycVec, Function.comp_apply, Prod.mk.injEq]

/-- If the cycles span `H_1` and `θ` sums to a multiple of `n` along each of them, then `ℛ` is a
potential for `θ` modulo `n` ([FN, Lemma 3.5]). -/
lemma potR_diff {B : Mat n} (hB : IsSkew B) {θ : Fin n → Fin n → ℝ} (hθ : EdgeOK B θ)
    {m : ℕ} {len : Fin m → ℕ} {C : ∀ i, Fin (len i) → Fin n} (hS : SpansH1 B len C)
    (hCadj : ∀ i j, B (C i j) (C i (finRotate (len i) j)) ≠ 0)
    (hcyc : ∀ i, ∃ k : ℤ, ∑ j, θ (C i j) (C i (finRotate (len i) j)) = n * k)
    {u v : Fin n} (huv : B u v ≠ 0) : ∃ k : ℤ, potR B θ v - potR B θ u - θ u v = n * k := by
  -- each cycle: `linL` of its chain is a multiple of `n`
  have hlin : ∀ i, ∃ k : ℤ, linL θ (cycVec (C i)) = n * k := by
    intro i
    obtain ⟨k, hk⟩ := hcyc i
    obtain ⟨N, hN⟩ := sumL_eq_linL hB hθ (cycL (C i)) (by
      intro p hp
      simp only [cycL, List.mem_ofFn] at hp
      obtain ⟨j, rfl⟩ := hp
      exact hCadj i j)
    rw [sumL_cycL, hk, vecL_cycL] at hN
    exact ⟨k - N, by push_cast; linarith⟩
  choose k hk using hlin
  set l₁ := walkL (rootWalk B u) ++ [(u, v)]
  set l₂ := walkL (rootWalk B v)
  have he₁ : ∀ p ∈ l₁, B p.1 p.2 ≠ 0 := by
    intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact walkL_edges hB _ p hp
    · simp only [List.mem_singleton] at hp; subst hp; exact huv
  have he₂ : ∀ p ∈ l₂, B p.1 p.2 ≠ 0 := walkL_edges hB _
  set f : Fin n → Fin n → ℤ := vecL l₁ - vecL l₂ with hf
  have hroot : root B u = root B v := root_eq_of_adj ((kG_adj hB).2 huv)
  have hcirc : IsCirc B f := by
    refine ⟨fun a b => ?_, fun a b hab => ?_, fun a => ?_⟩
    · simp only [hf, Pi.sub_apply, vecL_anti l₁ a b, vecL_anti l₂ a b]; ring
    · simp only [hf, Pi.sub_apply, vecL_zero hB he₁ hab, vecL_zero hB he₂ hab, sub_zero]
    · simp only [hf, Pi.sub_apply, Finset.sum_sub_distrib, l₁, l₂, vecL_append,
        Finset.sum_add_distrib, div_walkL]
      rw [show (∑ x, vecL [(u, v)] a x) = (if a = u then 1 else 0) - (if a = v then 1 else 0) by
        simp only [vecL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact sum_vecL_single u v a, hroot]
      ring
  obtain ⟨a, ha⟩ := hS f hcirc
  have hlf : linL θ f = n * ∑ i, (a i * k i : ℤ) := by
    have : f = fun u v => ∑ i, a i * cycVec (C i) u v := funext fun u => funext fun v => ha u v
    rw [this, linL_sum]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hk i]; ring
  obtain ⟨N₁, hN₁⟩ := sumL_eq_linL hB hθ l₁ he₁
  obtain ⟨N₂, hN₂⟩ := sumL_eq_linL hB hθ l₂ he₂
  have hsub : linL θ f = linL θ (vecL l₁) - linL θ (vecL l₂) := linL_sub θ _ _
  have h1 : sumL θ l₁ = potR B θ u + θ u v := by
    simp [l₁, potR, sumL]
  have h2 : sumL θ l₂ = potR B θ v := rfl
  refine ⟨N₂ - N₁ - ∑ i, a i * k i, ?_⟩
  push_cast at hlf ⊢
  linear_combination h1 - h2 - hN₁ + hN₂ + hsub - hlf

/-! ### The cyclic ordering `σ_θ` -/

/-- The rank of `v` for a key function with values in a linear order. -/
def rankOf {α : Type*} [LinearOrder α] (g : Fin n → α) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun u => g u < g v).card

lemma rankOf_lt_of_lt {α : Type*} [LinearOrder α] (g : Fin n → α) {u v : Fin n} (h : g u < g v) :
    rankOf g u < rankOf g v := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun he => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.trans h
  · have : u ∈ (Finset.univ.filter fun x => g x < g v) := by simp [h]
    rw [← he] at this; simp at this

lemma rankOf_lt_iff {α : Type*} [LinearOrder α] {g : Fin n → α} (hg : Function.Injective g)
    {u v : Fin n} : rankOf g u < rankOf g v ↔ g u < g v := by
  refine ⟨fun h => ?_, rankOf_lt_of_lt g⟩
  by_contra h'
  rcases (not_lt.1 h').lt_or_eq with h'' | h''
  · exact absurd h (not_lt.2 (rankOf_lt_of_lt g h'').le)
  · rw [hg h''] at h; exact lt_irrefl _ h

lemma rankOf_injective {α : Type*} [LinearOrder α] {g : Fin n → α} (hg : Function.Injective g) :
    Function.Injective (rankOf g) := fun u v h => by
  by_contra hne
  rcases lt_or_gt_of_ne (hg.ne hne) with h' | h'
  · exact (rankOf_lt_of_lt g h').ne h
  · exact (rankOf_lt_of_lt g h').ne' h

/-- `ℛ(v) mod n`, the representative in `[0, n)`. -/
noncomputable def xr (B : Mat n) (θ : Fin n → Fin n → ℝ) (v : Fin n) : ℝ :=
  potR B θ v - n * ⌊potR B θ v / n⌋

lemma xr_bounds {n : ℕ} (hn : 0 < n) (B : Mat n) (θ : Fin n → Fin n → ℝ) (v : Fin n) :
    0 ≤ xr B θ v ∧ xr B θ v < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Int.floor_le (potR B θ v / n)
  have h2 := Int.lt_floor_add_one (potR B θ v / n)
  have e : potR B θ v = n * (potR B θ v / n) := by field_simp
  unfold xr
  constructor
  · nlinarith
  · nlinarith

/-- The sorting key `(ℛ(v) mod n, v)` (lexicographic: ties broken by the labels). -/
noncomputable def lpKey (B : Mat n) (θ : Fin n → Fin n → ℝ) (v : Fin n) : Lex (ℝ × Fin n) :=
  toLex (xr B θ v, v)

lemma lpKey_injective (B : Mat n) (θ : Fin n → Fin n → ℝ) : Function.Injective (lpKey B θ) :=
  fun u v h => by
    have := congrArg (fun x => (ofLex x).2) h
    simpa [lpKey] using this

/-- **[FN, Def 3.4]** The cyclic ordering `σ_θ`: the vertices sorted by `ℛ(v) mod n`. -/
noncomputable def lpOrder (B : Mat n) (θ : Fin n → Fin n → ℝ) : Equiv.Perm (Fin n) :=
  ofKey (rankOf (lpKey B θ)) (rankOf_injective (lpKey_injective B θ))

lemma opos_lpOrder_lt_iff (B : Mat n) (θ : Fin n → Fin n → ℝ) (u v : Fin n) :
    opos (lpOrder B θ) u < opos (lpOrder B θ) v ↔ lpKey B θ u < lpKey B θ v := by
  rw [lpOrder, opos_ofKey_lt_iff, rankOf_lt_iff (lpKey_injective B θ)]

lemma opos_lpOrder_lt_iff_xr {B : Mat n} {θ : Fin n → Fin n → ℝ} {u v : Fin n}
    (h : xr B θ u ≠ xr B θ v) :
    opos (lpOrder B θ) u < opos (lpOrder B θ) v ↔ xr B θ u < xr B θ v := by
  rw [opos_lpOrder_lt_iff, lpKey, lpKey, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h' | ⟨h', _⟩)
    · exact h'
    · exact absurd h' h
  · exact Or.inl

/-- On an edge, `θ_{uv}` is the clockwise distance from `ℛ(u)` to `ℛ(v)` on `ℝ / nℤ`. -/
lemma theta_eq_xr {n : ℕ} (hn : 0 < n) {B : Mat n} {θ : Fin n → Fin n → ℝ} {u v : Fin n}
    (h1 : 1 ≤ θ u v) (h2 : θ u v ≤ n - 1) {k : ℤ}
    (hk : potR B θ v - potR B θ u - θ u v = n * k) :
    θ u v = xr B θ v - xr B θ u + (if xr B θ v < xr B θ u then (n : ℝ) else 0) ∧
      xr B θ u ≠ xr B θ v := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hu0, hun⟩ := xr_bounds hn B θ u
  obtain ⟨hv0, hvn⟩ := xr_bounds hn B θ v
  set k' : ℤ := k - ⌊potR B θ v / n⌋ + ⌊potR B θ u / n⌋ with hk'
  have hx : xr B θ v - xr B θ u - θ u v = n * k' := by
    simp only [xr, hk']; push_cast; linear_combination hk
  have hlt : k' < 1 := by
    by_contra h; replace h := not_lt.1 h
    have : (1 : ℝ) ≤ k' := by exact_mod_cast h
    nlinarith
  have hgt : -2 < k' := by
    by_contra h; replace h := not_lt.1 h
    have : (k' : ℝ) ≤ -2 := by exact_mod_cast h
    nlinarith
  rcases (show k' = 0 ∨ k' = -1 by omega) with h | h
  · rw [h] at hx; push_cast at hx
    have : ¬ xr B θ v < xr B θ u := by intro h'; linarith
    refine ⟨by rw [if_neg this]; linarith, fun e => by linarith⟩
  · rw [h] at hx; push_cast at hx
    have : xr B θ v < xr B θ u := by linarith
    refine ⟨by rw [if_pos this]; linarith, fun e => by linarith⟩

/-! ### Winding numbers as descent counts -/

/-- The number of descents of a closed walk in the linear order `o`. -/
def descN (o : Equiv.Perm (Fin n)) {ℓ : ℕ} (w : Fin ℓ → Fin n) : ℕ :=
  (Finset.univ.filter fun j => opos o (w (finRotate ℓ j)) < opos o (w j)).card

lemma opos_ne {o : Equiv.Perm (Fin n)} {u v : Fin n} (h : u ≠ v) : opos o u ≠ opos o v :=
  fun e => h (o.symm.injective (Fin.ext e))

lemma ne_of_B {B : Mat n} (hB : IsSkew B) {u v : Fin n} (h : B u v ≠ 0) : u ≠ v := by
  rintro rfl; exact h (by have := hB u u; omega)

/-- `wind(C, σ) = (number of descents) - ℓ` ([FN, Def 2.10] in descent form). -/
lemma wind_eq_descN {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) {ℓ : ℕ}
    (w : Fin ℓ → Fin n) (hadj : ∀ j, B (w j) (w (finRotate ℓ j)) ≠ 0) :
    wind B o w = (descN o w : ℤ) - lCnt B w := by
  have key : ∀ j, ((if 0 < B (w j) (w (finRotate ℓ j)) ∧
      opos o (w (finRotate ℓ j)) < opos o (w j) then (1 : ℤ) else 0) -
      (if B (w j) (w (finRotate ℓ j)) < 0 ∧ opos o (w j) < opos o (w (finRotate ℓ j))
        then 1 else 0)) =
      (if opos o (w (finRotate ℓ j)) < opos o (w j) then 1 else 0) -
      (if B (w j) (w (finRotate ℓ j)) < 0 then 1 else 0) := by
    intro j
    have hne := opos_ne (o := o) (ne_of_B hB (hadj j))
    have hb := hadj j
    split_ifs <;> omega
  unfold wind
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_sub_distrib]
  simp [Finset.sum_boole, descN, lCnt]

/-- Along a closed walk, `∑ θ` is `n` times the number of descents of `σ_θ`. -/
lemma sum_theta_eq {n : ℕ} (hn : 0 < n) {B : Mat n} {θ : Fin n → Fin n → ℝ}
    (hθ : ∀ u v, B u v ≠ 0 → 1 ≤ θ u v ∧ θ u v ≤ n - 1)
    (hpot : ∀ u v, B u v ≠ 0 → ∃ k : ℤ, potR B θ v - potR B θ u - θ u v = n * k)
    {ℓ : ℕ} (w : Fin ℓ → Fin n) (hadj : ∀ j, B (w j) (w (finRotate ℓ j)) ≠ 0) :
    ∑ j, θ (w j) (w (finRotate ℓ j)) = n * descN (lpOrder B θ) w := by
  have hj : ∀ j, θ (w j) (w (finRotate ℓ j)) =
      xr B θ (w (finRotate ℓ j)) - xr B θ (w j) +
        (if opos (lpOrder B θ) (w (finRotate ℓ j)) < opos (lpOrder B θ) (w j) then (n : ℝ)
          else 0) := by
    intro j
    obtain ⟨k, hk⟩ := hpot _ _ (hadj j)
    obtain ⟨h1, h2⟩ := hθ _ _ (hadj j)
    obtain ⟨he, hne⟩ := theta_eq_xr hn h1 h2 hk
    rw [he]; simp only [opos_lpOrder_lt_iff_xr (Ne.symm hne)]
  rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp (finRotate ℓ) (fun j => xr B θ (w j)), sub_self, zero_add]
  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    descN]
  ring

/-! ### The theorem -/

/-- Every point of `P` yields, via `σ_θ`, a cyclic ordering with the prescribed winding numbers
(for closed walks of positive length whose consecutive vertices are joined, spanning `H_1`). -/
theorem wind_lpOrder {B : Mat n} (hB : IsSkew B) {m : ℕ} {len : Fin m → ℕ}
    {C : ∀ i, Fin (len i) → Fin n} (hpos : ∀ i, 0 < len i)
    (hadj : ∀ i j, B (C i j) (C i (finRotate (len i) j)) ≠ 0) (hS : SpansH1 B len C)
    {w : Fin m → ℤ} {θ : Fin n → Fin n → ℝ} (hθ : θ ∈ lpSet B len C w) (i : Fin m) :
    wind B (lpOrder B θ) (C i) = w i := by
  obtain ⟨hedge, -, hcyc⟩ := hθ
  have hn : 0 < n := Fin.pos (C i ⟨0, hpos i⟩)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hok : EdgeOK B θ := fun u v h => (hedge u v h).2.2
  have hpot := fun u v (h : B u v ≠ 0) => potR_diff hB hok hS hadj
    (fun i => ⟨lCnt B (C i) + w i, by rw [hcyc i]; push_cast; ring⟩) h
  have hsum := sum_theta_eq hn (fun u v h => ⟨(hedge u v h).1, (hedge u v h).2.1⟩) hpot (C i)
    (hadj i)
  rw [hcyc i] at hsum
  have hd : (descN (lpOrder B θ) (C i) : ℝ) = lCnt B (C i) + w i :=
    (mul_left_cancel₀ hn'.ne' hsum).symm
  rw [wind_eq_descN hB _ _ (hadj i)]
  have : (descN (lpOrder B θ) (C i) : ℤ) = lCnt B (C i) + w i := by exact_mod_cast hd
  omega

/-- The clockwise distances `θ(σ, u, v)` of a linear order `o` on the edges ([FN, Def 2.8]), and `0`
off the edges. -/
noncomputable def thetaOf (B : Mat n) (o : Equiv.Perm (Fin n)) (u v : Fin n) : ℝ :=
  if B u v ≠ 0 then
    (opos o v : ℝ) - opos o u + (if opos o v < opos o u then (n : ℝ) else 0)
  else 0

/-- **[FN, Lemma 3.3]** The distances of a cyclic ordering with winding numbers `w_i` form a point of
`P`. -/
theorem thetaOf_mem {B : Mat n} (hB : IsSkew B) {m : ℕ} {len : Fin m → ℕ}
    {C : ∀ i, Fin (len i) → Fin n} (hadj : ∀ i j, B (C i j) (C i (finRotate (len i) j)) ≠ 0)
    {w : Fin m → ℤ} (o : Equiv.Perm (Fin n)) (hw : ∀ i, wind B o (C i) = w i) :
    thetaOf B o ∈ lpSet B len C w := by
  have hlt : ∀ v, (opos o v : ℝ) + 1 ≤ n := fun v => by
    have := (o.symm v).isLt; unfold opos; exact_mod_cast this
  have hθe : ∀ u v, B u v ≠ 0 → thetaOf B o u v =
      (opos o v : ℝ) - opos o u + (if opos o v < opos o u then (n : ℝ) else 0) :=
    fun u v h => if_pos h
  refine ⟨fun u v huv => ?_, fun u v huv => by simp [thetaOf, huv], fun i => ?_⟩
  · have hvu : B v u ≠ 0 := by rw [hB u v]; exact neg_ne_zero.2 huv
    have hne := opos_ne (o := o) (ne_of_B hB huv)
    rw [hθe u v huv, hθe v u hvu]
    have hu := hlt u; have hv := hlt v
    have hu0 : (0 : ℝ) ≤ opos o u := Nat.cast_nonneg _
    have hv0 : (0 : ℝ) ≤ opos o v := Nat.cast_nonneg _
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h]
      have : (opos o u : ℝ) + 1 ≤ opos o v := by exact_mod_cast h
      refine ⟨by linarith, by linarith, by ring⟩
    · rw [if_pos h, if_neg (not_lt.2 h.le)]
      have : (opos o v : ℝ) + 1 ≤ opos o u := by exact_mod_cast h
      refine ⟨by linarith, by linarith, by ring⟩
  · rw [Finset.sum_congr rfl fun j _ => hθe _ _ (hadj i j), Finset.sum_add_distrib,
      Finset.sum_sub_distrib,
      Equiv.sum_comp (finRotate (len i)) (fun j => (opos o (C i j) : ℝ)), sub_self, zero_add]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have h1 := wind_eq_descN hB o (C i) (hadj i)
    rw [hw i] at h1
    have h2 : ((Finset.univ.filter fun j =>
        opos o (C i (finRotate (len i) j)) < opos o (C i j)).card : ℝ) = lCnt B (C i) + w i := by
      have : ((descN o (C i) : ℤ) : ℝ) = ((lCnt B (C i) + w i : ℤ) : ℝ) := by
        congr 1; omega
      push_cast at this; exact this
    rw [h2]; ring

/-- **[FN, Thm 2.16]** Let `Q` be an `n`-vertex quiver and `C_1, …, C_m` cycles of `K_Q` (each with
its direction of traversal) spanning `H_1(K_Q, ℤ)`. For any integers `w_1, …, w_m`, the explicitly
constructed polyhedral set `P = lpSet B len C w` (cut out by at most `4n² + 2m` linear inequalities in
`ℝ^{n×n}`, `lpSet_eq_polyhedron`) satisfies:
* if `P` is nonempty, then any point `θ ∈ P` directly yields a cyclic ordering `σ_θ = lpOrder B θ`
  of `Q` with `wind(C_i, σ_θ) = w_i` for all `i`;
* if `P` is empty, then no such cyclic ordering exists. -/
theorem fn_thm_2_16 {B : Mat n} (hB : IsSkew B) {m : ℕ} {len : Fin m → ℕ}
    {C : ∀ i, Fin (len i) → Fin n} (hC : ∀ i, IsCycle B (C i)) (hS : SpansH1 B len C)
    (w : Fin m → ℤ) :
    (∀ θ ∈ lpSet B len C w, ∀ i, wind B (lpOrder B θ) (C i) = w i) ∧
      (lpSet B len C w = ∅ → ¬ ∃ o : Equiv.Perm (Fin n), ∀ i, wind B o (C i) = w i) := by
  have hadj : ∀ i j, B (C i j) (C i (finRotate (len i) j)) ≠ 0 := fun i => (hC i).adj
  refine ⟨fun θ hθ i => wind_lpOrder hB (fun i => by have := (hC i).three; omega) hadj hS hθ i,
    fun hP ⟨o, ho⟩ => ?_⟩
  have := thetaOf_mem hB hadj o ho
  rw [hP] at this
  exact this

/-! ### `P` is a polyhedron cut out by `O(n² + m)` linear inequalities -/

/-- A linear inequality `∑_{x,y} a_{xy} θ_{xy} ≤ b` on `ℝ^{n×n}` is encoded by the pair `(a, b)`. -/
def evalI (a θ : Fin n → Fin n → ℝ) : ℝ := ∑ x, ∑ y, a x y * θ x y

/-- The coordinate functional `θ ↦ θ_{uv}`. -/
def coordI (u v : Fin n) : Fin n → Fin n → ℝ := fun x y => if x = u ∧ y = v then 1 else 0

lemma evalI_coordI (u v : Fin n) (θ : Fin n → Fin n → ℝ) : evalI (coordI u v) θ = θ u v := by
  unfold evalI coordI
  rw [Finset.sum_eq_single u (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single v (fun y _ hy => by simp [hy]) (by simp)]
  simp

lemma evalI_neg (a θ : Fin n → Fin n → ℝ) : evalI (-a) θ = -evalI a θ := by
  simp [evalI, Finset.sum_neg_distrib]

lemma evalI_add (a b θ : Fin n → Fin n → ℝ) : evalI (a + b) θ = evalI a θ + evalI b θ := by
  simp [evalI, add_mul, Finset.sum_add_distrib]

/-- The coefficient matrix of `θ ↦ ∑_j θ_{u_j u_{j+1}}`. -/
def cycI {ℓ : ℕ} (w : Fin ℓ → Fin n) : Fin n → Fin n → ℝ :=
  fun x y => ∑ j, if w j = x ∧ w (finRotate ℓ j) = y then 1 else 0

lemma evalI_sum {ι : Type*} (s : Finset ι) (a : ι → Fin n → Fin n → ℝ) (θ : Fin n → Fin n → ℝ) :
    evalI (∑ j ∈ s, a j) θ = ∑ j ∈ s, evalI (a j) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalI]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, evalI_add, ih]

lemma evalI_cycI {ℓ : ℕ} (w : Fin ℓ → Fin n) (θ : Fin n → Fin n → ℝ) :
    evalI (cycI w) θ = ∑ j, θ (w j) (w (finRotate ℓ j)) := by
  have : cycI w = ∑ j, coordI (w j) (w (finRotate ℓ j)) := by
    funext x y; simp [cycI, coordI, Finset.sum_apply, eq_comm]
  rw [this, evalI_sum]
  simp [evalI_coordI]

/-- The inequalities attached to an ordered pair `(u, v)`. -/
def pairI (B : Mat n) (u v : Fin n) : List ((Fin n → Fin n → ℝ) × ℝ) :=
  if B u v ≠ 0 then
    [(-coordI u v, -1), (coordI u v, (n : ℝ) - 1), (coordI u v + coordI v u, n),
      (-(coordI u v + coordI v u), -(n : ℝ))]
  else [(coordI u v, 0), (-coordI u v, 0)]

/-- The two inequalities expressing the equation of the cycle `C_i`. -/
def cycleI (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) (t : ℤ) : List ((Fin n → Fin n → ℝ) × ℝ) :=
  [(cycI w, n * ((lCnt B w : ℝ) + t)), (-cycI w, -(n * ((lCnt B w : ℝ) + t)))]

/-- The explicit list of linear inequalities defining `P`. -/
def lpIneqs (B : Mat n) {m : ℕ} (len : Fin m → ℕ) (C : ∀ i, Fin (len i) → Fin n)
    (w : Fin m → ℤ) : List ((Fin n → Fin n → ℝ) × ℝ) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).flatMap fun v => pairI B u v) ++
    (List.finRange m).flatMap fun i => cycleI B (C i) (w i)

lemma length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (h : ∀ a, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; nlinarith [h a]

/-- `P` is cut out by at most `4 n² + 2 m` linear inequalities in `ℝ^{n×n}` (so by `O(n² + m)`
inequalities in a space of dimension `O(n²)`, as in [FN, Thm 2.16]). -/
theorem lpSet_eq_polyhedron (B : Mat n) {m : ℕ} (len : Fin m → ℕ) (C : ∀ i, Fin (len i) → Fin n)
    (w : Fin m → ℤ) :
    (lpIneqs B len C w).length ≤ 4 * n ^ 2 + 2 * m ∧
      lpSet B len C w = {θ | ∀ c ∈ lpIneqs B len C w, evalI c.1 θ ≤ c.2} := by
  constructor
  · unfold lpIneqs
    rw [List.length_append]
    have h1 := length_flatMap_le (List.finRange n)
      (fun u => (List.finRange n).flatMap fun v => pairI B u v) (n * 4) (fun u => by
        have := length_flatMap_le (List.finRange n) (fun v => pairI B u v) 4 (fun v => by
          dsimp only; unfold pairI; split_ifs <;> simp)
        simpa using this)
    have h2 := length_flatMap_le (List.finRange m) (fun i => cycleI B (C i) (w i)) 2
      (fun i => by simp [cycleI])
    simp only [List.length_finRange] at h1 h2
    nlinarith
  · ext θ
    simp only [lpSet, lpIneqs, Set.mem_setOf_eq, List.mem_append, List.mem_flatMap,
      List.mem_finRange, true_and]
    constructor
    · rintro ⟨hE, hN, hC⟩ c hc
      rcases hc with ⟨u, v, hc⟩ | ⟨i, hc⟩
      · unfold pairI at hc
        split_ifs at hc with huv
        · obtain ⟨h1, h2, h3⟩ := hE u v huv
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl <;>
            simp only [evalI_neg, evalI_add, evalI_coordI] <;> linarith
        · have h0 := hN u v (not_not.1 huv)
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
          rcases hc with rfl | rfl <;> simp [evalI_neg, evalI_coordI, h0]
      · simp only [cycleI, List.mem_cons, List.mem_nil_iff, or_false] at hc
        rcases hc with rfl | rfl <;> simp only [evalI_neg, evalI_cycI, hC i] <;> linarith
    · intro h
      refine ⟨fun u v huv => ?_, fun u v huv => ?_, fun i => ?_⟩
      · have hp : ∀ c ∈ pairI B u v, evalI c.1 θ ≤ c.2 := fun c hc => h c (Or.inl ⟨u, v, hc⟩)
        simp only [pairI, if_pos huv, List.mem_cons, List.mem_nil_iff, or_false,
          forall_eq_or_imp, forall_eq, evalI_neg, evalI_add, evalI_coordI] at hp
        obtain ⟨h1, h2, h3, h4⟩ := hp
        exact ⟨by linarith, h2, by linarith⟩
      · have hp : ∀ c ∈ pairI B u v, evalI c.1 θ ≤ c.2 := fun c hc => h c (Or.inl ⟨u, v, hc⟩)
        simp only [pairI, huv, ne_eq, not_true_eq_false, if_false, List.mem_cons,
          List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, evalI_neg, evalI_coordI] at hp
        linarith [hp.1, hp.2]
      · have hp : ∀ c ∈ cycleI B (C i) (w i), evalI c.1 θ ≤ c.2 :=
          fun c hc => h c (Or.inr ⟨i, hc⟩)
        simp only [cycleI, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
          evalI_neg, evalI_cycI] at hp
        linarith [hp.1, hp.2]

end QuiverMutation.COQ3

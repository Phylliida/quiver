import QuiverMutation.TangNP.Rows

/-!
# Tang's reduction from Exact Cover by 3-Sets (Tang §9, "The two matrices")

Tang (hexagon:2611.00163), proof of Theorem `thm:strong-np`: "We reduce from Exact Cover by 3-Sets,
which is NP-complete [Garey–Johnson, SP2]. The instance consists of a set `E` of size `3K` and a list
of `m₀` three-element subsets of `E`. The question is whether `K` members of the list partition `E`."

* `X3C`, `X3C.IsExactCover`, `X3C.HasExactCover`.
* The main-case construction (`K ≥ 1`, every element in some triple): `m = max{m₀, 2K+1, 7}`, the padded
  list `E_i`, `a = 4(K+3)`, `M = a+1`, `G = 2M²`; the matrix `B` on controls `u_i`, `p`, `q` and data
  vertices `r_e`, `r₀` with exactly Tang's displayed entries (`B = spec - specᵀ`); the four-copy
  construction `clone` ("replace `p` with mutually nonadjacent vertices `p₁,…,p₄` and give each of them
  half of each incidence of `p`"); `X0 = clone B`, `Y0 = clone (σ B)` (`σ` exchanges `p` and `q`);
  `X`, `Y`: two directed three-cycles of weight `G` attached at each data vertex (`Tang.attach`).
-/

namespace TangNP

open QuiverMutation Matrix Tang

/-- An instance of **Exact Cover by 3-Sets** (Garey–Johnson SP2): the universe `Fin (3q)` and a list of
three-element subsets. -/
structure X3C where
  q : ℕ
  sets : List (Finset (Fin (3 * q)))
  card_sets : ∀ s ∈ sets, s.card = 3

namespace X3C

variable (I : X3C)

/-- A set `C` of list positions is an exact cover: every element lies in exactly one chosen triple
(equivalently, the chosen triples partition the universe). -/
def IsExactCover (C : Finset (Fin I.sets.length)) : Prop :=
  ∀ e : Fin (3 * I.q), (C.filter fun i => e ∈ I.sets.get i).card = 1

/-- The instance has an exact cover. -/
def HasExactCover : Prop := ∃ C, I.IsExactCover C

/-- Every element lies in some triple (otherwise Tang's reduction outputs a fixed NO pair). -/
def Covered : Prop := ∀ e : Fin (3 * I.q), ∃ s ∈ I.sets, e ∈ s

instance : Decidable I.Covered := by unfold Covered; infer_instance

/-- Tang's number of controls `m = max{m₀, 2K+1, 7}`. -/
def m : ℕ := max I.sets.length (max (2 * I.q + 1) 7)

/-- Tang's `a = 4(K+3)`. -/
def a : ℤ := 4 * ((I.q : ℤ) + 3)

/-- Tang's `M = a + 1`. -/
def M : ℤ := I.a + 1

/-- Tang's `G = 2M²`. -/
def G : ℤ := 2 * I.M ^ 2

/-- `h = a/2`. -/
def h : ℤ := 2 * ((I.q : ℤ) + 3)

/-- The padded list `E₁,…,E_m` (the original list extended by empty sets). -/
def E (i : Fin I.m) : Finset (Fin (3 * I.q)) :=
  if hi : i.val < I.sets.length then I.sets.get ⟨i.val, hi⟩ else ∅

/-- Data vertices: `r₀ = none`, `r_e = some e`. -/
abbrev Data := Option (Fin (3 * I.q))

/-- The vertices of `B`: controls, `p = true`, `q = false`, data. -/
abbrev U0 := (Fin I.m ⊕ Bool) ⊕ I.Data

/-- Tang's displayed entries of `B` (all other entries of `spec` are zero). -/
def spec : I.U0 → I.U0 → ℤ
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inr true) => -I.a
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inr false) => I.a
  | Sum.inl (Sum.inr true), Sum.inl (Sum.inr false) => -(I.a ^ 2 * I.q)
  | Sum.inr (some e), Sum.inl (Sum.inl i) => -(2 * I.M) * (if e ∈ I.E i then 1 else 0)
  | Sum.inr (some _), Sum.inl (Sum.inr false) => 2 * I.a * I.M
  | Sum.inr none, Sum.inl (Sum.inl _) => -(2 * I.M)
  | Sum.inr none, Sum.inl (Sum.inr false) => 2 * I.a * I.q * I.M
  | _, _ => 0

/-- Tang's matrix `B`: the displayed entries, the reverse entries by skew symmetry, zero otherwise. -/
def B : Matrix I.U0 I.U0 ℤ := fun x y => I.spec x y - I.spec y x

end X3C

/-! ### The four-copy construction -/

section Clone

variable {m : ℕ} {D : Type*}

/-- The vertex of `B` underlying a vertex after copying `p`. -/
def cl : Old m D → (Fin m ⊕ Bool) ⊕ D
  | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
  | Sum.inl (Sum.inr none) => Sum.inl (Sum.inr false)
  | Sum.inl (Sum.inr (some _)) => Sum.inl (Sum.inr true)
  | Sum.inr r => Sum.inr r

/-- Is a copy of `p`. -/
def copyB : Old m D → Bool
  | Sum.inl (Sum.inr (some _)) => true
  | _ => false

/-- Tang's four-copy construction: replace `p` with mutually nonadjacent `p₁,…,p₄` and give each of
them half of each incidence of `p`. -/
def clone (C : Matrix ((Fin m ⊕ Bool) ⊕ D) ((Fin m ⊕ Bool) ⊕ D) ℤ) : Matrix (Old m D) (Old m D) ℤ :=
  fun x y => if copyB x && copyB y then 0
    else if copyB x || copyB y then C (cl x) (cl y) / 2 else C (cl x) (cl y)

variable [DecidableEq D] in
/-- The exchange of `p` and `q`. -/
def swapPQ : Equiv.Perm ((Fin m ⊕ Bool) ⊕ D) :=
  Equiv.swap (Sum.inl (Sum.inr true)) (Sum.inl (Sum.inr false))

end Clone

namespace X3C

variable (I : X3C)

/-- Tang's `X₀`: the four-copy construction applied to `B`. -/
def X0 : Matrix (Old I.m I.Data) (Old I.m I.Data) ℤ := clone I.B

/-- Tang's `Y₀`: the four-copy construction applied after exchanging `p` and `q` in `B`. -/
def Y0 : Matrix (Old I.m I.Data) (Old I.m I.Data) ℤ := clone (grelabel swapPQ I.B)

/-- Tang's source `X`: two directed three-cycles of weight `G` attached at each data vertex. -/
def X : Matrix (Old I.m I.Data ⊕ Tri I.Data) (Old I.m I.Data ⊕ Tri I.Data) ℤ := attach I.X0 (fun _ => I.G)

/-- Tang's target `Y`. -/
def Y : Matrix (Old I.m I.Data ⊕ Tri I.Data) (Old I.m I.Data ⊕ Tri I.Data) ℤ := attach I.Y0 (fun _ => I.G)

/-! ### Row data of the two bases -/

/-- Row data of `X₀`: `U_i = 2M·1_{e∈E_i}`, `c = 0`, `d = 2aM` (row `r_e`); `U = 2M`, `c = 0`,
`d = 2aKM` (row `r₀`). -/
def ρB : I.Data → RD I.m
  | some e => ⟨fun i => 2 * I.M * (if e ∈ I.E i then 1 else 0), 0, 2 * I.a * I.M⟩
  | none => ⟨fun _ => 2 * I.M, 0, 2 * I.a * I.q * I.M⟩

/-- Row data of `-Y₀` (the second base read as a negated first base). -/
def ρY : I.Data → RD I.m
  | some e => ⟨fun i => -(2 * I.M * (if e ∈ I.E i then 1 else 0)), -(I.a * I.M), 0⟩
  | none => ⟨fun _ => -(2 * I.M), -(I.a * I.q * I.M), 0⟩

lemma a_eq : I.a = 2 * I.h := by unfold a h; ring

lemma M_eq : I.M = 2 * I.h + 1 := by unfold M; rw [a_eq]

lemma h_ge : 6 ≤ I.h := by unfold h; have := I.q.cast_nonneg (α := ℤ); linarith

lemma two_mul_div_two (x : ℤ) : 2 * x / 2 = x := by omega

lemma neg_two_mul_div_two (x : ℤ) : -(2 * x) / 2 = -x := by omega

lemma sq_mul_div_two (x y : ℤ) : (2 * x) ^ 2 * y / 2 = 2 * x ^ 2 * y := by
  rw [show (2 * x) ^ 2 * y = 2 * (2 * x ^ 2 * y) by ring]; exact two_mul_div_two _

lemma neg_sq_mul_div_two (x y : ℤ) : -((2 * x) ^ 2 * y) / 2 = -(2 * x ^ 2 * y) := by
  rw [show -((2 * x) ^ 2 * y) = 2 * (-(2 * x ^ 2 * y)) by ring]; exact two_mul_div_two _

/-- **`X₀` is the base of the first control cube** with row data `ρB`. -/
theorem X0_eq : I.X0 = MA I.h I.q ∅ I.ρB 0 := by
  have ha := I.a_eq
  ext x y
  rcases x with (i | _ | j) | (_ | e) <;> rcases y with (k | _ | l) | (_ | f) <;>
    simp [X0, clone, cl, copyB, B, spec, MA, PA, ooA, oe, sg, rowA, zA, cS, QS, ρB, ha,
      two_mul_div_two, neg_two_mul_div_two, sq_mul_div_two, neg_sq_mul_div_two] <;>
    split_ifs <;> ring

/-- **`Y₀` is the base of the second control cube**, the negated first base with row data `ρY`. -/
theorem Y0_eq : I.Y0 = -MA I.h I.q ∅ I.ρY 0 := by
  have ha := I.a_eq
  ext x y
  rcases x with (i | _ | j) | (_ | e) <;> rcases y with (k | _ | l) | (_ | f) <;>
    simp [Y0, clone, cl, copyB, grelabel, swapPQ, Equiv.swap_apply_of_ne_of_ne, B, spec, MA, PA, ooA,
      oe, sg, rowA, zA, cS, QS, ρY, ha, two_mul_div_two, neg_two_mul_div_two, sq_mul_div_two,
      neg_sq_mul_div_two] <;>
    (try split_ifs) <;> (try ring_nf) <;> omega

end X3C

end TangNP

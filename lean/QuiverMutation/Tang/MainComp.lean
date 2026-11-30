import QuiverMutation.Tang.GMat
import QuiverMutation.Tang.RowOrbit

/-!
# The main component and its frozen rows (Track Q, milestone Q2, part 1)

Tang, *Undecidability of quiver mutation equivalence* (arXiv 2611.00158v2), §5 (data) and the gadget
data of §6. See `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.3.

* Index types `Kp K = K × Bool` (Tang's `s0, s1`), `Fr K R = K ⊕ R` (markers, data rows),
  `Gad K R = (Fr × Fr) × Fin 4` (one gadget per ordered frozen pair), `Act = Kp ⊕ Gad`, `I6 = Act ⊕ Fr`.
* `M6 E d`: principal block `B0 E` on `Kp`, gadget blocks `gadP`, marker rows `mkRow`, data rows
  `4 d`, gadget frozen rows `gadQf`, `gadQg` (attached iff the pair is not diagonal); skew (`M6_skew`)
  and all-even (`M6_even`).
* `Shape E B σ d`: the invariant of Prop 5.1 (main component = `B0 ∘ σ`, markers = `mkRow ∘ σ`,
  data rows = `4 d ∘ fst ∘ σ`, no main–gadget edges), and `Reach5 E X Y`.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### Index types -/

/-- Main-component vertices: Tang's `s0, s1` are `(s, false), (s, true)`. -/
abbrev Kp (K : Type*) := K × Bool
/-- Frozen indices: markers `inl s` and data rows `inr c`. -/
abbrev Fr (K R : Type*) := K ⊕ R
/-- Gadget vertices: one 4-vertex gadget per ordered pair of frozen indices. -/
abbrev Gad (K R : Type*) := (Fr K R × Fr K R) × Fin 4
/-- Active indices. -/
abbrev Act (K R : Type*) := Kp K ⊕ Gad K R
/-- All indices of the §5–§6 matrix. -/
abbrev I6 (K R : Type*) := Act K R ⊕ Fr K R

variable {K R : Type*}

/-- Instance search for these nested sums exceeds the default `synthInstance.maxSize`, so the
instance is given directly. -/
instance instDecidableEqI6 [DecidableEq K] [DecidableEq R] : DecidableEq (I6 K R) :=
  instDecidableEqSum

/-- A main-component vertex. -/
abbrev kp (a : Kp K) : I6 K R := Sum.inl (Sum.inl a)
/-- A gadget vertex. -/
abbrev gd (g : Gad K R) : I6 K R := Sum.inl (Sum.inr g)
/-- A marker (frozen). -/
abbrev mk (s : K) : I6 K R := Sum.inr (Sum.inl s)
/-- A data row (frozen). -/
abbrev dr (c : R) : I6 K R := Sum.inr (Sum.inr c)

/-! ### The data -/

/-- The principal block `B_{sε,tη} = (−1)^{ε+η} E_st`. -/
def B0 (E : Matrix K K ℤ) : Matrix (Kp K) (Kp K) ℤ := fun a b => sgn a.2 * sgn b.2 * E a.1 b.1

/-- The marker row `4 (e_{s0} − e_{s1})`. -/
def mkRow [DecidableEq K] (s : K) (a : Kp K) : ℤ := if a.1 = s then 4 * sgn a.2 else 0

/-- Tang's gadget block `P`. -/
def gadP : Matrix (Fin 4) (Fin 4) ℤ := !![0, 2, 0, -2; -2, 0, 2, 0; 0, -2, 0, 2; 2, 0, -2, 0]

/-- The gadget's frozen row at the first index of the pair. -/
def gadQf : Fin 4 → ℤ := ![2, -2, 2, -2]

/-- The gadget's frozen row at the second index of the pair. -/
def gadQg : Fin 4 → ℤ := ![0, 2, -2, 0]

/-- Frozen row `h` on gadget vertex `g`; the gadget `(f, f')` is attached iff `f ≠ f'`. -/
def gadRow [DecidableEq K] [DecidableEq R] (h : Fr K R) (g : Gad K R) : ℤ :=
  if g.1.1 ≠ g.1.2 then (if h = g.1.1 then gadQf g.2 else if h = g.1.2 then gadQg g.2 else 0) else 0

/-- The active block: `B0` on the main component, `gadP` on each gadget, `0` across. -/
def actBlock [DecidableEq K] [DecidableEq R] (E : Matrix K K ℤ) : Matrix (Act K R) (Act K R) ℤ :=
  fun x y => match x, y with
  | Sum.inl a, Sum.inl b => B0 E a b
  | Sum.inr g, Sum.inr g' => if g.1 = g'.1 then gadP g.2 g'.2 else 0
  | _, _ => 0

/-- Frozen rows on active columns: markers, data rows `4 d`, gadget rows. -/
def frRow [DecidableEq K] [DecidableEq R] (d : R → K → ℤ) : Fr K R → Act K R → ℤ :=
  fun h y => match h, y with
  | Sum.inl s, Sum.inl a => mkRow s a
  | Sum.inr c, Sum.inl a => 4 * d c a.1
  | h, Sum.inr g => gadRow h g

/-- The §5–§6 matrix with data rows `d` (source `M6 E X`, target `M6 E Y`). -/
def M6 [DecidableEq K] [DecidableEq R] (E : Matrix K K ℤ) (d : R → K → ℤ) :
    Matrix (I6 K R) (I6 K R) ℤ :=
  fun x y => match x, y with
  | Sum.inl x, Sum.inl y => actBlock E x y
  | Sum.inr h, Sum.inl y => frRow d h y
  | Sum.inl x, Sum.inr h => -frRow d h x
  | Sum.inr _, Sum.inr _ => 0

section Blocks

variable [DecidableEq K] [DecidableEq R] (E : Matrix K K ℤ) (d : R → K → ℤ)

@[simp] lemma M6_kp_kp (a b : Kp K) :
    M6 E d (Sum.inl (Sum.inl a) : I6 K R) (Sum.inl (Sum.inl b)) = B0 E a b := rfl
@[simp] lemma M6_kp_gd (a : Kp K) (g : Gad K R) :
    M6 E d (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inr g)) = 0 := rfl
@[simp] lemma M6_gd_kp (a : Kp K) (g : Gad K R) :
    M6 E d (Sum.inl (Sum.inr g)) (Sum.inl (Sum.inl a)) = 0 := rfl
@[simp] lemma M6_gd_gd (g g' : Gad K R) :
    M6 E d (Sum.inl (Sum.inr g)) (Sum.inl (Sum.inr g')) = if g.1 = g'.1 then gadP g.2 g'.2 else 0 :=
  rfl
@[simp] lemma M6_mk_kp (s : K) (a : Kp K) :
    M6 E d (Sum.inr (Sum.inl s) : I6 K R) (Sum.inl (Sum.inl a)) = mkRow s a := rfl
@[simp] lemma M6_kp_mk (s : K) (a : Kp K) :
    M6 E d (Sum.inl (Sum.inl a) : I6 K R) (Sum.inr (Sum.inl s)) = -mkRow s a := rfl
@[simp] lemma M6_dr_kp (c : R) (a : Kp K) :
    M6 E d (Sum.inr (Sum.inr c) : I6 K R) (Sum.inl (Sum.inl a)) = 4 * d c a.1 := rfl
@[simp] lemma M6_kp_dr (c : R) (a : Kp K) :
    M6 E d (Sum.inl (Sum.inl a) : I6 K R) (Sum.inr (Sum.inr c)) = -(4 * d c a.1) := rfl
@[simp] lemma M6_fr_gd (h : Fr K R) (g : Gad K R) :
    M6 E d (Sum.inr h) (Sum.inl (Sum.inr g)) = gadRow h g := by
  cases h <;> rfl
@[simp] lemma M6_gd_fr (h : Fr K R) (g : Gad K R) :
    M6 E d (Sum.inl (Sum.inr g)) (Sum.inr h) = -gadRow h g := by
  cases h <;> rfl
@[simp] lemma M6_fr_fr (h h' : Fr K R) : M6 E d (Sum.inr h) (Sum.inr h') = 0 := rfl

end Blocks

/-! ### Skewness and evenness -/

lemma B0_skew {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t) (a b : Kp K) :
    B0 E b a = -B0 E a b := by
  simp only [B0, hE a.1 b.1]; ring

lemma gadP_skew (i j : Fin 4) : gadP j i = -gadP i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem M6_skew [DecidableEq K] [DecidableEq R] {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t)
    (d : R → K → ℤ) : GIsSkew (M6 E d) := by
  intro x y
  rcases x with (a | g) | h <;> rcases y with (b | g') | h'
  · exact B0_skew hE a b
  · simp
  · cases h' <;> simp
  · simp
  · simp only [M6_gd_gd]
    by_cases hg : g.1 = g'.1
    · rw [if_pos hg, if_pos hg.symm, gadP_skew]
    · rw [if_neg hg, if_neg (Ne.symm hg), neg_zero]
  · simp
  · cases h <;> simp
  · simp
  · simp

lemma even_gadP (i j : Fin 4) : Even (gadP i j) := by
  fin_cases i <;> fin_cases j <;> decide

lemma even_gadRow [DecidableEq K] [DecidableEq R] (h : Fr K R) (g : Gad K R) : Even (gadRow h g) := by
  unfold gadRow
  have hf : ∀ i, Even (gadQf i) := by intro i; fin_cases i <;> decide
  have hg : ∀ i, Even (gadQg i) := by intro i; fin_cases i <;> decide
  split_ifs
  · exact hf _
  · exact hg _
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩

lemma even_mkRow [DecidableEq K] (s : K) (a : Kp K) : Even (mkRow s a) := by
  unfold mkRow
  split_ifs
  · exact ⟨2 * sgn a.2, by ring⟩
  · exact ⟨0, by simp⟩

theorem M6_even [DecidableEq K] [DecidableEq R] {E : Matrix K K ℤ} (hE : ∀ s t, Even (E s t))
    (d : R → K → ℤ) (x y : I6 K R) : Even (M6 E d x y) := by
  have h4 : ∀ z : ℤ, Even (4 * z) := fun z => ⟨2 * z, by ring⟩
  rcases x with (a | g) | h <;> rcases y with (b | g') | h'
  · exact (hE a.1 b.1).mul_left _
  · simp
  · cases h' with
    | inl s => simpa using (even_mkRow s a).neg
    | inr c => simpa using (h4 (d c a.1)).neg
  · simp
  · simp only [M6_gd_gd]; split_ifs
    · exact even_gadP _ _
    · exact ⟨0, by simp⟩
  · simpa using (even_gadRow h' g).neg
  · cases h with
    | inl s => simpa using even_mkRow s b
    | inr c => simpa using h4 (d c b.1)
  · simpa using even_gadRow h g'
  · simp

/-! ### The Shape invariant and the reachability relation of §5 -/

/-- Tang's "same pair structure and named marker supports" (blueprint §2.3): the main component looks
like `B0` relabelled by `σ`, the markers like `mkRow s ∘ σ`, the data rows like `4 d ∘ fst ∘ σ`, and the
main component has no edges to gadgets. -/
structure Shape [DecidableEq K] (E : Matrix K K ℤ) (B : Matrix (I6 K R) (I6 K R) ℤ)
    (σ : Equiv.Perm (Kp K)) (d : R → K → ℤ) : Prop where
  kk : ∀ a b, B (kp a) (kp b) = B0 E (σ a) (σ b)
  mark : ∀ s a, B (mk s) (kp a) = mkRow s (σ a)
  data : ∀ c a, B (dr c) (kp a) = 4 * d c (σ a).1
  gad : ∀ a g, B (kp a) (gd g) = 0 ∧ B (gd g) (kp a) = 0

/-- Shape-reachability by words in the main component (Tang §5). -/
def Reach5 [DecidableEq K] [DecidableEq R] (E : Matrix K K ℤ) (X Y : R → K → ℤ) : Prop :=
  ∃ (ks : List (Kp K)) (σ : Equiv.Perm (Kp K)),
    Shape E (gmutateSeq (ks.map (kp (R := R))) (M6 E X)) σ Y

theorem shape_M6 [DecidableEq K] [DecidableEq R] (E : Matrix K K ℤ) (d : R → K → ℤ) :
    Shape E (M6 E d) 1 d where
  kk _ _ := rfl
  mark _ _ := rfl
  data _ _ := rfl
  gad _ _ := ⟨rfl, rfl⟩

end Tang

import QuiverMutation.FPSTData.Dynkin
import QuiverMutation.CKFin.Flip

/-!
# The quivers of the `D_n` divides are mutation-acyclic (all `n`)

FPST (arXiv:1711.10598) Prop. 18.7 (after Callahan and Chislenko): every divide of a real morsification of a
`D_n` singularity is a transversal overlay of an `A_{n-3}` divide (a chain of crossings of two strands) with one
line. Computing the A'Campo–Gusein-Zade diagram (FPST Defs 3.1, 4.2; `fpst/DECIDABILITY-NOTE.md`, Lemma D)
gives two shapes:

* the line crosses the two free tails at an open end: a bipartite orientation of the `D_n` tree;
* the line crosses a region (a bigon or a cap) of the chain: the quiver `dq m c` below (`n = m + 2`,
  `0 ≤ c ≤ m - 2`): vertices `p = 0`, `q = 1`, `P u = u + 2` (`u < m`); a path `P 0 - ⋯ - P (m-1)` oriented
  `P u → P (u+1)` iff `u = c` or `u ≡ c + 1 (mod 2)`; and `p, q → P c → P (c+1) → p, q`.

**Theorem** (`mutateSeq_dq`, `dq_mutationAcyclic`): mutating `dq m c` at `P c, P (c-1), …, P 0` gives the
acyclic quiver `slide m c 0`. The intermediate quivers are given in closed form by `slide m c τ` (after the
mutations at `P c, …, P τ`): a fork `P c → p, q`, the unvisited arm `P 0 - ⋯ - P (τ-1)`, a triangle on
`P (τ-1), P τ, P (τ+1)`, and the visited vertices arranged in two chains of skip-two edges. Each step is an exact
matrix identity (`mutate_dq`, `mutate_slide`), proved entrywise: away from the mutated vertex and its neighbours
the closed forms agree (`sl_far`), the row of the mutated vertex is negated (`sl_row`), and the entries among
its three neighbours are checked directly (`sl_near`).
-/

namespace QuiverMutation.FPSTData

open Matrix

/-! ### Closed forms, on natural-number labels -/

/-- Generic orientation sign of the consecutive edge `(P u, P (u+1))`: `+1` iff `u ≡ c + 1 (mod 2)`. -/
def gs (c u : ℕ) : ℤ := if (u + c + 1) % 2 = 0 then 1 else -1

/-- Chain orientation sign of the skip edge `(P u, P (u+2))`: `+1` iff `u ≡ c (mod 2)`. -/
def ks (c u : ℕ) : ℤ := if (u + c) % 2 = 0 then 1 else -1

/-- The consecutive edge `(P u, P (u+1))` in `slide m c τ`. -/
def consV (m c τ u : ℕ) : ℤ :=
  if u + 2 ≤ τ then gs c u else if u + 1 = τ then -gs c u else if u = τ then gs c u
  else if c + 1 ≤ u ∧ u + 2 ≤ m then gs c u else 0

/-- The skip edge `(P u, P (u+2))` in `slide m c τ`. -/
def skipV (c τ u : ℕ) : ℤ := if u + 1 = τ then -ks c u else if τ ≤ u ∧ u + 1 ≤ c then ks c u else 0

/-- Entries of `slide m c τ`. -/
def sl (m c τ x y : ℕ) : ℤ :=
  if x ≤ 1 then (if y = c + 2 then -1 else 0)
  else if y ≤ 1 then (if x = c + 2 then 1 else 0)
  else if y = x + 1 then consV m c τ (x - 2)
  else if x = y + 1 then -consV m c τ (y - 2)
  else if y = x + 2 then skipV c τ (x - 2)
  else if x = y + 2 then -skipV c τ (y - 2)
  else 0

/-- The consecutive edge `(P u, P (u+1))` in `dq m c`. -/
def dV (m c u : ℕ) : ℤ := if u + 2 ≤ m then (if u = c then 1 else gs c u) else 0

/-- Entries of `dq m c`. -/
def dl (m c x y : ℕ) : ℤ :=
  if x ≤ 1 then (if y = c + 2 then 1 else if y = c + 3 then -1 else 0)
  else if y ≤ 1 then (if x = c + 2 then -1 else if x = c + 3 then 1 else 0)
  else if y = x + 1 then dV m c (x - 2)
  else if x = y + 1 then -dV m c (y - 2)
  else 0

/-- The quiver of a `D_n` divide whose line cuts a region (`n = m + 2`, `0 ≤ c ≤ m - 2`). -/
def dq (m c : ℕ) : Mat (m + 2) := fun i j => dl m c i j

/-- The quiver obtained from `dq m c` by mutating at `P c, P (c-1), …, P τ`. -/
def slide (m c τ : ℕ) : Mat (m + 2) := fun i j => sl m c τ i j

lemma pos_ite (x : ℤ) : pos x = if 0 < x then x else 0 := by
  unfold pos; split_ifs <;> omega

lemma gs_cases (c u : ℕ) : gs c u = 1 ∨ gs c u = -1 := by unfold gs; split_ifs <;> simp
lemma ks_cases (c u : ℕ) : ks c u = 1 ∨ ks c u = -1 := by unfold ks; split_ifs <;> simp

/-! ### Entry lemmas for one sliding step (mutation at `P (τ-1)`, label `τ + 1`) -/

set_option maxHeartbeats 4000000 in
lemma sl_far (m c τ x y : ℕ) (h1 : 1 ≤ τ) (hτ : τ ≤ c) (hcm : c + 2 ≤ m) (hxk : x ≠ τ + 1)
    (hyk : y ≠ τ + 1) (hx : (x ≠ τ ∨ τ = 1) ∧ x ≠ τ + 2 ∧ x ≠ τ + 3) : sl m c (τ - 1) x y = sl m c τ x y := by
  unfold sl consV skipV
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma sl_row (m c τ y : ℕ) (h1 : 1 ≤ τ) (hτ : τ ≤ c) (hcm : c + 2 ≤ m) :
    sl m c (τ - 1) (τ + 1) y = -sl m c τ (τ + 1) y := by
  unfold sl consV skipV
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma sl_skew (m c τ x y : ℕ) : sl m c τ x y = -sl m c τ y x := by
  unfold sl consV skipV
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma sl_nbr (m c τ x : ℕ) (h1 : 1 ≤ τ) (hτ : τ ≤ c) (hcm : c + 2 ≤ m)
    (hx : (x ≠ τ ∨ τ = 1) ∧ x ≠ τ + 2 ∧ x ≠ τ + 3) : sl m c τ x (τ + 1) = 0 := by
  unfold sl consV skipV
  split_ifs <;> omega

/-! Values of the entries among the mutated vertex `k = τ + 1` and its neighbours `τ, τ + 2, τ + 3`. -/

section values
variable (m c τ : ℕ) (h1 : 1 ≤ τ) (hτ : τ ≤ c) (hcm : c + 2 ≤ m)
include h1 hτ hcm

lemma sl_v1 (h2 : 2 ≤ τ) : sl m c τ τ (τ + 1) = gs c (τ - 2) := by
  unfold sl consV skipV
  simp only [show τ + 1 - 2 = τ - 1 by omega, show τ + 2 - 2 = τ by omega, show τ + 3 - 2 = τ + 1 by omega]
  split_ifs <;> first | omega | rfl
lemma sl_v2 : sl m c τ (τ + 1) (τ + 2) = -gs c (τ - 1) := by
  unfold sl consV skipV
  simp only [show τ + 1 - 2 = τ - 1 by omega, show τ + 2 - 2 = τ by omega, show τ + 3 - 2 = τ + 1 by omega]
  split_ifs <;> first | omega | rfl
lemma sl_v3 : sl m c τ (τ + 1) (τ + 3) = -ks c (τ - 1) := by
  unfold sl consV skipV
  simp only [show τ + 1 - 2 = τ - 1 by omega, show τ + 2 - 2 = τ by omega, show τ + 3 - 2 = τ + 1 by omega]
  split_ifs <;> first | omega | rfl
lemma sl_v4 (h2 : 2 ≤ τ) : sl m c τ τ (τ + 2) = 0 := by
  unfold sl consV skipV
  simp only [show τ + 1 - 2 = τ - 1 by omega, show τ + 2 - 2 = τ by omega, show τ + 3 - 2 = τ + 1 by omega]
  split_ifs <;> first | omega | rfl
lemma sl_v5 (h2 : 2 ≤ τ) : sl m c τ τ (τ + 3) = 0 := by
  unfold sl consV skipV
  simp only [show τ + 1 - 2 = τ - 1 by omega, show τ + 2 - 2 = τ by omega, show τ + 3 - 2 = τ + 1 by omega]
  split_ifs <;> first | omega | rfl
lemma sl_v6 : sl m c τ (τ + 2) (τ + 3) = gs c τ := by
  unfold sl consV skipV
  simp only [show τ + 1 - 2 = τ - 1 by omega, show τ + 2 - 2 = τ by omega, show τ + 3 - 2 = τ + 1 by omega]
  split_ifs <;> first | omega | rfl
lemma sl_w4 (h2 : 2 ≤ τ) : sl m c (τ - 1) τ (τ + 2) = -ks c (τ - 2) := by
  unfold sl consV skipV
  simp only [show τ + 1 - 2 = τ - 1 by omega, show τ + 2 - 2 = τ by omega, show τ + 3 - 2 = τ + 1 by omega]
  split_ifs <;> first | omega | rfl
lemma sl_w5 (h2 : 2 ≤ τ) : sl m c (τ - 1) τ (τ + 3) = 0 := by
  unfold sl consV skipV
  simp only [show τ + 1 - 2 = τ - 1 by omega, show τ + 2 - 2 = τ by omega, show τ + 3 - 2 = τ + 1 by omega]
  split_ifs <;> first | omega | rfl
lemma sl_w6 : sl m c (τ - 1) (τ + 2) (τ + 3) = 0 := by
  unfold sl consV skipV
  simp only [show τ + 1 - 2 = τ - 1 by omega, show τ + 2 - 2 = τ by omega, show τ + 3 - 2 = τ + 1 by omega]
  split_ifs <;> first | omega | rfl

end values

lemma sl_diag (m c τ x : ℕ) : sl m c τ x x = 0 := by
  have := sl_skew m c τ x x; omega

lemma gs_rel1 (c τ : ℕ) (h1 : 1 ≤ τ) : gs c (τ - 1) = -gs c τ ∧ ks c (τ - 1) = gs c τ := by
  unfold gs ks; constructor <;> split_ifs <;> omega

lemma gs_rel2 (c τ : ℕ) (h2 : 2 ≤ τ) : gs c (τ - 2) = gs c τ ∧ ks c (τ - 2) = -gs c τ := by
  unfold gs ks; constructor <;> split_ifs <;> omega

lemma sl_near (m c τ x y : ℕ) (h1 : 1 ≤ τ) (hτ : τ ≤ c) (hcm : c + 2 ≤ m)
    (hx : (x = τ ∧ 2 ≤ τ) ∨ x = τ + 2 ∨ x = τ + 3) (hy : (y = τ ∧ 2 ≤ τ) ∨ y = τ + 2 ∨ y = τ + 3) :
    sl m c (τ - 1) x y = sl m c τ x y + pos (sl m c τ x (τ + 1)) * pos (sl m c τ (τ + 1) y) -
      pos (-sl m c τ x (τ + 1)) * pos (-sl m c τ (τ + 1) y) := by
  have v2 := sl_v2 m c τ h1 hτ hcm
  have v3 := sl_v3 m c τ h1 hτ hcm
  have v6 := sl_v6 m c τ h1 hτ hcm
  have w6 := sl_w6 m c τ h1 hτ hcm
  have r1 : sl m c τ (τ + 2) (τ + 1) = gs c (τ - 1) := by rw [sl_skew, v2]; ring
  have r2 : sl m c τ (τ + 3) (τ + 1) = ks c (τ - 1) := by rw [sl_skew, v3]; ring
  have o3 : sl m c τ (τ + 3) (τ + 2) = -gs c τ := by rw [sl_skew, v6]
  have n3 : sl m c (τ - 1) (τ + 3) (τ + 2) = 0 := by rw [sl_skew, w6]; ring
  obtain ⟨e1, e2⟩ := gs_rel1 c τ h1
  by_cases h2 : 2 ≤ τ
  · have v1 := sl_v1 m c τ h1 hτ hcm h2
    have v4 := sl_v4 m c τ h1 hτ hcm h2
    have v5 := sl_v5 m c τ h1 hτ hcm h2
    have w4 := sl_w4 m c τ h1 hτ hcm h2
    have w5 := sl_w5 m c τ h1 hτ hcm h2
    have r3 : sl m c τ (τ + 1) τ = -gs c (τ - 2) := by rw [sl_skew, v1]
    have o1 : sl m c τ (τ + 2) τ = 0 := by rw [sl_skew, v4]; ring
    have o2 : sl m c τ (τ + 3) τ = 0 := by rw [sl_skew, v5]; ring
    have n1 : sl m c (τ - 1) (τ + 2) τ = ks c (τ - 2) := by rw [sl_skew, w4]; ring
    have n2 : sl m c (τ - 1) (τ + 3) τ = 0 := by rw [sl_skew, w5]; ring
    obtain ⟨e3, e4⟩ := gs_rel2 c τ h2
    have hx' : x = τ ∨ x = τ + 2 ∨ x = τ + 3 := by omega
    have hy' : y = τ ∨ y = τ + 2 ∨ y = τ + 3 := by omega
    rcases gs_cases c τ with g | g <;>
    rcases hx' with hx | hx | hx <;> rcases hy' with hy | hy | hy <;> rw [hx, hy] <;>
    simp only [sl_diag, v1, v2, v3, v4, v5, v6, w4, w5, w6, r1, r2, r3, o1, o2, o3, n1, n2, n3, e1, e2, e3,
      e4, g, pos_ite] <;> norm_num
  · have hx' : x = τ + 2 ∨ x = τ + 3 := by omega
    have hy' : y = τ + 2 ∨ y = τ + 3 := by omega
    rcases gs_cases c τ with g | g <;>
    rcases hx' with hx | hx <;> rcases hy' with hy | hy <;> rw [hx, hy] <;>
    simp only [sl_diag, v2, v3, v6, w6, r1, r2, o3, n3, e1, e2, g, pos_ite] <;> norm_num

/-- **One sliding step** is an exact matrix identity. -/
theorem mutate_slide (m c τ : ℕ) (h1 : 1 ≤ τ) (hτ : τ ≤ c) (hcm : c + 2 ≤ m) :
    mutate ⟨τ + 1, by omega⟩ (slide m c τ) = slide m c (τ - 1) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [mutate, slide, Fin.ext_iff]
  by_cases hik : i = τ + 1
  · subst hik; rw [if_pos (Or.inl rfl), sl_row m c τ j h1 hτ hcm]
  by_cases hjk : j = τ + 1
  · subst hjk
    rw [if_pos (Or.inr rfl), sl_skew m c (τ - 1), sl_row m c τ i h1 hτ hcm, sl_skew m c τ (τ + 1) i]
    ring
  rw [if_neg (by omega)]
  by_cases hiN : (i = τ ∧ 2 ≤ τ) ∨ i = τ + 2 ∨ i = τ + 3
  · by_cases hjN : (j = τ ∧ 2 ≤ τ) ∨ j = τ + 2 ∨ j = τ + 3
    · exact (sl_near m c τ i j h1 hτ hcm hiN hjN).symm
    · have h0 : sl m c τ (τ + 1) j = 0 := by
        rw [sl_skew, sl_nbr m c τ j h1 hτ hcm (by omega)]; simp
      rw [h0, sl_skew m c (τ - 1) i j, sl_skew m c τ i j,
        sl_far m c τ j i h1 hτ hcm hjk hik (by omega)]
      simp [pos]
  · have h0 : sl m c τ i (τ + 1) = 0 := sl_nbr m c τ i h1 hτ hcm (by omega)
    rw [h0, sl_far m c τ i j h1 hτ hcm hik hjk (by omega)]
    simp [pos]

/-! ### The first step: mutation of `dq m c` at `P c` (label `c + 2`) -/

set_option maxHeartbeats 4000000 in
lemma dl_skew (m c x y : ℕ) : dl m c x y = -dl m c y x := by
  unfold dl dV; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma dl_row (m c y : ℕ) (hcm : c + 2 ≤ m) : sl m c c (c + 2) y = -dl m c (c + 2) y := by
  unfold sl dl consV skipV dV
  split_ifs <;> first | omega | (simp only [gs, ks]; split_ifs <;> omega)

set_option maxHeartbeats 4000000 in
lemma dl_nbr (m c x : ℕ) (hcm : c + 2 ≤ m) (hx : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ c + 1 ∧ x ≠ c + 3) :
    dl m c x (c + 2) = 0 := by
  unfold dl dV; split_ifs <;> omega

set_option maxHeartbeats 4000000 in
lemma dl_far (m c x y : ℕ) (hcm : c + 2 ≤ m) (hxk : x ≠ c + 2) (hyk : y ≠ c + 2)
    (hx : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ c + 1 ∧ x ≠ c + 3) : sl m c c x y = dl m c x y := by
  unfold sl dl consV skipV dV
  split_ifs <;> first | omega | rfl

section dvalues
variable (m c : ℕ) (hcm : c + 2 ≤ m)
include hcm

lemma dl_k0 : dl m c 0 (c + 2) = 1 := by unfold dl; split_ifs <;> omega
lemma dl_k1 : dl m c 1 (c + 2) = 1 := by unfold dl; split_ifs <;> omega
lemma dl_kL : dl m c (c + 1) (c + 2) = 1 := by
  unfold dl dV gs; split_ifs <;> omega
lemma dl_kR : dl m c (c + 2) (c + 3) = 1 := by unfold dl dV; split_ifs <;> omega

end dvalues

set_option maxHeartbeats 4000000 in
lemma dl_near (m c x y : ℕ) (hcm : c + 2 ≤ m)
    (hx : x = 0 ∨ x = 1 ∨ x = c + 1 ∨ x = c + 3) (hy : y = 0 ∨ y = 1 ∨ y = c + 1 ∨ y = c + 3) :
    sl m c c x y = dl m c x y + pos (dl m c x (c + 2)) * pos (dl m c (c + 2) y) -
      pos (-dl m c x (c + 2)) * pos (-dl m c (c + 2) y) := by
  have a0 := dl_k0 m c hcm
  have a1 := dl_k1 m c hcm
  have aL := dl_kL m c hcm
  have aR := dl_kR m c hcm
  have b0 : dl m c (c + 2) 0 = -1 := by rw [dl_skew, a0]
  have b1 : dl m c (c + 2) 1 = -1 := by rw [dl_skew, a1]
  have bL : dl m c (c + 2) (c + 1) = -1 := by rw [dl_skew, aL]
  have bR : dl m c (c + 3) (c + 2) = -1 := by rw [dl_skew, aR]
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy] <;>
  simp only [a0, a1, aL, aR, b0, b1, bL, bR, pos_ite] <;> norm_num <;>
  (unfold sl dl consV skipV dV ks; split_ifs <;> omega)

/-- **The first step** is an exact matrix identity: `μ_{P c} (dq m c) = slide m c c`. -/
theorem mutate_dq (m c : ℕ) (hcm : c + 2 ≤ m) :
    mutate ⟨c + 2, by omega⟩ (dq m c) = slide m c c := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [mutate, dq, slide, Fin.ext_iff]
  by_cases hik : i = c + 2
  · subst hik; rw [if_pos (Or.inl rfl), dl_row m c j hcm]
  by_cases hjk : j = c + 2
  · subst hjk
    rw [if_pos (Or.inr rfl), sl_skew m c c, dl_row m c i hcm, dl_skew m c (c + 2) i]; ring
  rw [if_neg (by omega)]
  by_cases hiN : i = 0 ∨ i = 1 ∨ i = c + 1 ∨ i = c + 3
  · by_cases hjN : j = 0 ∨ j = 1 ∨ j = c + 1 ∨ j = c + 3
    · exact (dl_near m c i j hcm hiN hjN).symm
    · have h0 : dl m c (c + 2) j = 0 := by
        rw [dl_skew, dl_nbr m c j hcm (by omega)]; simp
      rw [h0, sl_skew m c c i j, dl_skew m c i j, dl_far m c j i hcm hjk hik (by omega)]
      simp [pos]
  · have h0 : dl m c i (c + 2) = 0 := dl_nbr m c i hcm (by omega)
    rw [h0, dl_far m c i j hcm hik hjk (by omega)]
    simp [pos]

/-! ### The whole sequence and acyclicity of the end point -/

/-- Labels as elements of `Fin (m + 2)` (total; the identity on labels `< m + 2`). -/
def lab (m x : ℕ) : Fin (m + 2) := ⟨x % (m + 2), Nat.mod_lt _ (by omega)⟩

lemma lab_eq (m x : ℕ) (h : x < m + 2) : lab m x = ⟨x, h⟩ := by
  unfold lab; congr 1; exact Nat.mod_eq_of_lt h

/-- The mutations at `P (τ-1), …, P 0` (labels `τ + 1, …, 2`). -/
def slideSeq (m : ℕ) : ℕ → List (Fin (m + 2))
  | 0 => []
  | τ + 1 => lab m (τ + 2) :: slideSeq m τ

lemma mutateSeq_slide (m c : ℕ) (hcm : c + 2 ≤ m) :
    ∀ τ, τ ≤ c → mutateSeq (slideSeq m τ) (slide m c τ) = slide m c 0 := by
  intro τ
  induction τ with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    simp only [slideSeq, mutateSeq, List.foldl_cons]
    have := mutate_slide m c (t + 1) (by omega) ht hcm
    rw [lab_eq m (t + 2) (by omega)]
    rw [show (⟨t + 2, _⟩ : Fin (m + 2)) = ⟨t + 1 + 1, by omega⟩ from rfl, this]
    exact ih (by omega)

/-- **The sliding sequence** `P c, P (c-1), …, P 0` takes `dq m c` to `slide m c 0`. -/
theorem mutateSeq_dq (m c : ℕ) (hcm : c + 2 ≤ m) :
    mutateSeq (lab m (c + 2) :: slideSeq m c) (dq m c) = slide m c 0 := by
  simp only [mutateSeq, List.foldl_cons]
  rw [lab_eq m (c + 2) (by omega), mutate_dq m c hcm]
  exact mutateSeq_slide m c hcm c le_rfl

/-- A height function for `slide m c 0`. -/
def slRank (c x : ℕ) : ℕ :=
  if x ≤ 1 then c + 2
  else if c + 4 ≤ x then (if (x - 2 + c + 1) % 2 = 0 then 0 else 1)
  else if x = c + 3 then 0
  else if (x - 2 + c + 1) % 2 = 0 then (c + 1 - (x - 2)) / 2 else c + 1 - (c - (x - 2)) / 2

set_option maxHeartbeats 4000000 in
lemma slide_rank (m c x y : ℕ) (hcm : c + 2 ≤ m) (h : 0 < sl m c 0 x y) : slRank c x < slRank c y := by
  unfold sl consV skipV gs ks at h
  unfold slRank
  split_ifs at h ⊢ <;> first | contradiction | omega

lemma slide_isSkew (m c τ : ℕ) : IsSkew (slide m c τ) := fun i j => by
  simp only [slide]; exact sl_skew m c τ j i

lemma dq_isSkew (m c : ℕ) : IsSkew (dq m c) := fun i j => by
  simp only [dq]; exact dl_skew m c j i

theorem slide_zero_isAcyclic (m c : ℕ) (hcm : c + 2 ≤ m) : IsAcyclic (slide m c 0) :=
  CKFin.Ranked.isAcyclic (slide_isSkew m c 0)
    ⟨fun i => slRank c i * (m + 2) + i, fun a b hab => by
      have h1 := a.isLt; have h2 := b.isLt
      apply Fin.ext
      have : slRank c a * (m + 2) + a = slRank c b * (m + 2) + b := hab
      have e1 : (slRank c a * (m + 2) + a) % (m + 2) = a := by
        rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt h1
      have e2 : (slRank c b * (m + 2) + b) % (m + 2) = b := by
        rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt h2
      rw [← e1, ← e2, this],
     fun i j hij => by
      have := slide_rank m c i j hcm hij
      have h1 := i.isLt; have h2 := j.isLt
      nlinarith⟩

/-- **The `D_n` divide quivers whose line cuts a region are mutation-acyclic** (all `n = m + 2 ≥ 4`). -/
theorem dq_mutationAcyclic (m c : ℕ) (hcm : c + 2 ≤ m) : MutationAcyclic (dq m c) :=
  ⟨_, by rw [mutateSeq_dq m c hcm]; exact slide_zero_isAcyclic m c hcm⟩

end QuiverMutation.FPSTData

import QuiverMutation.FPSTConj.PhiList

/-!
# Lissajous divides: the two checkerboard colourings give mutation equivalent quivers (all `a, b`)

FPST Def. 16.1: the Lissajous divide of `x^a + y^b` with checkerboard colouring `c` has `b` strands; scanned left
to right: left caps at the levels of parity `c`, then the columns `j = 0, …, a-2` with crossings at the levels of
parity `c + 1 + j`, then right caps at the levels of parity `c + a` (levels in `[1, b-1]`; see
`docs/formalization-survey/fpst-conj/PROOF.md` §1). Its braid word is `(P_c P_{c+1})^a` up to commutations
(PROOF.md Lemma 3.2), and the two colourings differ by cyclic shifts.

`liss_qequiv`: `Q(Lissajous(a,b;0))` and `Q(Lissajous(a,b;1))` are mutation equivalent, for all `a, b ≥ 2`
(Theorem 3.1(i) of PROOF.md; for `a, b` both even these are different real forms of `x^a + y^b`).
-/

namespace QuiverMutation.FPSTConj

/-- The levels in `[1, b-1]` of parity `q`, increasing. -/
def P (q b : ℕ) : List ℕ := ((List.range (b - 1)).map (· + 1)).filter (fun l => l % 2 = q % 2)

/-- The Lissajous divide `Lissajous(a, b; c)` as a scannable divide. -/
def liss (a b c : ℕ) : ScanDivide := ⟨P c b, (List.range (a - 1)).flatMap (fun j => P (c + 1 + j) b), P (c + a) b⟩

lemma P_mod (q b : ℕ) : P q b = P (q % 2) b := by unfold P; simp

lemma P_add_two (q b : ℕ) : P (q + 2) b = P q b := by rw [P_mod, P_mod q]; congr 1; omega

lemma mem_P {q b l : ℕ} (h : l ∈ P q b) : 1 ≤ l ∧ l + 1 ≤ b ∧ l % 2 = q % 2 := by
  unfold P at h; simp at h; omega

lemma P_pairwise (q b : ℕ) : (P q b).Pairwise (fun x y => x + 2 ≤ y) := by
  unfold P
  rw [List.pairwise_filter]
  have : ((List.range (b - 1)).map (· + 1)).Pairwise (· < ·) := by
    rw [List.pairwise_map]; exact (List.pairwise_lt_range).imp (fun h => by omega)
  exact this.imp (fun {x y} h hx hy => by simp at hx hy; omega)

lemma liss_valid (a b c : ℕ) : (liss a b c).Valid b := by
  refine ⟨?_, P_pairwise _ _, P_pairwise _ _⟩
  intro l hl
  simp only [liss, List.mem_append, List.mem_flatMap] at hl
  rcases hl with (h | ⟨j, -, h⟩) | h <;> exact ⟨(mem_P h).1, (mem_P h).2.1⟩

/-- `σ`-word of a list of levels. -/
def σL (l : List ℕ) : List Ltr := l.map (fun x => ⟨true, x⟩)

lemma σL_append (l l' : List ℕ) : σL (l ++ l') = σL l ++ σL l' := List.map_append

lemma σL_sig (l : List ℕ) : ∀ y ∈ σL l, y.sig = true := by simp [σL]

/-- Reversing a block of pairwise far letters (isotopies). -/
theorem qequiv_revBlock (B : List ℕ) (hB : B.Pairwise (fun x y => x + 2 ≤ y)) (u v : List Ltr) :
    QEquiv (FQ (u ++ σL B.reverse ++ v)) (FQ (u ++ σL B ++ v)) := by
  induction B generalizing u with
  | nil => exact QEquiv.refl _
  | cons x B ih =>
    rw [List.pairwise_cons] at hB
    have h1 := qequiv_moveFront ⟨true, x⟩ (σL B.reverse)
      (by intro y hy; simp [σL] at hy; obtain ⟨z, hz, rfl⟩ := hy; have := hB.1 z hz; simp; omega) u v
    have h2 := ih hB.2 (u ++ [⟨true, x⟩])
    rw [show u ++ σL (x :: B).reverse ++ v = u ++ σL B.reverse ++ [⟨true, x⟩] ++ v by simp [σL],
      show u ++ σL (x :: B) ++ v = u ++ [⟨true, x⟩] ++ σL B ++ v by simp [σL]]
    exact h1.trans h2

/-- Reversing each block in a sequence of blocks. -/
theorem qequiv_revBlocks (J : List ℕ) (g : ℕ → List ℕ) (hg : ∀ j, (g j).Pairwise (fun x y => x + 2 ≤ y))
    (u v : List Ltr) :
    QEquiv (FQ (u ++ σL (J.flatMap (fun j => (g j).reverse)) ++ v)) (FQ (u ++ σL (J.flatMap g) ++ v)) := by
  induction J generalizing u with
  | nil => exact QEquiv.refl _
  | cons j J ih =>
    have h1 := qequiv_revBlock (g j) (hg j) u (σL (J.flatMap (fun j => (g j).reverse)) ++ v)
    have h2 := ih (u ++ σL (g j))
    rw [show u ++ σL ((j :: J).flatMap (fun j => (g j).reverse)) ++ v =
        u ++ σL (g j).reverse ++ (σL (J.flatMap (fun j => (g j).reverse)) ++ v) by simp [σL],
      show u ++ σL ((j :: J).flatMap g) ++ v = u ++ σL (g j) ++ σL (J.flatMap g) ++ v by simp [σL]]
    refine h1.trans ?_
    rw [show u ++ σL (g j) ++ (σL (J.flatMap (fun j => (g j).reverse)) ++ v) =
      u ++ σL (g j) ++ σL (J.flatMap (fun j => (g j).reverse)) ++ v by simp]
    exact h2

/-- Rotating a block of `σ`'s from the front to the back (cyclic shifts). -/
theorem qequiv_rotate (B : List ℕ) (u : List Ltr) (hu : ∀ y ∈ u, y.sig = true) :
    QEquiv (FQ (σL B ++ u)) (FQ (u ++ σL B)) := by
  induction B generalizing u with
  | nil => exact qequiv_of_eq (by simp [σL])
  | cons x B ih =>
    have h1 := (qequiv_cyclic (σL B ++ u) ⟨true, x⟩ rfl
      (by intro y hy; rcases List.mem_append.1 hy with h | h
          · exact σL_sig B y h
          · exact hu y h)).symm
    have h2 := ih (u ++ [⟨true, x⟩]) (by intro y hy; rcases List.mem_append.1 hy with h | h
                                         · exact hu y h
                                         · simp at h; rw [h])
    rw [show σL (x :: B) ++ u = ⟨true, x⟩ :: (σL B ++ u) by simp [σL]]
    refine h1.trans ?_
    rw [show σL B ++ u ++ [⟨true, x⟩] = σL B ++ (u ++ [⟨true, x⟩]) by simp,
      show u ++ σL (x :: B) = u ++ [⟨true, x⟩] ++ σL B by simp [σL]]
    exact h2

/-! ### Alternating block words -/

/-- `alt b q n = P_q P_{q+1} ⋯ P_{q+n-1}` (levels in `[1, b-1]`). -/
def alt (b q n : ℕ) : List ℕ := (List.range n).flatMap (fun t => P (q + t) b)

lemma alt_succ (b q n : ℕ) : alt b q (n + 1) = P q b ++ alt b (q + 1) n := by
  unfold alt; rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  congr 2; funext t; congr 1; omega

lemma alt_succ' (b q n : ℕ) : alt b q (n + 1) = alt b q n ++ P (q + n) b := by
  unfold alt; rw [List.range_succ, List.flatMap_append]; simp

lemma alt_add (b q m n : ℕ) : alt b q (m + n) = alt b q m ++ alt b (q + m) n := by
  induction n with
  | zero => simp [alt]
  | succ n ih => rw [← Nat.add_assoc, alt_succ', ih, alt_succ', List.append_assoc]; congr 3; omega

lemma alt_shift2 (b q n : ℕ) : alt b (q + 2) n = alt b q n := by
  unfold alt; congr 1; funext t; rw [show q + 2 + t = (q + t) + 2 by omega, P_add_two]

lemma revRange_flatMap (b q n : ℕ) :
    (List.range n).reverse.flatMap (fun j => P (q + j) b) = alt b (q + n + 1) n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.flatMap_cons,
      ih, alt_succ]
    congr 1
    · rw [show q + (n + 1) + 1 = (q + n) + 2 by omega, P_add_two]
    · rw [show q + (n + 1) + 1 + 1 = (q + n + 1) + 2 by omega, alt_shift2]

lemma alt_two_mul (b c a : ℕ) (ha : 1 ≤ a) :
    alt b c (2 * a) = P c b ++ alt b (c + 1) (a - 1) ++ P (c + a) b ++ alt b (c + a + 1) (a - 1) := by
  rw [show 2 * a = (a - 1 + 1) + (a - 1 + 1) by omega, alt_add, alt_succ, alt_succ,
    show c + (a - 1 + 1) = c + a by omega]
  simp [List.append_assoc]

/-- The braid word of `Lissajous(a,b;c)` is, up to commutations, `(P_c P_{c+1})^a` (PROOF.md Lemma 3.2). -/
theorem liss_beta_qequiv (a b c : ℕ) (ha : 1 ≤ a) :
    QEquiv (FQ (liss a b c).beta) (FQ (σL (alt b c (2 * a)))) := by
  have hw : (liss a b c).w = alt b (c + 1) (a - 1) := rfl
  have hrev : (liss a b c).w.reverse = (List.range (a - 1)).reverse.flatMap (fun j => (P (c + 1 + j) b).reverse) := by
    rw [hw]; unfold alt; rw [List.reverse_flatMap]; rfl
  have hb : (liss a b c).beta = σL (P c b ++ alt b (c + 1) (a - 1) ++ P (c + a) b) ++
      σL ((List.range (a - 1)).reverse.flatMap (fun j => (P (c + 1 + j) b).reverse)) ++ [] := by
    rw [List.append_nil, ← σL_append]
    unfold ScanDivide.beta; rw [hrev]; rfl
  have h1 := qequiv_revBlocks (List.range (a - 1)).reverse (fun j => P (c + 1 + j) b) (fun j => P_pairwise _ _)
    (σL (P c b ++ alt b (c + 1) (a - 1) ++ P (c + a) b)) []
  rw [hb]
  refine h1.trans (qequiv_of_eq ?_)
  rw [List.append_nil, ← σL_append, revRange_flatMap, alt_two_mul b c a ha,
    show c + 1 + (a - 1) + 1 = c + a + 1 by omega]

/-- The two alternating words `(P_0 P_1)^a`, `(P_1 P_0)^a` differ by cyclic shifts. -/
theorem alt_rotate (a b : ℕ) (ha : 1 ≤ a) : QEquiv (FQ (σL (alt b 0 (2 * a)))) (FQ (σL (alt b 1 (2 * a)))) := by
  rw [show 2 * a = (2 * a - 1) + 1 by omega, alt_succ, alt_succ', σL_append, σL_append]
  rw [show 1 + (2 * a - 1) = 0 + 2 * a by omega]
  have hP : P (0 + 2 * a) b = P 0 b := by rw [P_mod, P_mod 0]; congr 1; omega
  rw [hP, show (0 : ℕ) + 1 = 1 from rfl]
  exact qequiv_rotate (P 0 b) (σL (alt b 1 (2 * a - 1))) (σL_sig _)

/-- **Theorem 3.1(i)** (PROOF.md). For all `a ≥ 1` and `b`, the quivers of the Lissajous divides
`Lissajous(a,b;0)` and `Lissajous(a,b;1)` (FPST Def. 16.1; `x^a + y^b`) are mutation equivalent. -/
theorem liss_qequiv (a b : ℕ) (ha : 1 ≤ a) : QEquiv (liss a b 0).quiver (liss a b 1).quiver :=
  ((liss a b 0).quiver_qequiv_beta (liss_valid a b 0)).trans <|
    (liss_beta_qequiv a b 0 ha).trans <| (alt_rotate a b ha).trans <|
      (liss_beta_qequiv a b 1 ha).symm.trans ((liss a b 1).quiver_qequiv_beta (liss_valid a b 1)).symm

end QuiverMutation.FPSTConj

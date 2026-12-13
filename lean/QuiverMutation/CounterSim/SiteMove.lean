import QuiverMutation.Tang.GMat

/-!
# Opposite-column pairs and site moves (P6 proof, §3.1, formula (6), and §3.4)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §3.1 and §3.4.

Sites `S` carry two vertices `(a, false), (a, true)`; outside rows are indexed by `O`. With a skew
`E : Matrix S S ℤ`, a *flip vector* `f : S → Bool` (the recorded label exchanges), outside averages
`X` and differences `Y`, and an outside block `W`, the matrix `Msite E f X Y W` has
* principal entries `sg(γ ⊕ f a) sg(ν ⊕ f b) E_ab`,
* mixed entries `X_{o a} + sg(γ ⊕ f a) Y_{o a}` (row `o`, column `(a, γ)`) and their negatives,
* outside entries `W`.

We work in **physical labels**: a site move mutates `(a, false)` and then `(a, true)` and records
the label exchange in `f`. No permutation is needed.

* `smove_Msite` (**formula (6)**): one site move.
* `fireList_Msite`: firing a duplicate-free list of pairwise non-adjacent sites.
* `fireList_dbl` (§3.4): the mirrored two-copy system; the outside block is unchanged.
-/

namespace CounterSim

open QuiverMutation Tang Matrix

/-! ### Signs and `Φ` -/

/-- `sg false = 1`, `sg true = -1`. -/
def sg (γ : Bool) : ℤ := if γ then -1 else 1

@[simp] lemma sg_false : sg false = 1 := rfl
@[simp] lemma sg_true : sg true = -1 := rfl
@[simp] lemma sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> rfl
@[simp] lemma sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> rfl
@[simp] lemma abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> rfl
lemma abs_sg_mul (b : Bool) (x : ℤ) : |sg b * x| = |x| := by rw [abs_mul, abs_sg, one_mul]

/-- `Φ(x, y) = (|x + y| - |x - y|) / 2 = sgn x sgn y min(|x|, |y|)`. -/
def Phi (x y : ℤ) : ℤ := pos (x + y) - pos (y - x) - x

lemma corr_comm (x y : ℤ) : corr x y = corr y x := by unfold corr; ring

lemma corr_of_nonneg (p : ℤ) {e : ℤ} (he : 0 ≤ e) : corr p e = pos p * e := by
  simp [corr, pos_of_nonneg he, pos_of_nonpos (neg_nonpos.2 he)]

lemma corr_of_nonpos (p : ℤ) {e : ℤ} (he : e ≤ 0) : corr p e = pos (-p) * e := by
  simp [corr, pos_of_nonpos he, pos_of_nonneg (neg_nonneg.2 he)]

/-- The opposite-column identity behind (6). -/
theorem corr_pair (x y e : ℤ) : corr (x + y) e + corr (x - y) (-e) = |e| * x + e * Phi x y := by
  unfold Phi
  rcases le_total 0 e with he | he
  · rw [corr_of_nonneg _ he, corr_of_nonpos _ (neg_nonpos.2 he), abs_of_nonneg he]
    have : -(x - y) = y - x := by ring
    rw [this]; ring
  · rw [corr_of_nonpos _ he, corr_of_nonneg _ (neg_nonneg.2 he), abs_of_nonpos he]
    have h1 := pos_sub_pos_neg (x + y)
    have h2 := pos_sub_pos_neg (y - x)
    have : -(y - x) = x - y := by ring
    rw [this] at h2
    linear_combination (-e) * h1 + e * h2

/-- Version with a sign `ζ = sg b` absorbed. -/
theorem corr_pair_sg (b : Bool) (x y e : ℤ) :
    corr (x + sg b * y) (sg b * e) + corr (x + sg (!b) * y) (-(sg b * e)) =
      |e| * x + e * Phi x y := by
  cases b
  · simp only [sg_false, one_mul, sg_not, neg_mul, ← sub_eq_add_neg]
    exact corr_pair x y e
  · simp only [sg_true, neg_one_mul, sg_not, neg_neg, one_mul, ← sub_eq_add_neg]
    rw [add_comm]; exact corr_pair x y e

lemma Phi_neg_neg (x y : ℤ) : Phi (-x) (-y) = Phi x y := by
  unfold Phi pos; simp only [max_def]; split_ifs <;> omega

lemma Phi_neg_right (x y : ℤ) : Phi x (-y) = -Phi x y := by
  unfold Phi pos; simp only [max_def]; split_ifs <;> omega

@[simp] lemma Phi_zero_left (y : ℤ) : Phi 0 y = 0 := by
  unfold Phi pos; simp only [max_def]; split_ifs <;> omega

@[simp] lemma Phi_zero_right (x : ℤ) : Phi x 0 = 0 := by
  unfold Phi pos; simp only [max_def]; split_ifs <;> omega

lemma Phi_mul {g : ℤ} (hg : 0 ≤ g) (x y : ℤ) : Phi (g * x) (g * y) = g * Phi x y := by
  unfold Phi
  rw [show g * x + g * y = g * (x + y) by ring, show g * y - g * x = g * (y - x) by ring,
    pos_mul_of_nonneg hg, pos_mul_of_nonneg hg]
  ring

/-- `Φ(x, y) = x sgn y` for `x ∈ {-1, 0, 1}` and any integer `y` (used in Lemma 5). -/
lemma Phi_of_unit {x : ℤ} (hx : x = 0 ∨ x = 1 ∨ x = -1) (y : ℤ) : Phi x y = x * y.sign := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Int.sign_eq_neg_one_of_neg hy]
    unfold Phi pos; simp only [max_def]; rcases hx with rfl | rfl | rfl <;> split_ifs <;> omega
  · simp
  · rw [Int.sign_eq_one_of_pos hy]
    unfold Phi pos; simp only [max_def]; rcases hx with rfl | rfl | rfl <;> split_ifs <;> omega

lemma sg_mul_Phi_sg (b : Bool) (x y : ℤ) : sg b * Phi x (sg b * y) = Phi x y := by
  cases b
  · simp
  · simp [Phi_neg_right]

/-! ### The single-copy matrix -/

variable {S O : Type*}

/-- The single-copy matrix with flips `f`, averages `X`, differences `Y` and outside block `W`. -/
def Msite (E : Matrix S S ℤ) (f : S → Bool) (X Y : O → S → ℤ) (W : Matrix O O ℤ) :
    Matrix (S × Bool ⊕ O) (S × Bool ⊕ O) ℤ := fun i j =>
  match i, j with
  | .inl (a, γ), .inl (b, ν) => sg (xor γ (f a)) * sg (xor ν (f b)) * E a b
  | .inr o, .inl (a, γ) => X o a + sg (xor γ (f a)) * Y o a
  | .inl (a, γ), .inr o => -(X o a + sg (xor γ (f a)) * Y o a)
  | .inr o, .inr o' => W o o'

section simps
variable (E : Matrix S S ℤ) (f : S → Bool) (X Y : O → S → ℤ) (W : Matrix O O ℤ)
@[simp] lemma Msite_ll (a b : S) (γ ν : Bool) :
    Msite E f X Y W (.inl (a, γ)) (.inl (b, ν)) = sg (xor γ (f a)) * sg (xor ν (f b)) * E a b := rfl
@[simp] lemma Msite_rl (o : O) (a : S) (γ : Bool) :
    Msite E f X Y W (.inr o) (.inl (a, γ)) = X o a + sg (xor γ (f a)) * Y o a := rfl
@[simp] lemma Msite_lr (o : O) (a : S) (γ : Bool) :
    Msite E f X Y W (.inl (a, γ)) (.inr o) = -(X o a + sg (xor γ (f a)) * Y o a) := rfl
@[simp] lemma Msite_rr (o o' : O) : Msite E f X Y W (.inr o) (.inr o') = W o o' := rfl
end simps

variable [DecidableEq S] [DecidableEq O]

/-- The double mutation at two vertices with zero mutual entries, on every entry. -/
theorem gmutate_pair_eq {ι : Type*} [DecidableEq ι] {B : Matrix ι ι ℤ} {k j : ι} (hkj : k ≠ j)
    (h1 : B k j = 0) (h2 : B j k = 0) (x y : ι) :
    gmutate j (gmutate k B) x y =
      if (x = k ∨ x = j) ∨ (y = k ∨ y = j) then -B x y
      else B x y + corr (B x k) (B k y) + corr (B x j) (B j y) := by
  have hjk : j ≠ k := Ne.symm hkj
  simp only [gmutate_apply]
  by_cases hxk : x = k <;> by_cases hxj : x = j <;> by_cases hyk : y = k <;> by_cases hyj : y = j <;>
    simp_all

/-- A site move: mutate both vertices of the site `a`. -/
def smove (a : S) (B : Matrix (S × Bool ⊕ O) (S × Bool ⊕ O) ℤ) :
    Matrix (S × Bool ⊕ O) (S × Bool ⊕ O) ℤ :=
  gmutate (.inl (a, true)) (gmutate (.inl (a, false)) B)

/-- Averages after a move at `a` (formula (6)). -/
def Xmv (E : Matrix S S ℤ) (a : S) (X : O → S → ℤ) : O → S → ℤ := fun o b =>
  if b = a then -X o a else X o b + |E a b| * X o a

/-- Differences after a move at `a` (formula (6)). -/
def Ymv (E : Matrix S S ℤ) (a : S) (X Y : O → S → ℤ) : O → S → ℤ := fun o b =>
  if b = a then Y o a else Y o b + E a b * Phi (X o a) (Y o a)

/-- The drift of the outside block under a move at `a`. -/
def drift (f : S → Bool) (X Y : O → S → ℤ) (a : S) : Matrix O O ℤ := fun o o' =>
  corr (X o a + sg (f a) * Y o a) (-(X o' a + sg (f a) * Y o' a)) +
    corr (X o a + sg (!f a) * Y o a) (-(X o' a + sg (!f a) * Y o' a))

lemma sg_xor_not (ν b : Bool) : sg (xor ν (!b)) = -sg (xor ν b) := by cases ν <;> cases b <;> rfl

omit [DecidableEq S] [DecidableEq O] in
lemma Msite_skew {E : Matrix S S ℤ} (hE : ∀ a b, E b a = -E a b) {W : Matrix O O ℤ}
    (hW : ∀ o o', W o' o = -W o o') (f : S → Bool) (X Y : O → S → ℤ) :
    GIsSkew (Msite E f X Y W) := by
  intro i j
  rcases i with ⟨a, γ⟩ | o <;> rcases j with ⟨b, ν⟩ | o'
  · simp only [Msite_ll, hE a b]; ring
  · simp
  · simp
  · exact hW o o'

/-- **Formula (6).** A site move at `a` toggles the flip of `a`, updates averages and differences
by (6) and adds the drift to the outside block. -/
theorem smove_Msite {E : Matrix S S ℤ} (hE : ∀ a b, E b a = -E a b) {W : Matrix O O ℤ}
    (hW : ∀ o o', W o' o = -W o o') (a : S) (f : S → Bool) (X Y : O → S → ℤ) :
    smove a (Msite E f X Y W) =
      Msite E (Function.update f a (!f a)) (Xmv E a X) (Ymv E a X Y) (W + drift f X Y a) := by
  have hEaa : E a a = 0 := by have := hE a a; omega
  have hne : (Sum.inl (a, false) : S × Bool ⊕ O) ≠ .inl (a, true) := by simp
  have hz1 : Msite E f X Y W (.inl (a, false)) (.inl (a, true)) = 0 := by simp [hEaa]
  have hz2 : Msite E f X Y W (.inl (a, true)) (.inl (a, false)) = 0 := by simp [hEaa]
  have hpe := gmutate_pair_eq hne hz1 hz2
  set M' := Msite E (Function.update f a (!f a)) (Xmv E a X) (Ymv E a X Y) (W + drift f X Y a)
  have hrl : ∀ o c μ, smove a (Msite E f X Y W) (.inr o) (.inl (c, μ)) = M' (.inr o) (.inl (c, μ)) := by
    intro o c μ
    rw [smove, hpe]
    by_cases hc : c = a
    · subst hc
      rw [if_pos (by cases μ <;> simp)]
      simp only [M', Msite_rl, Xmv, Ymv, if_true, Function.update_self, sg_xor_not]; ring
    · rw [if_neg (by simp [hc])]
      simp only [M', Msite_rl, Msite_ll, Bool.false_xor, Bool.true_xor, Xmv, Ymv, if_neg hc,
        Function.update_of_ne hc]
      have key := corr_pair (X o a) (Y o a) (sg (xor μ (f c)) * E a c)
      rw [abs_sg_mul] at key
      rcases Bool.eq_false_or_eq_true (f a) with h | h <;>
        simp only [h, sg_false, sg_true, Bool.not_false, Bool.not_true] <;> ring_nf <;>
        ring_nf at key <;> linear_combination key
  have hll : ∀ b ν c μ, smove a (Msite E f X Y W) (.inl (b, ν)) (.inl (c, μ)) =
      M' (.inl (b, ν)) (.inl (c, μ)) := by
    intro b ν c μ
    rw [smove, hpe]
    by_cases hb : b = a
    · subst hb
      rw [if_pos (by cases ν <;> simp)]
      by_cases hc : c = b
      · subst hc; simp [M', hEaa]
      · simp only [M', Msite_ll, Function.update_self, Function.update_of_ne hc, sg_xor_not]; ring
    · by_cases hc : c = a
      · subst hc
        rw [if_pos (by cases μ <;> simp)]
        simp only [M', Msite_ll, Function.update_self, Function.update_of_ne hb, sg_xor_not]; ring
      · rw [if_neg (by simp [hb, hc])]
        simp only [M', Msite_ll, Bool.false_xor, Bool.true_xor, Function.update_of_ne hb,
          Function.update_of_ne hc]
        have key := corr_neg_neg (sg (xor ν (f b)) * sg (f a) * E b a)
          (sg (f a) * sg (xor μ (f c)) * E a c)
        rcases Bool.eq_false_or_eq_true (f a) with h | h <;>
          simp only [h, sg_false, sg_true, Bool.not_false, Bool.not_true] at key ⊢ <;> ring_nf <;>
          ring_nf at key <;> linear_combination key
  have hrr : ∀ o o', smove a (Msite E f X Y W) (.inr o) (.inr o') = M' (.inr o) (.inr o') := by
    intro o o'
    rw [smove, hpe, if_neg (by simp)]
    simp only [M', Msite_rr, Msite_rl, Msite_lr, Bool.false_xor, Bool.true_xor, drift,
      Matrix.add_apply]
    ring
  have hs : GIsSkew (smove a (Msite E f X Y W)) :=
    ((Msite_skew hE hW f X Y).gmutate _).gmutate _
  ext i j
  rcases i with ⟨b, ν⟩ | o <;> rcases j with ⟨c, μ⟩ | o'
  · exact hll b ν c μ
  · rw [hs (.inr o') (.inl (b, ν)), hrl]; simp [M']
  · exact hrl o c μ
  · exact hrr o o'

lemma drift_skew_of {E : Matrix S S ℤ} (hE : ∀ a b, E b a = -E a b) {W : Matrix O O ℤ}
    (hW : ∀ o o', W o' o = -W o o') (a : S) (f : S → Bool) (X Y : O → S → ℤ) (o o' : O) :
    (W + drift f X Y a) o' o = -(W + drift f X Y a) o o' := by
  have hs : GIsSkew (smove a (Msite E f X Y W)) :=
    ((Msite_skew hE hW f X Y).gmutate _).gmutate _
  have := hs (.inr o) (.inr o')
  rw [smove_Msite hE hW] at this
  simpa using this

/-! ### Firing a set of pairwise non-adjacent sites -/

/-- Fire a list of sites, left to right. -/
def fireList (U : List S) (B : Matrix (S × Bool ⊕ O) (S × Bool ⊕ O) ℤ) :
    Matrix (S × Bool ⊕ O) (S × Bool ⊕ O) ℤ :=
  U.foldl (fun B a => smove a B) B

/-- Flips after firing `U`. -/
def fireF (U : Finset S) (f : S → Bool) : S → Bool := fun b => if b ∈ U then !f b else f b

/-- Averages after firing `U` ((9) in §5.1). -/
def fireX (E : Matrix S S ℤ) (U : Finset S) (X : O → S → ℤ) : O → S → ℤ := fun o b =>
  if b ∈ U then -X o b else X o b + ∑ a ∈ U, |E a b| * X o a

/-- Differences after firing `U`. -/
def fireY (E : Matrix S S ℤ) (U : Finset S) (X Y : O → S → ℤ) : O → S → ℤ := fun o b =>
  if b ∈ U then Y o b else Y o b + ∑ a ∈ U, E a b * Phi (X o a) (Y o a)

/-- Outside block after firing `U`. -/
def fireW (U : Finset S) (f : S → Bool) (X Y : O → S → ℤ) (W : Matrix O O ℤ) : Matrix O O ℤ :=
  W + ∑ a ∈ U, drift f X Y a

/-- Firing a duplicate-free list of pairwise non-adjacent sites. -/
theorem fireList_Msite {E : Matrix S S ℤ} (hE : ∀ a b, E b a = -E a b) :
    ∀ (U : List S), U.Nodup → (∀ a ∈ U, ∀ b ∈ U, E a b = 0) →
    ∀ (f : S → Bool) (X Y : O → S → ℤ) (W : Matrix O O ℤ), (∀ o o', W o' o = -W o o') →
    fireList U (Msite E f X Y W) =
      Msite E (fireF U.toFinset f) (fireX E U.toFinset X) (fireY E U.toFinset X Y)
        (fireW U.toFinset f X Y W)
  | [], _, _, f, X, Y, W, _ => by
    simp only [fireList, List.foldl_nil, List.toFinset_nil]
    congr 1 <;> funext <;> simp [fireF, fireX, fireY, fireW]
  | a :: U, hnd, hz, f, X, Y, W, hW => by
    have ha : a ∉ U := (List.nodup_cons.1 hnd).1
    have hz' : ∀ x ∈ U, ∀ y ∈ U, E x y = 0 := fun x hx y hy =>
      hz x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have hza : ∀ b ∈ U, E a b = 0 := fun b hb => hz a List.mem_cons_self b (List.mem_cons_of_mem _ hb)
    have hzb : ∀ b ∈ U, E b a = 0 := fun b hb => hz b (List.mem_cons_of_mem _ hb) a List.mem_cons_self
    have hne : ∀ b ∈ U, b ≠ a := fun b hb h => ha (h ▸ hb)
    show fireList U (smove a (Msite E f X Y W)) = _
    rw [smove_Msite hE hW, fireList_Msite hE U (List.nodup_cons.1 hnd).2 hz' _ _ _ _
      (drift_skew_of hE hW a f X Y)]
    have hXU : ∀ o, ∀ b ∈ U, Xmv E a X o b = X o b := by
      intro o b hb; simp [Xmv, hne b hb, hza b hb]
    have hYU : ∀ o, ∀ b ∈ U, Ymv E a X Y o b = Y o b := by
      intro o b hb; simp [Ymv, hne b hb, hza b hb]
    have hfU : ∀ b ∈ U, Function.update f a (!f a) b = f b := by
      intro b hb; simp [Function.update_apply, hne b hb]
    simp only [List.toFinset_cons]
    have hnot : a ∉ U.toFinset := by simpa using ha
    congr 1
    · funext b
      by_cases hb : b ∈ U
      · simp [fireF, hb, hfU b hb]
      · by_cases hba : b = a
        · subst hba; simp [fireF, hb]
        · simp [fireF, hb, hba, Function.update_apply]
    · funext o b
      by_cases hb : b ∈ U
      · simp only [fireX, List.mem_toFinset, hb, if_true, Finset.mem_insert, or_true, hXU o b hb]
      · simp only [fireX, List.mem_toFinset, hb, if_false, Finset.mem_insert, or_false,
          Finset.sum_insert hnot]
        rw [Finset.sum_congr rfl (fun x hx => by rw [hXU o x (List.mem_toFinset.1 hx)])]
        by_cases hba : b = a
        · subst hba
          simp only [if_true, Xmv]
          rw [Finset.sum_eq_zero (fun x hx => by rw [hzb x (List.mem_toFinset.1 hx), abs_zero, zero_mul])]
          simp
        · simp only [hba, if_false, Xmv]; ring
    · funext o b
      by_cases hb : b ∈ U
      · simp only [fireY, List.mem_toFinset, hb, if_true, Finset.mem_insert, or_true, hYU o b hb]
      · simp only [fireY, List.mem_toFinset, hb, if_false, Finset.mem_insert, or_false,
          Finset.sum_insert hnot]
        rw [Finset.sum_congr rfl (fun x hx => by
          rw [hXU o x (List.mem_toFinset.1 hx), hYU o x (List.mem_toFinset.1 hx)])]
        by_cases hba : b = a
        · subst hba
          simp only [if_true, Ymv]
          rw [Finset.sum_eq_zero (fun x hx => by rw [hzb x (List.mem_toFinset.1 hx), zero_mul])]
          simp
        · simp only [hba, if_false, Ymv]; ring
    · rw [fireW, fireW, Finset.sum_insert hnot]
      have : ∀ x ∈ U.toFinset, drift (Function.update f a (!f a)) (Xmv E a X) (Ymv E a X Y) x =
          drift f X Y x := by
        intro x hx
        have hx' := List.mem_toFinset.1 hx
        funext o o'
        simp only [drift, hXU o x hx', hYU o x hx', hXU o' x hx', hYU o' x hx', hfU x hx']
      rw [Finset.sum_congr rfl this]
      abel

/-! ### The mirrored two-copy system (§3.4) -/

omit [DecidableEq O] in
lemma toFinset_map' {α β : Type*} [DecidableEq α] [DecidableEq β] (g : α → β) (l : List α) :
    (l.map g).toFinset = l.toFinset.image g := by
  ext x; simp

/-- The principal block of both copies: `E` on the positive copy (`false`), `-E` on the negative one. -/
def dblE (E : Matrix S S ℤ) : Matrix (Bool × S) (Bool × S) ℤ := fun i j =>
  if i.1 = j.1 then sg i.1 * E i.2 j.2 else 0

/-- Mirrored outside rows: the negative copy carries the negated row. -/
def dbl (X : O → S → ℤ) : O → Bool × S → ℤ := fun o i => sg i.1 * X o i.2

/-- Sites of a block in both copies, positive copy first. -/
def dblList (U : List S) : List (Bool × S) := U.map (fun a => (false, a)) ++ U.map (fun a => (true, a))

lemma dblE_skew {E : Matrix S S ℤ} (hE : ∀ a b, E b a = -E a b) (i j : Bool × S) :
    dblE E j i = -dblE E i j := by
  unfold dblE
  by_cases h : i.1 = j.1
  · rw [if_pos h.symm, if_pos h, h, hE]; ring
  · rw [if_neg (Ne.symm h), if_neg h, neg_zero]

lemma dblList_nodup {U : List S} (h : U.Nodup) : (dblList U).Nodup := by
  unfold dblList
  rw [List.nodup_append]
  refine ⟨h.map (fun a b hab => by simpa using hab), h.map (fun a b hab => by simpa using hab), ?_⟩
  intro x hx y hy; simp at hx hy; obtain ⟨a, _, rfl⟩ := hx; obtain ⟨b, _, rfl⟩ := hy; simp

lemma mem_dblList {U : List S} {i : Bool × S} : i ∈ dblList U ↔ i.2 ∈ U := by
  rcases i with ⟨c, a⟩
  cases c <;> simp [dblList]

lemma drift_dbl_neg (f : S → Bool) (X Y : O → S → ℤ) (a : S) :
    drift (fun i : Bool × S => f i.2) (dbl X) (dbl Y) (true, a) =
      -drift (fun i : Bool × S => f i.2) (dbl X) (dbl Y) (false, a) := by
  funext o o'
  simp only [drift, dbl, sg_true, sg_false, one_mul, neg_one_mul, Matrix.neg_apply]
  rw [show -X o a + sg (f a) * -Y o a = -(X o a + sg (f a) * Y o a) by ring,
    show -(-X o' a + sg (f a) * -Y o' a) = -(-(X o' a + sg (f a) * Y o' a)) by ring,
    show -X o a + sg (!f a) * -Y o a = -(X o a + sg (!f a) * Y o a) by ring,
    show -(-X o' a + sg (!f a) * -Y o' a) = -(-(X o' a + sg (!f a) * Y o' a)) by ring,
    corr_neg_neg, corr_neg_neg]
  ring

/-- **§3.4.** Firing a block in the positive copy and then in the negative copy keeps the mirrored
form; the averages and differences of each copy evolve by the single-copy firing, and the outside
block is unchanged (the drifts of the two copies cancel). -/
theorem fireList_dbl {E : Matrix S S ℤ} (hE : ∀ a b, E b a = -E a b) (U : List S) (hnd : U.Nodup)
    (hz : ∀ a ∈ U, ∀ b ∈ U, E a b = 0) (f : S → Bool) (X Y : O → S → ℤ) (W : Matrix O O ℤ)
    (hW : ∀ o o', W o' o = -W o o') :
    fireList (dblList U) (Msite (dblE E) (fun i => f i.2) (dbl X) (dbl Y) W) =
      Msite (dblE E) (fun i => fireF U.toFinset f i.2) (dbl (fireX E U.toFinset X))
        (dbl (fireY E U.toFinset X Y)) W := by
  have hz2 : ∀ i ∈ dblList U, ∀ j ∈ dblList U, dblE E i j = 0 := by
    intro i hi j hj
    unfold dblE; split_ifs
    · rw [hz _ (mem_dblList.1 hi) _ (mem_dblList.1 hj), mul_zero]
    · rfl
  rw [fireList_Msite (dblE_skew hE) _ (dblList_nodup hnd) hz2 _ _ _ _ hW]
  have hmem : ∀ i : Bool × S, i ∈ (dblList U).toFinset ↔ i.2 ∈ U.toFinset := by
    intro i; simp [mem_dblList]
  congr 1
  · funext i; simp [fireF, hmem]
  · funext o i
    rcases i with ⟨c, b⟩
    simp only [fireX, dbl, hmem]
    split_ifs with hb
    · ring
    · rw [mul_add, Finset.mul_sum]
      congr 1
      rw [show (dblList U).toFinset = (U.map (fun a => (false, a)) ++ U.map (fun a => (true, a))).toFinset
        from rfl, List.toFinset_append, Finset.sum_union]
      · have hsplit : ∀ c' : Bool, ∑ x ∈ (U.map (fun a => (c', a))).toFinset,
            |dblE E x (c, b)| * (sg x.1 * X o x.2) =
            if c' = c then ∑ a ∈ U.toFinset, sg c * (|E a b| * X o a) else 0 := by
          intro c'
          rw [toFinset_map', Finset.sum_image (fun x _ y _ h => by simpa using h)]
          split_ifs with hcc
          · subst hcc; refine Finset.sum_congr rfl (fun a _ => ?_); simp [dblE, abs_sg_mul]; ring
          · exact Finset.sum_eq_zero (fun a _ => by simp [dblE, hcc])
        rw [hsplit, hsplit]
        cases c <;> simp
      · rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'
        obtain ⟨a, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hx'; simp at h
  · funext o i
    rcases i with ⟨c, b⟩
    simp only [fireY, dbl, hmem]
    split_ifs with hb
    · rfl
    · rw [mul_add, Finset.mul_sum]
      congr 1
      rw [show (dblList U).toFinset = (U.map (fun a => (false, a)) ++ U.map (fun a => (true, a))).toFinset
        from rfl, List.toFinset_append, Finset.sum_union]
      · have hsplit : ∀ c' : Bool, ∑ x ∈ (U.map (fun a => (c', a))).toFinset,
            dblE E x (c, b) * Phi (sg x.1 * X o x.2) (sg x.1 * Y o x.2) =
            if c' = c then ∑ a ∈ U.toFinset, sg c * (E a b * Phi (X o a) (Y o a)) else 0 := by
          intro c'
          rw [toFinset_map', Finset.sum_image (fun x _ y _ h => by simpa using h)]
          split_ifs with hcc
          · subst hcc; refine Finset.sum_congr rfl (fun a _ => ?_)
            cases c' <;> simp [dblE, Phi_neg_neg] <;> ring
          · exact Finset.sum_eq_zero (fun a _ => by simp [dblE, hcc])
        rw [hsplit, hsplit]
        cases c <;> simp
      · rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'
        obtain ⟨a, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hx'; simp at h
  · rw [fireW]
    rw [show (dblList U).toFinset = (U.map (fun a => (false, a)) ++ U.map (fun a => (true, a))).toFinset
      from rfl, List.toFinset_append, Finset.sum_union, toFinset_map', toFinset_map',
      Finset.sum_image (fun x _ y _ h => by simpa using h),
      Finset.sum_image (fun x _ y _ h => by simpa using h)]
    · simp only [drift_dbl_neg, Finset.sum_neg_distrib]; abel
    · rw [Finset.disjoint_left]; intro x hx hx'; simp at hx hx'
      obtain ⟨a, _, rfl⟩ := hx; obtain ⟨_, _, h⟩ := hx'; simp at h

end CounterSim

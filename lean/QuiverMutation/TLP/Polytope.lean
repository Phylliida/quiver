import QuiverMutation.TLP.L2

/-!
# The difference polytope of TLP orders (milestone M4)

[P10-PROOF, "A difference-inequality description for general mutation-acyclic matrices"].

Fix a reference order `o₀` in the totally proper cyclic class. Every order `o` of this cyclic class
has cut degrees `d_o(i → j) = d_{o₀}(i → j) + p_j - p_i` for an integer height vector `p`
(`IsHeight`, `exists_isHeight`), and conversely every `p` for which these numbers lie in `{0, 1}`
is the height vector of an order (`exists_order_of_height`).

* **One-move degree rules** (`hasDeg_mutPlus`, `hasDeg_mutMinus`): with `s = 0` for `μ_k^+` and
  `s = 1` for `μ_k^-`, a reversed out-arrow `k → j` gets degree `s - d_kj`, a reversed in-arrow
  `i → k` gets `1 - s - d_ik`, surviving arrows keep their degree and a new arrow from `i → k → j` gets
  `d_ik + d_kj`. In the formal plus gauge `fstep` (the update with `s = 0`), the actual degrees are
  the formal ones plus the coboundary of the heights, the height of `k` increasing by `s`.
* **The difference system of a word** (`Sol`): heights at the start, a fresh height `y` with
  `p_k ≤ y ≤ p_k + 1` at each mutation, all degrees in `{0,1}` at all times, and
  `d_ik + d_kj ≤ 1` on every two-path at the end.
  **`run_iff_sol`**: the word has a run from `o` ending linearly proper iff the heights of `o`
  extend to an integral solution. **`tlp_iff_sol`**: `o` is TLP iff its heights solve the systems
  of all words.
* **Lattice** (`Sol.inf`, `Sol.sup`, `tlp_inf`, `tlp_sup`): the TLP classes are closed under
  pointwise minimum and maximum of heights.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### Degrees after one proper mutation -/

lemma cutDeg_mutPlus_of_ne {B : Mat n} (o : Equiv.Perm (Fin n)) {k v w : Fin n} (hv : v ≠ k)
    (hw : w ≠ k) : cutDeg (mutPlus B o k) v w = cutDeg o v w := by
  simp only [cutDeg, mutPlus_lt_iff_of_ne o hw hv]

lemma cutDeg_mutMinus_of_ne {B : Mat n} (o : Equiv.Perm (Fin n)) {k v w : Fin n} (hv : v ≠ k)
    (hw : w ≠ k) : cutDeg (mutMinus B o k) v w = cutDeg o v w := by
  simp only [cutDeg, mutMinus_lt_iff_of_ne o hw hv]

/-- `μ_k^+`, new arrow `k → w` from an in-arrow `w → k`: degree `1 - d_wk`. -/
lemma cutDeg_mutPlus_k_left {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k w : Fin n}
    (h : PlusAt B o k) (hw : 0 < B w k) : cutDeg (mutPlus B o k) k w = 1 - cutDeg o w k := by
  have hwk : w ≠ k := ne_of_pos hB hw
  have hkw : B k w < 0 := by rw [hB w k] at *; omega
  have hlt := mutPlus_lt_k (B := B) o hwk
  have hP := h.plusPos_lt_iff hB (w := w) hkw.ne
  have hkP : opos o k ≤ plusPos B o k := opos_le_plusPos o (Or.inr rfl)
  have e := opos_injective' o hwk
  unfold cutDeg
  by_cases c : opos o k < opos o w
  · have h1 : ¬ opos (mutPlus B o k) w < opos (mutPlus B o k) k := by
      rw [hlt]; have := hP.2 ⟨hkw, c⟩; omega
    rw [if_neg h1, if_pos c]; norm_num
  · have h1 : opos (mutPlus B o k) w < opos (mutPlus B o k) k := by rw [hlt]; omega
    rw [if_pos h1, if_neg c]; norm_num

/-- `μ_k^+`, new arrow `v → k` from an out-arrow `k → v`: degree `0`. -/
lemma cutDeg_mutPlus_k_right {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k v : Fin n}
    (hv : 0 < B k v) : cutDeg (mutPlus B o k) v k = 0 := by
  have hvk : v ≠ k := (ne_of_pos hB hv).symm
  have := opos_le_plusPos (B := B) o (Or.inl hv)
  unfold cutDeg
  rw [if_neg (by rw [mutPlus_k_lt o hvk]; omega)]

/-- `μ_k^-`, new arrow `k → w` from an in-arrow `w → k`: degree `0`. -/
lemma cutDeg_mutMinus_k_left {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k w : Fin n}
    (hw : 0 < B w k) : cutDeg (mutMinus B o k) k w = 0 := by
  have hwk : w ≠ k := ne_of_pos hB hw
  have := minusPos_le_opos (B := B) o (Or.inl hw)
  unfold cutDeg
  rw [if_neg (by rw [mutMinus_lt_k o hwk]; omega)]

/-- `μ_k^-`, new arrow `v → k` from an out-arrow `k → v`: degree `1 - d_kv`. -/
lemma cutDeg_mutMinus_k_right {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k v : Fin n}
    (h : MinusAt B o k) (hv : 0 < B k v) : cutDeg (mutMinus B o k) v k = 1 - cutDeg o k v := by
  have hvk : v ≠ k := (ne_of_pos hB hv).symm
  have hM := h.lt_minusPos_iff hB (w := v) hv.ne'
  have hkM : minusPos B o k ≤ opos o k := minusPos_le_opos o (Or.inr rfl)
  have hlt := mutMinus_k_lt (B := B) o hvk
  have e := opos_injective' o hvk
  unfold cutDeg
  by_cases c : opos o v < opos o k
  · have h1 : ¬ opos (mutMinus B o k) k < opos (mutMinus B o k) v := by
      rw [hlt]; have := hM.2 ⟨hv, c⟩; omega
    rw [if_neg h1, if_pos c]; norm_num
  · have h1 : opos (mutMinus B o k) k < opos (mutMinus B o k) v := by rw [hlt]; omega
    rw [if_pos h1, if_neg c]; norm_num

/-- A new arrow of `μ_k B` between `i, j ≠ k` comes from a path `i → k → j`. -/
lemma path_of_mutate_pos {B : Mat n} {k i j : Fin n} (hi : i ≠ k) (hj : j ≠ k) (h0 : B i j ≤ 0)
    (h : 0 < mutate k B i j) : 0 < B i k ∧ 0 < B k j := by
  simp only [mutate, hi, hj, or_self, if_false] at h
  by_contra hc
  have h1 : pos (B i k) * pos (B k j) = 0 := by
    simp only [pos]
    by_cases a : 0 < B i k
    · have : B k j ≤ 0 := by by_contra hh; exact hc ⟨a, by omega⟩
      rw [max_eq_right this]; ring
    · rw [max_eq_right (by omega : B i k ≤ 0)]; ring
  have h2 : 0 ≤ pos (-B i k) * pos (-B k j) :=
    mul_nonneg (le_max_right _ _) (le_max_right _ _)
  linarith

lemma PlusAt.cutDeg_path {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k v w : Fin n}
    (h : PlusAt B o k) (hvk : 0 < B v k) (hkw : 0 < B k w) :
    cutDeg o v w = cutDeg o v k + cutDeg o k w := by
  have p := h.lt_iff_of_path hB hvk hkw
  have h1 := (h w hkw).1
  have e1 := opos_injective' o (ne_of_pos hB hvk)
  have hvw : v ≠ w := by intro e; subst e; have := hB v k; omega
  have e2 := opos_injective' o hvw
  unfold cutDeg
  by_cases c : opos o v < opos o k
  · have := p.2 c; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
  · have : ¬ opos o v < opos o w := fun hh => c (p.1 hh)
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)]; norm_num

lemma MinusAt.cutDeg_path {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k v w : Fin n}
    (h : MinusAt B o k) (hvk : 0 < B v k) (hkw : 0 < B k w) :
    cutDeg o v w = cutDeg o v k + cutDeg o k w := by
  have p := h.lt_iff_of_path hB hvk hkw
  have h1 := (h v hvk).1
  have e1 := opos_injective' o (ne_of_pos hB hkw)
  have hvw : v ≠ w := by intro e; subst e; have := hB v k; omega
  have e2 := opos_injective' o hvw
  unfold cutDeg
  by_cases c : opos o k < opos o w
  · have := p.2 c; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
  · have : ¬ opos o v < opos o w := fun hh => c (p.1 hh)
    rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]; norm_num

/-! ### Heights and the formal plus gauge -/

/-- `o` has degrees `g + δp`: `d_o(i → j) = g_ij + p_j - p_i` on every arrow. -/
def HasDeg (B : Mat n) (o : Equiv.Perm (Fin n)) (g : Fin n → Fin n → ℤ) (p : Fin n → ℤ) : Prop :=
  ∀ i j, 0 < B i j → cutDeg o i j = g i j + p j - p i

/-- Heights of `o` relative to the reference order `o₀` [P10-PROOF]. -/
def IsHeight (B : Mat n) (o₀ o : Equiv.Perm (Fin n)) (p : Fin n → ℤ) : Prop :=
  HasDeg B o (cutDeg o₀) p

/-- The formal degree update at `k` in the plus gauge (`s = 0` regardless of legality): reversed
in-arrows `k → w` get `1 - g_wk`, reversed out-arrows `v → k` get `-g_kv`, surviving arrows keep
their degree, new arrows from `v → k → w` get `g_vk + g_kw`. -/
def fstep (B : Mat n) (k : Fin n) (g : Fin n → Fin n → ℤ) (v w : Fin n) : ℤ :=
  if v = k then 1 - g w k
  else if w = k then -g k v
  else if 0 < B v w then g v w else g v k + g k w

lemma HasDeg.of_lwEquiv {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} {g p}
    (h : HasDeg B o g p) (he : LWEquiv B o o') : HasDeg B o' g p := fun i j hij => by
  rw [← (lwEquiv_iff_cutDeg hB).1 he i j hij]; exact h i j hij

/-- **One-move rule for `μ_k^+`** (`s = 0`). -/
theorem hasDeg_mutPlus {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k : Fin n} {g p}
    (h : PlusAt B o k) (hd : HasDeg B o g p) :
    HasDeg (mutate k B) (mutPlus B o k) (fstep B k g) p := by
  intro i j hij
  by_cases hi : i = k
  · subst hi
    have hji : 0 < B j i := by rw [mutate_apply_k_left] at hij; rw [hB i j]; omega
    have hjk : j ≠ i := ne_of_pos hB hji
    rw [cutDeg_mutPlus_k_left hB h hji, hd j i hji]
    rw [fstep, if_pos rfl]; ring
  by_cases hj : j = k
  · subst hj
    have hij' : 0 < B j i := by rw [mutate_apply_k_right] at hij; rw [hB i j]; omega
    rw [cutDeg_mutPlus_k_right hB hij']
    have := hd j i hij'
    have h0 : cutDeg o j i = 0 :=
      (cutDeg_eq_zero_iff (ne_of_pos hB hij')).2 (h i hij').1
    rw [fstep, if_neg hi, if_pos rfl]; omega
  rw [cutDeg_mutPlus_of_ne o hi hj]
  by_cases h0 : 0 < B i j
  · rw [hd i j h0]; rw [fstep, if_neg hi, if_neg hj, if_pos h0]
  · obtain ⟨a, b⟩ := path_of_mutate_pos hi hj (not_lt.1 h0) hij
    rw [h.cutDeg_path hB a b, hd i k a, hd k j b]
    rw [fstep, if_neg hi, if_neg hj, if_neg h0]; ring

/-- **One-move rule for `μ_k^-`** (`s = 1`): the height of `k` increases by one. -/
theorem hasDeg_mutMinus {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k : Fin n} {g p}
    (h : MinusAt B o k) (hd : HasDeg B o g p) :
    HasDeg (mutate k B) (mutMinus B o k) (fstep B k g) (Function.update p k (p k + 1)) := by
  intro i j hij
  by_cases hi : i = k
  · subst hi
    have hji : 0 < B j i := by rw [mutate_apply_k_left] at hij; rw [hB i j]; omega
    have hjk : j ≠ i := ne_of_pos hB hji
    rw [cutDeg_mutMinus_k_left hB hji]
    have := hd j i hji
    have h0 : cutDeg o j i = 0 := (cutDeg_eq_zero_iff hjk).2 (h j hji).1
    rw [fstep, if_pos rfl, Function.update_self, Function.update_of_ne hjk]; omega
  by_cases hj : j = k
  · subst hj
    have hij' : 0 < B j i := by rw [mutate_apply_k_right] at hij; rw [hB i j]; omega
    rw [cutDeg_mutMinus_k_right hB h hij', hd j i hij']
    rw [fstep, if_neg hi, if_pos rfl, Function.update_self, Function.update_of_ne hi]; ring
  rw [cutDeg_mutMinus_of_ne o hi hj]
  simp only [Function.update_of_ne hi, Function.update_of_ne hj]
  by_cases h0 : 0 < B i j
  · rw [hd i j h0]; rw [fstep, if_neg hi, if_neg hj, if_pos h0]
  · obtain ⟨a, b⟩ := path_of_mutate_pos hi hj (not_lt.1 h0) hij
    rw [h.cutDeg_path hB a b, hd i k a, hd k j b]
    rw [fstep, if_neg hi, if_neg hj, if_neg h0]; ring

/-! ### Legal signs -/

/-- **A plus move is available exactly when every outgoing degree is zero** (in the totally proper
class). -/
lemma exists_plusAt {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (hΛ : InLambda B o)
    {k : Fin n} (hout : ∀ j, 0 < B k j → cutDeg o k j = 0) :
    ∃ o₁, LWEquiv B o o₁ ∧ PlusAt B o₁ k := by
  obtain ⟨o₁, h1, h2⟩ := (properAt_iff_not_cut_cut hB hΛ k).2
    (fun a b _ hb hc => by rw [hout b hb] at hc; exact absurd hc.2 (by norm_num))
  refine ⟨o₁, h1, ?_⟩
  rcases (isProperAt_iff_plusAt_or_minusAt hB o₁ k).1 h2 with hp | hm
  · exact hp
  · intro v hv
    have := (lwEquiv_iff_cutDeg hB).1 h1 k v hv
    rw [hout v hv, eq_comm, cutDeg_eq_zero_iff (ne_of_pos hB hv)] at this
    exact ⟨this, fun u hu hku => absurd (hm u hu).1 (by omega)⟩

/-- **A minus move is available exactly when every incoming degree is zero.** -/
lemma exists_minusAt {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (hΛ : InLambda B o)
    {k : Fin n} (hin : ∀ i, 0 < B i k → cutDeg o i k = 0) :
    ∃ o₁, LWEquiv B o o₁ ∧ MinusAt B o₁ k := by
  obtain ⟨o₁, h1, h2⟩ := (properAt_iff_not_cut_cut hB hΛ k).2
    (fun a b ha _ hc => by rw [hin a ha] at hc; exact absurd hc.1 (by norm_num))
  refine ⟨o₁, h1, ?_⟩
  rcases (isProperAt_iff_plusAt_or_minusAt hB o₁ k).1 h2 with hp | hm
  · intro u hu
    have := (lwEquiv_iff_cutDeg hB).1 h1 u k hu
    rw [hin u hu, eq_comm, cutDeg_eq_zero_iff (ne_of_pos hB hu)] at this
    exact ⟨this, fun v hv hvk => absurd (hp v hv).1 (by omega)⟩
  · exact hm

/-! ### The difference system of a word -/

/-- Edge constraints: every arrow has degree `0` or `1`. -/
def EdgeOK (B : Mat n) (g : Fin n → Fin n → ℤ) (p : Fin n → ℤ) : Prop :=
  ∀ i j, 0 < B i j → 0 ≤ g i j + p j - p i ∧ g i j + p j - p i ≤ 1

/-- Endpoint constraints: every two-path `i → k → j` has total degree at most one. -/
def EndOK (B : Mat n) (g : Fin n → Fin n → ℤ) (p : Fin n → ℤ) : Prop :=
  ∀ i k j, 0 < B i k → 0 < B k j → g i k + p k - p i + (g k j + p j - p k) ≤ 1

/-- **The difference system of a word** [P10-PROOF]: `Sol B g ks p` says that the initial heights
`p` extend to an integral solution: at each mutation at `k` a fresh height `y` with
`p_k ≤ y ≤ p_k + 1`, the formal degrees `g` propagated by `fstep`, all degrees in `{0,1}` at all
times, and the two-path constraints at the end. -/
def Sol : Mat n → (Fin n → Fin n → ℤ) → List (Fin n) → (Fin n → ℤ) → Prop
  | B, g, [], p => EdgeOK B g p ∧ EndOK B g p
  | B, g, k :: ks, p => EdgeOK B g p ∧ ∃ y : ℤ, p k ≤ y ∧ y ≤ p k + 1 ∧
      Sol (mutate k B) (fstep B k g) ks (Function.update p k y)

lemma Sol.edgeOK {B : Mat n} {g : Fin n → Fin n → ℤ} {ks : List (Fin n)} {p : Fin n → ℤ}
    (h : Sol B g ks p) : EdgeOK B g p := by
  cases ks with
  | nil => exact h.1
  | cons k ks => exact h.1

lemma HasDeg.edgeOK {B : Mat n} {o : Equiv.Perm (Fin n)} {g p} (h : HasDeg B o g p) :
    EdgeOK B g p := fun i j hij => by
  rw [← h i j hij]; rcases cutDeg_mem o i j with e | e <;> rw [e] <;> norm_num

lemma TotallyProper.of_lwEquiv {B : Mat n} {o o' : Equiv.Perm (Fin n)} (h : TotallyProper B o)
    (he : LWEquiv B o o') : TotallyProper B o' :=
  h.of_pmClass (PMClass.of_wEquiv he.wEquiv)

/-- **Realizations of a word are the integral solutions of its difference system**
[P10-PROOF, Proposition]: for an order `o` in the totally proper class with degrees `g + δp`, the
word `ks` has a run from `o` ending in a linearly proper order iff `p` extends to a solution. -/
theorem run_iff_sol : ∀ (ks : List (Fin n)) {B : Mat n} (_ : IsSkew B) {o : Equiv.Perm (Fin n)}
    (_ : TotallyProper B o) {g : Fin n → Fin n → ℤ} {p : Fin n → ℤ} (_ : HasDeg B o g p),
    (∃ o', LRun B o ks o' ∧ LinProper (mutateSeq ks B) o') ↔ Sol B g ks p
  | [], B, hB, o, ho, g, p, hd => by
    have hΛ := fn_cor_14_10 hB ho
    have hend : LinProper B o ↔ EndOK B g p := by
      rw [linProper_iff_not_cut_cut hB hΛ]
      constructor
      · intro h i k j hi hj
        have := h i k j hi hj
        rw [← hd i k hi, ← hd k j hj]
        rcases cutDeg_mem o i k with a | a <;> rcases cutDeg_mem o k j with b | b <;>
          simp_all
      · intro h x y z hx hz hc
        have := h x y z hx hz
        rw [← hd x y hx, ← hd y z hz, hc.1, hc.2] at this; norm_num at this
    constructor
    · rintro ⟨o', hr, hlp⟩
      cases hr with
      | nil hw => exact ⟨hd.edgeOK, hend.1 (hlp.of_lwEquiv hB (hw.symm hB))⟩
    · rintro ⟨-, he⟩
      exact ⟨o, .nil (LWEquiv.refl B o), hend.2 he⟩
  | k :: ks, B, hB, o, ho, g, p, hd => by
    have hΛ := fn_cor_14_10 hB ho
    have hB' := mutate_isSkew (k := k) hB
    constructor
    · rintro ⟨o', hr, hlp⟩
      cases hr with
      | cons hw hs hr =>
        rename_i o₁ o₂
        have hd1 := hd.of_lwEquiv hB hw
        have ho2 : TotallyProper (mutate k B) o₂ :=
          TotallyProper.of_pmClass (TotallyProper.of_lwEquiv ho hw) (hs.pmClass hB)
        refine ⟨hd.edgeOK, ?_⟩
        cases hs with
        | plus h =>
          refine ⟨p k, le_refl _, by omega, ?_⟩
          rw [Function.update_eq_self]
          exact (run_iff_sol ks hB' ho2 (hasDeg_mutPlus hB h hd1)).1 ⟨o', hr, hlp⟩
        | minus h =>
          refine ⟨p k + 1, by omega, le_refl _, ?_⟩
          exact (run_iff_sol ks hB' ho2 (hasDeg_mutMinus hB h hd1)).1 ⟨o', hr, hlp⟩
    · rintro ⟨-, y, hy1, hy2, hs⟩
      have hE := hs.edgeOK
      rcases (show y = p k ∨ y = p k + 1 by omega) with rfl | rfl
      · rw [Function.update_eq_self] at hs hE
        have hout : ∀ j, 0 < B k j → cutDeg o k j = 0 := by
          intro j hj
          have hjk : 0 < mutate k B j k := by rw [mutate_apply_k_right, hB k j]; omega
          have := (hE j k hjk).1
          have hjne : j ≠ k := (ne_of_pos hB hj).symm
          rw [fstep, if_neg hjne, if_pos rfl] at this
          have e := hd k j hj
          have := cutDeg_mem o k j
          omega
        obtain ⟨o₁, h1, hp⟩ := exists_plusAt hB hΛ hout
        have ho2 : TotallyProper (mutate k B) (mutPlus B o₁ k) :=
          TotallyProper.of_pmClass (TotallyProper.of_lwEquiv ho h1) ((LStep.plus hp).pmClass hB)
        obtain ⟨o', hr, hlp⟩ :=
          (run_iff_sol ks hB' ho2 (hasDeg_mutPlus hB hp (hd.of_lwEquiv hB h1))).2 hs
        exact ⟨o', .cons h1 (.plus hp) hr, hlp⟩
      · have hin : ∀ i, 0 < B i k → cutDeg o i k = 0 := by
          intro i hi
          have hik : 0 < mutate k B k i := by rw [mutate_apply_k_left, hB i k]; omega
          have := (hE k i hik).1
          have hine : i ≠ k := ne_of_pos hB hi
          rw [fstep, if_pos rfl, Function.update_self, Function.update_of_ne hine] at this
          have e := hd i k hi
          have := cutDeg_mem o i k
          omega
        obtain ⟨o₁, h1, hm⟩ := exists_minusAt hB hΛ hin
        have ho2 : TotallyProper (mutate k B) (mutMinus B o₁ k) :=
          TotallyProper.of_pmClass (TotallyProper.of_lwEquiv ho h1) ((LStep.minus hm).pmClass hB)
        obtain ⟨o', hr, hlp⟩ :=
          (run_iff_sol ks hB' ho2 (hasDeg_mutMinus hB hm (hd.of_lwEquiv hB h1))).2 hs
        exact ⟨o', .cons h1 (.minus hm) hr, hlp⟩

/-- **TLP in terms of the difference systems**: an order of the totally proper class with degrees
`g + δp` is TLP iff `p` extends to a solution of the system of every word. -/
theorem tlp_iff_sol {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (ho : TotallyProper B o)
    {g : Fin n → Fin n → ℤ} {p : Fin n → ℤ} (hd : HasDeg B o g p) :
    TLP B o ↔ ∀ ks, Sol B g ks p := by
  constructor
  · intro h ks; exact (run_iff_sol ks hB ho hd).1 (h.2 ks)
  · intro h
    refine ⟨?_, fun ks => (run_iff_sol ks hB ho hd).2 (h ks)⟩
    obtain ⟨o', hr, hlp⟩ := (run_iff_sol [] hB ho hd).2 (h [])
    cases hr with
    | nil hw => exact hlp.of_lwEquiv hB (hw.symm hB)

/-! ### Heights of the orders of the cyclic class -/

/-- Heights and potentials: `IsHeight B o₀ o p ↔ IsPot B o₀ o (-p)`. -/
lemma isHeight_iff_isPot {B : Mat n} (hB : IsSkew B) {o₀ o : Equiv.Perm (Fin n)} {p : Fin n → ℤ} :
    IsHeight B o₀ o p ↔ IsPot B o₀ o (-p) := by
  constructor
  · intro h v w hvw
    simp only [Pi.neg_apply]
    rcases lt_or_gt_of_ne hvw with hlt | hlt
    · have hwv : 0 < B w v := by rw [hB v w]; omega
      rw [eta_anti hB o w v, eta_anti hB o₀ w v, eta_eq_cutDeg hwv, eta_eq_cutDeg hwv,
        h w v hwv]
      ring
    · rw [eta_eq_cutDeg hlt, eta_eq_cutDeg hlt, h v w hlt]; ring
  · intro h i j hij
    have := h i j hij.ne'
    rw [eta_eq_cutDeg hij, eta_eq_cutDeg hij] at this
    simp only [Pi.neg_apply] at this
    linarith

/-- Every order of the cyclic class of `o₀` has heights relative to `o₀`. -/
lemma exists_isHeight {B : Mat n} (hB : IsSkew B) {o₀ o : Equiv.Perm (Fin n)} (h : WEquiv B o₀ o) :
    ∃ p, IsHeight B o₀ o p := by
  obtain ⟨g, hg⟩ := h.exists_pot hB
  exact ⟨-g, (isHeight_iff_isPot hB).2 (by rw [neg_neg]; exact hg)⟩

lemma IsHeight.wEquiv {B : Mat n} (hB : IsSkew B) {o₀ o : Equiv.Perm (Fin n)} {p : Fin n → ℤ}
    (h : IsHeight B o₀ o p) : WEquiv B o₀ o :=
  wEquiv_of_pot hB ((isHeight_iff_isPot hB).1 h)

lemma IsHeight.totallyProper {B : Mat n} (hB : IsSkew B) {o₀ o : Equiv.Perm (Fin n)}
    {p : Fin n → ℤ} (h0 : TotallyProper B o₀) (h : IsHeight B o₀ o p) : TotallyProper B o :=
  h0.of_pmClass (PMClass.of_wEquiv (h.wEquiv hB))

/-- **Every height vector with degrees in `{0,1}` is realized by an order** of the cyclic class
[P10-PROOF: "Conversely if all these numbers are in {0,1} they give an order"]. -/
theorem exists_order_of_height {B : Mat n} (hB : IsSkew B) {o₀ : Equiv.Perm (Fin n)}
    (h0 : InLambda B o₀) {p : Fin n → ℤ} (hE : EdgeOK B (cutDeg o₀) p) :
    ∃ o, IsHeight B o₀ o p := by
  set d : Fin n → Fin n → ℤ := fun i j => cutDeg o₀ i j + p j - p i
  have hsd : ∀ v w, B v w ≠ 0 → sdeg B d v w = eta B o₀ v w + (p w - p v) := by
    intro v w hvw
    rcases lt_or_gt_of_ne hvw with hlt | hlt
    · have hwv : 0 < B w v := by rw [hB v w]; omega
      have : ¬ 0 < B v w := by omega
      simp only [sdeg, if_neg this, if_pos hlt, d]
      rw [eta_anti hB o₀ w v, eta_eq_cutDeg hwv]; ring
    · simp only [sdeg, if_pos hlt, d]; rw [eta_eq_cutDeg hlt]; ring
  refine exists_order_of_prescribed hB d (fun i j hij => ?_) (fun ℓ w hw => ?_)
  · have := hE i j hij; simp only [d]; omega
  · rw [Finset.sum_congr rfl (fun i _ => hsd _ _ (hw.adj i)), Finset.sum_add_distrib,
      ← prescribedWind_eta h0 ℓ w hw]
    have := sum_coboundary_cycle w p
    have e : ∑ i, (p (w (finRotate ℓ i)) - p (w i)) = 0 := by
      rw [Finset.sum_sub_distrib] at this ⊢; linarith
    rw [e, add_zero]

/-- **TLP in terms of heights**: for a reference order `o₀` of the totally proper class and an
order `o` with heights `p`, `o` is TLP iff `p` solves the system of every word. -/
theorem tlp_iff_sol_height {B : Mat n} (hB : IsSkew B) {o₀ o : Equiv.Perm (Fin n)}
    (h0 : TotallyProper B o₀) {p : Fin n → ℤ} (hp : IsHeight B o₀ o p) :
    TLP B o ↔ ∀ ks, Sol B (cutDeg o₀) ks p :=
  tlp_iff_sol hB (hp.totallyProper hB h0) hp

/-! ### Closure under pointwise minimum and maximum -/

lemma EdgeOK.inf {B : Mat n} {g : Fin n → Fin n → ℤ} {p q : Fin n → ℤ} (hp : EdgeOK B g p)
    (hq : EdgeOK B g q) : EdgeOK B g (p ⊓ q) := fun i j hij => by
  have a := hp i j hij; have b := hq i j hij
  simp only [Pi.inf_apply]; omega

lemma EdgeOK.sup {B : Mat n} {g : Fin n → Fin n → ℤ} {p q : Fin n → ℤ} (hp : EdgeOK B g p)
    (hq : EdgeOK B g q) : EdgeOK B g (p ⊔ q) := fun i j hij => by
  have a := hp i j hij; have b := hq i j hij
  simp only [Pi.sup_apply]; omega

lemma EndOK.inf {B : Mat n} {g : Fin n → Fin n → ℤ} {p q : Fin n → ℤ} (hp : EndOK B g p)
    (hq : EndOK B g q) : EndOK B g (p ⊓ q) := fun i k j hi hj => by
  have a := hp i k j hi hj; have b := hq i k j hi hj
  simp only [Pi.inf_apply]; omega

lemma EndOK.sup {B : Mat n} {g : Fin n → Fin n → ℤ} {p q : Fin n → ℤ} (hp : EndOK B g p)
    (hq : EndOK B g q) : EndOK B g (p ⊔ q) := fun i k j hi hj => by
  have a := hp i k j hi hj; have b := hq i k j hi hj
  simp only [Pi.sup_apply]; omega

lemma update_inf (p q : Fin n → ℤ) (k : Fin n) (y z : ℤ) :
    Function.update p k y ⊓ Function.update q k z = Function.update (p ⊓ q) k (min y z) := by
  funext v
  by_cases hv : v = k
  · subst hv; simp
  · simp [Function.update_of_ne hv]

lemma update_sup (p q : Fin n → ℤ) (k : Fin n) (y z : ℤ) :
    Function.update p k y ⊔ Function.update q k z = Function.update (p ⊔ q) k (max y z) := by
  funext v
  by_cases hv : v = k
  · subst hv; simp
  · simp [Function.update_of_ne hv]

/-- The solutions of the system of a word are closed under pointwise minimum. -/
theorem Sol.inf : ∀ {ks : List (Fin n)} {B : Mat n} {g : Fin n → Fin n → ℤ} {p q : Fin n → ℤ},
    Sol B g ks p → Sol B g ks q → Sol B g ks (p ⊓ q)
  | [], _, _, _, _, hp, hq => ⟨hp.1.inf hq.1, hp.2.inf hq.2⟩
  | k :: ks, B, g, p, q, ⟨hp1, y, hy1, hy2, hp⟩, ⟨hq1, z, hz1, hz2, hq⟩ => by
    refine ⟨hp1.inf hq1, min y z, by simp only [Pi.inf_apply]; omega,
      by simp only [Pi.inf_apply]; omega, ?_⟩
    rw [← update_inf]; exact Sol.inf hp hq

/-- The solutions of the system of a word are closed under pointwise maximum. -/
theorem Sol.sup : ∀ {ks : List (Fin n)} {B : Mat n} {g : Fin n → Fin n → ℤ} {p q : Fin n → ℤ},
    Sol B g ks p → Sol B g ks q → Sol B g ks (p ⊔ q)
  | [], _, _, _, _, hp, hq => ⟨hp.1.sup hq.1, hp.2.sup hq.2⟩
  | k :: ks, B, g, p, q, ⟨hp1, y, hy1, hy2, hp⟩, ⟨hq1, z, hz1, hz2, hq⟩ => by
    refine ⟨hp1.sup hq1, max y z, by simp only [Pi.sup_apply]; omega,
      by simp only [Pi.sup_apply]; omega, ?_⟩
    rw [← update_sup]; exact Sol.sup hp hq

/-- **The TLP classes are closed under pointwise minimum of heights** [P10-RESULTS, item 5]: if `o₁`
and `o₂` are TLP with heights `p₁`, `p₂` relative to a reference `o₀` of the totally proper class,
then the heights `min(p₁, p₂)` belong to a TLP order. -/
theorem tlp_inf {B : Mat n} (hB : IsSkew B) {o₀ o₁ o₂ : Equiv.Perm (Fin n)}
    (h0 : TotallyProper B o₀) {p₁ p₂ : Fin n → ℤ} (hp₁ : IsHeight B o₀ o₁ p₁)
    (hp₂ : IsHeight B o₀ o₂ p₂) (h₁ : TLP B o₁) (h₂ : TLP B o₂) :
    ∃ o, IsHeight B o₀ o (p₁ ⊓ p₂) ∧ TLP B o := by
  have s₁ := (tlp_iff_sol_height hB h0 hp₁).1 h₁
  have s₂ := (tlp_iff_sol_height hB h0 hp₂).1 h₂
  obtain ⟨o, ho⟩ := exists_order_of_height hB (fn_cor_14_10 hB h0)
    (hp₁.edgeOK.inf hp₂.edgeOK)
  exact ⟨o, ho, (tlp_iff_sol_height hB h0 ho).2 fun ks => (s₁ ks).inf (s₂ ks)⟩

/-- **The TLP classes are closed under pointwise maximum of heights** [P10-RESULTS, item 5]. -/
theorem tlp_sup {B : Mat n} (hB : IsSkew B) {o₀ o₁ o₂ : Equiv.Perm (Fin n)}
    (h0 : TotallyProper B o₀) {p₁ p₂ : Fin n → ℤ} (hp₁ : IsHeight B o₀ o₁ p₁)
    (hp₂ : IsHeight B o₀ o₂ p₂) (h₁ : TLP B o₁) (h₂ : TLP B o₂) :
    ∃ o, IsHeight B o₀ o (p₁ ⊔ p₂) ∧ TLP B o := by
  have s₁ := (tlp_iff_sol_height hB h0 hp₁).1 h₁
  have s₂ := (tlp_iff_sol_height hB h0 hp₂).1 h₂
  obtain ⟨o, ho⟩ := exists_order_of_height hB (fn_cor_14_10 hB h0)
    (hp₁.edgeOK.sup hp₂.edgeOK)
  exact ⟨o, ho, (tlp_iff_sol_height hB h0 ho).2 fun ks => (s₁ ks).sup (s₂ ks)⟩

/-! ### The projected bounds: elimination of the fresh heights -/

/-- `p` satisfies every difference constraint `p i - p j ≤ c`, `(i, j, c) ∈ C`. -/
def SatAll (C : List (Fin n × Fin n × ℤ)) (p : Fin n → ℤ) : Prop :=
  ∀ c ∈ C, p c.1 - p c.2.1 ≤ c.2.2

lemma satAll_append {C C' : List (Fin n × Fin n × ℤ)} {p : Fin n → ℤ} :
    SatAll (C ++ C') p ↔ SatAll C p ∧ SatAll C' p := by
  simp only [SatAll, List.mem_append, or_imp, forall_and]

/-- The edge constraints as a list. -/
def edgeCons (B : Mat n) (g : Fin n → Fin n → ℤ) : List (Fin n × Fin n × ℤ) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    if 0 < B i j then [(i, j, g i j), (j, i, 1 - g i j)] else []

/-- The endpoint constraints as a list. -/
def endCons (B : Mat n) (g : Fin n → Fin n → ℤ) : List (Fin n × Fin n × ℤ) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun k =>
    (List.finRange n).flatMap fun j =>
      if 0 < B i k ∧ 0 < B k j then [(j, i, 1 - g i k - g k j)] else []

lemma satAll_edgeCons {B : Mat n} {g : Fin n → Fin n → ℤ} {p : Fin n → ℤ} :
    SatAll (edgeCons B g) p ↔ EdgeOK B g p := by
  constructor
  · intro h i j hij
    have mem : ∀ c ∈ (if 0 < B i j then [(i, j, g i j), (j, i, 1 - g i j)] else []),
        c ∈ edgeCons B g := fun c hc =>
      List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_flatMap.2 ⟨j, List.mem_finRange j, hc⟩⟩
    have h1 := h _ (mem (i, j, g i j) (by rw [if_pos hij]; simp))
    have h2 := h _ (mem (j, i, 1 - g i j) (by rw [if_pos hij]; simp))
    simp only at h1 h2
    constructor <;> omega
  · intro h c hc
    obtain ⟨i, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨j, -, hc⟩ := List.mem_flatMap.1 hc
    split_ifs at hc with hij
    · have := h i j hij
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp only <;> omega
    · simp at hc

lemma satAll_endCons {B : Mat n} {g : Fin n → Fin n → ℤ} {p : Fin n → ℤ} :
    SatAll (endCons B g) p ↔ EndOK B g p := by
  constructor
  · intro h i k j hi hj
    have := h (j, i, 1 - g i k - g k j) (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
      List.mem_flatMap.2 ⟨k, List.mem_finRange k, List.mem_flatMap.2 ⟨j, List.mem_finRange j,
        by rw [if_pos ⟨hi, hj⟩]; simp⟩⟩⟩)
    simp only at this; omega
  · intro h c hc
    obtain ⟨i, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨k, -, hc⟩ := List.mem_flatMap.1 hc
    obtain ⟨j, -, hc⟩ := List.mem_flatMap.1 hc
    split_ifs at hc with hik
    · have := h i k j hik.1 hik.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; simp only; omega
    · simp at hc

/-- **Fourier–Motzkin elimination** of the fresh height at `k`: the constraints `p_a - y ≤ c`
(lower bounds on `y`) are combined with `y ≤ p_k + 1` and with the constraints `y - p_b ≤ c'`
(upper bounds); constraints not involving `y` from below are kept, with `y` read as `p_k` (valid
because `p_k ≤ y`). -/
def elimK (k : Fin n) (C : List (Fin n × Fin n × ℤ)) : List (Fin n × Fin n × ℤ) :=
  C.filter (fun c => c.2.1 ≠ k ∨ c.1 = k) ++
    (C.filter (fun c => c.2.1 = k ∧ c.1 ≠ k)).map (fun a => (a.1, k, a.2.2 + 1)) ++
    (C.filter (fun c => c.2.1 = k ∧ c.1 ≠ k)).flatMap (fun a =>
      (C.filter (fun c => c.1 = k ∧ c.2.1 ≠ k)).map (fun b => (a.1, b.2.1, a.2.2 + b.2.2)))

lemma foldr_max_spec {α : Type*} (l : List α) (f : α → ℤ) (b : ℤ) :
    b ≤ l.foldr (fun a m => max m (f a)) b ∧ (∀ a ∈ l, f a ≤ l.foldr (fun a m => max m (f a)) b) ∧
      (l.foldr (fun a m => max m (f a)) b = b ∨ ∃ a ∈ l, l.foldr (fun a m => max m (f a)) b = f a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    set m := l.foldr (fun a m => max m (f a)) b
    refine ⟨le_trans h1 (le_max_left _ _), ⟨le_max_right _ _, fun x hx => le_trans (h2 x hx)
      (le_max_left _ _)⟩, ?_⟩
    rcases le_total m (f a) with h | h
    · right; left; exact max_eq_right h
    · rw [max_eq_left h]
      rcases h3 with h3 | ⟨x, hx, h3⟩
      · left; exact h3
      · right; right; exact ⟨x, hx, h3⟩

/-- **Elimination is exact**: the heights `p` extend by an integer `y ∈ [p_k, p_k + 1]` at `k` to a
solution of `C` iff `p` satisfies the eliminated constraints. -/
theorem elimK_iff (k : Fin n) (C : List (Fin n × Fin n × ℤ)) (p : Fin n → ℤ) :
    (∃ y, p k ≤ y ∧ y ≤ p k + 1 ∧ SatAll C (Function.update p k y)) ↔ SatAll (elimK k C) p := by
  have upd : ∀ y (a : Fin n), Function.update p k y a = if a = k then y else p a := fun y a => by
    rw [Function.update_apply]
  constructor
  · rintro ⟨y, h1, h2, hs⟩ c hc
    simp only [elimK, List.mem_append, List.mem_filter, List.mem_map, List.mem_flatMap,
      decide_eq_true_eq] at hc
    rcases hc with (⟨hc, hk⟩ | ⟨a, ⟨ha, hak⟩, rfl⟩) | ⟨a, ⟨ha, hak⟩, b, ⟨hb, hbk⟩, rfl⟩
    · have := hs c hc
      rw [upd, upd] at this
      by_cases e1 : c.1 = k <;> by_cases e2 : c.2.1 = k
      · rw [if_pos e1, if_pos e2] at this; rw [e1, e2]; omega
      · rw [if_pos e1, if_neg e2] at this; rw [e1]; omega
      · exact absurd e2 (by tauto)
      · rw [if_neg e1, if_neg e2] at this; exact this
    · have := hs a ha
      rw [upd, upd, if_pos hak.1, if_neg hak.2] at this
      simp only; omega
    · have h3 := hs a ha; have h4 := hs b hb
      rw [upd, upd, if_pos hak.1, if_neg hak.2] at h3
      rw [upd, upd, if_pos hbk.1, if_neg hbk.2] at h4
      simp only; omega
  · intro h
    set lows := C.filter (fun c => c.2.1 = k ∧ c.1 ≠ k) with hlows
    obtain ⟨hy1, hy2, hy3⟩ := foldr_max_spec lows (fun a => p a.1 - a.2.2) (p k)
    set y := lows.foldr (fun a m => max m (p a.1 - a.2.2)) (p k) with hy
    have hK1 : ∀ c ∈ C, (c.2.1 ≠ k ∨ c.1 = k) → p c.1 - p c.2.1 ≤ c.2.2 := fun c hc hk =>
      h c (by simp only [elimK, List.mem_append, List.mem_filter, decide_eq_true_eq]
              exact Or.inl (Or.inl ⟨hc, hk⟩))
    have hK2 : ∀ a ∈ lows, p a.1 - p k ≤ a.2.2 + 1 := fun a ha =>
      h (a.1, k, a.2.2 + 1) (by
        simp only [elimK, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨a, ha, rfl⟩))
    have hK3 : ∀ a ∈ lows, ∀ b ∈ C, b.1 = k → b.2.1 ≠ k → p a.1 - p b.2.1 ≤ a.2.2 + b.2.2 :=
      fun a ha b hb hb1 hb2 => h (a.1, b.2.1, a.2.2 + b.2.2) (by
        simp only [elimK, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        have ha' : a ∈ C ∧ a.2.1 = k ∧ a.1 ≠ k := by
          rw [hlows, List.mem_filter, decide_eq_true_eq] at ha; exact ha
        exact Or.inr ⟨a, ha', b, ⟨hb, hb1, hb2⟩, rfl⟩)
    refine ⟨y, hy1, ?_, fun c hc => ?_⟩
    · rcases hy3 with e | ⟨a, ha, e⟩
      · rw [e]; omega
      · rw [e]; have := hK2 a ha; omega
    · rw [upd, upd]
      by_cases e1 : c.1 = k <;> by_cases e2 : c.2.1 = k
      · rw [if_pos e1, if_pos e2]
        have := hK1 c hc (Or.inr e1); rw [e1, e2] at this; omega
      · rw [if_pos e1, if_neg e2]
        rcases hy3 with e | ⟨a, ha, e⟩
        · rw [e]; have := hK1 c hc (Or.inr e1); rw [e1] at this; exact this
        · rw [e]; have := hK3 a ha c hc e1 e2; omega
      · rw [if_neg e1, if_pos e2]
        have hlow : c ∈ lows := by
          rw [hlows, List.mem_filter, decide_eq_true_eq]; exact ⟨hc, e2, e1⟩
        have := hy2 c hlow; simp only at this; omega
      · rw [if_neg e1, if_neg e2]; exact hK1 c hc (Or.inl e2)

/-- **The constraint list of a word** (computable from the intermediate matrices): the edge
constraints at the start, then the eliminated constraints of the rest of the word. -/
def solCons : Mat n → (Fin n → Fin n → ℤ) → List (Fin n) → List (Fin n × Fin n × ℤ)
  | B, g, [] => edgeCons B g ++ endCons B g
  | B, g, k :: ks => edgeCons B g ++ elimK k (solCons (mutate k B) (fstep B k g) ks)

/-- **For a fixed word the realizing initial heights are exactly the integral solutions of a
difference system** [P10-PROOF, Proposition]: `Sol B g ks p ↔ p` satisfies the difference
constraints `solCons B g ks` (the projection of the full system to the initial heights). -/
theorem sol_iff_satAll : ∀ (ks : List (Fin n)) (B : Mat n) (g : Fin n → Fin n → ℤ)
    (p : Fin n → ℤ), Sol B g ks p ↔ SatAll (solCons B g ks) p
  | [], B, g, p => by
    simp only [Sol, solCons, satAll_append, satAll_edgeCons, satAll_endCons]
  | k :: ks, B, g, p => by
    simp only [Sol, solCons, satAll_append, satAll_edgeCons]
    rw [← elimK_iff]
    simp only [sol_iff_satAll ks]

/-- **The TLP classes form a difference polytope** [P10-PROOF, Proposition; P10-RESULTS item 5]:
for a TLP reference order `o₀`, there are bounds `D_ij ∈ ℤ ∪ {⊤}` such that an order with heights
`p` relative to `o₀` is TLP iff `p_i - p_j ≤ D_ij` for all `i, j`. (`D_ij` is the minimum over all
words of the projected bound of the word's difference system, `⊤` if no word bounds the pair.) -/
theorem tlp_diff_bounds {B : Mat n} (hB : IsSkew B) {o₀ : Equiv.Perm (Fin n)} (h0 : TLP B o₀) :
    ∃ D : Fin n → Fin n → WithTop ℤ, ∀ (o : Equiv.Perm (Fin n)) (p : Fin n → ℤ),
      IsHeight B o₀ o p → (TLP B o ↔ ∀ i j, ((p i - p j : ℤ) : WithTop ℤ) ≤ D i j) := by
  classical
  have hT0 := tlp_cyclic_totallyProper hB h0
  set g := cutDeg o₀
  have hz : IsHeight B o₀ o₀ 0 := fun i j _ => by simp
  have hsol0 := (tlp_iff_sol_height hB hT0 hz).1 h0
  set V : Fin n → Fin n → Set ℤ := fun i j => {v | ∃ ks, (i, j, v) ∈ solCons B g ks}
  have hV0 : ∀ i j, ∀ v ∈ V i j, 0 ≤ v := by
    rintro i j v ⟨ks, hks⟩
    have := (sol_iff_satAll ks B g 0).1 (hsol0 ks) _ hks
    simpa using this
  have hbdd : ∀ i j, BddBelow (V i j) := fun i j => ⟨0, fun v hv => hV0 i j v hv⟩
  refine ⟨fun i j => if (V i j).Nonempty then ((sInf (V i j) : ℤ) : WithTop ℤ) else ⊤,
    fun o p hp => ?_⟩
  rw [tlp_iff_sol_height hB hT0 hp]
  simp only [sol_iff_satAll]
  constructor
  · intro h i j
    split_ifs with hne
    · obtain ⟨ks, hks⟩ := Int.csInf_mem hne (hbdd i j)
      exact WithTop.coe_le_coe.2 (h ks _ hks)
    · exact le_top
  · intro h ks c hc
    have hv : c.2.2 ∈ V c.1 c.2.1 := ⟨ks, hc⟩
    have := h c.1 c.2.1
    rw [if_pos ⟨_, hv⟩, WithTop.coe_le_coe] at this
    exact le_trans this (csInf_le (hbdd _ _) hv)

/-- **At most `n(n-1)` test words suffice** [P10-PROOF, after the Proposition]: for a TLP reference
order `o₀` there are words `W i j` (one per ordered pair `i ≠ j`) such that an order with heights
`p` is TLP iff `p` solves the difference systems of these words. -/
theorem tlp_iff_test_words {B : Mat n} (hB : IsSkew B) {o₀ : Equiv.Perm (Fin n)}
    (h0 : TLP B o₀) :
    ∃ W : Fin n → Fin n → List (Fin n), ∀ (o : Equiv.Perm (Fin n)) (p : Fin n → ℤ),
      IsHeight B o₀ o p → (TLP B o ↔ ∀ i j, i ≠ j → Sol B (cutDeg o₀) (W i j) p) := by
  classical
  have hT0 := tlp_cyclic_totallyProper hB h0
  set g := cutDeg o₀
  have hz : IsHeight B o₀ o₀ 0 := fun i j _ => by simp
  have hsol0 := (tlp_iff_sol_height hB hT0 hz).1 h0
  set V : Fin n → Fin n → Set ℤ := fun i j => {v | ∃ ks, (i, j, v) ∈ solCons B g ks}
  have hV0 : ∀ i j, ∀ v ∈ V i j, 0 ≤ v := by
    rintro i j v ⟨ks, hks⟩
    have := (sol_iff_satAll ks B g 0).1 (hsol0 ks) _ hks
    simpa using this
  have hbdd : ∀ i j, BddBelow (V i j) := fun i j => ⟨0, fun v hv => hV0 i j v hv⟩
  have hW : ∀ i j, (V i j).Nonempty → ∃ ks, (i, j, sInf (V i j)) ∈ solCons B g ks :=
    fun i j hne => Int.csInf_mem hne (hbdd i j)
  set W : Fin n → Fin n → List (Fin n) :=
    fun i j => if h : (V i j).Nonempty then (hW i j h).choose else [] with hWdef
  have hWspec : ∀ i j (h : (V i j).Nonempty), (i, j, sInf (V i j)) ∈ solCons B g (W i j) := by
    intro i j h; simp only [hWdef, dif_pos h]; exact (hW i j h).choose_spec
  refine ⟨W, fun o p hp => ?_⟩
  rw [tlp_iff_sol_height hB hT0 hp]
  constructor
  · intro h i j _; exact h _
  · intro h ks
    rw [sol_iff_satAll]
    intro c hc
    have hv : c.2.2 ∈ V c.1 c.2.1 := ⟨ks, hc⟩
    by_cases hij : c.1 = c.2.1
    · rw [hij, sub_self]; exact hV0 _ _ _ hv
    · have hs := (sol_iff_satAll _ B g p).1 (h c.1 c.2.1 hij)
      have := hs _ (hWspec c.1 c.2.1 ⟨_, hv⟩)
      exact le_trans this (csInf_le (hbdd _ _) hv)

end QuiverMutation.TLP

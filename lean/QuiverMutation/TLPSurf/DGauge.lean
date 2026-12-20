import QuiverMutation.TLPSurf.DFlipMut

/-!
# Reference degrees of tagged triangulations (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Model and degrees":
"For the numbered representatives define `m(u,v) = min{s ∈ ℤ : u ≤ T^s v}`. Only `0,1,2` need be
tried. On every arrow `u → v`, (D1) equals `m(u,v) + p(v) - p(u)`."

* `mD n x y`: the bound (coordinatewise order on `(a, b)`, distinct tags incomparable at identical
  coordinates; `T(a, b) = (a + n, b + n)`).
* `cnt n s`: the number of periods in a shift `s ∈ {0, n, …, 4n}`.
* `mD_eq`: `mD x y = cnt t - cnt s` when the lifts `x + s ≤ y + t` and `x + s ≰ y + t - n`.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

variable (n) in
/-- **The bound of the pairwise test**: `min {r : x ≤ T^r y}` for numbered arcs (`0`, `1` or `2`). -/
def mD (x y : DArc) : ℤ :=
  if x.a ≤ y.a ∧ x.b ≤ y.b ∧ (x.a = y.a ∧ x.b = y.b → x.t = y.t) then 0
  else if x.a ≤ y.a + n ∧ x.b ≤ y.b + n then 1 else 2

variable (n) in
/-- The number of periods in a shift. -/
def cnt (s : ℕ) : ℤ :=
  if s = 0 then 0 else if s = n then 1 else if s = 2 * n then 2 else if s = 3 * n then 3 else 4

lemma cnt_cases (hn : 0 < n) {s : ℕ} (hs : Sh n s) :
    (s = 0 ∧ cnt n s = 0) ∨ (s = n ∧ cnt n s = 1) ∨ (s = 2 * n ∧ cnt n s = 2) ∨
      (s = 3 * n ∧ cnt n s = 3) ∨ (s = 4 * n ∧ cnt n s = 4) := by
  unfold Sh at hs; unfold cnt
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> omega

lemma mD_nonneg (x y : DArc) : 0 ≤ mD n x y := by unfold mD; split_ifs <;> norm_num

lemma mD_le_two (x y : DArc) : mD n x y ≤ 2 := by unfold mD; split_ifs <;> norm_num

lemma mD_self (x : DArc) : mD n x x = 0 := by unfold mD; simp

/-- `mD` from a pair of lifts with distinct numbered coordinates. -/
lemma mD_eq (hn : 0 < n) {x y : DArc} (hx : x.a < n) (hy : y.a < n) (hxb : x.b ≤ x.a + n)
    (hyb : y.b ≤ y.a + n) {s t : ℕ} (hs : Sh n s) (ht : Sh n t)
    (hne : ¬ (x.a = y.a ∧ x.b = y.b)) (h1 : x.a + s ≤ y.a + t) (h2 : x.b + s ≤ y.b + t)
    (h3 : ¬ (x.a + s + n ≤ y.a + t ∧ x.b + s + n ≤ y.b + t)) : mD n x y = cnt n t - cnt n s := by
  have htag : (x.a = y.a ∧ x.b = y.b → x.t = y.t) := fun h => absurd h hne
  have e : mD n x y = if x.a ≤ y.a ∧ x.b ≤ y.b then 0
      else if x.a ≤ y.a + n ∧ x.b ≤ y.b + n then 1 else 2 := by
    unfold mD
    by_cases c1 : x.a ≤ y.a ∧ x.b ≤ y.b
    · rw [if_pos ⟨c1.1, c1.2, htag⟩, if_pos c1]
    · rw [if_neg (fun h => c1 ⟨h.1, h.2.1⟩), if_neg c1]
  rw [e]
  rcases cnt_cases hn hs with ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ | ⟨rfl, e1⟩ <;>
  rcases cnt_cases hn ht with ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ | ⟨rfl, e2⟩ <;>
  simp only [e1, e2] <;> split_ifs <;> omega

/-- `mD` for arcs with distinct coordinates (tags irrelevant). -/
lemma mD_of_ne {x y : DArc} (hne : ¬ (x.a = y.a ∧ x.b = y.b)) :
    mD n x y = if x.a ≤ y.a ∧ x.b ≤ y.b then 0
      else if x.a ≤ y.a + n ∧ x.b ≤ y.b + n then 1 else 2 := by
  have htag : (x.a = y.a ∧ x.b = y.b → x.t = y.t) := fun h => absurd h hne
  unfold mD
  by_cases c1 : x.a ≤ y.a ∧ x.b ≤ y.b
  · rw [if_pos ⟨c1.1, c1.2, htag⟩, if_pos c1]
  · rw [if_neg (fun h => c1 ⟨h.1, h.2.1⟩), if_neg c1]

/-- The three values of `mD`, tag-free. -/
lemma mD_cases (x y : DArc) :
    (mD n x y = 0 ∧ x.a ≤ y.a ∧ x.b ≤ y.b) ∨
    (mD n x y = 1 ∧ (¬ (x.a ≤ y.a ∧ x.b ≤ y.b) ∨ (x.a = y.a ∧ x.b = y.b)) ∧
      x.a ≤ y.a + n ∧ x.b ≤ y.b + n) ∨
    (mD n x y = 2 ∧ ¬ (x.a ≤ y.a + n ∧ x.b ≤ y.b + n)) := by
  unfold mD
  split_ifs with h1 h2
  · exact Or.inl ⟨rfl, h1.1, h1.2.1⟩
  · refine Or.inr (Or.inl ⟨rfl, ?_, h2⟩)
    by_cases hc : x.a = y.a ∧ x.b = y.b
    · exact Or.inr hc
    · exact Or.inl (fun h => h1 ⟨h.1, h.2, fun e => absurd e hc⟩)
  · exact Or.inr (Or.inr ⟨rfl, h2⟩)

variable (n) in
/-- A numbered arc: `a < n`, `a < b ≤ a + n`. -/
def Num (x : DArc) : Prop := x.a < n ∧ x.a < x.b ∧ x.b ≤ x.a + n

variable (n) in
/-- **A lifted chain**: the lifts `X = (x.a + s, x.b + s)`, `Y = (y.a + t, y.b + t)` satisfy
`X ≤ Y ≤ X + n` (coordinatewise), `Y ≠ X` and `Y ≠ X + n`. -/
def LCh (x : DArc) (s : ℕ) (y : DArc) (t : ℕ) : Prop :=
  x.a + s ≤ y.a + t ∧ x.b + s ≤ y.b + t ∧ y.a + t ≤ x.a + s + n ∧ y.b + t ≤ x.b + s + n ∧
    ¬ (x.a + s = y.a + t ∧ x.b + s = y.b + t) ∧ ¬ (y.a + t = x.a + s + n ∧ y.b + t = x.b + s + n)

set_option maxHeartbeats 1000000 in
/-- **`mD` on a lifted chain** [P10-PROOF, type D: "on the displayed lifts the first two costs are
zero and the third one"]: `mD x y = cnt t - cnt s` and `mD y x = 1 + cnt s - cnt t`. -/
lemma mD_chain (hn : 0 < n) {x y : DArc} (hx : Num n x) (hy : Num n y) {s t : ℕ} (hs : Sh n s)
    (ht : Sh n t) (h : LCh n x s y t) :
    mD n x y = cnt n t - cnt n s ∧ mD n y x = 1 + cnt n s - cnt n t := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hne : ¬ (x.a = y.a ∧ x.b = y.b) := by
    rintro ⟨e1, e2⟩
    unfold Sh at hs ht
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega
  have hne' : ¬ (y.a = x.a ∧ y.b = x.b) := fun h => hne ⟨h.1.symm, h.2.symm⟩
  refine ⟨mD_eq hn hx1 hy1 hx3 hy3 hs ht hne h1 h2 (fun h => h6 ?_), ?_⟩
  · constructor <;> omega
  rw [mD_of_ne hne']
  rcases cnt_cases hn hs with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
  rcases cnt_cases hn ht with ⟨f0, f1⟩ | ⟨f0, f1⟩ | ⟨f0, f1⟩ | ⟨f0, f1⟩ | ⟨f0, f1⟩ <;>
  rw [e1, f1] <;> split_ifs <;> omega

/-! ### Gauge certificates (model independent) -/

/-- **A gauge certificate** for the move at `k` from reference degrees `g` (old matrix `B`) to `g'`:
in-neighbours `j → k` satisfy `g j k + g' k j = 1 + c`, out-neighbours `k → i` satisfy
`g k i + g' i k = -c`, and the reference degrees are additive along the two-paths through `k` (old
and new). Then the heights change by `q' k = q k + s + c` (`dstep_of_gcert`). -/
structure GCert {m : ℕ} (B : Mat m) (k : Fin m) (g g' : Fin m → Fin m → ℤ) (c : ℤ) : Prop where
  off : ∀ i j, i ≠ k → j ≠ k → g' i j = g i j
  ha : ∀ j, 0 < B j k → g j k + g' k j = 1 + c
  hb : ∀ i, 0 < B k i → g k i + g' i k = -c
  hd : ∀ i j, i ≠ k → j ≠ k → 0 < B i k → 0 < B k j → g i k + g k j = g i j
  hd' : ∀ i j, i ≠ k → j ≠ k → 0 < B k i → 0 < B j k → g' i k + g' k j = g i j

/-- The reverse move has the certificate `-1 - c`. -/
lemma GCert.inv {B : Mat m} (hB : IsSkew B) {k : Fin m} {g g' : Fin m → Fin m → ℤ} {c : ℤ}
    (h : GCert B k g g' c) : GCert (mutate k B) k g' g (-1 - c) where
  off i j hi hj := (h.off i j hi hj).symm
  ha j hj := by
    rw [mutate_apply_k_right] at hj
    have := hB j k
    have := h.hb j (by linarith)
    linarith
  hb i hi := by
    rw [mutate_apply_k_left] at hi
    have := hB i k
    have := h.ha i (by linarith)
    linarith
  hd i j hi hj h1 h2 := by
    rw [mutate_apply_k_right] at h1
    rw [mutate_apply_k_left] at h2
    have := hB i k; have := hB j k
    rw [h.off i j hi hj]
    exact h.hd' i j hi hj (by linarith) (by linarith)
  hd' i j hi hj h1 h2 := by
    rw [mutate_apply_k_left] at h1
    rw [mutate_apply_k_right] at h2
    have := hB i k; have := hB j k
    rw [h.off i j hi hj]
    exact h.hd i j hi hj (by linarith) (by linarith)

lemma pos_of_mutate {B : Mat m} {k i j : Fin m} (hi : i ≠ k) (hj : j ≠ k) (h : 0 < mutate k B i j)
    (h0 : ¬ 0 < B i j) : 0 < B i k ∧ 0 < B k j := by
  unfold mutate at h
  rw [if_neg (by tauto)] at h
  have p1 : 0 ≤ pos (-B i k) := le_max_right _ _
  have p2 : 0 ≤ pos (-B k j) := le_max_right _ _
  have p3 := mul_nonneg p1 p2
  by_contra hc
  have hz : pos (B i k) * pos (B k j) = 0 := by
    rcases not_and_or.1 hc with h1 | h1
    · rw [show pos (B i k) = 0 from max_eq_right (by linarith), zero_mul]
    · rw [show pos (B k j) = 0 from max_eq_right (by linarith), mul_zero]
  linarith

/-- **The degree update from a certificate**: the degrees after the move are the new reference
degrees with heights `q' = q` off `k` and `q' k = q k + s + c`. -/
theorem dstep_of_gcert {B : Mat m} (hB : IsSkew B) {k : Fin m} {g g' : Fin m → Fin m → ℤ} {c : ℤ}
    (h : GCert B k g g' c) (q : Fin m → ℤ) (s : ℤ) (i j : Fin m) (hij : 0 < mutate k B i j) :
    dstep B k (fun i j => g i j + q j - q i) s i j =
      g' i j + Function.update q k (q k + s + c) j - Function.update q k (q k + s + c) i := by
  unfold dstep
  by_cases hi : i = k
  · subst hi
    have hj : j ≠ i := by
      rintro rfl; rw [mutate_apply_k_left] at hij; have := hB j j; linarith
    rw [if_pos rfl, Function.update_self, Function.update_of_ne hj]
    rw [mutate_apply_k_left] at hij
    have := hB j i
    have := h.ha j (by linarith)
    linarith
  · rw [if_neg hi]
    by_cases hj : j = k
    · subst hj
      rw [if_pos rfl, Function.update_self, Function.update_of_ne hi]
      rw [mutate_apply_k_right] at hij
      have := hB i j
      have := h.hb i (by linarith)
      linarith
    · rw [if_neg hj, Function.update_of_ne hi, Function.update_of_ne hj]
      by_cases h0 : 0 < B i j
      · rw [if_pos h0, h.off i j hi hj]
      · rw [if_neg h0]
        obtain ⟨p1, p2⟩ := pos_of_mutate hi hj hij h0
        have := h.hd i j hi hj p1 p2
        rw [h.off i j hi hj]
        linarith

end QuiverMutation.TLP.Punctured

import QuiverMutation.TLPSurf.AnnCut

/-!
# Reference degrees under flips (TLPSURF4, affine A)

* `Sits p q c T i x`: the chord `x` carries the label `i` (`T i`, and for the cut also `(p, p+1)`).
* `AnnTri.nc`: the two copies of the cut never carry opposite arrows to the same label; hence
  `exists_arr` (an arrow of `annB` comes from a chord arrow) and `no_arr` (no chord arrow when
  `annB i j ≤ 0`).
* `gC`: the reference degree of a chord pair; `gP_eq_gC`.
* `WCert`: a weak gauge certificate (the composite condition only where an arrow appears or
  disappears); `WCert.inv`, `dstep_of_wcert`.
* **`wcert_aflip`**: every flip away from the cut has a certificate with constant `0` or `-1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {m : ℕ}

/-- The chord `x` carries the label `i`. -/
def Sits (p : ℕ) (c : Fin (m + 1)) (T : Fin (m + 1) → ℕ × ℕ) (i : Fin (m + 1)) (x : ℕ × ℕ) :
    Prop := x = T i ∨ (i = c ∧ x = (p, p + 1))

/-- The reference degree of a pair of chords. -/
noncomputable def gC (p : ℕ) (x y : ℕ × ℕ) : ℤ :=
  if IsBr p x then (if IsBr p y then 0 else 1)
  else if IsBr p y then 0 else (if y.1 < x.1 then 1 else 0)

lemma phi_pos_iff {E : ℕ × ℕ → Prop} {x y : ℕ × ℕ} (hx : x.1 < x.2) (hy : y.1 < y.2) :
    0 < phi E x y ↔ ArrE E x y := by
  unfold phi
  by_cases h : ArrE E x y
  · rw [ind_pos h, ind_neg (arrE_asymm hx hy h)]; simp [h]
  · rw [ind_neg h]; unfold ind; split_ifs <;> simp [h]

lemma phi_neg_iff {E : ℕ × ℕ → Prop} {x y : ℕ × ℕ} (hx : x.1 < x.2) (hy : y.1 < y.2) :
    phi E x y < 0 ↔ ArrE E y x := by
  rw [phi_anti, neg_lt_zero, phi_pos_iff hy hx]

lemma phi_bounds (E : ℕ × ℕ → Prop) (x y : ℕ × ℕ) : -1 ≤ phi E x y ∧ phi E x y ≤ 1 := by
  unfold phi ind; split_ifs <;> norm_num

section Tri

variable {p q : ℕ} {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
include hT

lemma AnnTri.no_cross_pair : ¬ (AE p q c T (0, p + 1) ∧ AE p q c T (p, p + q + 1)) := by
  rintro ⟨h1, h2⟩
  have := hT.noncross h1 h2
  have := hT.hp; have := hT.hq
  unfold Cross at *; simp only at *; omega

lemma AnnTri.sits_edge {i : Fin (m + 1)} {x : ℕ × ℕ} (h : Sits p c T i x) : AE p q c T x := by
  rcases h with rfl | ⟨-, rfl⟩
  · exact hT.edge' i
  · exact hT.edge_s2

lemma AnnTri.sits_lt {i : Fin (m + 1)} {x : ℕ × ℕ} (h : Sits p c T i x) : x.1 < x.2 :=
  (hT.edge_lt (hT.sits_edge h)).1

lemma AnnTri.sits_br {i : Fin (m + 1)} {x : ℕ × ℕ} (h : Sits p c T i x) :
    (IsBr p x ↔ IsBr p (T i)) ∧ (¬ IsBr p (T i) → x = T i) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact ⟨Iff.rfl, fun _ => rfl⟩
  · have := hT.br_cut
    refine ⟨⟨fun _ => this, fun _ => ?_⟩, fun h => absurd this h⟩
    unfold IsBr; simp only; have := hT.hq; omega

/-- **No cancellation at the cut.** -/
theorem AnnTri.nc {j : Fin (m + 1)} (hj : j ≠ c) :
    ¬ (0 < phi (AE p q c T) (0, p + q + 1) (T j) ∧ phi (AE p q c T) (p, p + 1) (T j) < 0) ∧
    ¬ (phi (AE p q c T) (0, p + q + 1) (T j) < 0 ∧ 0 < phi (AE p q c T) (p, p + 1) (T j)) := by
  have hl := hT.lt hj
  have hp := hT.hp; have hq := hT.hq
  have hnc := hT.no_cross_pair
  have l1 : (0, p + q + 1).1 < (0, p + q + 1).2 := by simp only; omega
  have l2 : (p, p + 1).1 < (p, p + 1).2 := by simp only; omega
  have lj : (T j).1 < (T j).2 := by omega
  rw [phi_pos_iff l1 lj, phi_neg_iff l2 lj, phi_neg_iff l1 lj, phi_pos_iff l2 lj]
  rcases hTj : T j with ⟨y1, y2⟩
  rw [hTj] at hl
  simp only at hl
  unfold ArrE
  simp only
  constructor
  · rintro ⟨h1 | ⟨e1, e2, e3⟩ | h1, h2 | ⟨f1, f2, f3⟩ | ⟨f1, f3⟩⟩ <;> try omega
    subst f1; subst e1
    exact hnc ⟨e3, f3⟩
  · rintro ⟨⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e3⟩, ⟨f1, f2, f3⟩ | ⟨f1, f2, f3⟩ | ⟨f1, f3⟩⟩ <;>
      try omega
    subst e1; subst f1
    exact hnc ⟨f3, e3⟩

end Tri

lemma sits_s2 {p : ℕ} {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} : Sits p c T c (p, p + 1) :=
  Or.inr ⟨rfl, rfl⟩

lemma sits_self {p : ℕ} {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (i : Fin (m + 1)) :
    Sits p c T i (T i) := Or.inl rfl

lemma sits_of_ne {p : ℕ} {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} {i : Fin (m + 1)}
    (hi : i ≠ c) {x : ℕ × ℕ} (h : Sits p c T i x) : x = T i := by
  rcases h with h | ⟨h, -⟩
  · exact h
  · exact absurd h hi

section Tri2

variable {p q : ℕ} {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
include hT

lemma AnnTri.sits_cut : Sits p c T c (0, p + q + 1) := Or.inl hT.cut.symm

/-- **An arrow of the matrix comes from an arrow between chords of the two labels.** -/
theorem AnnTri.exists_arr {i j : Fin (m + 1)} (h : 0 < annB p q c T i j) :
    ∃ x y, Sits p c T i x ∧ Sits p c T j y ∧ ArrE (AE p q c T) x y := by
  have l1 : (0, p + q + 1).1 < (0, p + q + 1).2 := by simp only; have := hT.hp; omega
  have l2 : (p, p + 1).1 < (p, p + 1).2 := by simp only; omega
  by_cases hi : i = c <;> by_cases hj : j = c
  · rw [hi, hj, annB_self] at h; exact absurd h (lt_irrefl 0)
  · rw [hi, annB_cut_row _ hj] at h
    have lj := hT.sits_lt (sits_self (p := p) (c := c) j)
    rw [hi]
    by_cases h1 : 0 < phi (AE p q c T) (0, p + q + 1) (T j)
    · exact ⟨_, _, hT.sits_cut, sits_self j, (phi_pos_iff l1 lj).1 h1⟩
    · have h2 : 0 < phi (AE p q c T) (p, p + 1) (T j) := by omega
      exact ⟨_, _, sits_s2, sits_self j, (phi_pos_iff l2 lj).1 h2⟩
  · rw [hj, annB_cut_col _ hi] at h
    have li := hT.sits_lt (sits_self (p := p) (c := c) i)
    rw [hj]
    by_cases h1 : 0 < phi (AE p q c T) (T i) (0, p + q + 1)
    · exact ⟨_, _, sits_self i, hT.sits_cut, (phi_pos_iff li l1).1 h1⟩
    · have h2 : 0 < phi (AE p q c T) (T i) (p, p + 1) := by omega
      exact ⟨_, _, sits_self i, sits_s2, (phi_pos_iff li l2).1 h2⟩
  · rw [annB_off _ hi hj] at h
    exact ⟨_, _, sits_self i, sits_self j,
      (phi_pos_iff (hT.sits_lt (sits_self i)) (hT.sits_lt (sits_self j))).1 h⟩

/-- **No chord arrow between two labels unless the matrix entry is positive.** -/
theorem AnnTri.no_arr {i j : Fin (m + 1)} (h : annB p q c T i j ≤ 0) {x y : ℕ × ℕ}
    (hx : Sits p c T i x) (hy : Sits p c T j y) : ¬ ArrE (AE p q c T) x y := by
  intro ha
  have lx := hT.sits_lt hx; have ly := hT.sits_lt hy
  have hp := hT.hp; have hq := hT.hq
  have l1 : (0, p + q + 1).1 < (0, p + q + 1).2 := by simp only; omega
  have l2 : (p, p + 1).1 < (p, p + 1).2 := by simp only; omega
  have hpos := (phi_pos_iff lx ly).2 ha
  by_cases hi : i = c <;> by_cases hj : j = c
  · rw [hi] at hx; rw [hj] at hy
    have ex : x = (0, p + q + 1) ∨ x = (p, p + 1) := by
      rcases hx with h | ⟨-, h⟩
      · rw [hT.cut] at h; exact Or.inl h
      · exact Or.inr h
    have ey : y = (0, p + q + 1) ∨ y = (p, p + 1) := by
      rcases hy with h | ⟨-, h⟩
      · rw [hT.cut] at h; exact Or.inl h
      · exact Or.inr h
    unfold ArrE at ha
    rcases ex with rfl | rfl <;> rcases ey with rfl | rfl <;> simp only at ha <;> omega
  · rw [hi] at h hx
    rw [annB_cut_row _ hj] at h
    rw [sits_of_ne hj hy] at hpos
    have nc := hT.nc hj
    have b1 := phi_bounds (AE p q c T) (0, p + q + 1) (T j)
    have b2 := phi_bounds (AE p q c T) (p, p + 1) (T j)
    rcases hx with hx | ⟨-, hx⟩
    · rw [hx, hT.cut] at hpos; omega
    · rw [hx] at hpos; omega
  · rw [hj] at h hy
    rw [annB_cut_col _ hi] at h
    rw [sits_of_ne hi hx] at hpos
    have nc := hT.nc hi
    rw [phi_anti _ (T i), phi_anti _ (T i)] at h
    rw [phi_anti] at hpos
    have b1 := phi_bounds (AE p q c T) (0, p + q + 1) (T i)
    have b2 := phi_bounds (AE p q c T) (p, p + 1) (T i)
    rcases hy with hy | ⟨-, hy⟩
    · rw [hy, hT.cut] at hpos; omega
    · rw [hy] at hpos; omega
  · rw [annB_off _ hi hj] at h
    rw [sits_of_ne hi hx, sits_of_ne hj hy] at hpos
    omega

/-- The reference degrees are those of any carrying chords. -/
theorem AnnTri.gP_eq_gC {i j : Fin (m + 1)} {x y : ℕ × ℕ} (hx : Sits p c T i x)
    (hy : Sits p c T j y) : gP p T i j = gC p x y := by
  obtain ⟨bx, ex⟩ := hT.sits_br hx
  obtain ⟨by', ey⟩ := hT.sits_br hy
  unfold gP gC
  by_cases hi : IsBr p (T i)
  · rw [if_pos hi, if_pos (bx.2 hi)]
    by_cases hj : IsBr p (T j)
    · rw [if_pos hj, if_pos (by'.2 hj)]
    · rw [if_neg hj, if_neg (fun h => hj (by'.1 h))]
  · rw [if_neg hi, if_neg (fun h => hi (bx.1 h))]
    by_cases hj : IsBr p (T j)
    · rw [if_pos hj, if_pos (by'.2 hj)]
    · rw [if_neg hj, if_neg (fun h => hj (by'.1 h)), ex hi, ey hj]

end Tri2

/-! ### Weak gauge certificates -/

/-- A weak gauge certificate for the mutation of `B` at `k`, from reference `g` to `g'` with
constant `c` (heights change by `s + c` at `k`). -/
structure WCert {n : ℕ} (B : Mat n) (k : Fin n) (g g' : Fin n → Fin n → ℤ) (c : ℤ) : Prop where
  off : ∀ i j, i ≠ k → j ≠ k → g' i j = g i j
  ha : ∀ j, 0 < B j k → g j k + g' k j = 1 + c
  hb : ∀ i, 0 < B k i → g k i + g' i k = -c
  hd : ∀ i j, i ≠ k → j ≠ k → 0 < B i k → 0 < B k j → ¬ 0 < B i j → 0 < mutate k B i j →
    g i k + g k j = g i j
  hd' : ∀ i j, i ≠ k → j ≠ k → 0 < B k i → 0 < B j k → ¬ 0 < mutate k B i j → 0 < B i j →
    g' i k + g' k j = g i j

lemma WCert.inv {n : ℕ} {B : Mat n} (hB : IsSkew B) {k : Fin n} {g g' : Fin n → Fin n → ℤ} {c : ℤ}
    (h : WCert B k g g' c) : WCert (mutate k B) k g' g (-1 - c) where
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
  hd i j hi hj h1 h2 h3 h4 := by
    rw [mutate_apply_k_right] at h1
    rw [mutate_apply_k_left] at h2
    rw [mutate_mutate] at h4
    have := hB i k; have := hB j k
    rw [h.off i j hi hj]
    exact h.hd' i j hi hj (by linarith) (by linarith) h3 h4
  hd' i j hi hj h1 h2 h3 h4 := by
    rw [mutate_apply_k_left] at h1
    rw [mutate_apply_k_right] at h2
    rw [mutate_mutate] at h3
    have := hB i k; have := hB j k
    rw [h.off i j hi hj]
    exact h.hd i j hi hj (by linarith) (by linarith) h3 h4

lemma pos_of_mutate' {n : ℕ} {B : Mat n} {k i j : Fin n} (hi : i ≠ k) (hj : j ≠ k)
    (h : 0 < mutate k B i j) (h0 : ¬ 0 < B i j) : 0 < B i k ∧ 0 < B k j := by
  unfold mutate at h
  rw [if_neg (by tauto)] at h
  have p1 : 0 ≤ pos (-B i k) := le_max_right _ _
  have p2 : 0 ≤ pos (-B k j) := le_max_right _ _
  by_contra hc
  rw [not_and_or] at hc
  rcases hc with hc | hc
  · have : pos (B i k) = 0 := max_eq_right (by omega)
    rw [this] at h
    nlinarith [mul_nonneg p1 p2]
  · have : pos (B k j) = 0 := max_eq_right (by omega)
    rw [this] at h
    nlinarith [mul_nonneg p1 p2]

/-- **The degrees after a move, from a weak certificate.** -/
theorem dstep_of_wcert {n : ℕ} {B : Mat n} (hB : IsSkew B) {k : Fin n}
    {g g' : Fin n → Fin n → ℤ} {c : ℤ} (h : WCert B k g g' c) (q : Fin n → ℤ) (s : ℤ)
    (i j : Fin n) (hij : 0 < mutate k B i j) :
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
        obtain ⟨p1, p2⟩ := pos_of_mutate' hi hj hij h0
        have := h.hd i j hi hj p1 p2 h0 hij
        rw [h.off i j hi hj]
        linarith

/-! ### Certificates of the flips -/

section Cert

variable {p q : ℕ} {c : Fin (m + 1)} {T : Fin (m + 1) → ℕ × ℕ} (hT : AnnTri p q c T)
include hT

/-- **Certificate of the flip `ae ↦ bd`** (constant `-1` exactly when `a` is the only outer
corner). -/
theorem AnnTri.wcert_ac {k : Fin (m + 1)} (hk : k ≠ c) {a b e d : ℕ}
    (hq : Quad (p + q + 2) (T ∘ c.succAbove) a b e d) (hka : T k = (a, e)) :
    WCert (annB p q c T) k (gP p T) (gP p (Function.update T k (b, d)))
      (if a ≤ p ∧ p < b then -1 else 0) := by
  have hT' := hT.update_quad hk hq (Or.inl ⟨hka, rfl⟩)
  have hB' := hT.annB_update_ac hk hq hka
  obtain ⟨k', hk'⟩ := exists_pre hk
  have hka' : (T ∘ c.succAbove) k' = (a, e) := by simp only [Function.comp_apply, hk']; exact hka
  have hAE : AE p q c (Function.update T k (b, d)) =
      Edge (p + q + 2) (Function.update (T ∘ c.succAbove) k' (b, d)) := by
    unfold AE; rw [update_comp_succAbove T c hk']
  have tri := hT.tri
  have hq0 := hq
  obtain ⟨q1, q2, q3, -, -, -, ead⟩ := hq0
  have hdN := ead.lt tri
  simp only at hdN
  -- carrying chords
  have S' : ∀ i x, i ≠ k → (Sits p c (Function.update T k (b, d)) i x ↔ Sits p c T i x) := by
    intro i x hi; unfold Sits; rw [Function.update_of_ne hi]
  have Sk : ∀ y, Sits p c T k y → y = (a, e) := fun y h => (sits_of_ne hk h).trans hka
  have Sk' : Sits p c (Function.update T k (b, d)) k (b, d) := by
    left; rw [Function.update_self]
  have Skk : Sits p c T k (a, e) := by left; exact hka.symm
  have hne : ∀ i x, i ≠ k → Sits p c T i x → x ≠ (a, e) := by
    intro i x hi hx e'
    rcases hx with hx | ⟨hic, hx⟩
    · exact hi (hT.inj' (hx.symm.trans (e'.trans hka.symm)))
    · rw [e'] at hx; exact hT.ne_s2 k (hka.trans hx)
  have E : ∀ i x, Sits p c T i x → Edge (p + q + 2) (T ∘ c.succAbove) x :=
    fun i x h => hT.sits_edge h
  have hp := hT.hp
  refine ⟨fun i j hi hj => ?_, fun j hj => ?_, fun i hi => ?_, fun i j hi hj h1 h2 h3 h4 => ?_,
    fun i j hi hj h1 h2 h3 h4 => ?_⟩
  · unfold gP; rw [Function.update_of_ne hi, Function.update_of_ne hj]
  · obtain ⟨x, y, hx, hy, hxy⟩ := hT.exists_arr hj
    rw [Sk y hy] at hxy
    have hjk : j ≠ k := by rintro rfl; rw [annB_self] at hj; exact lt_irrefl 0 hj
    rw [hT.gP_eq_gC hx Skk, hT'.gP_eq_gC Sk' ((S' j x hjk).2 hx)]
    have := (arrE_to_ac tri hq (E j x hx)).1 hxy
    rcases this with rfl | rfl <;> unfold gC IsBr <;> simp only <;> split_ifs <;> omega
  · obtain ⟨x, y, hx, hy, hxy⟩ := hT.exists_arr hi
    rw [Sk x hx] at hxy
    have hik : i ≠ k := by rintro rfl; rw [annB_self] at hi; exact lt_irrefl 0 hi
    rw [hT.gP_eq_gC Skk hy, hT'.gP_eq_gC ((S' i y hik).2 hy) Sk']
    have := (arrE_from_ac tri hq (E i y hy)).1 hxy
    rcases this with rfl | rfl <;> unfold gC IsBr <;> simp only <;> split_ifs <;> omega
  · rw [← hB'] at h4
    obtain ⟨x, y, hx, hy, hxy⟩ := hT'.exists_arr h4
    rw [S' i x hi] at hx; rw [S' j y hj] at hy
    rw [hAE, arrE_update_ac tri hq hka' (E i x hx) (E j y hy) (hne i x hi hx) (hne j y hj hy)]
      at hxy
    rw [hT.gP_eq_gC hx Skk, hT.gP_eq_gC Skk hy, hT.gP_eq_gC hx hy]
    rcases hxy with ⟨h5, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd h5 (hT.no_arr (not_lt.1 h3) hx hy)
    · unfold gC IsBr; simp only; split_ifs <;> omega
    · unfold gC IsBr; simp only; split_ifs <;> omega
  · obtain ⟨x, y, hx, hy, hxy⟩ := hT.exists_arr h4
    rw [← hB'] at h3
    have hn := hT'.no_arr (not_lt.1 h3) ((S' i x hi).2 hx) ((S' j y hj).2 hy)
    rw [hAE, arrE_update_ac tri hq hka' (E i x hx) (E j y hy) (hne i x hi hx) (hne j y hj hy)]
      at hn
    rw [hT'.gP_eq_gC ((S' i x hi).2 hx) Sk', hT'.gP_eq_gC Sk' ((S' j y hj).2 hy),
      hT.gP_eq_gC hx hy]
    have hxy' : (x = (b, e) ∧ y = (a, b)) ∨ (x = (a, d) ∧ y = (e, d)) := by
      by_contra hc
      exact hn (Or.inl ⟨hxy, fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩)
    rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold gC IsBr; simp only; split_ifs <;> omega
    · unfold gC IsBr; simp only; split_ifs <;> omega

/-- **Every flip away from the cut has a weak gauge certificate** with constant `0` or `-1`. -/
theorem AnnTri.wcert_aflip {k : Fin (m + 1)} (hk : k ≠ c) :
    ∃ cst : ℤ, (cst = 0 ∨ cst = -1) ∧
      WCert (annB p q c T) k (gP p T) (gP p (Annulus.aflip p q c T k)) cst := by
  obtain ⟨k', hk'⟩ := exists_pre hk
  obtain ⟨a, b, e, d, hq, hka | hkb⟩ := exists_quad hT.tri k'
  · simp only [Function.comp_apply, hk'] at hka
    rw [aflip_eq T hk hk', flipD_ac hT.tri hq (by simp only [Function.comp_apply, hk']; exact hka)]
    refine ⟨_, ?_, hT.wcert_ac hk hq hka⟩
    split_ifs <;> simp
  · simp only [Function.comp_apply, hk'] at hkb
    rw [aflip_eq T hk hk', flipD_bd hT.tri hq (by simp only [Function.comp_apply, hk']; exact hkb)]
    have h2 := hT.update_quad hk hq (Or.inr ⟨hkb, rfl⟩)
    have hq2 : Quad (p + q + 2) (Function.update T k (a, e) ∘ c.succAbove) a b e d := by
      rw [update_comp_succAbove T c hk']
      exact hq.update (Or.inr (by simp only [Function.comp_apply, hk']; exact hkb)) _
    have hc := h2.wcert_ac hk hq2 (Function.update_self _ _ _)
    have hB := h2.annB_update_ac hk hq2 (Function.update_self _ _ _)
    rw [Function.update_idem, ← hkb, Function.update_eq_self] at hc hB
    have hinv := hc.inv (annB_isSkew p q c _)
    rw [← hB] at hinv
    refine ⟨_, ?_, hinv⟩
    split_ifs <;> simp

end Cert

end QuiverMutation.TLP.Annulus

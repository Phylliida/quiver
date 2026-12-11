import QuiverMutation.SkewUG.R2MainS
import QuiverMutation.AccelCost

/-!
# The fast rank-2 macro: cost (SKEWAFF4)

Cost model of `AccelCost.lean`: unit cost per tick, oracle sign queries on vectors with entries `≤ V` cost
`≤ Co`. On an input with entries `≤ E` (pairing matrix entries `≤ a`, cap test implying entries `≤ E`):

* the loop costs `≤ F·cLoop n Co` (`cost_loopR2C`), its states stay below `VL = 2E + 2n²aE³` (`small_loopR2C`);
* the affine jump costs `≤ cAff n Co R = O(n² + log R·(Co + n))` (`cost_affC`), its vectors stay below
  `VA = 21E(6R+1)` (`small_affC`);
* **`cost_r2C_le`**: the macro costs `≤ cR2 n Co R F`; with `R = Bn` and `F = fuelR2 Bn` this is
  `O((n² + Co)·log Bn)`: polynomial in the logarithm of the heights (`cR2_le`). `cost_thickR2C_le`: one more query.

The entry tests of `r2C` (one pairing, two coroot pairings) are charged by the caller.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP Accel

variable {n : ℕ}

/-- The cost of one loop iteration. -/
def cLoop (n Co : ℕ) : ℕ := 14 * n * n + 11 * n + 5 * Co

/-- The cost of the affine jump. -/
def cAff (n Co R : ℕ) : ℕ := 8 * n * n + 21 * n + sFuel R * (2 * Co + 4 * n) + 2 * Co

/-- The cost of the rank-2 macro. -/
def cR2 (n Co R F : ℕ) : ℕ := 6 * n * n + Co + cAff n Co R + F * cLoop n Co

lemma small_add {V W : ℕ} {v w : Vec n} (hv : Small V v) (hw : Small W w) : Small (V + W) (v + w) :=
  fun i => by
    simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (hv i) (hw i))

section Cost

variable (G : Mat n) (O : RawO n) {Co V a E : ℕ} (hlin : ∀ v : Vec n, Small V v → (O.lin v).cost ≤ Co)
  (hG : ∀ i j, |G i j| ≤ (a : ℤ))
include hG

omit hG in
lemma small_normPos {φ : Fin n → ℝ} {V : ℕ} {v : Vec n} (hv : Small V v) : Small V (normPos φ v) := by
  unfold normPos; split_ifs
  · exact hv.neg
  · exact hv

omit hG in
lemma small_normPosC {V : ℕ} {v : Vec n} (hv : Small V v) : Small V (normPosC O v).val := by
  simp only [normPosC, Costed.val_bind, Costed.val_pure]
  split_ifs
  · exact hv.neg
  · exact hv

lemma copG_abs_le {u x : Vec n} (hu : Small E u) (hx : Small E x) :
    |copG G u x| ≤ ((2 * (n * n * a * E * E) : ℕ) : ℤ) := by
  unfold copG
  refine (Int.abs_ediv_le_abs _ _).trans ?_
  rw [abs_mul, abs_two]
  have := bil_abs_le hG hu hx
  push_cast at this ⊢
  linarith

/-- The loop bound on vectors. -/
def VL (n a E : ℕ) : ℕ := 2 * E + 2 * (n * n * a * E * E) * E

lemma small_cvec {u x : Vec n} (hu : Small E u) (hx : Small E x) :
    Small (VL n a E) (copG G u x • u) ∧ Small (VL n a E) ((2 : ℤ) • x - copG G u x • u) ∧
      Small (VL n a E) (x - copG G u x • u) := by
  have h1 := hu.smul (copG_abs_le G hG hu hx)
  have h2 : Small (2 * E) ((2 : ℤ) • x) := hx.smul (k := 2) (by norm_num)
  unfold VL
  refine ⟨h1.mono (Nat.le_add_left _ _), (h2.sub h1).mono le_rfl,
    (hx.sub h1).mono (Nat.add_le_add_right (by omega) _)⟩

include hlin

lemma cost_lowC {Γ : Fin n → Vec n} {i j : Fin n} (hi : Small E (Γ i)) (hj : Small E (Γ j))
    (hV : VL n a E ≤ V) : (lowC G O Γ i j).cost ≤ 4 * n * n + 4 * n + 2 * Co := by
  obtain ⟨h1, h2, -⟩ := small_cvec G hG hi hj
  have c1 := hlin _ (h1.mono hV)
  have c2 := hlin _ (h2.mono hV)
  simp only [lowC, Costed.cost_bind, cost_tick, Costed.cost_pure]
  omega

lemma cost_mvC {Γ : Fin n → Vec n} {i j : Fin n} (hi : Small E (Γ i)) (hj : Small E (Γ j))
    (hV : VL n a E ≤ V) : (mvC G O Γ i j).cost ≤ 4 * n * n + 3 * n + Co := by
  obtain ⟨-, -, h3⟩ := small_cvec G hG hi hj
  have c1 := hlin _ (h3.mono hV)
  simp only [mvC, normPosC, Costed.cost_bind, cost_tick, Costed.cost_pure]
  omega

omit hlin in
lemma small_mvC {Γ : Fin n → Vec n} {i j : Fin n} (hΓ : ∀ k, Small E (Γ k)) :
    ∀ k, Small (VL n a E) ((mvC G O Γ i j).val k) := by
  obtain ⟨-, -, h3⟩ := small_cvec G hG (hΓ i) (hΓ j)
  intro k
  simp only [mvC, Costed.val_bind, Costed.val_pure]
  by_cases hk : k = j
  · subst hk; rw [Function.update_self]; exact small_normPosC O h3
  · rw [Function.update_of_ne hk]; exact (hΓ k).mono (le_trans (by omega : E ≤ 2 * E) (by unfold VL; exact Nat.le_add_right _ _))

variable {cap : (Fin n → Vec n) → Bool} (hcapE : ∀ Γ, cap Γ = true → ∀ k, Small E (Γ k))
include hcapE

/-- **The cost of the loop.** -/
theorem cost_loopR2C (hV : VL n a E ≤ V) (i j : Fin n) :
    ∀ f Γ, (loopR2C G O cap i j f Γ).cost ≤ f * cLoop n Co := by
  intro f
  induction f with
  | zero => intro Γ; simp [loopR2C]
  | succ f ih =>
    intro Γ
    simp only [loopR2C]
    split_ifs with hc
    · simp
    · have hcap : cap Γ = true := by simpa using (not_or.1 hc).2
      have hΓ := hcapE Γ hcap
      have l1 := cost_lowC G O hlin hG (hΓ i) (hΓ j) hV
      have l2 := cost_lowC G O hlin hG (hΓ j) (hΓ i) hV
      have m1 := cost_mvC G O hlin hG (hΓ i) (hΓ j) hV
      have m2 := cost_mvC G O hlin hG (hΓ j) (hΓ i) hV
      have hc : 2 * n * n + (4 * n * n + 4 * n + 2 * Co) + (4 * n * n + 4 * n + 2 * Co) +
          (4 * n * n + 3 * n + Co) ≤ cLoop n Co := by unfold cLoop; ring_nf; omega
      simp only [Costed.cost_bind, cost_tick]
      rw [show (f + 1) * cLoop n Co = f * cLoop n Co + cLoop n Co by ring]
      split_ifs
      · simp only [Costed.cost_bind]; have := ih (mvC G O Γ i j).val; omega
      · simp only [Costed.cost_bind]
        split_ifs
        · simp only [Costed.cost_bind]; have := ih (mvC G O Γ j i).val; omega
        · simp only [Costed.cost_pure]; omega

omit hlin in
/-- The states of the loop stay below `VL`. -/
theorem small_loopR2C (hEV : E ≤ VL n a E) (i j : Fin n) :
    ∀ f Γ, (∀ k, Small (VL n a E) (Γ k)) → ∀ k, Small (VL n a E) ((loopR2C G O cap i j f Γ).val k) := by
  intro f
  induction f with
  | zero => intro Γ hΓ; exact hΓ
  | succ f ih =>
    intro Γ hΓ
    simp only [loopR2C]
    split_ifs with hc
    · exact hΓ
    · have hcap : cap Γ = true := by simpa using (not_or.1 hc).2
      have hE := hcapE Γ hcap
      simp only [Costed.val_bind]
      split_ifs
      · exact ih _ (small_mvC G O hG hE)
      · simp only [Costed.val_bind]
        split_ifs
        · exact ih _ (small_mvC G O hG hE)
        · exact hΓ

end Cost

/-! ### The affine jump -/

section CostAff

variable (G : Mat n) (O : RawO n) {Co V E : ℕ} (hlin : ∀ v : Vec n, Small V v → (O.lin v).cost ≤ Co)

/-- The affine bound on vectors. -/
def VA (E R : ℕ) : ℕ := 21 * (E * (6 * R + 1))

lemma small_affvecs {x y : Vec n} {p q : ℤ} (hx : Small E x) (hy : Small E y) (hp : |p| ≤ 4) (hq : |q| ≤ 4)
    {R : ℕ} {m : ℤ} (hm0 : 0 ≤ m) (hmR : m ≤ R) :
    Small (E * (6 * R + 1)) (x + m • ((2 : ℤ) • x - q • y)) ∧
      Small (E * (6 * R + 1)) (y + m • (p • x - (2 : ℤ) • y)) := by
  have hw : Small (6 * E) ((2 : ℤ) • x - q • y) :=
    ((hx.smul (k := 2) (by norm_num)).sub (hy.smul (k := 4) hq)).mono (by omega)
  have hv : Small (6 * E) (p • x - (2 : ℤ) • y) :=
    ((hx.smul (k := 4) hp).sub (hy.smul (k := 2) (by norm_num))).mono (by omega)
  have hmk : |m| ≤ (R : ℤ) := by rw [abs_of_nonneg hm0]; exact hmR
  exact ⟨(small_add hx (hw.smul hmk)).mono (le_of_eq (by ring)),
    (small_add hy (hv.smul hmk)).mono (le_of_eq (by ring))⟩

include hlin

/-- **The cost of the affine jump.** -/
theorem cost_affC {R : ℕ} (hV : VA E R ≤ V) {Γ : Fin n → Vec n} {a b : Fin n} (ha : Small E (Γ a))
    (hb : Small E (Γ b)) (hp : |copG G (Γ a) (Γ b)| ≤ 4) (hq : |copG G (Γ b) (Γ a)| ≤ 4) :
    (affC G O R Γ a b).cost ≤ cAff n Co R := by
  have hEV : E * (6 * R + 1) ≤ V := le_trans (by unfold VA; omega) hV
  unfold affC
  dsimp only
  set p := copG G (Γ a) (Γ b)
  set q := copG G (Γ b) (Γ a)
  have hS : (affSearchC O R (Γ a) (Γ b) ((2 : ℤ) • Γ a - q • Γ b) (p • Γ a - (2 : ℤ) • Γ b)).cost ≤
      sFuel R * (2 * Co + 4 * n) := by
    unfold affSearchC
    refine cost_floorSearchC_le' _ (lo0 := 0) (hi0 := R) (fun m h0 hR => ?_) _ 0 R le_rfl le_rfl
    obtain ⟨s1, s2⟩ := small_affvecs ha hb hp hq h0 hR
    have c1 := hlin _ (s1.mono hEV)
    have c2 := hlin _ (s2.mono hEV)
    simp only [Costed.cost_bind, cost_tick, Costed.cost_pure]; omega
  have hmem := floorSearchC_mem (fun m => do
    let s1 ← O.lin (Γ a + m • ((2 : ℤ) • Γ a - q • Γ b))
    let s2 ← O.lin (Γ b + m • (p • Γ a - (2 : ℤ) • Γ b))
    tick (4 * n)
    pure (decide (s1 ≠ SignType.neg ∧ s2 ≠ SignType.neg))) (sFuel R) 0 R (by positivity)
  set M := (affSearchC O R (Γ a) (Γ b) ((2 : ℤ) • Γ a - q • Γ b) (p • Γ a - (2 : ℤ) • Γ b)).val with hM
  obtain ⟨sX, sY⟩ := small_affvecs ha hb hp hq (m := M) hmem.1 hmem.2
  have sZ : Small (5 * (E * (6 * R + 1))) (Γ b + M • (p • Γ a - (2 : ℤ) • Γ b) -
      p • (Γ a + M • ((2 : ℤ) • Γ a - q • Γ b))) := (sY.sub (sX.smul (k := 4) hp)).mono (by omega)
  have sZ' : Small (5 * (E * (6 * R + 1))) (p • (Γ a + M • ((2 : ℤ) • Γ a - q • Γ b)) -
      (Γ b + M • (p • Γ a - (2 : ℤ) • Γ b))) := ((sX.smul (k := 4) hp).sub sY).mono (by omega)
  have sW : Small V (Γ a + M • ((2 : ℤ) • Γ a - q • Γ b) - q • (p • (Γ a + M • ((2 : ℤ) • Γ a - q • Γ b)) -
      (Γ b + M • (p • Γ a - (2 : ℤ) • Γ b)))) :=
    (sX.sub (sZ'.smul (k := 4) hq)).mono (by unfold VA at hV; omega)
  have c1 := hlin _ (sZ.mono (by unfold VA at hV; omega))
  have c2 := hlin _ sW
  simp only [Costed.cost_bind, cost_tick, ← hM]
  unfold cAff
  split_ifs
  · simp only [Costed.cost_pure]; omega
  · simp only [Costed.cost_bind, cost_tick, normPosC, Costed.cost_pure]; omega

omit hlin in
lemma small_affC {R : ℕ} {Γ : Fin n → Vec n} {a b : Fin n} (hΓ : ∀ k, Small E (Γ k))
    (hp : |copG G (Γ a) (Γ b)| ≤ 4) (hq : |copG G (Γ b) (Γ a)| ≤ 4) :
    ∀ k, Small (VA E R) ((affC G O R Γ a b).val k) := by
  unfold affC
  dsimp only
  set p := copG G (Γ a) (Γ b)
  set q := copG G (Γ b) (Γ a)
  have hmem := floorSearchC_mem (fun m => do
    let s1 ← O.lin (Γ a + m • ((2 : ℤ) • Γ a - q • Γ b))
    let s2 ← O.lin (Γ b + m • (p • Γ a - (2 : ℤ) • Γ b))
    tick (4 * n)
    pure (decide (s1 ≠ SignType.neg ∧ s2 ≠ SignType.neg))) (sFuel R) 0 R (by positivity)
  set M := (affSearchC O R (Γ a) (Γ b) ((2 : ℤ) • Γ a - q • Γ b) (p • Γ a - (2 : ℤ) • Γ b)).val with hM
  obtain ⟨sX, sY⟩ := small_affvecs (hΓ a) (hΓ b) hp hq (m := M) hmem.1 hmem.2
  have sZ : Small (5 * (E * (6 * R + 1))) (Γ b + M • (p • Γ a - (2 : ℤ) • Γ b) -
      p • (Γ a + M • ((2 : ℤ) • Γ a - q • Γ b))) := (sY.sub (sX.smul (k := 4) hp)).mono (by omega)
  have sZ' : Small (5 * (E * (6 * R + 1))) (p • (Γ a + M • ((2 : ℤ) • Γ a - q • Γ b)) -
      (Γ b + M • (p • Γ a - (2 : ℤ) • Γ b))) := ((sX.smul (k := 4) hp).sub sY).mono (by omega)
  have sW : Small (VA E R) (Γ a + M • ((2 : ℤ) • Γ a - q • Γ b) - q • (p • (Γ a + M • ((2 : ℤ) • Γ a - q • Γ b)) -
      (Γ b + M • (p • Γ a - (2 : ℤ) • Γ b)))) :=
    (sX.sub (sZ'.smul (k := 4) hq)).mono (by unfold VA; omega)
  have hE : ∀ k, Small (VA E R) (Γ k) := fun k => (hΓ k).mono (by unfold VA; nlinarith)
  intro k
  simp only [Costed.val_bind, ← hM]
  split_ifs
  · simp only [Costed.val_pure]
    by_cases hkb : k = b
    · subst hkb; rw [Function.update_self]; exact sZ.mono (by unfold VA; omega)
    · rw [Function.update_of_ne hkb]
      by_cases hka : k = a
      · subst hka; rw [Function.update_self]; exact sX.mono (by unfold VA; omega)
      · rw [Function.update_of_ne hka]; exact hE k
  · simp only [Costed.val_bind, Costed.val_pure]
    by_cases hkb : k = b
    · subst hkb; rw [Function.update_self]; exact sZ'.mono (by unfold VA; omega)
    · rw [Function.update_of_ne hkb]
      by_cases hka : k = a
      · subst hka; rw [Function.update_self]; exact small_normPosC O sW
      · rw [Function.update_of_ne hka]; exact hE k

end CostAff

lemma abs_le_four_of_mul {p q : ℤ} (h : p * q = 4) : |p| ≤ 4 ∧ |q| ≤ 4 := by
  have ha : |p| * |q| = 4 := by rw [← abs_mul, h]; rfl
  have hp : p ≠ 0 := by rintro rfl; simp at h
  have hq : q ≠ 0 := by rintro rfl; simp at h
  have h1 : 1 ≤ |p| := Int.one_le_abs hp
  have h2 : 1 ≤ |q| := Int.one_le_abs hq
  constructor <;> nlinarith

lemma le_VL (n a E : ℕ) : E ≤ VL n a E := le_trans (by omega : E ≤ 2 * E) (by unfold VL; exact Nat.le_add_right _ _)

lemma le_VA (E R : ℕ) : 6 * E ≤ VA E R := by unfold VA; nlinarith

/-- The bound on the vectors of the macro. -/
def VR (n a E R : ℕ) : ℕ := VL n a E + VA E R

section CostR2

variable (G : Mat n) (O : RawO n) {Co V a E : ℕ} (hlin : ∀ v : Vec n, Small V v → (O.lin v).cost ≤ Co)
  (hG : ∀ i j, |G i j| ≤ (a : ℤ)) {cap : (Fin n → Vec n) → Bool}
  (hcapE : ∀ Γ, cap Γ = true → ∀ k, Small E (Γ k)) {R : ℕ} (hV : VR n a E R ≤ V)
include hG hcapE

include hlin hV in
/-- **The cost of the fast rank-2 macro.** -/
theorem cost_r2C_le (F : ℕ) {Γ : Fin n → Vec n} (hΓ : ∀ k, Small E (Γ k)) (i j : Fin n) :
    (r2C G O cap R F Γ i j).cost ≤ cR2 n Co R F := by
  have hVL : VL n a E ≤ V := le_trans (Nat.le_add_right _ _) hV
  have hVA : VA E R ≤ V := le_trans (Nat.le_add_left _ _) hV
  unfold r2C cR2
  split_ifs with hb h4
  · simp
  · obtain ⟨hp, hq⟩ := abs_le_four_of_mul h4
    have hs : Small V ((2 : ℤ) • Γ i - copG G (Γ j) (Γ i) • Γ j) :=
      (((hΓ i).smul (k := 2) (by norm_num)).sub ((hΓ j).smul (k := 4) hq)).mono
        (le_trans (by have := le_VA E R; omega) hVA)
    have c0 := hlin _ hs
    have a1 := cost_affC G O hlin hVA (hΓ i) (hΓ j) hp hq (R := R)
    have a2 := cost_affC G O hlin hVA (hΓ j) (hΓ i) hq hp (R := R)
    simp only [Costed.cost_bind, cost_tick]
    split_ifs <;> (try simp only [Costed.cost_pure]) <;> omega
  · have := cost_loopR2C G O hlin hG hcapE hVL i j F Γ
    omega

omit hV in
/-- The vectors of the macro stay below `VR`. -/
theorem small_r2C (F : ℕ) {Γ : Fin n → Vec n} (hΓ : ∀ k, Small E (Γ k)) (i j : Fin n) :
    ∀ k, Small (VR n a E R) ((r2C G O cap R F Γ i j).val k) := by
  have hE : ∀ k, Small (VR n a E R) (Γ k) := fun k =>
    (hΓ k).mono (le_trans (le_VL n a E) (Nat.le_add_right _ _))
  unfold r2C
  split_ifs with hb h4
  · exact hE
  · obtain ⟨hp, hq⟩ := abs_le_four_of_mul h4
    simp only [Costed.val_bind]
    split_ifs
    · exact fun k => (small_affC G O hΓ hp hq k).mono (Nat.le_add_left _ _)
    · exact fun k => (small_affC G O hΓ hq hp k).mono (Nat.le_add_left _ _)
    · exact hE
  · exact fun k => (small_loopR2C G O hG hcapE (le_VL n a E) i j F Γ
      (fun k => (hΓ k).mono (le_VL n a E)) k).mono (Nat.le_add_right _ _)

include hlin hV in
/-- **The cost of the thick test.** -/
theorem cost_thickR2C_le
    (hquad : ∀ x y a b : Vec n, Small V x → Small V y → Small V a → Small V b → (O.quad x y a b).cost ≤ Co)
    (F : ℕ) {Γ : Fin n → Vec n} (hΓ : ∀ k, Small E (Γ k)) (i j : Fin n) :
    (thickR2C G O cap R F Γ i j).cost ≤ cR2 n Co R F + Co := by
  have h1 := cost_r2C_le G O hlin hG hcapE hV F hΓ i j
  have hs := small_r2C G O hG hcapE F hΓ i j (R := R)
  have hE : ∀ k, Small V (Γ k) := fun k =>
    (hΓ k).mono (le_trans (le_trans (le_VL n a E) (Nat.le_add_right _ _)) hV)
  have h2 := hquad _ _ _ _ (hE i) (hE j) ((hs i).mono hV) ((hs j).mono hV)
  simp only [thickR2C, Costed.cost_bind, Costed.cost_pure]
  omega

end CostR2

/-- **The macro cost is polynomial in `log Bn`**: with search range `Bn` and fuel `fuelR2 Bn`,
`cR2 ≤ 100 (log₂ Bn + 2)(n² + n + Co + 1)`. -/
theorem cR2_le (n Co Bn : ℕ) :
    cR2 n Co Bn (fuelR2 Bn) ≤ 100 * (Nat.log 2 Bn + 2) * (n * n + n + Co + 1) := by
  set L := Nat.log 2 Bn
  have e : 100 * (L + 2) * (n * n + n + Co + 1) = cR2 n Co Bn (fuelR2 Bn) +
      (44 * L * n * n + 52 * L * n + 78 * L * Co + 100 * L + 88 * n * n + 98 * n + 160 * Co + 200) := by
    unfold cR2 cAff cLoop fuelR2 sFuel; ring
  rw [e]; exact Nat.le_add_right _ _

end QuiverMutation.SkewUG.AccS

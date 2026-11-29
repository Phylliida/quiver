import QuiverMutation.RootTest.Frame
import QuiverMutation.DecideWildCost

/-!
# A polynomial-time real-root test

`rootTestC B v : Costed Bool` decides `IsRealRoot (cartan B) v` for skew `B` (`rootTestC_iff`,
`val_rootTestC : (rootTestC B v).val = isRealRootB (cartan B) v`), in the unit-cost tick convention of
`DecideCost.lean`, with at most `RP n (size X)` steps when `|v_i| ≤ X` (`cost_rootTestC_le`), on every input (any
`B`, skew or not). The bound does not depend on the entries of `B`.

## The algorithm (`A = cartan B`, `ε = 1/1000`)

* Reject mixed-sign `v`; negate a nonpositive `v` to `x ≥ 0`; reject unless `(x, x) = 2`.
* With `Xs = size (height x)` and fuel `n (2000 Xs + 1) + 1`, repeat a **phase** (`loopC`) on `x ≥ 0`:
  - `T = {i : x_i > 0, −1000 (A x)_i ≤ x_i}` (`smallSet`); if `T` is the support `D`, accept iff `D` is connected
    (`connB`);
  - otherwise take the first `y ∈ D ∖ T` and fold `T` with the fueled affine macro (`Affine.affMacroF`) in the
    compressed frame of `RootTest/Frame.lean` (macro fuel `Xs`); reject unless the result `x'` has
    `0 ≤ x' ≤ x`; continue with `x'`.

## Correctness

* Soundness (`loopC_sound`): folds are legal plays (`affMacroF_reach`, which needs the Gram matrix of `T` to be
  positive semidefinite: the gap lemma `psdOn_of_small`), hence products of simple reflections (`reach_frame`); an
  accepted `x` has positive semidefinite connected support, so it is a real root (`realRoot_of_psd_conn`).
* Completeness (`loopC_complete`): on a real root, the macro reaches the end of the fold (`affMacroF_spec`; a
  T-position stop is impossible, `pair_lt_of_root`); the folded vector is a nonnegative real root, and by `progress`
  the potential `Psi` drops, so the fuel suffices (`Psi_le`); the support of a real root is connected
  (`conn_of_root`).
-/

namespace QuiverMutation

namespace RootTest

open Matrix Accel Affine Costed

variable {n : ℕ}

/-! ### The algorithm -/

/-- The small set `T = {i : x_i > 0, −1000 (A x)_i ≤ x_i}`. -/
def smallSet (A : Mat n) (x : Vec n) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < x i ∧ -1000 * (A *ᵥ x) i ≤ x i

/-- The support. -/
def supp (x : Vec n) : Finset (Fin n) := Finset.univ.filter fun i => 0 < x i

/-- The connectivity test of the support: the closure of its first node (`Affine.compOf`) contains it. -/
def connB (A : Mat n) (x : Vec n) : Bool :=
  match (List.finRange n).find? (fun i => decide (0 < x i)) with
  | none => false
  | some i0 => decide (∀ j, 0 < x j → j ∈ compOf A (fun k => simple k) (supp x) i0)

/-- Steps of a phase other than the macro: `A x` with the entries of `cartan B` (`4n²`), the tests defining `T` and
`T = D` (`4n`); the connectivity test (the closure `4n⁵ + n²` as charged in `phase1B`, the first node and the
membership tests `n + n²`); the search for `y` (`n`), the compressed vector and matrix (`n + 3n²`), the frame
(`n²`), the expansion and the test `0 ≤ x' ≤ x` (`3n`). -/
def cPhase (n : ℕ) : ℕ := 4 * n ^ 5 + 10 * n * n + 10 * n

/-- The phases, with fuel. -/
def loopC (B : Mat n) (Xs : ℕ) : ℕ → Vec n → Costed Bool
  | 0, _ => pure false
  | f + 1, x => do
    tick (cPhase n)
    if ∀ i, 0 < x i → -1000 * (cartan B *ᵥ x) i ≤ x i then
      pure (connB (cartan B) x)
    else
      match (List.finRange n).find? (fun i => decide (0 < x i ∧ x i < -1000 * (cartan B *ᵥ x) i)) with
      | none => pure false
      | some y => do
        let Γ ← affMacroF (cmat (cartan B) (smallSet (cartan B) x) y x) (oneR n) (smallSet (cartan B) x) y Xs
          (frameV y (compress (smallSet (cartan B) x) y x)) (smallSet (cartan B) x)
        if ∀ j, 0 ≤ expand (smallSet (cartan B) x) x (Γ y) j ∧ expand (smallSet (cartan B) x) x (Γ y) j ≤ x j
        then loopC B Xs f (expand (smallSet (cartan B) x) x (Γ y))
        else pure false

/-- Steps before the phases: two sign tests and a negation (`3n`), `cartan B` and the norm `(x, x)`
(`4n² + 2n`), the height (`n`), and the fuel (`4`). -/
def cPreR (n : ℕ) : ℕ := 4 * n * n + 6 * n + 4

/-- The vector made nonnegative. -/
def posPart (v : Vec n) : Vec n := if Nonneg v then v else -v

/-- The macro fuel `Xs = size (height x)`. -/
def fuelX (v : Vec n) : ℕ := Nat.size (height (posPart v)).toNat

/-- **The real-root test.** -/
def rootTestC (B : Mat n) (v : Vec n) : Costed Bool := do
  tick (cPreR n)
  if ¬ (Nonneg v ∨ Nonpos v) then pure false
  else if bil (cartan B) (posPart v) (posPart v) ≠ 2 then pure false
  else do
    tick (4 * fuelX v + 4)
    loopC B (fuelX v) (n * (Kd * fuelX v + 1) + 1) (posPart v)

/-! ### Basic facts -/

lemma mem_smallSet {A : Mat n} {x : Vec n} {i : Fin n} :
    i ∈ smallSet A x ↔ 0 < x i ∧ -1000 * (A *ᵥ x) i ≤ x i := by
  simp [smallSet]

lemma mem_supp {x : Vec n} {i : Fin n} : i ∈ supp x ↔ 0 < x i := by simp [supp]

lemma adjP_simple_iff (A : Mat n) (P : Finset (Fin n)) (a b : Fin n) :
    AdjP A (fun k => simple k) P a b ↔ Adj A P a b := by
  unfold AdjP Adj
  rw [bil_simple_left, mulVec_simple]

lemma adj_symm {B : Mat n} (hB : IsSkew B) (P : Finset (Fin n)) : Symmetric (Adj (cartan B) P) :=
  fun a b h => ⟨h.2.1, h.1, by rw [(isCartanLike_cartan hB).symm a b]; exact h.2.2⟩

lemma connB_sound {B : Mat n} (hB : IsSkew B) {x : Vec n} (h : connB (cartan B) x = true) :
    Conn (cartan B) (supp x) := by
  unfold connB at h
  split at h
  · simp at h
  · rename_i i0 hi0
    have hi0p : 0 < x i0 := by simpa using List.find?_some hi0
    have hi0D : i0 ∈ supp x := mem_supp.2 hi0p
    simp only [decide_eq_true_eq] at h
    have hr : ∀ j ∈ supp x, Relation.ReflTransGen (Adj (cartan B) (supp x)) i0 j := by
      intro j hj
      have := (mem_compOf_iff (cartan B) hi0D).1 (h j (mem_supp.1 hj))
      exact Relation.ReflTransGen.mono (fun a b hab => (adjP_simple_iff _ _ a b).1 hab) this
    intro a ha b hb
    exact (Relation.ReflTransGen.symmetric (adj_symm hB _) (hr a ha)).trans (hr b hb)

lemma connB_complete {B : Mat n} (hB : IsSkew B) {x : Vec n} (hr : IsRealRoot (cartan B) x)
    (hx : Nonneg x) : connB (cartan B) x = true := by
  have hconn := conn_of_root hB hr hx
  have hsupp : (Finset.univ.filter fun i => 0 < x i) = supp x := rfl
  rw [hsupp] at hconn
  obtain ⟨i, hi, -⟩ := exists_pos_pair hx (hr.bil_self (isCartanLike_cartan hB))
  unfold connB
  split
  · rename_i hnone
    have := List.find?_eq_none.1 hnone i (List.mem_finRange i)
    simp [hi] at this
  · rename_i i0 hi0
    have hi0p : 0 < x i0 := by simpa using List.find?_some hi0
    have hi0D : i0 ∈ supp x := mem_supp.2 hi0p
    simp only [decide_eq_true_eq]
    intro j hj
    rw [mem_compOf_iff (cartan B) hi0D]
    exact Relation.ReflTransGen.mono (fun a b hab => (adjP_simple_iff _ _ a b).2 hab)
      (hconn i0 hi0D j (mem_supp.2 hj))

lemma not_mem_smallSet_of {A : Mat n} {x : Vec n} {y : Fin n} (h : x y < -1000 * (A *ᵥ x) y) :
    y ∉ smallSet A x := fun hm => by have := (mem_smallSet.1 hm).2; omega

/-! ### Soundness -/

theorem loopC_sound {B : Mat n} (hB : IsSkew B) (Xs : ℕ) :
    ∀ (f : ℕ) (x : Vec n), Nonneg x → bil (cartan B) x x = 2 → (loopC B Xs f x).val = true →
      IsRealRoot (cartan B) x := by
  have hS := isCartanLike_cartan hB
  intro f
  induction f with
  | zero => intro x _ _ h; simp [loopC] at h
  | succ f ih =>
    intro x hx h2 h
    simp only [loopC, val_bind] at h
    split_ifs at h with hT
    · -- accept: `T = D`
      have hconn := connB_sound hB h
      have hpsd : UGStrategy.PSDon (cartan B) (supp x) :=
        psdOn_of_small hB hx fun i hi => ⟨mem_supp.1 hi, hT i (mem_supp.1 hi)⟩
      exact realRoot_of_psd_conn hB hpsd hconn _ x le_rfl hx
        (fun i hi => le_antisymm (not_lt.1 fun h' => hi (mem_supp.2 h')) (hx i)) h2
    · split at h
      · simp at h
      · rename_i y hy
        have hy' := List.find?_some hy
        simp only [decide_eq_true_eq] at hy'
        set T := smallSet (cartan B) x with hTdef
        have hyT : y ∉ T := not_mem_smallSet_of hy'.2
        simp only [val_bind] at h
        set Γ := (affMacroF (cmat (cartan B) T y x) (oneR n) T y Xs (frameV y (compress T y x)) T).val
          with hΓ
        have hreach : Affine.Reach (cmat (cartan B) T y x) (one n) T y T (frameV y (compress T y x)) Γ :=
          affMacroF_reach (cmat (cartan B) T y x) (oneO n) (Finset.Subset.refl T) (frame_ok hB hyT x _)
            (psdSpan_frame hyT x _ (psdOn_of_small hB hx fun i hi => mem_smallSet.1 hi))
        obtain ⟨z', hz'Γ, hz'x, -, hz'r, hz'b⟩ := reach_frame hB hyT hreach x rfl (fun _ _ => rfl)
        have hexp : expand T x (Γ y) = z' := by rw [hz'Γ, frameV_y, expand_compress y hz'x]
        rw [hexp] at h
        split_ifs at h with hc
        exact hz'r.1 (ih z' (fun j => (hc j).1) (by rw [hz'b, h2]) h)

/-! ### Completeness -/

theorem loopC_complete {B : Mat n} (hB : IsSkew B) {Xs h0 : ℕ} (hh0 : h0 < 2 ^ Xs) :
    ∀ (f : ℕ) (x : Vec n), IsRealRoot (cartan B) x → Nonneg x → (∑ i, x i) ≤ h0 → Psi x < f →
      (loopC B Xs f x).val = true := by
  have hS := isCartanLike_cartan hB
  intro f
  induction f with
  | zero => intro x _ _ _ h; omega
  | succ f ih =>
    intro x hr hx hsum hPsi
    simp only [loopC, val_bind]
    split_ifs with hT
    · exact connB_complete hB hr hx
    · push Not at hT
      obtain ⟨i1, hi1, hi1T⟩ := hT
      split
      · rename_i hnone
        have := List.find?_eq_none.1 hnone i1 (List.mem_finRange i1)
        simp only [decide_eq_true_eq] at this
        exact absurd ⟨hi1, hi1T⟩ this
      · rename_i y hy
        have hy' := List.find?_some hy
        simp only [decide_eq_true_eq] at hy'
        obtain ⟨hy0, hyT'⟩ := hy'
        set T := smallSet (cartan B) x with hTdef
        have hyT : y ∉ T := not_mem_smallSet_of hyT'
        simp only [val_bind]
        set Γ := (affMacroF (cmat (cartan B) T y x) (oneR n) T y Xs (frameV y (compress T y x)) T).val
          with hΓ
        have hpsd := psdOn_of_small hB hx fun i hi => mem_smallSet.1 hi
        have hev : ev (one n) (frameV y (compress T y x) y) = ((∑ j ∈ T, x j + 1 : ℤ) : ℝ) := by
          rw [frameV_y, ev_compress hyT]
        have hTsum : ∑ j ∈ T, x j + 1 ≤ ∑ j, x j := by
          have h1 : ∑ j ∈ insert y T, x j = x y + ∑ j ∈ T, x j := Finset.sum_insert hyT
          have h2 : ∑ j ∈ insert y T, x j ≤ ∑ j, x j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hx j
          omega
        obtain ⟨hreach, hend⟩ : Affine.Reach (cmat (cartan B) T y x) (one n) T y T
            (frameV y (compress T y x)) Γ ∧ EndP (cmat (cartan B) T y x) (one n) T T y Γ :=
          affMacroF_spec (cmat (cartan B) T y x) (oneO n) (X := Xs)
          (Finset.Subset.refl T) (frame_ok hB hyT x (compress T y x)) (psdSpan_frame hyT x _ hpsd)
          (hmin := 1) one_pos
          (fun σ hσ => by
            have hσy : σ ≠ y := fun h => hyT (h ▸ hσ)
            rw [frameV_ne _ hσy, ev_one_simple])
          (by
            rw [hev]
            have : (0 : ℤ) ≤ ∑ j ∈ T, x j := Finset.sum_nonneg fun j _ => hx j
            exact_mod_cast (show (0 : ℤ) < ∑ j ∈ T, x j + 1 by omega))
          (by
            rw [hev, one_mul]
            have h1 : ∑ j ∈ T, x j + 1 ≤ (h0 : ℤ) := hTsum.trans hsum
            have h2 : ((∑ j ∈ T, x j + 1 : ℤ) : ℝ) ≤ (h0 : ℝ) := by exact_mod_cast h1
            have h3 : (h0 : ℝ) ≤ 2 ^ Xs := by exact_mod_cast hh0.le
            linarith)
        obtain ⟨z', hz'Γ, hz'x, hz'le, hz'r, hz'b⟩ := reach_frame hB hyT hreach x rfl (fun _ _ => rfl)
        have hexp : expand T x (Γ y) = z' := by rw [hz'Γ, frameV_y, expand_compress y hz'x]
        rw [hexp]
        have hr' : IsRealRoot (cartan B) z' := hz'r.2 hr
        have hzy : 0 < z' y := by rw [hz'x y hyT]; exact hy0
        have hnn : Nonneg z' := by
          rcases realRoot_nonneg_or_nonpos B hB hr' with h | h
          · exact h
          · have := h y; omega
        rw [if_pos fun j => ⟨hnn j, hz'le j⟩]
        -- the fold is complete
        have hpos : ∀ σ ∈ T, posR (cmat (cartan B) T y x) Γ y σ = (cartan B *ᵥ z') σ := by
          intro σ hσ
          have hσy : σ ≠ y := fun h => hyT (h ▸ hσ)
          unfold posR
          rw [hz'Γ, frameV_y, frameV_ne _ hσy, cmat_pair hS hyT hz'x hσ]
        have hend' : ∀ σ ∈ T, (cartan B *ᵥ z') σ ≤ 0 := by
          intro σ hσ
          rcases hend with ((h | ⟨τ, hτ, hτp, hτev⟩) | h)
          · rw [← hpos σ hσ]; exact h σ hσ
          · exfalso
            have hτy : τ ≠ y := fun h => hyT (h ▸ hτ)
            rw [hpos τ hτ] at hτp hτev
            rw [hz'Γ, frameV_y, frameV_ne _ hτy, ev_one_simple, mul_one, ev_compress hyT] at hτev
            have hlt := pair_lt_of_root hB hr' hnn hτ hyT hzy
            have : ∑ j ∈ T, z' j + 1 ≤ (cartan B *ᵥ z') τ := by exact_mod_cast hτev
            omega
          · rw [← hpos σ hσ]; exact h σ hσ
        have hdrop := progress B hy0 hyT' hnn hz'le
          (fun j hj => hz'x j fun hm => hj (mem_smallSet.1 hm))
          (fun σ hσ => hend' σ (mem_smallSet.2 hσ)) (by rw [hz'b]; exact hr.bil_self hS)
        have hPsi' := Psi_lt hnn hz'le hdrop
        refine ih z' hr' hnn ?_ (by omega)
        exact (Finset.sum_le_sum fun j _ => hz'le j).trans hsum

/-! ### The main theorem -/

lemma posPart_nonneg {v : Vec n} (h : Nonneg v ∨ Nonpos v) : Nonneg (posPart v) := by
  unfold posPart
  split_ifs with h1
  · exact h1
  · rcases h with h | h
    · exact absurd h h1
    · intro i; simpa using h i

lemma realRoot_posPart_iff {B : Mat n} (hB : IsSkew B) (v : Vec n) :
    IsRealRoot (cartan B) (posPart v) ↔ IsRealRoot (cartan B) v := by
  have hS := isCartanLike_cartan hB
  unfold posPart
  split_ifs
  · exact Iff.rfl
  · exact ⟨fun h => by simpa using h.neg hS, fun h => h.neg hS⟩

lemma bil_posPart (B : Mat n) (v : Vec n) :
    bil (cartan B) (posPart v) (posPart v) = bil (cartan B) v v := by
  unfold posPart
  split_ifs
  · rfl
  · simp [bil, mulVec_neg]

/-- **Correctness of the root test** (skew `B`). -/
theorem rootTestC_iff {B : Mat n} (hB : IsSkew B) (v : Vec n) :
    (rootTestC B v).val = true ↔ IsRealRoot (cartan B) v := by
  have hS := isCartanLike_cartan hB
  simp only [rootTestC, val_bind]
  by_cases h1 : Nonneg v ∨ Nonpos v
  · rw [if_neg (not_not.2 h1)]
    by_cases h2 : bil (cartan B) (posPart v) (posPart v) = 2
    · rw [if_neg (not_not.2 h2)]
      simp only [val_bind]
      have hx := posPart_nonneg h1
      constructor
      · intro h
        exact (realRoot_posPart_iff hB v).1 (loopC_sound hB _ _ _ hx h2 h)
      · intro hr
        have hr' := (realRoot_posPart_iff hB v).2 hr
        have hh : height (posPart v) = ∑ i, posPart v i := rfl
        have hhnn : 0 ≤ height (posPart v) := Finset.sum_nonneg fun i _ => hx i
        refine loopC_complete hB (Nat.lt_size_self _) _ _ hr' hx ?_ ?_
        · rw [← hh]; omega
        · have hb : ∀ i, posPart v i ≤ ((height (posPart v)).toNat : ℤ) := by
            intro i
            have : posPart v i ≤ height (posPart v) :=
              Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
            omega
          have := Psi_le hb
          unfold fuelX
          omega
    · rw [if_pos h2]
      simp only [val_pure, Bool.false_eq_true, false_iff]
      exact fun hr => h2 (by rw [bil_posPart]; exact hr.bil_self hS)
  · rw [if_pos h1]
    simp only [val_pure, Bool.false_eq_true, false_iff]
    exact fun hr => h1 (realRoot_nonneg_or_nonpos B hB hr)

/-- **The root test computes `isRealRootB`** (skew `B`). -/
theorem val_rootTestC {B : Mat n} (hB : IsSkew B) (v : Vec n) :
    (rootTestC B v).val = isRealRootB (cartan B) v := by
  rw [Bool.eq_iff_iff, rootTestC_iff hB]
  exact ⟨fun h => isRealRootB_complete hB h, fun h => isRealRootB_sound (isCartanLike_cartan hB) h⟩

/-! ### The cost -/

/-- The steps of one phase: `cPhase n` plus the macro, at most `CF` with entry bounds `a = 3X + 2` (for `cmat`),
`E = X + 1` (for the frame) and oracle charge `n + 1`. -/
def phaseB (n X Xs : ℕ) : ℕ := cPhase n + CF n (3 * X + 2) (X + 1) Xs (n + 1)

lemma smallV_frame {T : Finset (Fin n)} {y : Fin n} {x : Vec n} {X : ℕ} (hx : Nonneg x)
    (hX : ∀ i, x i ≤ X) (i : Fin n) : SmallV (X + 1) (frameV y (compress T y x) i) := by
  intro j
  have h1 : (0 : ℤ) ≤ X := by positivity
  have h01 : ∀ z : ℤ, (z = 0 ∨ z = 1) → |z| ≤ ((X + 1 : ℕ) : ℤ) := by
    rintro z (rfl | rfl)
    · rw [abs_zero]; positivity
    · rw [abs_one]; push_cast; linarith
  unfold frameV
  split_ifs with hi
  · unfold compress
    split_ifs with hj hjy
    · rw [abs_of_nonneg (hx j)]; push_cast; linarith [hX j]
    · exact h01 1 (Or.inr rfl)
    · exact h01 0 (Or.inl rfl)
  · by_cases hji : j = i
    · subst hji; rw [simple_apply_self]; exact h01 1 (Or.inr rfl)
    · rw [simple_apply_ne hji]; exact h01 0 (Or.inl rfl)

/-- **The cost of the phases**, on every input with `0 ≤ x ≤ X`. -/
theorem cost_loopC_le (B : Mat n) (Xs X : ℕ) :
    ∀ (f : ℕ) (x : Vec n), Nonneg x → (∀ i, x i ≤ X) → (loopC B Xs f x).cost ≤ f * phaseB n X Xs := by
  intro f
  induction f with
  | zero => intro x _ _; simp [loopC]
  | succ f ih =>
    intro x hx hX
    rw [Nat.succ_mul]
    simp only [loopC, cost_bind, cost_tick]
    split_ifs with hT
    · simp only [cost_pure]; unfold phaseB; omega
    · split
      · simp only [cost_pure]; unfold phaseB; omega
      · rename_i y hy
        simp only [cost_bind]
        have hmac := cost_affMacroF_le (cmat (cartan B) (smallSet (cartan B) x) y x) (oneR n)
          (smallSet (cartan B) x) y (Co := n + 1) (V := Vq n (3 * X + 2) (X + 1) Xs) (a := 3 * X + 2)
          (fun v _ => le_rfl)
          (fun i j => by
            push_cast
            exact abs_cmat_le B y hx hX (fun i hi => mem_smallSet.1 hi) i j)
          le_rfl (Γ := frameV y (compress (smallSet (cartan B) x) y x)) (fun i => smallV_frame hx hX i)
          (smallSet (cartan B) x)
        split_ifs with hc
        · have := ih _ (fun j => (hc j).1) (fun j => (hc j).2.trans (hX j))
          unfold phaseB at *; omega
        · simp only [cost_pure]; unfold phaseB; omega

/-- **The cost of the root test, structured form**: preprocessing, the computation of `Xs = fuelX v`, and
`n (2000 Xs + 1) + 1` phases. -/
theorem cost_rootTestC_le' (B : Mat n) (v : Vec n) {X : ℕ} (hv : ∀ i, |v i| ≤ X) :
    (rootTestC B v).cost ≤
      cPreR n + (4 * fuelX v + 4 + (n * (Kd * fuelX v + 1) + 1) * phaseB n X (fuelX v)) := by
  simp only [rootTestC, cost_bind, cost_tick]
  by_cases h1 : Nonneg v ∨ Nonpos v
  · rw [if_neg (not_not.2 h1)]
    by_cases h2 : bil (cartan B) (posPart v) (posPart v) = 2
    · rw [if_neg (not_not.2 h2)]
      simp only [cost_bind, cost_tick]
      have hx := posPart_nonneg h1
      have hX : ∀ i, posPart v i ≤ X := fun i => by
        unfold posPart; split_ifs
        · exact (le_abs_self _).trans (hv i)
        · simpa using (neg_le_abs (v i)).trans (hv i)
      have := cost_loopC_le B (fuelX v) X (n * (Kd * fuelX v + 1) + 1) (posPart v) hx hX
      omega
    · rw [if_pos h2]; simp
  · rw [if_pos h1]; simp

/-! ### The polynomial bound -/

lemma size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

lemma size_le_self (a : ℕ) : Nat.size a ≤ a := Nat.size_le.2 Nat.lt_two_pow_self

lemma size_three_mul_add_le (X : ℕ) : Nat.size (3 * X + 2) ≤ Nat.size X + 2 := by
  rw [Nat.size_le, pow_add]
  have := Nat.lt_size_self X
  omega

lemma size_add_one_le (X : ℕ) : Nat.size (X + 1) ≤ Nat.size X + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self X
  omega

/-- The macro fuel is at most `n + size X`. -/
lemma fuelX_le (v : Vec n) {X : ℕ} (hv : ∀ i, |v i| ≤ X) : fuelX v ≤ n + Nat.size X := by
  unfold fuelX
  have hX : ∀ i, posPart v i ≤ X := fun i => by
    unfold posPart; split_ifs
    · exact (le_abs_self _).trans (hv i)
    · simpa using (neg_le_abs (v i)).trans (hv i)
  have h1 : height (posPart v) ≤ ((n * X : ℕ) : ℤ) := by
    calc height (posPart v) ≤ ∑ _i : Fin n, (X : ℤ) := Finset.sum_le_sum fun i _ => hX i
      _ = ((n * X : ℕ) : ℤ) := by simp
  have h2 : (height (posPart v)).toNat ≤ n * X := by omega
  calc Nat.size (height (posPart v)).toNat ≤ Nat.size (n * X) := Nat.size_le_size h2
    _ ≤ Nat.size n + Nat.size X := size_mul_le n X
    _ ≤ n + Nat.size X := Nat.add_le_add_right (size_le_self n) _

lemma CFPS_mono {n sa sa' s s' X X' Co : ℕ} (h1 : sa ≤ sa') (h2 : s ≤ s') (h3 : X ≤ X') :
    Affine.CFPS n sa s X Co ≤ Affine.CFPS n sa' s' X' Co := by
  unfold Affine.CFPS Affine.compPS Affine.fastPS Affine.RPS Affine.ePS Affine.nbPS
  gcongr

/-- One phase, in terms of the bit size `s` of the input bound. -/
def phaseP (n s : ℕ) : ℕ := cPhase n + Affine.CFPS n (s + 2) (s + 1) (n + s) (n + 1)

lemma phaseB_le (n X Xs : ℕ) (hXs : Xs ≤ n + Nat.size X) : phaseB n X Xs ≤ phaseP n (Nat.size X) := by
  unfold phaseB phaseP
  have := Affine.CF_le_CFPS n (3 * X + 2) (X + 1) Xs (n + 1)
  have := CFPS_mono (n := n) (Co := n + 1) (size_three_mul_add_le X) (size_add_one_le X) hXs
  omega

/-- **The polynomial `RP`** (in `n` and the bit size `s` of the entry bound of `v`; independent of `B`). -/
def RP (n s : ℕ) : ℕ :=
  cPreR n + (4 * (n + s) + 4 + (n * (Kd * (n + s) + 1) + 1) * phaseP n s)

/-- **The cost of the root test**: at most `RP n (size X)` steps when `|v_i| ≤ X`, for every `B`. -/
theorem cost_rootTestC_le (B : Mat n) (v : Vec n) {X : ℕ} (hv : ∀ i, |v i| ≤ X) :
    (rootTestC B v).cost ≤ RP n (Nat.size X) := by
  have h1 := cost_rootTestC_le' B v hv
  have h2 := fuelX_le v hv
  have h3 := phaseB_le n X (fuelX v) h2
  unfold RP
  have h4 : (n * (Kd * fuelX v + 1) + 1) * phaseB n X (fuelX v) ≤
      (n * (Kd * (n + Nat.size X) + 1) + 1) * phaseP n (Nat.size X) := by
    gcongr
  omega

end RootTest

end QuiverMutation

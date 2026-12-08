import QuiverMutation.Laurent.Weak

/-!
# From `ℤ[x^{±1}, y^{±1}]` to `ℤ[x^{±1}; y]` (Laurent phenomenon, part 7)

* `SZ n = ℤ[x^{±1}; y]` (Laurent in `x`, polynomial in `y`), its embedding `iS` into `Amb n`, and
  the subring **`laurentRing n = ℤ[x_1^{±1}, …, x_n^{±1}; y_1, …, y_n] ⊆ ℚ(x, y)`**, the range of
  `iS`.
* `σ j : SZ →+* SZ`, the specialisation `y_j ↦ 0`, and `ε j = (all variables ↦ 1) ∘ σ j : SZ →+* ℤ`.
* `Pos w`: `w = p / q` with `p, q ∈ SZ` and `ε_j(p), ε_j(q) > 0` for all `j`. Every cluster
  variable satisfies `Pos` (`pos_clusOf`): the exchange binomial is `y^α a + y^β b` with `α, β`
  of disjoint supports, so `ε_j` of its numerator is a sum of nonnegative terms one of which is
  positive (no cancellation).
* `mem_laurentRing_of_mem_Dsub`: `w ∈ ℤ[x^{±1}, y^{±1}]` and `Pos w` imply `w ∈ ℤ[x^{±1}; y]`
  (if `y^a w ∈ SZ` with `a_j > 0`, then `σ_j` kills `(y^a w)·q = y^a p` while `σ_j q ≠ 0`, so
  `y_j ∣ y^a w` in `SZ`; descend on `a`).
-/

namespace QuiverMutation.Laurent

open QuiverMutation QuiverMutation.FK AddMonoidAlgebra

variable {n : ℕ}

/-! ### `ℤ[x^{±1}; y]` -/

/-- Exponents `(a, h)` of the monomials `x^a y^h` with `h ≥ 0`. -/
abbrev PExp (n : ℕ) := (Fin n → ℤ) × (Fin n → ℕ)

/-- `ℤ[x_1^{±1}, …, x_n^{±1}; y_1, …, y_n]`. -/
abbrev SZ (n : ℕ) := AddMonoidAlgebra ℤ (PExp n)

/-- `(a, h) ↦ (a, h)`, `ℕ`-exponents viewed as `ℤ`-exponents. -/
def pincl : PExp n →+ LExp n where
  toFun e := (e.1, fun j => (e.2 j : ℤ))
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

lemma pincl_injective : Function.Injective (pincl (n := n)) := by
  intro a b h
  simp only [pincl, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h
  ext j
  · exact congrFun h.1 j
  · exact_mod_cast congrFun h.2 j

/-- The embedding `ℤ[x^{±1}; y] → ℚ(x, y)`. -/
noncomputable def iS : SZ n →+* Amb n := iD.comp (mapDomainRingHom ℤ pincl)

lemma iS_single (e : PExp n) (c : ℤ) : iS (single e c) = (c : Amb n) * mon (pincl e) := by
  simp [iS, iD_single]

lemma iS_injective : Function.Injective (iS (n := n)) :=
  iD_injective.comp (mapDomain_injective pincl_injective)

/-- **The subring `ℤ[x_1^{±1}, …, x_n^{±1}; y_1, …, y_n]` of `ℚ(x, y)`** (Laurent polynomials in `x`
whose coefficients are integer polynomials in `y`), the range of `iS`. -/
noncomputable def laurentRing (n : ℕ) : Subring (Amb n) := (iS (n := n)).range

lemma iS_mem (g : SZ n) : iS g ∈ laurentRing n := ⟨g, rfl⟩

/-- The monomial `x^a y^h` in `SZ`. -/
noncomputable def tsz (e : PExp n) : SZ n := single e 1

lemma tsz_add (e f : PExp n) : tsz (e + f) = tsz e * tsz f := by simp [tsz, single_mul_single]

lemma iS_tsz (e : PExp n) : iS (tsz e) = mon (pincl e) := by simp [tsz, iS_single]

/-- `y^α` for `α ∈ ℕ^n`. -/
noncomputable def yS (α : Fin n → ℕ) : SZ n := tsz (0, α)

lemma iS_yS (α : Fin n → ℕ) : iS (yS α) = ymon (fun j => (α j : ℤ)) := by
  rw [yS, iS_tsz]; rfl

lemma yS_add (α β : Fin n → ℕ) : yS (α + β) = yS α * yS β := by
  rw [yS, yS, yS, ← tsz_add]; simp

/-! ### The specialisation `y_j ↦ 0` and the evaluation `ε_j` -/

/-- `x^a y^h ↦ x^a y^h` if `h_j = 0`, else `0`. -/
noncomputable def sigMon (j : Fin n) : Multiplicative (PExp n) →* SZ n where
  toFun e := if e.toAdd.2 j = 0 then single e.toAdd 1 else 0
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' a b := by
    simp only [toAdd_mul, Prod.snd_add, Pi.add_apply, Nat.add_eq_zero_iff]
    by_cases ha : a.toAdd.2 j = 0 <;> by_cases hb : b.toAdd.2 j = 0 <;>
      simp [ha, hb, single_mul_single]

/-- The specialisation `y_j ↦ 0`. -/
noncomputable def sig (j : Fin n) : SZ n →+* SZ n :=
  (AddMonoidAlgebra.lift ℤ (SZ n) (PExp n) (sigMon j)).toRingHom

lemma sig_single (j : Fin n) (e : PExp n) (c : ℤ) :
    sig j (single e c) = if e.2 j = 0 then single e c else 0 := by
  simp only [sig, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single, sigMon,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  split_ifs <;> simp

/-- The augmentation (all variables `↦ 1`). -/
noncomputable def aug : SZ n →+* ℤ :=
  (AddMonoidAlgebra.lift ℤ ℤ (PExp n) 1).toRingHom

lemma aug_single (e : PExp n) (c : ℤ) : aug (single e c) = c := by
  simp [aug, AddMonoidAlgebra.lift_single]

/-- `ε_j`: `y_j ↦ 0`, every other variable `↦ 1`. -/
noncomputable def eps (j : Fin n) : SZ n →+* ℤ := aug.comp (sig j)

lemma eps_single (j : Fin n) (e : PExp n) (c : ℤ) :
    eps j (single e c) = if e.2 j = 0 then c else 0 := by
  simp only [eps, RingHom.comp_apply, sig_single]
  split_ifs <;> simp [aug_single]

lemma eps_tsz_nonneg (j : Fin n) (e : PExp n) : 0 ≤ eps j (tsz e) := by
  rw [tsz, eps_single]; split_ifs <;> simp

lemma eps_yS (j : Fin n) (α : Fin n → ℕ) : eps j (yS α) = if α j = 0 then 1 else 0 := by
  rw [yS, tsz, eps_single]

lemma sig_ne_zero_of_eps {j : Fin n} {q : SZ n} (h : eps j q ≠ 0) : sig j q ≠ 0 := by
  intro h0; apply h; rw [eps, RingHom.comp_apply, h0, map_zero]

/-! ### The invariant `Pos` -/

/-- `w = p / q` with `p, q ∈ ℤ[x^{±1}; y]` and `ε_j(p), ε_j(q) > 0` for every `j`. -/
def Pos (w : Amb n) : Prop :=
  ∃ p q : SZ n, (∀ j, 0 < eps j p) ∧ (∀ j, 0 < eps j q) ∧ w * iS q = iS p

lemma pos_one : Pos (1 : Amb n) := ⟨1, 1, fun j => by simp, fun j => by simp, by simp⟩

lemma pos_xinit (i : Fin n) : Pos (xinit i) := by
  refine ⟨tsz (Pi.single i 1, 0), 1, fun j => ?_, fun j => by simp, ?_⟩
  · rw [tsz, eps_single]; simp
  · rw [map_one, mul_one, iS_tsz]; rfl

lemma Pos.mul {a b : Amb n} (ha : Pos a) (hb : Pos b) : Pos (a * b) := by
  obtain ⟨p1, q1, hp1, hq1, e1⟩ := ha
  obtain ⟨p2, q2, hp2, hq2, e2⟩ := hb
  refine ⟨p1 * p2, q1 * q2, fun j => ?_, fun j => ?_, ?_⟩
  · rw [map_mul]; exact mul_pos (hp1 j) (hp2 j)
  · rw [map_mul]; exact mul_pos (hq1 j) (hq2 j)
  · rw [map_mul, map_mul, ← e1, ← e2]; ring

lemma Pos.pow {a : Amb n} (ha : Pos a) (k : ℕ) : Pos (a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact pos_one
  | succ k ih => rw [pow_succ]; exact ih.mul ha

lemma Pos.div {a b : Amb n} (ha : Pos a) (hb : Pos b) (hb0 : b ≠ 0) : Pos (a / b) := by
  obtain ⟨p1, q1, hp1, hq1, e1⟩ := ha
  obtain ⟨p2, q2, hp2, hq2, e2⟩ := hb
  refine ⟨p1 * q2, q1 * p2, fun j => ?_, fun j => ?_, ?_⟩
  · rw [map_mul]; exact mul_pos (hp1 j) (hq2 j)
  · rw [map_mul]; exact mul_pos (hq1 j) (hp2 j)
  · rw [map_mul, map_mul, ← e1, ← e2]
    field_simp

lemma Pos.zpow_pos {a : Amb n} (ha : Pos a) (z : ℤ) : Pos (a ^ pos z) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ pos z by unfold pos; omega)
  rw [hm, zpow_natCast]
  exact ha.pow m

lemma pos_prod (s : Finset (Fin n)) (f : Fin n → Amb n) (hf : ∀ i, Pos (f i)) :
    Pos (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact pos_one
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact (hf a).mul ih

/-- The exchange binomial `y^{[c]₊} a + y^{[−c]₊} b` preserves `Pos`. -/
lemma Pos.exch {a b : Amb n} (ha : Pos a) (hb : Pos b) (c : Fin n → ℤ) :
    Pos (ymon (fun j => pos (c j)) * a + ymon (fun j => pos (-c j)) * b) := by
  obtain ⟨p1, q1, hp1, hq1, e1⟩ := ha
  obtain ⟨p2, q2, hp2, hq2, e2⟩ := hb
  set α : Fin n → ℕ := fun j => (pos (c j)).toNat
  set β : Fin n → ℕ := fun j => (pos (-c j)).toNat
  have hα : ymon (fun j => pos (c j)) = iS (yS α) := by
    rw [iS_yS]; congr 1; funext j; simp only [α]; rw [Int.toNat_of_nonneg (by unfold pos; omega)]
  have hβ : ymon (fun j => pos (-c j)) = iS (yS β) := by
    rw [iS_yS]; congr 1; funext j; simp only [β]; rw [Int.toNat_of_nonneg (by unfold pos; omega)]
  refine ⟨yS α * p1 * q2 + yS β * p2 * q1, q1 * q2, fun j => ?_, fun j => ?_, ?_⟩
  · simp only [map_add, map_mul, eps_yS]
    have h1 := hp1 j; have h2 := hq2 j; have h3 := hp2 j; have h4 := hq1 j
    have hd : α j = 0 ∨ β j = 0 := by
      simp only [α, β]; unfold pos; omega
    have hA : 0 ≤ (if α j = 0 then (1 : ℤ) else 0) * eps j p1 * eps j q2 := by
      split_ifs
      · rw [one_mul]; exact (mul_pos h1 h2).le
      · simp
    have hB : 0 ≤ (if β j = 0 then (1 : ℤ) else 0) * eps j p2 * eps j q1 := by
      split_ifs
      · rw [one_mul]; exact (mul_pos h3 h4).le
      · simp
    rcases hd with hd | hd
    · have : 0 < (if α j = 0 then (1 : ℤ) else 0) * eps j p1 * eps j q2 := by
        rw [if_pos hd, one_mul]; exact mul_pos h1 h2
      linarith
    · have : 0 < (if β j = 0 then (1 : ℤ) else 0) * eps j p2 * eps j q1 := by
        rw [if_pos hd, one_mul]; exact mul_pos h3 h4
      linarith
  · rw [map_mul]; exact mul_pos (hq1 j) (hq2 j)
  · rw [hα, hβ]
    simp only [map_add, map_mul]
    rw [← e1, ← e2]; ring

/-- Every cluster variable satisfies `Pos`. -/
theorem pos_clusOf {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    Pos ((clusOf B0 ks).x l) := by
  induction ks using List.reverseRecOn generalizing l with
  | nil => exact pos_xinit l
  | append_singleton ks k ih =>
    rw [clusOf_append_singleton]
    simp only [CSeed.mutate]
    by_cases hl : l = k
    · subst hl
      rw [Function.update_self]
      refine Pos.div ?_ (ih l) (clusOf_x_ne_zero hB0 ks l)
      exact (pos_prod _ _ fun i => (ih i).zpow_pos _).exch
        (pos_prod _ _ fun i => (ih i).zpow_pos _) _
    · rw [Function.update_of_ne hl]; exact ih l

/-! ### Descent from `ℤ[x^{±1}, y^{±1}]` to `ℤ[x^{±1}; y]` -/

/-- Every element of `ℤ[x^{±1}, y^{±1}]` becomes an element of `ℤ[x^{±1}; y]` after multiplication
by some `y^a`. -/
lemma exists_yS_mul (W : DZ n) : ∃ (a : Fin n → ℕ) (W' : SZ n), iD W * iS (yS a) = iS W' := by
  induction W using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨a1, f', e1⟩ := hf
    obtain ⟨a2, g', e2⟩ := hg
    refine ⟨a1 + a2, f' * yS a2 + g' * yS a1, ?_⟩
    rw [yS_add, map_add, map_mul, map_add, map_mul, map_mul, ← e1, ← e2]; ring
  | single e c =>
    refine ⟨fun j => (-e.2 j).toNat, single (e.1, fun j => (e.2 j + (-e.2 j).toNat).toNat) c, ?_⟩
    rw [iD_single, iS_single, iS_yS, ymon, mul_assoc, ← mon_add]
    congr 2
    ext j
    · simp [pincl]
    · simp only [pincl, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.snd_add, Pi.add_apply]
      omega

/-- The shift `y^h ↦ y^{h - e_j}` on monomials with `h_j > 0` (and `0` otherwise). -/
noncomputable def shiftJ (j : Fin n) : SZ n →+ SZ n :=
  Finsupp.liftAddHom fun e => if e.2 j = 0 then 0
    else Finsupp.singleAddHom (e.1, Function.update e.2 j (e.2 j - 1))

lemma sig_add_shift (j : Fin n) (W : SZ n) :
    W = sig j W + yS (Pi.single j 1) * shiftJ j W := by
  induction W using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add, mul_add]
    conv_lhs => rw [hf, hg]
    abel
  | single e c =>
    rw [sig_single]
    have hs : shiftJ j (single e c) = if e.2 j = 0 then 0
        else single (e.1, Function.update e.2 j (e.2 j - 1)) c := by
      show Finsupp.liftAddHom _ (Finsupp.single e c) = _
      rw [Finsupp.liftAddHom_apply_single]
      split_ifs
      · rfl
      · rfl
    rw [hs]
    split_ifs with h
    · simp
    · rw [zero_add, yS, tsz, single_mul_single, one_mul]
      congr 1
      ext r
      · simp
      · by_cases hr : r = j
        · subst hr; simp; omega
        · simp [hr]

lemma yS_dvd_of_sig_eq_zero {j : Fin n} {W : SZ n} (h : sig j W = 0) :
    yS (Pi.single j 1) ∣ W := by
  rw [sig_add_shift j W, h, zero_add]
  exact dvd_mul_right _ _

/-- **Descent**: `w ∈ ℤ[x^{±1}, y^{±1}]` with `Pos w` lies in `ℤ[x^{±1}; y]`. -/
theorem mem_laurentRing_of_mem_Dsub {w : Amb n} (hw : w ∈ Dsub n) (hpos : Pos w) :
    w ∈ laurentRing n := by
  obtain ⟨W, rfl⟩ := hw
  obtain ⟨p, q, -, hq, epq⟩ := hpos
  obtain ⟨a, W', e0⟩ := exists_yS_mul W
  -- descend on `∑ a_j`
  suffices H : ∀ (N : ℕ) (a : Fin n → ℕ) (W' : SZ n), ∑ j, a j = N →
      iD W * iS (yS a) = iS W' → iD W ∈ laurentRing n from H _ a W' rfl e0
  intro N
  induction N with
  | zero =>
    intro a W' ha e
    have ha0 : a = 0 := by
      funext j
      exact (Finset.sum_eq_zero_iff.1 ha) j (Finset.mem_univ j)
    rw [ha0, show yS (0 : Fin n → ℕ) = 1 from rfl, map_one, mul_one] at e
    rw [e]; exact iS_mem _
  | succ N ih =>
    intro a W' ha e
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      simp [hcon] at ha
    -- `W' q = y^a p` in `SZ`
    have key : W' * q = yS a * p := by
      apply iS_injective
      rw [map_mul, map_mul, ← e, ← epq]; ring
    have hsig : sig j W' = 0 := by
      have h1 := congrArg (sig j) key
      rw [map_mul, map_mul, yS, tsz, sig_single, if_neg hj, zero_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right (sig_ne_zero_of_eps (hq j).ne')
    obtain ⟨W'', rfl⟩ := yS_dvd_of_sig_eq_zero hsig
    set a' := Function.update a j (a j - 1)
    have hsplit : a = a' + Pi.single j 1 := by
      funext r
      by_cases hr : r = j
      · subst hr; simp [a']; omega
      · simp [a', hr]
    refine ih a' W'' ?_ ?_
    · have : ∑ r, a r = ∑ r, a' r + 1 := by
        rw [hsplit]; simp only [Pi.add_apply]; rw [Finset.sum_add_distrib]; simp
      omega
    · have hy : iS (yS (Pi.single j 1) : SZ n) ≠ 0 := by
        rw [iS_yS]; exact ymon_ne_zero _
      apply mul_right_cancel₀ hy
      rw [← map_mul, mul_comm W'', map_mul (iS) (yS _) W'', mul_assoc, ← map_mul, ← yS_add,
        ← hsplit, e, map_mul, mul_comm]

/-- **The Laurent phenomenon with principal coefficients** [FZ IV, Prop. 3.6]. -/
theorem isClusterVar_mem_laurentRing {B0 : Mat n} (hB0 : IsSkew B0) {z : Amb n}
    (hz : IsClusterVar B0 z) : z ∈ laurentRing n := by
  refine mem_laurentRing_of_mem_Dsub (isClusterVar_mem_Dsub hB0 hz) ?_
  obtain ⟨ks, l, rfl⟩ := hz
  exact pos_clusOf hB0 ks l

end QuiverMutation.Laurent

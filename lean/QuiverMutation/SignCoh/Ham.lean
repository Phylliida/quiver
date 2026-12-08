import QuiverMutation.SignCoh.Group

/-!
# Hamiltonian derivations and their exponentials (MI.md §A)

* `wbrL B m m'`: the weighted bracket as a bilinear map; `wbr_ym`: on monomials it is
  `ω'((a,m),(b,m')) y^{a+b}` with `ω'((a,m),(b,m')) = aᵀBb + ⟨m',a⟩ − ⟨m,b⟩`.
* `ham B h m = {h, ·}` on weight `m` (`h` of weight `0`); `expG B h = (exp (ham B h m))_m`.
* `isGElt_expG`: `expG B h ∈ G B S` when `h` has no constant term and is supported in `S`.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ}

/-- The pairing `ω'((a,m),(b,m'))` of the principal extension. -/
def omp (B : Mat n) (a : Fin n →₀ ℕ) (m : Wt n) (b : Fin n →₀ ℕ) (m' : Wt n) : ℤ :=
  om B a b + pair m' a - pair m b

/-! ### The weighted bracket as a bilinear map -/

/-- The weighted bracket, bilinear. -/
noncomputable def wbrL (B : Mat n) (m m' : Wt n) : PS n →ₗ[ℚ] PS n →ₗ[ℚ] PS n :=
  LinearMap.mk₂ ℚ (wbr B m m')
    (fun F F' G => by ext c; simp only [coeff_wbr, map_add, add_mul, mul_add, sum_add_distrib])
    (fun r F G => by ext c; simp only [coeff_wbr, map_smul, smul_eq_mul, mul_sum]
                     exact Finset.sum_congr rfl fun p _ => by ring)
    (fun F G G' => by ext c; simp only [coeff_wbr, map_add, add_mul, mul_add, sum_add_distrib])
    (fun r F G => by ext c; simp only [coeff_wbr, map_smul, smul_eq_mul, mul_sum]
                     exact Finset.sum_congr rfl fun p _ => by ring)

@[simp] lemma wbrL_apply (B : Mat n) (m m' : Wt n) (F G : PS n) : wbrL B m m' F G = wbr B m m' F G := rfl

lemma wbr_ym (B : Mat n) (m m' : Wt n) (a b : Fin n →₀ ℕ) :
    wbr B m m' (ym a) (ym b) = ((omp B a m b m' : ℤ) : ℚ) • ym (a + b) := by
  classical
  ext c
  rw [coeff_wbr, coeff_smul]
  simp only [ym, coeff_monomial]
  by_cases hc : c = a + b
  · subst hc
    rw [Finset.sum_eq_single (a, b)]
    · simp [omp]
    · intro p _ hp
      by_cases h1 : p.1 = a
      · have h2 : p.2 ≠ b := fun h2 => hp (Prod.ext h1 h2)
        simp [h2]
      · simp [h1]
    · intro hab; exact (hab (mem_antidiagonal.2 rfl)).elim
  · rw [if_neg hc, mul_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [mem_antidiagonal] at hp
    by_cases h1 : p.1 = a
    · have h2 : p.2 ≠ b := fun h2 => hc (by rw [← hp, h1, h2])
      simp [h2]
    · simp [h1]

lemma DegGe.wbr (B : Mat n) (m m' : Wt n) {f : (Fin n →₀ ℕ) →+ ℕ} {d e : ℕ} {F G : PS n}
    (hF : DegGe f d F) (hG : DegGe f e G) : DegGe f (d + e) (wbr B m m' F G) := fun c hc => by
  rw [coeff_wbr] at hc
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [mem_antidiagonal] at hp
  have hne' := right_ne_zero_of_mul hne
  rw [← hp, map_add]
  exact Nat.add_le_add (hF _ (left_ne_zero_of_mul hne')) (hG _ (right_ne_zero_of_mul hne'))

lemma wbr_degAdd (B : Mat n) (m m' : Wt n) :
    ∀ d e F G, DegGe tdeg d F → DegGe tdeg e G → DegGe tdeg (d + e) (wbrL B m m' F G) :=
  fun _ _ _ _ hF hG => DegGe.wbr B m m' hF hG

/-- The multiplication map is degree additive. -/
lemma mul_degAdd : ∀ d e (F G : PS n), DegGe tdeg d F → DegGe tdeg e G →
    DegGe tdeg (d + e) (LinearMap.mul ℚ (PS n) F G) := fun _ _ _ _ hF hG => hF.mul hG

lemma isCont_left_of_degAdd (β : PS n →ₗ[ℚ] PS n →ₗ[ℚ] PS n)
    (hβ : ∀ d e F G, DegGe tdeg d F → DegGe tdeg e G → DegGe tdeg (d + e) (β F G)) (G : PS n) :
    IsCont (β.flip G) := fun d F hF => by simpa using hβ d 0 F G hF (DegGe.of_zero G)

lemma isCont_right_of_degAdd (β : PS n →ₗ[ℚ] PS n →ₗ[ℚ] PS n)
    (hβ : ∀ d e F G, DegGe tdeg d F → DegGe tdeg e G → DegGe tdeg (d + e) (β F G)) (F : PS n) :
    IsCont (β F) := fun d G hG => by simpa using hβ 0 d F G (DegGe.of_zero F) hG

/-! ### Hamiltonian derivations -/

/-- `ham B h m F = {h, F x^m} / x^m`. -/
noncomputable def ham (B : Mat n) (h : PS n) (m : Wt n) : PS n →ₗ[ℚ] PS n := wbrL B 0 m h

lemma ham_apply (B : Mat n) (h : PS n) (m : Wt n) (F : PS n) : ham B h m F = wbr B 0 m h F := rfl

lemma ham_isRaise (B : Mat n) {h : PS n} (h0 : DegGe tdeg 1 h) (m : Wt n) : IsRaise (ham B h m) :=
  fun d F hF => by rw [add_comm]; exact DegGe.wbr B 0 m h0 hF

lemma ham_ym (B : Mat n) (a : Fin n →₀ ℕ) (m : Wt n) (b : Fin n →₀ ℕ) :
    ham B (ym a) m (ym b) = ((omp B a 0 b m : ℤ) : ℚ) • ym (a + b) := wbr_ym B 0 m a b

lemma ym_mul_ym (a b : Fin n →₀ ℕ) : ym a * ym b = (ym (a + b) : PS n) := by
  simp [ym, monomial_mul_monomial]

lemma pair_bsh (B : Mat n) (a b : Fin n →₀ ℕ) : pair (bsh B b) a = om B a b := by
  simp only [pair, bsh, om, Matrix.mulVec, dotProduct, toL_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Reduction of multilinear identities to monomials -/

/-- `f` is additive, `ℚ`-homogeneous and does not lower the degree. -/
structure IsCL (f : PS n → PS n) : Prop where
  add : ∀ x y, f (x + y) = f x + f y
  smul : ∀ (r : ℚ) x, f (r • x) = r • f x
  cont : ∀ d x, DegGe tdeg d x → DegGe tdeg d (f x)

namespace IsCL

/-- The linear map of an `IsCL` function. -/
def toLin {f : PS n → PS n} (hf : IsCL f) : PS n →ₗ[ℚ] PS n where
  toFun := f
  map_add' := hf.add
  map_smul' := hf.smul

lemma ext {f g : PS n → PS n} (hf : IsCL f) (hg : IsCL g) (h : ∀ a, f (ym a) = g (ym a)) : f = g := by
  have := eq_of_monomial (T := hf.toLin) (T' := hg.toLin) hf.cont hg.cont h
  funext x; exact LinearMap.congr_fun this x

lemma ofLin (T : PS n →ₗ[ℚ] PS n) (hT : IsCont T) : IsCL (fun x => T x) :=
  ⟨T.map_add, fun r x => T.map_smul r x, hT⟩

lemma comp {f g : PS n → PS n} (hf : IsCL f) (hg : IsCL g) : IsCL (fun x => f (g x)) :=
  ⟨fun x y => by rw [hg.add, hf.add], fun r x => by rw [hg.smul, hf.smul],
    fun d x hx => hf.cont d _ (hg.cont d x hx)⟩

lemma add' {f g : PS n → PS n} (hf : IsCL f) (hg : IsCL g) : IsCL (fun x => f x + g x) :=
  ⟨fun x y => by rw [hf.add, hg.add]; abel, fun r x => by rw [hf.smul, hg.smul, smul_add],
    fun d x hx => (hf.cont d x hx).add (hg.cont d x hx)⟩

lemma id' : IsCL (fun x : PS n => x) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩

lemma const_mul (F : PS n) : IsCL (fun x => F * x) :=
  ⟨fun x y => mul_add F x y, fun r x => mul_smul_comm r F x,
    fun d x hx => by simpa using (DegGe.of_zero F).mul hx⟩

lemma mul_const (F : PS n) : IsCL (fun x => x * F) :=
  ⟨fun x y => add_mul x y F, fun r x => smul_mul_assoc r x F,
    fun d x hx => by simpa using hx.mul (DegGe.of_zero F)⟩

lemma wbr_left (B : Mat n) (m m' : Wt n) (G : PS n) : IsCL (fun x => wbr B m m' x G) :=
  ⟨fun x y => by simp [← wbrL_apply], fun r x => by simp [← wbrL_apply],
    fun d x hx => by simpa using DegGe.wbr B m m' hx (DegGe.of_zero G)⟩

lemma wbr_right (B : Mat n) (m m' : Wt n) (F : PS n) : IsCL (fun x => wbr B m m' F x) :=
  ⟨fun x y => by simp [← wbrL_apply], fun r x => by simp [← wbrL_apply],
    fun d x hx => by simpa using DegGe.wbr B m m' (DegGe.of_zero F) hx⟩

end IsCL

/-- Bilinear identities: check on monomials. -/
lemma bi_ext {P Q : PS n → PS n → PS n} (hP1 : ∀ y, IsCL (fun x => P x y)) (hP2 : ∀ x, IsCL (P x))
    (hQ1 : ∀ y, IsCL (fun x => Q x y)) (hQ2 : ∀ x, IsCL (Q x))
    (h : ∀ a b, P (ym a) (ym b) = Q (ym a) (ym b)) : ∀ x y, P x y = Q x y := by
  have h2 : ∀ a y, P (ym a) y = Q (ym a) y := fun a =>
    congrFun (IsCL.ext (hP2 _) (hQ2 _) (h a))
  intro x y
  exact congrFun (IsCL.ext (hP1 y) (hQ1 y) (fun a => h2 a y)) x

/-- Trilinear identities: check on monomials. -/
lemma tri_ext {P Q : PS n → PS n → PS n → PS n}
    (hP1 : ∀ y z, IsCL (fun x => P x y z)) (hP2 : ∀ x z, IsCL (fun y => P x y z))
    (hP3 : ∀ x y, IsCL (P x y))
    (hQ1 : ∀ y z, IsCL (fun x => Q x y z)) (hQ2 : ∀ x z, IsCL (fun y => Q x y z))
    (hQ3 : ∀ x y, IsCL (Q x y))
    (h : ∀ a b c, P (ym a) (ym b) (ym c) = Q (ym a) (ym b) (ym c)) : ∀ x y z, P x y z = Q x y z := by
  have h2 : ∀ a y z, P (ym a) y z = Q (ym a) y z := fun a =>
    bi_ext (fun z => hP2 _ z) (fun y => hP3 _ y) (fun z => hQ2 _ z) (fun y => hQ3 _ y) (h a)
  intro x y z
  exact congrFun (IsCL.ext (hP1 y z) (hQ1 y z) (fun a => h2 a y z)) x

/-! ### Derivation identities -/

/-- The weight-0 `h` acts by a twisted derivation of the product. -/
lemma ham_mul (B : Mat n) (m m' : Wt n) (h F G : PS n) :
    ham B h (m + m') (F * G) = ham B h m F * G + F * ham B h m' G := by
  refine tri_ext (P := fun h F G => ham B h (m + m') (F * G))
    (Q := fun h F G => ham B h m F * G + F * ham B h m' G) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h F G
  · intro y z; exact IsCL.wbr_left B 0 _ _
  · intro x z; exact (IsCL.wbr_right B 0 _ x).comp (IsCL.mul_const z)
  · intro x y; exact (IsCL.wbr_right B 0 _ x).comp (IsCL.const_mul y)
  · intro y z
    exact ((IsCL.mul_const z).comp (IsCL.wbr_left B 0 m y)).add'
      ((IsCL.const_mul y).comp (IsCL.wbr_left B 0 m' z))
  · intro x z
    exact ((IsCL.mul_const z).comp (IsCL.wbr_right B 0 m x)).add' (IsCL.mul_const _)
  · intro x y
    exact (IsCL.const_mul _).add' ((IsCL.const_mul y).comp (IsCL.wbr_right B 0 m' x))
  · intro a b c
    simp only [ym_mul_ym, ham_ym, smul_mul_assoc, mul_smul_comm, ym_mul_ym]
    rw [show a + b + c = a + (b + c) by abel, show b + (a + c) = a + (b + c) by abel, ← add_smul]
    congr 1
    simp only [omp, om_add_right, pair_add_left, pair_zero_left]; push_cast; ring

/-- `t`-fixing: `{h, y^b F x^m} = y^b {h, F x^{m+Bb}}`. -/
lemma ham_tfix (B : Mat n) (m : Wt n) (b : Fin n →₀ ℕ) (h F : PS n) :
    ham B h m (ym b * F) = ym b * ham B h (m + bsh B b) F := by
  refine bi_ext (P := fun h F => ham B h m (ym b * F))
    (Q := fun h F => ym b * ham B h (m + bsh B b) F) ?_ ?_ ?_ ?_ ?_ h F
  · intro y; exact IsCL.wbr_left B 0 _ _
  · intro x; exact (IsCL.wbr_right B 0 _ x).comp (IsCL.const_mul _)
  · intro y; exact (IsCL.const_mul _).comp (IsCL.wbr_left B 0 _ y)
  · intro x; exact (IsCL.const_mul _).comp (IsCL.wbr_right B 0 _ x)
  · intro a e
    simp only [ym_mul_ym, ham_ym, mul_smul_comm]
    rw [show a + (b + e) = b + (a + e) by abel]
    congr 1
    simp only [omp, om_add_right, pair_add_left, pair_zero_left, pair_bsh]; push_cast; ring

/-- The scalar Jacobi identity for `ω'`. -/
lemma omp_jacobi (B : Mat n) (hB : IsSkew B) (a b c : Fin n →₀ ℕ) (m m' : Wt n) :
    omp B a 0 (b + c) (m + m') * omp B b m c m' =
      omp B a 0 b m * omp B (a + b) m c m' + omp B a 0 c m' * omp B b m (a + c) m' := by
  simp only [omp, om_add_left, om_add_right, pair_add_left, pair_add_right, pair_zero_left,
    om_swap B hB b a]
  ring

/-- The Jacobi identity: `{h, ·}` is a derivation of the weighted bracket. -/
lemma ham_wbr (B : Mat n) (hB : IsSkew B) (m m' : Wt n) (h F G : PS n) :
    ham B h (m + m') (wbr B m m' F G) = wbr B m m' (ham B h m F) G + wbr B m m' F (ham B h m' G) := by
  refine tri_ext (P := fun h F G => ham B h (m + m') (wbr B m m' F G))
    (Q := fun h F G => wbr B m m' (ham B h m F) G + wbr B m m' F (ham B h m' G))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h F G
  · intro y z; exact IsCL.wbr_left B 0 _ _
  · intro x z; exact (IsCL.wbr_right B 0 _ x).comp (IsCL.wbr_left B m m' z)
  · intro x y; exact (IsCL.wbr_right B 0 _ x).comp (IsCL.wbr_right B m m' y)
  · intro y z
    exact ((IsCL.wbr_left B m m' z).comp (IsCL.wbr_left B 0 m y)).add'
      ((IsCL.wbr_right B m m' y).comp (IsCL.wbr_left B 0 m' z))
  · intro x z
    exact ((IsCL.wbr_left B m m' z).comp (IsCL.wbr_right B 0 m x)).add' (IsCL.wbr_left B m m' _)
  · intro x y
    exact (IsCL.wbr_right B m m' _).add' ((IsCL.wbr_right B m m' y).comp (IsCL.wbr_right B 0 m' x))
  · intro a b c
    show ham B (ym a) (m + m') (wbr B m m' (ym b) (ym c)) =
      wbr B m m' (ham B (ym a) m (ym b)) (ym c) + wbr B m m' (ym b) (ham B (ym a) m' (ym c))
    rw [wbr_ym, ham_ym, ham_ym, map_smul, ham_ym, ← wbrL_apply, ← wbrL_apply, map_smul,
      LinearMap.smul_apply, map_smul, wbrL_apply, wbrL_apply, wbr_ym, wbr_ym, smul_smul, smul_smul,
      smul_smul]
    rw [show a + b + c = a + (b + c) by abel, show b + (a + c) = a + (b + c) by abel, ← add_smul]
    congr 1
    have h := congrArg (fun z : ℤ => (z : ℚ)) (omp_jacobi B hB a b c m m')
    push_cast at h
    linarith [h]

/-! ### The exponential of a Hamiltonian -/

lemma degGe_one_of_coeff_zero {h : PS n} (h0 : coeff 0 h = 0) : DegGe tdeg 1 h := fun a ha => by
  by_contra hlt
  have h1 : Finsupp.degree a = 0 := Nat.lt_one_iff.1 (not_le.1 hlt)
  have : a = 0 := (Finsupp.degree_eq_zero_iff a).1 h1
  exact ha (this ▸ h0)

lemma SuppIn.dsum {S : Set (Fin n →₀ ℕ)} {X : ℕ → PS n} (hX : ∀ k, SuppIn S (X k)) :
    SuppIn S (dsum X) := fun a ha0 ha => by
  rw [coeff_dsum] at ha
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  exact hX k a ha0 hk

lemma SuppIn.smul {S : Set (Fin n →₀ ℕ)} {F : PS n} (hF : SuppIn S F) (r : ℚ) : SuppIn S (r • F) :=
  fun a ha0 ha => hF a ha0 (by intro h; apply ha; simp [h])

lemma SuppIn.ham {B : Mat n} {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) {h F : PS n} (h0 : coeff 0 h = 0)
    (hh : SuppIn S h) (hF : SuppIn S F) (m : Wt n) : SuppIn S (ham B h m F) := fun c _ hc => by
  rw [ham_apply, coeff_wbr] at hc
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [mem_antidiagonal] at hp
  have hne' := right_ne_zero_of_mul hne
  have h1 : coeff p.1 h ≠ 0 := left_ne_zero_of_mul hne'
  have h2 : coeff p.2 F ≠ 0 := right_ne_zero_of_mul hne'
  have hp1 : p.1 ≠ 0 := fun e => h1 (e ▸ h0)
  rw [← hp]
  by_cases hp2 : p.2 = 0
  · rw [hp2, add_zero]; exact hh _ hp1 h1
  · exact hS _ _ (hh _ hp1 h1) (hF _ hp2 h2)

lemma suppIn_one (S : Set (Fin n →₀ ℕ)) : SuppIn S (1 : PS n) := fun a ha h => by
  exfalso; apply h; classical simp [coeff_one, ha]

/-- `exp {h, ·}` on every weight. -/
noncomputable def expG (B : Mat n) (h : PS n) : OpFam n := fun m => opExp (ham B h m)

lemma ham_pow_tfix (B : Mat n) (h : PS n) (m : Wt n) (b : Fin n →₀ ℕ) (k : ℕ) (F : PS n) :
    (ham B h m ^ k) (ym b * F) = ym b * (ham B h (m + bsh B b) ^ k) F := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, ham_tfix, pow_succ', Module.End.mul_apply]

/-- **`exp {h, ·}` is a group element.** -/
theorem isGElt_expG (B : Mat n) (hB : IsSkew B) {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S)
    {h : PS n} (h0 : coeff 0 h = 0) (hh : SuppIn S h) : IsGElt B S (expG B h) := by
  have hd := degGe_one_of_coeff_zero h0
  have hr : ∀ m, IsRaise (ham B h m) := ham_isRaise B hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m d F hF
    have e : (1 - expG B h m) F = -((opExp (ham B h m) - 1) F) := by
      simp [expG]
    rw [e]; exact (opExp_sub_isRaise (hr m) d F hF).neg
  · intro m m' F G
    exact opExp_bilin (LinearMap.mul ℚ (PS n)) mul_degAdd (hr m) (hr m') (hr (m + m'))
      (fun F G => ham_mul B m m' h F G) F G
  · intro m b F
    refine eq_of_eqUpTo fun N => ?_
    refine (opExp_eqUpTo (hr m) N _).trans ?_
    refine EqUpTo.trans ?_ ((EqUpTo.refl (ym b)).mul (opExp_eqUpTo (hr (m + bsh B b)) N F)).symm
    rw [expPart, expPart, Finset.mul_sum]
    refine EqUpTo.sum _ fun k _ => ?_
    rw [ham_pow_tfix, mul_smul_comm]; exact EqUpTo.refl _
  · intro m m' F G
    exact opExp_bilin (wbrL B m m') (wbr_degAdd B m m') (hr m) (hr m') (hr (m + m'))
      (fun F G => ham_wbr B hB m m' h F G) F G
  · intro m
    have hk : ∀ k, SuppIn S ((ham B h m ^ k) 1) := by
      intro k
      induction k with
      | zero => simpa using suppIn_one S
      | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact SuppIn.ham hS h0 hh ih m
    exact SuppIn.dsum fun k => (hk k).smul _

end QuiverMutation.SignCoh

import QuiverMutation.SignCoh.CSD
import QuiverMutation.SignCoh.MIConj

/-!
# Change of monoid (POS blueprint §2.1 CM; `docs/formalization-survey/pos/CSDPOS.md` A7)

For `v : Fin j → (Fin k →₀ ℕ)` with all `v a ≠ 0` let `π = pushE v : ℕʲ → ℕᵏ`, `x ↦ Σ_a x_a v_a`, and
`pushPS v : ℚ[[y_1..y_j]] → ℚ[[y_1..y_k]]` the substitution `y_a ↦ y^{v_a}`. With the pulled-back matrix
`pullB B v` (`(a,b) ↦ ω(v_a, v_b)`) and pulled-back weights `pullW v m` (`a ↦ ⟨m, v_a⟩`):
* `pushPS_ham`: `π_* {h, F}_{m∘π} = {π_* h, π_* F}_m`;
* `pushPS_expG`: `π_* ∘ exp{h,·}_{m∘π} = exp{π_*h,·}_m ∘ π_*`;
* `pushHom`: the induced group homomorphism `G(pullB B v, T) → G(B, π T)`, `φ ↦ exp{π_*(log φ), ·}`
  (a homomorphism because elements are determined by their values `U_m = Φ_m(1)`, `IsGElt.ext`).

This is the algebraic form of GHKK's "change of monoid trick" (GHKK, arXiv:1411.1394, App. C.3, Step I).
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {j k : ℕ}

/-! ### The exponent map -/

/-- The exponent map `x ↦ Σ_a x_a v_a`. -/
noncomputable def pushE (v : Fin j → (Fin k →₀ ℕ)) : (Fin j →₀ ℕ) →+ (Fin k →₀ ℕ) where
  toFun x := ∑ a, x a • v a
  map_zero' := by simp
  map_add' x y := by simp [add_smul, sum_add_distrib]

lemma pushE_apply (v : Fin j → (Fin k →₀ ℕ)) (x : Fin j →₀ ℕ) : pushE v x = ∑ a, x a • v a := rfl

lemma tdeg_pushE (v : Fin j → (Fin k →₀ ℕ)) (x : Fin j →₀ ℕ) :
    tdeg (pushE v x) = ∑ a, x a * tdeg (v a) := by
  rw [pushE_apply, map_sum]
  simp [map_nsmul]

lemma tdeg_eq_sum (x : Fin j →₀ ℕ) : tdeg x = ∑ a, x a := Finsupp.degree_eq_sum x

lemma one_le_tdeg {c : Fin k →₀ ℕ} (hc : c ≠ 0) : 1 ≤ tdeg c := by
  by_contra h
  have h0 : tdeg c = 0 := by omega
  exact hc ((Finsupp.degree_eq_zero_iff c).1 h0)

lemma tdeg_le_pushE {v : Fin j → (Fin k →₀ ℕ)} (hv : ∀ a, v a ≠ 0) (x : Fin j →₀ ℕ) :
    tdeg x ≤ tdeg (pushE v x) := by
  rw [tdeg_pushE, tdeg_eq_sum]
  exact Finset.sum_le_sum fun a _ => Nat.le_mul_of_pos_right _ (one_le_tdeg (hv a))

lemma pushE_eq_zero_iff {v : Fin j → (Fin k →₀ ℕ)} (hv : ∀ a, v a ≠ 0) (x : Fin j →₀ ℕ) :
    pushE v x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have := tdeg_le_pushE hv x
    rw [h, map_zero] at this
    have h0 : tdeg x = 0 := by omega
    exact (Finsupp.degree_eq_zero_iff x).1 h0
  · rintro rfl; simp

/-! ### The substitution `y_a ↦ y^{v_a}` -/

lemma hasSubst_mono {v : Fin j → (Fin k →₀ ℕ)} (hv : ∀ a, v a ≠ 0) :
    HasSubst (fun a => (monomial (v a) (1 : ℚ) : PS k)) :=
  hasSubst_of_constantCoeff_zero fun a => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial, if_neg (Ne.symm (hv a))]

/-- The substitution `y_a ↦ y^{v_a}` as a `ℚ`-algebra map. -/
noncomputable def pushPS {v : Fin j → (Fin k →₀ ℕ)} (hv : ∀ a, v a ≠ 0) : PS j →ₐ[ℚ] PS k :=
  substAlgHom (hasSubst_mono hv)

variable {v : Fin j → (Fin k →₀ ℕ)} (hv : ∀ a, v a ≠ 0)

lemma prod_monomial_pow (d : Fin j →₀ ℕ) :
    (d.prod fun s e => (monomial (v s) (1 : ℚ) : PS k) ^ e) = monomial (pushE v d) 1 := by
  classical
  simp only [monomial_pow, one_pow, Finsupp.prod]
  rw [prod_monomial, prod_const_one, pushE_apply]
  refine congrArg (fun e => (monomial e (1 : ℚ) : PS k)) ?_
  exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => by
    simp [Finsupp.notMem_support_iff.1 ha]

lemma pushPS_monomial (x : Fin j →₀ ℕ) (r : ℚ) :
    pushPS hv (monomial x r) = monomial (pushE v x) r := by
  rw [pushPS, substAlgHom_monomial, prod_monomial_pow, MvPowerSeries.algebraMap_apply]
  classical
  ext c
  simp [coeff_C_mul, coeff_monomial]

lemma pushPS_ym (x : Fin j →₀ ℕ) : pushPS hv (ym x) = ym (pushE v x) := pushPS_monomial hv x 1

/-- The fibre of `π` over `c` (a finite set: `tdeg x ≤ tdeg (π x)`). -/
noncomputable def fib (v : Fin j → (Fin k →₀ ℕ)) (c : Fin k →₀ ℕ) : Finset (Fin j →₀ ℕ) :=
  (lowExps j (tdeg c)).filter fun x => pushE v x = c

include hv in
lemma mem_fib {c : Fin k →₀ ℕ} {x : Fin j →₀ ℕ} : x ∈ fib v c ↔ pushE v x = c := by
  rw [fib, mem_filter, mem_lowExps]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ tdeg_le_pushE hv x, h⟩⟩

lemma coeff_pushPS (F : PS j) (c : Fin k →₀ ℕ) :
    coeff c (pushPS hv F) = ∑ x ∈ fib v c, coeff x F := by
  classical
  rw [pushPS, coe_substAlgHom, coeff_subst (hasSubst_mono hv)]
  simp only [prod_monomial_pow, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [finsum_eq_sum_of_support_subset (s := fib v c)]
  · exact Finset.sum_congr rfl fun x hx => if_pos ((mem_fib hv).1 hx).symm
  · intro x hx
    rw [Function.mem_support] at hx
    by_cases h : c = pushE v x
    · exact (mem_fib hv).2 h.symm
    · exact absurd (if_neg h) hx

lemma coeff_zero_pushPS (F : PS j) : coeff 0 (pushPS hv F) = coeff 0 F := by
  rw [coeff_pushPS hv]
  have : fib v 0 = {0} := by
    ext x; rw [mem_fib hv, pushE_eq_zero_iff hv, mem_singleton]
  rw [this, sum_singleton]

lemma DegGe.pushPS {d : ℕ} {F : PS j} (hF : DegGe tdeg d F) : DegGe tdeg d (pushPS hv F) := by
  intro c hc
  rw [coeff_pushPS hv] at hc
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have := hF x hne
  have h2 := tdeg_le_pushE hv x
  rw [(mem_fib hv).1 hx] at h2
  omega

lemma suppIn_pushPS {T : Set (Fin j →₀ ℕ)} {F : PS j} (hF : SuppIn T F) :
    SuppIn (pushE v '' T) (pushPS hv F) := by
  intro c hc0 hc
  rw [coeff_pushPS hv] at hc
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hxc := (mem_fib hv).1 hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hc0 (by rw [← hxc, map_zero])
  exact ⟨x, hF x hx0 hne, hxc⟩

/-- Linear maps `PS j → PS k` that do not lower degrees agree if they agree on monomials. -/
theorem eq_of_monomial_cross {T T' : PS j →ₗ[ℚ] PS k}
    (hT : ∀ d F, DegGe tdeg d F → DegGe tdeg d (T F)) (hT' : ∀ d F, DegGe tdeg d F → DegGe tdeg d (T' F))
    (hmon : ∀ a, T (ym a) = T' (ym a)) (F : PS j) : T F = T' F := by
  refine eq_of_eqUpTo fun N => ?_
  have e : ∀ S : PS j →ₗ[ℚ] PS k, S (SignCoh.trunc N F) = ∑ a ∈ lowExps j N, coeff a F • S (ym a) := by
    intro S
    simp only [SignCoh.trunc, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_smul]; congr 1
    ext b; classical simp [coeff_monomial]
  have hd : DegGe tdeg (N + 1) (F - SignCoh.trunc N F) := (trunc_eqUpTo N F).symm.degGe
  have h1 : EqUpTo N (T F) (T (SignCoh.trunc N F)) := EqUpTo.of_degGe (by rw [← map_sub]; exact hT _ _ hd)
  have h2 : EqUpTo N (T' F) (T' (SignCoh.trunc N F)) := EqUpTo.of_degGe (by rw [← map_sub]; exact hT' _ _ hd)
  rw [e T] at h1; rw [e T'] at h2
  simp only [hmon] at h1
  exact h1.trans h2.symm


/-! ### Pulled-back matrix and weights -/

/-- The pulled-back exchange matrix `B''_{ab} = ω(v_a, v_b)`. -/
def pullB (B : Mat k) (v : Fin j → (Fin k →₀ ℕ)) : Mat j := fun a b => om B (v a) (v b)

/-- The pulled-back weight `a ↦ ⟨m, v_a⟩`. -/
def pullW (v : Fin j → (Fin k →₀ ℕ)) (m : Wt k) : Wt j := fun a => pair m (v a)

@[simp] lemma pullW_zero (v : Fin j → (Fin k →₀ ℕ)) : pullW v 0 = 0 := by
  funext a; simp [pullW]

/-- `ω(·, c)` as an additive map. -/
def omL (B : Mat k) (c : Fin k →₀ ℕ) : (Fin k →₀ ℕ) →+ ℤ where
  toFun a := om B a c
  map_zero' := om_zero_left B c
  map_add' a a' := om_add_left B a a' c

/-- `ω(c, ·)` as an additive map. -/
def omR (B : Mat k) (c : Fin k →₀ ℕ) : (Fin k →₀ ℕ) →+ ℤ where
  toFun a := om B c a
  map_zero' := om_zero_right B c
  map_add' a a' := om_add_right B c a a'

/-- `⟨m, ·⟩` as an additive map. -/
def pairL (m : Wt k) : (Fin k →₀ ℕ) →+ ℤ where
  toFun a := pair m a
  map_zero' := pair_zero_right m
  map_add' a a' := pair_add_right m a a'

lemma om_pushE_left (B : Mat k) (x : Fin j →₀ ℕ) (c : Fin k →₀ ℕ) :
    om B (pushE v x) c = ∑ a, (x a : ℤ) * om B (v a) c := by
  change omL B c (pushE v x) = _
  rw [pushE_apply, map_sum]
  simp [map_nsmul, omL]

lemma om_pushE_right (B : Mat k) (c : Fin k →₀ ℕ) (x : Fin j →₀ ℕ) :
    om B c (pushE v x) = ∑ a, (x a : ℤ) * om B c (v a) := by
  change omR B c (pushE v x) = _
  rw [pushE_apply, map_sum]
  simp [map_nsmul, omR]

lemma pair_pushE (m : Wt k) (x : Fin j →₀ ℕ) : pair m (pushE v x) = pair (pullW v m) x := by
  change pairL m (pushE v x) = _
  rw [pushE_apply, map_sum]
  simp [map_nsmul, pairL, pair, pullW, mul_comm]

lemma om_pullB (B : Mat k) (x y : Fin j →₀ ℕ) : om (pullB B v) x y = om B (pushE v x) (pushE v y) := by
  rw [om_pushE_left]
  simp only [om_pushE_right]
  show ∑ a, ∑ b, (x a : ℤ) * pullB B v a b * y b = _
  simp only [pullB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma isSkew_pullB {B : Mat k} (hB : IsSkew B) : IsSkew (pullB B v) := fun a b => by
  simp only [pullB]; exact om_swap B hB (v a) (v b)

/-! ### Intertwining -/

lemma DegGe.ham' (B : Mat j) (h : PS j) (m : Wt j) {d : ℕ} {F : PS j} (hF : DegGe tdeg d F) :
    DegGe tdeg d (ham B h m F) := by
  have := DegGe.wbr B 0 m (DegGe.of_zero h) hF
  simpa [ham_apply] using this

lemma DegGe.ham_left (B : Mat j) (F : PS j) (m : Wt j) {d : ℕ} {h : PS j} (hh : DegGe tdeg d h) :
    DegGe tdeg d (ham B h m F) := by
  have := DegGe.wbr B 0 m hh (DegGe.of_zero F)
  simpa [ham_apply] using this

lemma pushPS_ham (B : Mat k) (h F : PS j) (m : Wt k) :
    pushPS hv (ham (pullB B v) h (pullW v m) F) = ham B (pushPS hv h) m (pushPS hv F) := by
  -- step 1: reduce to monomials in `F`
  have step2 : ∀ x : Fin j →₀ ℕ, ∀ h : PS j,
      pushPS hv (ham (pullB B v) h (pullW v m) (ym x)) = ham B (pushPS hv h) m (pushPS hv (ym x)) := by
    intro x h
    refine eq_of_monomial_cross (T := (pushPS hv).toLinearMap ∘ₗ (wbrL (pullB B v) 0 (pullW v m)).flip (ym x))
      (T' := ((wbrL B 0 m).flip (pushPS hv (ym x))) ∘ₗ (pushPS hv).toLinearMap) ?_ ?_ ?_ h
    · intro d F hF
      exact DegGe.pushPS hv (DegGe.ham_left _ _ _ hF)
    · intro d F hF
      exact DegGe.ham_left _ _ _ (DegGe.pushPS hv hF)
    · intro a
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply, wbrL_apply,
        AlgHom.toLinearMap_apply, ← ham_apply, ham_ym, map_smul, pushPS_ym, map_add]
      congr 2
      simp only [omp, om_pullB, pair_pushE, pair_zero_left, pullW_zero]
  refine eq_of_monomial_cross (T := (pushPS hv).toLinearMap ∘ₗ ham (pullB B v) h (pullW v m))
    (T' := ham B (pushPS hv h) m ∘ₗ (pushPS hv).toLinearMap) ?_ ?_ ?_ F
  · intro d F hF
    exact DegGe.pushPS hv (DegGe.ham' _ _ _ hF)
  · intro d F hF
    exact DegGe.ham' _ _ _ (DegGe.pushPS hv hF)
  · intro a
    exact step2 a h

lemma pushPS_dsum {X : ℕ → PS j} (hX : ∀ i, DegGe tdeg i (X i)) :
    pushPS hv (dsum X) = dsum fun i => pushPS hv (X i) := by
  ext c
  rw [coeff_pushPS hv, coeff_dsum]
  simp only [coeff_dsum, coeff_pushPS hv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxc := (mem_fib hv).1 hx
  refine Finset.sum_subset (Finset.range_subset_range.2 ?_) fun i hi hi' => ?_
  · have := tdeg_le_pushE hv x
    rw [hxc] at this
    omega
  · by_contra hne
    have := hX i x hne
    simp only [Finset.mem_range] at hi'
    omega

lemma pushPS_hamPow (B : Mat k) (h F : PS j) (m : Wt k) (i : ℕ) :
    pushPS hv ((ham (pullB B v) h (pullW v m) ^ i) F) = (ham B (pushPS hv h) m ^ i) (pushPS hv F) := by
  induction i generalizing F with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, pushPS_ham]

/-- **Intertwining of the exponentials**: `π_* ∘ exp{h,·}_{m∘π} = exp{π_*h,·}_m ∘ π_*`. -/
theorem pushPS_expG (B : Mat k) {h : PS j} (h0 : coeff 0 h = 0) (m : Wt k) (F : PS j) :
    pushPS hv (expG (pullB B v) h (pullW v m) F) = expG B (pushPS hv h) m (pushPS hv F) := by
  simp only [expG, opExp_apply]
  rw [pushPS_dsum hv]
  · congr 1; funext i
    rw [map_smul, pushPS_hamPow]
  · intro i
    exact DegGe.smul _ ((ham_isRaise _ (degGe_one_of_coeff_zero h0) _).pow_degGe i F)

/-! ### The induced homomorphism of structure groups -/

lemma addClosed_image {T : Set (Fin j →₀ ℕ)} (hT : AddClosed T) : AddClosed (pushE v '' T) := by
  rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  exact ⟨x + y, hT x y hx hy, map_add _ _ _⟩

include hv in
lemma zero_not_mem_image {T : Set (Fin j →₀ ℕ)} (hT0 : (0 : Fin j →₀ ℕ) ∉ T) :
    (0 : Fin k →₀ ℕ) ∉ pushE v '' T := by
  rintro ⟨x, hx, hx0⟩
  rw [pushE_eq_zero_iff hv] at hx0
  exact hT0 (hx0 ▸ hx)

variable {B : Mat k} (hB : IsSkew B) {T : Set (Fin j →₀ ℕ)} (hT : AddClosed T)

/-- The pushed-forward Hamiltonian of `φ`. -/
noncomputable def pushLog (φ : (OpFam j)ˣ) : PS k := pushPS hv (logG (pullB B v) φ.val)

include hB in
lemma pushLog_coeff_zero {φ : (OpFam j)ˣ} (hφ : φ ∈ G (pullB B v) T hT) : coeff 0 (pushLog hv φ (B := B)) = 0 := by
  rw [pushLog, coeff_zero_pushPS]
  exact (log_exists (isSkew_pullB hB) hT hφ).1

include hB in
lemma pushLog_supp {φ : (OpFam j)ˣ} (hφ : φ ∈ G (pullB B v) T hT) :
    SuppIn (pushE v '' T) (pushLog hv φ (B := B)) :=
  suppIn_pushPS hv (log_exists (isSkew_pullB hB) hT hφ).2.1

/-- The pushed-forward element. -/
noncomputable def pushU (φ : G (pullB B v) T hT) : (OpFam k)ˣ :=
  expU hB (addClosed_image hT) (pushLog_coeff_zero hv hB hT φ.2) (pushLog_supp hv hB hT φ.2)

lemma pushU_mem (φ : G (pullB B v) T hT) : pushU hv hB hT φ ∈ G B (pushE v '' T) (addClosed_image hT) :=
  expU_mem _ _ _ _

/-- `π_*φ` on pushed-forward series. -/
theorem pushU_apply (φ : G (pullB B v) T hT) (m : Wt k) (F : PS j) :
    (pushU hv hB hT φ).val m (pushPS hv F) = pushPS hv (φ.1.val (pullW v m) F) := by
  rw [pushU, expU_val, pushLog, ← pushPS_expG hv B (log_exists (isSkew_pullB hB) hT φ.2).1,
    (log_exists (isSkew_pullB hB) hT φ.2).2.2]

theorem pushU_one_apply (φ : G (pullB B v) T hT) (m : Wt k) :
    (pushU hv hB hT φ).val m 1 = pushPS hv (φ.1.val (pullW v m) 1) := by
  have := pushU_apply hv hB hT φ m 1
  rwa [show (pushPS hv) (1 : PS j) = 1 from map_one _] at this

/-- **The change-of-monoid homomorphism** `G(pullB B v, T) → G(B, π T)`. -/
noncomputable def pushHom : G (pullB B v) T hT →* G B (pushE v '' T) (addClosed_image hT) where
  toFun φ := ⟨pushU hv hB hT φ, pushU_mem hv hB hT φ⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    refine IsGElt.ext (pushU_mem hv hB hT 1) (IsGElt.one (S := pushE v '' T)) fun m => ?_
    rw [pushU_one_apply]
    simp
  map_mul' φ ψ := by
    apply Subtype.ext; apply Units.ext
    refine IsGElt.ext (pushU_mem hv hB hT (φ * ψ))
      ((G B (pushE v '' T) (addClosed_image hT)).mul_mem (pushU_mem hv hB hT φ) (pushU_mem hv hB hT ψ))
      fun m => ?_
    rw [pushU_one_apply]
    show pushPS hv (φ.1.val (pullW v m) (ψ.1.val (pullW v m) 1)) =
      (pushU hv hB hT φ).val m ((pushU hv hB hT ψ).val m 1)
    rw [pushU_one_apply, pushU_apply]

lemma pushHom_val (φ : G (pullB B v) T hT) : ((pushHom hv hB hT φ : G B _ _) : (OpFam k)ˣ) = pushU hv hB hT φ :=
  rfl


lemma pushU_val (φ : G (pullB B v) T hT) : (pushU hv hB hT φ).val = expG B (pushLog hv φ.1 (B := B)) := rfl

include hB in
/-- Membership in a smaller cone is transported. -/
lemma pushU_mem_of {T' : Set (Fin j →₀ ℕ)} (hT' : AddClosed T') (φ : G (pullB B v) T hT)
    (hφ : φ.1 ∈ G (pullB B v) T' hT') : pushU hv hB hT φ ∈ G B (pushE v '' T') (addClosed_image hT') := by
  have hl := log_exists (isSkew_pullB hB) hT' hφ
  have : pushU hv hB hT φ = expU hB (addClosed_image hT') (h := pushLog hv φ.1 (B := B))
      (by rw [pushLog, coeff_zero_pushPS]; exact hl.1) (suppIn_pushPS hv hl.2.1) := Units.ext rfl
  rw [this]; exact expU_mem _ _ _ _

/-! ### Decompositions -/

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The pulled-back functional `a ↦ z(v_a)`. -/
def pullZ (v : Fin j → (Fin k →₀ ℕ)) (z : Fin k → Γ) : Fin j → Γ := fun a => zval z (v a)

/-- `zval z` as an additive map. -/
def zvalL (z : Fin k → Γ) : (Fin k →₀ ℕ) →+ Γ where
  toFun a := zval z a
  map_zero' := by simp [zval]
  map_add' a b := zval_add z a b

lemma zval_pullZ (z : Fin k → Γ) (x : Fin j →₀ ℕ) : zval (pullZ v z) x = zval z (pushE v x) := by
  change _ = zvalL z (pushE v x)
  rw [pushE_apply, map_sum]
  simp [map_nsmul, zvalL, zval, pullZ]

lemma image_Spos (z : Fin k → Γ) : pushE v '' Spos (pullZ v z) T ⊆ Spos z (pushE v '' T) := by
  rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx.1, rfl⟩, by rw [← zval_pullZ]; exact hx.2⟩

lemma image_Szero (z : Fin k → Γ) : pushE v '' Szero (pullZ v z) T ⊆ Szero z (pushE v '' T) := by
  rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx.1, rfl⟩, by rw [← zval_pullZ]; exact hx.2⟩

lemma image_Sneg (z : Fin k → Γ) : pushE v '' Sneg (pullZ v z) T ⊆ Sneg z (pushE v '' T) := by
  rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx.1, rfl⟩, by rw [← zval_pullZ]; exact hx.2⟩

/-- **Zero parts are transported**: `(π_* g)_0^z = π_*(g_0^{z∘π})`. -/
theorem zeroPart_pushU (hT0 : (0 : Fin j →₀ ℕ) ∉ T) (z : Fin k → Γ) (g : G (pullB B v) T hT) :
    zeroPart B (pushE v '' T) (addClosed_image hT) z (pushU hv hB hT g) =
      pushU hv hB hT ⟨zeroPart (pullB B v) T hT (pullZ v z) g,
        G_mono _ _ (fun _ h => h.1) (zeroPart_mem hT hT0 (isSkew_pullB hB) _ g.2)⟩ := by
  obtain ⟨hx, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart hT hT0 (isSkew_pullB hB) (pullZ v z) g.2
  set x := zeroPart (pullB B v) T hT (pullZ v z) g
  have mT : ∀ {T'} (hT' : AddClosed T'), T' ⊆ T → ∀ {u}, u ∈ G (pullB B v) T' hT' → u ∈ G (pullB B v) T hT :=
    fun hT' h _ hu => G_mono hT' hT h hu
  let gp' : G (pullB B v) T hT := ⟨gp, mT _ (fun _ h => h.1) hgp⟩
  let x' : G (pullB B v) T hT := ⟨x, mT _ (fun _ h => h.1) hx⟩
  let gm' : G (pullB B v) T hT := ⟨gm, mT _ (fun _ h => h.1) hgm⟩
  have e' : g = gp' * x' * gm' := Subtype.ext e
  refine zeroPart_eq (addClosed_image hT) (zero_not_mem_image hv hT0) z ⟨?_, pushU hv hB hT gp', ?_,
    pushU hv hB hT gm', ?_, ?_⟩
  · exact G_mono _ _ (image_Szero z) (pushU_mem_of hv hB hT _ x' hx)
  · exact G_mono _ _ (image_Spos z) (pushU_mem_of hv hB hT _ gp' hgp)
  · exact G_mono _ _ (image_Sneg z) (pushU_mem_of hv hB hT _ gm' hgm)
  · have := congrArg (fun u => ((pushHom hv hB hT u : G B _ _) : (OpFam k)ˣ)) e'
    simpa only [map_mul, Subgroup.coe_mul, pushHom_val] using this

end QuiverMutation.Positivity

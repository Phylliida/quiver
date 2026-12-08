import QuiverMutation.QP.Path

/-!
# The complete path algebra (DWZ I, §2)

`CPA Q k` is the complete path algebra `R⟨⟨A⟩⟩ = ∏_{d ≥ 0} A^d` of [DWZ, Def. 2.2], written in the path basis: an
element is an arbitrary function from paths to `k` (a possibly infinite linear combination of paths). The product
is defined by finite sums over the factorizations of a path, so no topology is needed to define the algebra. The
`𝔪`-adic filtration is `M n` (elements vanishing on paths of length `< n`; `M n = 𝔪ⁿ`, [DWZ, (2.3)]).

The **continuity principle** `CPA.eq_of_cont`: two continuous linear maps that agree on every path agree
everywhere. It is the tool that turns identities on paths into identities on the whole complete path algebra.
-/

namespace QuiverMutation.QP

open Finset Quiv

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The complete path algebra `R⟨⟨A⟩⟩` of `Q` over `k` [DWZ, Def. 2.2], as coefficient functions on paths. -/
@[ext] structure CPA (Q : Quiv V) (k : Type) [Field k] where
  /-- The coefficient of a path. -/
  coeff : Path Q → k

namespace CPA

variable {Q : Quiv V} {k : Type} [Field k]

instance : Zero (CPA Q k) := ⟨⟨fun _ => 0⟩⟩
instance : Add (CPA Q k) := ⟨fun f g => ⟨fun p => f.coeff p + g.coeff p⟩⟩
instance : Neg (CPA Q k) := ⟨fun f => ⟨fun p => -f.coeff p⟩⟩
instance : Sub (CPA Q k) := ⟨fun f g => ⟨fun p => f.coeff p - g.coeff p⟩⟩
instance : SMul ℕ (CPA Q k) := ⟨fun n f => ⟨fun p => n • f.coeff p⟩⟩
instance : SMul ℤ (CPA Q k) := ⟨fun n f => ⟨fun p => n • f.coeff p⟩⟩
instance : SMul k (CPA Q k) := ⟨fun c f => ⟨fun p => c * f.coeff p⟩⟩

@[simp] lemma coeff_zero (p : Path Q) : (0 : CPA Q k).coeff p = 0 := rfl
@[simp] lemma coeff_add (f g : CPA Q k) (p : Path Q) : (f + g).coeff p = f.coeff p + g.coeff p := rfl
@[simp] lemma coeff_neg (f : CPA Q k) (p : Path Q) : (-f).coeff p = -f.coeff p := rfl
@[simp] lemma coeff_sub (f g : CPA Q k) (p : Path Q) : (f - g).coeff p = f.coeff p - g.coeff p := rfl
@[simp] lemma coeff_smul (c : k) (f : CPA Q k) (p : Path Q) : (c • f).coeff p = c * f.coeff p := rfl

lemma coeff_injective : Function.Injective (coeff : CPA Q k → Path Q → k) := fun _ _ h => CPA.ext h

instance : AddCommGroup (CPA Q k) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)

/-- `coeff` as an additive homomorphism. -/
def coeffHom : CPA Q k →+ (Path Q → k) := ⟨⟨coeff, rfl⟩, fun _ _ => rfl⟩

instance : Module k (CPA Q k) := coeff_injective.module k coeffHom (fun _ _ => rfl)

@[simp] lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → CPA Q k) (p : Path Q) :
    (∑ i ∈ s, f i).coeff p = ∑ i ∈ s, (f i).coeff p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Multiplication -/

instance : Mul (CPA Q k) :=
  ⟨fun f g => ⟨fun p => ∑ i ∈ range (p.len + 1), f.coeff (p.take i) * g.coeff (p.drop i)⟩⟩

instance : One (CPA Q k) := ⟨⟨fun p => if p.len = 0 then 1 else 0⟩⟩

lemma coeff_mul (f g : CPA Q k) (p : Path Q) :
    (f * g).coeff p = ∑ i ∈ range (p.len + 1), f.coeff (p.take i) * g.coeff (p.drop i) := rfl

lemma coeff_one (p : Path Q) : (1 : CPA Q k).coeff p = if p.len = 0 then 1 else 0 := rfl

private lemma assoc_aux (L : ℕ) (F : ℕ → ℕ → k) :
    ∑ i ∈ range (L + 1), ∑ j ∈ range (i + 1), F j i = ∑ j ∈ range (L + 1), ∑ i ∈ Ico j (L + 1), F j i :=
  Finset.sum_comm' (by intro i j; simp only [mem_range, mem_Ico]; omega)

protected lemma mul_assoc (f g h : CPA Q k) : f * g * h = f * (g * h) := by
  ext p
  simp only [coeff_mul]
  have hL : ∀ i ∈ range (p.len + 1), (∑ j ∈ range ((p.take i).len + 1),
      f.coeff ((p.take i).take j) * g.coeff ((p.take i).drop j)) * h.coeff (p.drop i) =
      ∑ j ∈ range (i + 1), f.coeff (p.take j) * (g.coeff ((p.drop j).take (i - j)) * h.coeff (p.drop i)) := by
    intro i hi
    have hi' : i ≤ p.len := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Path.len_take, min_eq_left hi', Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Path.take_take p hj', Path.drop_take p hj', mul_assoc]
  have hR : ∀ j ∈ range (p.len + 1), f.coeff (p.take j) * (∑ m ∈ range ((p.drop j).len + 1),
      g.coeff ((p.drop j).take m) * h.coeff ((p.drop j).drop m)) =
      ∑ i ∈ Ico j (p.len + 1), f.coeff (p.take j) * (g.coeff ((p.drop j).take (i - j)) * h.coeff (p.drop i)) := by
    intro j hj
    have hj' : j ≤ p.len := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range, Path.len_drop]
    have : p.len - j + 1 = p.len + 1 - j := by omega
    rw [this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.add_sub_cancel_left, ← Path.drop_drop p (Nat.le_add_right j m), Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, assoc_aux]

protected lemma one_mul (f : CPA Q k) : 1 * f = f := by
  ext p
  rw [coeff_mul, Finset.sum_eq_single 0]
  · simp [coeff_one]
  · intro i hi hi0
    have : (p.take i).len ≠ 0 := by
      rw [Path.len_take]
      have := Nat.lt_succ_iff.mp (mem_range.mp hi)
      by_cases hp : p.len = 0
      · omega
      · omega
    rw [coeff_one, if_neg this, zero_mul]
  · intro h; simp at h

protected lemma mul_one (f : CPA Q k) : f * 1 = f := by
  ext p
  rw [coeff_mul, Finset.sum_eq_single p.len]
  · simp [coeff_one, Path.take_len]
  · intro i hi hi0
    have : (p.drop i).len ≠ 0 := by
      rw [Path.len_drop]
      have := Nat.lt_succ_iff.mp (mem_range.mp hi)
      omega
    rw [coeff_one, if_neg this, mul_zero]
  · intro h; simp at h

protected lemma left_distrib (f g h : CPA Q k) : f * (g + h) = f * g + f * h := by
  ext p; simp [coeff_mul, mul_add, Finset.sum_add_distrib]

protected lemma right_distrib (f g h : CPA Q k) : (f + g) * h = f * h + g * h := by
  ext p; simp [coeff_mul, add_mul, Finset.sum_add_distrib]

protected lemma zero_mul (f : CPA Q k) : 0 * f = 0 := by ext p; simp [coeff_mul]

protected lemma mul_zero (f : CPA Q k) : f * 0 = 0 := by ext p; simp [coeff_mul]

instance instRing : Ring (CPA Q k) :=
  { (inferInstance : AddCommGroup (CPA Q k)) with
    mul_assoc := CPA.mul_assoc
    one_mul := CPA.one_mul
    mul_one := CPA.mul_one
    left_distrib := CPA.left_distrib
    right_distrib := CPA.right_distrib
    zero_mul := CPA.zero_mul
    mul_zero := CPA.mul_zero }

protected lemma smul_mul (c : k) (f g : CPA Q k) : c • f * g = c • (f * g) := by
  ext p; simp [coeff_mul, Finset.mul_sum, mul_assoc]

protected lemma mul_smul (c : k) (f g : CPA Q k) : f * c • g = c • (f * g) := by
  ext p; simp only [coeff_mul, coeff_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

instance instAlgebra : Algebra k (CPA Q k) := Algebra.ofModule CPA.smul_mul CPA.mul_smul

lemma coeff_algebraMap (c : k) (p : Path Q) :
    (algebraMap k (CPA Q k) c).coeff p = if p.len = 0 then c else 0 := by
  show (c • (1 : CPA Q k)).coeff p = _
  simp [coeff_one]

/-! ### Paths as elements -/

/-- A path `p` as an element of the complete path algebra. -/
def single (p : Path Q) : CPA Q k := ⟨fun q => if q = p then 1 else 0⟩

/-- The vertex idempotent `e_i`. -/
def ev (i : V) : CPA Q k := single (Path.vtx i)

/-- The arrow `a` as an element. -/
def arr (a : Q.Arr) : CPA Q k := single (Path.ofArr a)

@[simp] lemma coeff_single (p q : Path Q) : (single p : CPA Q k).coeff q = if q = p then 1 else 0 := rfl

lemma single_mul_single (p q : Path Q) :
    (single p * single q : CPA Q k) = if h : p.tl = q.hd then single (p.comp q h) else 0 := by
  ext r
  rw [coeff_mul]
  simp only [coeff_single, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · simp only [coeff_single]
    by_cases hr : r = p.comp q h
    · rw [if_pos hr, Finset.sum_eq_single p.len]
      · subst hr; simp [Path.take_comp, Path.drop_comp]
      · intro i hi' hi
        have hlen := Nat.lt_succ_iff.mp (mem_range.mp hi')
        have : r.take i ≠ p := by
          intro hp
          have h2 := congrArg Path.len hp
          rw [Path.len_take] at h2
          rw [hr, Path.len_comp] at hlen h2
          omega
        simp [this]
      · intro hp; exfalso; apply hp; rw [hr]; simp
    · rw [if_neg hr]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs with h1 h2
      · exfalso; apply hr
        rw [← Path.comp_take_drop r i]
        subst h1; subst h2; rfl
      · rfl
      · rfl
  · simp only [coeff_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h1 h2
    · exfalso; apply h
      rw [← h1, ← h2]; rfl
    · rfl
    · rfl

lemma one_eq_sum_ev : (1 : CPA Q k) = ∑ i, ev i := by
  ext p
  simp only [coeff_one, coeff_sum, ev, coeff_single]
  split_ifs with h
  · rw [Finset.sum_eq_single p.hd]
    · rw [if_pos (Path.len_eq_zero h)]
    · intro b _ hb
      rw [if_neg]; intro hp; apply hb; rw [hp]; rfl
    · simp
  · symm; refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]; intro hp; apply h; rw [hp]; rfl

lemma coeff_single_mul (p : Path Q) (g : CPA Q k) (r : Path Q) :
    (single p * g).coeff r = if r.take p.len = p then g.coeff (r.drop p.len) else 0 := by
  rw [coeff_mul]
  simp only [coeff_single, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · have hle : p.len ≤ r.len := by
      have := congrArg Path.len h; rw [Path.len_take] at this; omega
    rw [Finset.sum_eq_single p.len]
    · simp [h]
    · intro j hj hjp
      have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [if_neg]; intro hc
      have := congrArg Path.len hc; rw [Path.len_take] at this; omega
    · intro hc; simp at hc; omega
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [if_neg]; intro hc
    have := congrArg Path.len hc; rw [Path.len_take] at this
    have hjp : j = p.len := by omega
    subst hjp; exact h hc

lemma coeff_mul_single (g : CPA Q k) (p : Path Q) (r : Path Q) :
    (g * single p).coeff r =
      if p.len ≤ r.len ∧ r.drop (r.len - p.len) = p then g.coeff (r.take (r.len - p.len)) else 0 := by
  rw [coeff_mul]
  simp only [coeff_single, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (r.len - p.len)]
    · simp only [h.2, if_true]
    · intro j hj hjp
      have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [if_neg]; intro hc
      have := congrArg Path.len hc; rw [Path.len_drop] at this; omega
    · intro hc; exact absurd (mem_range.mpr (by omega)) hc
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [if_neg]; intro hc
    have := congrArg Path.len hc; rw [Path.len_drop] at this
    have hjp : j = r.len - p.len := by omega
    subst hjp; exact h ⟨by omega, hc⟩

lemma coeff_ev_mul (i : V) (f : CPA Q k) (q : Path Q) :
    (ev i * f).coeff q = if q.hd = i then f.coeff q else 0 := by
  rw [ev, coeff_single_mul]
  simp only [Path.len_vtx, Path.take_zero, Path.drop_zero]
  by_cases h : q.hd = i
  · subst h; simp
  · rw [if_neg h, if_neg]; intro hc; apply h; have := congrArg Path.hd hc; simpa [Path.vtx] using this

lemma coeff_mul_ev (f : CPA Q k) (j : V) (q : Path Q) :
    (f * ev j).coeff q = if q.tl = j then f.coeff q else 0 := by
  rw [ev, coeff_mul_single]
  simp only [Path.len_vtx, Nat.sub_zero, zero_le, true_and, Path.drop_len, Path.take_len]
  by_cases h : q.tl = j
  · subst h; simp
  · rw [if_neg h, if_neg]; intro hc; apply h; have := congrArg Path.hd hc; simpa [Path.vtx] using this

lemma ev_mul_ev (i j : V) : (ev i * ev j : CPA Q k) = if i = j then ev i else 0 := by
  rw [ev, ev, single_mul_single]
  by_cases h : i = j
  · subst h
    simp only [Path.vtx, dite_true, if_true]
    congr 1
  · simp [Path.vtx, h]

lemma ev_mul_self (i : V) : (ev i * ev i : CPA Q k) = ev i := by simp [ev_mul_ev]

lemma coeff_mul_vtx (f g : CPA Q k) (l : V) :
    (f * g).coeff (Path.vtx l) = f.coeff (Path.vtx l) * g.coeff (Path.vtx l) := by
  rw [coeff_mul]
  simp only [Path.len_vtx, zero_add, range_one, sum_singleton, Path.take_zero, Path.drop_zero]
  rfl

lemma ev_mul_arr (a : Q.Arr) : (ev (Q.hd a) * arr a : CPA Q k) = arr a := by
  rw [ev, arr, single_mul_single]; simp [Path.vtx, Path.ofArr, Path.comp]

lemma arr_mul_ev (a : Q.Arr) : (arr a * ev (Q.tl a) : CPA Q k) = arr a := by
  rw [ev, arr, single_mul_single]; simp [Path.vtx, Path.ofArr, Path.comp]

lemma coeff_arr_ofArr (a b : Q.Arr) : (arr a : CPA Q k).coeff (Path.ofArr b) = if a = b then 1 else 0 := by
  rw [arr, coeff_single]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg, if_neg h]; intro hc; exact h (Path.ofArr_injective hc).symm

/-- A path is the product of its arrows (times the idempotent at its head). -/
lemma ev_mul_prod_arr (p : Path Q) : (ev p.hd * (p.w.map arr).prod : CPA Q k) = single p := by
  obtain ⟨i, j, w, hv⟩ := p
  induction w generalizing i with
  | nil =>
    simp only [isPath_nil] at hv; subst hv
    simp [ev, Path.vtx]
  | cons a w ih =>
    obtain ⟨ha, hw⟩ := hv
    subst ha
    simp only [List.map_cons, List.prod_cons]
    have h1 := ih (Q.tl a) hw
    simp only at h1
    have e1 : (ev (Q.hd a) * arr a : CPA Q k) = arr a := by
      rw [ev, arr, single_mul_single]; simp [Path.vtx, Path.ofArr, Path.comp]
    have e2 : (arr a * ev (Q.tl a) : CPA Q k) = arr a := by
      rw [ev, arr, single_mul_single]; simp [Path.vtx, Path.ofArr, Path.comp]
    rw [← mul_assoc, e1, ← e2, mul_assoc, h1, arr, single_mul_single]
    simp [Path.ofArr, Path.comp]

/-! ### The `𝔪`-adic filtration -/

/-- `M n = 𝔪ⁿ`: the elements whose coefficients vanish on all paths of length `< n` [DWZ, (2.3)]. -/
def M (n : ℕ) : Submodule k (CPA Q k) where
  carrier := {f | ∀ p : Path Q, p.len < n → f.coeff p = 0}
  add_mem' hf hg p hp := by simp [hf p hp, hg p hp]
  zero_mem' p _ := rfl
  smul_mem' c f hf p hp := by simp [hf p hp]

lemma mem_M {n : ℕ} {f : CPA Q k} : f ∈ (M n : Submodule k (CPA Q k)) ↔ ∀ p : Path Q, p.len < n → f.coeff p = 0 :=
  Iff.rfl

lemma M_anti {m n : ℕ} (h : m ≤ n) : (M n : Submodule k (CPA Q k)) ≤ M m :=
  fun _ hf p hp => hf p (lt_of_lt_of_le hp h)

@[simp] lemma mem_M_zero (f : CPA Q k) : f ∈ (M 0 : Submodule k (CPA Q k)) := fun _ hp => absurd hp (Nat.not_lt_zero _)

lemma mul_mem_M {a b : ℕ} {f g : CPA Q k} (hf : f ∈ M a) (hg : g ∈ M b) : f * g ∈ M (a + b) := by
  intro p hp
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
  by_cases hia : i < a
  · rw [hf _ (by rw [Path.len_take]; omega), zero_mul]
  · rw [hg _ (by rw [Path.len_drop]; omega), mul_zero]

lemma mul_mem_M_left {n : ℕ} (f : CPA Q k) {g : CPA Q k} (hg : g ∈ M n) : f * g ∈ M n := by
  simpa using mul_mem_M (mem_M_zero f) hg

lemma mul_mem_M_right {n : ℕ} {f : CPA Q k} (g : CPA Q k) (hf : f ∈ M n) : f * g ∈ M n := by
  simpa using mul_mem_M hf (mem_M_zero g)

lemma single_mem_M (p : Path Q) : (single p : CPA Q k) ∈ M p.len := by
  intro q hq
  rw [coeff_single, if_neg]; rintro rfl; exact lt_irrefl _ hq

lemma arr_mem_M_one (a : Q.Arr) : (arr a : CPA Q k) ∈ (M 1 : Submodule k (CPA Q k)) := by
  intro p hp
  rw [arr, coeff_single, if_neg]
  rintro rfl; simp at hp

lemma eq_of_forall_mem_M {f g : CPA Q k} (h : ∀ n, f - g ∈ M n) : f = g := by
  ext p
  have := h (p.len + 1) p (Nat.lt_succ_self _)
  simpa [sub_eq_zero] using this

/-! ### Truncation -/

/-- The truncation `Σ_{len p < n} f_p p` (a finite sum). -/
noncomputable def trunc (n : ℕ) (f : CPA Q k) : CPA Q k := ∑ p ∈ Path.pathsLT n, f.coeff p • single p

lemma coeff_trunc (n : ℕ) (f : CPA Q k) (q : Path Q) :
    (trunc n f).coeff q = if q.len < n then f.coeff q else 0 := by
  simp only [trunc, coeff_sum, coeff_smul, coeff_single, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb)]
    · intro hq; simp at hq; omega
  · refine Finset.sum_eq_zero fun p hp => ?_
    rw [if_neg]; rintro rfl; simp at hp; omega

lemma sub_trunc_mem (n : ℕ) (f : CPA Q k) : f - trunc n f ∈ (M n : Submodule k (CPA Q k)) := by
  intro p hp; simp [coeff_trunc, hp]

/-! ### Continuity principle -/

variable {Q' : Quiv V}

/-- A linear map is continuous for the `𝔪`-adic topologies. -/
def Cont (L : CPA Q k →ₗ[k] CPA Q' k) : Prop := ∀ N, ∃ n, ∀ f, f ∈ (M n : Submodule k (CPA Q k)) → L f ∈ M N

/-- **Continuity principle.** Two continuous linear maps that agree on every path agree everywhere. -/
theorem eq_of_cont {L₁ L₂ : CPA Q k →ₗ[k] CPA Q' k} (h₁ : Cont L₁) (h₂ : Cont L₂)
    (h : ∀ p : Path Q, L₁ (single p) = L₂ (single p)) : L₁ = L₂ := by
  ext f : 1
  ext q
  obtain ⟨n₁, hn₁⟩ := h₁ (q.len + 1)
  obtain ⟨n₂, hn₂⟩ := h₂ (q.len + 1)
  have ht : L₁ (trunc (max n₁ n₂) f) = L₂ (trunc (max n₁ n₂) f) := by
    simp only [trunc, map_sum, map_smul, h]
  have e1 := hn₁ _ (M_anti (le_max_left n₁ n₂) (sub_trunc_mem (max n₁ n₂) f)) q (Nat.lt_succ_self _)
  have e2 := hn₂ _ (M_anti (le_max_right n₁ n₂) (sub_trunc_mem (max n₁ n₂) f)) q (Nat.lt_succ_self _)
  rw [map_sub, coeff_sub, sub_eq_zero] at e1 e2
  rw [e1, e2, ht]

/-- A variant for linear maps to `k`-valued functionals evaluated at a coefficient. -/
theorem coeff_eq_of_trunc {L : CPA Q k →ₗ[k] CPA Q' k} (hL : Cont L) (q : Path Q') :
    ∃ n, ∀ f, (L f).coeff q = (L (trunc n f)).coeff q := by
  obtain ⟨n, hn⟩ := hL (q.len + 1)
  refine ⟨n, fun f => ?_⟩
  have e := hn _ (sub_trunc_mem n f) q (Nat.lt_succ_self _)
  rw [map_sub, coeff_sub, sub_eq_zero] at e
  exact e

lemma cont_mulLeft (g : CPA Q k) : Cont (LinearMap.mulLeft k g) :=
  fun N => ⟨N, fun _ hf => mul_mem_M_left g hf⟩

lemma cont_mulRight (g : CPA Q k) : Cont (LinearMap.mulRight k g) :=
  fun N => ⟨N, fun _ hf => mul_mem_M_right g hf⟩

lemma Cont.comp {Q'' : Quiv V} {L : CPA Q' k →ₗ[k] CPA Q'' k} {L' : CPA Q k →ₗ[k] CPA Q' k} (hL : Cont L)
    (hL' : Cont L') : Cont (L ∘ₗ L') := by
  intro N
  obtain ⟨n, hn⟩ := hL N
  obtain ⟨m, hm⟩ := hL' n
  exact ⟨m, fun f hf => hn _ (hm f hf)⟩

lemma cont_id : Cont (LinearMap.id : CPA Q k →ₗ[k] CPA Q k) := fun N => ⟨N, fun _ hf => hf⟩

lemma Cont.add {L₁ L₂ : CPA Q k →ₗ[k] CPA Q' k} (h₁ : Cont L₁) (h₂ : Cont L₂) : Cont (L₁ + L₂) := by
  intro N
  obtain ⟨n₁, hn₁⟩ := h₁ N
  obtain ⟨n₂, hn₂⟩ := h₂ N
  exact ⟨max n₁ n₂, fun f hf => Submodule.add_mem _ (hn₁ f (M_anti (le_max_left _ _) hf))
    (hn₂ f (M_anti (le_max_right _ _) hf))⟩

/-! ### Homogeneous components by length -/

/-- The `A^d`-component of `f` (paths of length exactly `d`). -/
def lenComp (d : ℕ) (f : CPA Q k) : CPA Q k := ⟨fun p => if p.len = d then f.coeff p else 0⟩

@[simp] lemma coeff_lenComp (d : ℕ) (f : CPA Q k) (p : Path Q) :
    (lenComp d f).coeff p = if p.len = d then f.coeff p else 0 := rfl

/-! ### Series and limits -/

/-- The sum `Σ_n f n` of a sequence with `f n ∈ 𝔪ⁿ` (coefficientwise a finite sum). -/
def sumSeq (f : ℕ → CPA Q k) : CPA Q k := ⟨fun q => ∑ n ∈ range (q.len + 1), (f n).coeff q⟩

lemma sumSeq_sub_mem {f : ℕ → CPA Q k} (hf : ∀ n, f n ∈ M n) (N : ℕ) :
    sumSeq f - ∑ n ∈ range N, f n ∈ (M N : Submodule k (CPA Q k)) := by
  intro q hq
  simp only [sumSeq, coeff_sub, coeff_sum, sub_eq_zero]
  have hsplit : range N = range (q.len + 1) ∪ Ico (q.len + 1) N := by
    ext x; simp [mem_Ico]; omega
  rw [hsplit, Finset.sum_union (by rw [Finset.disjoint_left]; intro x h1 h2; simp [mem_Ico] at h1 h2; omega)]
  rw [Finset.sum_eq_zero (s := Ico (q.len + 1) N) (fun n hn => hf n q (by simp [mem_Ico] at hn; omega)),
    add_zero]

/-- The limit of a sequence with `f (n+1) - f n ∈ 𝔪^{n+1}` (coefficients eventually constant). -/
def limSeq (f : ℕ → CPA Q k) : CPA Q k := ⟨fun q => (f q.len).coeff q⟩

lemma cauchy_of_step {f : ℕ → CPA Q k} (hf : ∀ n, f (n + 1) - f n ∈ M (n + 1)) {m n : ℕ} (hmn : n ≤ m) :
    f m - f n ∈ (M (n + 1) : Submodule k (CPA Q k)) := by
  induction m, hmn using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have : f (m + 1) - f n = (f (m + 1) - f m) + (f m - f n) := by abel
    rw [this]
    exact Submodule.add_mem _ (M_anti (by omega) (hf m)) ih

lemma limSeq_sub_mem {f : ℕ → CPA Q k} (hf : ∀ n, f (n + 1) - f n ∈ M (n + 1)) (n : ℕ) :
    limSeq f - f n ∈ (M (n + 1) : Submodule k (CPA Q k)) := by
  intro q hq
  have hq' : q.len ≤ n := Nat.lt_succ_iff.mp hq
  have := cauchy_of_step hf hq' q (Nat.lt_succ_self _)
  simp only [coeff_sub, sub_eq_zero] at this
  simp [limSeq, this]

end CPA

end QuiverMutation.QP

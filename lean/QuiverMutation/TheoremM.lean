import QuiverMutation.Perron

/-!
# Theorem M (writeup §5.3: Lemma `kronecker`, Theorem `M`)

Let `Q₀` be connected and wild, `T` the transjective component and `u = p/q`. If `X ≇ Y` in `T` and
`Hom(X, Y) ≠ 0`, then `u(X) > u(Y)`.

The proof follows the writeup. `ψ = (p, q)` maps `T` into the open first quadrant, regular modules
into `{p < 0 < q}` and `T[1]` into the third quadrant (Lemma `perron`).
* Lemma `kronecker`: an exceptional pair `(E, F)` in `T` with `Hom^•(E, F) = Hom(E, F)` of dimension
  `m ≥ 2` has `u(E) > u(F)`. Otherwise the Kronecker objects `E_j` avoid the regular quadrant and
  accumulate in `T` or in `T[1]`, contradicting the levels.
* Theorem M: a violation `(A, B)` (`Hom(A, B) ≠ 0`, `u(B) ≥ u(A)`) produces a violation with ratio
  `u(B)/u(A)` multiplied by `ρ²`, through a maximal `τ`-shift, the Kronecker lemma, a cone and Serre
  duality. The ratio is bounded by the levels, a contradiction.
-/

namespace QuiverMutation

open Matrix Filter

variable {n : ℕ} {B : Mat n}

/-! ### Elementary inequalities -/

lemma mediant_ge {p1 q1 p2 q2 : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h : p1 / q1 ≤ (p1 + p2) / (q1 + q2)) : (p1 + p2) / (q1 + q2) ≤ p2 / q2 := by
  have hq : 0 < q1 + q2 := by linarith
  rw [div_le_div_iff₀ hq1 hq] at h
  rw [div_le_div_iff₀ hq hq2]
  nlinarith

lemma mediant_le {p1 q1 p2 q2 : ℝ} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h : (p1 + p2) / (q1 + q2) ≤ p1 / q1) : p2 / q2 ≤ (p1 + p2) / (q1 + q2) := by
  have hq : 0 < q1 + q2 := by linarith
  rw [div_le_div_iff₀ hq hq1] at h
  rw [div_le_div_iff₀ hq2 hq]
  nlinarith

/-- The Chebyshev-type sequence `a₀ = 0`, `a₁ = 1`, `a_{j+2} = m a_{j+1} - a_j`. -/
def kseq (m : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | j + 2 => m * kseq m (j + 1) - kseq m j

lemma kseq_mono {m : ℤ} (hm : 2 ≤ m) : ∀ j, 0 ≤ kseq m j ∧ kseq m j + 1 ≤ kseq m (j + 1)
  | 0 => by simp [kseq]
  | j + 1 => by
    obtain ⟨h1, h2⟩ := kseq_mono hm j
    refine ⟨by omega, ?_⟩
    show kseq m (j + 1) + 1 ≤ m * kseq m (j + 1) - kseq m j
    nlinarith

/-! ### `p`, `q`, `u` on objects -/

namespace DerivedModel

variable (D : DerivedModel B) (sd : SpectralData B)

/-- `p([X])`. -/
noncomputable def pv (X : D.Obj) : ℝ := ev (pF sd) (D.cls X)

/-- `q([X])`. -/
noncomputable def qv (X : D.Obj) : ℝ := ev (qF sd) (D.cls X)

/-- `u(τ^m P_i)`. -/
noncomputable def uT (x : ℤ × Fin n) : ℝ := D.pv sd (D.tobj x) / D.qv sd (D.tobj x)

section

variable (hskew : IsSkew B) (hup : UpperLabelled B)
include hskew hup

lemma pv_tobj_pos (x : ℤ × Fin n) : 0 < D.pv sd (D.tobj x) := by
  rw [pv, D.cls_tobj hskew hup]; exact pF_tclass_pos hskew hup sd _ _

lemma qv_tobj_pos (x : ℤ × Fin n) : 0 < D.qv sd (D.tobj x) := by
  rw [qv, D.cls_tobj hskew hup]; exact qF_tclass_pos hskew hup sd _ _

lemma uT_pos (x : ℤ × Fin n) : 0 < D.uT sd x :=
  div_pos (D.pv_tobj_pos sd hskew hup x) (D.qv_tobj_pos sd hskew hup x)

lemma uT_eq (x : ℤ × Fin n) : D.uT sd x = sd.ρ ^ (2 * x.1) * D.uT sd (0, x.2) := by
  simp only [uT, pv, qv, D.cls_tobj hskew hup]
  exact uval_tclass hskew hup sd x.1 x.2

lemma uT_shift (x : ℤ × Fin n) (k : ℤ) :
    D.uT sd (x.1 + k, x.2) = sd.ρ ^ (2 * k) * D.uT sd x := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  rw [D.uT_eq sd hskew hup (x.1 + k, x.2), D.uT_eq sd hskew hup x]
  simp only
  rw [mul_add, zpow_add₀ hρ]; ring

end

omit sd in
lemma pv_sh_of (sd : SpectralData B) (X : D.Obj) : D.pv sd (D.sh X) = -D.pv sd X := by
  simp [pv, D.cls_sh, ev_neg]

omit sd in
lemma qv_sh_of (sd : SpectralData B) (X : D.Obj) : D.qv sd (D.sh X) = -D.qv sd X := by
  simp [qv, D.cls_sh, ev_neg]

/-- Choice of a level below which `u` is small. -/
lemma exists_level_lt (hskew : IsSkew B) (hup : UpperLabelled B) {c : ℝ} (hc : 0 < c) :
    ∃ M0 : ℤ, ∀ z : ℤ × Fin n, z.1 ≤ M0 → D.uT sd z < c := by
  set C := ∑ i, D.uT sd (0, i) + 1
  have hC : 0 < C := by
    have : 0 ≤ ∑ i, D.uT sd (0, i) := Finset.sum_nonneg fun i _ => (D.uT_pos sd hskew hup _).le
    linarith
  have hρ1 := sd.one_lt
  have hr : (sd.ρ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hc hC) hr
  refine ⟨-(N : ℤ), fun z hz => ?_⟩
  rw [D.uT_eq sd hskew hup]
  have hle : D.uT sd (0, z.2) ≤ C := by
    have := Finset.single_le_sum (f := fun i => D.uT sd (0, i))
      (fun i _ => (D.uT_pos sd hskew hup _).le) (Finset.mem_univ z.2)
    simp only at this; linarith
  have hpow : sd.ρ ^ (2 * z.1) ≤ ((sd.ρ ^ 2)⁻¹) ^ N := by
    rw [← zpow_natCast, _root_.inv_zpow', ← zpow_natCast, ← _root_.zpow_mul]
    exact zpow_le_zpow_right₀ hρ1.le (by push_cast; omega)
  calc sd.ρ ^ (2 * z.1) * D.uT sd (0, z.2) ≤ ((sd.ρ ^ 2)⁻¹) ^ N * C :=
        mul_le_mul hpow hle (D.uT_pos sd hskew hup _).le (by positivity)
    _ < c / C * C := by gcongr
    _ = c := div_mul_cancel₀ c hC.ne'

/-- Choice of a level above which `u` is large. -/
lemma exists_level_gt (hskew : IsSkew B) (hup : UpperLabelled B) (c : ℝ) :
    ∃ M1 : ℤ, ∀ z : ℤ × Fin n, M1 ≤ z.1 → c < D.uT sd z := by
  set C := ∑ i, |c| / D.uT sd (0, i) + 1
  have hρ1 := sd.one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C (show 1 < sd.ρ ^ 2 by nlinarith)
  refine ⟨N, fun z hz => ?_⟩
  rw [D.uT_eq sd hskew hup]
  have hu := D.uT_pos sd hskew hup (0, z.2)
  have hle : |c| / D.uT sd (0, z.2) < C := by
    have := Finset.single_le_sum (f := fun i => |c| / D.uT sd (0, i))
      (fun i _ => div_nonneg (abs_nonneg c) (D.uT_pos sd hskew hup _).le) (Finset.mem_univ z.2)
    simp only at this; linarith
  have hpow : (sd.ρ ^ 2) ^ N ≤ sd.ρ ^ (2 * z.1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul]
    exact zpow_le_zpow_right₀ hρ1.le (by push_cast; omega)
  have : |c| < sd.ρ ^ (2 * z.1) * D.uT sd (0, z.2) := by
    have h1 : |c| < C * D.uT sd (0, z.2) := by rwa [div_lt_iff₀ hu] at hle
    calc |c| < C * D.uT sd (0, z.2) := h1
      _ ≤ (sd.ρ ^ 2) ^ N * D.uT sd (0, z.2) := by gcongr
      _ ≤ sd.ρ ^ (2 * z.1) * D.uT sd (0, z.2) := by gcongr
  exact lt_of_le_of_lt (le_abs_self c) this

/-! ### The Kronecker lemma -/

section Main

variable (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
include hskew hup hconn hwild

/-- **Lemma `kronecker`.** -/
theorem kronecker_lemma [D.Extra] (x y : ℤ × Fin n)
    (h1 : ∀ r : ℤ, D.hom (D.tobj y) ((D.sh ^ r) (D.tobj x)) = 0)
    (h2 : ∀ r : ℤ, r ≠ 0 → D.hom (D.tobj x) ((D.sh ^ r) (D.tobj y)) = 0)
    (hm : 2 ≤ D.hom (D.tobj x) (D.tobj y)) : D.uT sd y < D.uT sd x := by
  obtain ⟨E, hinj, hE0, hE1, hrec, hhom⟩ := D.kronecker x y h1 h2 hm
  set m : ℤ := (D.hom (D.tobj x) (D.tobj y) : ℤ) with hmdef
  have hm2 : 2 ≤ m := by simp only [hmdef]; exact_mod_cast hm
  have hrec' : ∀ j, D.cls (E (j + 2)) = m • D.cls (E (j + 1)) - D.cls (E j) := hrec
  -- notation
  set α0 := D.pv sd (D.tobj x)
  set β0 := D.qv sd (D.tobj x)
  set α1 := D.pv sd (D.tobj y)
  set β1 := D.qv sd (D.tobj y)
  have hα0 : 0 < α0 := D.pv_tobj_pos sd hskew hup x
  have hβ0 : 0 < β0 := D.qv_tobj_pos sd hskew hup x
  have hα1 : 0 < α1 := D.pv_tobj_pos sd hskew hup y
  have hβ1 : 0 < β1 := D.qv_tobj_pos sd hskew hup y
  -- closed form of the classes
  have hclosed : ∀ j, D.cls (E (j + 1)) = kseq m (j + 1) • D.cls (D.tobj y) -
      kseq m j • D.cls (D.tobj x) := by
    have key : ∀ j, (D.cls (E (j + 1)) = kseq m (j + 1) • D.cls (D.tobj y) -
        kseq m j • D.cls (D.tobj x)) ∧ (D.cls (E (j + 2)) = kseq m (j + 2) • D.cls (D.tobj y) -
        kseq m (j + 1) • D.cls (D.tobj x)) := by
      intro j; induction j with
      | zero =>
        refine ⟨by simp [kseq, hE1, tobj], ?_⟩
        rw [hrec' 0, hE1, hE0]
        ext k; simp [kseq, tobj, hmdef]
      | succ j ih =>
        refine ⟨ih.2, ?_⟩
        rw [show j + 1 + 2 = (j + 1) + 2 by rfl, hrec' (j + 1), ih.2, ih.1]
        simp only [kseq]
        ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact fun j => (key j).1
  have hpv : ∀ j, D.pv sd (E (j + 1)) = kseq m (j + 1) * α1 - kseq m j * α0 := by
    intro j; simp only [pv, hclosed j, sub_eq_add_neg, ev_add, ev_neg, ev_smul]; rfl
  have hqv : ∀ j, D.qv sd (E (j + 1)) = kseq m (j + 1) * β1 - kseq m j * β0 := by
    intro j; simp only [qv, hclosed j, sub_eq_add_neg, ev_add, ev_neg, ev_smul]; rfl
  -- suppose `u(x) ≤ u(y)`
  by_contra hcon
  push Not at hcon
  have hcross : α0 * β1 ≤ α1 * β0 := by
    have : α0 / β0 ≤ α1 / β1 := hcon
    rwa [div_le_div_iff₀ hβ0 hβ1] at this
  have ha := kseq_mono hm2
  -- no `E_{j+1}` is regular
  have hnotreg : ∀ j, ¬ D.IsRegular (E (j + 1)) := by
    intro j hreg
    obtain ⟨hp, hq⟩ := D.perron_regular hskew hup hconn hwild sd x.2 hreg
    rw [← pv] at hp; rw [← qv] at hq
    rw [hpv] at hp; rw [hqv] at hq
    obtain ⟨haj0, hajj⟩ := ha j
    have haj1 : (0 : ℝ) < kseq m (j + 1) := by exact_mod_cast (by omega : (0 : ℤ) < kseq m (j + 1))
    have haj0' : (0 : ℝ) ≤ kseq m j := by exact_mod_cast haj0
    nlinarith [mul_pos haj1 hα1, mul_pos haj1 hβ1]
  -- levels: thresholds
  obtain ⟨M0, hM0⟩ := D.exists_level_lt sd hskew hup (D.uT_pos sd hskew hup y)
  obtain ⟨M1, hM1⟩ := D.exists_level_gt sd hskew hup (D.uT sd x)
  set FT : Set (ℤ × Fin n) := {z | M0 < z.1 ∧ z.1 ≤ x.1}
  set FS : Set (ℤ × Fin n) := {z | x.1 + 1 ≤ z.1 ∧ z.1 < M1}
  have hFT : FT.Finite := by
    have : FT = Set.Ioc M0 x.1 ×ˢ Set.univ := by ext z; simp [FT]
    rw [this]; exact (Set.finite_Ioc _ _).prod Set.finite_univ
  have hFS : FS.Finite := by
    have : FS = Set.Ico (x.1 + 1) M1 ×ˢ Set.univ := by ext z; simp [FS]
    rw [this]; exact (Set.finite_Ico _ _).prod Set.finite_univ
  set bad : Set ℕ := E ⁻¹' (D.tobj '' FT) ∪ E ⁻¹' ((fun z => D.sh (D.tobj z)) '' FS) ∪ {0}
  have hbad : bad.Finite :=
    ((hFT.image _).preimage hinj.injOn |>.union ((hFS.image _).preimage hinj.injOn)).union
      (Set.finite_singleton 0)
  obtain ⟨j, hj⟩ := hbad.infinite_compl.nonempty
  simp only [bad, Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, Set.mem_image,
    Set.mem_singleton_iff, not_or] at hj
  obtain ⟨⟨hjT, hjS⟩, hj0⟩ := hj
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨haj0, hajj⟩ := ha j'
  have haj1 : (0 : ℝ) < kseq m (j' + 1) := by exact_mod_cast (by omega : (0 : ℤ) < kseq m (j' + 1))
  have haj0' : (0 : ℝ) ≤ kseq m j' := by exact_mod_cast haj0
  rcases D.homclosure x (E (j' + 1)) (hhom (j' + 1)) with ⟨z, hz⟩ | hreg | ⟨d, hd⟩
  · -- `E_j = τ^{z₁} P_{z₂}` with low level: `u` too small
    have hlev : z.1 ≤ x.1 := D.levels hskew hup (by rw [← hz]; exact hhom (j' + 1))
    have hzM0 : z.1 ≤ M0 := by
      by_contra hc; exact hjT ⟨z, ⟨by omega, hlev⟩, hz.symm⟩
    have hsmall := hM0 z hzM0
    -- but `u(E_j) ≥ u(y)`
    have hq : 0 < kseq m (j' + 1) * β1 - kseq m j' * β0 := by
      rw [← hqv, hz]; exact D.qv_tobj_pos sd hskew hup z
    have hge : D.uT sd y ≤ D.uT sd z := by
      show α1 / β1 ≤ D.pv sd (D.tobj z) / D.qv sd (D.tobj z)
      rw [← hz, hpv, hqv, div_le_div_iff₀ hβ1 hq]
      nlinarith
    linarith
  · exact hnotreg j' hreg
  · -- `E_j = (τ^{d₁} P_{d₂})[1]` with high level: `u` too large
    have hlev : x.1 + 1 ≤ d.1 := by
      have h := hhom (j' + 1)
      rw [hd, D.serre] at h
      change D.hom (D.tobj d) (D.tau (D.tobj x)) ≠ 0 at h
      rw [D.tobj_tau] at h
      exact D.levels hskew hup h
    have hdM1 : M1 ≤ d.1 := by
      by_contra hc; exact hjS ⟨d, ⟨hlev, by omega⟩, hd.symm⟩
    have hlarge := hM1 d hdM1
    have hp : D.pv sd (E (j' + 1)) = -D.pv sd (D.tobj d) := by rw [hd, pv_sh_of]
    have hq : D.qv sd (E (j' + 1)) = -D.qv sd (D.tobj d) := by rw [hd, qv_sh_of]
    have hqd := D.qv_tobj_pos sd hskew hup d
    have hle : D.uT sd d ≤ D.uT sd x := by
      show D.pv sd (D.tobj d) / D.qv sd (D.tobj d) ≤ α0 / β0
      rw [div_le_div_iff₀ hqd hβ0]
      have e1 : D.pv sd (D.tobj d) = kseq m j' * α0 - kseq m (j' + 1) * α1 := by
        rw [← neg_neg (D.pv sd (D.tobj d)), ← hp, hpv]; ring
      have e2 : D.qv sd (D.tobj d) = kseq m j' * β0 - kseq m (j' + 1) * β1 := by
        rw [← neg_neg (D.qv sd (D.tobj d)), ← hq, hqv]; ring
      rw [e1, e2]
      nlinarith
    linarith


/-- A violation of Theorem M. -/
def Viol (a b : ℤ × Fin n) : Prop :=
  a ≠ b ∧ D.hom (D.tobj a) (D.tobj b) ≠ 0 ∧ D.uT sd a ≤ D.uT sd b

omit hconn hwild in
lemma cls_eq_add_of_cone {X Y Z : D.Obj} (h : D.cls Z = D.cls Y - D.cls X) :
    D.pv sd Y = D.pv sd X + D.pv sd Z ∧ D.qv sd Y = D.qv sd X + D.qv sd Z := by
  have : D.cls Y = D.cls X + D.cls Z := by rw [h]; abel
  constructor <;> simp [pv, qv, this, ev_add]

/-- **Theorem M, the step**: a violation produces one whose ratio is multiplied by `ρ²`. -/
theorem viol_step [D.Extra] (hne : ∀ i : Fin n, ∃ j, j ≠ i) (a b : ℤ × Fin n) (hv : D.Viol sd a b) :
    ∃ a' b', D.Viol sd a' b' ∧ sd.ρ ^ 2 * (D.uT sd b / D.uT sd a) ≤ D.uT sd b' / D.uT sd a' := by
  obtain ⟨hab, hhom, hle⟩ := hv
  have hρ1 := sd.one_lt
  have hρ0 : sd.ρ ≠ 0 := by linarith
  have hua := D.uT_pos sd hskew hup a
  have hub := D.uT_pos sd hskew hup b
  -- Step 1: the maximal shift `τ^k B`
  classical
  set N := (a.1 - b.1).toNat
  let P : ℕ → Prop := fun k => D.hom (D.tobj a) (D.tobj (b.1 + k, b.2)) ≠ 0
  have hP0 : P 0 := by simpa [P] using hhom
  set k0 := Nat.findGreatest P N
  have hPk0 : P k0 := Nat.findGreatest_spec (Nat.zero_le N) hP0
  have hmax : ¬ P (k0 + 1) := by
    intro h
    by_cases hk : k0 + 1 ≤ N
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k0) hk h
    · have := D.levels hskew hup h; simp only at this; omega
  set b' : ℤ × Fin n := (b.1 + k0, b.2)
  have hub' : D.uT sd b' = sd.ρ ^ (2 * (k0 : ℤ)) * D.uT sd b := D.uT_shift sd hskew hup b k0
  have hpow1 : 1 ≤ sd.ρ ^ (2 * (k0 : ℤ)) := one_le_zpow₀ hρ1.le (by positivity)
  have hbb' : D.uT sd b ≤ D.uT sd b' := by rw [hub']; nlinarith
  have hab' : a ≠ b' := by
    intro h
    by_cases hk : k0 = 0
    · apply hab; rw [h]; simp [b', hk]
    · have : 1 < sd.ρ ^ (2 * (k0 : ℤ)) := one_lt_zpow₀ hρ1 (by omega)
      have : D.uT sd b < D.uT sd b' := by rw [hub']; nlinarith
      rw [← h] at this; linarith
  have hab'hom : D.hom (D.tobj a) (D.tobj b') ≠ 0 := hPk0
  have hpath : TPath B a b' := D.hom_path a b' hab'hom
  -- `Hom^•(B', A) = 0`
  have hBA : ∀ r : ℤ, D.hom (D.tobj b') ((D.sh ^ r) (D.tobj a)) = 0 := by
    intro r
    by_cases h0 : r = 0
    · subst h0
      simp only [zpow_zero, Equiv.Perm.one_apply]
      by_contra hc
      exact hab' (TPath.antisymm hskew hup hpath (D.hom_path b' a hc))
    by_cases h1 : r = 1
    · subst h1
      rw [D.sh_zpow_one, D.serre, D.tobj_tau]
      by_contra hc; exact hmax (by simpa [P, b', add_assoc] using hc)
    exact D.T_degrees b' a r h0 h1
  -- `Hom^•(A, B') = Hom(A, B')`
  have hAB : ∀ r : ℤ, r ≠ 0 → D.hom (D.tobj a) ((D.sh ^ r) (D.tobj b')) = 0 := by
    intro r h0
    by_cases h1 : r = 1
    · subst h1
      rw [D.sh_zpow_one, D.serre, D.tobj_tau]
      by_contra hc
      have p1 := D.hom_path b' (a.1 + 1, a.2) hc
      have p2 := tau_path hskew hconn hne a
      exact hab' (TPath.antisymm hskew hup hpath (p1.trans p2))
    exact D.T_degrees a b' r h0 h1
  -- the Kronecker lemma forces `dim Hom(A, B') = 1`
  have hm1 : D.hom (D.tobj a) (D.tobj b') = 1 := by
    by_contra hc
    have h2 : 2 ≤ D.hom (D.tobj a) (D.tobj b') := by omega
    have := D.kronecker_lemma sd hskew hup hconn hwild a b' hBA hAB h2
    linarith
  -- Step 2: the cone
  obtain ⟨Z, hZcls0, hBZ0, hZA0⟩ := D.cone a b' hBA hAB hm1
  have hZcls : D.cls Z = D.cls (D.tobj b') - D.cls (D.tobj a) := hZcls0
  have hBZ : D.hom (D.tobj b') Z ≠ 0 := hBZ0
  have hZA : D.hom Z (D.sh (D.tobj a)) ≠ 0 := hZA0
  have hlin := D.cls_eq_add_of_cone sd hskew hup hZcls
  have hpa := D.pv_tobj_pos sd hskew hup a
  have hqa := D.qv_tobj_pos sd hskew hup a
  have hpb' := D.pv_tobj_pos sd hskew hup b'
  have hqb' := D.qv_tobj_pos sd hskew hup b'
  have hab'le : D.uT sd a ≤ D.uT sd b' := hle.trans hbb'
  have hge1 : 1 ≤ D.uT sd b / D.uT sd a := by rw [le_div_iff₀ hua]; linarith
  have hr2 : 1 < sd.ρ ^ 2 := by nlinarith
  -- `u(τ⁻¹ X) = ρ⁻² u(X)`, in the form `u(X) = ρ² u(τ⁻¹X)`
  have hshift : ∀ c : ℤ × Fin n, D.uT sd c = sd.ρ ^ 2 * D.uT sd (c.1 + -1, c.2) := by
    intro c
    have := D.uT_shift sd hskew hup (c.1 + -1, c.2) 1
    simp only [neg_add_cancel_right, mul_one] at this
    rw [this, zpow_two, sq]
  have htau : ∀ c : ℤ × Fin n, D.tobj c = D.tau (D.tobj (c.1 + -1, c.2)) := by
    intro c; rw [D.tobj_tau]; simp
  rcases D.homclosure b' Z hBZ with ⟨z, rfl⟩ | hreg | ⟨d, rfl⟩
  · -- `Z ∈ T`: the violation `(τ⁻¹A, Z)`
    have hqz := D.qv_tobj_pos sd hskew hup z
    have huz : D.uT sd b' ≤ D.uT sd z := by
      have h := hab'le
      simp only [uT] at h ⊢
      rw [hlin.1, hlin.2] at h ⊢
      exact mediant_ge hqa hqz h
    set a' : ℤ × Fin n := (a.1 + -1, a.2)
    have hua'pos := D.uT_pos sd hskew hup a'
    have hhom' : D.hom (D.tobj a') (D.tobj z) ≠ 0 := by
      have h := hZA
      rw [D.serre, htau a, D.hom_tau] at h; exact h
    have e : D.uT sd z / D.uT sd a' = sd.ρ ^ 2 * (D.uT sd z / D.uT sd a) := by
      have h := hshift a
      change D.uT sd a = sd.ρ ^ 2 * D.uT sd a' at h
      rw [h]; field_simp
    have hratio : sd.ρ ^ 2 * (D.uT sd b / D.uT sd a) ≤ D.uT sd z / D.uT sd a' := by
      rw [e]; gcongr; exact hbb'.trans huz
    refine ⟨a', z, ⟨fun h => ?_, hhom', ?_⟩, hratio⟩
    · rw [h, div_self (D.uT_pos sd hskew hup z).ne'] at hratio
      nlinarith
    · have : 1 ≤ D.uT sd z / D.uT sd a' := by nlinarith
      rwa [le_div_iff₀ hua'pos, one_mul] at this
  · -- `Z` regular: impossible
    obtain ⟨hp, hq⟩ := D.perron_regular hskew hup hconn hwild sd a.2 hreg
    rw [← pv] at hp; rw [← qv] at hq
    have h1 : D.pv sd Z = D.pv sd (D.tobj b') - D.pv sd (D.tobj a) := by linarith [hlin.1]
    have h2 : D.qv sd Z = D.qv sd (D.tobj b') - D.qv sd (D.tobj a) := by linarith [hlin.2]
    exfalso
    have : D.uT sd b' < D.uT sd a := by
      simp only [uT]; rw [div_lt_div_iff₀ hqb' hqa]; nlinarith
    linarith
  · -- `Z = D[1]`, `D ∈ T`: the violation `(τ⁻¹D, B')`
    have hqd := D.qv_tobj_pos sd hskew hup d
    have hlin' : D.pv sd (D.tobj a) = D.pv sd (D.tobj b') + D.pv sd (D.tobj d) ∧
        D.qv sd (D.tobj a) = D.qv sd (D.tobj b') + D.qv sd (D.tobj d) := by
      rw [pv_sh_of, qv_sh_of] at hlin; constructor <;> linarith [hlin.1, hlin.2]
    have hud : D.uT sd d ≤ D.uT sd a := by
      have h := hab'le
      simp only [uT] at h ⊢
      rw [hlin'.1, hlin'.2] at h ⊢
      exact mediant_le hqb' hqd h
    set d' : ℤ × Fin n := (d.1 + -1, d.2)
    have hud'pos := D.uT_pos sd hskew hup d'
    have hudpos := D.uT_pos sd hskew hup d
    have hhom' : D.hom (D.tobj d') (D.tobj b') ≠ 0 := by
      have h := hBZ
      rw [D.serre, htau d, D.hom_tau] at h; exact h
    have e : D.uT sd b' / D.uT sd d' = sd.ρ ^ 2 * (D.uT sd b' / D.uT sd d) := by
      have h := hshift d
      change D.uT sd d = sd.ρ ^ 2 * D.uT sd d' at h
      rw [h]; field_simp
    have hratio : sd.ρ ^ 2 * (D.uT sd b / D.uT sd a) ≤ D.uT sd b' / D.uT sd d' := by
      rw [e]
      have : D.uT sd b / D.uT sd a ≤ D.uT sd b' / D.uT sd d :=
        calc D.uT sd b / D.uT sd a ≤ D.uT sd b' / D.uT sd a := by gcongr
          _ ≤ D.uT sd b' / D.uT sd d :=
            div_le_div_of_nonneg_left (D.uT_pos sd hskew hup b').le hudpos hud
      gcongr
    refine ⟨d', b', ⟨fun h => ?_, hhom', ?_⟩, hratio⟩
    · rw [h, div_self (D.uT_pos sd hskew hup b').ne'] at hratio
      nlinarith
    · have : 1 ≤ D.uT sd b' / D.uT sd d' := by nlinarith
      rwa [le_div_iff₀ hud'pos, one_mul] at this

omit hconn hwild in
/-- The ratio `u(B)/u(A)` is bounded on pairs with `Hom(A, B) ≠ 0` (Lemma `levels`). -/
lemma ratio_bound [D.Extra] : ∃ Ω : ℝ, ∀ a b : ℤ × Fin n, D.hom (D.tobj a) (D.tobj b) ≠ 0 →
    D.uT sd b / D.uT sd a ≤ Ω := by
  refine ⟨∑ i, ∑ j, D.uT sd (0, j) / D.uT sd (0, i), fun a b h => ?_⟩
  have hlev := D.levels hskew hup h
  have hρ1 := sd.one_lt
  rw [D.uT_eq sd hskew hup a, D.uT_eq sd hskew hup b]
  have hu0a := D.uT_pos sd hskew hup (0, a.2)
  have hu0b := D.uT_pos sd hskew hup (0, b.2)
  have hpa : 0 < sd.ρ ^ (2 * a.1) := zpow_pos (by linarith) _
  have hle : sd.ρ ^ (2 * b.1) ≤ sd.ρ ^ (2 * a.1) := zpow_le_zpow_right₀ hρ1.le (by omega)
  calc sd.ρ ^ (2 * b.1) * D.uT sd (0, b.2) / (sd.ρ ^ (2 * a.1) * D.uT sd (0, a.2))
      ≤ sd.ρ ^ (2 * a.1) * D.uT sd (0, b.2) / (sd.ρ ^ (2 * a.1) * D.uT sd (0, a.2)) := by
        gcongr
    _ = D.uT sd (0, b.2) / D.uT sd (0, a.2) := by field_simp
    _ ≤ ∑ j, D.uT sd (0, j) / D.uT sd (0, a.2) :=
        Finset.single_le_sum (f := fun j => D.uT sd (0, j) / D.uT sd (0, a.2))
          (fun j _ => div_nonneg (D.uT_pos sd hskew hup _).le hu0a.le) (Finset.mem_univ b.2)
    _ ≤ ∑ i, ∑ j, D.uT sd (0, j) / D.uT sd (0, i) :=
        Finset.single_le_sum (f := fun i => ∑ j, D.uT sd (0, j) / D.uT sd (0, i))
          (fun i _ => Finset.sum_nonneg fun j _ =>
            div_nonneg (D.uT_pos sd hskew hup _).le (D.uT_pos sd hskew hup _).le)
          (Finset.mem_univ a.2)

/-- **Theorem M.** If `x ≠ y` in the transjective component and `Hom(τ^{x₁}P_{x₂}, τ^{y₁}P_{y₂})
≠ 0`, then `u(x) > u(y)`. -/
theorem theoremM [D.Extra] (x y : ℤ × Fin n) (hxy : x ≠ y) (h : D.hom (D.tobj x) (D.tobj y) ≠ 0) :
    D.uT sd y < D.uT sd x := by
  by_contra hcon
  push Not at hcon
  -- `n ≥ 2`: the path `x ⇝ y` contains an arrow
  have hne : ∀ i : Fin n, ∃ j, j ≠ i := by
    have hp := D.hom_path x y h
    obtain ⟨u, v, huv⟩ : ∃ u v, TArrow B u v := by
      rcases Relation.ReflTransGen.cases_head hp with h | ⟨c, hc, -⟩
      · exact absurd h hxy
      · exact ⟨x, c, hc⟩
    obtain ⟨i0, j0, hij⟩ : ∃ i j : Fin n, i ≠ j := by
      cases huv with
      | down m h => exact ⟨_, _, (lt_of_arrow hskew hup h).ne⟩
      | up m h => exact ⟨_, _, (lt_of_arrow hskew hup h).ne⟩
    intro k
    by_cases hk : i0 = k
    · exact ⟨j0, by rw [← hk]; exact hij.symm⟩
    · exact ⟨i0, hk⟩
  obtain ⟨Ω, hΩ⟩ := D.ratio_bound sd hskew hup
  have hρ1 := sd.one_lt
  have hiter : ∀ k : ℕ, ∃ a b, D.Viol sd a b ∧ (sd.ρ ^ 2) ^ k ≤ D.uT sd b / D.uT sd a := by
    intro k; induction k with
    | zero =>
      refine ⟨x, y, ⟨hxy, h, hcon⟩, ?_⟩
      rw [pow_zero, le_div_iff₀ (D.uT_pos sd hskew hup x), one_mul]; exact hcon
    | succ k ih =>
      obtain ⟨a, b, hv, hr⟩ := ih
      obtain ⟨a', b', hv', hr'⟩ := D.viol_step sd hskew hup hconn hwild hne a b hv
      refine ⟨a', b', hv', ?_⟩
      rw [pow_succ]
      calc (sd.ρ ^ 2) ^ k * sd.ρ ^ 2 ≤ sd.ρ ^ 2 * (D.uT sd b / D.uT sd a) := by nlinarith
        _ ≤ _ := hr'
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt Ω (show 1 < sd.ρ ^ 2 by nlinarith)
  obtain ⟨a, b, hv, hr⟩ := hiter k
  have := hΩ a b hv.2.1
  linarith

end Main

end DerivedModel

end QuiverMutation

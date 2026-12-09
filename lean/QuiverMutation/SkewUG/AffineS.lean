import QuiverMutation.SkewUG.WeylG
import QuiverMutation.SkewUG.SepCount

/-!
# Affine symmetrizable GCMs: null roots, shears, root classes and root strings (SKEWUG, M4)

`AffDataS C e δ`: `C` a symmetrizable GCM (symmetrizer `e`), `D_e C` positive semidefinite, `δ > 0` with
`C δ = 0`, and every nonzero integer vector with a zero coordinate has positive norm. All proofs are
classification-free.

* `exists_null`: a connected, positive semidefinite, singular symmetrizable GCM has a positive null vector;
  `AffDataS.of_connected`: it then has affine data.
* `ker_rat`: a vector of norm `0` is a rational multiple of `δ`.
* **`shearS`**: for a real root `u` and any `k`, `s_u s_{u+kδ} x = x - k ⟨u^∨, x⟩ δ`.
* `pair_affS`: two real roots `u, w`, incongruent modulo `ℚδ`, have `⟨u^∨, w⟩ ∈ {-4, …, 4}`, and
  `⟨u^∨, w⟩ = 2` forces `Q(w,w) = 4 d_u`; **`card_classesS`**: pairwise incongruent real roots number at most
  `(s+1)^{10}`.
* `orbit_unbounded`: the nonnegative part of the Weyl orbit of a nonnegative real root has unbounded height.
* **`root_string_periodS`**: for a primitive `δ` and a real root `u`, the root string
  `{k : u + kδ is a real root}` is `m_u ℤ` for some `m_u > 0` (`m_u` is the period of `u`).
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ} {e : ι → ℤ} {δ : ι → ℤ}

/-- Affine data for a symmetrizable GCM. -/
structure AffDataS (C : Matrix ι ι ℤ) (e : ι → ℤ) (δ : ι → ℤ) : Prop where
  sgcm : SGCM C e
  psd : ∀ x : ι → ℤ, 0 ≤ Q (DA C e) x x
  pos : ∀ i, 0 < δ i
  null : ∀ i, ∑ j, C i j * δ j = 0
  proper : ∀ x : ι → ℤ, x ≠ 0 → (∃ i, x i = 0) → 0 < Q (DA C e) x x

/-- Connectivity of the graph of nonzero entries. -/
def ConnS (C : Matrix ι ι ℤ) : Prop := ∀ i j, Relation.ReflTransGen (fun a b => C a b ≠ 0) i j

/-- Congruence modulo `ℚδ`. -/
def CongS (δ : ι → ℤ) (u w : ι → ℤ) : Prop := ∃ a k : ℤ, a ≠ 0 ∧ a • (u - w) = k • δ

lemma Q_e_mul (x y : ι → ℤ) : Q (DA C e) x y = ∑ i, x i * (e i * ∑ j, C i j * y j) := by
  unfold Q DA
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma Q_null_right (hδ : ∀ i, ∑ j, C i j * δ j = 0) (x : ι → ℤ) : Q (DA C e) x δ = 0 := by
  rw [Q_e_mul]; simp [hδ]

lemma Q_null_left (h : SGCM C e) (hδ : ∀ i, ∑ j, C i j * δ j = 0) (x : ι → ℤ) :
    Q (DA C e) δ x = 0 := by
  rw [Q_symm' h]; exact Q_null_right hδ x

/-! ### Positive semidefinite forms -/

lemma Q_abs_leS (h : SGCM C e) (x : ι → ℤ) :
    Q (DA C e) (fun i => |x i|) (fun i => |x i|) ≤ Q (DA C e) x x := by
  unfold Q
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have : |x i| * |x i| = x i * x i := by rw [← abs_mul, abs_mul_self]
    have e : |x i| * DA C e i i * |x i| = x i * DA C e i i * x i := by
      rw [mul_comm (|x i|) (DA C e i i), mul_assoc, this]; ring
    exact le_of_eq e
  · have h1 := h.DA_off i j hij
    have h2 : x i * x j ≤ |x i| * |x j| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith

lemma Q_add_self' (h : SGCM C e) (x y : ι → ℤ) :
    Q (DA C e) (x + y) (x + y) = Q (DA C e) x x + 2 * Q (DA C e) x y + Q (DA C e) y y := by
  rw [Q_add_left', Q_add_right', Q_add_right', Q_symm' h y x]; ring

lemma Q_eq_zero_of_psdS (h : SGCM C e) (hpsd : ∀ x : ι → ℤ, 0 ≤ Q (DA C e) x x) {z : ι → ℤ}
    (hz : Q (DA C e) z z = 0) (y : ι → ℤ) : Q (DA C e) z y = 0 := by
  by_contra hne
  set t : ℤ := -(Q (DA C e) y y + 1) * Q (DA C e) z y
  have hh := hpsd (t • z + y)
  rw [Q_add_self' h, Q_smul_left', Q_smul_right', Q_smul_left', hz] at hh
  have hy := hpsd y
  have hsq : 0 < Q (DA C e) z y * Q (DA C e) z y := mul_self_pos.2 hne
  have : t * Q (DA C e) z y = -(Q (DA C e) y y + 1) * (Q (DA C e) z y * Q (DA C e) z y) := by
    simp only [t]; ring
  nlinarith

/-- A nonnegative null vector of a positive semidefinite form is annihilated by `C`, and its zero set is
closed under adjacency. -/
lemma zero_closed (h : SGCM C e) (hpsd : ∀ x : ι → ℤ, 0 ≤ Q (DA C e) x x) {y : ι → ℤ}
    (hy0 : ∀ i, 0 ≤ y i) (hy : Q (DA C e) y y = 0) :
    (∀ i, ∑ j, C i j * y j = 0) ∧ ∀ a b, y a = 0 → C a b ≠ 0 → y b = 0 := by
  have hrow : ∀ i, ∑ j, C i j * y j = 0 := by
    intro i
    have := Q_eq_zero_of_psdS h hpsd hy (UGFinite.e i)
    rw [Q_symm' h, Q_e_left'] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (h.pos i).ne'
    · exact h1
  refine ⟨hrow, fun a b ha hab => ?_⟩
  have hr := hrow a
  have hterm : ∀ j, C a j * y j ≤ 0 := by
    intro j
    by_cases hj : j = a
    · subst hj; simp [ha]
    · exact mul_nonpos_of_nonpos_of_nonneg (h.off a j (Ne.symm hj)) (hy0 j)
  have hall := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hterm j).1 hr b (Finset.mem_univ _)
  rcases mul_eq_zero.1 hall with h1 | h1
  · exact absurd h1 hab
  · exact h1

/-- **Positive null vectors exist** for a connected, positive semidefinite, singular symmetrizable GCM. -/
theorem exists_null (h : SGCM C e) (hpsd : ∀ x : ι → ℤ, 0 ≤ Q (DA C e) x x) (hconn : ConnS C)
    {z : ι → ℤ} (hz0 : z ≠ 0) (hz : Q (DA C e) z z = 0) :
    ∃ δ : ι → ℤ, (∀ i, 0 < δ i) ∧ ∀ i, ∑ j, C i j * δ j = 0 := by
  set y : ι → ℤ := fun i => |z i|
  have hy0 : ∀ i, 0 ≤ y i := fun i => abs_nonneg _
  have hyy : Q (DA C e) y y = 0 := le_antisymm (hz ▸ Q_abs_leS h z) (hpsd y)
  obtain ⟨hrow, hstep⟩ := zero_closed h hpsd hy0 hyy
  refine ⟨y, fun i => ?_, hrow⟩
  rcases (hy0 i).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    apply hz0
    funext j
    have hp := hconn i j
    have : y j = 0 := by
      induction hp with
      | refl => exact heq.symm
      | tail _ hbc ih => exact hstep _ _ ih hbc
    exact abs_eq_zero.1 this

/-- **Affine data from connectivity.** -/
theorem AffDataS.of_connected (h : SGCM C e) (hpsd : ∀ x : ι → ℤ, 0 ≤ Q (DA C e) x x) (hconn : ConnS C)
    (hpos : ∀ i, 0 < δ i) (hnull : ∀ i, ∑ j, C i j * δ j = 0) : AffDataS C e δ := by
  refine ⟨h, hpsd, hpos, hnull, fun x hx ⟨i0, hi0⟩ => ?_⟩
  rcases (hpsd x).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  set z : ι → ℤ := fun i => |x i|
  have hz0 : Q (DA C e) z z = 0 := le_antisymm (heq ▸ Q_abs_leS h x) (hpsd z)
  obtain ⟨-, hstep⟩ := zero_closed h hpsd (fun i => abs_nonneg _) hz0
  apply hx
  funext j
  have hp := hconn i0 j
  have : z j = 0 := by
    induction hp with
    | refl => exact abs_eq_zero.2 hi0
    | tail _ hbc ih => exact hstep _ _ ih hbc
  exact abs_eq_zero.1 this

variable (hA : AffDataS C e δ)
include hA

lemma AffDataS.Qd_right (x : ι → ℤ) : Q (DA C e) x δ = 0 := Q_null_right hA.null x
lemma AffDataS.Qd_left (x : ι → ℤ) : Q (DA C e) δ x = 0 := Q_null_left hA.sgcm hA.null x

/-- A vector of norm `0` is a rational multiple of `δ`. -/
lemma ker_rat {x : ι → ℤ} (hx : Q (DA C e) x x = 0) : ∃ a k : ℤ, a ≠ 0 ∧ a • x = k • δ := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · exact ⟨1, 0, one_ne_zero, funext fun i => hι.elim i⟩
  refine ⟨δ i0, x i0, (hA.pos i0).ne', ?_⟩
  set y := δ i0 • x - x i0 • δ with hy
  have hQ : Q (DA C e) y y = 0 := by
    rw [hy, Q_sub_left', Q_sub_right', Q_sub_right', Q_smul_left', Q_smul_left', Q_smul_left',
      Q_smul_left', Q_smul_right', Q_smul_right', Q_smul_right', Q_smul_right', hx, hA.Qd_left,
      hA.Qd_right, hA.Qd_left]
    ring
  by_contra hne
  have hy0 : y ≠ 0 := fun h' => hne (sub_eq_zero.1 h')
  have := hA.proper y hy0 ⟨i0, by simp [hy]; ring⟩
  omega

/-- With a primitive `δ` (a Bézout vector), congruent vectors differ by an integer multiple of `δ`. -/
lemma cong_intS {c : ι → ℤ} (hc : ∑ i, c i * δ i = 1) {u w : ι → ℤ} (h : CongS δ u w) :
    ∃ k : ℤ, u - w = k • δ := by
  obtain ⟨a, k, ha, h⟩ := h
  have hk : k = a * ∑ i, c i * (u - w) i := by
    have : ∑ i, c i * (a • (u - w)) i = ∑ i, c i * (k • δ) i := by rw [h]
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [Finset.mul_sum]
    calc k = k * ∑ i, c i * δ i := by rw [hc, mul_one]
      _ = ∑ i, c i * (k * δ i) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, c i * (a * (u - w) i) := this.symm
      _ = ∑ i, a * (c i * (u - w) i) := Finset.sum_congr rfl fun i _ => by ring
  refine ⟨∑ i, c i * (u - w) i, ?_⟩
  funext j
  have := congr_fun h j
  simp only [Pi.smul_apply, smul_eq_mul, hk] at this ⊢
  have h' : a * (u - w) j = a * ((∑ i, c i * (u - w) i) * δ j) := by rw [this]; ring
  exact mul_left_cancel₀ ha h'

/-! ### Shears -/

lemma Q_add_null_left (k : ℤ) (u x : ι → ℤ) : Q (DA C e) (u + k • δ) x = Q (DA C e) u x := by
  rw [Q_add_left', Q_smul_left', hA.Qd_left]; ring

lemma Q_add_null_right (k : ℤ) (u x : ι → ℤ) : Q (DA C e) x (u + k • δ) = Q (DA C e) x u := by
  rw [Q_add_right', Q_smul_right', hA.Qd_right]; ring

lemma cop_add_null (k : ℤ) (u x : ι → ℤ) : cop C e (u + k • δ) x = cop C e u x := by
  unfold cop
  rw [Q_add_null_left hA, Q_add_null_left hA, Q_add_null_right hA]

/-- **The shear identity.** For a real root `u` and any `k`: `s_u s_{u+kδ} x = x - k ⟨u^∨, x⟩ δ`. -/
theorem shearS {u : ι → ℤ} (hu : IsRR C u) (k : ℤ) (x : ι → ℤ) :
    sv C e u (sv C e (u + k • δ) x) = x - (k * cop C e u x) • δ := by
  have h := hA.sgcm
  set c := cop C e u x
  have hd := half_pos h hu
  set du := Q (DA C e) u u / 2 with hdu
  have hQuu : Q (DA C e) u u = 2 * du := by
    obtain ⟨k, hk, -⟩ := hu.len h; rw [hdu, hk]; omega
  have hcu : cop C e u (x - c • (u + k • δ)) = -c := by
    have e1 : Q (DA C e) u (x - c • (u + k • δ)) = (c - 2 * c) * du := by
      rw [Q_sub_right', Q_smul_right', Q_add_null_right hA, cop_spec h hu x]
      linear_combination (-c) * hQuu
    unfold cop
    rw [e1, Int.mul_ediv_cancel _ hd.ne']
    ring
  unfold sv
  rw [cop_add_null hA, hcu]
  funext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-! ### Root strings -/

/-- Root strings are closed under `(k, j) ↦ 2k - j`. -/
lemma string_refl {u : ι → ℤ} (hu : IsRR C u) {k j : ℤ} (hk : IsRR C (u + k • δ))
    (hj : IsRR C (u + j • δ)) : IsRR C (u + (2 * k - j) • δ) := by
  have h := hA.sgcm
  have hc : cop C e (u + k • δ) (u + j • δ) = 2 := by
    rw [cop_add_null hA]
    unfold cop
    rw [Q_add_null_right hA]
    exact cop_self h hu
  have hs := IsRR.refl_root h hk hj
  unfold sv at hs
  rw [hc] at hs
  have := hs.neg h
  convert this using 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.sub_apply]
  ring

omit hA in
/-- A set of integers containing `0` and closed under `(a, b) ↦ 2a - b` is `mℤ`. -/
lemma int_closed {K : ℤ → Prop} (h0 : K 0) (hc : ∀ a b, K a → K b → K (2 * a - b)) {k : ℤ} (hk : K k)
    (hk0 : k ≠ 0) : ∃ m > 0, ∀ j, K j ↔ m ∣ j := by
  classical
  have hneg : ∀ a, K a → K (-a) := fun a ha => by simpa using hc 0 a h0 ha
  have hex : ∃ n : ℕ, 0 < n ∧ K n := by
    refine ⟨k.natAbs, by omega, ?_⟩
    rcases Int.natAbs_eq k with he | he
    · rw [← he]; exact hk
    · have := hneg k hk; rwa [show -k = (k.natAbs : ℤ) by omega] at this
  set m := Nat.find hex
  have hm := Nat.find_spec hex
  have hmin : ∀ n : ℕ, 0 < n → n < m → ¬ K n := fun n hn hnm hK => Nat.find_min hex hnm ⟨hn, hK⟩
  have hmul : ∀ n : ℕ, K (n * m) ∧ K ((n + 1) * m) := by
    intro n
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]; exact ⟨h0, hm.2⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have := hc _ _ ih.2 ih.1
      convert this using 1; push_cast; ring
  refine ⟨m, by exact_mod_cast hm.1, fun j => ⟨fun hj => ?_, fun ⟨q, hq⟩ => ?_⟩⟩
  · have hm0 : (0 : ℤ) < m := by exact_mod_cast hm.1
    set q := j / m
    set r := j % m
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hm0.ne'
    have hrm : r < m := Int.emod_lt_of_pos _ hm0
    have hjr : j = m * q + r := (Int.ediv_add_emod j m).symm
    by_contra hnd
    have hr : 0 < r := by
      rcases hr0.lt_or_eq with h' | h'
      · exact h'
      · exact absurd ⟨q, by rw [hjr, ← h']; ring⟩ hnd
    have hKmul : ∀ t : ℤ, K (t * m) := by
      intro t
      rcases Int.eq_nat_or_neg t with ⟨n, rfl | rfl⟩
      · exact (hmul n).1
      · have := hneg _ (hmul n).1; simpa [neg_mul] using this
    rcases Int.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
    · have := hc _ _ (hKmul t) hj
      have h' : 2 * (t * m) - j = -r := by rw [hjr, ht]; ring
      rw [h'] at this
      have hrK := hneg _ this
      rw [neg_neg] at hrK
      exact hmin r.toNat (by omega) (by omega) (by rwa [Int.toNat_of_nonneg hr0])
    · have := hc _ _ (hKmul (t + 1)) hj
      have h' : 2 * ((t + 1) * m) - j = m - r := by rw [hjr, ht]; ring
      rw [h'] at this
      exact hmin (m - r).toNat (by omega) (by omega) (by rwa [Int.toNat_of_nonneg (by omega)])
  · rw [hq]
    rcases Int.eq_nat_or_neg q with ⟨n, rfl | rfl⟩
    · have := (hmul n).1; rwa [mul_comm] at this
    · have := hneg _ (hmul n).1; simpa [neg_mul, mul_comm] using this

/-- Root strings are constant along Weyl orbits. -/
lemma string_rrW {u : ι → ℤ} (l : List ι) (k : ℤ) :
    IsRR C (rrW C l u + k • δ) ↔ IsRR C (u + k • δ) := by
  have h := hA.sgcm
  have e1 : rrW C l u + k • δ = rrW C l (u + k • δ) := by
    rw [rrW_add, rrW_smul, rrW_null hA.null]
  rw [e1]
  exact ⟨fun hh => hh.of_rrW h l, fun hh => hh.app l⟩

/-! ### Pairings and classes modulo `δ` -/

/-- Pairings of real roots incongruent modulo `ℚδ`. -/
theorem pair_affS {u w : ι → ℤ} (hu : IsRR C u) (hw : IsRR C w) (hnc : ¬ CongS δ u w) :
    ∃ a : ℤ, Q (DA C e) u w = a * (Q (DA C e) u u / 2) ∧
      (a ∈ ({-4, -3, -2, -1, 0, 1, 3, 4} : Finset ℤ) ∨
        (a = 2 ∧ Q (DA C e) w w = 4 * (Q (DA C e) u u / 2))) := by
  have h := hA.sgcm
  set du := Q (DA C e) u u / 2
  set dw := Q (DA C e) w w / 2
  have hdu := half_pos h hu
  have hdw := half_pos h hw
  have huu : Q (DA C e) u u = 2 * du := by
    obtain ⟨k, hk, -⟩ := hu.len h; simp only [du]; rw [hk]; omega
  have hww : Q (DA C e) w w = 2 * dw := by
    obtain ⟨k, hk, -⟩ := hw.len h; simp only [dw]; rw [hk]; omega
  set a := cop C e u w
  set b := cop C e w u
  have ha : Q (DA C e) u w = a * du := cop_spec h hu w
  have hb : Q (DA C e) w u = b * dw := cop_spec h hw u
  have hsym : Q (DA C e) w u = Q (DA C e) u w := Q_symm' h w u
  have hsame : a * du = b * dw := by rw [← ha, ← hb, hsym]
  -- the binary form `Q(x u + y w)` is positive semidefinite
  have hzz : ∀ z : ι → ℤ, z = Q (DA C e) u w • u - Q (DA C e) u u • w →
      Q (DA C e) z z = Q (DA C e) u u * (Q (DA C e) u u * Q (DA C e) w w - Q (DA C e) u w ^ 2) := by
    intro z hz
    rw [hz, Q_sub_left', Q_sub_right', Q_sub_right', Q_smul_left', Q_smul_left', Q_smul_left',
      Q_smul_left', Q_smul_right', Q_smul_right', Q_smul_right', Q_smul_right', hsym]
    ring
  have hcs : Q (DA C e) u w ^ 2 ≤ Q (DA C e) u u * Q (DA C e) w w := by
    have := hA.psd (Q (DA C e) u w • u - Q (DA C e) u u • w)
    rw [hzz _ rfl] at this
    have hpos : 0 < Q (DA C e) u u := by rw [huu]; linarith
    nlinarith
  refine ⟨a, ha, ?_⟩
  rcases hcs.lt_or_eq with hlt | heq
  · -- strict Cauchy–Schwarz: `a b < 4`
    have hab : a * b < 4 := by
      have e0 : (a * b) * (du * dw) = (a * du) * (b * dw) := by ring
      have : (a * b) * (du * dw) < 4 * (du * dw) := by
        rw [e0, ← hsame, ← ha, huu, hww] at *; nlinarith
      exact lt_of_mul_lt_mul_right this (by positivity)
    have hle : -3 ≤ a ∧ a ≤ 3 := by
      constructor
      · by_contra hn; push Not at hn
        have : b < 0 := by by_contra hb0; push Not at hb0; nlinarith
        nlinarith
      · by_contra hn; push Not at hn
        have : 0 < b := by by_contra hb0; push Not at hb0; nlinarith
        nlinarith
    by_cases ha2 : a = 2
    · right
      refine ⟨ha2, ?_⟩
      have hb1 : b = 1 := by
        have : 0 < b := by by_contra hb0; push Not at hb0; rw [ha2] at hsame; nlinarith
        rw [ha2] at hab; omega
      rw [ha2, hb1] at hsame
      rw [hww]; linarith
    · left
      have : a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 3 := by omega
      rcases this with h' | h' | h' | h' | h' | h' <;> rw [h'] <;> decide
  · -- equality: `a b = 4`
    have hab : a * b = 4 := by
      have e0 : (a * b) * (du * dw) = (a * du) * (b * dw) := by ring
      have : (a * b) * (du * dw) = 4 * (du * dw) := by
        rw [e0, ← hsame, ← ha]; rw [huu, hww] at heq; nlinarith
      exact mul_right_cancel₀ (by positivity) this
    left
    have hsign : 0 < a * b := by omega
    have : a ∈ ({-4, -2, -1, 1, 2, 4} : Finset ℤ) := by
      have hb0 : b ≠ 0 := by intro hb; rw [hb] at hab; simp at hab
      have h1 : a ∣ 4 := ⟨b, hab.symm⟩
      have h2 := Int.le_of_dvd (by norm_num) h1
      have h3 : -4 ≤ a := by
        have := Int.le_of_dvd (by norm_num) ((Int.neg_dvd).2 h1); omega
      interval_cases a <;> simp_all
    have ha2 : a ≠ 2 := by
      rintro ha2
      apply hnc
      have hb2 : b = 2 := by rw [ha2] at hab; omega
      rw [ha2] at hsame; rw [hb2] at hsame
      have hdd : du = dw := by linarith
      set z := Q (DA C e) u w • u - Q (DA C e) u u • w
      have hz : Q (DA C e) z z = 0 := by rw [hzz z rfl, heq]; ring
      obtain ⟨c, k, hc, hck⟩ := ker_rat hA hz
      refine ⟨c * (2 * du), k, mul_ne_zero hc (by positivity), ?_⟩
      rw [← hck]
      funext i
      simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ha, ha2, huu]
      ring
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    omega

/-- **Classes modulo `δ`.** Pairwise incongruent real roots number at most `(s+1)^{10}`. -/
theorem card_classesS (T : Finset (ι → ℤ)) (hT : ∀ v ∈ T, IsRR C v)
    (hnc : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → ¬ CongS δ u w) : T.card ≤ (Fintype.card ι + 1) ^ 10 := by
  have h := hA.sgcm
  have := card_le_sep (DA C e) T (fun u => Q (DA C e) u u / 2) (fun u hu => half_pos h (hT u hu))
    (fun u hu => by
      show Q (DA C e) u u = 2 * (Q (DA C e) u u / 2)
      obtain ⟨k, hk, -⟩ := (hT u hu).len h; rw [hk]; omega)
    ({-4, -3, -2, -1, 0, 1, 3, 4} : Finset ℤ) (by decide)
    (fun u hu w hw huw => pair_affS hA (hT u hu) (hT w hw) (hnc u hu w hw huw))
  simpa using this

/-! ### Weyl orbits are infinite; root strings -/

omit hA in
lemma e_nonneg (j : ι) : ∀ i, 0 ≤ UGFinite.e j i := fun i => by rw [e_apply]; split_ifs <;> norm_num

/-- The height. -/
def ht (x : ι → ℤ) : ℤ := ∑ i, x i

/-- **Weyl orbits of nonnegative real roots have unbounded height.** -/
theorem orbit_unbounded {u : ι → ℤ} (hu : IsRR C u) (hu0 : ∀ i, 0 ≤ u i) (N : ℤ) :
    ∃ l : List ι, (∀ i, 0 ≤ rrW C l u i) ∧ N ≤ ht (rrW C l u) := by
  have h := hA.sgcm
  by_contra hno
  push Not at hno
  let P : ℤ → Prop := fun z => ∃ l : List ι, (∀ i, 0 ≤ rrW C l u i) ∧ ht (rrW C l u) = z
  have hbdd : ∃ b, ∀ z, P z → z ≤ b := ⟨N, fun z ⟨l, hl, hz⟩ => hz ▸ (hno l hl).le⟩
  have hne : ∃ z, P z := ⟨_, [], hu0, rfl⟩
  obtain ⟨z, ⟨l, hl0, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd hbdd hne
  set v := rrW C l u
  have hv : IsRR C v := hu.app l
  have hCv : ∀ i, 0 ≤ ∑ j, C i j * v j := by
    intro i
    by_contra hneg; push Not at hneg
    have hv' : ∀ k, 0 ≤ rrW C (i :: l) u k := by
      intro k
      rw [rrW_cons, rr_apply]
      have := hl0 k
      by_cases hk : k = i
      · rw [if_pos hk]; linarith
      · rw [if_neg hk]; linarith
    have := hmax _ ⟨i :: l, hv', rfl⟩
    have e1 : ht (rrW C (i :: l) u) = ht v - ∑ j, C i j * v j := by
      simp only [ht, rrW_cons, rr_apply, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rfl
    linarith
  have hzero : ∀ i, ∑ j, C i j * v j = 0 := by
    have h0 := hA.Qd_left v
    rw [Q_e_mul] at h0
    have hterm : ∀ i, 0 ≤ δ i * (e i * ∑ j, C i j * v j) := fun i =>
      mul_nonneg (hA.pos i).le (mul_nonneg (h.pos i).le (hCv i))
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).1 h0 i (Finset.mem_univ _)
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (hA.pos i).ne'
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 (h.pos i).ne'
      · exact h2
  obtain ⟨k, hk, -⟩ := hv.len h
  have hQ : Q (DA C e) v v = 0 := by rw [Q_e_mul]; simp [hzero]
  have := h.pos k
  omega

/-- **Root strings in affine type.** For a primitive `δ` and a real root `u`, the set of `k` with `u + kδ` a
real root is `m ℤ` for some `m > 0`. -/
theorem root_string_periodS {c : ι → ℤ} (hc : ∑ i, c i * δ i = 1) {u : ι → ℤ} (hu : IsRR C u) :
    ∃ m > 0, ∀ k : ℤ, IsRR C (u + k • δ) ↔ m ∣ k := by
  classical
  have h := hA.sgcm
  obtain ⟨l0, j, rfl⟩ := hu.exists_word
  -- the root string of `e_j` contains a nonzero element
  have hinf : (({v | (∃ l : List ι, v = rrW C l (UGFinite.e j)) ∧ ∀ i, 0 ≤ v i}) : Set (ι → ℤ)).Infinite := by
    intro hfin
    obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ v ∈ hfin.toFinset, ht v < N :=
      ⟨(hfin.toFinset.sup' (by exact ⟨UGFinite.e j, by simp; exact ⟨⟨[], rfl⟩, (e_nonneg j)⟩⟩)
          ht) + 1, fun v hv => by have := Finset.le_sup' ht hv; omega⟩
    obtain ⟨l, hl0, hlN⟩ := orbit_unbounded hA (IsRR.simple j) (e_nonneg j) N
    have := hN (rrW C l (UGFinite.e j)) (by simp; exact ⟨⟨l, rfl⟩, hl0⟩)
    omega
  obtain ⟨T, hTsub, hTcard⟩ := hinf.exists_subset_card_eq ((Fintype.card ι + 1) ^ 10 + 1)
  have hTR : ∀ v ∈ T, IsRR C v := by
    intro v hv
    obtain ⟨⟨l, rfl⟩, -⟩ := hTsub hv
    exact (IsRR.simple j).app l
  have hcong : ∃ v ∈ T, ∃ w ∈ T, v ≠ w ∧ CongS δ v w := by
    by_contra hno
    push Not at hno
    have := card_classesS hA T hTR fun v hv w hw hvw => hno v hv w hw hvw
    omega
  obtain ⟨v, hvT, w, hwT, hvw, hvwc⟩ := hcong
  obtain ⟨k, hk⟩ := cong_intS hA hc hvwc
  obtain ⟨⟨lv, rfl⟩, -⟩ := hTsub hvT
  have hk0 : k ≠ 0 := by rintro rfl; exact hvw (sub_eq_zero.1 (by rw [hk, zero_smul]))
  -- `w = v - k δ` is a real root
  have hwv : IsRR C (rrW C lv (UGFinite.e j) + (-k) • δ) := by
    have : rrW C lv (UGFinite.e j) + (-k) • δ = w := by
      rw [neg_smul, ← sub_eq_add_neg, ← hk]; abel
    rw [this]; exact hTR w hwT
  rw [string_rrW hA] at hwv
  have hK : ∀ k : ℤ, IsRR C (rrW C l0 (UGFinite.e j) + k • δ) ↔ IsRR C (UGFinite.e j + k • δ) :=
    fun k => string_rrW hA l0 k
  obtain ⟨m, hm, hmK⟩ := int_closed (K := fun k => IsRR C (UGFinite.e j + k • δ))
    (by simpa using IsRR.simple j)
    (fun a b ha hb => string_refl hA (IsRR.simple j) ha hb) hwv (neg_ne_zero.2 hk0)
  exact ⟨m, hm, fun k => (hK k).trans (hmK k)⟩

end SkewUG

end QuiverMutation

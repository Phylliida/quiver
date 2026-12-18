import QuiverMutation.Paper.Spectral.Walls
import QuiverMutation.Frames.Defs
import QuiverMutation.ProjRoots
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Paper Theorem 3.4 (thm:walls)

(a) The walls are exactly the numbers `ρ^{2k-2}θ_i` (`1 ≤ i ≤ n`, `k ∈ ℤ`); every interval
`(u₀, ρ²u₀)` contains at most `n` walls.
(b) If `u > 0` is not a wall, there is a simple basis on which `h_u` is strictly positive; it stays
positive on this basis for all `u'` in the open interval between the two walls nearest to `u`.
(c) For every real root `v`, `av ≠ 0` and `bv ≠ 0`, and for all large `k` the root `Φᵏv` has the
sign of `av`.
-/

namespace QuiverMutation.Paper

open Matrix Filter Topology

variable {n : ℕ} {Q : Mat n} {ρ : ℝ} {η ξ : Fin n → ℝ}

section Aux

variable (hS : Standing Q) (hP : PerronData Q ρ η ξ)

/-- Walls are exactly the values `tu x` of the transjective classes. -/
lemma isWall_iff_tu (u : ℝ) : IsWall Q η ξ u ↔ ∃ x, tu (hP.toSD hS) x = u := by
  set sd := hP.toSD hS
  constructor
  · rintro ⟨hu, v, hv, h0⟩
    by_contra hgen
    push Not at hgen
    obtain ⟨-, -, -, -, -, -, -, hG⟩ :=
      axis_chamber hS.skew hS.up hS.conn hS.wild sd hu hgen
    exact hG v hv (by rw [← ev_hgt hS hP]; exact h0)
  · rintro ⟨x, rfl⟩
    refine ⟨tu_pos hS.skew hS.up sd x, tclass Q x.1 x.2,
      tclass_isRealRoot hS.skew hS.up x.1 x.2, ?_⟩
    rw [ev_hgt hS hP, ev_phiU]
    have hq := qF_tclass_pos hS.skew hS.up sd x.1 x.2
    simp only [tu, uval]
    field_simp
    ring

/-- `|h_u| ≥ m > 0` on real roots, when `h_u` is positive on a frame basis. -/
lemma abs_ev_ge (hskew : IsSkew Q) {w : Mat n} (hW : IsW (cartan Q) w) {φ : Fin n → ℝ} {m : ℝ}
    (hm : ∀ a, m ≤ ev φ (w *ᵥ simple a)) (hm0 : 0 < m) {y : Vec n}
    (hy : IsRealRoot (cartan Q) y) : m ≤ |ev φ y| := by
  have hSc := isCartanLike_cartan hskew
  obtain ⟨N, hN, hNw, hwN⟩ := hW.exists_inv hSc
  set x := N *ᵥ y
  have hx : IsRealRoot (cartan Q) x := hN.isRealRoot hy
  have hy' : y = w *ᵥ x := by simp only [x, mulVec_mulVec, hwN, one_mulVec]
  have hne : x ≠ 0 := realRoot_ne_zero hskew hx
  obtain ⟨b, hb⟩ : ∃ b, x b ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hsum : ev φ y = ∑ a, (x a : ℝ) * ev φ (w *ᵥ simple a) := by
    rw [hy', mulVec_eq_sum_simple, ev_sum_smul]
  have hmpos : ∀ a, 0 < ev φ (w *ᵥ simple a) := fun a => lt_of_lt_of_le hm0 (hm a)
  rcases (realRoot_nonneg_xor hskew hx).1 with hn | hn
  · have hb1 : (1 : ℝ) ≤ x b := by
      have := lt_of_le_of_ne (hn b) (Ne.symm hb); exact_mod_cast this
    have : m ≤ ev φ y := by
      rw [hsum]
      calc m ≤ (x b : ℝ) * ev φ (w *ᵥ simple b) := by nlinarith [hm b, hmpos b]
        _ ≤ ∑ a, (x a : ℝ) * ev φ (w *ᵥ simple a) :=
          Finset.single_le_sum (f := fun a => (x a : ℝ) * ev φ (w *ᵥ simple a))
            (fun a _ => mul_nonneg (by exact_mod_cast hn a) (hmpos a).le) (Finset.mem_univ b)
    exact this.trans (le_abs_self _)
  · have hb1 : (x b : ℝ) ≤ -1 := by
      have := lt_of_le_of_ne (hn b) hb; exact_mod_cast (show x b ≤ -1 by omega)
    have : ev φ y ≤ -m := by
      rw [hsum]
      calc ∑ a, (x a : ℝ) * ev φ (w *ᵥ simple a) ≤ (x b : ℝ) * ev φ (w *ᵥ simple b) := by
            have := Finset.single_le_sum (f := fun a => -((x a : ℝ) * ev φ (w *ᵥ simple a)))
              (fun a _ => by
                have : (x a : ℝ) ≤ 0 := by exact_mod_cast hn a
                nlinarith [hmpos a]) (Finset.mem_univ b)
            simp only [Finset.sum_neg_distrib] at this; linarith
        _ ≤ -m := by nlinarith [hm b, hmpos b]
    rw [abs_of_neg (by linarith)]; linarith

end Aux

/-- **Theorem 3.4(a) (thm:walls).** The walls are exactly the numbers `ρ^{2k-2}θ_i` with
`1 ≤ i ≤ n`, `k ∈ ℤ` (`θ_i = η_i/ξ_i`). In particular every interval `(u₀, ρ²u₀)` contains at most
`n` walls. -/
theorem thm_3_4_a (hS : Standing Q) (hP : PerronData Q ρ η ξ) :
    {u | IsWall Q η ξ u} = {u | ∃ (i : Fin n) (k : ℤ), u = ρ ^ (2 * k - 2) * (η i / ξ i)} ∧
    ∀ u₀ : ℝ, {u | IsWall Q η ξ u ∧ u₀ < u ∧ u < ρ ^ 2 * u₀}.encard ≤ n := by
  have hset : {u | IsWall Q η ξ u} = {u | ∃ (i : Fin n) (k : ℤ), u = ρ ^ (2 * k - 2) * (η i / ξ i)} := by
    ext u
    simp only [Set.mem_setOf_eq, isWall_iff_tu hS hP]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.2, x.1, tu_formula hS hP x⟩
    · rintro ⟨i, k, rfl⟩; exact ⟨(k, i), tu_formula hS hP (k, i)⟩
  refine ⟨hset, fun u₀ => ?_⟩
  set s := {u | IsWall Q η ξ u ∧ u₀ < u ∧ u < ρ ^ 2 * u₀}
  have hx : ∀ u ∈ s, ∃ x : ℤ × Fin n, tu (hP.toSD hS) x = u := fun u hu =>
    (isWall_iff_tu hS hP u).1 hu.1
  haveI : Nonempty (ℤ × Fin n) := ⟨(0, ⟨0, pos_of_spectralData (hP.toSD hS)⟩)⟩
  choose! X hX using hx
  have hinj : Set.InjOn (fun u => (X u).2) s := by
    intro u hu u' hu' he
    simp only at he
    have e1 := hX u hu
    have e2 := hX u' hu'
    have hρ := hP.one_lt hS
    have key : ∀ {p q : ℤ × Fin n} {a c : ℝ}, p.2 = q.2 → p.1 < q.1 → tu (hP.toSD hS) p = a →
        tu (hP.toSD hS) q = c → a ∈ s → c ∈ s → False := by
      intro p q a c h2 h1 ha hc has hcs
      have : tu (hP.toSD hS) (q.1, q.2) = ρ ^ (2 * (q.1 - p.1)) * tu (hP.toSD hS) (p.1, p.2) := by
        rw [tu_formula hS hP, tu_formula hS hP, h2, ← mul_assoc, ← zpow_add₀ (by linarith)]
        ring_nf
      have hge : ρ ^ 2 ≤ ρ ^ (2 * (q.1 - p.1)) := by
        rw [show (ρ ^ 2 : ℝ) = ρ ^ (2 : ℤ) by norm_cast]
        exact zpow_le_zpow_right₀ hρ.le (by omega)
      simp only [Prod.mk.eta] at this
      rw [ha, hc] at this
      have h3 := hcs.2.2
      have h4 := has.2.1
      have h5 : ρ ^ 2 * a ≤ c := by rw [this]; exact mul_le_mul_of_nonneg_right hge (has.1.1).le
      have h6 : ρ ^ 2 * u₀ < ρ ^ 2 * a := mul_lt_mul_of_pos_left h4 (by positivity)
      linarith
    rcases lt_trichotomy (X u).1 (X u').1 with h | h | h
    · exact (key he h e1 e2 hu hu').elim
    · have : X u = X u' := Prod.ext h he
      rw [← e1, ← e2, this]
    · exact (key he.symm h e2 e1 hu' hu).elim
  calc s.encard ≤ (Set.univ : Set (Fin n)).encard :=
        Set.encard_le_encard_of_injOn (fun _ _ => Set.mem_univ _) hinj
    _ = n := by simp

/-- **Theorem 3.4(b) (thm:walls).** If `u > 0` is not a wall, then there are two walls `w₋ < u < w₊`
with no wall strictly between them (the two walls nearest to `u`), and a simple basis on which
`h_{u'}` is strictly positive for every `u'` in `(w₋, w₊)`, in particular for `u' = u`. -/
theorem thm_3_4_b (hS : Standing Q) (hP : PerronData Q ρ η ξ) {u : ℝ} (hu : 0 < u)
    (hnw : ¬ IsWall Q η ξ u) :
    ∃ wl wr : ℝ, IsWall Q η ξ wl ∧ IsWall Q η ξ wr ∧ wl < u ∧ u < wr ∧
      (∀ w, IsWall Q η ξ w → w ≤ wl ∨ wr ≤ w) ∧
      ∃ f : Fin n → Vec n, IsSimpleBasis Q f ∧
        ∀ u' ∈ Set.Ioo wl wr, ∀ i, 0 < ev (hgt Q η ξ u') (f i) := by
  set sd := hP.toSD hS
  have hgen : ∀ x, tu sd x ≠ u := fun x hx => hnw ((isWall_iff_tu hS hP u).2 ⟨x, hx⟩)
  obtain ⟨k, hk, -, hlo, hhi⟩ := exists_section_of_u hS.skew hS.up hS.conn hS.wild sd hu
  have hhi := hhi hgen
  obtain ⟨w, hw, hsimple⟩ := section_simpleBasis hS.skew hS.up hk
  have hn : 0 < n := pos_of_spectralData sd
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set wl := Finset.univ.sup' hne fun a => tu sd (k a, a)
  set wr := Finset.univ.inf' hne fun a => tu sd (k a + 1, a)
  obtain ⟨al, -, hal⟩ := Finset.exists_mem_eq_sup' hne fun a => tu sd (k a, a)
  obtain ⟨ar, -, har⟩ := Finset.exists_mem_eq_inf' hne fun a => tu sd (k a + 1, a)
  replace hal : wl = tu sd (k al, al) := hal
  replace har : wr = tu sd (k ar + 1, ar) := har
  have hwl : ∀ a, tu sd (k a, a) ≤ wl := fun a => Finset.le_sup' (fun a => tu sd (k a, a))
    (Finset.mem_univ a)
  have hwr : ∀ a, wr ≤ tu sd (k a + 1, a) := fun a => Finset.inf'_le (fun a => tu sd (k a + 1, a))
    (Finset.mem_univ a)
  refine ⟨wl, wr, (isWall_iff_tu hS hP _).2 ⟨_, hal.symm⟩, (isWall_iff_tu hS hP _).2 ⟨_, har.symm⟩,
    by rw [hal]; exact hlo al, by rw [har]; exact hhi ar, fun w' hw' => ?_, fb w, hsimple,
    fun u' hu' a => ?_⟩
  · obtain ⟨⟨m, j⟩, rfl⟩ := (isWall_iff_tu hS hP _).1 hw'
    by_contra hc
    push Not at hc
    have h1 : tu sd (k j, j) < tu sd (m, j) := (hwl j).trans_lt hc.1
    have h2 : tu sd (m, j) < tu sd (k j + 1, j) := hc.2.trans_le (hwr j)
    rw [tu_lt_iff hS hP] at h1 h2
    omega
  · rw [ev_hgt hS hP]
    exact hw.phi_pos hS.skew hS.up hS.conn hS.wild sd hk (fun a => (hwl a).trans_lt hu'.1)
      (fun a => hu'.2.trans_le (hwr a)) a

/-- **Theorem 3.4(c) (thm:walls).** For every real root `v` of `E`: `av ≠ 0`, `bv ≠ 0`, and for all
sufficiently large `k` the root `Φᵏv` has the sign of `av` (it is a positive root if `av > 0` and a
negative root if `av < 0`). -/
theorem thm_3_4_c (hS : Standing Q) (hP : PerronData Q ρ η ξ) {v : Vec n}
    (hv : IsRealRoot (cartan Q) v) :
    ev (rowA Q η) v ≠ 0 ∧ ev (rowB Q ξ) v ≠ 0 ∧
      ∃ K : ℕ, ∀ k ≥ K, (0 < ev (rowA Q η) v → Nonneg (coxeter Q ^ k *ᵥ v)) ∧
        (ev (rowA Q η) v < 0 → Nonpos (coxeter Q ^ k *ᵥ v)) := by
  set sd := hP.toSD hS
  have hρ := hP.one_lt hS
  have hρ0 : 0 < ρ := by linarith
  -- a generic value `u`
  obtain ⟨u, hgenu, hu⟩ : ∃ u, u ∈ (Set.range (tu sd))ᶜ ∧ u ∈ Set.Ioi (0 : ℝ) :=
    ((Set.countable_range (tu sd)).dense_compl ℝ).exists_mem_open isOpen_Ioi ⟨1, Set.mem_Ioi.2 one_pos⟩
  have hgen : ∀ x, tu sd x ≠ u := fun x hx => hgenu ⟨x, hx⟩
  obtain ⟨k0, hk0, -, hlo, hhi⟩ := exists_section_of_u hS.skew hS.up hS.conn hS.wild sd hu
  obtain ⟨w, hw⟩ := secFrame_exists hS.skew hS.up hk0
  have hpos : ∀ a, 0 < ev (phiU sd u) (w *ᵥ simple a) :=
    hw.phi_pos hS.skew hS.up hS.conn hS.wild sd hk0 hlo (hhi hgen)
  have hn : 0 < n := pos_of_spectralData sd
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set m := Finset.univ.inf' hne fun a => ev (phiU sd u) (w *ᵥ simple a)
  have hm : ∀ a, m ≤ ev (phiU sd u) (w *ᵥ simple a) := fun a =>
    Finset.inf'_le (fun a => ev (phiU sd u) (w *ᵥ simple a)) (Finset.mem_univ a)
  have hm0 : 0 < m := by
    obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf' hne fun a => ev (phiU sd u) (w *ᵥ simple a)
    have ha' : m = ev (phiU sd u) (w *ᵥ simple a) := ha
    rw [ha']; exact hpos a
  have hbound : ∀ k : ℤ, m ≤ |ρ ^ k * ev (rowA Q η) v - u * (ρ ^ (-k) * ev (rowB Q ξ) v)| := by
    intro k
    rw [← eq_3_5 hS hP, ev_hgt hS hP]
    exact abs_ev_ge hS.skew hw.1 hm hm0 ((Frames.isW_phiPow hS.skew hS.up k).isRealRoot hv)
  -- smallness of `ρ^{-j}`
  have hsmall : ∀ C : ℝ, 0 ≤ C → ∃ j : ℕ, C * ρ ^ (-(j : ℤ)) < m := by
    intro C hC
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < m / (C + 1) by positivity)
      (show ρ⁻¹ < 1 from inv_lt_one_of_one_lt₀ hρ)
    refine ⟨j, ?_⟩
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    have h1 : 0 ≤ ρ⁻¹ ^ j := by positivity
    calc C * ρ⁻¹ ^ j ≤ (C + 1) * ρ⁻¹ ^ j := by nlinarith
      _ < (C + 1) * (m / (C + 1)) := mul_lt_mul_of_pos_left hj (by linarith)
      _ = m := by field_simp
  have ha : ev (rowA Q η) v ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := hsmall (u * |ev (rowB Q ξ) v|) (mul_nonneg (le_of_lt hu) (abs_nonneg _))
    have := hbound j
    rw [h0, mul_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_pos hu,
      abs_of_pos (zpow_pos hρ0 _)] at this
    linarith
  have hb : ev (rowB Q ξ) v ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := hsmall |ev (rowA Q η) v| (abs_nonneg _)
    have := hbound (-(j : ℤ))
    rw [h0, mul_zero, mul_zero, sub_zero, abs_mul, abs_of_pos (zpow_pos hρ0 _)] at this
    linarith
  refine ⟨ha, hb, ?_⟩
  -- the eventual sign, from the Perron limit
  have hlim := perron_limit_plus hS.skew hS.up hS.conn hS.wild sd (vR v)
  have haξ : 0 < ellP sd ⬝ᵥ sd.yp := ellP_yp_pos_comb hS.skew hS.up hS.conn hS.wild sd
  have hav : ellP sd ⬝ᵥ vR v = ev (rowA Q η) v := by rw [ev_eq_dotProduct]; rfl
  rw [hav] at hlim
  set c := ev (rowA Q η) v / ellP sd ⬝ᵥ sd.yp
  have hcoord : ∀ k : ℕ, ∀ i, ((ρ ^ k)⁻¹ • ((toReal (coxeter Q)) ^ k *ᵥ vR v)) i =
      (ρ ^ k)⁻¹ * ((coxeter Q ^ k *ᵥ v) i : ℝ) := by
    intro k i
    rw [← DerivedModel.toReal_pow, toReal_mulVec]; rfl
  have hev : ∀ᶠ k : ℕ in atTop, ∀ i, (0 < c → 0 < ((coxeter Q ^ k *ᵥ v) i : ℝ)) ∧
      (c < 0 → ((coxeter Q ^ k *ᵥ v) i : ℝ) < 0) := by
    rw [Filter.eventually_all]
    intro i
    have hti := (continuous_apply i).continuousAt.tendsto.comp hlim
    have hLi : (c • sd.yp) i = c * ξ i := rfl
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have h' : ∀ᶠ k : ℕ in atTop, ((ρ ^ k)⁻¹ • ((toReal (coxeter Q)) ^ k *ᵥ vR v)) i < 0 :=
        hti.eventually (gt_mem_nhds (by rw [hLi]; exact mul_neg_of_neg_of_pos hc (hP.ξ_pos i)))
      filter_upwards [h'] with k hk
      refine ⟨fun h => absurd h (not_lt.2 hc.le), fun _ => ?_⟩
      rw [hcoord] at hk
      have : 0 < (ρ ^ k)⁻¹ := by positivity
      by_contra hcon
      push Not at hcon
      have := mul_nonneg this.le hcon
      linarith
    · exact Filter.Eventually.of_forall fun k => ⟨fun h => by simp [hc] at h,
        fun h => by simp [hc] at h⟩
    · have h' : ∀ᶠ k : ℕ in atTop, 0 < ((ρ ^ k)⁻¹ • ((toReal (coxeter Q)) ^ k *ᵥ vR v)) i :=
        hti.eventually (lt_mem_nhds (by rw [hLi]; exact mul_pos hc (hP.ξ_pos i)))
      filter_upwards [h'] with k hk
      refine ⟨fun _ => ?_, fun h => absurd h (not_lt.2 hc.le)⟩
      rw [hcoord] at hk
      exact pos_of_mul_pos_right hk (by positivity)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  refine ⟨K, fun k hk => ⟨fun hpos => ?_, fun hneg => ?_⟩⟩
  · have hc : 0 < c := div_pos hpos haξ
    intro i; have := (hK k hk i).1 hc; exact_mod_cast this.le
  · have hc : c < 0 := div_neg_of_neg_of_pos hneg haξ
    intro i; have := (hK k hk i).2 hc; exact_mod_cast this.le

end QuiverMutation.Paper

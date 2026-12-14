import QuiverMutation.SimpleDesc.Graph
import QuiverMutation.Affine.Roots

/-!
# LPB: the bounded-coordinates lemma of the signed endpoint (`LPB-PROOF.md` §2, Lemmas 2.1–2.3)

For a connected affine block (`Affine.AffData A δ`: symmetric GCM, positive semidefinite, positive null vector `δ`,
proper principal parts positive definite) with marks `δ ≤ 6`, an integral `t ≥ 0` with `tᵀAt ≤ 6` and `t_j ≤ 3`
for some `j` has `t_i ≤ 31` for every `i` (`endpoint_bound`).

Proof (`LPB-PROOF.md` §2): the sum of squares `2tᵀAt = Σ_{a,b} (−A_ab) δ_a δ_b (r_a − r_b)²`, `r = t/δ` (`sos`);
along a simple path `j … i` (from a BFS tree, `exists_tree`) the marks are concave (`unimodal`), every edge satisfies
`|Δr| ≤ c_e/μ + (μ/4)|Δ(1/δ)|` (`edge_bound`; flat edges sit at the maximum `μ` and use integrality, the others
AM–GM), and the total variation of `1/δ` is `1/δ_i + 1/δ_j − 2/μ`. Everything is over `ℚ`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Finset UGFinite

/-! ### Concave integer sequences -/

lemma diff_anti (D : ℕ → ℤ) (m : ℕ) (hc : ∀ k, 0 < k → k < m → D (k - 1) + D (k + 1) ≤ 2 * D k) :
    ∀ k l, k ≤ l → l < m → D (l + 1) - D l ≤ D (k + 1) - D k := by
  intro k l hkl
  induction l, hkl using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ l hkl ih =>
    intro hlm
    have h1 := hc (l + 1) (by omega) hlm
    have h2 := ih (by omega)
    simp only [Nat.add_sub_cancel] at h1
    omega

/-- **Concave sequences are unimodal**: with `p` an argmax, `D` is nondecreasing before `p`, nonincreasing after,
and every flat step sits at the maximum. -/
lemma unimodal (D : ℕ → ℤ) (m : ℕ) (hc : ∀ k, 0 < k → k < m → D (k - 1) + D (k + 1) ≤ 2 * D k) :
    ∃ p ≤ m, (∀ k ≤ m, D k ≤ D p) ∧
      (∀ k < p, D k ≤ D (k + 1) ∧ (D k = D (k + 1) → D k = D p)) ∧
      (∀ k, p ≤ k → k < m → D (k + 1) ≤ D k ∧ (D (k + 1) = D k → D k = D p)) := by
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (range (m + 1)) D ⟨0, by simp⟩
  have hpm : p ≤ m := by simp at hp; omega
  have hmax' : ∀ k ≤ m, D k ≤ D p := fun k hk => hmax k (by simp; omega)
  have anti := diff_anti D m hc
  have hA : ∀ k < p, D k ≤ D (k + 1) := by
    intro k hk
    by_contra hneg
    push Not at hneg
    have key : ∀ l, k + 1 ≤ l → l ≤ m → D l ≤ D (k + 1) := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ l hl ih =>
        intro hlm
        have := anti k l (by omega) (by omega)
        have := ih (by omega)
        omega
    have := key p (by omega) hpm
    have := hmax' k (by omega)
    omega
  have hB : ∀ k, p ≤ k → k < m → D (k + 1) ≤ D k := by
    intro k hpk hkm
    by_contra hneg
    push Not at hneg
    have key : ∀ l, p ≤ l → l ≤ k → D p ≤ D l := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ l hl ih =>
        intro hlk
        have := anti l k (by omega) hkm
        have := ih (by omega)
        omega
    have := key k hpk le_rfl
    have := hmax' (k + 1) (by omega)
    omega
  refine ⟨p, hpm, hmax', fun k hk => ⟨hA k hk, fun heq => ?_⟩, fun k hpk hkm => ⟨hB k hpk hkm, fun heq => ?_⟩⟩
  · have key : ∀ l, k ≤ l → l ≤ p → D l = D k := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => intro _; rfl
      | succ l hl ih =>
        intro hlp
        have h1 := anti k l hl (by omega)
        have h2 := hA l (by omega)
        have := ih (by omega)
        omega
    exact (key p (by omega) le_rfl).symm
  · have key : ∀ l, p ≤ l → l ≤ k → D l = D p := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => intro _; rfl
      | succ l hl ih =>
        intro hlk
        have h1 := anti l k (by omega) hkm
        have h2 := hB l hl (by omega)
        have := ih (by omega)
        omega
    exact key k hpk le_rfl

/-! ### Arithmetic of one edge and of the endpoint -/

/-- **One edge** (`LPB-PROOF.md` Lemma 2.3): `Δr ≤ c/μ + (μ/4)ψ`, where `c = w a b (Δr)²`, for a flat edge at the
level `μ` (`ψ = 0`, integrality) or a nonflat edge with `ψ ≥ 1/(ab)` (AM–GM). -/
lemma edge_bound {a b w ta tb : ℤ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hw : 1 ≤ w) {μ ψ : ℚ} (hμ : 0 < μ)
    (hflat : a = b → (a : ℚ) = μ ∧ ψ = 0) (hnf : a ≠ b → 1 / ((a : ℚ) * b) ≤ ψ) :
    (ta : ℚ) / a - tb / b ≤ (w * a * b * ((ta : ℚ) / a - tb / b) ^ 2) / μ + μ / 4 * ψ := by
  have haq : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hbq : (1 : ℚ) ≤ b := by exact_mod_cast hb
  have hwq : (1 : ℚ) ≤ w := by exact_mod_cast hw
  by_cases hab : a = b
  · obtain ⟨hμa, hψ⟩ := hflat hab
    subst hab
    rw [hψ, ← hμa]
    have hΔ : ((ta - tb : ℤ) : ℚ) ≤ w * ((ta - tb : ℤ) : ℚ) ^ 2 := by
      have : (ta - tb) ≤ w * (ta - tb) ^ 2 := by
        have h1 := Int.le_self_sq (ta - tb)
        have h2 : 0 ≤ (w - 1) * (ta - tb) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
        nlinarith
      exact_mod_cast this
    push_cast at hΔ
    have ha0 : (0 : ℚ) < a := by linarith
    rw [show (ta : ℚ) / a - tb / a = (ta - tb) / a by ring]
    rw [show (w : ℚ) * a * a * ((ta - tb) / a) ^ 2 / a = w * (ta - tb) ^ 2 / a by field_simp]
    rw [mul_zero, add_zero]
    exact div_le_div_of_nonneg_right hΔ ha0.le
  · have hψ := hnf hab
    set x : ℚ := (ta : ℚ) / a - tb / b with hx
    set c : ℚ := w * a * b * x ^ 2 with hc
    have hab0 : (0 : ℚ) < a * b := by positivity
    have hc0 : 0 ≤ c := by positivity
    have hψ0 : 0 < ψ := lt_of_lt_of_le (by positivity) hψ
    have h1 : x ^ 2 ≤ c * ψ := by
      have e : x ^ 2 = (a * b * x ^ 2) * (1 / (a * b)) := by field_simp
      rw [e]
      have : a * b * x ^ 2 ≤ c := by
        rw [hc]
        have : 0 ≤ (a : ℚ) * b * x ^ 2 := by positivity
        nlinarith
      exact mul_le_mul this hψ (by positivity) hc0
    have h2 : c * ψ ≤ (c / μ + μ / 4 * ψ) ^ 2 := by
      have e : (c / μ + μ / 4 * ψ) ^ 2 - c * ψ = (c / μ - μ / 4 * ψ) ^ 2 := by field_simp; ring
      nlinarith [sq_nonneg (c / μ - μ / 4 * ψ)]
    have hB : 0 ≤ c / μ + μ / 4 * ψ := by positivity
    exact (abs_le_of_sq_le_sq' (h1.trans h2) hB).2

/-- **The endpoint arithmetic**: `t_i ≤ 31.5` from the path estimate (`LPB-PROOF.md` Lemma 2.3, last display). -/
lemma final_arith {d0 dm μ ρ0 ρm : ℚ} (h0 : 1 ≤ d0) (hm : 1 ≤ dm) (h0μ : d0 ≤ μ) (hμ6 : μ ≤ 6)
    (hρm : ρm ≤ 3 / dm) (hρ : ρ0 ≤ ρm + 6 / μ + μ / 4 * (1 / d0 - 2 / μ + 1 / dm)) : d0 * ρ0 ≤ 63 / 2 := by
  have hμ : 1 ≤ μ := le_trans h0 h0μ
  have hd0 : 0 < d0 := by linarith
  have e1 : d0 * ρ0 ≤ d0 * (ρm + 6 / μ + μ / 4 * (1 / d0 - 2 / μ + 1 / dm)) :=
    mul_le_mul_of_nonneg_left hρ hd0.le
  have e2 : d0 * (ρm + 6 / μ + μ / 4 * (1 / d0 - 2 / μ + 1 / dm)) =
      d0 * ρm + 6 * (d0 / μ) + μ / 4 - d0 / 2 + μ / 4 * (d0 / dm) := by
    field_simp; ring
  have e3 : d0 * ρm ≤ 3 * d0 := by
    have : ρm ≤ 3 := le_trans hρm (by rw [div_le_iff₀ (by linarith)]; linarith)
    nlinarith
  have e4 : d0 / μ ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  have e5 : d0 / dm ≤ d0 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have e6 : μ / 4 * (d0 / dm) ≤ μ / 4 * d0 := mul_le_mul_of_nonneg_left e5 (by linarith)
  nlinarith

/-! ### Sum of squares and paths -/

lemma inv_gap {a b : ℚ} (ha : 1 ≤ a) (hab : a + 1 ≤ b) : 1 / (a * b) ≤ 1 / a - 1 / b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [show 1 / a - 1 / b = (b - a) / (a * b) by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

section Sum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **Lemma 2.1 (sum of squares)**: `2 tᵀAt = Σ_{a,b} (−A_ab) δ_a δ_b (t_a/δ_a − t_b/δ_b)²` for a symmetric `A`
with a nowhere-zero null vector `δ`. -/
lemma sos (A : Matrix ι ι ℤ) (hsym : ∀ a b, A a b = A b a) (δ : ι → ℤ) (hpos : ∀ a, 0 < δ a)
    (hnull : ∀ a, ∑ b, A a b * δ b = 0) (t : ι → ℤ) :
    2 * (Q A t t : ℚ) =
      ∑ a, ∑ b, (-(A a b : ℚ)) * δ a * δ b * ((t a : ℚ) / δ a - (t b : ℚ) / δ b) ^ 2 := by
  have hq : ∀ a, (δ a : ℚ) ≠ 0 := fun a => by have := hpos a; positivity
  have key : ∀ a b, (-(A a b : ℚ)) * δ a * δ b * ((t a : ℚ) / δ a - t b / δ b) ^ 2 =
      2 * ((t a : ℚ) * A a b * t b) - ((t a : ℚ) ^ 2 / δ a) * (A a b * δ b) -
        ((t b : ℚ) ^ 2 / δ b) * (A b a * δ a) := by
    intro a b
    rw [hsym b a]
    have := hq a; have := hq b
    field_simp; ring
  have hn : ∀ a, ∑ b, (A a b : ℚ) * δ b = 0 := fun a => by exact_mod_cast hnull a
  have h1 : ∑ a, ∑ b, (t a : ℚ) ^ 2 / δ a * (A a b * δ b) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.mul_sum, hn a, mul_zero]
  have h2 : ∑ a, ∑ b, (t b : ℚ) ^ 2 / δ b * (A b a * δ a) = 0 := by
    rw [Finset.sum_comm]; exact h1
  simp_rw [key, Finset.sum_sub_distrib]
  rw [h1, h2, sub_zero, sub_zero]
  simp only [Q]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

/-- **Path edges**: along a path with distinct vertices, twice the sum of a symmetric nonnegative edge function is
at most its total over all ordered pairs. -/
lemma path_le (F : ι → ι → ℚ) (hF0 : ∀ a b, 0 ≤ F a b) (hFs : ∀ a b, F a b = F b a) (u : ℕ → ι) (m : ℕ)
    (hinj : ∀ k ≤ m, ∀ l ≤ m, u k = u l → k = l) :
    2 * ∑ k ∈ range m, F (u k) (u (k + 1)) ≤ ∑ a, ∑ b, F a b := by
  set E1 := (range m).image (fun k => (u k, u (k + 1))) with hE1
  set E2 := (range m).image (fun k => (u (k + 1), u k)) with hE2
  have hi1 : Set.InjOn (fun k => (u k, u (k + 1))) (range m) := by
    intro k hk l hl he
    simp only [coe_range, Set.mem_Iio] at hk hl
    exact hinj k (by omega) l (by omega) (Prod.mk.inj he).1
  have hi2 : Set.InjOn (fun k => (u (k + 1), u k)) (range m) := by
    intro k hk l hl he
    simp only [coe_range, Set.mem_Iio] at hk hl
    exact hinj k (by omega) l (by omega) (Prod.mk.inj he).2
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx1
    obtain ⟨l, hl, he⟩ := Finset.mem_image.1 hx2
    simp only [mem_range] at hk hl
    have e1 := hinj (l + 1) (by omega) k (by omega) (Prod.mk.inj he).1
    have e2 := hinj l (by omega) (k + 1) (by omega) (Prod.mk.inj he).2
    omega
  have hs1 : ∑ x ∈ E1, F x.1 x.2 = ∑ k ∈ range m, F (u k) (u (k + 1)) := by
    rw [Finset.sum_image (fun k hk l hl he => hi1 hk hl he)]
  have hs2 : ∑ x ∈ E2, F x.1 x.2 = ∑ k ∈ range m, F (u k) (u (k + 1)) := by
    rw [Finset.sum_image (fun k hk l hl he => hi2 hk hl he)]
    exact Finset.sum_congr rfl fun k _ => hFs _ _
  have hall : ∑ a, ∑ b, F a b = ∑ x ∈ (univ : Finset ι) ×ˢ (univ : Finset ι), F x.1 x.2 := by
    rw [Finset.sum_product]
  rw [hall, two_mul]
  nth_rewrite 1 [← hs1]
  rw [← hs2, ← Finset.sum_union hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hF0 _ _

/-! ### The endpoint lemma along a path -/

/-- **Lemma 2.3 along a path**: for a symmetric GCM `A` with a null vector `1 ≤ δ ≤ 6`, an integral `t` with
`tᵀAt ≤ 6`, and a path `u 0, …, u m` of distinct adjacent vertices with `t (u m) ≤ 3`: `t (u 0) ≤ 31`. -/
theorem endpoint_path (A : Matrix ι ι ℤ) (hG : GCM A) (δ : ι → ℤ) (hpos : ∀ a, 1 ≤ δ a) (h6 : ∀ a, δ a ≤ 6)
    (hnull : ∀ a, ∑ b, A a b * δ b = 0) (t : ι → ℤ) (hQ : Q A t t ≤ 6)
    (u : ℕ → ι) (m : ℕ) (hinj : ∀ k ≤ m, ∀ l ≤ m, u k = u l → k = l)
    (hadj : ∀ k < m, A (u k) (u (k + 1)) ≠ 0) (hj : t (u m) ≤ 3) : t (u 0) ≤ 31 := by
  set D : ℕ → ℤ := fun k => δ (u k) with hD
  -- concavity of the marks along the path (Lemma 2.2)
  have hw : ∀ a b, a ≠ b → A a b ≠ 0 → 1 ≤ -A a b := fun a b hab h => by
    have := hG.off a b hab; omega
  have hconc : ∀ k, 0 < k → k < m → D (k - 1) + D (k + 1) ≤ 2 * D k := by
    intro k hk0 hkm
    have hne1 : u (k - 1) ≠ u k := fun e => by have := hinj _ (by omega) _ (by omega) e; omega
    have hne2 : u (k + 1) ≠ u k := fun e => by have := hinj _ (by omega) _ (by omega) e; omega
    have hne12 : u (k - 1) ≠ u (k + 1) := fun e => by have := hinj _ (by omega) _ (by omega) e; omega
    have ha1 : A (u k) (u (k - 1)) ≠ 0 := by
      have := hadj (k - 1) (by omega)
      rwa [show k - 1 + 1 = k by omega, hG.symm] at this
    have ha2 := hadj k hkm
    have hsum := hnull (u k)
    rw [← Finset.add_sum_erase _ _ (mem_univ (u k)), hG.diag] at hsum
    have hsub : ({u (k - 1), u (k + 1)} : Finset ι) ⊆ univ.erase (u k) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_erase.2 ⟨hne1, mem_univ _⟩
      · exact mem_erase.2 ⟨hne2, mem_univ _⟩
    have hle : ∑ b ∈ ({u (k - 1), u (k + 1)} : Finset ι), -(A (u k) b * δ b) ≤
        ∑ b ∈ univ.erase (u k), -(A (u k) b * δ b) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => by
        have := hG.off (u k) b (Ne.symm (ne_of_mem_erase hb))
        have := hpos b
        nlinarith
    rw [Finset.sum_pair hne12, Finset.sum_neg_distrib] at hle
    have w1 := hw _ _ (Ne.symm hne1) ha1
    have w2 := hw _ _ (Ne.symm hne2) ha2
    have p1 := hpos (u (k - 1))
    have p2 := hpos (u (k + 1))
    simp only [hD]
    nlinarith
  obtain ⟨p, hpm, hmax, hinc, hdec⟩ := unimodal D m hconc
  set μ : ℚ := (D p : ℚ) with hμdef
  have hμ1 : (1 : ℚ) ≤ μ := by rw [hμdef]; exact_mod_cast hpos (u p)
  have hμ0 : (0 : ℚ) < μ := by linarith
  have hDq : ∀ k, (1 : ℚ) ≤ D k := fun k => by exact_mod_cast hpos (u k)
  set ρ : ℕ → ℚ := fun k => (t (u k) : ℚ) / D k with hρ
  set F : ι → ι → ℚ := fun a b => (-(A a b : ℚ)) * δ a * δ b * ((t a : ℚ) / δ a - (t b : ℚ) / δ b) ^ 2
    with hF
  set c : ℕ → ℚ := fun k => F (u k) (u (k + 1)) with hc
  -- the path energy is at most `Q ≤ 6`
  have hF0 : ∀ a b, 0 ≤ F a b := fun a b => by
    by_cases hab : a = b
    · subst hab; simp [hF]
    · have := hG.off a b hab
      have := hpos a; have := hpos b
      have h1 : (0 : ℚ) ≤ -(A a b : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ -A a b)
      have h2 : (0 : ℚ) ≤ δ a := by exact_mod_cast (by omega : (0 : ℤ) ≤ δ a)
      have h3 : (0 : ℚ) ≤ δ b := by exact_mod_cast (by omega : (0 : ℤ) ≤ δ b)
      simp only [hF]; positivity
  have hFs : ∀ a b, F a b = F b a := fun a b => by simp only [hF]; rw [hG.symm a b]; ring
  have hcsum : ∑ k ∈ range m, c k ≤ 6 := by
    have h1 := path_le F hF0 hFs u m hinj
    have h2 := sos A hG.symm δ (fun a => by have := hpos a; omega) hnull t
    have h3 : (Q A t t : ℚ) ≤ 6 := by exact_mod_cast hQ
    simp only [hc]
    linarith
  -- the variation weights
  set ψ : ℕ → ℚ := fun k => if k < p then 1 / (D k : ℚ) - 1 / D (k + 1) else 1 / (D (k + 1) : ℚ) - 1 / D k
    with hψ
  have hedge : ∀ k < m, ρ k - ρ (k + 1) ≤ c k / μ + μ / 4 * ψ k := by
    intro k hkm
    have hne : u k ≠ u (k + 1) := fun e => by have := hinj _ (by omega) _ (by omega) e; omega
    have hwk := hw _ _ hne (hadj k hkm)
    have := edge_bound (a := D k) (b := D (k + 1)) (w := -A (u k) (u (k + 1))) (ta := t (u k))
      (tb := t (u (k + 1))) (hpos _) (hpos _) hwk (μ := μ) (ψ := ψ k) hμ0 ?_ ?_
    · simp only [hρ, hc, hF]
      push_cast at this ⊢
      convert this using 2
    · intro heq
      by_cases hkp : k < p
      · refine ⟨by rw [hμdef]; exact_mod_cast (hinc k hkp).2 heq, ?_⟩
        simp only [hψ, if_pos hkp, heq, sub_self]
      · refine ⟨by rw [hμdef]; exact_mod_cast (hdec k (by omega) hkm).2 heq.symm, ?_⟩
        simp only [hψ, if_neg hkp, heq, sub_self]
    · intro hne'
      have hk1 := hDq k; have hk2 := hDq (k + 1)
      by_cases hkp : k < p
      · have hlt : D k + 1 ≤ D (k + 1) := by have := (hinc k hkp).1; omega
        have hlq : (D k : ℚ) + 1 ≤ D (k + 1) := by exact_mod_cast hlt
        simp only [hψ, if_pos hkp]
        exact inv_gap hk1 hlq
      · have hlt : D (k + 1) + 1 ≤ D k := by have := (hdec k (by omega) hkm).1; omega
        have hlq : (D (k + 1) : ℚ) + 1 ≤ D k := by exact_mod_cast hlt
        simp only [hψ, if_neg hkp]
        rw [mul_comm]
        exact inv_gap hk2 hlq
  -- telescoping
  have htel : ∑ k ∈ range m, (ρ k - ρ (k + 1)) = ρ 0 - ρ m := Finset.sum_range_sub' ρ m
  have hψsum : ∀ N, ∑ k ∈ range N, ψ k = if N ≤ p then 1 / (D 0 : ℚ) - 1 / D N
      else 1 / (D 0 : ℚ) - 2 / D p + 1 / D N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h1 : N + 1 ≤ p
      · rw [if_pos (by omega), if_pos h1]
        simp only [hψ, if_pos (show N < p by omega)]; ring
      · rw [if_neg h1]
        simp only [hψ, if_neg (show ¬ N < p by omega)]
        by_cases h2 : N ≤ p
        · rw [if_pos h2, show N = p by omega]; ring
        · rw [if_neg h2]; ring
  have hψm : ∑ k ∈ range m, ψ k = 1 / (D 0 : ℚ) - 2 / μ + 1 / D m := by
    rw [hψsum m]
    split_ifs with h
    · rw [show m = p by omega, hμdef]; ring
    · rfl
  have hsum := Finset.sum_le_sum fun k hk => hedge k (Finset.mem_range.1 hk)
  rw [htel, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, hψm] at hsum
  have hρ0 : ρ 0 ≤ ρ m + 6 / μ + μ / 4 * (1 / (D 0 : ℚ) - 2 / μ + 1 / D m) := by
    have : (∑ k ∈ range m, c k) / μ ≤ 6 / μ := div_le_div_of_nonneg_right hcsum hμ0.le
    linarith
  have hρm : ρ m ≤ 3 / D m := by
    simp only [hρ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj) (by linarith [hDq m])
  have h0μ : (D 0 : ℚ) ≤ μ := by rw [hμdef]; exact_mod_cast hmax 0 (Nat.zero_le _)
  have hμ6 : μ ≤ 6 := by rw [hμdef]; exact_mod_cast h6 (u p)
  have hfin := final_arith (hDq 0) (hDq m) h0μ hμ6 hρm hρ0
  have e : (D 0 : ℚ) * ρ 0 = t (u 0) := by
    simp only [hρ]; have := hDq 0; field_simp
  rw [e] at hfin
  have h32 : (t (u 0) : ℚ) < 32 := by linarith
  have : t (u 0) < 32 := by exact_mod_cast h32
  omega

/-- Affine data is connected (a cut without edges would give a nonzero isotropic vector with a zero coordinate). -/
lemma cutConn_of_affData {A : Matrix ι ι ℤ} {δ : ι → ℤ} (hA : Affine.AffData A δ) : CutConn A univ := by
  intro S _ hS hSne
  by_contra hcon
  push Not at hcon
  set x : ι → ℤ := fun a => if a ∈ S then δ a else 0 with hx
  obtain ⟨s, hs⟩ := hS
  have hx0 : x ≠ 0 := fun h => by
    have := congrFun h s
    simp only [hx, if_pos hs, Pi.zero_apply] at this
    have := hA.pos s; omega
  have hz : ∃ i, x i = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
      by_contra h; push Not at h
      exact hSne (Finset.eq_univ_of_forall h)
    exact ⟨i, by simp [hx, hi]⟩
  have hrow : ∀ i ∈ S, ∑ j, A i j * x j = 0 := fun i hi => by
    rw [← hA.null i]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S
    · simp [hx, hj]
    · rw [hcon i hi j (Finset.mem_sdiff.2 ⟨mem_univ _, hj⟩)]; simp
  have hQ : Q A x x = 0 := by
    unfold Q
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ S
    · have := hrow i hi
      rw [show ∑ j, x i * A i j * x j = x i * ∑ j, A i j * x j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, this, mul_zero]
    · simp [hx, hi]
  have := hA.proper x hx0 hz
  omega

/-- **Lemma 2.3 (bounded coordinates)** (`LPB-PROOF.md` §2). On a connected affine block (`Affine.AffData A δ`)
with marks `δ ≤ 6`: if an integral `t` has `tᵀAt ≤ 6` and `t_j ≤ 3`, then `t_i ≤ 31` for every `i`. -/
theorem endpoint_bound {A : Matrix ι ι ℤ} {δ : ι → ℤ} (hA : Affine.AffData A δ) (h6 : ∀ a, δ a ≤ 6)
    (t : ι → ℤ) (hQ : Q A t t ≤ 6) {j : ι} (hj : t j ≤ 3) (i : ι) : t i ≤ 31 := by
  obtain ⟨par, anc, hT⟩ := exists_tree hA.gcm.symm (cutConn_of_affData hA) (mem_univ j)
  have hstep : ∀ v, v ≠ j → (anc v).card = (anc (par v)).card + 1 ∧ A v (par v) ≠ 0 := fun v hv => by
    obtain ⟨-, hadj, he, hnot⟩ := hT.step v (mem_univ v) hv
    exact ⟨by rw [he, card_insert_of_notMem hnot], hadj⟩
  have hzero : ∀ v, (anc v).card = 0 → v = j := fun v hv => by
    by_contra hne; have := (hstep v hne).1; omega
  set m := (anc i).card with hm
  set u : ℕ → ι := fun k => par^[k] i with hu
  have hus : ∀ k, u (k + 1) = par (u k) := fun k => by
    simp only [hu, Function.iterate_succ_apply']
  have hcard : ∀ k ≤ m, (anc (u k)).card = m - k := by
    intro k hk
    induction k with
    | zero => simp [hu, hm]
    | succ k ih =>
      have ih := ih (by omega)
      have hne : u k ≠ j := fun e => by rw [e, hT.root] at ih; simp at ih; omega
      have := (hstep (u k) hne).1
      rw [hus]
      omega
  have hinj : ∀ k ≤ m, ∀ l ≤ m, u k = u l → k = l := fun k hk l hl he => by
    have h1 := hcard k hk; have h2 := hcard l hl
    rw [he] at h1; omega
  have hadj : ∀ k < m, A (u k) (u (k + 1)) ≠ 0 := fun k hk => by
    have hne : u k ≠ j := fun e => by
      have := hcard k hk.le; rw [e, hT.root] at this; simp at this; omega
    rw [hus]; exact (hstep (u k) hne).2
  have hum : u m = j := hzero _ (by rw [hcard m le_rfl]; simp)
  have := endpoint_path A hA.gcm δ (fun a => hA.pos a) h6 hA.null t hQ u m hinj hadj (by rw [hum]; exact hj)
  simpa [hu] using this

end Sum

end QuiverMutation.SimpleDesc.Phase

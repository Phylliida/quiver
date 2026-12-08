import QuiverMutation.FiniteType.SeedAct

/-!
# Rank-2 relations of seed mutation (FZFT, Theorem 2b infrastructure)

For a seed with skew-symmetric exchange matrix and two labels `k ≠ l`:

* `seed_square`, `cseed_square`: if `b_kl = 0`, then `μ_l μ_k t = μ_k μ_l t`;
* `seed_pentagon`, `cseed_pentagon`: if `|b_kl| = 1`, then `μ_k μ_l μ_k t = (μ_l μ_k t).perm (k l)`,
  i.e. the rank-2 cluster pattern of type `A₂` is 5-periodic [FZ I, §6] (S. Fomin, A. Zelevinsky,
  *Cluster algebras I: Foundations*, J. Amer. Math. Soc. 15 (2002)), here for the extended exchange
  matrix `(B; C)` with arbitrary `B`-entries outside `{k, l}²` and arbitrary `C` (coefficients of
  geometric type: the rows `i ∉ {k, l}` of `B` and all rows of `C` act as frozen rows).

Method. *Matrices:* every entry is a piecewise-bilinear function of the row data `(b_ik, b_il)`
and the column data `(b_kj, b_lj)`; splitting both into the five closed sign cones of the `A₂` fan
(`row5`, `col5`) determines the sign of every `pos`-argument, after which the identity is a
polynomial identity (`ring`).
*Clusters:* the exchange binomials are written with frozen monomials `frz` (`exch_eq`), and the
`A₂` relations with tropical coefficients are proved abstractly (`a2_cluster`). The case
`b_kl = -1` follows from the case `b_lk = 1` by relabelling (`Seed.mutate_perm`,
`CSeed.mutate_perm`) and involutivity.
-/

namespace QuiverMutation

namespace FiniteType

variable {n : ℕ}

/-! ### Piecewise-linear calculus for `pos` -/

lemma pos_of_nonneg' {x : ℤ} (h : 0 ≤ x) : pos x = x := max_eq_left h
lemma pos_of_nonpos' {x : ℤ} (h : x ≤ 0) : pos x = 0 := max_eq_right h

@[simp] lemma pos_one' : pos 1 = 1 := rfl
@[simp] lemma pos_neg_one' : pos (-1) = 0 := rfl
@[simp] lemma pos_zero' : pos 0 = 0 := rfl

/-- The five sign cones of the row data `(b_ik, b_il)` when `b_kl = 1`. -/
lemma row5 (a b : ℤ) : (0 ≤ a ∧ 0 ≤ b) ∨ (0 ≤ a ∧ b ≤ 0 ∧ 0 ≤ a + b) ∨ (0 ≤ a ∧ a + b ≤ 0) ∨
    (a ≤ 0 ∧ b ≤ 0) ∨ (a ≤ 0 ∧ 0 ≤ b) := by omega

/-- The five sign cones of the column data `(b_kj, b_lj)` when `b_kl = 1`. -/
lemma col5 (p q : ℤ) : (0 ≤ p ∧ 0 ≤ q) ∨ (p ≤ 0 ∧ 0 ≤ q ∧ 0 ≤ p + q) ∨ (p ≤ 0 ∧ 0 ≤ q ∧ p + q ≤ 0) ∨
    (p ≤ 0 ∧ q ≤ 0) ∨ (0 ≤ p ∧ q ≤ 0) := by omega

/-- Close a piecewise-bilinear identity in the row `(a, b)` and column `(p, q)` data. -/
macro "pent_close" a:term:max b:term:max p:term:max q:term:max : tactic =>
  `(tactic| (rcases row5 $a $b with h | h | h | h | h <;>
    rcases col5 $p $q with g | g | g | g | g <;>
    (simp (disch := omega) only [pos_of_nonneg', pos_of_nonpos']; try ring)))

/-- Close a piecewise-linear identity in the row data `(a, b)`. -/
macro "row_close" a:term:max b:term:max : tactic =>
  `(tactic| (rcases row5 $a $b with h | h | h | h | h <;>
    (simp (disch := omega) only [pos_of_nonneg', pos_of_nonpos']; try ring)))

/-- Close a piecewise-linear identity in the column data `(p, q)`. -/
macro "col_close" p:term:max q:term:max : tactic =>
  `(tactic| (rcases col5 $p $q with g | g | g | g | g <;>
    (simp (disch := omega) only [pos_of_nonneg', pos_of_nonpos']; try ring)))

/-! ### Exchange matrices -/

/-- The pentagon relation for extended exchange matrices in the case `b_kl = 1`. -/
theorem seed_pentagon_one {t : Seed n} (hB : IsSkew t.B) {k l : Fin n} (hkl : k ≠ l)
    (h1 : t.B k l = 1) :
    ((t.mutate k).mutate l).mutate k = ((t.mutate l).mutate k).perm (Equiv.swap k l) := by
  have hlk : t.B l k = -1 := by rw [hB k l, h1]
  have hkk : t.B k k = 0 := by have := hB k k; omega
  have hll : t.B l l = 0 := by have := hB l l; omega
  have hlk' : l ≠ k := hkl.symm
  cases t with
  | mk B C =>
  simp only at h1 hlk hkk hll
  simp only [Seed.mutate, Seed.perm, Seed.mk.injEq]
  constructor
  · funext i j
    simp only [relabel_apply]
    by_cases hik : i = k
    · rw [hik, Equiv.swap_apply_left]
      by_cases hjk : j = k
      · rw [hjk, Equiv.swap_apply_left]
        simp [mutate, h1, hlk, hkk, hll, hkl, hlk']
      by_cases hjl : j = l
      · rw [hjl, Equiv.swap_apply_right]
        simp [mutate, h1, hlk, hkl, hlk']
      rw [Equiv.swap_apply_of_ne_of_ne hjk hjl]
      simp [mutate, h1, hlk, hkl, hlk', hjk, hjl]
      col_close (B k j) (B l j)
    by_cases hil : i = l
    · rw [hil, Equiv.swap_apply_right]
      by_cases hjk : j = k
      · rw [hjk, Equiv.swap_apply_left]
        simp [mutate, h1, hlk, hkl, hlk']
      by_cases hjl : j = l
      · rw [hjl, Equiv.swap_apply_right]
        simp [mutate, h1, hlk, hkk, hll, hkl, hlk']
      rw [Equiv.swap_apply_of_ne_of_ne hjk hjl]
      simp [mutate, h1, hlk, hkl, hlk', hjk, hjl]
      col_close (B k j) (B l j)
    by_cases hjk : j = k
    · rw [hjk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hik hil]
      simp [mutate, h1, hlk, hkl, hlk', hik, hil]
      row_close (B i k) (B i l)
    by_cases hjl : j = l
    · rw [hjl, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hik hil]
      simp [mutate, h1, hlk, hkl, hlk', hik, hil]
      row_close (B i k) (B i l)
    rw [Equiv.swap_apply_of_ne_of_ne hik hil, Equiv.swap_apply_of_ne_of_ne hjk hjl]
    simp [mutate, h1, hlk, hkl, hlk', hik, hil, hjk, hjl]
    pent_close (B i k) (B i l) (B k j) (B l j)
  · funext i j
    by_cases hjk : j = k
    · rw [hjk, Equiv.swap_apply_left]
      simp [mutate, h1, hlk, hkl, hlk']
      row_close (C i k) (C i l)
    by_cases hjl : j = l
    · rw [hjl, Equiv.swap_apply_right]
      simp [mutate, h1, hlk, hkl, hlk']
      row_close (C i k) (C i l)
    rw [Equiv.swap_apply_of_ne_of_ne hjk hjl]
    simp [mutate, h1, hlk, hkl, hlk', hjk, hjl]
    pent_close (C i k) (C i l) (B k j) (B l j)

lemma Seed.perm_swap_swap (t : Seed n) (k l : Fin n) :
    (t.perm (Equiv.swap k l)).perm (Equiv.swap k l) = t := by
  rw [Seed.perm_perm, Equiv.swap_mul_self, Seed.perm_one]

/-- **Pentagon relation** for extended exchange matrices [FZ I, §6]: if `|b_kl| = 1` then
`μ_k μ_l μ_k t = (μ_l μ_k t)` with the labels `k, l` swapped; all other entries of `B` and all of
`C` are arbitrary integers. -/
theorem seed_pentagon {t : Seed n} (hB : IsSkew t.B) {k l : Fin n} (hkl : k ≠ l)
    (h1 : |t.B k l| = 1) :
    ((t.mutate k).mutate l).mutate k = ((t.mutate l).mutate k).perm (Equiv.swap k l) := by
  rcases (abs_eq zero_le_one).mp h1 with h | h
  · exact seed_pentagon_one hB hkl h
  have h' : t.B l k = 1 := by rw [hB k l, h]; norm_num
  have P := seed_pentagon_one hB hkl.symm h'
  rw [Equiv.swap_comm] at P
  have Q := Seed.mutate_perm (Equiv.swap k l) l ((t.mutate k).mutate l)
  rw [Equiv.swap_apply_right, ← P, Seed.mutate_mutate] at Q
  rw [Q, Seed.perm_swap_swap]

/-- **Square relation** for extended exchange matrices: mutations at `k, l` with `b_kl = 0`
commute. -/
theorem seed_square {t : Seed n} (hB : IsSkew t.B) {k l : Fin n} (hkl : k ≠ l) (h0 : t.B k l = 0) :
    (t.mutate k).mutate l = (t.mutate l).mutate k := by
  have hlk : t.B l k = 0 := by rw [hB k l, h0]; norm_num
  have hkk : t.B k k = 0 := by have := hB k k; omega
  have hll : t.B l l = 0 := by have := hB l l; omega
  have hlk' : l ≠ k := hkl.symm
  cases t with
  | mk B C =>
  simp only at h0 hlk hkk hll
  clear hB
  simp only [Seed.mutate, Seed.mk.injEq]
  constructor
  · funext i j
    by_cases hik : i = k <;> by_cases hil : i = l <;> by_cases hjk : j = k <;>
      by_cases hjl : j = l <;>
      (simp [mutate, h0, hlk, hkk, hll, hkl, hlk', hik, hil, hjk, hjl]; try ring)
  · funext i j
    by_cases hjk : j = k <;> by_cases hjl : j = l <;>
      (simp [mutate, h0, hlk, hkl, hlk', hjk, hjl]; try ring)

/-! ### The cluster: rank-2 exchange relations with frozen monomials -/

/-- The `A₂` exchange relations with coefficients in a tropical semifield (written multiplicatively
by a homomorphism `M` from exponent vectors): starting from the cluster `(u, v)` with frozen
exponent vectors `a` (column `k`) and `b` (column `l`) and `b_kl = 1`, the cluster after
`μ_k μ_l μ_k` is the cluster after `μ_l μ_k` with the two entries swapped. -/
lemma a2_cluster {K : Type*} [Field K] {ι : Type*} (M : (ι → ℤ) → K)
    (hM : ∀ f g, M (f + g) = M f * M g)
    (a b d c a' : ι → ℤ) (hd : ∀ ρ, d ρ = b ρ + pos (a ρ))
    (hc : ∀ ρ, c ρ = -a ρ + pos (b ρ + pos (a ρ))) (ha' : ∀ ρ, a' ρ = a ρ - pos (-b ρ))
    {u v u1 v2 u3 v1 u2 : K} (hu : u ≠ 0) (hv : v ≠ 0) (hu1n : u1 ≠ 0)
    (hu1 : u1 = (M (fun ρ => pos (a ρ)) + M (fun ρ => pos (-a ρ)) * v) / u)
    (hv2 : v2 = (M (fun ρ => pos (d ρ)) + M (fun ρ => pos (-d ρ)) * u1) / v)
    (hu3 : u3 = (M (fun ρ => pos (c ρ)) + M (fun ρ => pos (-c ρ)) * v2) / u1)
    (hv1 : v1 = (M (fun ρ => pos (b ρ)) * u + M (fun ρ => pos (-b ρ))) / v)
    (hu2 : u2 = (M (fun ρ => pos (a' ρ)) * v1 + M (fun ρ => pos (-a' ρ))) / u) :
    u3 = v1 ∧ v2 = u2 := by
  have e1 : M (fun ρ => pos (d ρ)) = M (fun ρ => pos (a' ρ)) * M (fun ρ => pos (b ρ)) := by
    rw [← hM]; congr 1; funext ρ; simp only [Pi.add_apply, hd, ha']; row_close (a ρ) (b ρ)
  have e2 : M (fun ρ => pos (-d ρ)) * M (fun ρ => pos (a ρ)) =
      M (fun ρ => pos (a' ρ)) * M (fun ρ => pos (-b ρ)) := by
    rw [← hM, ← hM]; congr 1; funext ρ; simp only [Pi.add_apply, hd, ha']; row_close (a ρ) (b ρ)
  have e3 : M (fun ρ => pos (-d ρ)) * M (fun ρ => pos (-a ρ)) = M (fun ρ => pos (-a' ρ)) := by
    rw [← hM]; congr 1; funext ρ; simp only [Pi.add_apply, hd, ha']; row_close (a ρ) (b ρ)
  have e4 : M (fun ρ => pos (c ρ)) = M (fun ρ => pos (b ρ)) * M (fun ρ => pos (-a ρ)) := by
    rw [← hM]; congr 1; funext ρ; simp only [Pi.add_apply, hc]; row_close (a ρ) (b ρ)
  have e5 : M (fun ρ => pos (-c ρ)) * M (fun ρ => pos (d ρ)) =
      M (fun ρ => pos (b ρ)) * M (fun ρ => pos (a ρ)) := by
    rw [← hM, ← hM]; congr 1; funext ρ; simp only [Pi.add_apply, hc, hd]; row_close (a ρ) (b ρ)
  have e6 : M (fun ρ => pos (-c ρ)) * M (fun ρ => pos (-d ρ)) = M (fun ρ => pos (-b ρ)) := by
    rw [← hM]; congr 1; funext ρ; simp only [Pi.add_apply, hc, hd]; row_close (a ρ) (b ρ)
  have hu1' : u1 * u = M (fun ρ => pos (a ρ)) + M (fun ρ => pos (-a ρ)) * v := by
    rw [hu1]; field_simp
  constructor
  · have hv2' : v2 * v = M (fun ρ => pos (d ρ)) + M (fun ρ => pos (-d ρ)) * u1 := by
      rw [hv2]; field_simp
    rw [hu3, hv1, div_eq_div_iff hu1n hv]
    linear_combination v * e4 + e5 + u1 * e6 - M (fun ρ => pos (b ρ)) * hu1' +
      M (fun ρ => pos (-c ρ)) * hv2'
  · rw [hv2, hu2, hv1, hu1]
    field_simp
    linear_combination u * e1 + e2 + v * e3

/-- Frozen indices for the rank-2 pair `{k, l}`: rows `i ∉ {k, l}` of `B` and all rows of `C`. -/
abbrev Frz (k l : Fin n) := {i : Fin n // i ≠ k ∧ i ≠ l} ⊕ Fin n

/-- The frozen monomial `y^{φ_C} ∏_{i ∉ {k,l}} x_i^{φ_i}`. -/
noncomputable def frz (x : Fin n → Amb n) (k l : Fin n) (φ : Frz k l → ℤ) : Amb n :=
  ymon (fun j => φ (Sum.inr j)) * ∏ i : {i : Fin n // i ≠ k ∧ i ≠ l}, x i ^ φ (Sum.inl i)

/-- The frozen part of column `m` of the extended exchange matrix of `t`. -/
def colv (t : CSeed n) (k l m : Fin n) : Frz k l → ℤ :=
  Sum.elim (fun i => t.s.B i m) (fun j => t.s.C j m)

/-- `frz` is multiplicative in the exponent vector (the frozen cluster variables are nonzero). -/
lemma frz_add (x : Fin n → Amb n) (k l : Fin n) (hx : ∀ i, x i ≠ 0) (f g : Frz k l → ℤ) :
    frz x k l (f + g) = frz x k l f * frz x k l g := by
  simp only [frz, Pi.add_apply]
  rw [show (fun j => f (Sum.inr j) + g (Sum.inr j)) =
      (fun j => f (Sum.inr j)) + (fun j => g (Sum.inr j)) from rfl, ymon_add]
  simp only [zpow_add₀ (hx _), Finset.prod_mul_distrib]
  ring

/-- Split the factors `x'_k`, `x'_l` off a product over all labels. -/
lemma prod_split_zpow {k l : Fin n} (hkl : k ≠ l) (x x' : Fin n → Amb n)
    (hag : ∀ i, i ≠ k → i ≠ l → x' i = x i) (e : Fin n → ℤ) :
    ∏ i, x' i ^ e i = x' k ^ e k * x' l ^ e l * ∏ i : {i : Fin n // i ≠ k ∧ i ≠ l}, x i ^ e i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hkl.symm, Finset.mem_univ l⟩),
    Finset.prod_subtype ((Finset.univ.erase k).erase l) (p := fun i => i ≠ k ∧ i ≠ l)
      (by intro i; simp [and_comm])]
  rw [← mul_assoc]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [hag i i.2.1 i.2.2]

/-- The exchange binomial at `m` of a seed whose cluster agrees with `x` off `{k, l}`. -/
lemma exch_eq {k l : Fin n} (hkl : k ≠ l) (x : Fin n → Amb n) (t' : CSeed n)
    (hag : ∀ i, i ≠ k → i ≠ l → t'.x i = x i) (m : Fin n) :
    t'.exch m = frz x k l (fun ρ => pos (colv t' k l m ρ)) *
        (t'.x k ^ pos (t'.s.B k m) * t'.x l ^ pos (t'.s.B l m)) +
      frz x k l (fun ρ => pos (-colv t' k l m ρ)) *
        (t'.x k ^ pos (-t'.s.B k m) * t'.x l ^ pos (-t'.s.B l m)) := by
  rw [CSeed.exch, prod_split_zpow hkl x t'.x hag, prod_split_zpow hkl x t'.x hag]
  simp only [frz, colv, Sum.elim_inl, Sum.elim_inr]
  ring

/-! ### Seeds with cluster -/

lemma CSeed.ext' {t t' : CSeed n} (hs : t.s = t'.s) (hx : t.x = t'.x) : t = t' := by
  cases t; cases t'; simp_all

/-- The pentagon relation for seeds with cluster in the case `b_kl = 1`. -/
theorem cseed_pentagon_one {t : CSeed n} (hB : IsSkew t.s.B) {k l : Fin n} (hkl : k ≠ l)
    (h1 : t.s.B k l = 1) (hx : ∀ i, t.x i ≠ 0) (hxk : (t.mutate k).x k ≠ 0) :
    ((t.mutate k).mutate l).mutate k = ((t.mutate l).mutate k).perm (Equiv.swap k l) := by
  have hlk : t.s.B l k = -1 := by rw [hB k l, h1]
  have hkk : t.s.B k k = 0 := by have := hB k k; omega
  have hll : t.s.B l l = 0 := by have := hB l l; omega
  have hlk' : l ≠ k := hkl.symm
  refine CSeed.ext' (seed_pentagon_one hB hkl h1) ?_
  -- cluster variables and their agreement off `{k, l}`
  have upd : ∀ (s : CSeed n) (m i : Fin n), i ≠ m → (s.mutate m).x i = s.x i :=
    fun s m i h => Function.update_of_ne h _ _
  have upd' : ∀ (s : CSeed n) (m : Fin n), (s.mutate m).x m = s.exch m / s.x m :=
    fun s m => Function.update_self _ _ _
  have ag1 : ∀ i, i ≠ k → i ≠ l → (t.mutate k).x i = t.x i := fun i hik _ => upd _ _ _ hik
  have ag2 : ∀ i, i ≠ k → i ≠ l → ((t.mutate k).mutate l).x i = t.x i := fun i hik hil => by
    rw [upd _ _ _ hil, upd _ _ _ hik]
  have ag1' : ∀ i, i ≠ k → i ≠ l → (t.mutate l).x i = t.x i := fun i _ hil => upd _ _ _ hil
  -- matrix entries needed in the exchange binomials
  have b1kl : (t.mutate k).s.B k l = -1 := by
    simp [CSeed.mutate, Seed.mutate, mutate_apply_k_left, h1]
  have b1ll : (t.mutate k).s.B l l = 0 := by
    simp [CSeed.mutate, Seed.mutate, mutate, hlk', h1, hlk, hll]
  have b2kk : ((t.mutate k).mutate l).s.B k k = 0 := by
    simp [CSeed.mutate, Seed.mutate, mutate, hlk', hkl, h1, hlk, hkk]
  have b2lk : ((t.mutate k).mutate l).s.B l k = -1 := by
    simp [CSeed.mutate, Seed.mutate, mutate, hlk', hkl, h1, hlk]
  have c1kk : (t.mutate l).s.B k k = 0 := by
    simp [CSeed.mutate, Seed.mutate, mutate, hkl, h1, hlk, hkk]
  have c1lk : (t.mutate l).s.B l k = 1 := by
    simp [CSeed.mutate, Seed.mutate, mutate, hkl, hlk]
  -- the five exchange relations in terms of frozen monomials
  have E1 : (t.mutate k).x k = (frz t.x k l (fun ρ => pos (colv t k l k ρ)) +
      frz t.x k l (fun ρ => pos (-colv t k l k ρ)) * t.x l) / t.x k := by
    rw [upd', exch_eq hkl t.x t (fun _ _ _ => rfl), hkk, hlk]
    simp
  have E2 : ((t.mutate k).mutate l).x l = (frz t.x k l (fun ρ => pos (colv (t.mutate k) k l l ρ)) +
      frz t.x k l (fun ρ => pos (-colv (t.mutate k) k l l ρ)) * (t.mutate k).x k) / t.x l := by
    rw [upd', exch_eq hkl t.x _ ag1, b1kl, b1ll, upd _ _ _ hlk']
    simp
  have E3 : (((t.mutate k).mutate l).mutate k).x k =
      (frz t.x k l (fun ρ => pos (colv ((t.mutate k).mutate l) k l k ρ)) +
      frz t.x k l (fun ρ => pos (-colv ((t.mutate k).mutate l) k l k ρ)) *
        ((t.mutate k).mutate l).x l) / (t.mutate k).x k := by
    rw [upd', exch_eq hkl t.x _ ag2, b2kk, b2lk, upd _ _ _ hkl]
    simp
  have E4 : (t.mutate l).x l = (frz t.x k l (fun ρ => pos (colv t k l l ρ)) * t.x k +
      frz t.x k l (fun ρ => pos (-colv t k l l ρ))) / t.x l := by
    rw [upd', exch_eq hkl t.x t (fun _ _ _ => rfl), h1, hll]
    simp
  have E5 : ((t.mutate l).mutate k).x k = (frz t.x k l (fun ρ => pos (colv (t.mutate l) k l k ρ)) *
      (t.mutate l).x l + frz t.x k l (fun ρ => pos (-colv (t.mutate l) k l k ρ))) / t.x k := by
    rw [upd', exch_eq hkl t.x _ ag1', c1kk, c1lk, upd _ _ _ hkl]
    simp
  obtain ⟨A1, A2⟩ := a2_cluster (frz t.x k l) (frz_add t.x k l hx) (colv t k l k) (colv t k l l)
    (colv (t.mutate k) k l l) (colv ((t.mutate k).mutate l) k l k) (colv (t.mutate l) k l k)
    (by
      rintro (⟨i, hik, hil⟩ | j)
      · simp [colv, CSeed.mutate, Seed.mutate, mutate, hik, hlk', h1]
      · simp [colv, CSeed.mutate, Seed.mutate, mutate, hlk', h1])
    (by
      rintro (⟨i, hik, hil⟩ | j)
      · simp [colv, CSeed.mutate, Seed.mutate, mutate, hik, hil, hlk', hkl, h1, hlk]
      · simp [colv, CSeed.mutate, Seed.mutate, mutate, hlk', hkl, h1, hlk])
    (by
      rintro (⟨i, hik, hil⟩ | j)
      · simp [colv, CSeed.mutate, Seed.mutate, mutate, hil, hkl, hlk]
      · simp [colv, CSeed.mutate, Seed.mutate, mutate, hkl, hlk])
    (hx k) (hx l) hxk E1 E2 E3 E4 E5
  funext i
  simp only [CSeed.perm_x]
  by_cases hik : i = k
  · rw [hik, Equiv.swap_apply_left, A1, upd _ _ _ hlk']
  by_cases hil : i = l
  · rw [hil, Equiv.swap_apply_right, upd _ _ _ hlk', A2]
  rw [Equiv.swap_apply_of_ne_of_ne hik hil, upd _ _ _ hik, ag2 i hik hil, upd _ _ _ hik,
    ag1' i hik hil]

lemma CSeed.perm_swap_swap (t : CSeed n) (k l : Fin n) :
    (t.perm (Equiv.swap k l)).perm (Equiv.swap k l) = t := by
  rw [CSeed.perm_perm, Equiv.swap_mul_self, CSeed.perm_one]

/-- The pentagon relation for seeds with cluster, with only the non-vanishing hypotheses that are
used: the initial cluster and the two once-mutated variables `(μ_k t).x k`, `(μ_l t).x l` are
nonzero. -/
theorem cseed_pentagon' {t : CSeed n} (hB : IsSkew t.s.B) {k l : Fin n} (hkl : k ≠ l)
    (h1 : |t.s.B k l| = 1)
    (hx : ∀ i, t.x i ≠ 0) (hxk : (t.mutate k).x k ≠ 0) (hxl : (t.mutate l).x l ≠ 0) :
    ((t.mutate k).mutate l).mutate k = ((t.mutate l).mutate k).perm (Equiv.swap k l) := by
  rcases (abs_eq zero_le_one).mp h1 with h | h
  · exact cseed_pentagon_one hB hkl h hx hxk
  have h' : t.s.B l k = 1 := by rw [hB k l, h]; norm_num
  have hkk : t.s.B k k = 0 := by have := hB k k; omega
  have hlk' : l ≠ k := hkl.symm
  have P := cseed_pentagon_one hB hkl.symm h' hx hxl
  rw [Equiv.swap_comm] at P
  -- `r = μ_k μ_l t` is fixed by `μ_l μ_l`
  have hrll : ((t.mutate l).mutate k).s.B l l = 0 := by
    have := hB l l
    simp [CSeed.mutate, Seed.mutate, mutate, hlk', hkl, h, h']
    omega
  have hrl : ((t.mutate l).mutate k).x l ≠ 0 := by
    rw [show ((t.mutate l).mutate k).x l = (t.mutate l).x l from Function.update_of_ne hlk' _ _]
    exact hxl
  have hrex : ((t.mutate l).mutate k).exch l ≠ 0 := by
    have e : (((t.mutate l).mutate k).mutate l).x l = ((t.mutate l).mutate k).exch l /
        ((t.mutate l).mutate k).x l := Function.update_self _ _ _
    rw [P, CSeed.perm_x, Equiv.swap_apply_right,
      show ((t.mutate k).mutate l).x k = (t.mutate k).x k from Function.update_of_ne hkl _ _] at e
    intro h0
    rw [h0, zero_div] at e
    exact hxk e
  have Q := CSeed.mutate_perm (Equiv.swap k l) l ((t.mutate k).mutate l)
  rw [Equiv.swap_apply_right, ← P, CSeed.mutate_mutate _ l hrll hrl hrex] at Q
  rw [Q, CSeed.perm_swap_swap]

set_option linter.unusedVariables false in
/-- **Pentagon relation** for seeds with cluster [FZ I, §6]: if `|b_kl| = 1` then
`μ_k μ_l μ_k t = (μ_l μ_k t)` with the labels `k, l` swapped: the `A₂` exchange relations with
coefficients of geometric type (frozen variables `x_i`, `i ∉ {k,l}`, and `y`) are 5-periodic.
The hypotheses `hxkl`, `hxlk` are not needed (see `cseed_pentagon'`). -/
theorem cseed_pentagon {t : CSeed n} (hB : IsSkew t.s.B) {k l : Fin n} (hkl : k ≠ l)
    (h1 : |t.s.B k l| = 1)
    (hx : ∀ i, t.x i ≠ 0) (hxk : (t.mutate k).x k ≠ 0) (hxl : (t.mutate l).x l ≠ 0)
    (hxkl : ((t.mutate k).mutate l).x l ≠ 0) (hxlk : ((t.mutate l).mutate k).x k ≠ 0) :
    ((t.mutate k).mutate l).mutate k = ((t.mutate l).mutate k).perm (Equiv.swap k l) :=
  cseed_pentagon' hB hkl h1 hx hxk hxl

/-- If `b_lk = 0`, mutation at `l` does not change the exchange binomial at `k`. -/
lemma exch_mutate_of_zero (t : CSeed n) {k l : Fin n} (hkl : k ≠ l) (h0 : t.s.B l k = 0) :
    (t.mutate l).exch k = t.exch k := by
  simp only [CSeed.exch]
  have hC : ∀ j, (t.mutate l).s.C j k = t.s.C j k := fun j => by
    simp [CSeed.mutate, Seed.mutate, hkl, h0]
  have hP : ∀ (f : ℤ → ℤ), f 0 = 0 →
      ∏ i, (t.mutate l).x i ^ f ((t.mutate l).s.B i k) = ∏ i, t.x i ^ f (t.s.B i k) := by
    intro f hf
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hil : i = l
    · subst hil
      simp [CSeed.mutate, Seed.mutate, mutate_apply_k_left, h0, hf]
    · simp [CSeed.mutate, Seed.mutate, mutate, hil, hkl, h0]
  rw [hP (fun z => pos z) rfl, hP (fun z => pos (-z)) rfl]
  simp only [hC]

/-- **Square relation** for seeds with cluster: mutations at `k, l` with `b_kl = 0` commute. -/
theorem cseed_square {t : CSeed n} (hB : IsSkew t.s.B) {k l : Fin n} (hkl : k ≠ l)
    (h0 : t.s.B k l = 0) :
    (t.mutate k).mutate l = (t.mutate l).mutate k := by
  have hlk : t.s.B l k = 0 := by rw [hB k l, h0]; norm_num
  refine CSeed.ext' (seed_square hB hkl h0) ?_
  funext i
  simp only [CSeed.mutate]
  by_cases hik : i = k
  · subst hik
    rw [Function.update_of_ne hkl, Function.update_self, Function.update_self,
      Function.update_of_ne hkl]
    exact congrArg (· / t.x i) (exch_mutate_of_zero t hkl hlk).symm
  by_cases hil : i = l
  · subst hil
    rw [Function.update_self, Function.update_of_ne hkl.symm, Function.update_of_ne hkl.symm,
      Function.update_self]
    exact congrArg (· / t.x i) (exch_mutate_of_zero t hkl.symm h0)
  rw [Function.update_of_ne hil, Function.update_of_ne hik, Function.update_of_ne hik,
    Function.update_of_ne hil]

end FiniteType

end QuiverMutation

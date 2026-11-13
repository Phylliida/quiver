import QuiverMutation.CoxInv

/-!
# Ringel's cone for the Coxeter transformation

C. M. Ringel, *The spectral radius of the Coxeter transformations for a generalized Cartan matrix*,
Math. Ann. 300 (1994) 331–339. For an acyclic quiver with a unique source and a *grip* (a path
`g 0 → g 1 → ⋯ → g t` with conditions (1)–(4) of the paper, `Grip`), the inverse Coxeter matrix
`Ψ = Φ⁻¹` maps the cone `K` spanned by the vectors `b(v)` into itself (`b(g r) = Σ_{s ≥ r} e_{g s}`,
`b(v) = e_v` off the grip), and a power of `Ψ` maps `K` into its interior.

`Ψ` is computed by the knitting recursion (`psi_rec`)
`(Ψ c)_k = -c_k + Σ_{j < k} b_jk (Ψ c)_j + Σ_{j > k} b_kj c_j`,
which only depends on the orientation. All estimates are by induction along the labels.

Ringel's own proof of primitivity uses exact-time claims about how positivity travels backwards;
here primitivity comes from three facts instead: `Ψ` reverses every arrow in the cone order
(`b(w) ≼ Ψ b(w')` for `w → w'`), `m ≼ Ψ m` for the all-ones vector `m` (positivity persists), and one
vertex `s` with `m ≼ Ψ^k b(s)`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### The knitting recursion -/

/-- `Ψ = Φ⁻¹`. -/
noncomputable def psiM (B : Mat n) : Mat n := coxPow (companion_isUnitri B) (-1)

lemma companion_transpose_mul_psiM (B : Mat n) : (companion B)ᵀ * psiM B = -companion B := by
  rw [psiM, coxInv_eq_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul,
    companionInv_mul, transpose_one, Matrix.one_mul]

/-- **Knitting recursion.** -/
lemma psi_rec (B : Mat n) (c : Vec n) (k : Fin n) :
    (psiM B *ᵥ c) k = -c k + ∑ j ∈ Finset.univ.filter (· < k), B j k * (psiM B *ᵥ c) j +
      ∑ j ∈ Finset.univ.filter (k < ·), B k j * c j := by
  have h := congrFun (congrArg (· *ᵥ c) (companion_transpose_mul_psiM B)) k
  simp only [← mulVec_mulVec, neg_mulVec] at h
  set y := psiM B *ᵥ c
  have lhs : ((companion B)ᵀ *ᵥ y) k = y k - ∑ j ∈ Finset.univ.filter (· < k), B j k * y j := by
    simp only [mulVec, dotProduct, transpose_apply, companion]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· < k)]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ x < k),
        (if x = k then (1 : ℤ) else if x < k then -B x k else 0) * y x = y k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b hb hbk; simp only [Finset.mem_filter] at hb; simp [hbk, hb.2]
      · intro h; simp at h
    rw [h2]
    have h3 : ∑ x ∈ Finset.univ.filter (· < k),
        (if x = k then (1 : ℤ) else if x < k then -B x k else 0) * y x =
          -∑ j ∈ Finset.univ.filter (· < k), B j k * y j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter] at hx
      simp [ne_of_lt hx.2, hx.2]
    rw [h3]; ring
  have rhs : (companion B *ᵥ c) k = c k - ∑ j ∈ Finset.univ.filter (k < ·), B k j * c j := by
    simp only [mulVec, dotProduct, companion]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (k < ·)]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x => ¬ k < x),
        (if k = x then (1 : ℤ) else if k < x then -B k x else 0) * c x = c k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro b hb hbk; simp only [Finset.mem_filter] at hb; simp [Ne.symm hbk, hb.2]
      · intro h; simp at h
    rw [h2]
    have h3 : ∑ x ∈ Finset.univ.filter (k < ·),
        (if k = x then (1 : ℤ) else if k < x then -B k x else 0) * c x =
          -∑ j ∈ Finset.univ.filter (k < ·), B k j * c j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [Finset.mem_filter] at hx
      simp [ne_of_lt hx.2, hx.2]
    rw [h3]; ring
  rw [lhs, Pi.neg_apply, rhs] at h
  linarith

/-! ### Grips -/

/-- Reachability along arrows. -/
def Reach (B : Mat n) : Fin n → Fin n → Prop := Relation.ReflTransGen fun a b => 0 < B a b

/-- **A grip** (Ringel, conditions (1)–(4)), for an upper labelled quiver. -/
structure Grip (B : Mat n) where
  t : ℕ
  ht : 1 ≤ t
  g : ℕ → Fin n
  inj : ∀ r s, r ≤ t → s ≤ t → g r = g s → r = s
  arrow : ∀ r, r < t → 0 < B (g r) (g (r + 1))
  /-- (1) `g 0` is the only source. -/
  src : ∀ v, v ≠ g 0 → ∃ j, 0 < B j v
  no_in : ∀ j, ¬ 0 < B j (g 0)
  /-- (2) `g 0` has weighted degree `≥ 3`. -/
  deg : 3 ≤ ∑ x, B (g 0) x
  /-- (4) one path from `g 0` to `g r` and from `g r` to `g t`. -/
  inner_in : ∀ r, 0 < r → r < t → ∀ j, 0 < B j (g r) → j = g (r - 1)
  inner_out : ∀ r, 0 < r → r < t → ∀ y, 0 < B (g r) y → y ≠ g (r + 1) → ¬ Reach B y (g t)
  /-- (3) -/
  extra : (2 ≤ B (g 0) (g 1) ∧ 2 ≤ B (g (t - 1)) (g t)) ∨ (2 ≤ t ∧ 0 < B (g 0) (g t)) ∨
    ∃ x1 x, 0 < B (g 0) x1 ∧ x1 ≠ g 1 ∧ Reach B x1 x ∧ 0 < B x (g t) ∧ x ≠ g (t - 1)

variable {B : Mat n}

section Basic

variable (hskew : IsSkew B) (hup : UpperLabelled B)
include hskew hup

lemma lt_of_pos {a b : Fin n} (h : 0 < B a b) : a < b := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact hab
  · have := hskew a a; omega
  · have := hup b a hab; rw [hskew] at this; omega

lemma B_nonneg_of_lt {a b : Fin n} (h : a < b) : 0 ≤ B a b := hup a b h

lemma reach_le {a b : Fin n} (h : Reach B a b) : a ≤ b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (lt_of_pos hskew hup hbc).le

/-- A sum over the in-neighbours of `k` with a unique in-neighbour `j0`. -/
lemma sum_in_single {k j0 : Fin n} (hj0 : j0 < k) (huniq : ∀ j, 0 < B j k → j = j0)
    (y : Vec n) : ∑ j ∈ Finset.univ.filter (· < k), B j k * y j = B j0 k * y j0 := by
  rw [Finset.sum_eq_single j0]
  · intro j hj hne
    simp only [Finset.mem_filter] at hj
    have h0 : B j k = 0 := by
      rcases (hup j k hj.2).lt_or_eq with h | h
      · exact absurd (huniq j h) hne
      · exact h.symm
    rw [h0, zero_mul]
  · intro h; simp [hj0] at h

/-- Terms of the in-sum are nonnegative when `y ≥ 0`. -/
lemma single_le_sum_in {k j0 : Fin n} (hj0 : j0 < k) {y : Vec n} (hy : ∀ u, 0 ≤ y u) :
    B j0 k * y j0 ≤ ∑ j ∈ Finset.univ.filter (· < k), B j k * y j :=
  Finset.single_le_sum (f := fun j => B j k * y j)
    (fun j hj => mul_nonneg (hup j k (Finset.mem_filter.1 hj).2) (hy j))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0⟩)

lemma sum_in_nonneg (k : Fin n) {y : Vec n} (hy : ∀ u, 0 ≤ y u) :
    0 ≤ ∑ j ∈ Finset.univ.filter (· < k), B j k * y j :=
  Finset.sum_nonneg fun j hj => mul_nonneg (hup j k (Finset.mem_filter.1 hj).2) (hy j)

lemma sum_out_nonneg (k : Fin n) {c : Vec n} (hc : ∀ u, 0 ≤ c u) :
    0 ≤ ∑ j ∈ Finset.univ.filter (k < ·), B k j * c j :=
  Finset.sum_nonneg fun j hj => mul_nonneg (hup k j (Finset.mem_filter.1 hj).2) (hc j)

lemma single_le_sum_out {k j0 : Fin n} (hj0 : k < j0) {c : Vec n} (hc : ∀ u, 0 ≤ c u) :
    B k j0 * c j0 ≤ ∑ j ∈ Finset.univ.filter (k < ·), B k j * c j :=
  Finset.single_le_sum (f := fun j => B k j * c j)
    (fun j hj => mul_nonneg (hup k j (Finset.mem_filter.1 hj).2) (hc j))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0⟩)

/-- **Lemma 2 (first part)**: `Ψ e_x ≥ 0` unless `x` is a source. -/
lemma psi_simple_nonneg {x : Fin n} (hx : ∃ j, 0 < B j x) (k : Fin n) :
    0 ≤ (psiM B *ᵥ simple x) k := by
  refine WellFoundedLT.induction (motive := fun k => 0 ≤ (psiM B *ᵥ simple x) k) k (fun k ih => ?_)
  simp only at ih ⊢
  have hy : ∀ j ∈ Finset.univ.filter (· < k), 0 ≤ B j k * (psiM B *ᵥ simple x) j :=
    fun j hj => mul_nonneg (hup j k (Finset.mem_filter.1 hj).2) (ih j (Finset.mem_filter.1 hj).2)
  have hout : 0 ≤ ∑ j ∈ Finset.univ.filter (k < ·), B k j * simple x j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hup k j (Finset.mem_filter.1 hj).2)
      (by simp only [simple, Pi.single_apply]; split_ifs <;> norm_num)
  rw [psi_rec]
  by_cases hkx : k = x
  · subst hkx
    obtain ⟨j0, hj0⟩ := hx
    have hj0k := lt_of_pos hskew hup hj0
    -- `(Ψ e_x)_{j0} ≥ b_{j0 x}`
    have hkk : simple k k = 1 := by simp [simple]
    have hj0v : B j0 k ≤ (psiM B *ᵥ simple k) j0 := by
      rw [psi_rec]
      have h1 : B j0 k * simple k k ≤ ∑ j ∈ Finset.univ.filter (j0 < ·), B j0 j * simple k j :=
        Finset.single_le_sum (f := fun j => B j0 j * simple k j)
          (fun j hj => mul_nonneg (hup j0 j (Finset.mem_filter.1 hj).2)
            (by simp only [simple, Pi.single_apply]; split_ifs <;> norm_num))
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0k⟩)
      have h2 : 0 ≤ ∑ j ∈ Finset.univ.filter (· < j0), B j j0 * (psiM B *ᵥ simple k) j :=
        Finset.sum_nonneg fun j hj => mul_nonneg (hup j j0 (Finset.mem_filter.1 hj).2)
          (ih j ((Finset.mem_filter.1 hj).2.trans hj0k))
      have h3 : simple k j0 = 0 := by simp [simple, ne_of_lt hj0k]
      rw [hkk, mul_one] at h1
      rw [h3]; linarith
    have h4 : B j0 k * (psiM B *ᵥ simple k) j0 ≤
        ∑ j ∈ Finset.univ.filter (· < k), B j k * (psiM B *ᵥ simple k) j :=
      Finset.single_le_sum (f := fun j => B j k * (psiM B *ᵥ simple k) j) hy
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0k⟩)
    have h5 : 1 ≤ B j0 k * (psiM B *ᵥ simple k) j0 := by nlinarith
    rw [hkk]
    linarith
  · have : simple x k = 0 := by simp [simple, Pi.single_apply, hkx]
    rw [this, neg_zero, zero_add]
    exact add_nonneg (Finset.sum_nonneg hy) hout

end Basic

namespace Grip

variable (G : Grip B)

/-- `v` lies on the grip. -/
def IsG (v : Fin n) : Prop := ∃ r, r ≤ G.t ∧ G.g r = v

/-- `w_i = Σ_{s = i}^{t} e_{g s}`. -/
noncomputable def w (i : ℕ) : Vec n := by
  classical
  exact fun u => if ∃ s, i ≤ s ∧ s ≤ G.t ∧ G.g s = u then 1 else 0

/-- The cone `K`. -/
def InK (c : Vec n) : Prop :=
  (∀ u, ¬ G.IsG u → 0 ≤ c u) ∧ 0 ≤ c (G.g 0) ∧ ∀ r, r < G.t → c (G.g r) ≤ c (G.g (r + 1))

/-- `c ≼ d`. -/
def Prec (c d : Vec n) : Prop := G.InK (d - c)

lemma isG_g {r : ℕ} (hr : r ≤ G.t) : G.IsG (G.g r) := ⟨r, hr, rfl⟩

lemma w_g (i : ℕ) {s : ℕ} (hs : s ≤ G.t) : G.w i (G.g s) = if i ≤ s then 1 else 0 := by
  classical
  simp only [w]
  by_cases his : i ≤ s
  · rw [if_pos ⟨s, his, hs, rfl⟩, if_pos his]
  · rw [if_neg, if_neg his]
    rintro ⟨s', h1, h2, h3⟩
    have := G.inj s' s h2 hs h3
    omega

lemma w_off (i : ℕ) {u : Fin n} (hu : ¬ G.IsG u) : G.w i u = 0 := by
  classical
  simp only [w]
  rw [if_neg]
  rintro ⟨s, -, hs, rfl⟩
  exact hu ⟨s, hs, rfl⟩

lemma w_nonneg (i : ℕ) (u : Fin n) : 0 ≤ G.w i u := by
  classical
  simp only [w]; split_ifs <;> norm_num

lemma InK.grip_nonneg {c : Vec n} (h : G.InK c) {r : ℕ} (hr : r ≤ G.t) : 0 ≤ c (G.g r) := by
  induction r with
  | zero => exact h.2.1
  | succ r ih => exact (ih (by omega)).trans (h.2.2 r (by omega))

lemma InK.nonneg {c : Vec n} (h : G.InK c) (u : Fin n) : 0 ≤ c u := by
  by_cases hu : G.IsG u
  · obtain ⟨r, hr, rfl⟩ := hu; exact h.grip_nonneg G hr
  · exact h.1 u hu

lemma inK_add {c d : Vec n} (hc : G.InK c) (hd : G.InK d) : G.InK (c + d) :=
  ⟨fun u hu => by simp only [Pi.add_apply]; linarith [hc.1 u hu, hd.1 u hu],
   by simp only [Pi.add_apply]; linarith [hc.2.1, hd.2.1],
   fun r hr => by simp only [Pi.add_apply]; linarith [hc.2.2 r hr, hd.2.2 r hr]⟩

lemma inK_smul {c : Vec n} (hc : G.InK c) {a : ℤ} (ha : 0 ≤ a) : G.InK (a • c) :=
  ⟨fun u hu => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg ha (hc.1 u hu),
   by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg ha hc.2.1,
   fun r hr => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hc.2.2 r hr) ha⟩

lemma inK_zero : G.InK 0 := ⟨fun _ _ => le_rfl, le_rfl, fun _ _ => le_rfl⟩

lemma prec_trans {a b c : Vec n} (h1 : G.Prec a b) (h2 : G.Prec b c) : G.Prec a c := by
  have := G.inK_add h1 h2
  simp only [Prec] at *
  convert this using 1; abel

lemma prec_refl (a : Vec n) : G.Prec a a := by simp only [Prec, sub_self]; exact G.inK_zero

section Struct

variable (hskew : IsSkew B) (hup : UpperLabelled B)
include hskew hup

lemma g_lt {r s : ℕ} (hrs : r < s) (hs : s ≤ G.t) : G.g r < G.g s := by
  induction s, hrs using Nat.le_induction with
  | base => exact lt_of_pos hskew hup (G.arrow r (by omega))
  | succ s hrs ih => exact (ih (by omega)).trans (lt_of_pos hskew hup (G.arrow s (by omega)))

lemma reach_g {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ G.t) : Reach B (G.g r) (G.g s) := by
  induction s, hrs using Nat.le_induction with
  | base => exact Relation.ReflTransGen.refl
  | succ s _ ih => exact (ih (by omega)).tail (G.arrow s (by omega))

lemma g_lt_iff {r s : ℕ} (hr : r ≤ G.t) (hs : s ≤ G.t) : G.g r < G.g s ↔ r < s := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with h1 | h1
    · exact absurd h (not_lt.2 (G.g_lt hskew hup h1 hr).le)
    · subst h1; exact lt_irrefl _ h
  · intro h; exact G.g_lt hskew hup h hs

/-- Grip vertices strictly inside have only the next grip vertex as out-neighbour on the grip. -/
lemma out_inner {r s : ℕ} (hr0 : 0 < r) (hrt : r < G.t) (hs : s ≤ G.t)
    (h : 0 < B (G.g r) (G.g s)) : s = r + 1 := by
  have hrs : r < s := (G.g_lt_iff hskew hup (by omega) hs).1 (lt_of_pos hskew hup h)
  by_contra hne
  exact G.inner_out r hr0 hrt (G.g s) h (fun e => hne (G.inj s (r + 1) hs (by omega) e))
    (G.reach_g hskew hup hs le_rfl)

lemma out_zero {s : ℕ} (hs : s ≤ G.t) (h : 0 < B (G.g 0) (G.g s)) : s = 1 ∨ s = G.t := by
  have h0s : 0 < s := (G.g_lt_iff hskew hup (Nat.zero_le _) hs).1 (lt_of_pos hskew hup h)
  by_contra hc
  push Not at hc
  have := G.inner_in s h0s (by omega) (G.g 0) h
  have := G.inj 0 (s - 1) (by omega) (by omega) this
  omega

lemma in_t_grip {s : ℕ} (hs : s ≤ G.t) (h : 0 < B (G.g s) (G.g G.t)) : s = G.t - 1 ∨ s = 0 := by
  have hst : s < G.t := (G.g_lt_iff hskew hup hs le_rfl).1 (lt_of_pos hskew hup h)
  by_contra hc
  push Not at hc
  have := G.out_inner hskew hup (by omega) hst le_rfl h
  omega

lemma not_out_t {s : ℕ} (hs : s ≤ G.t) : ¬ 0 < B (G.g G.t) (G.g s) := fun h =>
  absurd ((G.g_lt_iff hskew hup le_rfl hs).1 (lt_of_pos hskew hup h)) (by omega)

end Struct

end Grip

section Cone

variable (hskew : IsSkew B) (hup : UpperLabelled B)
include hskew hup

lemma pair_le_sum_in {k j1 j2 : Fin n} (h1 : j1 < k) (h2 : j2 < k) (hne : j1 ≠ j2) {y : Vec n}
    (hy : ∀ u, u < k → 0 ≤ y u) :
    B j1 k * y j1 + B j2 k * y j2 ≤ ∑ j ∈ Finset.univ.filter (· < k), B j k * y j := by
  rw [← Finset.sum_pair (f := fun j => B j k * y j) hne]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (by intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [h1, h2])
    (fun j hj _ => mul_nonneg (hup j k (Finset.mem_filter.1 hj).2) (hy j (Finset.mem_filter.1 hj).2))

lemma pair_le_sum_out {k j1 j2 : Fin n} (h1 : k < j1) (h2 : k < j2) (hne : j1 ≠ j2) {c : Vec n}
    (hc : ∀ u, 0 ≤ c u) :
    B k j1 * c j1 + B k j2 * c j2 ≤ ∑ j ∈ Finset.univ.filter (k < ·), B k j * c j := by
  rw [← Finset.sum_pair (f := fun j => B k j * c j) hne]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (by intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [h1, h2])
    (fun j hj _ => mul_nonneg (hup k j (Finset.mem_filter.1 hj).2) (hc j))

lemma sum_in_nonneg_lt (k : Fin n) {y : Vec n} (hy : ∀ u, u < k → 0 ≤ y u) :
    0 ≤ ∑ j ∈ Finset.univ.filter (· < k), B j k * y j :=
  Finset.sum_nonneg fun j hj =>
    mul_nonneg (hup j k (Finset.mem_filter.1 hj).2) (hy j (Finset.mem_filter.1 hj).2)

lemma single_le_sum_in_lt {k j0 : Fin n} (hj0 : j0 < k) {y : Vec n} (hy : ∀ u, u < k → 0 ≤ y u) :
    B j0 k * y j0 ≤ ∑ j ∈ Finset.univ.filter (· < k), B j k * y j :=
  Finset.single_le_sum (f := fun j => B j k * y j)
    (fun j hj => mul_nonneg (hup j k (Finset.mem_filter.1 hj).2) (hy j (Finset.mem_filter.1 hj).2))
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0⟩)

namespace Grip

variable (G : Grip B)

omit hskew hup in
lemma ne_g0_of_not_isG {x : Fin n} (hx : ¬ G.IsG x) : x ≠ G.g 0 :=
  fun h => hx (h ▸ G.isG_g (Nat.zero_le _))

/-- **Lemma 2**: `Ψ e_x ∈ K` off the grip. -/
theorem inK_psi_simple {x : Fin n} (hx : ¬ G.IsG x) : G.InK (psiM B *ᵥ simple x) := by
  have hnn := psi_simple_nonneg hskew hup (G.src x (G.ne_g0_of_not_isG hx))
  refine ⟨fun u _ => hnn u, hnn _, fun r hr => ?_⟩
  rw [psi_rec B (simple x) (G.g (r + 1))]
  have hsx : simple x (G.g (r + 1)) = 0 := by
    simp only [simple, Pi.single_apply]
    rw [if_neg]; intro h; exact hx (h ▸ G.isG_g (by omega))
  have h1 := single_le_sum_in hskew hup (G.g_lt hskew hup (Nat.lt_succ_self r) (by omega)) hnn
  have h2 := sum_out_nonneg hskew hup (G.g (r + 1)) (c := simple x)
    (fun u => by simp only [simple, Pi.single_apply]; split_ifs <;> norm_num)
  have h3 := G.arrow r hr
  have h4 := hnn (G.g r)
  rw [hsx]; nlinarith

/-- The extra in-neighbour of `g t` in alternative (3c) is off the grip. -/
lemma extra_not_isG {x1 x : Fin n} (hx1 : 0 < B (G.g 0) x1) (hreach : Reach B x1 x)
    (hx : 0 < B x (G.g G.t)) (hxne : x ≠ G.g (G.t - 1)) : ¬ G.IsG x := by
  rintro ⟨s, hs, rfl⟩
  rcases G.in_t_grip hskew hup hs hx with h | h
  · exact hxne (by rw [h])
  · subst h
    exact absurd (reach_le hskew hup hreach) (not_le.2 (lt_of_pos hskew hup hx1))

omit hskew hup in
/-- Monotone chains along the grip. -/
lemma chain {c : Vec n} {r1 : ℕ}
    (hm : ∀ r, 1 ≤ r → r ≤ r1 → c (G.g (r - 1)) ≤ c (G.g r)) {r0 : ℕ} (h01 : r0 ≤ r1) :
    c (G.g r0) ≤ c (G.g r1) := by
  induction r1, h01 using Nat.le_induction with
  | base => exact le_rfl
  | succ r1 h ih =>
    exact (ih fun r h1 h2 => hm r h1 (by omega)).trans (by simpa using hm (r1 + 1) (by omega) le_rfl)

/-- **Lemma 3** (first part): `Ψ b(g i) ∈ K`. -/
theorem inK_psi_w {i : ℕ} (hi : i ≤ G.t) : G.InK (psiM B *ᵥ G.w i) := by
  set c := psiM B *ᵥ G.w i with hc
  have hrec : ∀ k, c k = -G.w i k + ∑ j ∈ Finset.univ.filter (· < k), B j k * c j +
      ∑ j ∈ Finset.univ.filter (k < ·), B k j * G.w i j := fun k => psi_rec B (G.w i) k
  have hw0 := G.w_nonneg i
  have key : ∀ k : Fin n, 0 ≤ c k ∧
      ∀ r, 1 ≤ r → r ≤ G.t → G.g r = k → c (G.g (r - 1)) ≤ c k := by
    intro k
    refine WellFoundedLT.induction (motive := fun k => 0 ≤ c k ∧
      ∀ r, 1 ≤ r → r ≤ G.t → G.g r = k → c (G.g (r - 1)) ≤ c k) k (fun k ih => ?_)
    simp only at ih ⊢
    have hlt : ∀ u, u < k → 0 ≤ c u := fun u hu => (ih u hu).1
    have hin0 := sum_in_nonneg_lt hskew hup k hlt
    have hout0 := sum_out_nonneg hskew hup k hw0
    by_cases hkG : G.IsG k
    · obtain ⟨r, hr, rfl⟩ := hkG
      have hw : ∀ s, s ≤ G.t → G.w i (G.g s) = if i ≤ s then 1 else 0 := fun s hs => G.w_g i hs
      have harr : ∀ s, s < G.t → 1 ≤ B (G.g s) (G.g (s + 1)) := fun s hs => G.arrow s hs
      have hglt : ∀ a b, a < b → b ≤ G.t → G.g a < G.g b := fun a b h hb => G.g_lt hskew hup h hb
      -- the value at `g 0`
      have hc0 : -G.w i (G.g 0) + B (G.g 0) (G.g 1) * G.w i (G.g 1) ≤ c (G.g 0) := by
        have hin : 0 ≤ ∑ j ∈ Finset.univ.filter (· < G.g 0), B j (G.g 0) * c j :=
          Finset.sum_nonneg fun j hj => by
            have : B j (G.g 0) = 0 := by
              rcases (hup j _ (Finset.mem_filter.1 hj).2).lt_or_eq with h | h
              · exact absurd h (G.no_in j)
              · exact h.symm
            rw [this, zero_mul]
        have hout := single_le_sum_out hskew hup (hglt 0 1 (by omega) G.ht) hw0
        rw [hrec (G.g 0)]; linarith
      have hmono : 1 ≤ r → c (G.g (r - 1)) ≤ c (G.g r) := by
        intro hr1
        have hprev : 0 ≤ c (G.g (r - 1)) := hlt _ (hglt (r - 1) r (by omega) hr)
        rcases lt_or_eq_of_le hr with hrt | hrt
        · -- interior vertex
          have hin := sum_in_single hskew hup (hglt (r - 1) r (by omega) hr)
            (fun j hj => G.inner_in r (by omega) hrt j hj) c
          have hout := single_le_sum_out hskew hup (hglt r (r + 1) (by omega) (by omega)) hw0
          have hB1 := harr (r - 1) (by omega)
          rw [show r - 1 + 1 = r by omega] at hB1
          have hB2 := harr r hrt
          rw [hrec (G.g r), hin, hw r hr]
          rw [hw (r + 1) (by omega)] at hout
          by_cases hir : i ≤ r
          · rw [if_pos hir]; rw [if_pos (by omega)] at hout; nlinarith
          · rw [if_neg hir]
            have : 0 ≤ B (G.g r) (G.g (r + 1)) * (if i ≤ r + 1 then 1 else 0) := by
              split_ifs <;> nlinarith
            nlinarith
        · -- the end `g t`
          subst hrt
          have hwt : G.w i (G.g G.t) = 1 := by rw [hw _ le_rfl, if_pos hi]
          have hout := sum_out_nonneg hskew hup (G.g G.t) hw0
          have hBt := harr (G.t - 1) (by omega)
          rw [show G.t - 1 + 1 = G.t by omega] at hBt
          have hmon : ∀ s, 1 ≤ s → s ≤ G.t - 1 → c (G.g (s - 1)) ≤ c (G.g s) := fun s h1 h2 =>
            (ih (G.g s) (hglt s G.t (by omega) le_rfl)).2 s h1 (by omega) rfl
          rcases G.extra with ⟨h01, ht1⟩ | ⟨ht2, h0t⟩ | ⟨x1, x, hx1, hx1ne, hreach, hx, hxne⟩
          · -- (3a): `c (g (t-1)) ≥ 1`
            have hseed : ∃ r0, r0 ≤ G.t - 1 ∧ 1 ≤ c (G.g r0) := by
              by_cases h0 : i = 0
              · refine ⟨0, Nat.zero_le _, ?_⟩
                have := hc0
                rw [hw 0 (Nat.zero_le _), hw 1 G.ht, if_pos (by omega), if_pos (by omega)] at this
                linarith
              · by_cases h1 : i = 1
                · refine ⟨0, Nat.zero_le _, ?_⟩
                  have := hc0
                  rw [hw 0 (Nat.zero_le _), hw 1 G.ht, if_neg (by omega), if_pos (by omega)] at this
                  linarith
                · refine ⟨i - 1, by omega, ?_⟩
                  have hin := sum_in_single hskew hup (hglt (i - 1 - 1) (i - 1) (by omega) (by omega))
                    (fun j hj => G.inner_in (i - 1) (by omega) (by omega) j hj) c
                  have hout' := single_le_sum_out hskew hup
                    (hglt (i - 1) (i - 1 + 1) (by omega) (by omega)) hw0
                  have hpp : 0 ≤ c (G.g (i - 1 - 1)) := hlt _ (hglt _ G.t (by omega) le_rfl)
                  have hB0 := harr (i - 1 - 1) (by omega)
                  have hB1 := harr (i - 1) (by omega)
                  rw [hrec (G.g (i - 1)), hin, hw (i - 1) (by omega), if_neg (show ¬ i ≤ i - 1 by omega)]
                  rw [hw (i - 1 + 1) (by omega), if_pos (show i ≤ i - 1 + 1 by omega)] at hout'
                  have := mul_nonneg (show (0 : ℤ) ≤ B (G.g (i - 1 - 1)) (G.g (i - 1)) by
                    have := harr (i - 1 - 1) (by omega)
                    rw [show i - 1 - 1 + 1 = i - 1 by omega] at this; linarith) hpp
                  linarith
            obtain ⟨r0, hr0, hc1⟩ := hseed
            have hct1 : 1 ≤ c (G.g (G.t - 1)) := hc1.trans (G.chain hmon hr0)
            have hin := single_le_sum_in_lt hskew hup (hglt (G.t - 1) G.t (by omega) le_rfl) hlt
            rw [hrec (G.g G.t), hwt]; nlinarith
          · -- (3b): the arrow `g 0 → g t`
            have hne : G.g (G.t - 1) ≠ G.g 0 := fun e => by
              have := G.inj _ _ (by omega) (Nat.zero_le _) e; omega
            have hin := pair_le_sum_in hskew hup (hglt (G.t - 1) G.t (by omega) le_rfl)
              (hglt 0 G.t (by omega) le_rfl) hne hlt
            have hc0' : 1 ≤ c (G.g 0) := by
              have hne' : G.g 1 ≠ G.g G.t := fun e => by
                have := G.inj _ _ G.ht le_rfl e; omega
              have hout' := pair_le_sum_out hskew hup (hglt 0 1 (by omega) G.ht)
                (hglt 0 G.t (by omega) le_rfl) hne' hw0
              rw [hw 1 G.ht, hwt] at hout'
              have hin0 : 0 ≤ ∑ j ∈ Finset.univ.filter (· < G.g 0), B j (G.g 0) * c j :=
                Finset.sum_nonneg fun j hj => by
                  have : B j (G.g 0) = 0 := by
                    rcases (hup j _ (Finset.mem_filter.1 hj).2).lt_or_eq with h | h
                    · exact absurd h (G.no_in j)
                    · exact h.symm
                  rw [this, zero_mul]
              have hB01 := harr 0 (by omega)
              rw [hrec (G.g 0), hw 0 (Nat.zero_le _)]
              by_cases h0 : i = 0
              · subst h0; simp only [Nat.zero_le, if_true] at hout' ⊢; nlinarith
              · rw [if_neg (by omega)]
                have : 0 ≤ B (G.g 0) (G.g 1) * (if i ≤ 1 then 1 else 0) := by split_ifs <;> nlinarith
                nlinarith
            rw [hrec (G.g G.t), hwt]; nlinarith
          · -- (3c): an extra in-neighbour off the grip
            have hxG := G.extra_not_isG hskew hup hx1 hreach hx hxne
            have hxlt := lt_of_pos hskew hup hx
            have hne : G.g (G.t - 1) ≠ x := fun e => hxG (e ▸ G.isG_g (by omega))
            have hin := pair_le_sum_in hskew hup (hglt (G.t - 1) G.t (by omega) le_rfl) hxlt hne hlt
            have hcx : 1 ≤ c x := by
              have hout' := single_le_sum_out hskew hup hxlt hw0
              rw [hwt] at hout'
              have hinx := sum_in_nonneg_lt hskew hup x (fun u hu => hlt u (hu.trans hxlt))
              rw [hrec x, G.w_off i hxG]; nlinarith
            rw [hrec (G.g G.t), hwt]; nlinarith
      have hnn0 : 0 ≤ c (G.g r) := by
        rcases Nat.eq_zero_or_pos r with h | h
        · subst h
          have h1 := hc0
          have hB := harr 0 G.ht
          rw [hw 0 (Nat.zero_le _), hw 1 G.ht] at h1
          by_cases h0 : i = 0
          · rw [if_pos (show i ≤ 0 by omega), if_pos (show i ≤ 1 by omega)] at h1; linarith
          · rw [if_neg (show ¬ i ≤ 0 by omega)] at h1
            have : 0 ≤ B (G.g 0) (G.g 1) * (if i ≤ 1 then 1 else 0) := by
              split_ifs <;> nlinarith
            linarith
        · exact (hlt _ (hglt (r - 1) r (by omega) hr)).trans (hmono h)
      refine ⟨hnn0, fun r' h1 h2 h3 => ?_⟩
      have := G.inj r' r h2 hr h3
      subst this
      exact hmono h1
    · have h0 : G.w i k = 0 := G.w_off i hkG
      refine ⟨by rw [hrec, h0]; linarith, fun r _ hr hk => absurd (hk ▸ G.isG_g hr) hkG⟩
  refine ⟨fun u _ => (key u).1, (key _).1, fun r hr => ?_⟩
  simpa using (key (G.g (r + 1))).2 (r + 1) (by omega) (by omega) rfl

end Grip

end Cone

namespace Grip

variable (G : Grip B)

lemma inK_sum {ι : Type*} (s : Finset ι) (f : ι → Vec n) (h : ∀ i ∈ s, G.InK (f i)) :
    G.InK (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.inK_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact G.inK_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The `b`-coordinate of a grip vertex. -/
def lamG (c : Vec n) (r : ℕ) : ℤ := if r = 0 then c (G.g 0) else c (G.g r) - c (G.g (r - 1))

lemma sum_lamG (c : Vec n) (s : ℕ) : ∑ r ∈ Finset.range (s + 1), G.lamG c r = c (G.g s) := by
  induction s with
  | zero => simp [lamG]
  | succ s ih => rw [Finset.sum_range_succ, ih]; simp [lamG]

open Classical in
/-- **Coordinates in the basis `b`.** -/
lemma decomp (c : Vec n) :
    c = (∑ u ∈ Finset.univ.filter (fun u => ¬ G.IsG u), c u • simple u) +
      ∑ r ∈ Finset.range (G.t + 1), G.lamG c r • G.w r := by
  funext u
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hu : G.IsG u
  · obtain ⟨s, hs, rfl⟩ := hu
    have h1 : ∑ v ∈ Finset.univ.filter (fun u => ¬ G.IsG u), c v * simple v (G.g s) = 0 := by
      refine Finset.sum_eq_zero fun v hv => ?_
      simp only [Finset.mem_filter] at hv
      have : simple v (G.g s) = 0 := by
        simp only [simple, Pi.single_apply]
        rw [if_neg]; intro h; exact hv.2 (h ▸ G.isG_g hs)
      rw [this, mul_zero]
    have h2 : ∑ r ∈ Finset.range (G.t + 1), G.lamG c r * G.w r (G.g s) = c (G.g s) := by
      simp only [G.w_g _ hs, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, ← G.sum_lamG c s]
      congr 1
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [h1, h2, zero_add]
  · have h1 : ∑ v ∈ Finset.univ.filter (fun u => ¬ G.IsG u), c v * simple v u = c u := by
      rw [Finset.sum_eq_single u]
      · simp [simple]
      · intro v _ hvu; simp [simple, Pi.single_apply, Ne.symm hvu]
      · intro h; simp [hu] at h
    have h2 : ∑ r ∈ Finset.range (G.t + 1), G.lamG c r * G.w r u = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [G.w_off r hu, mul_zero]
    rw [h1, h2, add_zero]

section Prop2

variable (hskew : IsSkew B) (hup : UpperLabelled B)
include hskew hup

open Classical in
/-- **Proposition 2**: `Ψ K ⊆ K`. -/
theorem psi_inK {c : Vec n} (hc : G.InK c) : G.InK (psiM B *ᵥ c) := by
  rw [G.decomp c, mulVec_add, mulVec_sum, mulVec_sum]
  refine G.inK_add (G.inK_sum _ _ fun u hu => ?_) (G.inK_sum _ _ fun r hr => ?_)
  · simp only [Finset.mem_filter] at hu
    rw [mulVec_smul]
    exact G.inK_smul (G.inK_psi_simple hskew hup hu.2) (hc.1 u hu.2)
  · rw [mulVec_smul]
    have hr' : r ≤ G.t := by simp only [Finset.mem_range] at hr; omega
    refine G.inK_smul (G.inK_psi_w hskew hup hr') ?_
    simp only [lamG]
    split_ifs with h0
    · exact hc.2.1
    · have := hc.2.2 (r - 1) (by omega)
      rw [show r - 1 + 1 = r by omega] at this; linarith

lemma psi_prec {c d : Vec n} (h : G.Prec c d) : G.Prec (psiM B *ᵥ c) (psiM B *ᵥ d) := by
  have := G.psi_inK hskew hup h
  simp only [Prec, mulVec_sub] at this ⊢; exact this

lemma psi_pow_prec {c d : Vec n} (h : G.Prec c d) (k : ℕ) :
    G.Prec (psiM B ^ k *ᵥ c) (psiM B ^ k *ᵥ d) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ← mulVec_mulVec]; exact G.psi_prec hskew hup ih

end Prop2

end Grip

/-! ### Coordinates in the basis `b` -/

namespace Grip

variable (G : Grip B)

open Classical in
/-- The position of a grip vertex. -/
noncomputable def gidx (v : Fin n) : ℕ :=
  if h : ∃ r, r ≤ G.t ∧ G.g r = v then Nat.find h else 0

lemma gidx_spec {v : Fin n} (hv : G.IsG v) : G.gidx v ≤ G.t ∧ G.g (G.gidx v) = v := by
  have hv' : ∃ r, r ≤ G.t ∧ G.g r = v := hv
  rw [gidx, dif_pos hv']
  exact Nat.find_spec hv'

lemma gidx_g {r : ℕ} (hr : r ≤ G.t) : G.gidx (G.g r) = r :=
  G.inj _ _ (G.gidx_spec (G.isG_g hr)).1 hr (G.gidx_spec (G.isG_g hr)).2

lemma g_eq_iff {r s : ℕ} (hr : r ≤ G.t) (hs : s ≤ G.t) : G.g r = G.g s ↔ r = s :=
  ⟨G.inj r s hr hs, fun h => h ▸ rfl⟩

open Classical in
/-- The coordinates `λ` in the basis `b`. -/
noncomputable def lamV (c : Vec n) (v : Fin n) : ℤ :=
  if G.IsG v then G.lamG c (G.gidx v) else c v

lemma lamV_g (c : Vec n) {r : ℕ} (hr : r ≤ G.t) : G.lamV c (G.g r) = G.lamG c r := by
  rw [lamV, if_pos (G.isG_g hr), G.gidx_g hr]

lemma lamV_off (c : Vec n) {u : Fin n} (hu : ¬ G.IsG u) : G.lamV c u = c u := by
  rw [lamV, if_neg hu]

lemma lamV_add (c d : Vec n) (v : Fin n) : G.lamV (c + d) v = G.lamV c v + G.lamV d v := by
  by_cases hv : G.IsG v
  · obtain ⟨r, hr, rfl⟩ := hv
    simp only [G.lamV_g _ hr, lamG, Pi.add_apply]; split_ifs <;> ring
  · simp only [G.lamV_off _ hv, Pi.add_apply]

lemma lamV_sub (c d : Vec n) (v : Fin n) : G.lamV (c - d) v = G.lamV c v - G.lamV d v := by
  by_cases hv : G.IsG v
  · obtain ⟨r, hr, rfl⟩ := hv
    simp only [G.lamV_g _ hr, lamG, Pi.sub_apply]; split_ifs <;> ring
  · simp only [G.lamV_off _ hv, Pi.sub_apply]

lemma lamV_smul (a : ℤ) (c : Vec n) (v : Fin n) : G.lamV (a • c) v = a * G.lamV c v := by
  by_cases hv : G.IsG v
  · obtain ⟨r, hr, rfl⟩ := hv
    simp only [G.lamV_g _ hr, lamG, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  · simp only [G.lamV_off _ hv, Pi.smul_apply, smul_eq_mul]

lemma lamV_zero (v : Fin n) : G.lamV 0 v = 0 := by
  by_cases hv : G.IsG v
  · obtain ⟨r, hr, rfl⟩ := hv
    simp only [G.lamV_g _ hr, lamG, Pi.zero_apply]; split_ifs <;> ring
  · simp only [G.lamV_off _ hv, Pi.zero_apply]

lemma lamV_sum {ι : Type*} (s : Finset ι) (f : ι → Vec n) (v : Fin n) :
    G.lamV (∑ i ∈ s, f i) v = ∑ i ∈ s, G.lamV (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [G.lamV_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, G.lamV_add, ih]

lemma lamV_eq_sum (c : Vec n) (v : Fin n) : G.lamV c v = ∑ i, c i * G.lamV (simple i) v := by
  have hc : c = ∑ i, c i • simple i := by
    funext k; simp [simple, Pi.single_apply, Finset.sum_apply]
  conv_lhs => rw [hc]
  rw [G.lamV_sum]
  exact Finset.sum_congr rfl fun i _ => G.lamV_smul _ _ _

lemma inK_iff_lamV (c : Vec n) : G.InK c ↔ ∀ v, 0 ≤ G.lamV c v := by
  constructor
  · intro h v
    by_cases hv : G.IsG v
    · obtain ⟨r, hr, rfl⟩ := hv
      rw [G.lamV_g c hr, lamG]
      split_ifs with h0
      · subst h0; exact h.2.1
      · have := h.2.2 (r - 1) (by omega)
        rw [show r - 1 + 1 = r by omega] at this; linarith
    · rw [G.lamV_off c hv]; exact h.1 v hv
  · intro h
    refine ⟨fun u hu => ?_, ?_, fun r hr => ?_⟩
    · have := h u; rwa [G.lamV_off c hu] at this
    · have := h (G.g 0); rwa [G.lamV_g c (Nat.zero_le _), lamG, if_pos rfl] at this
    · have := h (G.g (r + 1))
      rw [G.lamV_g c (by omega), lamG, if_neg (by omega), Nat.add_sub_cancel] at this
      linarith

lemma prec_iff_lamV (c d : Vec n) : G.Prec c d ↔ ∀ v, G.lamV c v ≤ G.lamV d v := by
  rw [Prec, inK_iff_lamV]
  simp only [G.lamV_sub, sub_nonneg]

lemma lamV_w {i : ℕ} (hi : i ≤ G.t) (v : Fin n) :
    G.lamV (G.w i) v = if v = G.g i then 1 else 0 := by
  by_cases hv : G.IsG v
  · obtain ⟨r, hr, rfl⟩ := hv
    rw [G.lamV_g _ hr, lamG, if_congr (G.g_eq_iff hr hi) rfl rfl, G.w_g i hr]
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · rw [if_pos rfl, G.w_g i (Nat.zero_le _)]
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp [hi0, show ¬ (0 = i) from fun h => hi0 h.symm]
    · rw [if_neg (by omega), G.w_g i (show r - 1 ≤ G.t by omega)]
      by_cases hir : r = i
      · rw [if_pos (by omega), if_neg (by omega), if_pos hir]; ring
      · by_cases hir' : i ≤ r - 1
        · rw [if_pos (by omega), if_pos hir', if_neg hir]; ring
        · rw [if_neg (by omega), if_neg hir', if_neg hir]; ring
  · rw [G.lamV_off _ hv, G.w_off i hv, if_neg]
    rintro rfl; exact hv (G.isG_g hi)

lemma lamV_w_g {i r : ℕ} (hi : i ≤ G.t) (hr : r ≤ G.t) :
    G.lamV (G.w i) (G.g r) = if r = i then 1 else 0 := by
  rw [G.lamV_w hi, if_congr (G.g_eq_iff hr hi) rfl rfl]

lemma lamV_simple {u : Fin n} (hu : ¬ G.IsG u) (v : Fin n) :
    G.lamV (simple u) v = if v = u then 1 else 0 := by
  have h0 : ∀ s, s ≤ G.t → simple u (G.g s) = 0 := fun s hs => by
    simp only [simple, Pi.single_apply]; rw [if_neg]; rintro rfl; exact hu (G.isG_g hs)
  by_cases hv : G.IsG v
  · obtain ⟨r, hr, rfl⟩ := hv
    rw [G.lamV_g _ hr, lamG, if_neg (fun (h : G.g r = u) => hu (h ▸ G.isG_g hr))]
    split_ifs
    · exact h0 0 (Nat.zero_le _)
    · rw [h0 r hr, h0 (r - 1) (by omega)]; ring
  · rw [G.lamV_off _ hv]; simp [simple, Pi.single_apply]

lemma lamV_one_g {r : ℕ} (hr : r ≤ G.t) : G.lamV 1 (G.g r) = if r = 0 then 1 else 0 := by
  rw [G.lamV_g _ hr, lamG]; split_ifs <;> simp

lemma lamV_one_off {u : Fin n} (hu : ¬ G.IsG u) : G.lamV 1 u = 1 := by
  rw [G.lamV_off _ hu]; rfl

open Classical in
/-- The basis vectors `b(v)`. -/
noncomputable def bV (v : Fin n) : Vec n := if G.IsG v then G.w (G.gidx v) else simple v

lemma bV_g {r : ℕ} (hr : r ≤ G.t) : G.bV (G.g r) = G.w r := by
  rw [bV, if_pos (G.isG_g hr), G.gidx_g hr]

lemma bV_off {u : Fin n} (hu : ¬ G.IsG u) : G.bV u = simple u := by rw [bV, if_neg hu]

lemma lamV_bV (u v : Fin n) : G.lamV (G.bV u) v = if v = u then 1 else 0 := by
  by_cases hu : G.IsG u
  · obtain ⟨r, hr, rfl⟩ := hu; rw [G.bV_g hr, G.lamV_w hr]
  · rw [G.bV_off hu, G.lamV_simple hu]

lemma inK_bV (u : Fin n) : G.InK (G.bV u) := by
  rw [inK_iff_lamV]; intro v; rw [lamV_bV]; split_ifs <;> norm_num

lemma bV_nonneg (u v : Fin n) : 0 ≤ G.bV u v := InK.nonneg G (G.inK_bV u) v

lemma bV_self (u : Fin n) : G.bV u u = 1 := by
  by_cases hu : G.IsG u
  · obtain ⟨r, hr, rfl⟩ := hu; rw [G.bV_g hr, G.w_g r hr, if_pos le_rfl]
  · rw [G.bV_off hu]; simp [simple]

lemma inK_w (i : ℕ) : G.InK (G.w i) :=
  ⟨fun u _ => G.w_nonneg i u, G.w_nonneg i _, fun r hr => by
    rw [G.w_g i (by omega), G.w_g i (by omega)]; split_ifs <;> omega⟩

lemma inK_one : G.InK 1 := ⟨fun _ _ => by simp, by simp, fun _ _ => le_rfl⟩

lemma InK.ge_g0 {c : Vec n} (h : G.InK c) {r : ℕ} (hr : r ≤ G.t) : c (G.g 0) ≤ c (G.g r) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact (ih (by omega)).trans (h.2.2 r (by omega))

lemma prec_add {a b c d : Vec n} (h1 : G.Prec a b) (h2 : G.Prec c d) : G.Prec (a + c) (b + d) := by
  have := G.inK_add h1 h2
  simp only [Prec] at *
  convert this using 1; abel

lemma prec_sum {ι : Type*} (s : Finset ι) {f1 f2 : ι → Vec n}
    (h : ∀ i ∈ s, G.Prec (f1 i) (f2 i)) : G.Prec (∑ i ∈ s, f1 i) (∑ i ∈ s, f2 i) := by
  simp only [Prec, ← Finset.sum_sub_distrib]
  exact G.inK_sum s _ h

/-! #### The matrix of `Ψ` in the basis `b` -/

/-- The matrix with columns `b(v)`. -/
noncomputable def Pm : Mat n := Matrix.of fun i u => G.bV u i

/-- Its inverse: the coordinates `λ`. -/
noncomputable def Lm : Mat n := Matrix.of fun v i => G.lamV (simple i) v

lemma Lm_mul_Pm : G.Lm * G.Pm = 1 := by
  ext v u
  rw [mul_apply]
  simp only [Lm, Pm, of_apply]
  rw [show ∑ i, G.lamV (simple i) v * G.bV u i = G.lamV (G.bV u) v by
    rw [G.lamV_eq_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _]
  rw [lamV_bV, one_apply]

lemma Pm_mul_Lm : G.Pm * G.Lm = 1 := mul_eq_one_comm.1 G.Lm_mul_Pm

lemma Lm_mul_mul_Pm_apply (X : Mat n) (v u : Fin n) :
    (G.Lm * X * G.Pm) v u = G.lamV (X *ᵥ G.bV u) v := by
  rw [Matrix.mul_assoc, mul_apply, G.lamV_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Lm, Pm, of_apply, mul_apply, mulVec, dotProduct]
  ring

lemma Lm_psi_pow (X : Mat n) (k : ℕ) : (G.Lm * X * G.Pm) ^ k = G.Lm * X ^ k * G.Pm := by
  induction k with
  | zero => simp [G.Lm_mul_Pm]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc G.Lm * X ^ k * G.Pm * (G.Lm * X * G.Pm)
        = G.Lm * X ^ k * (G.Pm * G.Lm) * X * G.Pm := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [G.Pm_mul_Lm, Matrix.mul_one]; simp only [Matrix.mul_assoc]

end Grip

/-! ### Primitivity -/

namespace Grip

variable (G : Grip B)

lemma w0_g {s : ℕ} (hs : s ≤ G.t) : G.w 0 (G.g s) = 1 := by
  rw [G.w_g 0 hs, if_pos (Nat.zero_le _)]

lemma lamV_g0 (c : Vec n) : G.lamV c (G.g 0) = c (G.g 0) := by
  rw [G.lamV_g c (Nat.zero_le _), lamG, if_pos rfl]

lemma lamV_gpos (c : Vec n) {r : ℕ} (h0 : 0 < r) (hr : r ≤ G.t) :
    G.lamV c (G.g r) = c (G.g r) - c (G.g (r - 1)) := by
  rw [G.lamV_g c hr, lamG, if_neg (by omega)]

lemma lamV_w_off {i : ℕ} {u : Fin n} (hu : ¬ G.IsG u) : G.lamV (G.w i) u = 0 := by
  rw [G.lamV_off _ hu, G.w_off i hu]

open Classical in
/-- The indicator of the vertices off the grip on paths `x1 ⇝ g t`. -/
noncomputable def sInd (x1 : Fin n) : Vec n :=
  fun u => if ¬ G.IsG u ∧ Reach B x1 u ∧ Reach B u (G.g G.t) then 1 else 0

lemma sInd_nonneg (x1 u : Fin n) : 0 ≤ G.sInd x1 u := by
  unfold sInd; split_ifs <;> norm_num

lemma sInd_g (x1 : Fin n) {r : ℕ} (hr : r ≤ G.t) : G.sInd x1 (G.g r) = 0 := by
  unfold sInd; rw [if_neg]; rintro ⟨h, -⟩; exact h (G.isG_g hr)

lemma sInd_of {x1 u : Fin n} (hu : ¬ G.IsG u) (h1 : Reach B x1 u) (h2 : Reach B u (G.g G.t)) :
    G.sInd x1 u = 1 := by
  unfold sInd; rw [if_pos ⟨hu, h1, h2⟩]

lemma sInd_cases (x1 u : Fin n) : G.sInd x1 u = 0 ∨
    (G.sInd x1 u = 1 ∧ ¬ G.IsG u ∧ Reach B x1 u ∧ Reach B u (G.g G.t)) := by
  unfold sInd; split_ifs with h
  · exact Or.inr ⟨rfl, h⟩
  · exact Or.inl rfl

lemma inK_sInd (x1 : Fin n) : G.InK (G.sInd x1) :=
  ⟨fun u _ => G.sInd_nonneg x1 u, G.sInd_nonneg x1 _, fun r hr => by
    rw [G.sInd_g x1 (by omega), G.sInd_g x1 (by omega)]⟩

lemma lamV_sInd_g (x1 : Fin n) {r : ℕ} (hr : r ≤ G.t) : G.lamV (G.sInd x1) (G.g r) = 0 := by
  rw [G.lamV_g _ hr, lamG]; split_ifs
  · exact G.sInd_g x1 (Nat.zero_le _)
  · rw [G.sInd_g x1 hr, G.sInd_g x1 (by omega)]; ring

lemma prec_one_of {c : Vec n} (hK : G.InK c) (h0 : 1 ≤ c (G.g 0))
    (hoff : ∀ u, ¬ G.IsG u → 1 ≤ c u) : G.Prec 1 c := by
  rw [prec_iff_lamV]; intro v
  by_cases hv : G.IsG v
  · obtain ⟨r, hr, rfl⟩ := hv
    rw [G.lamV_one_g hr]
    split_ifs with h
    · subst h; rw [G.lamV_g0]; exact h0
    · exact (G.inK_iff_lamV c).1 hK _
  · rw [G.lamV_one_off hv, G.lamV_off _ hv]; exact hoff v hv

section Facts

variable (hskew : IsSkew B) (hup : UpperLabelled B)
include hskew hup

lemma bV_lt {a u : Fin n} (h : a < u) : G.bV u a = 0 := by
  by_cases hu : G.IsG u
  · obtain ⟨r, hr, rfl⟩ := hu
    rw [G.bV_g hr]
    by_cases ha : G.IsG a
    · obtain ⟨s, hs, rfl⟩ := ha
      rw [G.w_g r hs, if_neg]
      intro hrs
      rcases hrs.lt_or_eq with h' | h'
      · exact absurd h (not_lt.2 (G.g_lt hskew hup h' hs).le)
      · subst h'; exact lt_irrefl _ h
    · exact G.w_off r ha
  · rw [G.bV_off hu]; simp [simple, Pi.single_apply, ne_of_lt h]

lemma reach_g0 (v : Fin n) : Reach B (G.g 0) v := by
  refine WellFoundedLT.induction (motive := fun v => Reach B (G.g 0) v) v (fun v ih => ?_)
  rcases eq_or_ne v (G.g 0) with rfl | hv
  · exact Relation.ReflTransGen.refl
  · obtain ⟨j, hj⟩ := G.src v hv
    exact Relation.ReflTransGen.tail (ih j (lt_of_pos hskew hup hj)) hj

/-- `λ_a(Ψ x) ≥ -x_a + Σ_{a → j} b_aj x_j`. -/
lemma lamV_psi_ge {x : Vec n} (hx : ∀ u, 0 ≤ x u) (hc : G.InK (psiM B *ᵥ x)) (a : Fin n) :
    -x a + ∑ j ∈ Finset.univ.filter (a < ·), B a j * x j ≤ G.lamV (psiM B *ᵥ x) a := by
  have hnn := InK.nonneg G hc
  have hin := sum_in_nonneg hskew hup a hnn
  by_cases ha : G.IsG a
  · obtain ⟨r, hr, rfl⟩ := ha
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · rw [G.lamV_g0, psi_rec]; linarith
    · rw [G.lamV_gpos _ h0 hr]
      have hprev := single_le_sum_in hskew hup (G.g_lt hskew hup (show r - 1 < r by omega) hr) hnn
      have hB := G.arrow (r - 1) (by omega)
      rw [show r - 1 + 1 = r by omega] at hB
      have h0' := hnn (G.g (r - 1))
      rw [psi_rec B x (G.g r)]; nlinarith
  · rw [G.lamV_off _ ha, psi_rec]; linarith

lemma psi_ge_in {x : Vec n} (hx : ∀ u, 0 ≤ x u) (hK : G.InK (psiM B *ᵥ x)) {j u : Fin n}
    (hju : 0 < B j u) : -x u + (psiM B *ᵥ x) j ≤ (psiM B *ᵥ x) u := by
  have hnn := InK.nonneg G hK
  have h1 := single_le_sum_in hskew hup (lt_of_pos hskew hup hju) hnn
  have h2 := sum_out_nonneg hskew hup u hx
  have h3 := hnn j
  rw [psi_rec B x u]; nlinarith

lemma psi_ge_in_out {x : Vec n} (hx : ∀ u, 0 ≤ x u) (hK : G.InK (psiM B *ᵥ x)) {j u i : Fin n}
    (hju : 0 < B j u) (hui : 0 < B u i) : -x u + (psiM B *ᵥ x) j + x i ≤ (psiM B *ᵥ x) u := by
  have hnn := InK.nonneg G hK
  have h1 := single_le_sum_in hskew hup (lt_of_pos hskew hup hju) hnn
  have h2 := single_le_sum_out hskew hup (lt_of_pos hskew hup hui) hx
  have h3 := hnn j
  have h4 := hx i
  rw [psi_rec B x u]; nlinarith

/-- `b(a) ≼ Ψ z` when `z_a = 0` and `z_j ≥ 1` for an out-neighbour `j` of `a`. -/
lemma prec_bV_psi {z : Vec n} (hz : ∀ u, 0 ≤ z u) (hc : G.InK (psiM B *ᵥ z)) {a j : Fin n}
    (hza : z a = 0) (haj : 0 < B a j) (hzj : 1 ≤ z j) : G.Prec (G.bV a) (psiM B *ᵥ z) := by
  rw [prec_iff_lamV]
  intro v
  rw [lamV_bV]
  split_ifs with hv
  · subst hv
    have h1 := G.lamV_psi_ge hskew hup hz hc v
    have h2 := single_le_sum_out hskew hup (lt_of_pos hskew hup haj) hz
    rw [hza] at h1; nlinarith
  · exact (G.inK_iff_lamV _).1 hc v

/-- **`Ψ` reverses arrows**: `b(a) ≼ Ψ b(a')` for `a → a'`. -/
theorem revQ {a a' : Fin n} (h : 0 < B a a') : G.Prec (G.bV a) (psiM B *ᵥ G.bV a') :=
  G.prec_bV_psi hskew hup (G.bV_nonneg a') (G.psi_inK hskew hup (G.inK_bV a'))
    (G.bV_lt hskew hup (lt_of_pos hskew hup h)) h (by rw [G.bV_self])

lemma prec_comp {u z d : Vec n} {i j : ℕ} (h1 : G.Prec u (psiM B ^ i *ᵥ z))
    (h2 : G.Prec d (psiM B ^ j *ᵥ u)) : G.Prec d (psiM B ^ (j + i) *ᵥ z) := by
  have := G.psi_pow_prec hskew hup h1 j
  rw [mulVec_mulVec, ← pow_add] at this
  exact G.prec_trans h2 this

lemma revQ_reach {a a' : Fin n} (h : Reach B a a') :
    ∃ k, G.Prec (G.bV a) (psiM B ^ k *ᵥ G.bV a') := by
  induction h with
  | refl => exact ⟨0, by simpa using G.prec_refl _⟩
  | tail _ hbc ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, G.prec_comp hskew hup (i := 1) ?_ hk⟩
    rw [pow_one]; exact G.revQ hskew hup hbc

lemma deg_out : ∑ x, B (G.g 0) x = ∑ j ∈ Finset.univ.filter (G.g 0 < ·), B (G.g 0) j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (G.g 0 < ·)]
  have : ∑ j ∈ Finset.univ.filter (fun j => ¬ G.g 0 < j), B (G.g 0) j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_filter, not_lt] at hj
    rcases hj.2.lt_or_eq with h | h
    · rw [hskew]
      rcases (hup j (G.g 0) h).lt_or_eq with h' | h'
      · exact absurd h' (G.no_in j)
      · rw [← h', neg_zero]
    · rw [h]; have := hskew (G.g 0) (G.g 0); omega
  rw [this, add_zero]

/-- **Lemma 4**: `m + b(g t) ≼ Ψ m` for the all-ones vector `m`. -/
theorem lemma4 : G.Prec (1 + G.w G.t) (psiM B *ᵥ 1) := by
  set c := psiM B *ᵥ (1 : Vec n) with hc
  have hK : G.InK c := G.psi_inK hskew hup G.inK_one
  have hnn := InK.nonneg G hK
  have hrec : ∀ k, c k = -1 + ∑ j ∈ Finset.univ.filter (· < k), B j k * c j +
      ∑ j ∈ Finset.univ.filter (k < ·), B k j := fun k => by
    have := psi_rec B 1 k
    simp only [Pi.one_apply, mul_one] at this
    exact this
  have hone : ∀ u, (0 : ℤ) ≤ (1 : Vec n) u := fun u => by simp
  have hout0 : ∀ k, 0 ≤ ∑ j ∈ Finset.univ.filter (k < ·), B k j := fun k =>
    Finset.sum_nonneg fun j hj => hup k j (Finset.mem_filter.1 hj).2
  have key : ∀ k, 1 ≤ c k ∧ ∀ i, 0 < B k i → 2 ≤ c k := by
    intro k
    refine WellFoundedLT.induction (motive := fun k => 1 ≤ c k ∧ ∀ i, 0 < B k i → 2 ≤ c k) k
      (fun k ih => ?_)
    simp only at ih ⊢
    have hin0 := sum_in_nonneg hskew hup k hnn
    rcases eq_or_ne k (G.g 0) with rfl | hk
    · have hdeg := G.deg
      rw [G.deg_out hskew hup] at hdeg
      have h := hrec (G.g 0)
      exact ⟨by linarith, fun _ _ => by linarith⟩
    · obtain ⟨j, hj⟩ := G.src k hk
      have hjk := lt_of_pos hskew hup hj
      have hcj := (ih j hjk).2 k hj
      have h1 := single_le_sum_in hskew hup hjk hnn
      have h := hrec k
      have hB : 1 ≤ B j k := hj
      have hprod : 2 ≤ B j k * c j := by nlinarith
      have := hout0 k
      refine ⟨by linarith, fun i hi => ?_⟩
      have h2 := single_le_sum_out hskew hup (lt_of_pos hskew hup hi) hone
      simp only [Pi.one_apply, mul_one] at h2
      linarith
  rw [prec_iff_lamV]; intro v
  rw [G.lamV_add]
  by_cases hv : G.IsG v
  · obtain ⟨r, hr, rfl⟩ := hv
    rw [G.lamV_one_g hr, G.lamV_w_g le_rfl hr]
    by_cases h0 : r = 0
    · subst h0
      rw [if_pos rfl, if_neg (show ¬ (0 = G.t) by have := G.ht; omega), G.lamV_g0]
      linarith [(key (G.g 0)).1]
    · rw [G.lamV_gpos _ (by omega) hr, if_neg h0]
      by_cases hrt : r = G.t
      · rw [if_pos hrt, hrt]
        have hBt : 0 < B (G.g (G.t - 1)) (G.g G.t) := by
          have := G.arrow (G.t - 1) (by omega); rwa [show G.t - 1 + 1 = G.t by omega] at this
        have hct1 := (key (G.g (G.t - 1))).2 _ hBt
        have h := hrec (G.g G.t)
        have := hout0 (G.g G.t)
        have hlt : ∀ u, u < G.g G.t → 0 ≤ c u := fun u _ => hnn u
        have hglt := G.g_lt hskew hup (show G.t - 1 < G.t by omega) le_rfl
        rcases G.extra with ⟨_, h2⟩ | ⟨ht2, h0t⟩ | ⟨x1, x, hx1, -, hreach, hx, hxne⟩
        · have hin := single_le_sum_in hskew hup hglt hnn
          nlinarith
        · have hne : G.g (G.t - 1) ≠ G.g 0 := fun e => by
            have := G.inj _ _ (by omega) (Nat.zero_le _) e; omega
          have hin := pair_le_sum_in hskew hup hglt (G.g_lt hskew hup (by omega) le_rfl) hne hlt
          have hc0 := (key (G.g 0)).2 _ h0t
          have hB0 : 1 ≤ B (G.g 0) (G.g G.t) := h0t
          nlinarith
        · have hxG := G.extra_not_isG hskew hup hx1 hreach hx hxne
          have hne : G.g (G.t - 1) ≠ x := fun e => hxG (by rw [← e]; exact G.isG_g (by omega))
          have hin := pair_le_sum_in hskew hup hglt (lt_of_pos hskew hup hx) hne hlt
          have hcx := (key x).2 _ hx
          have hBx : 1 ≤ B x (G.g G.t) := hx
          nlinarith
      · rw [if_neg hrt]
        have := hK.2.2 (r - 1) (by omega); rw [show r - 1 + 1 = r by omega] at this; linarith
  · rw [G.lamV_one_off hv, G.lamV_w_off hv, G.lamV_off _ hv]
    linarith [(key v).1]

/-- **Main case**: `m ≼ Ψ b(g 0)`. -/
theorem main_case (hmain : 2 ≤ B (G.g 0) (G.g 1) ∨ (2 ≤ G.t ∧ 0 < B (G.g 0) (G.g G.t))) :
    G.Prec 1 (psiM B *ᵥ G.w 0) := by
  have hK : G.InK (psiM B *ᵥ G.w 0) := G.psi_inK hskew hup (G.inK_w 0)
  have hnn := InK.nonneg G hK
  have hw := G.w_nonneg 0
  have hc0 : 1 ≤ (psiM B *ᵥ G.w 0) (G.g 0) := by
    have hin := sum_in_nonneg hskew hup (G.g 0) hnn
    rw [psi_rec, G.w0_g (Nat.zero_le _)]
    rcases hmain with h | ⟨ht2, h0t⟩
    · have h2 := single_le_sum_out hskew hup (G.g_lt hskew hup (show 0 < 1 by omega) G.ht) hw
      rw [G.w0_g G.ht] at h2; linarith
    · have hne : G.g 1 ≠ G.g G.t := fun e => by have := G.inj _ _ G.ht le_rfl e; omega
      have h2 := pair_le_sum_out hskew hup (G.g_lt hskew hup (show 0 < 1 by omega) G.ht)
        (G.g_lt hskew hup (show 0 < G.t by omega) le_rfl) hne hw
      rw [G.w0_g G.ht, G.w0_g le_rfl] at h2
      have hB1 : 0 < B (G.g 0) (G.g 1) := G.arrow 0 G.ht
      linarith
  have hoff : ∀ u, ¬ G.IsG u → 1 ≤ (psiM B *ᵥ G.w 0) u := by
    intro u
    refine WellFoundedLT.induction (motive := fun u => ¬ G.IsG u → 1 ≤ (psiM B *ᵥ G.w 0) u) u
      (fun u ih => ?_)
    simp only at ih ⊢
    intro hu
    obtain ⟨j, hj⟩ := G.src u (G.ne_g0_of_not_isG hu)
    have hcj : 1 ≤ (psiM B *ᵥ G.w 0) j := by
      by_cases hjG : G.IsG j
      · obtain ⟨r, hr, rfl⟩ := hjG; exact hc0.trans (InK.ge_g0 G hK hr)
      · exact ih j (lt_of_pos hskew hup hj) hjG
    have := G.psi_ge_in hskew hup hw hK hj
    rw [G.w_off 0 hu] at this; linarith
  exact G.prec_one_of hK hc0 hoff

lemma out_g0_off (hnm : ¬ (2 ≤ G.t ∧ 0 < B (G.g 0) (G.g G.t))) {z : Fin n}
    (hz : 0 < B (G.g 0) z) (hz1 : z ≠ G.g 1) : ¬ G.IsG z := by
  rintro ⟨s, hs, rfl⟩
  rcases G.out_zero hskew hup hs hz with h | h
  · exact hz1 (by rw [h])
  · by_cases ht : 2 ≤ G.t
    · exact hnm ⟨ht, by rw [← h]; exact hz⟩
    · have h1 : G.t = 1 := by have := G.ht; omega
      exact hz1 (by rw [h, h1])

lemma link0 {x : Fin n} (hxG : ¬ G.IsG x) (hx : 0 < B x (G.g G.t)) :
    G.Prec (G.bV x) (psiM B *ᵥ G.bV (G.g 0)) := by
  rw [G.bV_g (Nat.zero_le _)]
  exact G.prec_bV_psi hskew hup (G.w_nonneg 0) (G.psi_inK hskew hup (G.inK_w 0))
    (G.w_off 0 hxG) hx (G.w0_g le_rfl).ge

omit hskew hup in
lemma simpleV_nonneg (s u : Fin n) : 0 ≤ simple s u := by
  simp only [simple, Pi.single_apply]; split_ifs <;> norm_num

lemma link1 {x1 y : Fin n} (hx1G : ¬ G.IsG x1) (hyG : ¬ G.IsG y) (hyx : y ≠ x1)
    (hx1 : 0 < B (G.g 0) x1) (hy : 0 < B (G.g 0) y) :
    G.Prec (G.bV y) (psiM B *ᵥ G.bV x1) := by
  rw [G.bV_off hx1G]
  have hK := G.inK_psi_simple hskew hup hx1G
  have hnn := InK.nonneg G hK
  have hs := simpleV_nonneg x1
  have hc0 : 1 ≤ (psiM B *ᵥ simple x1) (G.g 0) := by
    have hin := sum_in_nonneg hskew hup (G.g 0) hnn
    have h2 := single_le_sum_out hskew hup (lt_of_pos hskew hup hx1) hs
    have e1 : simple x1 x1 = 1 := by simp [simple]
    have e2 : simple x1 (G.g 0) = 0 := by
      simp [simple, Pi.single_apply, (G.ne_g0_of_not_isG hx1G).symm]
    rw [e1] at h2
    rw [psi_rec, e2]; linarith
  have hcy := G.psi_ge_in hskew hup hs hK hy
  have e3 : simple x1 y = 0 := by simp [simple, Pi.single_apply, hyx]
  rw [e3] at hcy
  rw [prec_iff_lamV]; intro v
  rw [lamV_bV]
  split_ifs with hv
  · subst hv; rw [G.lamV_off _ hyG]; linarith
  · exact (G.inK_iff_lamV _).1 hK v

/-- **Non-main case (a)**: `b(g 0) + Σ_S e_v + b(g t) ≼ Ψ e_s`. -/
theorem nonmain_a {x1 x s : Fin n} (hx1 : 0 < B (G.g 0) x1) (hreach : Reach B x1 x)
    (hx : 0 < B x (G.g G.t)) (hxne : x ≠ G.g (G.t - 1)) (hsG : ¬ G.IsG s)
    (hs : 0 < B (G.g 0) s) (hs1 : s = x1 → 2 ≤ B (G.g 0) x1) :
    G.Prec (G.w 0 + G.w G.t + G.sInd x1) (psiM B *ᵥ simple s) := by
  set c := psiM B *ᵥ simple s with hcdef
  have hK : G.InK c := G.inK_psi_simple hskew hup hsG
  have hnn := InK.nonneg G hK
  have hx0 := simpleV_nonneg s
  have hss : simple s s = 1 := by simp [simple]
  have hsu : ∀ u, u ≠ s → simple s u = 0 := fun u hu => by simp [simple, Pi.single_apply, hu]
  have hrec : ∀ k, c k = -simple s k + ∑ j ∈ Finset.univ.filter (· < k), B j k * c j +
      ∑ j ∈ Finset.univ.filter (k < ·), B k j * simple s j := fun k => psi_rec B (simple s) k
  have hs0 : s ≠ G.g 0 := G.ne_g0_of_not_isG hsG
  have hc0 : B (G.g 0) s ≤ c (G.g 0) := by
    have hin := sum_in_nonneg hskew hup (G.g 0) hnn
    have h2 := single_le_sum_out hskew hup (lt_of_pos hskew hup hs) hx0
    rw [hss] at h2
    rw [hrec, hsu _ hs0.symm]; linarith
  have hB0 : 1 ≤ B (G.g 0) s := hs
  have hlt0 : ∀ v, Reach B x1 v → G.g 0 < v := fun v hv =>
    (lt_of_pos hskew hup hx1).trans_le (reach_le hskew hup hv)
  have hA : s = x1 → 1 ≤ c s := fun e => by
    have hB := hs1 e
    rw [← e] at hB
    have hin := single_le_sum_in hskew hup (lt_of_pos hskew hup hs) hnn
    have hout := sum_out_nonneg hskew hup s hx0
    have hc2 : 2 ≤ c (G.g 0) := hB.trans hc0
    have hprod : 4 ≤ B (G.g 0) s * c (G.g 0) := by nlinarith
    rw [hrec, hss]; nlinarith
  have hB' : ∀ j, G.g 0 ≠ j → 0 < B j s → 1 ≤ c j → 1 ≤ c s := fun j hne hjs hcj => by
    have hin := pair_le_sum_in hskew hup (lt_of_pos hskew hup hs) (lt_of_pos hskew hup hjs) hne
      (fun u _ => hnn u)
    have hout := sum_out_nonneg hskew hup s hx0
    have hBj : 1 ≤ B j s := hjs
    have hp1 : 1 ≤ B (G.g 0) s * c (G.g 0) := by nlinarith
    have hp2 : 1 ≤ B j s * c j := by nlinarith
    rw [hrec, hss]; nlinarith
  have hS : ∀ v, ¬ G.IsG v → Reach B x1 v → Reach B v (G.g G.t) → 1 ≤ c v := by
    intro v
    refine WellFoundedLT.induction (motive := fun v => ¬ G.IsG v → Reach B x1 v →
      Reach B v (G.g G.t) → 1 ≤ c v) v (fun v ih => ?_)
    simp only at ih ⊢
    intro hvG h1 h2
    have hpred : v ≠ x1 → ∃ j, Reach B x1 j ∧ 0 < B j v ∧ 1 ≤ c j := fun hne => by
      obtain ⟨j, hj1, hjv⟩ : ∃ j, Reach B x1 j ∧ 0 < B j v := by
        rcases Relation.ReflTransGen.cases_tail h1 with h | h
        · exact absurd h hne
        · exact h
      refine ⟨j, hj1, hjv, ?_⟩
      by_cases hjG : G.IsG j
      · obtain ⟨r, hr, rfl⟩ := hjG
        exact hB0.trans (hc0.trans (InK.ge_g0 G hK hr))
      · exact ih j (lt_of_pos hskew hup hjv) hjG hj1 (Relation.ReflTransGen.head hjv h2)
    by_cases hvs : v = s
    · rw [hvs]
      by_cases hsx1 : s = x1
      · exact hA hsx1
      · obtain ⟨j, hj1, hjv, hcj⟩ := hpred (hvs ▸ hsx1)
        exact hB' j (ne_of_lt (hlt0 j hj1)) (by rw [← hvs]; exact hjv) hcj
    · by_cases hvx1 : v = x1
      · rw [hvx1]
        have := G.psi_ge_in hskew hup hx0 hK hx1
        rw [hsu x1 (fun e => hvs (hvx1.trans e))] at this; linarith
      · obtain ⟨j, -, hjv, hcj⟩ := hpred hvx1
        have := G.psi_ge_in hskew hup hx0 hK hjv
        rw [hsu v hvs] at this; linarith
  have hxG := G.extra_not_isG hskew hup hx1 hreach hx hxne
  have hcx : 1 ≤ c x := hS x hxG hreach (Relation.ReflTransGen.single hx)
  rw [prec_iff_lamV]; intro v
  rw [G.lamV_add, G.lamV_add]
  by_cases hv : G.IsG v
  · obtain ⟨r, hr, rfl⟩ := hv
    rw [G.lamV_sInd_g x1 hr, G.lamV_w_g (Nat.zero_le _) hr, G.lamV_w_g le_rfl hr]
    by_cases h0 : r = 0
    · subst h0
      rw [if_pos rfl, if_neg (show ¬ (0 = G.t) by have := G.ht; omega), G.lamV_g0]
      linarith
    · rw [if_neg h0, G.lamV_gpos _ (by omega) hr]
      by_cases hrt : r = G.t
      · rw [if_pos hrt, hrt]
        have hglt := G.g_lt hskew hup (show G.t - 1 < G.t by omega) le_rfl
        have hne : G.g (G.t - 1) ≠ x := fun e => hxG (by rw [← e]; exact G.isG_g (by omega))
        have hin := pair_le_sum_in hskew hup hglt (lt_of_pos hskew hup hx) hne (fun u _ => hnn u)
        have hout := sum_out_nonneg hskew hup (G.g G.t) hx0
        have hBt : 1 ≤ B (G.g (G.t - 1)) (G.g G.t) := by
          have := G.arrow (G.t - 1) (by omega); rwa [show G.t - 1 + 1 = G.t by omega] at this
        have hBx : 1 ≤ B x (G.g G.t) := hx
        have h0' := hnn (G.g (G.t - 1))
        have hsg : simple s (G.g G.t) = 0 :=
          hsu _ (fun e => hsG (by rw [← e]; exact G.isG_g le_rfl))
        rw [hrec (G.g G.t), hsg]; nlinarith
      · rw [if_neg hrt]
        have := hK.2.2 (r - 1) (by omega); rw [show r - 1 + 1 = r by omega] at this; linarith
  · rw [G.lamV_w_off hv, G.lamV_w_off hv, G.lamV_off _ hv, G.lamV_off _ hv]
    rcases G.sInd_cases x1 v with h | ⟨h, -, h1, h2⟩
    · rw [h]; linarith [hnn v]
    · rw [h]; linarith [hS v hv h1 h2]

/-- **Non-main case (b)**: `m ≼ Ψ (b(g 0) + Σ_S e_v + b(g t))`. -/
theorem nonmain_b {x1 x : Fin n} (hx1 : 0 < B (G.g 0) x1) (hx1G : ¬ G.IsG x1)
    (hreach : Reach B x1 x) (hx : 0 < B x (G.g G.t)) :
    G.Prec 1 (psiM B *ᵥ (G.w 0 + G.w G.t + G.sInd x1)) := by
  set z := G.w 0 + G.w G.t + G.sInd x1 with hz
  have hzK : G.InK z := G.inK_add (G.inK_add (G.inK_w 0) (G.inK_w G.t)) (G.inK_sInd x1)
  have hz0 := InK.nonneg G hzK
  have hK : G.InK (psiM B *ᵥ z) := G.psi_inK hskew hup hzK
  have hnn := InK.nonneg G hK
  have hzG : ∀ r, r ≤ G.t → 1 ≤ z (G.g r) := fun r hr => by
    simp only [hz, Pi.add_apply, G.w0_g hr, G.sInd_g x1 hr]; linarith [G.w_nonneg G.t (G.g r)]
  have hzoff : ∀ u, ¬ G.IsG u → z u = G.sInd x1 u := fun u hu => by
    simp only [hz, Pi.add_apply, G.w_off 0 hu, G.w_off G.t hu]; ring
  have hx1S : G.sInd x1 x1 = 1 := G.sInd_of hx1G Relation.ReflTransGen.refl (hreach.tail hx)
  have hc0 : 1 ≤ (psiM B *ᵥ z) (G.g 0) := by
    have hzg0 : z (G.g 0) = 1 := by
      simp only [hz, Pi.add_apply, G.w0_g (Nat.zero_le _), G.w_g G.t (Nat.zero_le _),
        G.sInd_g x1 (Nat.zero_le _)]
      rw [if_neg (show ¬ (G.t ≤ 0) by have := G.ht; omega)]; ring
    have hne : G.g 1 ≠ x1 := fun e => hx1G (by rw [← e]; exact G.isG_g G.ht)
    have hin := sum_in_nonneg hskew hup (G.g 0) hnn
    have h2 := pair_le_sum_out hskew hup (G.g_lt hskew hup (show 0 < 1 by omega) G.ht)
      (lt_of_pos hskew hup hx1) hne hz0
    have hB1 : 1 ≤ B (G.g 0) (G.g 1) := G.arrow 0 G.ht
    have hBx : 1 ≤ B (G.g 0) x1 := hx1
    have hz1 := hzG 1 G.ht
    have hzx1 : z x1 = 1 := by rw [hzoff x1 hx1G, hx1S]
    rw [hzx1] at h2
    have hp : 1 ≤ B (G.g 0) (G.g 1) * z (G.g 1) := by nlinarith
    rw [psi_rec, hzg0]; nlinarith
  have hoff : ∀ u, ¬ G.IsG u → 1 ≤ (psiM B *ᵥ z) u := by
    intro u
    refine WellFoundedLT.induction (motive := fun u => ¬ G.IsG u → 1 ≤ (psiM B *ᵥ z) u) u
      (fun u ih => ?_)
    simp only at ih ⊢
    intro hu
    obtain ⟨j, hj⟩ := G.src u (G.ne_g0_of_not_isG hu)
    have hcj : 1 ≤ (psiM B *ᵥ z) j := by
      by_cases hjG : G.IsG j
      · obtain ⟨r, hr, rfl⟩ := hjG; exact hc0.trans (InK.ge_g0 G hK hr)
      · exact ih j (lt_of_pos hskew hup hj) hjG
    rcases G.sInd_cases x1 u with h | ⟨h, -, h1, h2⟩
    · have := G.psi_ge_in hskew hup hz0 hK hj
      rw [hzoff u hu, h] at this; linarith
    · obtain ⟨y, hy, hyt⟩ : ∃ y, 0 < B u y ∧ Reach B y (G.g G.t) := by
        rcases Relation.ReflTransGen.cases_head h2 with e | e
        · exact (hu (by rw [e]; exact G.isG_g le_rfl)).elim
        · exact e
      have hzy : 1 ≤ z y := by
        by_cases hyG : G.IsG y
        · obtain ⟨r, hr, rfl⟩ := hyG; exact hzG r hr
        · rw [hzoff y hyG, G.sInd_of hyG (h1.tail hy) hyt]
      have := G.psi_ge_in_out hskew hup hz0 hK hj hy
      rw [hzoff u hu, h] at this; linarith
  exact G.prec_one_of hK hc0 hoff

/-- A vertex `s` with `m ≼ Ψ^j b(s)` that is reached from `g 0`. -/
theorem exists_special : ∃ s : Fin n, ∃ j k : ℕ, G.Prec 1 (psiM B ^ j *ᵥ G.bV s) ∧
    G.Prec (G.bV s) (psiM B ^ k *ᵥ G.bV (G.g 0)) := by
  by_cases hmain : 2 ≤ B (G.g 0) (G.g 1) ∨ (2 ≤ G.t ∧ 0 < B (G.g 0) (G.g G.t))
  · refine ⟨G.g 0, 1, 0, ?_, ?_⟩
    · rw [pow_one, G.bV_g (Nat.zero_le _)]; exact G.main_case hskew hup hmain
    · rw [pow_zero, one_mulVec]; exact G.prec_refl _
  rw [not_or] at hmain
  obtain ⟨hB1, hnm⟩ := hmain
  obtain ⟨x1, x, hx1, hx1ne, hreach, hx, hxne⟩ : ∃ x1 x, 0 < B (G.g 0) x1 ∧ x1 ≠ G.g 1 ∧
      Reach B x1 x ∧ 0 < B x (G.g G.t) ∧ x ≠ G.g (G.t - 1) := by
    rcases G.extra with h | h | h
    · exact absurd h.1 hB1
    · exact absurd h hnm
    · exact h
  have hx1G := G.out_g0_off hskew hup hnm hx1 hx1ne
  have hxG := G.extra_not_isG hskew hup hx1 hreach hx hxne
  obtain ⟨k1, hk1⟩ := G.revQ_reach hskew hup hreach
  have hl0 : G.Prec (G.bV x) (psiM B ^ 1 *ᵥ G.bV (G.g 0)) := by
    rw [pow_one]; exact G.link0 hskew hup hxG hx
  have hpath : G.Prec (G.bV x1) (psiM B ^ (k1 + 1) *ᵥ G.bV (G.g 0)) :=
    G.prec_comp hskew hup hl0 hk1
  have hfin : ∀ s, ¬ G.IsG s → 0 < B (G.g 0) s → (s = x1 → 2 ≤ B (G.g 0) x1) →
      G.Prec 1 (psiM B ^ (1 + 1) *ᵥ G.bV s) := by
    intro s hsG hs hs1
    rw [G.bV_off hsG]
    have ha : G.Prec (G.w 0 + G.w G.t + G.sInd x1) (psiM B ^ 1 *ᵥ simple s) := by
      rw [pow_one]; exact G.nonmain_a hskew hup hx1 hreach hx hxne hsG hs hs1
    have hb : G.Prec 1 (psiM B ^ 1 *ᵥ (G.w 0 + G.w G.t + G.sInd x1)) := by
      rw [pow_one]; exact G.nonmain_b hskew hup hx1 hx1G hreach hx
    exact G.prec_comp hskew hup ha hb
  by_cases h2 : 2 ≤ B (G.g 0) x1
  · exact ⟨x1, 1 + 1, k1 + 1, hfin x1 hx1G hx1 (fun _ => h2), hpath⟩
  · obtain ⟨y, hy1, hyx, hy⟩ : ∃ y, y ≠ G.g 1 ∧ y ≠ x1 ∧ 0 < B (G.g 0) y := by
      by_contra hc
      push_neg at hc
      have hdeg := G.deg
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (G.g 1)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hx1ne, Finset.mem_univ x1⟩)] at hdeg
      have hrest : ∑ y ∈ (Finset.univ.erase (G.g 1)).erase x1, B (G.g 0) y ≤ 0 :=
        Finset.sum_nonpos fun y hy => by
          simp only [Finset.mem_erase] at hy
          exact hc y hy.2.1 hy.1
      omega
    have hyG := G.out_g0_off hskew hup hnm hy hy1
    have hl1 : G.Prec (G.bV y) (psiM B ^ 1 *ᵥ G.bV x1) := by
      rw [pow_one]; exact G.link1 hskew hup hx1G hyG hyx hx1 hy
    exact ⟨y, 1 + 1, 1 + (k1 + 1), hfin y hyG hy (fun h => absurd h hyx),
      G.prec_comp hskew hup hpath hl1⟩

lemma persist {z : Vec n} {a : ℕ} (h : G.Prec 1 (psiM B ^ a *ᵥ z)) (b : ℕ) :
    G.Prec 1 (psiM B ^ (b + a) *ᵥ z) := by
  have h1 : G.Prec 1 (psiM B ^ 1 *ᵥ 1) := by
    rw [pow_one]
    refine G.prec_trans ?_ (G.lemma4 hskew hup)
    simpa [Prec] using G.inK_w G.t
  induction b with
  | zero => simpa using h
  | succ b ih =>
    have := G.prec_comp hskew hup ih h1
    rwa [show 1 + (b + a) = b + 1 + a by ring] at this

lemma prec_tail (j : ℕ) (hj : j ≤ G.t) :
    G.Prec (1 + ∑ i ∈ Finset.range j, G.w (G.t - i)) (psiM B ^ j *ᵥ 1) := by
  induction j with
  | zero => simpa using G.prec_refl 1
  | succ j ih =>
    have h1 := G.psi_prec hskew hup (ih (by omega))
    rw [mulVec_mulVec, ← pow_succ'] at h1
    refine G.prec_trans ?_ h1
    rw [mulVec_add, mulVec_sum, Finset.sum_range_succ', Nat.sub_zero]
    have h3 : G.Prec (∑ i ∈ Finset.range j, G.w (G.t - (i + 1)))
        (∑ i ∈ Finset.range j, psiM B *ᵥ G.w (G.t - i)) := G.prec_sum _ fun i hi => by
      have hi' := Finset.mem_range.1 hi
      have := G.revQ hskew hup (G.arrow (G.t - (i + 1)) (by omega))
      have e : G.t - (i + 1) + 1 = G.t - i := by omega
      rwa [e, G.bV_g (r := G.t - (i + 1)) (by omega), G.bV_g (r := G.t - i) (by omega)] at this
    rw [show (1 : Vec n) + (∑ i ∈ Finset.range j, G.w (G.t - (i + 1)) + G.w G.t) =
      (1 + G.w G.t) + ∑ i ∈ Finset.range j, G.w (G.t - (i + 1)) by abel]
    exact G.prec_add (G.lemma4 hskew hup) h3

omit hskew hup in
lemma lamV_top_ge (a : Fin n) : 1 ≤ G.lamV (1 + ∑ i ∈ Finset.range G.t, G.w (G.t - i)) a := by
  rw [G.lamV_add, G.lamV_sum]
  have hnn : ∀ i ∈ Finset.range G.t, 0 ≤ G.lamV (G.w (G.t - i)) a := fun i _ => by
    rw [G.lamV_w (by omega)]; split_ifs <;> norm_num
  by_cases ha : G.IsG a
  · obtain ⟨r, hr, rfl⟩ := ha
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · rw [G.lamV_one_g (Nat.zero_le _), if_pos rfl]; linarith [Finset.sum_nonneg hnn]
    · have h1 : G.lamV (G.w (G.t - (G.t - r))) (G.g r) = 1 := by
        rw [show G.t - (G.t - r) = r by omega, G.lamV_w_g hr hr, if_pos rfl]
      have h2 := Finset.single_le_sum (f := fun i => G.lamV (G.w (G.t - i)) (G.g r)) hnn
        (Finset.mem_range.2 (show G.t - r < G.t by omega))
      have h3 : G.lamV 1 (G.g r) = 0 := by rw [G.lamV_one_g hr, if_neg (by omega)]
      simp only at h2
      linarith
  · rw [G.lamV_one_off ha]; linarith [Finset.sum_nonneg hnn]

theorem prec_all : ∃ N, 1 ≤ N ∧ ∀ u a, 1 ≤ G.lamV (psiM B ^ N *ᵥ G.bV u) a := by
  obtain ⟨s, j, k, hs1, hs2⟩ := G.exists_special hskew hup
  have hv : ∀ u, ∃ K, G.Prec 1 (psiM B ^ K *ᵥ G.bV u) := fun u => by
    obtain ⟨ku, hku⟩ := G.revQ_reach hskew hup (G.reach_g0 hskew hup u)
    exact ⟨j + (k + ku), G.prec_comp hskew hup (G.prec_comp hskew hup hku hs2) hs1⟩
  choose K hK using hv
  have hN0 : ∀ u, G.Prec 1 (psiM B ^ (∑ v, K v) *ᵥ G.bV u) := fun u => by
    have hle : K u ≤ ∑ v, K v :=
      Finset.single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
    have := G.persist hskew hup (hK u) ((∑ v, K v) - K u)
    rwa [Nat.sub_add_cancel hle] at this
  refine ⟨G.t + ∑ v, K v, by have := G.ht; omega, fun u a => ?_⟩
  have h := G.prec_comp hskew hup (hN0 u) (G.prec_tail hskew hup G.t le_rfl)
  exact (G.lamV_top_ge a).trans ((G.prec_iff_lamV _ _).1 h a)

/-- **Proposition 3**: the matrix of `Ψ` in the basis `b` is primitive. -/
theorem primitive : ∃ N, 1 ≤ N ∧ ∀ a u, 0 < ((G.Lm * psiM B * G.Pm) ^ N) a u := by
  obtain ⟨N, hN, h⟩ := G.prec_all hskew hup
  refine ⟨N, hN, fun a u => ?_⟩
  rw [G.Lm_psi_pow, G.Lm_mul_mul_Pm_apply]
  linarith [h u a]

/-- **Proposition 2** (matrix form): the matrix of `Ψ` in the basis `b` is nonnegative. -/
theorem nonneg_M (a u : Fin n) : 0 ≤ (G.Lm * psiM B * G.Pm) a u := by
  rw [G.Lm_mul_mul_Pm_apply]
  exact (G.inK_iff_lamV _).1 (G.psi_inK hskew hup (G.inK_bV u)) a

end Facts

end Grip

end QuiverMutation

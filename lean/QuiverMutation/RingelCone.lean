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

end QuiverMutation

import QuiverMutation.COQ2.Markov
import QuiverMutation.COQ.WiggleClass

/-!
# [Ne, Prop 3.21]: the Markov invariant of an acyclic quiver as a sum over cycles

[Ne] S. Neville, *Mutation-acyclic quivers are totally proper*, arXiv:2409.17832.

For an acyclic quiver with a linear order in which all arrows go forward,
`M_Q = Σ_{v_i < v_j} b_{v_i v_j}^2 + Σ_O wt(O)`, the second sum over the cycles `O` of `K_Q` up to
cyclic shifts, where `wt(O) = Π |b_{w_i w_{i+1}}|` if `O` has exactly one location `w_i ← w_{i+1}`,
and `0` otherwise.

Encoding of "cycles up to cyclic shifts": a cycle of length `ℓ` with a direction of traversal is an
injective `w : Fin ℓ → Fin n` with consecutive vertices joined (`COQ.IsCycle`); its class under cyclic
shifts has exactly `ℓ` elements, so the sum over classes is `Σ_ℓ (1/ℓ) Σ_w wt(w)`.

Proof: `markov_eq_sum` gives `M = Σ_{k ≥ 1} Σ_{a,b} N_{ab} (N^k)_{ab}`; the `k = 1` term is
`Σ_{a<b} b_{ab}^2`; expanding `N^k` over paths (`pow_apply_paths`), the `k`-th term is the sum of
`wt` over cycles of length `k + 1` whose unique backward location is the last one; rotating the
backward location (`sum_cycWt_eq`) gives the factor `k + 1`.
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- Expansion of matrix powers over paths. -/
lemma pow_apply_paths (M : Mat n) (k : ℕ) (a b : Fin n) :
    (M ^ k) a b = ∑ p : Fin (k + 1) → Fin n,
      if p 0 = a ∧ p (Fin.last k) = b then ∏ t : Fin k, M (p t.castSucc) (p t.succ) else 0 := by
  induction k generalizing b with
  | zero =>
    rw [pow_zero, one_apply]
    rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
    simp only [Equiv.funUnique_symm_apply, Fin.last_zero, Finset.univ_eq_empty,
      Finset.prod_empty]
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  | succ k ih =>
    rw [pow_succ, mul_apply]
    simp only [ih, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (k + 1 + 1) => Fin n)
      (fun p : Fin (k + 1 + 1) → Fin n => (if p 0 = a ∧ p (Fin.last (k + 1)) = b then
        ∏ t : Fin (k + 1), M (p t.castSucc) (p t.succ) else 0 : ℤ)), Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Fin.snocEquiv_apply]
    have h0 : ∀ x, (Fin.snoc q x : Fin (k + 1 + 1) → Fin n) 0 = q 0 := fun x => by
      rw [show (0 : Fin (k + 1 + 1)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
    simp only [h0, Fin.snoc_last]
    rw [Finset.sum_eq_single (q (Fin.last k)), Finset.sum_eq_single b]
    · simp only [and_true]
      split_ifs with ha
      · rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        congr 1
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [Fin.succ_castSucc, Fin.snoc_castSucc]
      · simp
    · intro c _ hc; simp [hc]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp

lemma sum_pow_paths (M : Mat n) (k : ℕ) :
    ∑ a, ∑ b, M a b * (M ^ k) a b = ∑ p : Fin (k + 1) → Fin n,
      M (p 0) (p (Fin.last k)) * ∏ t : Fin k, M (p t.castSucc) (p t.succ) := by
  set F : Fin n → Fin n → (Fin (k + 1) → Fin n) → ℤ := fun a b p =>
    M a b * (if p 0 = a ∧ p (Fin.last k) = b then ∏ t : Fin k, M (p t.castSucc) (p t.succ) else 0)
  have hp : ∀ p : Fin (k + 1) → Fin n, M (p 0) (p (Fin.last k)) *
      ∏ t : Fin k, M (p t.castSucc) (p t.succ) = ∑ a, ∑ b, F a b p := by
    intro p
    rw [Finset.sum_eq_single (p 0), Finset.sum_eq_single (p (Fin.last k))]
    · simp [F]
    · intro b _ hb; simp [F, Ne.symm hb]
    · simp
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [F, Ne.symm ha]
    · simp
  calc ∑ a, ∑ b, M a b * (M ^ k) a b = ∑ a, ∑ b, ∑ p, F a b p := by
        simp only [pow_apply_paths, Finset.mul_sum, F]
    _ = ∑ a, ∑ p, ∑ b, F a b p := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ p, ∑ a, ∑ b, F a b p := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun p _ => (hp p).symm

/-- The locations `i` with `w_i ← w_{i+1}`. -/
def bwdSet (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Finset (Fin ℓ) :=
  Finset.univ.filter fun i => B (w i) (w (finRotate ℓ i)) < 0

/-- [Ne, Prop 3.21] `wt(O) = Π |b_{w_i w_{i+1}}|` if `O` has exactly one location `w_i ← w_{i+1}`,
and `0` otherwise. -/
def cycWt (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : ℤ :=
  if (bwdSet B w).card = 1 then ∏ i, |B (w i) (w (finRotate ℓ i))| else 0

/-- Rotation of a parametrized cycle. -/
def rotW {k : ℕ} (w : Fin (k + 1) → Fin n) (d : Fin (k + 1)) : Fin (k + 1) → Fin n := fun i => w (i + d)

lemma isCycle_rotW {B : Mat n} {k : ℕ} (w : Fin (k + 1) → Fin n) (d : Fin (k + 1)) :
    IsCycle B (rotW w d) ↔ IsCycle B w := by
  constructor
  · rintro ⟨h3, hinj, hadj⟩
    refine ⟨h3, fun i j hij => ?_, fun i => ?_⟩
    · have := @hinj (i - d) (j - d) (by simp [rotW, hij])
      simpa using this
    · have := hadj (i - d)
      simp only [rotW, finRotate_apply] at this ⊢
      rwa [show i - d + 1 + d = i + 1 by abel, sub_add_cancel] at this
  · rintro ⟨h3, hinj, hadj⟩
    refine ⟨h3, fun i j hij => ?_, fun i => ?_⟩
    · simpa [rotW] using hinj hij
    · have := hadj (i + d)
      simp only [rotW, finRotate_apply] at this ⊢
      rwa [show i + d + 1 = i + 1 + d by abel] at this

lemma mem_bwdSet_rotW {B : Mat n} {k : ℕ} (w : Fin (k + 1) → Fin n) (d i : Fin (k + 1)) :
    i ∈ bwdSet B (rotW w d) ↔ i + d ∈ bwdSet B w := by
  simp only [bwdSet, Finset.mem_filter, Finset.mem_univ, true_and, rotW, finRotate_apply]
  rw [show i + 1 + d = i + d + 1 by abel]

lemma prod_rotW (B : Mat n) {k : ℕ} (w : Fin (k + 1) → Fin n) (d : Fin (k + 1)) :
    ∏ i, |B (rotW w d i) (rotW w d (finRotate (k + 1) i))| =
      ∏ i, |B (w i) (w (finRotate (k + 1) i))| := by
  simp only [rotW, finRotate_apply]
  rw [← Equiv.prod_comp (Equiv.addRight d) (fun j => |B (w j) (w (j + 1))|)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Equiv.coe_addRight]
  rw [show i + 1 + d = i + d + 1 by abel]

open Classical in
/-- Summing `wt` over all parametrized cycles of length `k + 1` gives `k + 1` times the sum over
those whose unique backward location is the last one. -/
lemma sum_cycWt_eq (B : Mat n) (k : ℕ) :
    ∑ w : Fin (k + 1) → Fin n, (if IsCycle B w then cycWt B w else 0) =
      (k + 1 : ℤ) * ∑ w : Fin (k + 1) → Fin n,
        (if IsCycle B w ∧ bwdSet B w = {Fin.last k} then
          ∏ i, |B (w i) (w (finRotate (k + 1) i))| else 0) := by
  set P : (Fin (k + 1) → Fin n) → ℤ := fun w => ∏ i, |B (w i) (w (finRotate (k + 1) i))|
  have hpt : ∀ w : Fin (k + 1) → Fin n, (if IsCycle B w then cycWt B w else 0) =
      ∑ r : Fin (k + 1), (if IsCycle B w ∧ bwdSet B w = {r} then P w else 0) := by
    intro w
    by_cases hc : IsCycle B w
    · rw [if_pos hc]
      unfold cycWt
      by_cases h1 : (bwdSet B w).card = 1
      · obtain ⟨r0, hr0⟩ := Finset.card_eq_one.1 h1
        rw [if_pos h1, Finset.sum_eq_single r0]
        · simp [hc, hr0, P]
        · intro r _ hr; simp only [hr0, Finset.singleton_inj, Ne.symm hr, and_false, if_false]
        · simp
      · rw [if_neg h1]
        refine (Finset.sum_eq_zero fun r _ => ?_).symm
        rw [if_neg]; rintro ⟨-, h⟩; exact h1 (by rw [h, Finset.card_singleton])
    · rw [if_neg hc]; refine (Finset.sum_eq_zero fun r _ => ?_).symm; simp [hc]
  rw [Finset.sum_congr rfl fun w _ => hpt w, Finset.sum_comm]
  have hr : ∀ r : Fin (k + 1), ∑ w : Fin (k + 1) → Fin n,
      (if IsCycle B w ∧ bwdSet B w = {r} then P w else 0) =
      ∑ w : Fin (k + 1) → Fin n, (if IsCycle B w ∧ bwdSet B w = {Fin.last k} then P w else 0) := by
    intro r
    set d : Fin (k + 1) := r - Fin.last k
    let e : (Fin (k + 1) → Fin n) ≃ (Fin (k + 1) → Fin n) :=
      { toFun := fun w => rotW w d, invFun := fun w i => w (i - d),
        left_inv := fun w => by ext i; simp [rotW], right_inv := fun w => by ext i; simp [rotW] }
    refine Fintype.sum_equiv e _ _ fun w => ?_
    have hP : P (e w) = P w := prod_rotW B w d
    have hb : bwdSet B (e w) = {Fin.last k} ↔ bwdSet B w = {r} := by
      constructor
      · intro h; ext j
        have := mem_bwdSet_rotW (B := B) w d (j - d)
        rw [sub_add_cancel] at this
        rw [← this, show rotW w d = e w from rfl, h, Finset.mem_singleton, Finset.mem_singleton]
        constructor
        · intro hj; rw [← sub_add_cancel j d, hj]; simp [d]
        · intro hj; rw [hj]; simp [d]
      · intro h; ext j
        rw [show e w = rotW w d from rfl, mem_bwdSet_rotW, h, Finset.mem_singleton,
          Finset.mem_singleton]
        constructor
        · intro hj; simp only [d] at hj; rw [← add_right_cancel_iff (a := r - Fin.last k), hj]; abel
        · intro hj; rw [hj]; simp [d]
    simp only [show IsCycle B (e w) ↔ IsCycle B w from isCycle_rotW w d, hb, hP]
  rw [Finset.sum_congr rfl fun r _ => hr r, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring

/-- In a topological order, `N = I - U` has entries `[b_{ab}]₊`. -/
lemma N_eq_pos {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (htop : ∀ v w, 0 < B v w → opos o v < opos o w) (a b : Fin n) :
    (1 - companionAt B o) a b = pos (B (o a) (o b)) := by
  rw [companionAt_N_apply]
  have hpos : ∀ x y, 0 < B (o x) (o y) → x < y := fun x y h => by
    have := htop _ _ h; simp only [opos, Equiv.symm_apply_apply] at this; exact Fin.lt_def.2 this
  split_ifs with hab
  · have : 0 ≤ B (o a) (o b) := by
      by_contra hc
      have := hpos b a (by have := hB (o a) (o b); omega)
      exact absurd hab (not_lt.2 this.le)
    rw [pos, max_eq_left this]
  · have : B (o a) (o b) ≤ 0 := by by_contra hc; exact hab (hpos a b (by omega))
    rw [pos, max_eq_right this]

open Classical in
/-- The summands: a normalized cycle (unique backward location last) in a topological order is a
path `w_0 → w_1 → ⋯ → w_k` together with an arrow `w_0 → w_k`. -/
lemma normWt_eq {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (htop : ∀ v w, 0 < B v w → opos o v < opos o w) {k : ℕ} (hk : 2 ≤ k) (w : Fin (k + 1) → Fin n) :
    (if IsCycle B w ∧ bwdSet B w = {Fin.last k} then ∏ i, |B (w i) (w (finRotate (k + 1) i))| else 0) =
      pos (B (w 0) (w (Fin.last k))) * ∏ t : Fin k, pos (B (w t.castSucc) (w t.succ)) := by
  have hfc : ∀ t : Fin k, finRotate (k + 1) t.castSucc = t.succ := fun t => by
    rw [finRotate_apply, Fin.coeSucc_eq_succ]
  have hfl : finRotate (k + 1) (Fin.last k) = 0 := finRotate_last
  by_cases H : (∀ t : Fin k, 0 < B (w t.castSucc) (w t.succ)) ∧ 0 < B (w 0) (w (Fin.last k))
  · obtain ⟨H1, H2⟩ := H
    have hlast : B (w (Fin.last k)) (w 0) < 0 := by have := hB (w 0) (w (Fin.last k)); omega
    have hmono : StrictMono fun i => opos o (w i) :=
      Fin.strictMono_iff_lt_succ.2 fun t => htop _ _ (H1 t)
    have hcyc : IsCycle B w := by
      refine ⟨by omega, fun i j hij => hmono.injective (by simp only [hij]), fun i => ?_⟩
      refine Fin.lastCases ?_ (fun t => ?_) i
      · rw [hfl]; exact hlast.ne
      · rw [hfc]; exact (H1 t).ne'
    have hbwd : bwdSet B w = {Fin.last k} := by
      ext i
      simp only [bwdSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.lastCases ?_ (fun t => ?_) i
      · rw [hfl]; simp [hlast]
      · rw [hfc]; simp only [Fin.castSucc_ne_last, iff_false, not_lt]; exact (H1 t).le
    have e1 : ∏ t : Fin k, |B (w t.castSucc) (w t.succ)| =
        ∏ t : Fin k, pos (B (w t.castSucc) (w t.succ)) :=
      Finset.prod_congr rfl fun t _ => by rw [abs_of_pos (H1 t), pos, max_eq_left (H1 t).le]
    have e2 : |B (w (Fin.last k)) (w 0)| = pos (B (w 0) (w (Fin.last k))) := by
      rw [abs_of_neg hlast, pos, max_eq_left H2.le]; have := hB (w 0) (w (Fin.last k)); linarith
    rw [if_pos ⟨hcyc, hbwd⟩, Fin.prod_univ_castSucc, hfl]
    simp only [hfc]
    rw [e1, e2, mul_comm]
  · rw [if_neg]
    · push_neg at H
      by_cases h1 : ∀ t : Fin k, 0 < B (w t.castSucc) (w t.succ)
      · rw [pos, max_eq_right (H h1), zero_mul]
      · push_neg at h1
        obtain ⟨t, ht⟩ := h1
        rw [Finset.prod_eq_zero (Finset.mem_univ t) (by rw [pos, max_eq_right ht]), mul_zero]
    · rintro ⟨hcyc, hbwd⟩
      apply H
      refine ⟨fun t => ?_, ?_⟩
      · have hn : t.castSucc ∉ bwdSet B w := by rw [hbwd, Finset.mem_singleton]; exact Fin.castSucc_ne_last t
        simp only [bwdSet, Finset.mem_filter, Finset.mem_univ, true_and, hfc, not_lt] at hn
        have := hcyc.adj t.castSucc; rw [hfc] at this
        exact lt_of_le_of_ne hn (Ne.symm this)
      · have hm : Fin.last k ∈ bwdSet B w := by rw [hbwd]; exact Finset.mem_singleton_self _
        simp only [bwdSet, Finset.mem_filter, Finset.mem_univ, true_and, hfl] at hm
        have := hB (w 0) (w (Fin.last k)); omega

open Classical in
/-- **[Ne, Prop 3.21]** Let `Q` be an acyclic quiver with a linear order `<` of its vertices such that
`v_i < v_j` whenever `v_i → v_j`, and let `U` be the unipotent companion of `(Q, <)`. Then
`M_Q = Σ_{v_i < v_j} b_{v_i v_j}^2 + Σ_O wt(O)`, where `O` runs over the cycles of `K_Q` up to cyclic
shifts and `wt(O) = Π_i |b_{w_i w_{i+1}}|` if `O` has exactly one location `w_i ← w_{i+1}`, `0`
otherwise. A cycle of length `ℓ` (with its direction of traversal) is an injective `w : Fin ℓ → Fin n`
with consecutive vertices joined (`IsCycle`), and its cyclic-shift class has exactly `ℓ` elements, so
the sum over classes is `Σ_ℓ (1/ℓ) Σ_w wt(w)`. -/
theorem neville_prop_3_21 {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (htop : ∀ v w, 0 < B v w → opos o v < opos o w) :
    (markov (companionAt B o) : ℚ) =
      (∑ v, ∑ w, if opos o v < opos o w then (B v w : ℚ) ^ 2 else 0) +
        ∑ ℓ ∈ Finset.range (n + 1), (1 / (ℓ : ℚ)) *
          ∑ w : Fin ℓ → Fin n, if IsCycle B w then (cycWt B w : ℚ) else 0 := by
  have hU : IsUnitri (companionAt B o) := companion_isUnitri _
  set N : Mat n := 1 - companionAt B o with hNdef
  have hNpos : ∀ a b, N a b = pos (B (o a) (o b)) := N_eq_pos hB htop
  -- the `k`-th term of `markov_eq_sum`
  have hterm : ∀ k, 2 ≤ k → ((∑ a, ∑ b, N a b * (N ^ k) a b : ℤ) : ℚ) =
      (1 / ((k + 1 : ℕ) : ℚ)) * ∑ w : Fin (k + 1) → Fin n,
        if IsCycle B w then (cycWt B w : ℚ) else 0 := by
    intro k hk
    have h1 : (∑ a, ∑ b, N a b * (N ^ k) a b : ℤ) = ∑ w : Fin (k + 1) → Fin n,
        pos (B (w 0) (w (Fin.last k))) * ∏ t : Fin k, pos (B (w t.castSucc) (w t.succ)) := by
      rw [sum_pow_paths]
      simp only [hNpos]
      exact Equiv.sum_comp (Equiv.piCongrRight fun _ => o)
        (fun w => pos (B (w 0) (w (Fin.last k))) * ∏ t : Fin k, pos (B (w t.castSucc) (w t.succ)))
    have h2 := sum_cycWt_eq B k
    rw [h1, ← Finset.sum_congr rfl fun w _ => normWt_eq hB htop hk w]
    have h2' : ((∑ w : Fin (k + 1) → Fin n, (if IsCycle B w then cycWt B w else 0) : ℤ) : ℚ) =
        ∑ w : Fin (k + 1) → Fin n, if IsCycle B w then (cycWt B w : ℚ) else 0 := by
      push_cast; refine Finset.sum_congr rfl fun w _ => ?_; split_ifs <;> simp
    rw [← h2', h2]
    push_cast
    field_simp
  -- the `k = 1` term
  have hsq : ((∑ a, ∑ b, N a b * (N ^ 1) a b : ℤ) : ℚ) =
      ∑ v, ∑ w, if opos o v < opos o w then (B v w : ℚ) ^ 2 else 0 := by
    rw [show (∑ v, ∑ w, if opos o v < opos o w then (B v w : ℚ) ^ 2 else 0) =
        ∑ a, ∑ b, if opos o (o a) < opos o (o b) then (B (o a) (o b) : ℚ) ^ 2 else 0 from by
      rw [← Equiv.sum_comp o]; exact Finset.sum_congr rfl fun a _ => (Equiv.sum_comp o _).symm]
    push_cast
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [pow_one, hNdef, companionAt_N_apply]
    simp only [opos, Equiv.symm_apply_apply, ← Fin.lt_def]
    split_ifs <;> push_cast <;> ring
  -- cycles of length `< 3` do not exist
  have hsmall : ∀ ℓ, ℓ < 3 → (∑ w : Fin ℓ → Fin n, if IsCycle B w then (cycWt B w : ℚ) else 0) = 0 :=
    fun ℓ hℓ => Finset.sum_eq_zero fun w _ => by rw [if_neg]; exact fun h => by have := h.three; omega
  have hcyc : ∑ ℓ ∈ Finset.range (n + 1), (1 / (ℓ : ℚ)) *
      (∑ w : Fin ℓ → Fin n, if IsCycle B w then (cycWt B w : ℚ) else 0) =
      ∑ k ∈ Finset.Ico 2 n, (1 / ((k + 1 : ℕ) : ℚ)) *
        (∑ w : Fin (k + 1) → Fin n, if IsCycle B w then (cycWt B w : ℚ) else 0) := by
    rcases lt_or_ge n 2 with hn | hn
    · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
      exact Finset.sum_eq_zero fun ℓ hℓ => by
        rw [hsmall ℓ (by rw [Finset.mem_range] at hℓ; omega), mul_zero]
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (show 0 ≤ 3 by omega)
      (show 3 ≤ n + 1 by omega)]
    rw [Finset.sum_eq_zero (s := Finset.Ico 0 3) fun ℓ hℓ => by
      rw [hsmall ℓ (by rw [Finset.mem_Ico] at hℓ; omega), mul_zero], zero_add]
    exact (Finset.sum_Ico_add' (fun ℓ : ℕ => (1 / (ℓ : ℚ)) *
      ∑ w : Fin ℓ → Fin n, if IsCycle B w then (cycWt B w : ℚ) else 0) 2 n 1).symm
  rw [markov_eq_sum hU, Int.cast_sum, hcyc]
  rcases lt_or_ge n 2 with hn | hn
  · rw [Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega), Finset.sum_empty,
      Finset.sum_empty, add_zero]
    refine (Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => ?_).symm
    rw [if_neg]; have := opos_lt o v; have := opos_lt o w; omega
  rw [Finset.sum_eq_sum_Ico_succ_bot (show 1 < n by omega), hsq]
  congr 1
  exact Finset.sum_congr rfl fun k hk => hterm k (Finset.mem_Ico.1 hk).1

end QuiverMutation.COQ2

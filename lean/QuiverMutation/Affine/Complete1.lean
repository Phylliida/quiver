import QuiverMutation.Affine.Count

/-!
# Completeness of random access

On an affine component (`AffData M δ`), with the shear data of `shearF`:
* `solver_inj`, `coeffF_spec`, `coeffF_bound`: the coefficient system is injective, `coeffF` solves it, and
  the solution satisfies the Cramer cap `cvB`;
* `vvec_decomp`: `v = Σ_i cv_i · row_{emb i}`;
* `rootW_shearWordF`: the word of the shear prefix acts as `x ↦ x + Σ_i e_i (e_{emb i}, x) δ`;
* `raF_isSome`: random access succeeds for `0 ≤ t` (the sorting tail is shorter than its fuel).
-/

namespace QuiverMutation

namespace Affine

open UGFinite

set_option linter.unusedSectionVars false

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {δ : Fin m → ℤ}

lemma emb_injective : Function.Injective (emb : Fin (m - 1) → Fin m) := fun i j h => by
  simp only [emb, Fin.mk.injEq] at h; exact Fin.ext h

lemma emb_range {a : Fin m} (ha : a.val < m - 1) : ∃ i, emb i = a := ⟨⟨a.val, ha⟩, rfl⟩

/-- The coefficient matrix is injective. -/
lemma solver_inj (hA : AffData M δ) (hm : 0 < m) : Inj fun i j : Fin (m - 1) => (M (emb j) (emb i) : ℚ) := by
  intro x hx
  -- clear denominators
  set D : ℕ := ∏ j, (x j).den with hD
  have hDpos : 0 < D := Finset.prod_pos fun j _ => (x j).den_pos
  have hint : ∀ j, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * x j := by
    intro j
    have hd : (x j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    obtain ⟨c, hc⟩ := hd
    refine ⟨(x j).num * c, ?_⟩
    rw [hc]; push_cast
    rw [show ((x j).den : ℚ) * c * x j = c * ((x j).den * x j) by ring, Rat.den_mul_eq_num]; ring
  choose xi hxi using hint
  set z : Fin m → ℤ := fun a => if h : a.val < m - 1 then xi ⟨a.val, h⟩ else 0 with hz
  have hzemb : ∀ i, z (emb i) = xi i := fun i => by simp [hz, emb]
  have hzout : ∀ a : Fin m, a ∉ Set.range (emb : Fin (m - 1) → Fin m) → z a = 0 := by
    intro a ha
    simp only [hz]
    rw [dif_neg]
    intro h; exact ha ⟨⟨a.val, h⟩, rfl⟩
  have hrow : ∀ i, ∑ j, M (emb i) (emb j) * xi j = 0 := by
    intro i
    have h1 := hx i
    have h2 : ((∑ j, M (emb i) (emb j) * xi j : ℤ) : ℚ) = (D : ℚ) * ∑ j, (M (emb j) (emb i) : ℚ) * x j := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hxi j, hA.gcm.symm (emb i) (emb j)]; ring
    rw [h1, mul_zero] at h2
    exact_mod_cast h2
  have hQ : Q M z z = 0 := by
    unfold Q
    rw [← Fintype.sum_of_injective emb emb_injective (fun i => ∑ b, z (emb i) * M (emb i) b * z b) _
      (fun a ha => by simp only [hzout a ha, zero_mul, Finset.sum_const_zero]) (fun i => rfl)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Fintype.sum_of_injective emb emb_injective (fun j => z (emb i) * M (emb i) (emb j) * z (emb j)) _
      (fun a ha => by simp [hzout a ha]) (fun j => rfl)]
    simp only [hzemb]
    rw [show ∑ j, xi i * M (emb i) (emb j) * xi j = xi i * ∑ j, M (emb i) (emb j) * xi j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hrow i, mul_zero]
  have hz0 : z = 0 := by
    by_contra hne
    have := hA.proper z hne ⟨⟨m - 1, by omega⟩, by simp [hz]⟩
    omega
  funext j
  have h1 := congr_fun hz0 (emb j)
  rw [hzemb] at h1
  have h2 := hxi j
  rw [h1] at h2
  simp only [Int.cast_zero, Pi.zero_apply] at h2 ⊢
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  exact (mul_eq_zero.1 h2.symm).resolve_left hD0

lemma coeffF_spec (hA : AffData M δ) (hm : 0 < m) (v : Fin m → ℚ) (i : Fin (m - 1)) :
    ∑ j, (M (emb j) (emb i) : ℚ) * coeffF M v j = v (emb i) :=
  gsolve_spec (m - 1) _ _ (solver_inj hA hm) i

/-- **The decomposition** `v = Σ_i cv_i · row_{emb i}` for a functional killing `δ`. -/
lemma vvec_decomp (hA : AffData M δ) (hm : 0 < m) {v : Fin m → ℚ} (hv : ∑ a, (δ a : ℚ) * v a = 0)
    (a : Fin m) : v a = ∑ i, coeffF M v i * (M (emb i) a : ℚ) := by
  set w : Fin m → ℚ := fun a => ∑ i, coeffF M v i * (M (emb i) a : ℚ) with hw
  have hemb : ∀ j, v (emb j) = w (emb j) := fun j => by
    rw [← coeffF_spec hA hm v j, hw]
    exact Finset.sum_congr rfl fun i _ => by rw [hA.gcm.symm (emb i) (emb j)]; ring
  have hwδ : ∑ a, (δ a : ℚ) * w a = 0 := by
    simp only [hw, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hA.null (emb i)
    have h' : ∑ a, (δ a : ℚ) * (coeffF M v i * (M (emb i) a : ℚ)) =
        coeffF M v i * ((∑ a, M (emb i) a * δ a : ℤ) : ℚ) := by
      push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [h', this]; simp
  by_cases ha : a.val < m - 1
  · obtain ⟨i, rfl⟩ := emb_range ha
    exact hemb i
  · -- the last coordinate, by the level-zero relation
    have hother : ∀ b : Fin m, b ≠ a → v b = w b := by
      intro b hb
      have : b.val < m - 1 := by
        have : b.val ≠ a.val := fun h => hb (Fin.ext h)
        have := b.isLt; have := a.isLt; omega
      obtain ⟨i, rfl⟩ := emb_range this
      exact hemb i
    have hsum : ∑ b, (δ b : ℚ) * (v b - w b) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hv, hwδ, sub_zero]
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [hother b hb, sub_self, mul_zero]) (by simp)] at hsum
    have hδa : (δ a : ℚ) ≠ 0 := by exact_mod_cast (hA.pos a).ne'
    have := (mul_eq_zero.1 hsum).resolve_left hδa
    linarith

lemma gcm_abs_le (hA : AffData M δ) (i j : Fin m) : |M i j| ≤ 2 := by
  by_cases h : i = j
  · subst h; rw [hA.gcm.diag]; norm_num
  · have h1 := hA.gcm.off i j h
    have h2 := neg_two_le hA i j
    rw [abs_le]; constructor <;> linarith

/-- **The coefficients satisfy the Cramer cap.** -/
lemma coeffF_bound (hA : AffData M δ) (hm : 0 < m) {p b : Fin m → ℤ} (hbd : 0 < bdel b δ)
    (i : Fin (m - 1)) : |coeffF M (vvec p b δ) i| ≤ cvB m (bvBound p b δ) := by
  set B := max 2 (bvBound p b δ)
  set N : Matrix (Fin (m - 1)) (Fin (m - 1)) ℤ := fun i j => M (emb j) (emb i)
  set r : Fin (m - 1) → ℤ := fun i => bdel b δ * p (emb i) - lev p δ * b (emb i)
  set x : Fin (m - 1) → ℚ := fun j => (bdel b δ : ℚ) * coeffF M (vvec p b δ) j
  have hbd' : (bdel b δ : ℚ) ≠ 0 := by exact_mod_cast hbd.ne'
  have hx : ∀ i, ∑ j, (N i j : ℚ) * x j = r i := by
    intro i
    have := coeffF_spec hA hm (vvec p b δ) i
    simp only [N, x, r]
    rw [show ∑ j, (M (emb j) (emb i) : ℚ) * ((bdel b δ : ℚ) * coeffF M (vvec p b δ) j) =
      (bdel b δ : ℚ) * ∑ j, (M (emb j) (emb i) : ℚ) * coeffF M (vvec p b δ) j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, this]
    unfold vvec; push_cast; field_simp
  have hNB : ∀ i j, |N i j| ≤ B := fun i j => (gcm_abs_le hA _ _).trans (by
    have : (2 : ℕ) ≤ B := le_max_left _ _; exact_mod_cast this)
  have hrB : ∀ i, |r i| ≤ B := fun i => by
    have h1 : (r i).natAbs ≤ bvBound p b δ :=
      Finset.single_le_sum (f := fun j => (bdel b δ * p j - lev p δ * b j).natAbs)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ (emb i))
    have h2 : bvBound p b δ ≤ B := le_max_right _ _
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1.trans h2
  have hinj : Inj fun i j => (N i j : ℚ) := solver_inj hA hm
  have hc := cramer_bound N hinj r hx hNB hrB i
  have hb1 : (1 : ℚ) ≤ |(bdel b δ : ℚ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hbd.ne'
  have hxi : |coeffF M (vvec p b δ) i| ≤ |x i| := by
    simp only [x, abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) hb1
  refine hxi.trans (hc.trans ?_)
  unfold cvB
  have h1 : (m - 1).factorial ≤ m.factorial := Nat.factorial_le (by omega)
  have h2 : B ^ (m - 1) ≤ B ^ m := Nat.pow_le_pow_right (by have : 2 ≤ B := le_max_left _ _; omega) (by omega)
  exact_mod_cast Nat.mul_le_mul h1 h2

/-! ### The shear prefix as a word -/

/-- `w^k`. -/
def powWord {α : Type*} (w : List α) : ℕ → List α
  | 0 => []
  | k + 1 => w ++ powWord w k

lemma mats_powWord (w : List (Fin m)) : ∀ k, mats M (powWord w k) = mats M w ^ k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [powWord, mats_append, ih, pow_succ']

/-- The word of the shear prefix. -/
def shearWordF (T : Fin m → List (Fin m)) (cv : Fin (m - 1) → ℚ) (t : ℚ) : List (Fin m) :=
  (List.finRange (m - 1)).flatMap fun i =>
    if 0 < round (t * cv i) then powWord (T (emb i)).reverse (round (t * cv i)).toNat
    else powWord (T (emb i)) (-round (t * cv i)).toNat

lemma mats_shearWordF (T : Fin m → List (Fin m)) (cv : Fin (m - 1) → ℚ) (t : ℚ) :
    mats M (shearWordF T cv t) = shearPreF M T cv t := by
  unfold shearWordF shearPreF
  have key : ∀ (l : List (Fin (m - 1))) (acc : EMat (Fin m)),
      l.foldl (fun acc i => acc * (if 0 < round (t * cv i) then
        powSq (mats M (T (emb i)).reverse) (round (t * cv i)).toNat
        else powSq (mats M (T (emb i))) (-round (t * cv i)).toNat)) acc =
      acc * mats M (l.flatMap fun i => if 0 < round (t * cv i) then
        powWord (T (emb i)).reverse (round (t * cv i)).toNat
        else powWord (T (emb i)) (-round (t * cv i)).toNat) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons i l ih =>
      intro acc
      rw [List.foldl_cons, ih, List.flatMap_cons, mats_append, mul_assoc]
      congr 2
      split_ifs <;> rw [powSq_eq, mats_powWord]
  rw [key, one_mul]

lemma rootW_powWord (hA : AffData M δ) {w : List (Fin m)} {u : Fin m → ℤ}
    (hw : ∀ x, rootW M w x = x - Q M u x • δ) : ∀ k x, rootW M (powWord w k) x = x - ((k : ℤ) * Q M u x) • δ := by
  intro k
  induction k with
  | zero => intro x; simp [powWord, rootW]
  | succ k ih =>
    intro x
    rw [powWord, rootW_append, ih, hw, Q_sub_right, Q_smul_right, Q_delta_right hA]
    funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring

lemma rootW_rev_shear (hA : AffData M δ) {w : List (Fin m)} {u : Fin m → ℤ}
    (hw : ∀ x, rootW M w x = x - Q M u x • δ) (x : Fin m → ℤ) : rootW M w.reverse x = x + Q M u x • δ := by
  have h := hw (x + Q M u x • δ)
  rw [Q_add_right, Q_smul_right, Q_delta_right hA, mul_zero, add_zero, add_sub_cancel_right] at h
  calc rootW M w.reverse x = rootW M w.reverse (rootW M w (x + Q M u x • δ)) := by rw [h]
    _ = x + Q M u x • δ := rootW_reverse hA.gcm _ _

lemma rootW_shearWordF (hA : AffData M δ) {T : Fin m → List (Fin m)}
    (hT : ∀ c x, rootW M (T c) x = x - Q M (e c) x • δ) (cv : Fin (m - 1) → ℚ) (t : ℚ) (x : Fin m → ℤ) :
    rootW M (shearWordF T cv t) x = x + (∑ i, round (t * cv i) * Q M (e (emb i)) x) • δ := by
  unfold shearWordF
  have hstep : ∀ i x, rootW M (if 0 < round (t * cv i) then powWord (T (emb i)).reverse (round (t * cv i)).toNat
      else powWord (T (emb i)) (-round (t * cv i)).toNat) x = x + (round (t * cv i) * Q M (e (emb i)) x) • δ := by
    intro i x
    split_ifs with hpos
    · have hrev : ∀ x, rootW M (T (emb i)).reverse x = x - Q M (-e (emb i)) x • δ := fun x => by
        rw [rootW_rev_shear hA (hT (emb i)), Q_neg_left, neg_smul, sub_neg_eq_add]
      rw [rootW_powWord hA hrev, Q_neg_left, Int.toNat_of_nonneg hpos.le]
      funext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · rw [rootW_powWord hA (hT (emb i)), Int.toNat_of_nonneg (by omega)]
      funext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have key : ∀ (l : List (Fin (m - 1))) (x : Fin m → ℤ), rootW M (l.flatMap fun i =>
      if 0 < round (t * cv i) then powWord (T (emb i)).reverse (round (t * cv i)).toNat
      else powWord (T (emb i)) (-round (t * cv i)).toNat) x =
      x + (l.map fun i => round (t * cv i) * Q M (e (emb i)) x).sum • δ := by
    intro l
    induction l with
    | nil => intro x; simp [rootW]
    | cons i l ih =>
      intro x
      rw [List.flatMap_cons, rootW_append, ih, hstep, Q_add_right, Q_smul_right, Q_delta_right hA]
      simp only [List.map_cons, List.sum_cons, mul_zero, add_zero]
      funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [key]
  congr 2

/-! ### The tail after the shear prefix -/

lemma LQ.fst_add (u v : LQ) : (u + v).fst = u.fst + v.fst := by
  rw [← LQ.eta u, ← LQ.eta v, LQ.mk_add]; simp

lemma LQ.fst_zsmul (c : ℤ) (u : LQ) : (c • u).fst = c * u.fst := by
  rw [← LQ.eta u, LQ.mk_zsmul]; simp

lemma vvec_level (p b δ : Fin m → ℤ) (hbd : bdel b δ ≠ 0) : ∑ a, (δ a : ℚ) * vvec p b δ a = 0 := by
  have h1 := evQ_vvec (p := p) (b := b) (δ := δ) δ
  rw [evQ_delta_p, evQ_delta_b] at h1
  have hbd' : (bdel b δ : ℚ) ≠ 0 := by exact_mod_cast hbd
  have : evQ (vvec p b δ) δ = 0 := by rw [h1]; field_simp; ring
  simpa [evQ] using this

lemma evQ_vvec_decomp (hA : AffData M δ) (hm : 0 < m) {p b : Fin m → ℤ} (hbd : bdel b δ ≠ 0)
    (z : Fin m → ℤ) :
    evQ (vvec p b δ) z = ∑ i, coeffF M (vvec p b δ) i * (Q M (e (emb i)) z : ℚ) := by
  unfold evQ
  simp only [Q_e_left]
  rw [show ∑ j, (z j : ℚ) * vvec p b δ j = ∑ j, (z j : ℚ) * ∑ i, coeffF M (vvec p b δ) i * (M (emb i) j : ℚ) from
    Finset.sum_congr rfl fun j _ => by rw [← vvec_decomp hA hm (vvec_level p b δ hbd) j]]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The main part after the shear prefix.** For `z` positive for the transformed functional, the
rounding bounds `b(z) ≤ (m − 1) b(δ)`. -/
lemma tail_b_bound (hA : AffData M δ) (hm : 0 < m) {sd : ShearF m}
    (hT : ∀ c x, rootW M (sd.words c) x = x - Q M (e c) x • δ) {p b : Fin m → ℤ}
    (hbd : 0 < bdel b δ) (t : ℚ) {z : Fin m → ℤ} (hz : z ∈ UGFinite.S M)
    (hpos : 0 < evG (actS (shearPreF M sd.words (coeffF M (vvec p b δ)) t) (Qfam p b δ t)) z) :
    ∑ j, b j * z j ≤ (m - 1 : ℤ) * bdel b δ := by
  set cv := coeffF M (vvec p b δ)
  rw [← mats_shearWordF, actS_mats, evG_playG hA.gcm, rootW_shearWordF hA hT, evG_add, evG_smul] at hpos
  -- the main part is nonnegative
  have hmain : 0 ≤ (evG (Qfam p b δ t) z).fst +
      (∑ i, round (t * cv i) * Q M (e (emb i)) z) * (evG (Qfam p b δ t) δ).fst := by
    rw [← LQ.fst_zsmul, ← LQ.fst_add]
    set u := evG (Qfam p b δ t) z + (∑ i, round (t * cv i) * Q M (e (emb i)) z) • evG (Qfam p b δ t) δ
    rw [← LQ.eta u, lex_pos_iff] at hpos
    rcases hpos with h | ⟨h, -⟩
    · exact h.le
    · exact h.ge
  have hbd' : (0 : ℚ) < bdel b δ := by exact_mod_cast hbd
  have hδ1 : (evG (Qfam p b δ t) δ).fst = -1 := by
    rw [Qfam, evG_lexF, LQ.fst_mk, evQ_qfam, evQ_vvec, evQ_delta_b, evQ_delta_p]
    field_simp; ring
  rw [hδ1, Qfam, evG_lexF, LQ.fst_mk, evQ_qfam, evQ_vvec_decomp hA hm hbd.ne'] at hmain
  -- the error terms
  have hterm : ∀ i, (t * cv i - round (t * cv i)) * (Q M (e (emb i)) z : ℚ) ≤ 1 := by
    intro i
    have h1 := abs_sub_round (t * cv i)
    have h2 : |(Q M (e (emb i)) z : ℚ)| ≤ 2 := by
      have := abs_Q_e_le hA hz.2 (emb i); exact_mod_cast this
    calc (t * cv i - round (t * cv i)) * (Q M (e (emb i)) z : ℚ)
        ≤ |(t * cv i - round (t * cv i)) * (Q M (e (emb i)) z : ℚ)| := le_abs_self _
      _ = |t * cv i - round (t * cv i)| * |(Q M (e (emb i)) z : ℚ)| := abs_mul _ _
      _ ≤ 1 / 2 * 2 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hsum : t * ∑ i, cv i * (Q M (e (emb i)) z : ℚ) +
      (∑ i, round (t * cv i) * Q M (e (emb i)) z : ℤ) * (-1) ≤ (m - 1 : ℚ) := by
    push_cast
    rw [Finset.mul_sum]
    have : ∑ i, t * (cv i * (Q M (e (emb i)) z : ℚ)) + (∑ i, (round (t * cv i) : ℚ) * (Q M (e (emb i)) z : ℚ)) * -1
        = ∑ i, (t * cv i - round (t * cv i)) * (Q M (e (emb i)) z : ℚ) := by
      rw [mul_neg_one, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    calc ∑ i, (t * cv i - round (t * cv i)) * (Q M (e (emb i)) z : ℚ) ≤ ∑ _i : Fin (m - 1), (1 : ℚ) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (m - 1 : ℕ) := by simp
      _ = (m - 1 : ℚ) := by push_cast [Nat.cast_sub (show 1 ≤ m by omega)]; ring
  have hbz : evQ (fun j => (b j : ℚ)) z / bdel b δ ≤ m - 1 := by
    have := hmain; rw [neg_div] at this; linarith
  have hfinal : evQ (fun j => (b j : ℚ)) z ≤ (m - 1 : ℚ) * bdel b δ := by
    rwa [div_le_iff₀ hbd'] at hbz
  have : ((∑ j, b j * z j : ℤ) : ℚ) = evQ (fun j => (b j : ℚ)) z := by
    simp [evQ, mul_comm]
  have h' : ((∑ j, b j * z j : ℤ) : ℚ) ≤ ((m - 1 : ℤ) * bdel b δ : ℤ) := by
    rw [this]; push_cast [Nat.cast_sub (show 1 ≤ m by omega)]; exact hfinal
  exact_mod_cast h'

lemma tailSort_isSome (hA : AffData M δ) :
    ∀ (f : ℕ) (R : Fin m → LQ) (X : EMat (Fin m)), (Nset M R).Finite → (Nset M R).ncard < f →
      (tailSort M R f X).isSome := by
  intro f
  induction f with
  | zero => intro R X _ h; omega
  | succ f ih =>
    intro R X hf hc
    simp only [tailSort]
    rcases hR : firstPos R with _ | a
    · rfl
    · have ha := firstPos_some hR
      have h1 := (Nset_fire_finite_iff hA ha).2 hf
      have h2 := Nset_fire_ncard hA ha hf
      exact ih _ _ h1 (by omega)

lemma b_eval_pos {b : Fin m → ℤ} (hb : ∀ j, 0 < b j) {z : Fin m → ℤ} (hz : z ∈ UGFinite.S M) :
    1 ≤ ∑ j, b j * z j := by
  have := evQ_pos_of_mem hb hz
  have h' : (0 : ℚ) < ((∑ j, b j * z j : ℤ) : ℚ) := by
    have e : ((∑ j, b j * z j : ℤ) : ℚ) = evQ (fun j => (b j : ℚ)) z := by simp [evQ, mul_comm]
    rw [e]; exact this
  have : 0 < ∑ j, b j * z j := by exact_mod_cast h'
  omega

open Classical in
/-- **Count of a set of positive roots with bounded `b`-values.** -/
lemma ncard_le_of_b_bound (hA : AffData M δ) {b : Fin m → ℤ} (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ)
    {N : Set (Fin m → ℤ)} (hN : N ⊆ UGFinite.S M) (L : ℕ) (hL : ∀ z ∈ N, ∑ j, b j * z j ≤ L) :
    N.Finite ∧ N.ncard ≤ classBound m * L := by
  set T := (Fintype.piFinset fun _ : Fin m => Finset.Icc (0 : ℤ) L).filter (fun z => z ∈ N) with hT
  have hNT : N = ↑T := by
    ext z
    simp only [hT, Finset.coe_filter, Fintype.mem_piFinset, Finset.mem_Icc, Set.mem_setOf_eq]
    constructor
    · intro hz
      refine ⟨fun i => ⟨(hN hz).1 i, ?_⟩, hz⟩
      have h1 := hL z hz
      have h2 : z i ≤ ∑ j, b j * z j := by
        calc z i ≤ b i * z i := le_mul_of_one_le_left ((hN hz).1 i) (hb i)
          _ ≤ ∑ j, b j * z j := Finset.single_le_sum (f := fun j => b j * z j)
              (fun j _ => mul_nonneg (hb j).le ((hN hz).1 j)) (Finset.mem_univ i)
      omega
    · exact fun h => h.2
  refine ⟨by rw [hNT]; exact T.finite_toSet, ?_⟩
  rw [hNT, Set.ncard_coe_finset]
  refine card_le_classes_mul hA T (fun v hv => (hN (Finset.mem_filter.1 hv).2).2) L (fun z hz => ?_)
  have hzN := (Finset.mem_filter.1 hz).2
  refine (Finset.card_le_card_of_injOn (t := Finset.Icc 1 L) (fun z' => (∑ j, b j * z' j).toNat)
    (fun z' hz' => ?_) (fun z1 h1 z2 h2 he => ?_)).trans (by simp)
  · obtain ⟨hz'T, hc⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hz')
    have hz'N := (Finset.mem_filter.1 hz'T).2
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have := b_eval_pos hb (hN hz'N)
    have := hL z' hz'N
    constructor <;> omega
  · obtain ⟨h1T, hc1⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h1)
    obtain ⟨h2T, hc2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h2)
    have p1 := b_eval_pos hb (hN (Finset.mem_filter.1 h1T).2)
    have p2 := b_eval_pos hb (hN (Finset.mem_filter.1 h2T).2)
    have heq : ∑ j, b j * z1 j = ∑ j, b j * z2 j := by
      simp only at he; omega
    exact eq_of_cong_of_eval_eq (β := b) (by simpa [bdel] using hbd.ne') (cong_trans hc1 (cong_symm hc2)) heq

/-- **Random access succeeds.** -/
theorem raF_isSome (hA : AffData M δ) (hm : 0 < m) {sd : ShearF m}
    (hT : ∀ c x, rootW M (sd.words c) x = x - Q M (e c) x • δ) {p b : Fin m → ℤ}
    (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ) (t : ℚ) :
    (raF M sd.words (coeffF M (vvec p b δ)) (tailFuelF m (bdel b δ)) t (Qfam p b δ t)).isSome := by
  set R := actS (shearPreF M sd.words (coeffF M (vvec p b δ)) t) (Qfam p b δ t)
  set L := ((m - 1 : ℤ) * bdel b δ).toNat
  have hL : ∀ z ∈ Nset M R, ∑ j, b j * z j ≤ L := by
    intro z hz
    have := tail_b_bound hA hm hT hbd t hz.1 hz.2
    simp only [L]; omega
  obtain ⟨hf, hc⟩ := ncard_le_of_b_bound hA hb hbd (fun z hz => hz.1) L hL
  unfold raF
  refine tailSort_isSome hA _ R _ hf (lt_of_le_of_lt hc ?_)
  unfold tailFuelF
  have : L ≤ m * (bdel b δ).natAbs := by
    simp only [L]
    have h1 : (0 : ℤ) ≤ (m - 1 : ℤ) * bdel b δ := mul_nonneg (by omega) hbd.le
    have h2 : (m - 1 : ℤ) * bdel b δ ≤ (m : ℤ) * (bdel b δ).natAbs := by
      rw [Int.natAbs_of_nonneg hbd.le]; nlinarith
    omega
  have := Nat.mul_le_mul_left (classBound m) this
  nlinarith

end Affine

end QuiverMutation

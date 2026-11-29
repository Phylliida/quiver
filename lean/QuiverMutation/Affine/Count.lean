import QuiverMutation.Affine.Exist

/-!
# Counting roots by classes modulo `δ`

* `cong_trans`, `card_le_classes_mul`: a finite set of norm-2 vectors with at most `K` elements in each class
  modulo `δ` has at most `classBound m · K` elements.
* `descent`: every nonnegative norm-2 vector is `rootW g (e a)`.
* `exists_short_rep`: every nonnegative norm-2 vector is congruent to some `rootW g (e a)` with
  `|g| ≤ classBound m` (the classes reached by words of length `≤ k` stabilize), and such vectors have
  coordinates `≤ 1 + 2 |g|` (`abs_rootW_le`).
-/

namespace QuiverMutation

namespace Affine

open UGFinite

set_option linter.unusedSectionVars false

variable {m : ℕ} {M : Matrix (Fin m) (Fin m) ℤ} {δ : Fin m → ℤ}

lemma cong_refl (u : Fin m → ℤ) : Cong δ u u := ⟨1, 0, one_ne_zero, by simp⟩

lemma cong_trans {u v w : Fin m → ℤ} (h1 : Cong δ u v) (h2 : Cong δ v w) : Cong δ u w := by
  obtain ⟨a, k, ha, h1⟩ := h1
  obtain ⟨a', k', ha', h2⟩ := h2
  refine ⟨a * a', a' * k + a * k', mul_ne_zero ha ha', ?_⟩
  have e : (a * a') • (u - w) = a' • (a • (u - v)) + a • (a' • (v - w)) := by
    funext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [e, h1, h2]
  funext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

open Classical in
/-- **Counting by classes.** -/
theorem card_le_classes_mul (hA : AffData M δ) (T : Finset (Fin m → ℤ)) (hT : ∀ v ∈ T, Q M v v = 2) (K : ℕ)
    (hK : ∀ z ∈ T, (T.filter fun z' => Cong δ z' z).card ≤ K) : T.card ≤ classBound m * K := by
  classical
  -- a largest pairwise incongruent subset
  set F := T.powerset.filter fun R => ∀ u ∈ R, ∀ w ∈ R, u ≠ w → ¬ Cong δ u w
  have hF : (∅ : Finset (Fin m → ℤ)) ∈ F := by simp [F]
  obtain ⟨R, hRF, hRmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, hF⟩
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hRF
  obtain ⟨hRT, hRinc⟩ := hRF
  have hRcard : R.card ≤ classBound m := by
    have := card_classes_le hA R (fun v hv => hT v (hRT hv)) hRinc
    rwa [Fintype.card_fin] at this
  have hcover : T ⊆ R.biUnion fun r => T.filter fun z' => Cong δ z' r := by
    intro z hz
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    by_contra hc
    push Not at hc
    have hzR : z ∉ R := fun h => hc z h hz (cong_refl z)
    have hins : insert z R ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hz hRT, fun u hu w hw huw => ?_⟩
      by_cases huz : u = z
      · subst huz
        have hw' : w ∈ R := (Finset.mem_insert.1 hw).resolve_left (Ne.symm huw)
        exact hc w hw' hz
      · have hu' : u ∈ R := (Finset.mem_insert.1 hu).resolve_left huz
        by_cases hwz : w = z
        · subst hwz; exact fun h => hc u hu' hz (cong_symm h)
        · exact hRinc u hu' w ((Finset.mem_insert.1 hw).resolve_left hwz) huw
    have := hRmax _ hins
    rw [Finset.card_insert_of_notMem hzR] at this
    omega
  calc T.card ≤ (R.biUnion fun r => T.filter fun z' => Cong δ z' r).card := Finset.card_le_card hcover
    _ ≤ ∑ r ∈ R, (T.filter fun z' => Cong δ z' r).card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ R, K := Finset.sum_le_sum fun r hr => hK r (hRT hr)
    _ = R.card * K := by simp
    _ ≤ classBound m * K := Nat.mul_le_mul_right _ hRcard

/-- Within a class, the value of an integer functional `β` with `β(δ) ≠ 0` determines the vector. -/
lemma eq_of_cong_of_eval_eq {β : Fin m → ℤ} (hβ : ∑ i, β i * δ i ≠ 0) {u w : Fin m → ℤ} (h : Cong δ u w)
    (he : ∑ i, β i * u i = ∑ i, β i * w i) : u = w := by
  obtain ⟨a, k, ha, h⟩ := h
  have h1 : ∑ i, β i * (a • (u - w)) i = ∑ i, β i * (k • δ) i := by rw [h]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1
  have h2 : a * (∑ i, β i * u i - ∑ i, β i * w i) = k * ∑ i, β i * δ i := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ i, (a * (β i * u i) - a * (β i * w i)) = ∑ i, β i * (a * (u i - w i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, β i * (k * δ i) := h1
      _ = ∑ i, k * (β i * δ i) := Finset.sum_congr rfl fun i _ => by ring
  rw [he, sub_self, mul_zero] at h2
  have hk : k = 0 := by
    rcases mul_eq_zero.1 h2.symm with h3 | h3
    · exact h3
    · exact absurd h3 hβ
  rw [hk, zero_smul] at h
  exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left ha)

/-! ### Descent -/

lemma Q_self_eq_sum (z : Fin m → ℤ) : Q M z z = ∑ i, z i * Q M (e i) z := by
  simp only [Q_e_left]
  unfold Q
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Descent.** Every nonnegative norm-2 vector is a simple vector moved by a word. -/
theorem descent (hA : AffData M δ) : ∀ (h : ℕ) (z : Fin m → ℤ), z ∈ UGFinite.S M → (∑ i, z i).toNat = h →
    ∃ (g : List (Fin m)) (a : Fin m), z = rootW M g (e a) := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  intro z hz hh
  by_cases hsimple : ∃ a, z = e a
  · obtain ⟨a, rfl⟩ := hsimple; exact ⟨[], a, rfl⟩
  push Not at hsimple
  -- a coordinate with positive pairing
  obtain ⟨i, hi⟩ : ∃ i, 0 < z i * Q M (e i) z := by
    by_contra hc; push Not at hc
    have h1 : Q M z z ≤ 0 := by rw [Q_self_eq_sum]; exact Finset.sum_nonpos fun i _ => hc i
    rw [hz.2] at h1; norm_num at h1
  have hzi : 0 < z i := by
    by_contra hc; push Not at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc (show (0 : ℤ) ≤ Q M (e i) z by
      by_contra hq; push Not at hq; nlinarith [hz.1 i])
    linarith
  have hQ : 0 < Q M (e i) z := by
    by_contra hc; push Not at hc; nlinarith
  obtain ⟨hm, -⟩ := refl_mem_aff hA hz (hsimple i)
  have hsum : ∑ j, UGFinite.refl M i z j = ∑ j, z j - Q M (e i) z := by
    simp only [UGFinite.refl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, e,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hnn : 0 ≤ ∑ j, UGFinite.refl M i z j := Finset.sum_nonneg fun j _ => hm.1 j
  obtain ⟨g, a, hg⟩ := ih (∑ j, UGFinite.refl M i z j).toNat (by omega) _ hm rfl
  refine ⟨i :: g, a, ?_⟩
  simp only [rootW]
  rw [← hg, refl_refl hA.gcm]

lemma descent' (hA : AffData M δ) {z : Fin m → ℤ} (hz : z ∈ UGFinite.S M) :
    ∃ (g : List (Fin m)) (a : Fin m), z = rootW M g (e a) :=
  descent hA _ z hz rfl

/-! ### Short representatives -/

lemma refl_smul' (i : Fin m) (c : ℤ) (x : Fin m → ℤ) :
    UGFinite.refl M i (c • x) = c • UGFinite.refl M i x := by
  unfold UGFinite.refl
  rw [Q_smul_right]
  funext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma refl_sub' (i : Fin m) (x z : Fin m → ℤ) :
    UGFinite.refl M i (x - z) = UGFinite.refl M i x - UGFinite.refl M i z := by
  unfold UGFinite.refl
  rw [Q_sub_right]
  funext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma cong_refl_map (hA : AffData M δ) (i : Fin m) {u w : Fin m → ℤ} (h : Cong δ u w) :
    Cong δ (UGFinite.refl M i u) (UGFinite.refl M i w) := by
  obtain ⟨a, k, ha, h⟩ := h
  refine ⟨a, k, ha, ?_⟩
  rw [← refl_sub', ← refl_smul', h, refl_smul', refl_delta hA]

/-- Words of length `≤ k`. -/
def wordsLe (m : ℕ) : ℕ → Finset (List (Fin m))
  | 0 => {[]}
  | k + 1 => wordsLe m k ∪ (Finset.univ ×ˢ wordsLe m k).image fun p => p.1 :: p.2

lemma mem_wordsLe {k : ℕ} {g : List (Fin m)} : g ∈ wordsLe m k ↔ g.length ≤ k := by
  induction k generalizing g with
  | zero => simp [wordsLe, List.length_eq_zero_iff]
  | succ k ih =>
    simp only [wordsLe, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨⟨i, g'⟩, hg', rfl⟩)
      · rw [ih] at h; omega
      · rw [ih] at hg'; simp; omega
    · intro h
      rcases g with _ | ⟨i, g'⟩
      · left; rw [ih]; simp
      · right; exact ⟨⟨i, g'⟩, by rw [ih]; simp at h; omega, rfl⟩

/-- Congruence as a setoid. -/
def congSetoid (δ : Fin m → ℤ) : Setoid (Fin m → ℤ) := ⟨Cong δ, ⟨cong_refl, cong_symm, cong_trans⟩⟩

lemma Q_eq_of_cong (hA : AffData M δ) {u w : Fin m → ℤ} (h : Cong δ u w) : Q M u u = Q M w w := by
  obtain ⟨a, k, ha, h⟩ := h
  have hu : u = w + (u - w) := by abel
  have h1 : Q M (a • u) (a • u) = Q M (a • w) (a • w) := by
    rw [hu, smul_add, h, Q_add_self hA.gcm]
    simp only [Q_smul_left, Q_smul_right, Q_delta_right hA]
    ring
  rw [Q_smul_left, Q_smul_right, Q_smul_left, Q_smul_right] at h1
  have : a * a ≠ 0 := mul_ne_zero ha ha
  have := mul_left_cancel₀ this (by linarith : a * a * Q M u u = a * a * Q M w w)
  exact this

open Classical in
/-- **Short representatives.** Every nonnegative norm-2 vector is congruent to some `rootW g (e a)` with
`|g| ≤ classBound m`. -/
theorem exists_short_rep (hA : AffData M δ) {z : Fin m → ℤ} (hz : z ∈ UGFinite.S M) :
    ∃ (g : List (Fin m)) (a : Fin m), g.length ≤ classBound m ∧ Cong δ z (rootW M g (e a)) := by
  letI := congSetoid δ
  set C : ℕ → Finset (Quotient (congSetoid δ)) := fun k =>
    (wordsLe m k ×ˢ (Finset.univ : Finset (Fin m))).image fun p => ⟦rootW M p.1 (e p.2)⟧ with hC
  have hmono : ∀ k, C k ⊆ C (k + 1) := fun k x hx => by
    simp only [hC, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hx ⊢
    obtain ⟨⟨g, a⟩, hg, rfl⟩ := hx
    exact ⟨⟨g, a⟩, mem_wordsLe.2 ((mem_wordsLe.1 hg).trans (by omega)), rfl⟩
  have hcard : ∀ k, (C k).card ≤ classBound m := by
    intro k
    set T := (C k).image Quotient.out with hT
    have hinj : Set.InjOn (fun x : Quotient (congSetoid δ) => Quotient.out x)
        ((C k : Finset (Quotient (congSetoid δ))) : Set (Quotient (congSetoid δ))) := fun x _ y _ h => by
      simp only at h
      rw [← Quotient.out_eq x, ← Quotient.out_eq y, h]
    have hTc : T.card = (C k).card := Finset.card_image_of_injOn hinj
    have hnorm : ∀ v ∈ T, Q M v v = 2 := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      simp only [hC, Finset.mem_image] at hx
      obtain ⟨⟨g, a⟩, -, rfl⟩ := hx
      have h1 : Cong δ (Quotient.out (⟦rootW M g (e a)⟧ : Quotient (congSetoid δ))) (rootW M g (e a)) :=
        Quotient.mk_out (s := congSetoid δ) _
      rw [Q_eq_of_cong hA h1, Q_rootW hA.gcm, Q_e_e hA.gcm]
    have hinc : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ Cong δ u v := by
      intro u hu v hv huv hc
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hv
      apply huv
      have : x = y := by rw [← Quotient.out_eq x, ← Quotient.out_eq y]; exact Quotient.sound hc
      rw [this]
    have := card_classes_le hA T hnorm hinc
    rw [Fintype.card_fin, hTc] at this
    unfold classBound; omega
  have hclosed : ∀ k, C (k + 1) = C k → ∀ (g : List (Fin m)) (a : Fin m), ⟦rootW M g (e a)⟧ ∈ C k := by
    intro k hk g a
    induction g with
    | nil =>
      have : ∀ j, (⟦rootW M [] (e a)⟧ : Quotient (congSetoid δ)) ∈ C j := fun j => by
        simp only [hC, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨⟨[], a⟩, mem_wordsLe.2 (by simp), rfl⟩
      exact this k
    | cons i g ih =>
      simp only [hC, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at ih
      obtain ⟨⟨g', a'⟩, hg', he⟩ := ih
      have hcg : Cong δ (rootW M g' (e a')) (rootW M g (e a)) := Quotient.exact he
      rw [← hk]
      simp only [hC, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true]
      refine ⟨⟨i :: g', a'⟩, mem_wordsLe.2 (by simp; exact mem_wordsLe.1 hg'), ?_⟩
      exact Quotient.sound (cong_refl_map hA i hcg)
  have hclaim : ∀ k, (∀ (g : List (Fin m)) (a : Fin m), ⟦rootW M g (e a)⟧ ∈ C k) ∨ k + 1 ≤ (C k).card := by
    intro k
    induction k with
    | zero =>
      rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨a0⟩⟩
      · left; intro g a; exact hm.elim a
      · right
        exact Finset.card_pos.2 ⟨_, Finset.mem_image.2 ⟨⟨[], a0⟩, by simp [mem_wordsLe], rfl⟩⟩
    | succ k ih =>
      rcases ih with h | h
      · left; intro g a; exact hmono k (h g a)
      · by_cases he : C (k + 1) = C k
        · left; rw [he]; exact hclosed k he
        · right
          have hss : C k ⊂ C (k + 1) := Finset.ssubset_iff_subset_ne.2 ⟨hmono k, Ne.symm he⟩
          have := Finset.card_lt_card hss
          omega
  obtain ⟨g, a, rfl⟩ := descent' hA hz
  rcases hclaim (classBound m) with h | h
  · have := h g a
    simp only [hC, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at this
    obtain ⟨⟨g', a'⟩, hg', he⟩ := this
    exact ⟨g', a', mem_wordsLe.1 hg', cong_symm (Quotient.exact he)⟩
  · have := hcard (classBound m); omega

/-- Pairings of a norm-2 vector with simple vectors are in `[−2, 2]`. -/
lemma abs_Q_e_le (hA : AffData M δ) {x : Fin m → ℤ} (hx : Q M x x = 2) (i : Fin m) : |Q M (e i) x| ≤ 2 := by
  have h1 := hA.psd (x - e i)
  have h2 := hA.psd (x + e i)
  rw [Q_sub_self hA.gcm, Q_e_e hA.gcm, hx, Q_symm hA.gcm x] at h1
  rw [Q_add_self hA.gcm, Q_e_e hA.gcm, hx, Q_symm hA.gcm x] at h2
  rw [abs_le]; constructor <;> linarith

/-- **Coordinates of short roots.** -/
lemma abs_rootW_le (hA : AffData M δ) (a : Fin m) :
    ∀ (g : List (Fin m)) (j : Fin m), |rootW M g (e a) j| ≤ 1 + 2 * g.length := by
  intro g
  induction g with
  | nil => intro j; simp [rootW, e, Pi.single_apply]; split_ifs <;> norm_num
  | cons i g ih =>
    intro j
    simp only [rootW, List.length_cons]
    have hn : Q M (rootW M g (e a)) (rootW M g (e a)) = 2 := by rw [Q_rootW hA.gcm, Q_e_e hA.gcm]
    have hb := abs_Q_e_le hA hn i
    have := ih j
    simp only [UGFinite.refl, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
    split_ifs with hji
    · subst hji
      calc |rootW M g (Pi.single a 1) j - Q M (Pi.single j 1) (rootW M g (Pi.single a 1)) * 1|
          ≤ |rootW M g (Pi.single a 1) j| + |Q M (Pi.single j 1) (rootW M g (Pi.single a 1))| := by
            rw [mul_one]; exact abs_sub _ _
        _ ≤ _ := by
            have hb' : |Q M (Pi.single j 1) (rootW M g (Pi.single a 1))| ≤ 2 := hb
            have : |rootW M g (Pi.single a 1) j| ≤ 1 + 2 * g.length := this
            push_cast; linarith
    · rw [mul_zero, sub_zero]
      have : |rootW M g (Pi.single a 1) j| ≤ 1 + 2 * g.length := this
      push_cast; linarith

end Affine

end QuiverMutation

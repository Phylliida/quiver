import QuiverMutation.SkewUG.FastFinS

/-!
# Completeness of the fold of a component (SKEWAFF2)

* `gtOf` facts: the node map of a component is injective with range `c`;
* `subM A c` (the principal submatrix, symmetrizer `subD d c`), `compR A c = (subM A c)ᵀ`; positive
  semidefiniteness and connectivity transfer to `compR` (`psd_compR`, `connS_compR`);
* `posPlay_len_PD`: positive plays on a positive definite component have length `≤ (m+1)^8`;
* `simC_spec`: the PD simulation is a positive play;
* **`foldC_complete`**: on a nonnegative real root `x` with a positive coordinate outside a connected
  component `c` on which `D·A` is positive semidefinite, `foldC` returns `x` minus nonnegative totals on `c`, with
  nonpositive pairings on `c`.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

variable {n : ℕ}

/-! ### The node map of a component -/

section Gt

variable (c : Finset (Fin n))

lemma mem_csOf {j : Fin n} : j ∈ csOf c ↔ j ∈ c := Finset.mem_sort _

lemma gtOf_mem (a : Fin (csOf c).length) : gtOf c a ∈ c := (mem_csOf c).1 (List.get_mem _ _)

lemma gtOf_inj : Function.Injective (gtOf c) := fun a b hab =>
  (List.Nodup.get_inj_iff (Finset.sort_nodup _ _)).1 hab

lemma exists_gtOf {j : Fin n} (hj : j ∈ c) : ∃ a, gtOf c a = j := by
  obtain ⟨a, ha⟩ := List.mem_iff_get.1 ((mem_csOf c).2 hj)
  exact ⟨a, ha⟩

lemma image_gtOf : Finset.univ.image (gtOf c) = c := by
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ gtOf_mem c a, fun hj => exists_gtOf c hj⟩

lemma sum_gtOf {M : Type*} [AddCommMonoid M] (f : Fin n → M) : ∑ a, f (gtOf c a) = ∑ j ∈ c, f j := by
  conv_rhs => rw [← image_gtOf c]
  rw [Finset.sum_image fun a _ b _ hab => gtOf_inj c hab]

lemma card_csOf : (csOf c).length = c.card := Finset.length_sort _

/-- The principal submatrix on `c`. -/
def subM (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin (csOf c).length) (Fin (csOf c).length) ℤ :=
  fun a b => A (gtOf c a) (gtOf c b)

/-- The symmetrizer on `c`. -/
def subD (d : Fin n → ℤ) : Fin (csOf c).length → ℤ := fun a => d (gtOf c a)

lemma compR_eq (A : Matrix (Fin n) (Fin n) ℤ) : compR A c = (subM c A).transpose := rfl

variable {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}

lemma sgcm_subM (h : SGCM A d) : SGCM (subM c A) (subD c d) where
  diag a := h.diag _
  off a b hab := h.off _ _ fun e => hab (gtOf_inj c e)
  pos a := h.pos _
  sym a b := h.sym _ _

lemma sgcm_compR (h : SGCM A d) : SGCM (compR A c) (eT (subD c d)) := sgcm_transpose (sgcm_subM c h)

/-- The extension by zero of a vector on `c`. -/
def extC (z : Fin (csOf c).length → ℤ) : Fin n → ℤ := fun j => ∑ a, if gtOf c a = j then z a else 0

lemma extC_gtOf (z : Fin (csOf c).length → ℤ) (b : Fin (csOf c).length) : extC c z (gtOf c b) = z b := by
  unfold extC
  rw [Finset.sum_eq_single b (fun a _ hab => if_neg fun e => hab (gtOf_inj c e)) (fun h => absurd
    (Finset.mem_univ b) h), if_pos rfl]

lemma extC_out (z : Fin (csOf c).length → ℤ) {j : Fin n} (hj : j ∉ c) : extC c z j = 0 :=
  Finset.sum_eq_zero fun a _ => if_neg fun (e : gtOf c a = j) => hj (e ▸ gtOf_mem c a)

lemma sum_out_eq {M : Type*} [AddCommMonoid M] {f : Fin n → M} (hf : ∀ j, j ∉ c → f j = 0) :
    ∑ j, f j = ∑ a, f (gtOf c a) := by
  rw [sum_gtOf, Finset.sum_subset (Finset.subset_univ c) fun j _ hj => hf j hj]

lemma Q_extC (z : Fin (csOf c).length → ℤ) : Q (DA A d) (extC c z) (extC c z) = Q (DA (subM c A) (subD c d)) z z := by
  unfold Q
  rw [sum_out_eq c (fun i hi => by simp only [extC_out c z hi, zero_mul, Finset.sum_const_zero])]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_out_eq c (fun j hj => by simp only [extC_out c z hj, mul_zero])]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [extC_gtOf, DA, subM, subD]

lemma psd_subM (hpsd : UGStrategy.PSDon (DA A d) c) (z : Fin (csOf c).length → ℤ) :
    0 ≤ Q (DA (subM c A) (subD c d)) z z := by
  rw [← Q_extC]; exact hpsd _ fun j hj => extC_out c z hj

lemma psd_compR (h : SGCM A d) (hpsd : UGStrategy.PSDon (DA A d) c) (z : Fin (csOf c).length → ℤ) :
    0 ≤ Q (DA (compR A c) (eT (subD c d))) z z := by
  have h1 := Q_transpose (A := subM c A) (d := subD c d) z
  have h2 := psd_subM c hpsd (fun i => eT (subD c d) i * z i)
  have h3 := prod_pos_of (sgcm_subM c h)
  rw [compR_eq]
  rw [← h1] at h2
  exact nonneg_of_mul_nonneg_left h2 h3

lemma ne_zero_symm (h : SGCM A d) {i j : Fin n} (hij : A i j ≠ 0) : A j i ≠ 0 := by
  intro h0
  have := h.sym i j
  rw [h0, mul_zero] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 (h.pos i).ne'
  · exact hij h1

lemma connS_compR (h : SGCM A d) (hconn : ConnOn A c) : ConnS (compR A c) := by
  intro a b
  have key : ∀ j, Relation.ReflTransGen (AdjOn A c) (gtOf c a) j → ∀ b, gtOf c b = j →
      Relation.ReflTransGen (fun a b => compR A c a b ≠ 0) a b := by
    intro j hj
    induction hj with
    | refl => intro b hb; rw [gtOf_inj c hb]
    | tail _ hst ih =>
      rename_i k l
      intro b hb
      obtain ⟨b', hb'⟩ := exists_gtOf c hst.1
      refine Relation.ReflTransGen.tail (ih b' hb') ?_
      show A (gtOf c b) (gtOf c b') ≠ 0
      rw [hb, hb']
      exact ne_zero_symm h hst.2.2
  exact key _ (hconn _ (gtOf_mem c a) _ (gtOf_mem c b)) b rfl

end Gt

/-! ### Positive plays on positive definite components -/

section PD

variable {m : ℕ} {R : Matrix (Fin m) (Fin m) ℤ} {e : Fin m → ℤ}

lemma posPlay_len_PD (h : SGCM R e) (hpd : PosDefZ (DA R e)) {q : Fin m → ℤ} {w : List (Fin m)}
    (hw : PosPlay R.transpose q w) : w.length ≤ (m + 1) ^ 8 := by
  have hfin := Spos_finite h hpd
  have hsub : NsetS R q ⊆ Spos R := fun z hz => hz.1
  obtain ⟨-, hlen⟩ := posPlay_ncardS h hw (hfin.subset hsub)
  have h1 : (NsetS R q).ncard ≤ (Spos R).ncard := Set.ncard_le_ncard hsub hfin
  have h2 : (Spos R).ncard ≤ (m + 1) ^ 8 := by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    have := card_leS h hpd hfin.toFinset fun v hv => (Set.Finite.mem_toFinset hfin).1 hv
    simpa only [Fintype.card_fin] using this
  omega

end PD

/-! ### The simulation -/

section Sim

variable (A : Matrix (Fin n) (Fin n) ℤ) (c : Finset (Fin n))

lemma simC_spec : ∀ (f : ℕ) (x : Fin n → ℤ), ∃ w, PosPlay (compR A c).transpose (posC A c x) w ∧
    (simC A c f x).1 = applyC A c w x ∧
    ((simC A c f x).2 = true → ∀ a, posC A c (simC A c f x).1 a ≤ 0) ∧
    ((simC A c f x).2 = false → f ≤ w.length ∧ ∃ a, 0 < posC A c x a) := by
  intro f
  induction f with
  | zero =>
    intro x
    refine ⟨[], trivial, rfl, fun h a => ?_, fun h => ⟨le_rfl, ?_⟩⟩
    · simp only [simC, decide_eq_true_eq] at h; exact h a
    · simp only [simC, decide_eq_false_iff_not] at h
      push Not at h
      exact h
  | succ f ih =>
    intro x
    simp only [simC]
    split
    · rename_i hnone
      refine ⟨[], trivial, rfl, fun _ a => ?_, fun h => absurd h (by simp)⟩
      have := List.find?_eq_none.1 hnone a (List.mem_finRange a)
      simp only [decide_eq_true_eq, not_lt] at this
      exact this
    · rename_i a ha
      have hpos : 0 < posC A c x a := by simpa using List.find?_some ha
      obtain ⟨w, hw, h1, h2, h3⟩ := ih (rr A (gtOf c a) x)
      refine ⟨a :: w, ⟨hpos, ?_⟩, h1, h2, fun hf => ⟨?_, a, hpos⟩⟩
      · rw [← posC_rr]; exact hw
      · simp only [List.length_cons]; have := (h3 hf).1; omega

end Sim

/-! ### Totals of positive plays -/

lemma regG_nonneg {m : ℕ} {N : Matrix (Fin m) (Fin m) ℤ} :
    ∀ (w : List (Fin m)) (q : Fin m → ℤ), PosPlay N q w → ∀ a, 0 ≤ regG N q w a := by
  intro w
  induction w with
  | nil => intro q _ a; simp [regG]
  | cons i w ih =>
    intro q hw a
    rw [regG_cons]
    have h1 := ih _ hw.2 a
    have h2 : 0 ≤ Pi.single (M := fun _ => ℤ) i (q i) a := by
      by_cases hai : a = i
      · subst hai; rw [Pi.single_eq_same]; exact hw.1.le
      · rw [Pi.single_eq_of_ne hai]
    simp only [Pi.add_apply]
    omega


/-! ### Completeness of the fold of a component -/

section FoldC

variable {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}

/-- A path from inside `c` to outside `c` leaves `c` along an edge. -/
lemma exists_exit {S c : Finset (Fin n)} {u v : Fin n} (huv : Relation.ReflTransGen (AdjOn A S) u v)
    (hu : u ∈ c) (hv : v ∉ c) : ∃ k ∈ c, ∃ j, j ∉ c ∧ AdjOn A S k j := by
  induction huv with
  | refl => exact absurd hu hv
  | @tail k l _ hst ih =>
    by_cases hk : k ∈ c
    · exact ⟨k, hk, l, hv, hst⟩
    · exact ih hk

lemma pairC_nonpos_of_zero (h : SGCM A d) {x : Fin n → ℤ} (hx0 : ∀ k, 0 ≤ x k) {i : Fin n} (hi : x i = 0) :
    pairC A x i ≤ 0 := by
  unfold pairC
  refine Finset.sum_nonpos fun j _ => ?_
  by_cases hij : i = j
  · subst hij; rw [hi, mul_zero]
  · exact mul_nonpos_of_nonpos_of_nonneg (h.off i j hij) (hx0 j)

lemma level_eq (c : Finset (Fin n)) (x : Fin n → ℤ) (δ : Fin (csOf c).length → ℤ) :
    ∑ a, δ a * posC A c x a = ∑ j, x j * ∑ a, δ a * A (gtOf c a) j := by
  simp only [posC, pairC, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

lemma level_neg (h : SGCM A d) {c : Finset (Fin n)} {δ : Fin (csOf c).length → ℤ}
    (hnull : ∀ i, ∑ j, compR A c i j * δ j = 0) (hpos : ∀ a, 0 < δ a) {x : Fin n → ℤ}
    (hx0 : ∀ k, 0 ≤ x k) {k j : Fin n} (hk : k ∈ c) (hj : j ∉ c) (hxj : 0 < x j) (hkj : A k j ≠ 0) :
    ∑ a, δ a * posC A c x a < 0 := by
  rw [level_eq]
  have hcoef : ∀ j', ∑ a, δ a * A (gtOf c a) j' ≤ 0 := by
    intro j'
    by_cases hj' : j' ∈ c
    · obtain ⟨b, rfl⟩ := exists_gtOf c hj'
      have := hnull b
      simp only [compR] at this
      rw [← this]
      exact le_of_eq (Finset.sum_congr rfl fun a _ => by ring)
    · exact Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (hpos a).le
        (h.off _ _ fun e => hj' (e ▸ gtOf_mem c a))
  obtain ⟨a0, rfl⟩ := exists_gtOf c hk
  have hneg : A (gtOf c a0) j < 0 := lt_of_le_of_ne (h.off _ _ fun e => hj (e ▸ gtOf_mem c a0)) hkj
  have hcj : ∑ a, δ a * A (gtOf c a) j < 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
    have h1 : ∑ a ∈ Finset.univ.erase a0, δ a * A (gtOf c a) j ≤ 0 :=
      Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos (hpos a).le
        (h.off _ _ fun e => hj (e ▸ gtOf_mem c a))
    have h2 : δ a0 * A (gtOf c a0) j < 0 := mul_neg_of_pos_of_neg (hpos a0) hneg
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h1 : ∑ j' ∈ Finset.univ.erase j, x j' * ∑ a, δ a * A (gtOf c a) j' ≤ 0 :=
    Finset.sum_nonpos fun j' _ => mul_nonpos_of_nonneg_of_nonpos (hx0 j') (hcoef j')
  have h2 : x j * ∑ a, δ a * A (gtOf c a) j < 0 := mul_neg_of_pos_of_neg hxj hcj
  linarith

/-- **Completeness of the fold of a component.** -/
theorem foldC_complete (h : SGCM A d) {c : Finset (Fin n)} (hpsd : UGStrategy.PSDon (DA A d) c)
    (hconn : ConnOn A c) {x : Fin n → ℤ} (hx : IsRR A x) (hx0 : ∀ k, 0 ≤ x k) {y : Fin n} (hy : y ∉ c)
    (hyx : 0 < x y) :
    ∃ t : Fin (csOf c).length → ℤ, (∀ a, 0 ≤ t a) ∧ foldC A c x = some (subTot c x t) ∧
      ∀ a, pairC A (subTot c x t) (gtOf c a) ≤ 0 := by
  obtain ⟨w, hw, h1, h2, h3⟩ := simC_spec A c ((n + 1) ^ 8 + 1) x
  have hspec := applyC_spec A c w x
  unfold foldC
  simp only
  by_cases hr : (simC A c ((n + 1) ^ 8 + 1) x).2 = true
  · rw [if_pos hr]
    refine ⟨regG (compR A c).transpose (posC A c x) w, regG_nonneg w _ hw, by rw [h1, hspec.1], fun a => ?_⟩
    have := h2 hr a
    rw [h1, hspec.1] at this
    exact this
  · rw [if_neg hr]
    have hr' : (simC A c ((n + 1) ^ 8 + 1) x).2 = false := by simpa using hr
    obtain ⟨hlen, a0, ha0⟩ := h3 hr'
    have hm : 0 < (csOf c).length := Nat.lt_of_le_of_lt (Nat.zero_le _) a0.isLt
    have hR := sgcm_compR c h
    have hnpd : ¬ PosDefZ (DA (compR A c) (eT (subD c d))) := by
      intro hpd
      have := posPlay_len_PD hR hpd hw
      have hmn : (csOf c).length ≤ n := by
        rw [card_csOf]; exact (Finset.card_le_univ c).trans (by simp)
      have : ((csOf c).length + 1) ^ 8 ≤ (n + 1) ^ 8 := Nat.pow_le_pow_left (by omega) 8
      omega
    have hpsdR := psd_compR c h hpsd
    obtain ⟨z, hz0, hzQ⟩ : ∃ z, z ≠ 0 ∧ Q (DA (compR A c) (eT (subD c d))) z z = 0 := by
      unfold PosDefZ at hnpd; push Not at hnpd
      obtain ⟨z, hz, hle⟩ := hnpd
      exact ⟨z, hz, le_antisymm hle (hpsdR z)⟩
    have hconnR := connS_compR c h hconn
    obtain ⟨δ, hδpos, hδnull⟩ := exists_null hR hpsdR hconnR hz0 hzQ
    have hAff := AffDataS.of_connected hR hpsdR hconnR hδpos hδnull
    obtain ⟨δ0, c0, hA0, hc0⟩ := hAff.primitive a0
    have hP1 : posC A c (simC A c ((n + 1) ^ 8 + 1) x).1 =
        playG (compR A c).transpose (posC A c x) w := by rw [h1]; exact hspec.2
    have hlev : ∑ a, δ0 a * posC A c (simC A c ((n + 1) ^ 8 + 1) x).1 a < 0 := by
      have e1 : ∑ a, δ0 a * posC A c (simC A c ((n + 1) ^ 8 + 1) x).1 a = ∑ a, δ0 a * posC A c x a := by
        have := evG_play_deltaS hA0.null (posC A c x) w
        rw [← hP1, evG_int, evG_int] at this
        exact this
      rw [e1]
      have hxa0 : 0 < x (gtOf c a0) := by
        rcases (hx0 (gtOf c a0)).lt_or_eq with h' | h'
        · exact h'
        · exact absurd ha0 (not_lt.2 (pairC_nonpos_of_zero h hx0 h'.symm))
      have hS := conn_of_rootS h hx hx0
      have hpath := hS _ (mem_suppZ.2 hxa0.ne') _ (mem_suppZ.2 hyx.ne')
      obtain ⟨k, hk, j, hj, hkj⟩ := exists_exit hpath (gtOf_mem c a0) hy
      have hxj : 0 < x j := lt_of_le_of_ne (hx0 j) (Ne.symm (mem_suppZ.1 hkj.2.1))
      exact level_neg h hA0.null hA0.pos hx0 hk hj hxj hkj.2.2
    obtain ⟨w', hw', hfast⟩ := fastS_complete hA0 hc0 hm hlev
    rw [hfast]
    simp only [Option.map_some]
    have hspec' := applyC_spec A c w' (simC A c ((n + 1) ^ 8 + 1) x).1
    refine ⟨regG (compR A c).transpose (posC A c x) w + regG (compR A c).transpose
      (posC A c (simC A c ((n + 1) ^ 8 + 1) x).1) w', fun a => ?_, ?_, fun a => ?_⟩
    · have := regG_nonneg w _ hw a
      have := regG_nonneg w' _ hw'.1 a
      simp only [Pi.add_apply]; omega
    · rw [← subTot_add, ← hspec.1, ← h1]
    · rw [← subTot_add, ← hspec.1, ← h1, ← hspec'.1]
      have := hspec'.2
      have h4 := hw'.2 a
      rw [← this] at h4
      exact h4

end FoldC


/-! ### Completeness of the fold of the small set -/

section FoldT

variable {A : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}

lemma subTot_apply (c : Finset (Fin n)) (z : Fin n → ℤ) (t : Fin (csOf c).length → ℤ) (j : Fin n) :
    subTot c z t j = z j - ∑ a, t a * UGFinite.e (gtOf c a) j := by
  simp [subTot, Finset.sum_apply]

lemma subTot_out (c : Finset (Fin n)) (z : Fin n → ℤ) (t : Fin (csOf c).length → ℤ) {j : Fin n}
    (hj : j ∉ c) : subTot c z t j = z j := by
  rw [subTot_apply]
  have : ∑ a, t a * UGFinite.e (gtOf c a) j = 0 := Finset.sum_eq_zero fun a _ => by
    rw [e_apply, if_neg fun (e : j = gtOf c a) => hj (e ▸ gtOf_mem c a), mul_zero]
  rw [this, sub_zero]

lemma subTot_le (c : Finset (Fin n)) (z : Fin n → ℤ) {t : Fin (csOf c).length → ℤ} (ht : ∀ a, 0 ≤ t a)
    (j : Fin n) : subTot c z t j ≤ z j := by
  rw [subTot_apply]
  have : 0 ≤ ∑ a, t a * UGFinite.e (gtOf c a) j := Finset.sum_nonneg fun a _ => by
    rw [e_apply]; split_ifs <;> simp [ht a]
  linarith

lemma pairC_subTot (c : Finset (Fin n)) (z : Fin n → ℤ) (t : Fin (csOf c).length → ℤ) (τ : Fin n) :
    pairC A (subTot c z t) τ = pairC A z τ - ∑ a, t a * A τ (gtOf c a) := by
  simp only [pairC, subTot_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show ∑ j, A τ j * (t a * UGFinite.e (gtOf c a) j) = t a * ∑ j, A τ j * UGFinite.e (gtOf c a) j by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, sum_C_e]

lemma psdOn_mono {M : Matrix (Fin n) (Fin n) ℤ} {S S' : Finset (Fin n)} (h : UGStrategy.PSDon M S')
    (hSS : S ⊆ S') : UGStrategy.PSDon M S := fun z hz => h z fun j hj => hz j fun hjS => hj (hSS hjS)

/-- The invariant of the fold of `T`. -/
def FoldInv (A : Matrix (Fin n) (Fin n) ℤ) (T : Finset (Fin n)) (x : Fin n → ℤ) (Pd : Fin n → Prop)
    (z : Fin n → ℤ) : Prop :=
  IsRR A z ∧ (∀ j, 0 ≤ z j) ∧ (∀ j, z j ≤ x j) ∧ (∀ j, j ∉ T → z j = x j) ∧
    ∀ σ ∈ T, Pd σ → ∀ τ ∈ compS A T σ, pairC A z τ ≤ 0

lemma foldT_step (h : SGCM A d) {T : Finset (Fin n)} (hpsd : UGStrategy.PSDon (DA A d) T) {x : Fin n → ℤ}
    {y : Fin n} (hy : y ∉ T) (hyx : 0 < x y) {Pd : Fin n → Prop} {z : Fin n → ℤ} (hz : FoldInv A T x Pd z)
    {σ : Fin n} (hσ : σ ∈ T) :
    ∃ z', foldC A (compS A T σ) z = some z' ∧ FoldInv A T x (fun τ => Pd τ ∨ τ = σ) z' := by
  obtain ⟨hzr, hz0, hzx, hzT, hzp⟩ := hz
  set c := compS A T σ with hc
  have hcT : c ⊆ T := compS_subset hσ
  have hyc : y ∉ c := fun h' => hy (hcT h')
  have hzy : z y = x y := hzT y hy
  obtain ⟨t, ht0, hf, hpair⟩ := foldC_complete h (psdOn_mono hpsd hcT) (connOn_compS h hσ) hzr hz0 hyc
    (by rw [hzy]; exact hyx)
  refine ⟨subTot c z t, hf, ?_, ?_, ?_, ?_, ?_⟩
  · exact (foldC_isRR A h c hf).2 hzr
  · have hr := (foldC_isRR A h c hf).2 hzr
    rcases hr.sign h with h' | h'
    · exact h'
    · have := h' y
      rw [subTot_out c z t hyc, hzy] at this
      omega
  · exact fun j => (subTot_le c z ht0 j).trans (hzx j)
  · intro j hj
    rw [subTot_out c z t fun h' => hj (hcT h')]
    exact hzT j hj
  · intro σ' hσ' hPd τ hτ
    by_cases hcc : compS A T σ' = c
    · rw [hcc] at hτ
      obtain ⟨a, rfl⟩ := exists_gtOf c hτ
      exact hpair a
    · rcases hPd with hPd | rfl
      · rw [pairC_subTot]
        have : ∑ a, t a * A τ (gtOf c a) = 0 := Finset.sum_eq_zero fun a _ => by
          rw [compS_nonadj h hσ hσ' (Ne.symm hcc) (gtOf_mem c a) hτ, mul_zero]
        rw [this, sub_zero]
        exact hzp σ' hσ' hPd τ hτ
      · exact absurd rfl hcc

lemma foldT_list (h : SGCM A d) {T : Finset (Fin n)} (hpsd : UGStrategy.PSDon (DA A d) T) {x : Fin n → ℤ}
    {y : Fin n} (hy : y ∉ T) (hyx : 0 < x y) :
    ∀ (L : List (Fin n)) (Pd : Fin n → Prop) (z : Fin n → ℤ), FoldInv A T x Pd z →
      ∃ z', L.foldl (fun ox σ => ox.bind fun x => if σ ∈ T then foldC A (compS A T σ) x else some x)
        (some z) = some z' ∧ FoldInv A T x (fun τ => Pd τ ∨ τ ∈ L) z' := by
  intro L
  induction L with
  | nil =>
    intro Pd z hz
    refine ⟨z, rfl, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hz
    exact ⟨h1, h2, h3, h4, fun σ hσ hP => h5 σ hσ (by simpa using hP)⟩
  | cons σ L ih =>
    intro Pd z hz
    simp only [List.foldl_cons, Option.bind_some]
    by_cases hσ : σ ∈ T
    · rw [if_pos hσ]
      obtain ⟨z1, hz1, hinv⟩ := foldT_step h hpsd hy hyx hz hσ
      rw [hz1]
      obtain ⟨z', hz', hinv'⟩ := ih _ z1 hinv
      refine ⟨z', hz', ?_⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hinv'
      refine ⟨h1, h2, h3, h4, fun σ' hσ' hP => h5 σ' hσ' ?_⟩
      simp only [List.mem_cons] at hP
      tauto
    · rw [if_neg hσ]
      have hinv : FoldInv A T x (fun τ => Pd τ ∨ τ = σ) z := by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hz
        refine ⟨h1, h2, h3, h4, fun σ' hσ' hP => ?_⟩
        rcases hP with hP | rfl
        · exact h5 σ' hσ' hP
        · exact absurd hσ' hσ
      obtain ⟨z', hz', hinv'⟩ := ih _ z hinv
      refine ⟨z', hz', ?_⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hinv'
      refine ⟨h1, h2, h3, h4, fun σ' hσ' hP => h5 σ' hσ' ?_⟩
      simp only [List.mem_cons] at hP
      tauto

/-- **Completeness of the fold of `T`.** On a nonnegative real root `x` with a positive coordinate outside
`T`, where `D·A` is positive semidefinite on `T`, the fold returns a nonnegative real root `x' ≤ x`, equal to `x`
outside `T`, with nonpositive pairings on `T`. -/
theorem foldT_complete (h : SGCM A d) {T : Finset (Fin n)} (hpsd : UGStrategy.PSDon (DA A d) T)
    {x : Fin n → ℤ} (hx : IsRR A x) (hx0 : ∀ k, 0 ≤ x k) {y : Fin n} (hy : y ∉ T) (hyx : 0 < x y) :
    ∃ x', foldT A T x = some x' ∧ IsRR A x' ∧ (∀ j, 0 ≤ x' j) ∧ (∀ j, x' j ≤ x j) ∧
      (∀ j, j ∉ T → x' j = x j) ∧ ∀ σ ∈ T, pairC A x' σ ≤ 0 := by
  obtain ⟨x', hx', h1, h2, h3, h4, h5⟩ := foldT_list h hpsd hy hyx (List.finRange n) (fun _ => False) x
    ⟨hx, hx0, fun j => le_rfl, fun j _ => rfl, fun σ _ hP => absurd hP (by simp)⟩
  exact ⟨x', hx', h1, h2, h3, h4, fun σ hσ => h5 σ hσ (Or.inr (List.mem_finRange σ)) σ
    (self_mem_compS hσ)⟩

end FoldT

end SkewUG

end QuiverMutation

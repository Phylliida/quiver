import QuiverMutation.SmallCancel.Diagram.Reduce

/-!
# Segments: every inner face has at least 7 corners (diagram layer, part 6)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §1. Along a run of darts of a face whose heads have degree 2, the
face on the other side is constant (`run_rev`). In a reduced diagram with outer face a single dart, such a run of
length `m` has `6m < |r|` (`run_bound`): it is a piece, or it lies on the outer face (`m ≤ 1`); the alternatives
(a cancelling pair, a relator equal to its own inverse up to rotation) are excluded by hypothesis. Covering the
face by windows then gives `7 ≤ corners` (`corners_seven`).
-/

namespace SmallCancel.Diagram

open Equiv

set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E] {A : Type*}

namespace Cyc

variable {D : Type*} [DecidableEq D] [Finite D] {π : Perm D} {x : D} {X : List D}

theorem getElem_pow (h : Cyc π x X) (i : ℕ) (hi : i < (x :: X).length) : (x :: X)[i] = (π ^ i) x :=
  getElem_eq_pow h.chain_last.1 i hi

theorem pow_period (h : Cyc π x X) : (π ^ (X.length + 1)) x = x := by
  have := getElem_eq_pow (l := X ++ [x]) (by simpa using h.2) (X.length + 1) (by simp)
  simp only [List.length_cons, List.getElem_cons_succ] at this
  rw [← this]; simp

theorem pow_inj (h : Cyc π x X) {i j : ℕ} (hi : i < X.length + 1) (hj : j < X.length + 1)
    (hij : (π ^ i) x = (π ^ j) x) : i = j := by
  rw [← h.getElem_pow i (by simpa using hi), ← h.getElem_pow j (by simpa using hj)] at hij
  exact (List.Nodup.getElem_inj_iff h.nodup).1 hij

/-- Rotating a cycle list to start at `π ^ k x`. -/
theorem rotate_pow (h : Cyc π x X) {k : ℕ} (hk : k < X.length + 1) :
    ∃ B, Cyc π ((π ^ k) x) B ∧ (π ^ k) x :: B = (x :: X).rotate k := by
  cases k with
  | zero => exact ⟨X, by simpa using h, by simp⟩
  | succ k =>
    have hk' : k < X.length := by omega
    obtain ⟨y, B', hyB⟩ : ∃ y B', X.drop k = y :: B' := by
      cases hd : X.drop k with
      | nil => simp [List.drop_eq_nil_iff] at hd; omega
      | cons y B' => exact ⟨y, B', rfl⟩
    have hX : X = X.take k ++ y :: B' := by rw [← hyB, List.take_append_drop]
    have hy : y = (π ^ (k + 1)) x := by
      rw [← h.getElem_pow (k + 1) (by simp; omega)]
      simp only [List.getElem_cons_succ]
      have : X[k] = (X.drop k)[0]'(by rw [hyB]; simp) := by simp
      rw [this]; simp [hyB]
    have hc : Cyc π x (X.take k ++ y :: B') := by rw [← hX]; exact h
    refine ⟨B' ++ x :: X.take k, hy ▸ hc.rotate, ?_⟩
    rw [← hy, List.rotate_eq_drop_append_take (by simp; omega)]
    simp [hyB]

end Cyc

/-! ### Runs through vertices of degree two -/

variable {φ : Perm (E × Bool)}

theorem vtx_two {v : E × Bool} (h : deg φ v = 2) :
    (φ * rev : Perm (E × Bool)) ((φ * rev : Perm (E × Bool)) v) = v := by
  classical
  set σ : Perm (E × Bool) := φ * rev
  have hmem : ∀ w, w ∈ cls (Perm.SameCycle.setoid σ) v ↔ σ.SameCycle v w := fun w => mem_cls
  have hσv : σ v ≠ v := by
    intro hv
    have : cls (Perm.SameCycle.setoid σ) v = {v} := by
      ext w; rw [hmem, Finset.mem_singleton]
      constructor
      · intro hw
        obtain ⟨n, rfl⟩ := hw.exists_nat_pow_eq
        clear hw
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hv]
      · rintro rfl; exact Perm.SameCycle.refl _ _
    have h1 : deg φ v = 1 := by unfold deg; rw [this, Finset.card_singleton]
    omega
  have hcls : cls (Perm.SameCycle.setoid σ) v = {v, σ v} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [hmem]
      rcases hw with rfl | rfl
      · exact Perm.SameCycle.refl _ _
      · exact ⟨1, by simp⟩
    · rw [Finset.card_pair (Ne.symm hσv)]; exact h.le
  have h2 : σ (σ v) ∈ cls (Perm.SameCycle.setoid σ) v := (hmem _).2 ⟨2, by rw [zpow_two, Perm.mul_apply]⟩
  rw [hcls, Finset.mem_insert, Finset.mem_singleton] at h2
  rcases h2 with h2 | h2
  · exact h2
  · exact absurd (σ.injective h2) hσv

theorem run_step {e : E × Bool} (h : deg φ (rev e) = 2) : φ (rev (φ e)) = rev e := by
  have := vtx_two h
  simp only [Perm.mul_apply, rev_rev] at this
  exact this

/-- Along a run whose first `m` heads have degree 2, the reversed darts are consecutive. -/
theorem run_rev {e : E × Bool} {m : ℕ} (h : ∀ j < m, deg φ (rev ((φ ^ j) e)) = 2) :
    ∀ j ≤ m, (φ ^ j) (rev ((φ ^ m) e)) = rev ((φ ^ (m - j)) e) := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Perm.mul_apply, ih (by omega)]
    obtain ⟨k, hk⟩ : ∃ k, m - j = k + 1 := ⟨m - j - 1, by omega⟩
    rw [hk, pow_succ', Perm.mul_apply, run_step (h k (by omega)), show m - (j + 1) = k by omega]

/-! ### The bound on runs -/

/-- Hypotheses on the relators (letters version of C′(1/6), symmetrized). -/
structure SCHyp (inv : A → A) (R : Set (List A)) : Prop where
  inv_inv : ∀ a, inv (inv a) = a
  rot : ∀ r ∈ R, ∀ k, r.rotate k ∈ R
  rinv_mem : ∀ r ∈ R, rinv inv r ∈ R
  len : ∀ r ∈ R, 7 ≤ r.length
  c6 : ∀ r ∈ R, ∀ s t, r = s ++ t → (∃ t₁ t₂, s ++ t₁ ∈ R ∧ s ++ t₂ ∈ R ∧ t₁ ≠ t₂) →
    6 * s.length < r.length
  self : ∀ r ∈ R, ¬ (rinv inv r).IsRotated r
  red : ∀ r ∈ R, ∀ (i : ℕ) (h : i + 1 < r.length), r[i + 1] ≠ inv r[i]

/-- The properties of a minimal diagram with outer face a single dart. -/
structure Final (inv : A → A) (R : Set (List A)) (D : Diag E A) : Prop where
  inv' : Inv inv (· ∈ R) D D.o
  outer : Cyc D.φ D.o []
  leaf : ∀ d, ¬ ghost D.φ d → (D.φ * rev : Perm (E × Bool)) d ≠ d
  red : ∀ a X Y, Cyc D.φ a X → Cyc D.φ (rev a) Y → ¬ D.φ.SameCycle a (rev a) →
    ¬ D.φ.SameCycle D.o a → ¬ D.φ.SameCycle D.o (rev a) → ¬ ghost D.φ a →
    Y.map D.lab ≠ rinv inv (X.map D.lab)

theorem rinv_rinv {inv : A → A} (h : ∀ a, inv (inv a) = a) (l : List A) : rinv inv (rinv inv l) = l := by
  simp [rinv, List.map_reverse, Function.comp_def, h]

theorem IsRotated.rinv {inv : A → A} {l l' : List A} (h : l.IsRotated l') :
    (rinv inv l).IsRotated (rinv inv l') :=
  (h.map inv).reverse

theorem getElem_rinv {inv : A → A} (l : List A) (j : ℕ) (hj : j < (rinv inv l).length) :
    (rinv inv l)[j] = inv (l[l.length - 1 - j]'(by simp [length_rinv] at hj; omega)) := by
  simp [rinv, List.getElem_reverse]

theorem rev_injective : Function.Injective (rev : E × Bool → E × Bool) := rev.injective

theorem run_bound {inv : A → A} {R : Set (List A)} (hR : SCHyp inv R) {D : Diag E A} (hD : Final inv R D)
    {e : E × Bool} {F : List (E × Bool)} (hF : Cyc D.φ e F) (hl : ¬ ghost D.φ e)
    (ho : ¬ D.φ.SameCycle D.o e) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ F.length + 1)
    (hrun : ∀ j < m - 1, deg D.φ (rev ((D.φ ^ j) e)) = 2) : 6 * m < F.length + 1 := by
  set φ := D.φ
  set lab := D.lab
  have hlabrev : ∀ d, lab (rev d) = inv (lab d) := hD.inv'.2.1
  have hr1 : (e :: F).map lab ∈ R := hD.inv'.2.2 e F hF hl ho ho
  have hn7 : 7 ≤ F.length + 1 := by simpa using hR.len _ hr1
  set g₀ := rev ((φ ^ (m - 1)) e) with hg₀
  have hrr := run_rev hrun
  obtain ⟨G, hG⟩ := exists_cyc φ g₀
  have hlive : ∀ k, ¬ ghost φ ((φ ^ k) e) := fun k h =>
    hl ((ghost_comp (compSetoid_of_sameCycle (⟨k, by simp⟩ : φ.SameCycle e ((φ ^ k) e)))).2 h)
  have hg₀l : ¬ ghost φ g₀ := fun h => hlive (m - 1) ((ghost_iff_rev _).2 h)
  by_cases hgo : φ.SameCycle D.o g₀
  · -- the run lies on the outer face
    have hgo' : g₀ = D.o := by
      have := (hD.outer.sameCycle_iff).1 hgo; simpa [eq_comm] using this
    by_contra hcon
    have hm2 : 2 ≤ m := by omega
    have h1 := hrr 1 (by omega)
    have h2 : φ g₀ = g₀ := by rw [hgo']; exact hD.outer.apply_self
    rw [hg₀] at h2
    rw [pow_one, h2] at h1
    have := hF.pow_inj (i := m - 1) (j := m - 1 - 1) (by omega) (by omega) (rev_injective h1)
    omega
  · have hr2 : (g₀ :: G).map lab ∈ R := hD.inv'.2.2 g₀ G hG hg₀l hgo hgo
    have hGm : m ≤ G.length + 1 := by
      by_contra hcon
      have h1 := hrr (G.length + 1) (by omega)
      rw [hG.pow_period] at h1
      have := hF.pow_inj (i := m - 1) (j := m - 1 - (G.length + 1)) (by omega) (by omega)
        (rev_injective h1)
      omega
    set s := (List.range m).map fun j => lab ((φ ^ j) e) with hs
    have hslen : s.length = m := by simp [hs]
    have hs1 : (e :: F).map lab = s ++ ((e :: F).map lab).drop m := by
      conv_lhs => rw [← List.take_append_drop m ((e :: F).map lab)]
      congr 1
      apply List.ext_getElem (by simp [hs]; omega)
      intro j h1 h2
      simp only [List.getElem_take, List.getElem_map, hs, List.getElem_range]
      rw [hF.getElem_pow]
    have hs2 : (g₀ :: G).map lab = rinv inv s ++ ((g₀ :: G).map lab).drop m := by
      conv_lhs => rw [← List.take_append_drop m ((g₀ :: G).map lab)]
      congr 1
      apply List.ext_getElem (by simp [length_rinv, hslen]; omega)
      intro j h1 h2
      simp only [List.getElem_take, List.getElem_map]
      rw [hG.getElem_pow, hrr j (by simp at h1; omega), getElem_rinv, hlabrev]
      simp only [hs, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    set t₁ := ((e :: F).map lab).drop m
    set t₂ := ((g₀ :: G).map lab).drop m
    have hr3 : s ++ rinv inv t₂ ∈ R := by
      have h := hR.rinv_mem _ hr2
      rw [hs2, rinv_append, rinv_rinv hR.inv_inv] at h
      have := hR.rot _ h (rinv inv t₂).length
      rwa [List.rotate_append_length_eq] at this
    by_cases heq : t₁ = rinv inv t₂
    · exfalso
      by_cases hfg : φ.SameCycle e g₀
      · -- a relator equal to its inverse up to rotation
        apply hR.self _ hr1
        have hrot : (g₀ :: G).IsRotated (e :: F) := hF.isRotated_of_mem ((hF.sameCycle_iff).1 hfg) hG
        have h1 : (rinv inv ((e :: F).map lab)).IsRotated ((g₀ :: G).map lab) := by
          rw [hs1, heq, rinv_append, rinv_rinv hR.inv_inv, hs2]
          exact List.isRotated_append
        exact h1.trans (hrot.map lab)
      · -- a cancelling pair along the edge of `e`
        have hre : (φ ^ (m - 1)) g₀ = rev e := by rw [hrr (m - 1) le_rfl]; simp
        obtain ⟨B, hB, hBe⟩ := hG.rotate_pow (k := m - 1) (by omega)
        rw [hre] at hB hBe
        have hrg : φ.SameCycle (rev e) g₀ := by
          rw [← hre]; exact Perm.sameCycle_pow_left.2 (Perm.SameCycle.refl _ _)
        have hne : ¬ φ.SameCycle e (rev e) := fun h => hfg (h.trans hrg)
        have hor : ¬ φ.SameCycle D.o (rev e) := fun h => hgo (h.trans hrg)
        apply hD.red e F B hF hB hne ho hor hl
        -- compute both readings
        obtain ⟨s₀, s', hs'⟩ : ∃ s₀ s', s = s₀ :: s' := by
          cases hsc : s with
          | nil => rw [hsc] at hslen; simp at hslen; omega
          | cons s₀ s' => exact ⟨s₀, s', rfl⟩
        have hF' : F.map lab = s' ++ t₁ := by
          have := hs1; rw [hs'] at this
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at this
          exact this.2
        have hB' : B.map lab = t₂ ++ rinv inv s' := by
          have h := congrArg (List.map lab) hBe
          rw [List.map_cons, List.map_rotate, hs2, hs'] at h
          have hlen' : (rinv inv s').length = m - 1 := by
            rw [length_rinv]; rw [hs'] at hslen; simp at hslen; omega
          rw [show rinv inv (s₀ :: s') = rinv inv s' ++ [inv s₀] by simp [rinv], List.append_assoc,
            ← hlen', List.rotate_append_length_eq] at h
          simp only [List.singleton_append, List.cons_append, List.cons.injEq] at h
          exact h.2
        rw [hB', hF', rinv_append, heq, rinv_rinv hR.inv_inv]
    · have := hR.c6 _ hr1 s t₁ hs1 ⟨t₁, rinv inv t₂, hs1 ▸ hr1, hr3, heq⟩
      simpa [hslen] using this

/-! ### Counting corners -/

theorem sum_shift_periodic {n : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f (i + n) = f i) :
    ∀ j, ∑ i ∈ Finset.range n, f (i + j) = ∑ i ∈ Finset.range n, f i := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := Finset.sum_range_succ (fun i => f (i + j)) n
    have h2 := Finset.sum_range_succ' (fun i => f (i + j)) n
    simp only [zero_add] at h2
    have h3 : f (n + j) = f j := by rw [add_comm]; exact hf j
    rw [← ih]
    have : ∑ i ∈ Finset.range n, f (i + (j + 1)) = ∑ i ∈ Finset.range n, f (i + 1 + j) :=
      Finset.sum_congr rfl fun i _ => by congr 1; omega
    rw [this]
    omega

open Classical in
/-- **Every inner face of a minimal diagram has at least 7 corners.** -/
theorem corners_seven {inv : A → A} {R : Set (List A)} (hR : SCHyp inv R) {D : Diag E A}
    (hD : Final inv R D) {z : E × Bool} (hz : ¬ ghost D.φ z) (hzo : ¬ D.φ.SameCycle D.o z) :
    7 ≤ corners D.φ z := by
  set φ := D.φ
  obtain ⟨F, hF⟩ := exists_cyc φ z
  set n := F.length + 1 with hn
  have hn7 : 7 ≤ n := by
    have := hR.len _ (hD.inv'.2.2 z F hF hz hzo hzo); simp at this; omega
  set W := (n - 1) / 6 with hW
  have hW1 : 1 ≤ W := by omega
  have hW6 : 6 * W < n := by omega
  have hWn : n ≤ 6 * (W + 1) := by omega
  set P : ℕ → Prop := fun i => 3 ≤ deg φ (rev ((φ ^ i) z)) with hP
  have hlive : ∀ k, ¬ ghost φ ((φ ^ k) z) := fun k h =>
    hz ((ghost_comp (compSetoid_of_sameCycle (⟨k, by simp⟩ : φ.SameCycle z ((φ ^ k) z)))).2 h)
  -- every window of `W` consecutive darts contains a corner
  have hwin : ∀ i < n, ∃ j < W, P (i + j) := by
    intro i hi
    by_contra hcon
    push_neg at hcon
    obtain ⟨B, hB, hBe⟩ := hF.rotate_pow (k := i) hi
    have hBlen : B.length = F.length := by
      have := congrArg List.length hBe; simpa using this
    have hpow : ∀ j, (φ ^ j) ((φ ^ i) z) = (φ ^ (i + j)) z := by
      intro j; rw [← Perm.mul_apply, ← pow_add, add_comm]
    have hrun : ∀ j < W + 1 - 1, deg φ (rev ((φ ^ j) ((φ ^ i) z))) = 2 := by
      intro j hj
      rw [hpow]
      have h2 : 2 ≤ deg φ (rev ((φ ^ (i + j)) z)) :=
        two_le_deg (hD.leaf _ (fun h => hlive (i + j) ((ghost_iff_rev _).2 h)))
      have h3 := hcon j (by omega)
      simp only [hP, not_le] at h3
      omega
    have hzi : φ.SameCycle z ((φ ^ i) z) := ⟨i, by simp⟩
    have := run_bound hR hD hB (hlive i) (fun h => hzo (h.trans hzi.symm)) (m := W + 1) (by omega)
      (by omega) hrun
    omega
  -- `corners` counts the positions of the corners
  have hcls : cls (Perm.SameCycle.setoid φ) z = (Finset.range n).image fun i => (φ ^ i) z := by
    ext w
    rw [mem_cls, Finset.mem_image]
    show φ.SameCycle z w ↔ _
    rw [hF.sameCycle_iff, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, ?_, (hF.getElem_pow i hi).symm⟩
      rw [Finset.mem_range]; simp only [List.length_cons] at hi; omega
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      have hi' : i < (z :: F).length := by simp only [List.length_cons]; omega
      exact ⟨i, hi', hF.getElem_pow i hi'⟩
  have hK : corners φ z = ((Finset.range n).filter P).card := by
    unfold corners
    rw [hcls, Finset.filter_image, Finset.card_image_of_injOn]
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
    exact hF.pow_inj hi.1 hj.1 hij
  -- double counting
  have hper : ∀ i, (if P (i + n) then 1 else 0) = (if P i then 1 else 0) := by
    intro i
    simp only [hP]
    rw [pow_add, Perm.mul_apply, hF.pow_period]
  have hcount : n ≤ W * ((Finset.range n).filter P).card := by
    calc n = ∑ _i ∈ Finset.range n, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range W, if P (i + j) then 1 else 0 := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨j, hj, hPj⟩ := hwin i (Finset.mem_range.1 hi)
          exact le_trans (by simp [hPj]) (Finset.single_le_sum (f := fun j => if P (i + j) then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj))
      _ = ∑ j ∈ Finset.range W, ∑ i ∈ Finset.range n, if P (i + j) then 1 else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.range W, ∑ i ∈ Finset.range n, if P i then 1 else 0 :=
          Finset.sum_congr rfl fun j _ =>
            sum_shift_periodic (f := fun i => if P i then 1 else 0) hper j
      _ = W * ((Finset.range n).filter P).card := by
          rw [Finset.sum_const, Finset.card_range, ← Finset.sum_filter, Finset.sum_const]
          simp only [smul_eq_mul, mul_one]
  rw [hK]
  by_contra hlt
  push_neg at hlt
  have : W * ((Finset.range n).filter P).card ≤ W * 6 := Nat.mul_le_mul_left _ (by omega)
  omega

end SmallCancel.Diagram

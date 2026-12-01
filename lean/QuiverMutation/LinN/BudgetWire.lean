import QuiverMutation.LinN.GroupsN
import QuiverMutation.LinN.Budget
import QuiverMutation.LinN.Geometric

/-!
# Theorem N, n⁵ part §6: the discounted budget along a group, and the count of one position (abstract)

`docs/lean-ug/LINN-BLUEPRINT.md`, assembly step F. On top of the group data of `GroupsN.lean`:

* `BudData`: the discount `Q = Q_ℓ` (positive, nondecreasing, constant off the exceptional steps `Ex`) and, for each
  completed reset `R`, the potential `U R t = U_{K_R}(γ_ℓ(t))` with the three facts of reduce-n-power Lemmas
  4.1–4.3: `U R R ≤ 9240 T_j(R)` for a charge position `j` (`UK_end_le`), `U/Q` pays `a/Q` at each firing at a
  member of `K R` on the validity interval (`UK_step`, `disc_step`, the exceptional discounts), `U ≥ 0` there
  (`UK_ge`).
* `tail`: for resets of one group charged to `j`, `Σ_{r>k} T_j(R_r)/Q(R_r) ≤ 9240 T_j(R_k)/Q(R_k)` (n⁵ (6.1)),
  through `disc_telescope`;
* `good_count`: the good resets of a group charged to `j` number `≤ 300000(1 + log₂ M_G + q_G)` (n⁵ (6.3), via
  `geometric_count'`);
* `resets_pos`: `|Rs_ℓ| ≤ (10|ι|+10)·#segments + 300000 Σ_G Σ_j (1 + log₂ M_G + q_G)`;
* `sum_qG`: `Σ_G q_G ≤ |ι| log₂(Q(T)/Q(0))` (n⁵ Lemma 4.3).
-/

namespace QuiverMutation.LinN

open Finset Lin28

set_option linter.unusedSectionVars false

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] {C : RunCore ι α} {ℓ : ι} {D : Resets C ℓ}

namespace SegData

variable (S : SegData C ℓ D)

/-- `T_j(R)`: the total firing amplitude at `j` in the phase of `R`. -/
def Tj (j : ι) (R : ℕ) : ℤ := ampSum S.fired S.amp j (D.st R) R

lemma Tj_pos {R : ℕ} (hR : R ∈ D.Rs) {j : ι} (hj : j ∈ D.K R) : 1 ≤ S.Tj j R := by
  obtain ⟨x, h1, h2, h3⟩ := S.pat_fired R hR j hj
  have hRT := D.le_T R hR
  have h0 : ∀ z ∈ Ico (D.st R) R, 0 ≤ (if S.fired z = some j then S.amp z else 0) := by
    intro z hz; split_ifs with hf
    · exact (S.amp_pos z (by have := (mem_Ico.1 hz).2; omega) j hf).le
    · exact le_rfl
  have := single_le_sum h0 (mem_Ico.2 ⟨h1, h2⟩)
  simp only [h3, if_true] at this
  have := S.amp_pos x (by omega) j h3
  unfold Tj ampSum; omega

open Classical in
/-- The charge position of a reset: a member of its pattern with the largest phase amplitude. -/
noncomputable def charge (R : ℕ) : ι :=
  if h : (D.K R).Nonempty then Classical.choose ((D.K R).exists_max_image (S.Tj · R) h) else ℓ

lemma charge_spec {R : ℕ} (hR : R ∈ D.Rs) : S.charge R ∈ D.K R ∧ ∀ i ∈ D.K R, S.Tj i R ≤ S.Tj (S.charge R) R := by
  classical
  have h := D.K_ne R hR
  unfold charge; rw [dif_pos h]
  exact Classical.choose_spec ((D.K R).exists_max_image (S.Tj · R) h)

open Classical in
/-- A *good* reset of group `G`: every pattern member has phase amplitude `≤ 4⁹ ⌊M_G⌋`. -/
def Good (G : Option ℕ) (R : ℕ) : Prop := ∀ v ∈ D.K R, S.Tj v R ≤ 4 ^ 9 * S.Mint G

open Classical in
/-- The good resets of group `G` charged to `j`. -/
noncomputable def goodj (G : Option ℕ) (j : ι) : Finset ℕ :=
  (D.mem G).filter fun R => S.charge R = j ∧ S.Good G R

end SegData

/-- The discount and the witness budgets of the tracked position. -/
structure BudData (C : RunCore ι α) (ℓ : ι) (D : Resets C ℓ) (S : SegData C ℓ D) where
  Q : ℕ → ℝ
  Q_pos : ∀ t, 0 < Q t
  Q_mono : ∀ t, Q t ≤ Q (t + 1)
  Q_quiet : ∀ t, t ∉ S.Ex → Q (t + 1) = Q t
  U : ℕ → ℕ → ℝ
  U_end : ∀ R ∈ D.Rs, ∀ j ∈ D.K R, (∀ i ∈ D.K R, S.Tj i R ≤ S.Tj j R) → U R R ≤ 9240 * S.Tj j R
  U_step : ∀ R ∈ D.Rs, ∀ j ∈ D.K R, ∀ t, R ≤ t → t < C.T →
    (∀ i ∈ D.K R, C.g t i = C.g (D.st R) i ∧ C.g (t + 1) i = C.g (D.st R) i ∧
      C.bin (C.g t i) < C.bin (C.g t ℓ) ∧ C.bin (C.g (t + 1) i) < C.bin (C.g (t + 1) ℓ)) →
    U R (t + 1) / Q (t + 1) + (if S.fired t = some j then (S.amp t : ℝ) else 0) / Q (t + 1) ≤ U R t / Q t
  U_nonneg : ∀ R ∈ D.Rs, ∀ t, R ≤ t → t ≤ C.T →
    (∀ i ∈ D.K R, C.g t i = C.g (D.st R) i ∧ C.bin (C.g t i) < C.bin (C.g t ℓ)) → 0 ≤ U R t

namespace BudData

variable {S : SegData C ℓ D} (B : BudData C ℓ D S)

lemma Q_le {t t' : ℕ} (h : t ≤ t') : B.Q t ≤ B.Q t' := monotone_nat_of_le_succ B.Q_mono h

/-- `Q` is constant on a completed phase. -/
lemma Q_phase {R : ℕ} (hR : R ∈ D.Rs) : ∀ x, D.st R ≤ x → x ≤ R → B.Q x = B.Q R := by
  have key : ∀ x, D.st R ≤ x → x ≤ R → B.Q x = B.Q (D.st R) := by
    intro x h1 h2
    induction x, h1 using Nat.le_induction with
    | base => rfl
    | succ x hx ih =>
      rw [B.Q_quiet x (fun hEx => S.Ex_phase R hR x hEx ⟨hx, by omega⟩), ih (by omega)]
  intro x h1 h2
  rw [key x h1 h2, key R (D.st_lt R hR).le le_rfl]

/-- The phase amplitude at `j`, discounted. -/
lemma phase_disc {R : ℕ} (hR : R ∈ D.Rs) (j : ι) :
    (S.Tj j R : ℝ) / B.Q R = ∑ x ∈ Ico (D.st R) R, (if S.fired x = some j then (S.amp x : ℝ) else 0) / B.Q (x + 1) := by
  unfold SegData.Tj ampSum
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun x hx => ?_
  rw [B.Q_phase hR (x + 1) (by have := (mem_Ico.1 hx).1; omega) (by have := (mem_Ico.1 hx).2; omega)]

/-- **The tail inequality** (n⁵ (6.1)): for resets of a group all charged to `j` (enumerated chronologically),
`Σ_{r>k} T_j(R_r)/Q(R_r) ≤ 9240 T_j(R_k)/Q(R_k)`. -/
theorem tail {G : Option ℕ} (hG : G ∈ D.grps) {A : Finset ℕ} (hA : A ⊆ D.mem G) {j : ι}
    (hj : ∀ R ∈ A, j ∈ D.K R ∧ ∀ i ∈ D.K R, S.Tj i R ≤ S.Tj j R) {k : ℕ} (hk : k < A.card) :
    ∑ r ∈ Ico (k + 1) A.card, (S.Tj j (enum A r) : ℝ) / B.Q (enum A r) ≤
      9240 * ((S.Tj j (enum A k) : ℝ) / B.Q (enum A k)) := by
  classical
  set R := enum A k with hRdef
  have hRA : R ∈ A := enum_mem hk
  have hRm := hA hRA
  have hRs := (D.mem_iff.1 hRm).1
  have hRt := D.le_tG hRm
  have htf := D.tG_le_fail hRm
  have htT := D.tG_le_T hG
  set a : ℕ → ℝ := fun x => if S.fired x = some j then (S.amp x : ℝ) else 0 with ha
  have ha0 : ∀ x, x < C.T → 0 ≤ a x / B.Q (x + 1) := by
    intro x hx
    refine div_nonneg ?_ (B.Q_pos _).le
    simp only [ha]; split_ifs with hf
    · exact_mod_cast (S.amp_pos x hx j hf).le
    · exact le_rfl
  -- the later phases are disjoint and inside `[R, t_G)`
  have hph : ∀ r ∈ Ico (k + 1) A.card, Ico (D.st (enum A r)) (enum A r) ⊆ Ico R (D.tG G) := by
    intro r hr
    obtain ⟨h1, h2⟩ := mem_Ico.1 hr
    have hm := hA (enum_mem h2)
    have hs := (D.mem_iff.1 hm).1
    have hlt : R < enum A r := enum_lt (by omega) h2
    have := D.disj R hRs _ hs hlt
    have := D.le_tG hm
    intro x hx; rw [mem_Ico] at hx ⊢; omega
  have hdisj : ∀ r ∈ Ico (k + 1) A.card, ∀ r' ∈ Ico (k + 1) A.card, r ≠ r' →
      Disjoint (Ico (D.st (enum A r)) (enum A r)) (Ico (D.st (enum A r')) (enum A r')) := by
    intro r hr r' hr' hne
    have hr2 := (mem_Ico.1 hr).2
    have hr2' := (mem_Ico.1 hr').2
    have hs := (D.mem_iff.1 (hA (enum_mem hr2))).1
    have hs' := (D.mem_iff.1 (hA (enum_mem hr2'))).1
    rw [disjoint_left]
    intro x hx hx'
    rw [mem_Ico] at hx hx'
    rcases lt_or_gt_of_ne hne with h | h
    · have := D.disj _ hs _ hs' (enum_lt h hr2'); omega
    · have := D.disj _ hs' _ hs (enum_lt h hr2); omega
  calc ∑ r ∈ Ico (k + 1) A.card, (S.Tj j (enum A r) : ℝ) / B.Q (enum A r)
      = ∑ r ∈ Ico (k + 1) A.card, ∑ x ∈ Ico (D.st (enum A r)) (enum A r), a x / B.Q (x + 1) :=
        sum_congr rfl fun r hr =>
          B.phase_disc (D.mem_iff.1 (hA (enum_mem (mem_Ico.1 hr).2))).1 j
    _ = ∑ x ∈ (Ico (k + 1) A.card).biUnion (fun r => Ico (D.st (enum A r)) (enum A r)), a x / B.Q (x + 1) :=
        (sum_biUnion hdisj).symm
    _ ≤ ∑ x ∈ Ico R (D.tG G), a x / B.Q (x + 1) :=
        sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 hph) fun x hx _ => ha0 x (by
          have := (mem_Ico.1 hx).2; omega)
    _ ≤ B.U R R / B.Q R := by
        refine disc_telescope hRt (fun t h1 h2 => ?_) ?_
        · have hjK := (hj R hRA).1
          refine B.U_step R hRs j hjK t h1 (by omega) fun i hi => ?_
          have hsR := D.st_lt R hRs
          obtain ⟨e1, b1⟩ := D.frozen_low hRs hi t (by omega) (by omega)
          obtain ⟨e2, b2⟩ := D.frozen_low hRs hi (t + 1) (by omega) (by omega)
          exact ⟨e1, e2, b1, b2⟩
        · refine div_nonneg (B.U_nonneg R hRs _ hRt htT fun i hi => ?_) (B.Q_pos _).le
          have hsR := D.st_lt R hRs
          exact D.frozen_low hRs hi _ (by omega) htf
    _ ≤ 9240 * ((S.Tj j R : ℝ) / B.Q R) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (B.U_end R hRs j (hj R hRA).1 (hj R hRA).2) (B.Q_pos R).le

/-- `q_G = log₂(Q(t_G)/Q(s_G))`. -/
noncomputable def qG (G : Option ℕ) : ℝ := Real.logb 2 (B.Q (D.tG G) / B.Q (D.sG G))

lemma qG_nonneg {G : Option ℕ} (hG : G ∈ D.grps) : 0 ≤ B.qG G :=
  Real.logb_nonneg one_lt_two (by
    rw [le_div_iff₀ (B.Q_pos _)]; linarith [B.Q_le (D.sG_lt_tG hG).le])

/-- **Good resets charged to one position** (n⁵ (6.3)). -/
theorem good_count {G : Option ℕ} (hG : G ∈ D.grps) (j : ι) :
    ((S.goodj G j).card : ℝ) ≤ 300000 * (1 + D.logM G + B.qG G) := by
  classical
  set A := S.goodj G j
  have hA : A ⊆ D.mem G := filter_subset _ _
  have hAj : ∀ R ∈ A, S.charge R = j ∧ S.Good G R := fun R hR => (mem_filter.1 hR).2
  have hj : ∀ R ∈ A, j ∈ D.K R ∧ ∀ i ∈ D.K R, S.Tj i R ≤ S.Tj j R := by
    intro R hR
    have hRs := (D.mem_iff.1 (hA hR)).1
    rw [← (hAj R hR).1]; exact S.charge_spec hRs
  set u : ℕ → ℝ := fun k => (S.Tj j (enum A k) : ℝ) / B.Q (enum A k)
  have hM : (1 : ℝ) ≤ (2 : ℝ) ^ D.logM G := Real.one_le_rpow (by norm_num) (D.logM_nonneg hG)
  have hpos : ∀ k < A.card, 0 < u k := by
    intro k hk
    have hR := enum_mem hk
    have hRs := (D.mem_iff.1 (hA hR)).1
    have := S.Tj_pos hRs (hj _ hR).1
    exact div_pos (by exact_mod_cast (show (0 : ℤ) < S.Tj j (enum A k) by omega)) (B.Q_pos _)
  have hfirst : 1 ≤ A.card → u 0 ≤ 4 ^ 9 * (2 : ℝ) ^ D.logM G / B.Q (D.sG G) := by
    intro h1
    have hR := enum_mem (show 0 < A.card by omega)
    have hRm := hA hR
    have hRs := (D.mem_iff.1 hRm).1
    have hgood := (hAj _ hR).2 j (hj _ hR).1
    have hTle : (S.Tj j (enum A 0) : ℝ) ≤ 4 ^ 9 * (2 : ℝ) ^ D.logM G := by
      have h1 : (S.Tj j (enum A 0) : ℝ) ≤ 4 ^ 9 * (S.Mint G : ℝ) := by exact_mod_cast hgood
      have h2 : (S.Mint G : ℝ) ≤ (2 : ℝ) ^ D.logM G := Int.floor_le _
      linarith
    have hQ : B.Q (D.sG G) ≤ B.Q (enum A 0) :=
      B.Q_le ((D.sG_le hG hRm).trans (D.st_lt _ hRs).le)
    have hT0 : (0 : ℝ) ≤ S.Tj j (enum A 0) := by
      have := S.Tj_pos hRs (hj _ hR).1; exact_mod_cast (show (0 : ℤ) ≤ _ by omega)
    calc u 0 = (S.Tj j (enum A 0) : ℝ) / B.Q (enum A 0) := rfl
      _ ≤ 4 ^ 9 * (2 : ℝ) ^ D.logM G / B.Q (enum A 0) := div_le_div_of_nonneg_right hTle (B.Q_pos _).le
      _ ≤ 4 ^ 9 * (2 : ℝ) ^ D.logM G / B.Q (D.sG G) :=
          div_le_div_of_nonneg_left (by positivity) (B.Q_pos _) hQ
  have hlast : 1 ≤ A.card → 1 / B.Q (D.tG G) ≤ u (A.card - 1) := by
    intro h1
    have hR := enum_mem (show A.card - 1 < A.card by omega)
    have hRm := hA hR
    have hRs := (D.mem_iff.1 hRm).1
    have hT1 : (1 : ℝ) ≤ S.Tj j (enum A (A.card - 1)) := by exact_mod_cast S.Tj_pos hRs (hj _ hR).1
    have hQ : B.Q (enum A (A.card - 1)) ≤ B.Q (D.tG G) := B.Q_le (D.le_tG hRm)
    calc 1 / B.Q (D.tG G) ≤ 1 / B.Q (enum A (A.card - 1)) := div_le_div_of_nonneg_left zero_le_one (B.Q_pos _) hQ
      _ ≤ (S.Tj j (enum A (A.card - 1)) : ℝ) / B.Q (enum A (A.card - 1)) :=
          div_le_div_of_nonneg_right hT1 (B.Q_pos _).le
  have := geometric_count' hpos (fun k hk => B.tail hG hA hj hk) hM (B.Q_pos _)
    (B.Q_le (D.sG_lt_tG hG).le) hfirst hlast
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this

/-- **Summed discounts of one position** (n⁵ Lemma 4.3 before summing over `ℓ`). -/
theorem sum_qG : ∑ G ∈ D.grps, B.qG G ≤ Fintype.card ι * (Real.logb 2 (B.Q C.T) - Real.logb 2 (B.Q 0)) := by
  have h := D.sum_overlap (fun t => -Real.logb 2 (B.Q t)) (fun t => by
    have := Real.logb_le_logb_of_le one_lt_two (B.Q_pos t) (B.Q_mono t); linarith)
  refine le_trans (le_of_eq (sum_congr rfl fun G _ => ?_)) (h.trans (le_of_eq (by ring)))
  unfold qG
  rw [Real.logb_div (B.Q_pos _).ne' (B.Q_pos _).ne']; ring

end BudData

namespace SegData

variable (S : SegData C ℓ D)

/-- The resets of a group split into its segments. -/
lemma mem_eq_biUnion (G : Option ℕ) : D.mem G = (D.segs S.Ex G).biUnion (S.seg G) := by
  classical
  ext R
  simp only [mem_biUnion, Resets.segs, mem_image, seg, mem_filter]
  constructor
  · intro hR; exact ⟨_, ⟨R, hR, rfl⟩, hR, rfl⟩
  · rintro ⟨-, -, hR, -⟩; exact hR

open Classical in
/-- Bad resets of a group: at most `(10|ι| + 10)` per segment. -/
lemma bad_group {G : Option ℕ} (hG : G ∈ D.grps) :
    ((D.mem G).filter fun R => ¬ S.Good G R).card ≤ (10 * Fintype.card ι + 10) * (D.segs S.Ex G).card := by
  classical
  rw [S.mem_eq_biUnion G, filter_biUnion]
  refine card_biUnion_le.trans ?_
  calc ∑ c ∈ D.segs S.Ex G, ((S.seg G c).filter fun R => ¬ S.Good G R).card
      ≤ ∑ _c ∈ D.segs S.Ex G, (10 * Fintype.card ι + 10) := by
        refine sum_le_sum fun c _ => le_trans (card_le_card fun R hR => ?_) (S.seg_bad hG c)
        obtain ⟨h1, h2⟩ := mem_filter.1 hR
        refine mem_filter.2 ⟨h1, ?_⟩
        unfold Good at h2; push Not at h2
        obtain ⟨v, hv, hlt⟩ := h2
        exact ⟨v, hv, hlt⟩
    _ = (10 * Fintype.card ι + 10) * (D.segs S.Ex G).card := by rw [sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- Good resets of a group, split by charge position. -/
lemma good_group (G : Option ℕ) :
    ((D.mem G).filter fun R => S.Good G R).card = ∑ j, (S.goodj G j).card := by
  have hset : ((D.mem G).filter fun R => S.Good G R) = univ.biUnion (S.goodj G) := by
    ext R
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, goodj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, h1, rfl, h2⟩
    · rintro ⟨j, h1, -, h2⟩; exact ⟨h1, h2⟩
  rw [hset, card_biUnion]
  intro j _ j' _ hne
  rw [Function.onFun, disjoint_left]
  intro R h1 h2
  exact hne ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)

end SegData

/-- **The reset count of one position**:
`|Rs_ℓ| ≤ (10|ι| + 10) Σ_G #segments + 300000 |ι| Σ_G (1 + log₂ M_G + q_G)`. -/
theorem resets_pos {S : SegData C ℓ D} (B : BudData C ℓ D S) :
    (D.Rs.card : ℝ) ≤ (10 * Fintype.card ι + 10) * ∑ G ∈ D.grps, ((D.segs S.Ex G).card : ℝ) +
      300000 * Fintype.card ι * (D.grps.card + ∑ G ∈ D.grps, D.logM G + ∑ G ∈ D.grps, B.qG G) := by
  classical
  -- partition by groups
  have hpart : D.Rs.card = ∑ G ∈ D.grps, (D.mem G).card := by
    rw [← card_biUnion]
    · congr 1; ext R
      simp only [mem_biUnion, Resets.grps, mem_image, Resets.mem_iff]
      constructor
      · intro hR; exact ⟨_, ⟨R, hR, rfl⟩, hR, rfl⟩
      · rintro ⟨-, -, hR, -⟩; exact hR
    · intro G _ G' _ hne
      rw [Function.onFun, disjoint_left]
      intro R h1 h2
      exact hne ((D.mem_iff.1 h1).2.symm.trans (D.mem_iff.1 h2).2)
  have hG : ∀ G ∈ D.grps, ((D.mem G).card : ℝ) ≤ (10 * Fintype.card ι + 10) * ((D.segs S.Ex G).card : ℝ) +
      ∑ j : ι, 300000 * (1 + D.logM G + B.qG G) := by
    intro G hG
    have h1 := card_filter_add_card_filter_not (s := D.mem G) (fun R => S.Good G R)
    have h2 := S.bad_group hG
    have h3 := S.good_group G
    have h4 : (∑ j, (S.goodj G j).card : ℝ) ≤ ∑ j : ι, 300000 * (1 + D.logM G + B.qG G) :=
      sum_le_sum fun j _ => B.good_count hG j
    have e1 : ((D.mem G).card : ℝ) = (((D.mem G).filter fun R => S.Good G R).card : ℝ) +
        (((D.mem G).filter fun R => ¬ S.Good G R).card : ℝ) := by exact_mod_cast h1.symm
    have e2 : (((D.mem G).filter fun R => S.Good G R).card : ℝ) = ∑ j, ((S.goodj G j).card : ℝ) := by
      exact_mod_cast h3
    have e3 : (((D.mem G).filter fun R => ¬ S.Good G R).card : ℝ) ≤
        (10 * Fintype.card ι + 10) * ((D.segs S.Ex G).card : ℝ) := by exact_mod_cast h2
    push_cast at h4
    linarith
  have hsum := sum_le_sum hG
  rw [sum_add_distrib, ← mul_sum] at hsum
  have e : ∑ G ∈ D.grps, ∑ _j : ι, 300000 * (1 + D.logM G + B.qG G) =
      300000 * Fintype.card ι * (D.grps.card + ∑ G ∈ D.grps, D.logM G + ∑ G ∈ D.grps, B.qG G) := by
    have h300 : ∑ G ∈ D.grps, (300000 : ℝ) * (1 + D.logM G + B.qG G) =
        300000 * (D.grps.card + ∑ G ∈ D.grps, D.logM G + ∑ G ∈ D.grps, B.qG G) := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum, h300]; ring
  rw [e] at hsum
  have : (D.Rs.card : ℝ) = ∑ G ∈ D.grps, ((D.mem G).card : ℝ) := by exact_mod_cast hpart
  linarith

end QuiverMutation.LinN

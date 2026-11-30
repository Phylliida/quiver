import QuiverMutation.SecSlope
import QuiverMutation.SpectralExists
import QuiverMutation.ConnMut
import QuiverMutation.RelCert

/-!
# Slope references in one reflection class (blueprint `CANON-COMPANION-BLUEPRINT.md`, L2c and L2 main)

* `window_levels` (L2c, real arithmetic): if `u` and `u' = c ρ^{2k} u` both satisfy the window condition
  `u b < ρ² u a`, then `k` takes values at distance `≤ 1`, and a strictly higher level sits on strictly smaller
  `u`.
* `secQ_congr_levels`: `secQ R k` depends only on which vertices share a level.
* `ratY_relabel_upper`: two upper labellings of one quiver have the same slopes up to one factor.
* `slopeRef_refl_initial` (L2 main): if `R` and `R'` are slope references and `R'` is reached from `R` by sink and
  source reflections and a relabelling, then `R'` is a relabelling of `secQ R 1_S` for a set `S` of vertices whose
  slopes are strictly below all others (an initial segment of the slope order).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- **L2c.** Two windows force two adjacent levels, the higher one on strictly smaller slopes. -/
lemma window_levels {ρ c : ℝ} (hρ : 1 < ρ) (hc : 0 < c) {u : Fin n → ℝ} (hu : ∀ a, 0 < u a)
    (hwin : ∀ a b, u b < ρ ^ 2 * u a) (k : Fin n → ℤ)
    (hwin' : ∀ a b, c * (ρ ^ (2 * k b) * u b) < ρ ^ 2 * (c * (ρ ^ (2 * k a) * u a))) :
    ∀ a b, k b ≤ k a + 1 ∧ (k a = k b + 1 → u a < u b) := by
  have hρ0 : 0 < ρ := by linarith
  have key : ∀ a b, ρ ^ (2 * k b) * u b < ρ ^ (2 * k a + 2) * u a := by
    intro a b
    have h := hwin' a b
    have : ρ ^ 2 * (c * (ρ ^ (2 * k a) * u a)) = c * (ρ ^ (2 * k a + 2) * u a) := by
      rw [zpow_add₀ hρ0.ne', zpow_two]; ring
    rw [this] at h
    exact lt_of_mul_lt_mul_left h hc.le
  intro a b
  constructor
  · by_contra hlt; push Not at hlt
    have h1 := key a b
    have h2 := hwin b a
    have hle : ρ ^ (2 * k a + 4) ≤ ρ ^ (2 * k b) := zpow_le_zpow_right₀ hρ.le (by omega)
    have : ρ ^ (2 * k a + 4) * u b < ρ ^ (2 * k a + 2) * u a :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (hu b).le) h1
    have e : ρ ^ (2 * k a + 4) = ρ ^ (2 * k a + 2) * ρ ^ 2 := by
      rw [show (2 * k a + 4) = (2 * k a + 2) + 2 by ring, zpow_add₀ hρ0.ne', zpow_two, sq]
    rw [e, mul_assoc] at this
    have hpos : 0 < ρ ^ (2 * k a + 2) := zpow_pos hρ0 _
    have := lt_of_mul_lt_mul_left this hpos.le
    linarith
  · intro hab
    have h1 := key b a
    rw [hab, show 2 * (k b + 1) = 2 * k b + 2 by ring] at h1
    have hpos : 0 < ρ ^ (2 * k b + 2) := zpow_pos hρ0 _
    exact lt_of_mul_lt_mul_left h1 hpos.le

/-- `secQ R k` only sees which vertices share a level. -/
lemma secQ_congr_levels (R : Mat n) {k k' : Fin n → ℤ} (h : ∀ a b, k a = k b ↔ k' a = k' b) :
    secQ R k = secQ R k' := by
  ext a b; simp only [secQ, h a b]

/-- Two upper labellings of one quiver have proportional slopes. -/
lemma ratY_relabel_upper {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B) (τ : Equiv.Perm (Fin n))
    (hup' : UpperLabelled (relabel τ B)) (sd : SpectralData B) (sd' : SpectralData (relabel τ B)) :
    sd'.ρ = sd.ρ ∧ ∃ c : ℝ, 0 < c ∧ ∀ a, ratY sd' a = c * ratY sd (τ a) := by
  set P : Mat n := colMat fun a => simple (τ a)
  have hskew' : IsSkew (relabel τ B) := isSkew_relabel hskew τ
  have hgram : Pᵀ * companion B * P = companion (relabel τ B) := by
    ext a b
    have hss : ∀ x y, bil (companion B) (simple x) (simple y) = companion B x y := fun x y => by
      simp [bil, simple, mulVec, dotProduct, Pi.single_apply]
    rw [transpose_colMat_mul_mul_apply, hss]
    simp only [companion, relabel_apply, τ.injective.eq_iff]
    by_cases hab : a = b
    · simp [hab]
    · rw [if_neg hab, if_neg hab]
      have hBab : B (τ b) (τ a) = -B (τ a) (τ b) := hskew _ _
      by_cases h0 : B (τ a) (τ b) = 0
      · simp [h0]
      · rcases lt_or_gt_of_ne hab with hlt | hgt
        · have h1 : 0 ≤ B (τ a) (τ b) := by have := hup' a b hlt; rwa [relabel_apply] at this
          have h2 : τ a < τ b := by
            by_contra hc; push Not at hc
            rcases lt_or_eq_of_le hc with hc | hc
            · have := hup _ _ hc; omega
            · exact hab (τ.injective hc.symm)
          rw [if_pos hlt, if_pos h2]
        · have h1 : 0 ≤ B (τ b) (τ a) := by have := hup' b a hgt; rwa [relabel_apply] at this
          have h2 : ¬ τ a < τ b := fun hc => by have := hup _ _ hc; omega
          rw [if_neg (not_lt.2 hgt.le), if_neg h2]
  have hT : ∀ (v : Vec n) (c : Fin n), ((companion B)ᵀ *ᵥ v) c = bil (companion B) v (simple c) := by
    intro v c
    simp [bil, mulVec, dotProduct, simple, Pi.single_apply, mul_comm]
  have hcls : ∀ a, P *ᵥ projClass (relabel τ B) a = tclass B 0 (τ a) := by
    intro a
    rw [tclass_zero']
    apply companionT_mulVec_inj B
    rw [companion_transpose_mulVec_projClass]
    ext c
    obtain ⟨b, rfl⟩ := τ.surjective c
    have hPb : P *ᵥ simple b = simple (τ b) := QuiverMutation.colMat_mulVec_simple _ b
    rw [hT, ← hPb, bil_mulVec_mulVec, hgram, bil_projClass]
    simp [simple, Pi.single_apply, τ.injective.eq_iff, eq_comm]
  obtain ⟨hρ, c, hc, hr⟩ := ratY_transport hskew hup hskew' hup' sd sd' hgram (fun _ => 0) τ hcls
  exact ⟨hρ, c, hc, fun a => by rw [hr a]; simp⟩

/-- **L2 main: slope references in one reflection class.** Let `R` (connected, wild) and `R'` be slope
references, each listed by increasing slope (upper labelled, window `ratY b < ρ² ratY a`). If `R'` is reached from
`R` by sink/source reflections and a relabelling, then `R'` is a relabelling of `secQ R 1_S`, where every vertex
of `S` has strictly smaller slope than every vertex outside `S`. -/
theorem slopeRef_refl_initial {R R' : Mat n} (hskew : IsSkew R) (hup : UpperLabelled R)
    (hconn : IsConnected R) (hwild : IsWild R) (sd : SpectralData R)
    (hwin : ∀ a b, ratY sd b < sd.ρ ^ 2 * ratY sd a)
    (hup' : UpperLabelled R') (sd' : SpectralData R') (hwin' : ∀ a b, ratY sd' b < sd'.ρ ^ 2 * ratY sd' a)
    {L : ℕ} (hrefl : ReflWithin L R R') :
    ∃ S : Fin n → Prop, ∃ _ : DecidablePred S, (∀ a b, S a → ¬ S b → ratY sd a < ratY sd b) ∧
      ∃ π : Equiv.Perm (Fin n), R' = relabel π (secQ R fun a => if S a then 1 else 0) := by
  obtain ⟨p, π, -, hok, hR'eq⟩ := hrefl
  obtain ⟨k, hk, hkq⟩ := reflPath_eq_secQ hskew p hok
  set σ := Tuple.sort (secKey k)
  set B1 := relabel σ (secQ R k)
  have hskewQ : IsSkew (secQ R k) := fun i j => secQ_skew hskew k i j
  have hskew1 : IsSkew B1 := isSkew_relabel hskewQ σ
  have hup1 : UpperLabelled B1 := secQ_upper hskew hup hk
  obtain ⟨w, hw⟩ := secFrame_exists hskew hup hk
  have hconn1 : IsConnected B1 := by
    have := isConnected_mutateSeq hconn p; rw [hkq] at this; exact isConnected_relabel this σ
  have hwild1 : IsWild B1 :=
    isWild_of_coxPoly_eq (coxPoly_eq_of_gram hskew hup hskew1 hup1 (secFrame_gram_companion hskew hup hk hw))
      hwild
  obtain ⟨sd1⟩ := spectralData_nonempty hskew1 hup1 hconn1 hwild1
  set τ : Equiv.Perm (Fin n) := π.trans σ.symm
  have hR' : relabel π (secQ R k) = relabel τ B1 := by
    rw [relabel_relabel]; congr 1; ext a; simp [τ]
  have hR'' : R' = relabel τ B1 := by rw [hR'eq, hkq, hR']
  subst hR''
  obtain ⟨hρ1, c1, hc1, hr1⟩ := secQ_ratY hskew hup hk sd sd1
  obtain ⟨hρ2, c2, hc2, hr2⟩ := ratY_relabel_upper hskew1 hup1 τ hup' sd1 sd'
  have hστ : ∀ a, σ (τ a) = π a := fun a => by simp [τ]
  have hslope : ∀ a, ratY sd' a = (c2 * c1) * (sd.ρ ^ (2 * k (π a)) * ratY sd (π a)) := by
    intro a; rw [hr2, hr1, hστ]; ring
  have hρ' : sd'.ρ = sd.ρ := hρ2.trans hρ1
  have hwinV : ∀ v w, (c2 * c1) * (sd.ρ ^ (2 * k w) * ratY sd w) <
      sd.ρ ^ 2 * ((c2 * c1) * (sd.ρ ^ (2 * k v) * ratY sd v)) := by
    intro v w
    have h := hwin' (π.symm v) (π.symm w)
    rw [hslope, hslope, hρ', Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h
  have hlev := window_levels sd.one_lt (mul_pos hc2 hc1) (ratY_pos sd) hwin k hwinV
  rcases isEmpty_or_nonempty (Fin n) with hE | hN
  · refine ⟨fun _ => False, inferInstance, fun a => isEmptyElim a, π, ?_⟩
    ext a; exact isEmptyElim a
  obtain ⟨a0, ha0⟩ := Finite.exists_min k
  refine ⟨fun a => k a ≠ k a0, inferInstance, ?_, π, ?_⟩
  · intro a b ha hb
    simp only [not_not] at hb
    have h1 := (hlev a0 a).1
    have h2 := ha0 a
    exact (hlev a b).2 (by omega)
  · rw [← hR']
    congr 1
    apply secQ_congr_levels
    intro a b
    have ha := (hlev a0 a).1; have hb := (hlev a0 b).1
    have ha' := ha0 a; have hb' := ha0 b
    by_cases hA : k a = k a0 <;> by_cases hB : k b = k a0 <;> simp [hA, hB] <;> omega

/-! ### L2d: reflecting an initial slope segment is a run of source reflections -/

/-- The indicator section of a set of vertices. -/
def indS (T : Finset (Fin n)) : Fin n → ℤ := fun a => if a ∈ T then 1 else 0

lemma isSection_indS {R : Mat n} (hskew : IsSkew R) (hup : UpperLabelled R) (hconn : IsConnected R)
    (hwild : IsWild R) (sd : SpectralData R) {T : Finset (Fin n)}
    (hT : ∀ a ∈ T, ∀ b ∉ T, ratY sd a ≤ ratY sd b) : IsSection R (indS T) := by
  intro a b hab
  have harr : ratY sd a < ratY sd b := (arrow_ineq hskew hup hconn hwild sd hab).1
  simp only [indS]
  by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [ha, hb]
  have := hT b hb a ha; linarith

/-- **Source reflections in increasing slope order.** If `T` is a lower set of slopes and `l` lists further
vertices in increasing slope, with `T ∪ l` again a lower set, then reflecting at the vertices of `l` in turn is a
legal source-reflection path from `secQ R 1_T`, ending at `secQ R 1_{T ∪ l}`. -/
theorem reflect_sorted {R : Mat n} (hskew : IsSkew R) (hup : UpperLabelled R) (hconn : IsConnected R)
    (hwild : IsWild R) (sd : SpectralData R) :
    ∀ (l : List (Fin n)) (T : Finset (Fin n)), l.Pairwise (fun a b => ratY sd a ≤ ratY sd b) →
      (∀ v ∈ l, v ∉ T) → l.Nodup → (∀ a ∈ T, ∀ b ∉ T, ratY sd a ≤ ratY sd b) →
      (∀ a, (a ∈ T ∨ a ∈ l) → ∀ b, ¬ (b ∈ T ∨ b ∈ l) → ratY sd a ≤ ratY sd b) →
      reflPathOK (secQ R (indS T)) l = true ∧
        mutateSeq l (secQ R (indS T)) = secQ R (indS (T ∪ l.toFinset))
  | [], T, _, _, _, _, _ => ⟨rfl, by simp [mutateSeq]⟩
  | v :: rest, T, hpw, hdisj, hnd, hT, hTl => by
    rw [List.pairwise_cons] at hpw
    rw [List.nodup_cons] at hnd
    have hvT : v ∉ T := hdisj v List.mem_cons_self
    have hsrc : ∀ w, 0 ≤ secQ R (indS T) v w := by
      intro w
      simp only [secQ, indS, if_neg hvT]
      rcases lt_trichotomy (R v w) 0 with hneg | hzero | hpos
      · have hwv : 0 < R w v := by have := hskew v w; omega
        have harr : ratY sd w < ratY sd v := (arrow_ineq hskew hup hconn hwild sd hwv).1
        by_cases hwT : w ∈ T
        · simp [hwT]; omega
        · exfalso
          by_cases hwr : w ∈ rest
          · have := hpw.1 w hwr; linarith
          · have hwl : ¬ (w ∈ T ∨ w ∈ v :: rest) := by
              rintro (h | h)
              · exact hwT h
              · rcases List.mem_cons.1 h with h | h
                · subst h; omega
                · exact hwr h
            have := hTl v (Or.inr List.mem_cons_self) w hwl; linarith
      · simp [hzero]
      · have harr : ratY sd v < ratY sd w := (arrow_ineq hskew hup hconn hwild sd hpos).1
        by_cases hwT : w ∈ T
        · have := hT w hwT v hvT; linarith
        · simp [hwT]; omega
    have hT' : ∀ a ∈ insert v T, ∀ b ∉ insert v T, ratY sd a ≤ ratY sd b := by
      intro a ha b hb
      rw [Finset.mem_insert] at ha hb
      push Not at hb
      rcases ha with rfl | ha
      · by_cases hbr : b ∈ rest
        · exact hpw.1 b hbr
        · apply hTl a (Or.inr List.mem_cons_self) b
          rintro (h | h)
          · exact hb.2 h
          · rcases List.mem_cons.1 h with h | h
            · exact hb.1 h
            · exact hbr h
      · exact hT a ha b hb.2
    have hupd : indS (insert v T) = Function.update (indS T) v (indS T v + 1) := by
      ext a
      by_cases hav : a = v
      · subst hav; simp [indS, hvT]
      · simp [indS, Function.update_of_ne hav, Finset.mem_insert, hav]
    have hmove : IsMove R (indS T) (indS (insert v T)) v :=
      ⟨isSection_indS hskew hup hconn hwild sd hT, isSection_indS hskew hup hconn hwild sd hT',
        Or.inl hupd⟩
    have hq := hmove.secQ_mutate hskew
    have hrec := reflect_sorted hskew hup hconn hwild sd rest (insert v T) hpw.2
      (fun x hx => by
        rw [Finset.mem_insert]; push Not
        exact ⟨fun h => hnd.1 (h ▸ hx), hdisj x (List.mem_cons_of_mem v hx)⟩) hnd.2 hT'
      (fun a ha b hb => by
        apply hTl a
        · rcases ha with ha | ha
          · rw [Finset.mem_insert] at ha
            rcases ha with rfl | ha
            · exact Or.inr List.mem_cons_self
            · exact Or.inl ha
          · exact Or.inr (List.mem_cons_of_mem v ha)
        · rintro (h | h)
          · exact hb (Or.inl (Finset.mem_insert_of_mem h))
          · rcases List.mem_cons.1 h with h | h
            · exact hb (Or.inl (h ▸ Finset.mem_insert_self v T))
            · exact hb (Or.inr h))
    obtain ⟨h1, h2⟩ := hrec
    refine ⟨?_, ?_⟩
    · simp only [reflPathOK, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Or.inl hsrc, by rw [← hq]; exact h1⟩
    · rw [mutateSeq_cons, ← hq, h2]
      congr 2
      ext a
      simp [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, or_left_comm]

/-- **Slope references in one reflection class are rotations.** In the setting of `slopeRef_refl_initial`,
`R'` is a relabelling of the quiver obtained from `R` by source reflections at the vertices of a lower slope
segment, taken in increasing slope order; each step reflects the current vertex of least slope, i.e. it is a
rotation (on companions, `τ`: `tau_companion`). -/
theorem slopeRef_refl_rotations {R R' : Mat n} (hskew : IsSkew R) (hup : UpperLabelled R)
    (hconn : IsConnected R) (hwild : IsWild R) (sd : SpectralData R)
    (hwin : ∀ a b, ratY sd b < sd.ρ ^ 2 * ratY sd a)
    (hup' : UpperLabelled R') (sd' : SpectralData R') (hwin' : ∀ a b, ratY sd' b < sd'.ρ ^ 2 * ratY sd' a)
    {L : ℕ} (hrefl : ReflWithin L R R') :
    ∃ l : List (Fin n), l.Pairwise (fun a b => ratY sd a ≤ ratY sd b) ∧ reflPathOK R l = true ∧
      (∀ a ∈ l, ∀ b, b ∉ l → ratY sd a < ratY sd b) ∧
      ∃ π : Equiv.Perm (Fin n), R' = relabel π (mutateSeq l R) := by
  obtain ⟨S, hS, hsep, π, hR'⟩ := slopeRef_refl_initial hskew hup hconn hwild sd hwin hup' sd' hwin' hrefl
  set σ := Tuple.sort (ratY sd)
  set l := ((List.finRange n).map σ).filter (fun a => decide (S a))
  have hmem : ∀ a, a ∈ l ↔ S a := by
    intro a
    simp only [l, List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨⟨σ.symm a, by simp⟩, h⟩⟩
  have hpw : l.Pairwise (fun a b => ratY sd a ≤ ratY sd b) := by
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange n).imp fun hxy => Tuple.monotone_sort (ratY sd) hxy.le
  have hnd : l.Nodup := ((List.nodup_finRange n).map σ.injective).filter _
  have hrun := reflect_sorted hskew hup hconn hwild sd l ∅ hpw (fun _ _ => Finset.notMem_empty _) hnd
    (fun a ha => absurd ha (Finset.notMem_empty a))
    (fun a ha b hb => by
      simp only [Finset.notMem_empty, false_or] at ha hb
      exact (hsep a b ((hmem a).1 ha) (fun h => hb ((hmem b).2 h))).le)
  have h0 : indS (∅ : Finset (Fin n)) = 0 := by ext a; simp [indS]
  rw [h0, secQ_zero] at hrun
  refine ⟨l, hpw, hrun.1, fun a ha b hb => hsep a b ((hmem a).1 ha) (fun h => hb ((hmem b).2 h)), π, ?_⟩
  rw [hR', hrun.2]
  congr 2
  ext a
  simp [indS, hmem]

end QuiverMutation

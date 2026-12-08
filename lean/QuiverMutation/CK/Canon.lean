import QuiverMutation.CK.Full
import QuiverMutation.SlopeRefRot

/-!
# Canonical companions over the mutation class (CANON-COMPANION-BLUEPRINT, step L3)

`docs/mutation-equivalence/PAPER-DRAFT.md`, "Theorem (canonical companions)", conclusions 1 and 3;
`docs/lean-ug/CANON-COMPANION-BLUEPRINT.md`, L3.

A **slope reference** (`IsSlopeRef`) is a skew, upper labelled, connected, wild quiver whose slopes
`ratY` lie in a window: `ratY b < ρ² · ratY a` for all vertices `a, b`. A **rotation list** of a
slope reference `R` (`IsRotList`) is a duplicate-free list of vertices, listed by increasing slope,
whose slopes are strictly below all other slopes (a lower slope segment that does not split ties).
Reflecting `R` at the vertices of a rotation list, in turn, is a run of source reflections, each at
the vertex of least slope (a rotation; on companions it is `τ`, see `CK/CanonTau.lean`).

* `slopeRef_class_rotation` (conclusion 1, "⊆"): every slope reference mutation equivalent to `R`
  is a relabelling of a rotation of `R`. Proof: Caldero–Keller (`calderoKeller`) turns mutation
  equivalence into reflection equivalence, and `slopeRef_refl_initial` applies.
* `rotation_isSlopeRef` (conclusion 1, "⊇"): every upper labelled relabelling of a rotation of `R` is
  a slope reference (the rotated vertices have their slopes multiplied by `ρ²`, `secQ_ratY`).
* `slopeRefs_in_class`: the two together, as an equivalence.
* `mutEquiv_iff_rotation` (conclusion 3): for `B` with slope reference `R` in its class and `B'`
  with slope reference `R'`, `B ~ B'` iff `R'` is a relabelling of a rotation of `R`.
* `exists_slopeRef`: a class containing a connected acyclic quiver with indefinite Cartan form
  contains a slope reference.
-/

namespace QuiverMutation

namespace CK

open Matrix

variable {n : ℕ}

/-- A slope reference: skew, upper labelled, connected and wild, with all slopes in one window
`ratY b < ρ² ratY a`. -/
def IsSlopeRef (R : Mat n) : Prop :=
  IsSkew R ∧ UpperLabelled R ∧ IsConnected R ∧ IsWild R ∧
    ∃ sd : SpectralData R, ∀ a b, ratY sd b < sd.ρ ^ 2 * ratY sd a

/-- A rotation list: distinct vertices, listed by increasing slope, all of slope strictly below the
slopes of the remaining vertices. -/
def IsRotList {R : Mat n} (sd : SpectralData R) (l : List (Fin n)) : Prop :=
  l.Nodup ∧ l.Pairwise (fun a b => ratY sd a ≤ ratY sd b) ∧
    ∀ a ∈ l, ∀ b, b ∉ l → ratY sd a < ratY sd b

section Rot

variable {R : Mat n} (hskew : IsSkew R) (hup : UpperLabelled R) (hconn : IsConnected R)
  (hwild : IsWild R) (sd : SpectralData R)
include hskew hup hconn hwild

/-- Reflecting at a rotation list is a legal run of source reflections, ending at the section
quiver of the indicator section of the list. -/
lemma rotList_run {l : List (Fin n)} (hl : IsRotList sd l) :
    reflPathOK R l = true ∧ mutateSeq l R = secQ R (indS l.toFinset) := by
  obtain ⟨hnd, hpw, hsep⟩ := hl
  have hrun := reflect_sorted hskew hup hconn hwild sd l ∅ hpw (fun _ _ => Finset.notMem_empty _) hnd
    (fun a ha => absurd ha (Finset.notMem_empty a))
    (fun a ha b hb => by
      simp only [Finset.notMem_empty, false_or] at ha hb
      exact (hsep a ha b hb).le)
  have h0 : indS (∅ : Finset (Fin n)) = 0 := by ext a; simp [indS]
  rw [h0, secQ_zero] at hrun
  refine ⟨hrun.1, ?_⟩
  rw [hrun.2]
  congr 2

/-- The indicator section of a rotation list is a section. -/
lemma rotList_isSection {l : List (Fin n)} (hl : IsRotList sd l) :
    IsSection R (indS l.toFinset) :=
  isSection_indS hskew hup hconn hwild sd (fun a ha b hb => by
    rw [List.mem_toFinset] at ha hb
    exact (hl.2.2 a ha b hb).le)

end Rot

/-- **Slope references in a mutation class are rotations** (PAPER-DRAFT, Theorem (canonical
companions), conclusion 1, inclusion "⊆"). If `R` and `R'` are slope references and `R'` is mutation
equivalent to `R`, then `R'` is a relabelling of the quiver obtained from `R` by reflecting, in turn,
at the vertices of a rotation list (each step a source reflection at the vertex of least slope). -/
theorem slopeRef_class_rotation {R R' : Mat n} (hskew : IsSkew R) (hup : UpperLabelled R)
    (hconn : IsConnected R) (hwild : IsWild R) (sd : SpectralData R)
    (hwin : ∀ a b, ratY sd b < sd.ρ ^ 2 * ratY sd a)
    (hup' : UpperLabelled R') (sd' : SpectralData R')
    (hwin' : ∀ a b, ratY sd' b < sd'.ρ ^ 2 * ratY sd' a) (hm : MutEquiv R R') :
    ∃ l : List (Fin n), IsRotList sd l ∧ ∃ π : Equiv.Perm (Fin n), R' = relabel π (mutateSeq l R) := by
  have hre : ReflEquiv R R' := calderoKeller n hskew hup.isAcyclic hup'.isAcyclic hm
  obtain ⟨L, hL⟩ := CKWild.reflEquiv_iff_reflWithin.1 hre
  obtain ⟨S, hS, hsep, π, hR'⟩ := slopeRef_refl_initial hskew hup hconn hwild sd hwin hup' sd' hwin' hL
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
  have hl : IsRotList sd l :=
    ⟨hnd, hpw, fun a ha b hb => hsep a b ((hmem a).1 ha) (fun h => hb ((hmem b).2 h))⟩
  refine ⟨l, hl, π, ?_⟩
  rw [hR', (rotList_run hskew hup hconn hwild sd hl).2]
  congr 2
  ext a
  simp [indS, hmem]

/-- **Rotations of a slope reference are slope references** (PAPER-DRAFT, Theorem (canonical
companions), conclusion 1, inclusion "⊇"). Every upper labelled relabelling of a rotation of a slope
reference `R` is a slope reference. -/
theorem rotation_isSlopeRef {R : Mat n} (hskew : IsSkew R) (hup : UpperLabelled R)
    (hconn : IsConnected R) (hwild : IsWild R) (sd : SpectralData R)
    (hwin : ∀ a b, ratY sd b < sd.ρ ^ 2 * ratY sd a) {l : List (Fin n)} (hl : IsRotList sd l)
    (π : Equiv.Perm (Fin n)) (hupπ : UpperLabelled (relabel π (mutateSeq l R))) :
    IsSlopeRef (relabel π (mutateSeq l R)) := by
  set T := l.toFinset
  set k := indS T
  have hk : IsSection R k := rotList_isSection hskew hup hconn hwild sd hl
  have hq : mutateSeq l R = secQ R k := (rotList_run hskew hup hconn hwild sd hl).2
  set σ := Tuple.sort (secKey k)
  set B1 := relabel σ (secQ R k)
  have hskewQ : IsSkew (secQ R k) := fun i j => secQ_skew hskew k i j
  have hskew1 : IsSkew B1 := isSkew_relabel hskewQ σ
  have hup1 : UpperLabelled B1 := secQ_upper hskew hup hk
  obtain ⟨w, hw⟩ := secFrame_exists hskew hup hk
  have hconnQ : IsConnected (secQ R k) := by
    have := isConnected_mutateSeq hconn l; rwa [hq] at this
  have hconn1 : IsConnected B1 := isConnected_relabel hconnQ σ
  have hwild1 : IsWild B1 :=
    isWild_of_coxPoly_eq (coxPoly_eq_of_gram hskew hup hskew1 hup1 (secFrame_gram_companion hskew hup hk hw))
      hwild
  obtain ⟨sd1⟩ := spectralData_nonempty hskew1 hup1 hconn1 hwild1
  set τ : Equiv.Perm (Fin n) := π.trans σ.symm
  have hR' : relabel π (mutateSeq l R) = relabel τ B1 := by
    rw [hq, relabel_relabel]; congr 1; ext a; simp [τ]
  rw [hR'] at hupπ ⊢
  have hskew' : IsSkew (relabel τ B1) := isSkew_relabel hskew1 τ
  have hconn' : IsConnected (relabel τ B1) := isConnected_relabel hconn1 τ
  have hwild' : IsWild (relabel τ B1) :=
    isWild_of_coxPoly_eq (coxPoly_eq_of_gram hskew1 hup1 hskew' hupπ (permMat_gram hskew1 hup1 τ hupπ))
      hwild1
  obtain ⟨sd'⟩ := spectralData_nonempty hskew' hupπ hconn' hwild'
  refine ⟨hskew', hupπ, hconn', hwild', sd', ?_⟩
  obtain ⟨hρ1, c1, hc1, hr1⟩ := secQ_ratY hskew hup hk sd sd1
  obtain ⟨hρ2, c2, hc2, hr2⟩ := ratY_relabel_upper hskew1 hup1 τ hupπ sd1 sd'
  have hστ : ∀ a, σ (τ a) = π a := fun a => by simp [τ]
  have hslope : ∀ a, ratY sd' a = (c2 * c1) * (sd.ρ ^ (2 * k (π a)) * ratY sd (π a)) := by
    intro a; rw [hr2, hr1, hστ]; ring
  have hρ' : sd'.ρ = sd.ρ := hρ2.trans hρ1
  have hρ0 : 0 < sd.ρ := lt_trans one_pos sd.one_lt
  have hρ2' : 1 < sd.ρ ^ 2 := one_lt_pow₀ sd.one_lt two_ne_zero
  have hc : 0 < c2 * c1 := mul_pos hc2 hc1
  have hkv : ∀ v, k v = if v ∈ l then 1 else 0 := fun v => by simp [k, indS, T]
  intro a b
  rw [hslope, hslope, hρ']
  set x := π a
  set y := π b
  have hya := ratY_pos sd x
  have hyb := ratY_pos sd y
  have hwin1 := hwin x y
  -- reduce to the case analysis on membership in `l`
  suffices h : sd.ρ ^ (2 * k y) * ratY sd y < sd.ρ ^ 2 * (sd.ρ ^ (2 * k x) * ratY sd x) by
    have := mul_lt_mul_of_pos_left h hc
    linarith
  rw [hkv, hkv]
  have hP : sd.ρ ^ (2 * (1 : ℤ)) = sd.ρ ^ 2 := by rw [mul_one, zpow_two, sq]
  have hQ : sd.ρ ^ (2 * (0 : ℤ)) = 1 := by norm_num
  have hP2 : 0 < sd.ρ ^ 2 := pow_pos hρ0 2
  by_cases hx : x ∈ l <;> by_cases hy : y ∈ l <;> simp only [hx, hy, if_true, if_false, hP, hQ]
  · -- both rotated
    have := mul_lt_mul_of_pos_left hwin1 hP2
    linarith
  · -- `x` rotated, `y` not: `ratY y < ρ² ratY x ≤ ρ⁴ ratY x`
    have h2 : sd.ρ ^ 2 * ratY sd x ≤ sd.ρ ^ 2 * (sd.ρ ^ 2 * ratY sd x) := by
      have := mul_le_mul_of_nonneg_right hρ2'.le (le_of_lt (mul_pos hP2 hya))
      linarith
    linarith
  · -- `y` rotated, `x` not: `ratY y < ratY x`
    have hlt : ratY sd y < ratY sd x := hl.2.2 y hy x hx
    have := mul_lt_mul_of_pos_left hlt hP2
    linarith
  · -- neither rotated
    linarith

/-- A rotation of a slope reference has an upper labelled relabelling (by the section order). -/
theorem exists_upper_rotation {R : Mat n} (hskew : IsSkew R) (hup : UpperLabelled R)
    (hconn : IsConnected R) (hwild : IsWild R) (sd : SpectralData R) {l : List (Fin n)}
    (hl : IsRotList sd l) : ∃ π : Equiv.Perm (Fin n), UpperLabelled (relabel π (mutateSeq l R)) := by
  refine ⟨Tuple.sort (secKey (indS l.toFinset)), ?_⟩
  rw [(rotList_run hskew hup hconn hwild sd hl).2]
  exact secQ_upper hskew hup (rotList_isSection hskew hup hconn hwild sd hl)

lemma mutEquiv_relabel_rotation (R : Mat n) (l : List (Fin n)) (π : Equiv.Perm (Fin n)) :
    MutEquiv R (relabel π (mutateSeq l R)) :=
  ⟨l, π.symm, by rw [relabel_symm]⟩

/-- **The slope references of a mutation class** (PAPER-DRAFT, Theorem (canonical companions),
conclusion 1). For a slope reference `R`, the slope references mutation equivalent to `R` are exactly
the upper labelled relabellings of the rotations of `R`. -/
theorem slopeRefs_in_class {R : Mat n} (hskew : IsSkew R) (hup : UpperLabelled R)
    (hconn : IsConnected R) (hwild : IsWild R) (sd : SpectralData R)
    (hwin : ∀ a b, ratY sd b < sd.ρ ^ 2 * ratY sd a) (R' : Mat n) :
    (IsSlopeRef R' ∧ MutEquiv R R') ↔
      (UpperLabelled R' ∧ ∃ l : List (Fin n), IsRotList sd l ∧
        ∃ π : Equiv.Perm (Fin n), R' = relabel π (mutateSeq l R)) := by
  constructor
  · rintro ⟨⟨-, hup', -, -, sd', hwin'⟩, hm⟩
    exact ⟨hup', slopeRef_class_rotation hskew hup hconn hwild sd hwin hup' sd' hwin' hm⟩
  · rintro ⟨hup', l, hl, π, rfl⟩
    exact ⟨rotation_isSlopeRef hskew hup hconn hwild sd hwin hl π hup',
      mutEquiv_relabel_rotation R l π⟩

/-- **Mutation equivalence through slope references** (PAPER-DRAFT, Theorem (canonical companions),
conclusion 3). Let `R` be a slope reference in the mutation class of `B` and `R'` one in the class
of `B'`. Then `B ~ B'` iff `R'` is a relabelling (an isomorphic copy, as a weighted digraph) of a
rotation of `R`. -/
theorem mutEquiv_iff_rotation {B B' R R' : Mat n} (hskew : IsSkew R) (hup : UpperLabelled R)
    (hconn : IsConnected R) (hwild : IsWild R) (sd : SpectralData R)
    (hwin : ∀ a b, ratY sd b < sd.ρ ^ 2 * ratY sd a) (hR' : IsSlopeRef R') (hBR : MutEquiv B R)
    (hBR' : MutEquiv B' R') :
    MutEquiv B B' ↔ ∃ l : List (Fin n), IsRotList sd l ∧
      ∃ π : Equiv.Perm (Fin n), R' = relabel π (mutateSeq l R) := by
  obtain ⟨-, hup', -, -, sd', hwin'⟩ := hR'
  constructor
  · intro h
    exact slopeRef_class_rotation hskew hup hconn hwild sd hwin hup' sd' hwin'
      ((hBR.symm.trans h).trans hBR')
  · rintro ⟨l, -, π, rfl⟩
    exact (hBR.trans (mutEquiv_relabel_rotation R l π)).trans hBR'.symm

/-- **Existence of slope references** (PAPER-DRAFT, ingredient 5): the mutation class of a connected
acyclic quiver with indefinite Cartan form contains a slope reference, reached by at most `n²`
sink/source reflections. -/
theorem exists_slopeRef {Q : Mat n} (hskew : IsSkew Q) (ha : IsAcyclic Q) (hconn : IsConnected Q)
    (hnpsd : ¬ IsPSD (cartan Q)) : ∃ R, IsSlopeRef R ∧ MutEquiv Q R := by
  obtain ⟨τ, hτ⟩ := ha
  set Q0 := relabel τ Q
  have hsk0 : IsSkew Q0 := isSkew_relabel hskew τ
  have hconn0 : IsConnected Q0 := isConnected_relabel hconn τ
  have hnpsd0 : ¬ IsPSD (cartan Q0) := by rw [CKWild.isPSD_cartan_relabel_iff]; exact hnpsd
  have hwild0 : IsWild Q0 := isWild_of_not_psd Q0 hsk0 hτ hconn0 hnpsd0
  obtain ⟨sd0⟩ := spectralData_nonempty hsk0 hτ hconn0 hwild0
  obtain ⟨R, sdR, hskR, hupR, hconnR, hwildR, hwin, hrefl⟩ := slopeRef_within hsk0 hτ hconn0 hwild0 sd0
  exact ⟨R, ⟨hskR, hupR, hconnR, hwildR, sdR, hwin⟩,
    (CKWild.mutEquiv_relabel_right Q τ).trans hrefl.mutEquiv⟩

end CK

end QuiverMutation

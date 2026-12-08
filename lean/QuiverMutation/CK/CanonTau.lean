import QuiverMutation.CK.Canon
import QuiverMutation.CK.BraidEquiv

/-!
# Canonical companions: the `τ`-orbit (PAPER-DRAFT, Theorem (canonical companions), conclusion 1)

`docs/mutation-equivalence/PAPER-DRAFT.md`, "Lemma (rotation = τ)" and "Theorem (canonical
companions)", conclusion 1, in companion language.

* `rot R = relabel (finRotate n) (mutate 0 R)`: the source reflection at vertex `0`, listed in the
  order `1, …, n-1, 0`; `tauAct U = gram(τ · e)`, `τ = ρ_{n-1} σ_{n-2} ⋯ σ_0` (`tau_companion`).
* `rot_iterate`: for upper labelled `R`, every `rot^[j] R` is upper labelled and
  `U_{rot^[j] R} = τ^j · U_R`; `tauAct_mem`: `τ · U ∈ B_n^± · U`.
* `slopeRef_class_tau`: if the slope reference `R` is listed by increasing slope, every slope
  reference mutation equivalent to `R` is a relabelling of some `rot^[j] R` (`j ≤ n`), whose companion is
  `τ^j · U_R`; `rot_iterate_isSlopeRef`: conversely `rot^[j] R` is a slope reference whenever the `j`
  smallest slopes are strictly below the others.
* `canonical_companions` (packaged): the class of a connected wild mutation-acyclic `B` contains a
  slope reference `R` listed by increasing slope; every slope reference of the class is a relabelling
  of a slope reference `rot^[j] R` with companion `τ^j · U_R`, and `B ~ B'` iff a slope reference of
  `B'` is a relabelling of some `rot^[j] R`, `j ≤ n`.
-/

namespace QuiverMutation

namespace CK

open Matrix

variable {m : ℕ}

/-- The rotation of a quiver: source reflection at `0`, relabelled `1, …, n-1, 0`. -/
def rot (R : Mat (m + 1)) : Mat (m + 1) := relabel (finRotate (m + 1)) (mutate 0 R)

/-- `τ = ρ_{n-1} σ_{n-2} ⋯ σ_0` acting on a unitriangular Gram matrix. -/
def tauAct (U : Mat (m + 1)) : Mat (m + 1) :=
  gramSeq U (braidRho (Fin.last m) (braidRun U m simple))

/-- `τ` is an element of the signed braid group: `τ · U ∈ B_n^± · U`. -/
theorem tauAct_mem (U : Mat (m + 1)) : CKWild.InBraidOrbit U (tauAct U) := by
  have h : ∀ k, Relation.ReflTransGen (CKWild.BraidStep U) simple (braidRun U k simple) := by
    intro k
    induction k with
    | zero => exact .refl
    | succ k ih => exact ih.tail (.sig k _)
  exact ⟨_, (h m).tail (.rho _ _), rfl⟩

/-- **Iterated rotations act as `τ^j` on companions.** -/
theorem rot_iterate {R : Mat (m + 1)} (hR : IsSkew R) (hup : UpperLabelled R) :
    ∀ j, IsSkew (rot^[j] R) ∧ UpperLabelled (rot^[j] R) ∧
      companion (rot^[j] R) = tauAct^[j] (companion R) := by
  intro j
  induction j with
  | zero => exact ⟨hR, hup, rfl⟩
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← h3]
    refine ⟨isSkew_relabel (mutate_isSkew h1) _, upper_rot_mutate_zero h1 h2, ?_⟩
    exact (tau_companion h1 h2).symm

/-- Iterated rotations are relabelled runs of mutations at `0, 1, …, j-1`. -/
lemma rot_iterate_eq (R : Mat (m + 1)) : ∀ j : ℕ, rot^[j] R =
    relabel (finRotate (m + 1) ^ j)
      (mutateSeq ((List.range j).map fun i => (finRotate (m + 1) ^ i) 0) R) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, rot, ← relabel_mutate, relabel_relabel,
      List.range_succ, List.map_append, mutateSeq_append, List.map_singleton]
    congr 1
    rw [pow_succ]; rfl

/-- The run `0, 1, …, j-1`. -/
def initRun (j : ℕ) : List (Fin (m + 1)) := (List.range j).map fun i => (finRotate (m + 1) ^ i) 0

lemma finRotate_pow_zero (i : ℕ) (hi : i < m + 1) : (finRotate (m + 1) ^ i) 0 = ⟨i, hi⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
    ext
    rw [coe_finRotate_of_ne_last]
    intro h; have := congrArg Fin.val h; simp at this; omega

lemma mem_initRun {j : ℕ} (hj : j ≤ m + 1) (a : Fin (m + 1)) : a ∈ initRun j ↔ a.val < j := by
  simp only [initRun, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [finRotate_pow_zero i (by omega)]; exact hi
  · intro ha
    exact ⟨a.val, ha, by rw [finRotate_pow_zero a.val a.isLt]⟩

lemma initRun_nodup {j : ℕ} (hj : j ≤ m + 1) : (initRun (m := m) j).Nodup := by
  refine (List.nodup_range).map_on fun i hi i' hi' h => ?_
  rw [List.mem_range] at hi hi'
  rw [finRotate_pow_zero i (by omega), finRotate_pow_zero i' (by omega)] at h
  exact congrArg Fin.val h

section Sorted

variable {R : Mat (m + 1)} (hskew : IsSkew R) (hup : UpperLabelled R) (hconn : IsConnected R)
  (hwild : IsWild R) (sd : SpectralData R) (hsort : ∀ a b, a ≤ b → ratY sd a ≤ ratY sd b)
include hsort

lemma initRun_sorted {j : ℕ} (hj : j ≤ m + 1) :
    (initRun j).Pairwise (fun a b => ratY sd a ≤ ratY sd b) := by
  unfold initRun
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range (n := j)).imp_of_mem fun {i i'} hi hi' hii' => ?_
  rw [List.mem_range] at hi hi'
  rw [finRotate_pow_zero i (by omega), finRotate_pow_zero i' (by omega)]
  exact hsort _ _ (Fin.mk_le_mk.2 hii'.le)

/-- For a slope reference listed by increasing slope, a rotation list is an initial run. -/
lemma rotList_mem_iff {l : List (Fin (m + 1))} (hl : IsRotList sd l) (a : Fin (m + 1)) :
    a ∈ l ↔ a.val < l.length := by
  classical
  obtain ⟨hnd, -, hsep⟩ := hl
  have hdown : ∀ a b, b ∈ l → a ≤ b → a ∈ l := by
    intro a b hb hab
    by_contra ha
    have h1 := hsep b hb a ha
    have h2 := hsort a b hab
    linarith
  have hcard : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  constructor
  · intro ha
    have hsub : Finset.Iic a ⊆ l.toFinset := fun b hb => by
      rw [Finset.mem_Iic] at hb
      rw [List.mem_toFinset]; exact hdown b a ha hb
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic, hcard] at this
    omega
  · intro ha
    by_contra hna
    have hsub : l.toFinset ⊆ Finset.Iio a := fun b hb => by
      rw [List.mem_toFinset] at hb
      rw [Finset.mem_Iio]
      by_contra hba
      exact hna (hdown a b hb (not_lt.1 hba))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio, hcard] at this
    omega

include hskew hup hconn hwild

/-- **Slope references in the class are rotations by `τ^j`** (PAPER-DRAFT, Theorem (canonical
companions), conclusion 1, companion form). Let `R` be a slope reference listed by increasing slope.
Every slope reference `R'` mutation equivalent to `R` is a relabelling of `rot^[j] R` for some
`j ≤ n`; `rot^[j] R` is upper labelled with companion `τ^j · U_R`. -/
theorem slopeRef_class_tau (hwin : ∀ a b, ratY sd b < sd.ρ ^ 2 * ratY sd a) {R' : Mat (m + 1)}
    (hup' : UpperLabelled R') (sd' : SpectralData R')
    (hwin' : ∀ a b, ratY sd' b < sd'.ρ ^ 2 * ratY sd' a) (hm : MutEquiv R R') :
    ∃ j ≤ m + 1, ∃ π : Equiv.Perm (Fin (m + 1)), R' = relabel π (rot^[j] R) ∧
      IsSlopeRef (rot^[j] R) ∧ companion (rot^[j] R) = tauAct^[j] (companion R) := by
  obtain ⟨l, hl, π, hR'⟩ := slopeRef_class_rotation hskew hup hconn hwild sd hwin hup' sd' hwin' hm
  set j := l.length
  have hj : j ≤ m + 1 := by
    have := hl.1.length_le_card; simpa using this
  have hmem : ∀ a, a ∈ l ↔ a ∈ initRun j := fun a => by
    rw [rotList_mem_iff sd hsort hl, mem_initRun hj]
  have hl0 : IsRotList sd (initRun j) :=
    ⟨initRun_nodup hj, initRun_sorted sd hsort hj, fun a ha b hb =>
      hl.2.2 a ((hmem a).2 ha) b (fun h => hb ((hmem b).1 h))⟩
  have hseq : mutateSeq l R = mutateSeq (initRun j) R := by
    rw [(rotList_run hskew hup hconn hwild sd hl).2, (rotList_run hskew hup hconn hwild sd hl0).2]
    congr 2
    ext a; simp only [List.mem_toFinset]; exact hmem a
  obtain ⟨-, hupj, hcj⟩ := rot_iterate hskew hup j
  have hsr : IsSlopeRef (rot^[j] R) := by
    rw [rot_iterate_eq R j] at hupj ⊢
    exact rotation_isSlopeRef hskew hup hconn hwild sd hwin hl0 _ hupj
  refine ⟨j, hj, π.trans (finRotate (m + 1) ^ j).symm, ?_, hsr, hcj⟩
  rw [hR', hseq, rot_iterate_eq R j, initRun, relabel_relabel]
  congr 1
  ext a; simp

/-- Conversely, `rot^[j] R` is a slope reference whenever the `j` smallest slopes (vertices
`0, …, j-1`) are strictly below the others. -/
theorem rot_iterate_isSlopeRef (hwin : ∀ a b, ratY sd b < sd.ρ ^ 2 * ratY sd a) {j : ℕ}
    (hj : j ≤ m + 1) (hsep : ∀ a b : Fin (m + 1), a.val < j → j ≤ b.val → ratY sd a < ratY sd b) :
    IsSlopeRef (rot^[j] R) := by
  have hl0 : IsRotList sd (initRun j) :=
    ⟨initRun_nodup hj, initRun_sorted sd hsort hj, fun a ha b hb =>
      hsep a b ((mem_initRun hj a).1 ha) (not_lt.1 fun h => hb ((mem_initRun hj b).2 h))⟩
  obtain ⟨-, hupj, -⟩ := rot_iterate hskew hup j
  rw [rot_iterate_eq R j] at hupj ⊢
  exact rotation_isSlopeRef hskew hup hconn hwild sd hwin hl0 _ hupj

end Sorted

/-! ### The packaged theorem -/

/-- Every slope reference has a relabelling listed by increasing slope. -/
lemma sorted_slopeRef {n : ℕ} {R : Mat n} (hR : IsSlopeRef R) :
    ∃ σ : Equiv.Perm (Fin n), ∃ sd0 : SpectralData (relabel σ R), IsSkew (relabel σ R) ∧
      UpperLabelled (relabel σ R) ∧ IsConnected (relabel σ R) ∧ IsWild (relabel σ R) ∧
      (∀ a b, ratY sd0 b < sd0.ρ ^ 2 * ratY sd0 a) ∧ (∀ a b, a ≤ b → ratY sd0 a ≤ ratY sd0 b) := by
  obtain ⟨hsk, hup, hconn, hwild, sd, hwin⟩ := hR
  set σ := Tuple.sort (ratY sd)
  have hmono : Monotone (ratY sd ∘ σ) := Tuple.monotone_sort _
  have hupσ := upper_of_sorted hsk hup hconn hwild sd hmono
  have hskσ : IsSkew (relabel σ R) := isSkew_relabel hsk σ
  have hconnσ : IsConnected (relabel σ R) := isConnected_relabel hconn σ
  have hwildσ : IsWild (relabel σ R) :=
    isWild_of_coxPoly_eq (coxPoly_eq_of_gram hsk hup hskσ hupσ (permMat_gram hsk hup σ hupσ)) hwild
  obtain ⟨sd0⟩ := spectralData_nonempty hskσ hupσ hconnσ hwildσ
  obtain ⟨hρ, c, hc, hr⟩ := ratY_relabel_upper hsk hup σ hupσ sd sd0
  refine ⟨σ, sd0, hskσ, hupσ, hconnσ, hwildσ, fun a b => ?_, fun a b hab => ?_⟩
  · rw [hr, hr, hρ]
    have := mul_lt_mul_of_pos_left (hwin (σ a) (σ b)) hc
    linarith
  · rw [hr, hr]
    exact mul_le_mul_of_nonneg_left (hmono hab) hc.le

/-- **Canonical companions** (PAPER-DRAFT, "Theorem (canonical companions)", conclusions 1 and 3).
Let `B` be mutation equivalent to a connected acyclic quiver with indefinite Cartan form (connected,
wild, mutation-acyclic). Then its class contains a slope reference `R`, listed by increasing slope,
such that
1. every slope reference `R'` of the class is a relabelling of a rotation `rot^[j] R` (`j ≤ n`), which
   is itself a slope reference with companion `τ^j · U_R`;
2. for every `B'` with a slope reference `R'` in its class: `B ~ B'` iff `R'` is a relabelling of some
   `rot^[j] R` (at most `n + 1` isomorphism tests of weighted digraphs). -/
theorem canonical_companions {B Q : Mat (m + 1)} (hQ : IsSkew Q) (ha : IsAcyclic Q)
    (hconn : IsConnected Q) (hnpsd : ¬ IsPSD (cartan Q)) (hBQ : MutEquiv B Q) :
    ∃ R : Mat (m + 1), IsSlopeRef R ∧ MutEquiv B R ∧
      (∀ R', IsSlopeRef R' → MutEquiv B R' → ∃ j ≤ m + 1, ∃ π : Equiv.Perm (Fin (m + 1)),
        R' = relabel π (rot^[j] R) ∧ IsSlopeRef (rot^[j] R) ∧
          companion (rot^[j] R) = tauAct^[j] (companion R)) ∧
      (∀ B' R', IsSlopeRef R' → MutEquiv B' R' →
        (MutEquiv B B' ↔ ∃ j ≤ m + 1, ∃ π : Equiv.Perm (Fin (m + 1)), R' = relabel π (rot^[j] R))) := by
  obtain ⟨R1, hR1, hQR1⟩ := exists_slopeRef hQ ha hconn hnpsd
  obtain ⟨σ, hsorted⟩ := sorted_slopeRef hR1
  suffices key : ∀ R : Mat (m + 1), MutEquiv B R → (∃ sd : SpectralData R, IsSkew R ∧
      UpperLabelled R ∧ IsConnected R ∧ IsWild R ∧ (∀ a b, ratY sd b < sd.ρ ^ 2 * ratY sd a) ∧
      (∀ a b, a ≤ b → ratY sd a ≤ ratY sd b)) → ∃ R : Mat (m + 1), IsSlopeRef R ∧ MutEquiv B R ∧
      (∀ R', IsSlopeRef R' → MutEquiv B R' → ∃ j ≤ m + 1, ∃ π : Equiv.Perm (Fin (m + 1)),
        R' = relabel π (rot^[j] R) ∧ IsSlopeRef (rot^[j] R) ∧
          companion (rot^[j] R) = tauAct^[j] (companion R)) ∧
      (∀ B' R', IsSlopeRef R' → MutEquiv B' R' →
        (MutEquiv B B' ↔ ∃ j ≤ m + 1, ∃ π : Equiv.Perm (Fin (m + 1)), R' = relabel π (rot^[j] R))) from
    key _ ((hBQ.trans hQR1).trans (CKWild.mutEquiv_relabel_right R1 σ)) hsorted
  intro R hBR ⟨sd, hsk, hup, hconnR, hwild, hwin, hsort⟩
  have hclass : ∀ R', IsSlopeRef R' → MutEquiv R R' → ∃ j ≤ m + 1, ∃ π : Equiv.Perm (Fin (m + 1)),
      R' = relabel π (rot^[j] R) ∧ IsSlopeRef (rot^[j] R) ∧
        companion (rot^[j] R) = tauAct^[j] (companion R) := by
    intro R' hR' hm
    obtain ⟨-, hup', -, -, sd', hwin'⟩ := hR'
    exact slopeRef_class_tau hsk hup hconnR hwild sd hsort hwin hup' sd' hwin' hm
  refine ⟨R, ⟨hsk, hup, hconnR, hwild, sd, hwin⟩, hBR, fun R' hR' hm => hclass R' hR'
    (hBR.symm.trans hm), fun B' R' hR' hm' => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨j, hj, π, hπ, -, -⟩ := hclass R' hR' ((hBR.symm.trans h).trans hm')
    exact ⟨j, hj, π, hπ⟩
  · rintro ⟨j, -, π, rfl⟩
    have hRj : MutEquiv R (relabel π (rot^[j] R)) := by
      rw [rot_iterate_eq R j, relabel_relabel]; exact mutEquiv_relabel_rotation R _ _
    exact (hBR.trans hRj).trans hm'.symm

end CK

end QuiverMutation

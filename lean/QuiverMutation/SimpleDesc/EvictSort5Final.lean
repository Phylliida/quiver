import QuiverMutation.SimpleDesc.EvictSort5Bound

/-!
# LEVICT step 5: the oracle's step counts on the blocks of a run

`sortBlockC_cost`, `sortBlockC_cost_pd`: on a component `C = comp G A j` of a run (`CtxOK`, `GI`, correct block
data) the oracle takes `≤ sort5K · (m (⌊log₂ m⌋ + 1) + 1)` steps, and `≤ sort5K · (m + 1)` steps on a PD component
with at most four positive pairings (Lemma 6.5), `m = |C|` — **under the identification hypothesis `IdOK`**
(blocks with more than nine nodes are identified by the walks). `IdOK` follows from the classification of connected
PD/affine diagrams (`idOK_of_block`); the unconditional bounds are `sortBlockC_cost'`, `sortBlockC_cost_pd'`
(`EvictSort5IdFinal.lean`).
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed

variable {n : ℕ} {c : Ctx n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}

lemma blk_length {C : Finset (Fin n)} {W : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)} {pv : Vec n}
    (hB : BlkOK c C W Cl nb pv) : Cl.length = C.card := by
  rw [← List.toFinset_card_of_nodup hB.nodup]; congr 1; ext l; rw [List.mem_toFinset, hB.mem]

/-- The local affine test is PHASE's test. -/
lemma gbtest_eq (hgi : GI c A b) (hj : j ∈ A) {W : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
    {pv : Vec n} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv) :
    (Cl.all fun l => decide (gbL c nb b l = 0)) = decide (∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) := by
  have hnb : NbOK c (Phase.comp c.G A j) nb := ⟨hB.nbr, hB.nbNodup⟩
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  simp only [decide_eq_true_eq]
  constructor
  · intro h l hl; rw [← gbL_eq hnb hgi.ok.zero hl]; exact h l ((hB.mem l).2 hl)
  · intro h l hl; rw [gbL_eq hnb hgi.ok.zero ((hB.mem l).1 hl)]; exact h l ((hB.mem l).1 hl)

/-- **Step count of the step-5 oracle on a block of a run** (identification hypothesis `IdOK`). -/
theorem sortBlockC_cost (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
    (hid : IdOK c (Phase.comp c.G A j) b Cl nb pv) (F : EvFuel) (hY : ℤ) :
    (sortBlockC c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤
      sort5K * ((Phase.comp c.G A j).card * (Nat.log 2 (Phase.comp c.G A j).card + 1) + 1) := by
  have hnb : NbOK c (Phase.comp c.G A j) nb := ⟨hB.nbr, hB.nbNodup⟩
  have hdeg : ∀ l ∈ Cl, (nb l).length ≤ 4 := fun l hl =>
    blk_deg_le_four hc hgi hj hnb l ((hB.mem l).1 hl)
  rw [← blk_length hB]
  exact sortBlockC_cost_of c F _ b W Cl nb pv hY hdeg hid

/-- **Step count of the step-5 oracle on a PD block of a run with at most four positive pairings** (Lemma 6.5;
identification hypothesis `IdOK`). -/
theorem sortBlockC_cost_pd (hc : CtxOK c) (hgi : GI c A b) (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)}
    {nb : Fin n → List (Fin n)} (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
    (hid : IdOK c (Phase.comp c.G A j) b Cl nb pv) (hpd : ¬ ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0)
    (hpos : ((Phase.comp c.G A j).filter fun l => 0 < c.p W l).card ≤ 4) (F : EvFuel) (hY : ℤ) :
    (sortBlockC c F (Phase.comp c.G A j) b W Cl nb pv hY).cost ≤ sort5K * ((Phase.comp c.G A j).card + 1) := by
  have hnb : NbOK c (Phase.comp c.G A j) nb := ⟨hB.nbr, hB.nbNodup⟩
  have hdeg : ∀ l ∈ Cl, (nb l).length ≤ 4 := fun l hl =>
    blk_deg_le_four hc hgi hj hnb l ((hB.mem l).1 hl)
  have hpd' : (Cl.all fun l => decide (gbL c nb b l = 0)) = false := by
    rw [gbtest_eq hgi hj hB]; simpa using hpd
  have hpos' : ((Phase.comp c.G A j).filter fun l => 0 < pv l).card ≤ 4 := by
    have : (Phase.comp c.G A j).filter (fun l => 0 < pv l) = (Phase.comp c.G A j).filter (fun l => 0 < c.p W l) :=
      Finset.filter_congr fun l hl => by rw [hB.pv l hl]
    rw [this]; exact hpos
  rw [← blk_length hB]
  exact sortBlockC_cost_pd_of c F _ b W Cl nb pv hY hdeg hnb hid hpd' hpos'

end QuiverMutation.SimpleDesc.EvictSort5

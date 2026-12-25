import QuiverMutation.SimpleDesc.EvictBitsOrcBMag

/-!
# LEVICT bit costs: the fold, the corrections and the reflection of the oracle

* `mx_corrLB_le`: `corrLB` records at most `V` along an invariant of the visited states; instances
  `mx_corrLB_pd` (PD block, `evBits_pdBulk`) and `mx_corrLB_aff` (after the fold, `evBits_fold`).
* `mx_gsolveF`: the solver of the fold on the block data (`evBits_solve`, `gsolveB_mx`).
* `foldLX_le`: the second tick of `foldTLB` (`evBits_fold`); `reflLX_le`: the reflection (`evBits_fallback`).
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

/-- `corrLB` along an invariant `Inv i W pv` of the visited states (index `i ≤ N`). -/
lemma mx_corrLB_le (c : Ctx n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n)) (Inv : ℕ → Vec n → Vec n → Prop)
    (N V : ℕ) (hstep : ∀ i W pv l, Inv i W pv → leastPos (fun l => 0 < pv l) Cl = some l →
      Inv (i + 1) (W + pv l • ev l) (updP c nb pv l))
    (hX : ∀ i W pv, i ≤ N → Inv i W pv → opX (c.cmag + nrmZ W + nrmL Cl pv) ≤ V) :
    ∀ k i W pv, Inv i W pv → i + k ≤ N → (corrLB c Cl nb k W pv).mx ≤ V
  | 0, _, _, _, _, _ => by simp [corrLB]
  | k + 1, i, W, pv, hI, hk => by
    have hXi := hX i W pv (by omega) hI
    have h1 : opX (n + nrmL Cl pv) ≤ V :=
      le_trans (opX_mono (by unfold Ctx.cmag; omega)) hXi
    simp only [corrLB, BC.mx_bind, mx_btick]
    refine max_le h1 ?_
    rcases hl : leastPos (fun l => 0 < pv l) Cl with _ | l
    · simp
    · simp only [BC.mx_bind, mx_btick]
      exact max_le hXi (mx_corrLB_le c Cl nb Inv N V hstep hX k (i + 1) _ _ (hstep i W pv l hI hl) (by omega))

/-- The correction states with correct pairings on the block. -/
def CorrInv (c : Ctx n) (C : Finset (Fin n)) (W₀ : Vec n) (i : ℕ) (W pv : Vec n) : Prop :=
  CorrReach c C W₀ i W ∧ ∀ l ∈ C, pv l = c.p W l

lemma corrInv_step {c : Ctx n} {C : Finset (Fin n)} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
    (hnb : NbOK c C nb) (hCl : ∀ l, l ∈ Cl ↔ l ∈ C) (W₀ : Vec n) :
    ∀ i W pv l, CorrInv c C W₀ i W pv → leastPos (fun l => 0 < pv l) Cl = some l →
      CorrInv c C W₀ (i + 1) (W + pv l • ev l) (updP c nb pv l) := by
  intro i W pv l hI hl
  obtain ⟨hlm, hpos, -⟩ := leastPos_some _ Cl l hl
  have hlC := (hCl l).1 hlm
  have hpl : pv l = c.p W l := hI.2 l hlC
  refine ⟨?_, updP_correct hnb hI.2 hlC⟩
  have e : W + pv l • ev l = c.fire W l := by rw [hpl]; rfl
  rw [e]; exact hI.1.succ hlC (by rw [← hpl]; exact hpos)

section Call

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel}
include hU hs hZ

variable {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x : Fin n}
  (hc : choosePair c.E c.h = some (x, c.y)) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j : Fin n}
  (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
  (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv) (hP : ∀ V B, StP c V B W) {hY : ℤ} (hhY : hY = c.ht W)
include hR hc hgi hj hB hP hhY

/-- A correction-state bound: `opX` of the magnitudes is `≤ lamE^8100` if entries and pairings are `≤ bitV`. -/
lemma corr_opX {W' pv' : Vec n} (hW : ∀ l, |W' l| ≤ bitV s n Z) (hp : ∀ l ∈ Phase.comp c.G A j, |pv' l| ≤ bitV s n Z) :
    (opX (c.cmag + nrmZ W' + nrmL Cl pv') : ℤ) ≤ lamE s n Z ^ 8100 := by
  obtain ⟨hmag, -, hlen, hL2, hn, hZ1, -, -, hnL, -⟩ := call_mag hU hs hZ hR hc hgi hB hP hhY
  have h1 := nrmZ_le hW
  have h2 := nrmL_le (l := Cl) (v := pv') fun m hm => hp m ((hB.mem m).1 hm)
  rw [bitV_eq] at h1 h2
  have hlen' : (Cl.length : ℤ) ≤ n := by exact_mod_cast hlen
  have hc0 : ((c.cmag : ℕ) : ℤ) ≤ lamE s n Z ^ 380 := le_trans (Nat.cast_le.2 (by omega)) hmag
  have hb : ((c.cmag + nrmZ W' + nrmL Cl pv' : ℕ) : ℤ) ≤ lamE s n Z ^ 2003 := by
    have a1 : lamE s n Z ^ 380 ≤ lamE s n Z ^ 2000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have a2 : (n : ℤ) * lamE s n Z ^ 2000 ≤ lamE s n Z * lamE s n Z ^ 2000 :=
      mul_le_mul_of_nonneg_right hnL (by positivity)
    have a3 : (Cl.length : ℤ) * lamE s n Z ^ 2000 ≤ (n : ℤ) * lamE s n Z ^ 2000 :=
      mul_le_mul_of_nonneg_right hlen' (by positivity)
    have h4 : (3 : ℤ) ≤ lamE s n Z * lamE s n Z := by nlinarith
    have a4 : 3 * (lamE s n Z * lamE s n Z ^ 2000) ≤
        (lamE s n Z * lamE s n Z) * (lamE s n Z * lamE s n Z ^ 2000) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have e : (lamE s n Z * lamE s n Z) * (lamE s n Z * lamE s n Z ^ 2000) = lamE s n Z ^ 2003 := by ring
    have a5 : lamE s n Z ^ 2000 ≤ lamE s n Z * lamE s n Z ^ 2000 := le_mul_of_one_le_left (by positivity) (by linarith)
    push_cast; linarith
  exact le_trans (opX_le_pow hL2 hb) (pow_le_pow_right₀ (by linarith) (by norm_num))

/-- **Corrections of a PD block** record `≤ lamE^8100`. -/
lemma mx_corrLB_pd (hpd : ¬ ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) (k : ℕ) :
    ((corrLB c Cl nb k W pv).mx : ℤ) ≤ lamE s n Z ^ 8100 := by
  have hbulk := (evBits_pdBulk hU hs hZ hR hc (hP W ∅) hgi hj hpd).1
  have hnb : NbOK c (Phase.comp c.G A j) nb := ⟨hB.nbr, hB.nbNodup⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ, (V : ℤ) = lamE s n Z ^ 8100 :=
    ⟨(lamE s n Z ^ 8100).toNat, Int.toNat_of_nonneg (by positivity)⟩
  rw [← hV]
  refine Nat.cast_le.2 (mx_corrLB_le c Cl nb (CorrInv c (Phase.comp c.G A j) W) k V (corrInv_step hnb hB.mem W)
    (fun i W' pv' _ hI => ?_) k 0 W pv ⟨CorrReach.zero, hB.pv⟩ (by omega))
  obtain ⟨hW', hp', -⟩ := (hbulk i W' hI.1).2
  have := corr_opX hU hs hZ hR hc hgi hj hB hP hhY (W' := W') (pv' := pv') hW'
    (fun l hl => by rw [hI.2 l hl]; exact hp' l)
  rw [← hV] at this; exact_mod_cast this

end Call

end QuiverMutation.SimpleDesc.EvictSort5

import QuiverMutation.SimpleDesc.EvictBitCostPrune
import QuiverMutation.SimpleDesc.EvictBitsStep

/-!
# Local eviction with bit costs: context bounds and the worklist replay

* `CBE s Z c`: the pairing matrix and heights of a call context are `≤ bitV` (`cbe_of_reach`: every call context of
  a reachable outer state, LBITS' `evBits_outer`); then `cmag ≤ 3·lamE^2004` and a tick bound `opX b` with
  `b ≤ 8·lamE^2004` is `≤ VbE` (`opX_le_VbE8`).
* `repCB_bnd`: every operand bound of the instrumented worklist replay is `≤ VbE`, as long as its totals are bounded
  (`TotB`, LBITS' `evBits_replay` for the totals `RepR` of the replay from a state), the maintained pairings are
  `p_W` on the block and `0` off it, and `h(Y) = ht W`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-- Bounds of a call context. -/
structure CBE (s Z : ℕ) (c : Ctx n) : Prop where
  n1 : 1 ≤ n
  Z1 : 1 ≤ Z
  G : ∀ a b, |c.G a b| ≤ bitV s n Z
  h : ∀ j, |c.h j| ≤ bitV s n Z

section CBEs

variable {s Z : ℕ}

lemma bitV_nonneg : 0 ≤ bitV s n Z := by unfold bitV; positivity

lemma cbe_of_reach {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
    (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel} (hn : 1 ≤ n) (hZ1 : 1 ≤ Z) {τ : ℕ} {c : Ctx n}
    (hR : ReachEv F U h₀ τ c.E c.h) : CBE s Z c := by
  obtain ⟨-, hh, hE, -⟩ := evBits_outer hU hs hZ hR
  refine ⟨hn, hZ1, fun a b => (hE a b).2, fun j => ?_⟩
  have h1 := hh j
  have h2 := twoZ_le_lam (s := s) (Z := Z) hn
  have h3 : lamE s n Z ≤ bitV s n Z := le_bitV hn hZ1 (k := 1) (by norm_num) (by simp)
  rw [abs_of_pos h1.1]; linarith [h1.2]

lemma CBE.cmag {c : Ctx n} (hc : CBE s Z c) : (c.cmag : ℤ) ≤ 3 * lamE s n Z ^ 2004 := by
  have h1 := nrmM_le_V hc.n1 hc.Z1 hc.G
  have h2 := nrmZ_le_V hc.n1 hc.Z1 hc.h
  have h3 := n_le_L4 (s := s) hc.n1 hc.Z1
  unfold Ctx.cmag; push_cast; linarith

lemma CBE.nG {c : Ctx n} (hc : CBE s Z c) : (nrmM c.G : ℤ) ≤ lamE s n Z ^ 2004 := nrmM_le_V hc.n1 hc.Z1 hc.G

lemma CBE.vec {c : Ctx n} (hc : CBE s Z c) {v : Vec n} (h : ∀ i, |v i| ≤ bitV s n Z) :
    (nrmZ v : ℤ) ≤ lamE s n Z ^ 2004 := nrmZ_le_V hc.n1 hc.Z1 h

lemma CBE.nat {c : Ctx n} (hc : CBE s Z c) {x : ℤ} (h : |x| ≤ bitV s n Z) :
    ((x.natAbs : ℕ) : ℤ) ≤ lamE s n Z ^ 2004 := natAbs_le_L4 hc.n1 hc.Z1 h

lemma CBE.nle {c : Ctx n} (hc : CBE s Z c) : (n : ℤ) ≤ lamE s n Z ^ 2004 := n_le_L4 hc.n1 hc.Z1

/-- A tick with `b ≤ 8·lamE^2004` has `opX b ≤ VbE`. -/
lemma opX_le_VbE8 {c : Ctx n} (hc : CBE s Z c) {b : ℕ} (hb : (b : ℤ) ≤ 8 * lamE s n Z ^ 2004) :
    opX b ≤ VbE s n Z := by
  refine opX_le_VbE hc.n1 hc.Z1 (le_trans hb ?_)
  have hL := lam_two (s := s) hc.n1 hc.Z1
  have h0 : (0 : ℤ) ≤ lamE s n Z ^ 2004 := le_of_lt (pow_pos (lamE_pos hc.n1 hc.Z1) _)
  have h8 : (8 : ℤ) ≤ lamE s n Z ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hL 3; norm_num at this; linarith
  calc 8 * lamE s n Z ^ 2004 ≤ lamE s n Z ^ 3 * lamE s n Z ^ 2004 := by gcongr
    _ = lamE s n Z ^ 2007 := by ring
    _ ≤ lamE s n Z ^ 16000 := lam_pow_mono hc.n1 hc.Z1 (by norm_num)

end CBEs

/-! ### The worklist replay -/

section Rep

variable {s Z : ℕ} {c : Ctx n} (hc : CBE s Z c) {C : Finset (Fin n)} {nb : Fin n → List (Fin n)}
  (hnb : ∀ l ∈ C, nb l = nbL c C l) {W₀ : Vec n}
  (hst : ∀ W', RepR c C W₀ W' → TotB c (bitV s n Z) W')
include hc hnb hst

lemma xR_le {W pv : Vec n} {hY : ℤ} (hR : RepR c C W₀ W) (hpv : ∀ u, pv u = if u ∈ C then c.p W u else 0)
    (hhY : hY = c.ht W) : xR c W pv hY ≤ VbE s n Z := by
  obtain ⟨t1, t2, t3⟩ := hst W hR
  have h1 := hc.cmag
  have h2 := hc.vec t1
  have h3 : (nrmZ pv : ℤ) ≤ lamE s n Z ^ 2004 := hc.vec fun u => by
    rw [hpv u]; split_ifs
    · exact t2 u
    · simp only [abs_zero]; exact bitV_nonneg
  have h4 := hc.nat (x := hY) (by rw [hhY]; exact t3)
  refine opX_le_VbE8 hc ?_
  simp only [Nat.cast_add]; linarith

/-- **Operand bound of the worklist replay.** -/
theorem repCB_bnd : ∀ (k : ℕ) (W pv : Vec n) (hY : ℤ) (Q : List (Fin n)), RepR c C W₀ W →
    (∀ u, pv u = if u ∈ C then c.p W u else 0) → hY = c.ht W → (repCB c C nb k W pv hY Q).mx ≤ VbE s n Z
  | _, _, _, _, [], _, _, _ => by cases ‹ℕ› <;> exact Nat.zero_le _
  | 0, _, _, _, _ :: _, _, _, _ => Nat.zero_le _
  | k + 1, W, pv, hY, l :: Q, hR, hpv, hhY => by
    have hX := xR_le hc hnb hst hR hpv hhY
    simp only [repCB, BC.mx_bind, mx_btick]
    refine max_le hX ?_
    by_cases h1 : l ∈ C ∧ 0 < pv l
    · simp only [if_pos h1, BC.mx_bind, mx_btick]
      refine max_le hX ?_
      have hpl : pv l = c.p W l := by rw [hpv l, if_pos h1.1]
      have hht : hY - pv l * c.h l = c.ht (c.fire W l) := by
        rw [hhY, hpl]; unfold Ctx.fire; rw [ht_fire]
      rcases hh : hcheck c.H (hY - pv l * c.h l) with _ | ε | _
      · have hR' : RepR c C W₀ (c.fire W l) := hR.step h1.1 (by rw [← hpl]; exact h1.2) (by rw [← hht]; exact hh)
        have hfire : W + pv l • ev l = c.fire W l := by rw [hpl]; rfl
        refine repCB_bnd k _ _ _ _ (by rw [hfire]; exact hR') (fun u => ?_) (by rw [hht, hfire])
        by_cases hu : u ∈ C
        · rw [if_pos hu, pvW_inv hnb (fun v hv => by rw [hpv v, if_pos hv]) h1.1 u hu]
        · rw [if_neg hu]
          unfold pvW
          rw [if_neg (fun h => by
            rcases h with h | h
            · exact hu (h ▸ h1.1)
            · rw [hnb l h1.1] at h; exact hu (mem_nbL.1 h).1), hpv u, if_neg hu]
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · simp only [if_neg h1]
      exact repCB_bnd k W pv hY Q hR hpv hhY

end Rep

end QuiverMutation.SimpleDesc.Evict

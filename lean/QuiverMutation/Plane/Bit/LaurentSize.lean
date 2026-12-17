import QuiverMutation.Plane.Bit.Polynomial
import QuiverMutation.Plane.Laurent.SplitSize
/-! No compatibility assumption on the input. The bound on the exponent
of an edge uses chord splitting, not the existence of a target chamber. -/
namespace QuiverMutation.Plane.Bit
open Laurent Dyadic Exact Matrix
variable {n m s : ℕ} {B : Mat (m+1)}

def inputW (n s : ℕ) := 2*n+s+4
def laurentW (n s : ℕ) := berkW n (inputW n s) n

lemma input_abs (B : Mat n) (i j) : |B i j| ≤ (2:ℤ)^(maxAbs B).size := by
  apply (abs_le_maxAbs B i j).trans; exact_mod_cast (Nat.lt_size_self (maxAbs B)).le

lemma phase_abs (k : ℤ) : |parity k| = 1 := by simp [parity,abs_pow]

lemma short_cleared (hb : IsSkew B) (co : IsConnected B) :
    Short (inputW (m+1) (maxAbs B).size) (cleared B) := by
  let s := (maxAbs B).size
  intro i j;rw [cleared,Matrix.of_apply]
  split
  · have h (k) (hk : k ≤ m+2) : Span (m+3) (mono k 1) := by
      exact ⟨by rw [length_mono];omega,by rw [lnorm_mono,abs_one];exact one_le_pow₀ (by decide)⟩
    exact ((h _ (by omega)).add (h _ (by omega))).mono (by unfold inputW;omega)
  · have le : power B i j ≤ (m:ℤ)+1 := by
      unfold power;by_cases z : B i j = 0
      · simp [coeff,z];omega
      · have h := (abs_le.mp (coeff_bound hb co z)).2;split <;> omega
    refine ⟨?_,?_⟩
    · rw [length_mono];unfold inputW;omega
    · rw [lnorm_mono,abs_mul,abs_neg,phase_abs,mul_one]
      exact (input_abs B i j).trans (pow_le_pow_right₀ (by decide) (by unfold inputW;omega))

lemma mag_of_sym (B : Mat (m+1)) (i j) : |sym B i j| ≤ (2:ℤ)^((maxAbs B).size+1) := by
  rw [sym];split
  · rw [abs_of_pos (by decide),pow_succ];have := one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2) (n := (maxAbs B).size);omega
  · rw [abs_mul,abs_neg,phase_abs,mul_one];exact (input_abs B i j).trans (pow_le_pow_right₀ (by decide) (by omega))

lemma det_list (hb : IsSkew B) (co : IsConnected B) : Span (laurentW (m+1) (maxAbs B).size) (Laurent.char B) :=
  (det_span (short_cleared hb co)).drop _
lemma col_list (hb : IsSkew B) (co : IsConnected B) (i j : Fin (m+1)) :
    Span (laurentW (m+1) (maxAbs B).size) (adjP (cleared B) i j) :=
  adj_span (short_cleared hb co) (by unfold inputW;omega) i j

lemma l_bound (B : Mat n) : bound n (maxAbs B) ≤ 2 ^ SelC.aS n (maxAbs B).size := by
  have h := SelC.Sb_le_two_pow (n := n) (SelC.betaW_le_two_pow B)
  cases n with
  | zero => simp [bound,SelC.aS]
  | succ n =>
    refine le_trans ?_ h
    unfold bound DecideW.Sb DecideW.ePhi DecideW.aW DecideW.betaW
    have he : 1+maxAbs B ≤ (n+1)*(1+2*max 1 (maxAbs B)) := by rw [Nat.succ_mul];omega
    gcongr

/-- One general query to the sign procedure, using the integer bracket `[0,S]`. -/
def sc (n S : ℕ) (f p : Poly) : Costed SignType :=
  ⟨signOf f n 1 S 0 S (1*n-1) p,signCost n 1 S 0 S (1*n-1) p⟩
lemma sc_cost {p : Poly} (h : Span s p) (f : Poly) {S l : ℕ} (lo : 1 ≤ S) (hi : S ≤ 2^l) :
    (sc n S f p).cost ≤ SelC.sigB n s (1*n-1) l s := by
  have hS : (1:ℚ) ≤ S := by exact_mod_cast lo
  have mag : lnorm p ≤ ((2^s:ℕ):ℤ) := by rw [Int.natCast_pow];exact h.mag
  exact (signCost_le _ _ _ p hS (by linarith) h.len mag).trans
    (SelC.signCostB_le_sigB _ _ _ hi le_rfl)

lemma switch_cost (hb : IsSkew B) (co : IsConnected B) (i r : Fin (m+1)) :
    (sc (m+1) (bound (m+1) (maxAbs B)) (Laurent.char B) (adjP (cleared B) i r)).cost ≤
      SelC.sigB (m+1) (laurentW (m+1) (maxAbs B).size) (1*(m+1)-1) (SelC.aS (m+1) (maxAbs B).size)
        (laurentW (m+1) (maxAbs B).size) :=
  sc_cost (col_list hb co i r) _ (by unfold bound;omega) (l_bound B)
end QuiverMutation.Plane.Bit

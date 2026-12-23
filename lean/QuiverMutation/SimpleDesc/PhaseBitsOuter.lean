import QuiverMutation.SimpleDesc.PhaseOuter

/-!
# PHASE bit sizes, part 1: the outer loop (`PHASE-PROOF.md` §11 "Bits"; SDESC-PROOF §10)

The reachable states of the outer loop of `descendPh` are described by the inductive predicate
`ReachPh F U h₀ τ E h` (`τ` = number of frame writes so far). For `U` with unit diagonal, `|U i j| ≤ s`,
`|h₀ j| < 2^Z` and inner fuels with `PhaseFuelOK F n Z` (e.g. `phaseFuel n Z`):

* `ReachPh.bounds`: heights stay in `[1, 2^Z)`, `|E a b| ≤ s · 4^((Z+1)τ)`, and `τ + Phi E h` is at most the
  initial potential;
* `ReachPh.tau_le`: `τ ≤ 22·n·(n+1)·Z + n` (so `τ < outerFuel n Z`);
* `stepPh_colN`: every frame write `M` has column `ℓ₁` norms `≤ 2^(Z+1)`: a call column `ε(e_y − W)` has norm
  `1 + ‖W‖₁ ≤ 1 + 3H/2` (`QC`: `W ≥ 0`, `h·W ≤ 3H/2`, heights `≥ 1`), a pair-division column `≤ 2j + 3 ≤ 2H + 1`;
* `stepPh_bounds`: the entries of `M`, of `Mᵀ E` and of `Mᵀ E M` (`≤ 2^(Z+1)`, `≤ 2^(Z+1) B`, `≤ 4^(Z+1) B`).

So after `τ ≤ 22n(n+1)Z + n` writes all entries have `log₂ s + 2(Z+1)τ = O(log s + n²Z²)` bits (§11).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

/-! ### Column norms and congruences -/

/-- The `ℓ₁` norm of column `a`. -/
def colN (M : Mat n) (a : Fin n) : ℤ := ∑ k, |M k a|

lemma colN_nonneg (M : Mat n) (a : Fin n) : 0 ≤ colN M a := sum_nonneg fun _ _ => abs_nonneg _

lemma colN_eq_col (M : Mat n) (a : Fin n) : colN M a = ∑ k, |col M a k| := rfl

lemma abs_entry_le_colN (M : Mat n) (k a : Fin n) : |M k a| ≤ colN M a :=
  single_le_sum (f := fun k => |M k a|) (fun _ _ => abs_nonneg _) (mem_univ k)

/-- Entries of `Mᵀ E`. -/
lemma abs_mulT_le {E M : Mat n} {B K : ℤ} (hB : ∀ a b, |E a b| ≤ B) (hK : ∀ a, colN M a ≤ K)
    (a b : Fin n) : |(Mᵀ * E) a b| ≤ K * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB a b)
  rw [mul_apply]
  calc |∑ k, Mᵀ a k * E k b| ≤ ∑ k, |Mᵀ a k * E k b| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, |M k a| * B := sum_le_sum fun k _ => by
        rw [abs_mul, transpose_apply]; exact mul_le_mul_of_nonneg_left (hB k b) (abs_nonneg _)
    _ = colN M a * B := by rw [colN, sum_mul]
    _ ≤ K * B := mul_le_mul_of_nonneg_right (hK a) hB0

/-- Entries of the congruence `Mᵀ E M`. -/
lemma abs_congr_le {E M : Mat n} {B K : ℤ} (hB : ∀ a b, |E a b| ≤ B) (hK : ∀ a, colN M a ≤ K)
    (a b : Fin n) : |(Mᵀ * E * M) a b| ≤ K * K * B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB a b)
  have hK0 : 0 ≤ K := le_trans (colN_nonneg M a) (hK a)
  rw [mul_apply]
  calc |∑ k, (Mᵀ * E) a k * M k b| ≤ ∑ k, |(Mᵀ * E) a k * M k b| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, K * B * |M k b| := sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_mulT_le hB hK a k) (abs_nonneg _)
    _ = K * B * colN M b := by rw [colN, mul_sum]
    _ ≤ K * B * K := mul_le_mul_of_nonneg_left (hK b) (mul_nonneg hK0 hB0)
    _ = K * K * B := by ring

lemma sum_abs_ev (a : Fin n) : ∑ k, |ev a k| = 1 := by
  rw [sum_eq_single a (fun k _ hk => by simp [ev, hk]) (by simp)]
  simp [ev]

lemma sum_abs_comb (x y : Fin n) (u v : ℤ) : ∑ k, |(u • ev x + v • ev y) k| ≤ |u| + |v| := by
  calc ∑ k, |(u • ev x + v • ev y) k| ≤ ∑ k, (|u| * |ev x k| + |v| * |ev y k|) := sum_le_sum fun k _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ = |u| + |v| := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_abs_ev, sum_abs_ev]; ring

lemma sum_abs_call (y : Fin n) (W : Vec n) {ε : ℤ} (hε : |ε| ≤ 1) :
    ∑ k, |(ε • (ev y - W)) k| ≤ 1 + ∑ k, |W k| := by
  calc ∑ k, |(ε • (ev y - W)) k| ≤ ∑ k, (|ev y k| + |W k|) := sum_le_sum fun k _ => by
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul]
        calc |ε| * |ev y k - W k| ≤ 1 * |ev y k - W k| := mul_le_mul_of_nonneg_right hε (abs_nonneg _)
          _ ≤ |ev y k| + |W k| := by rw [one_mul]; exact abs_sub _ _
    _ = 1 + ∑ k, |W k| := by rw [sum_add_distrib, sum_abs_ev]

lemma colN_colOp (y : Fin n) (v : Vec n) (a : Fin n) :
    colN (colOp y v) a = if a = y then ∑ k, |v k| else 1 := by
  rw [colN_eq_col, col_colOp]
  split_ifs
  · rfl
  · exact sum_abs_ev a

lemma colN_pdiv {x y : Fin n} (hxy : x ≠ y) {j : ℤ} (hj : 0 ≤ j) (a : Fin n) :
    colN (pdivMat x y j) a ≤ 2 * j + 3 := by
  rw [colN_eq_col, col_pdiv x y hxy]
  split_ifs
  · rw [sub_eq_add_neg, ← neg_smul]
    have h1 := sum_abs_comb x y (1 + j) (-j)
    rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ 1 + j), abs_neg, abs_of_nonneg hj] at h1
    omega
  · have h1 := sum_abs_comb x y (-(j + 2)) (j + 1)
    rw [abs_neg, abs_of_nonneg (by omega : (0 : ℤ) ≤ j + 2), abs_of_nonneg (by omega : (0 : ℤ) ≤ j + 1)] at h1
    omega
  · rw [sum_abs_ev]; omega

lemma colN_signMat (h₀ : Vec n) (a : Fin n) : colN (signMat h₀) a = 1 := by
  unfold colN signMat
  rw [sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp only [diagonal_apply_eq]
  split_ifs <;> simp

/-! ### The end of a call -/

lemma sum_abs_le_dot {c : Ctx n} (hc : CtxOK c) {W : Vec n} (hW : ∀ l, 0 ≤ W l) :
    ∑ k, |W k| ≤ c.h ⬝ᵥ W := by
  unfold dotProduct
  exact sum_le_sum fun k _ => by
    rw [abs_of_nonneg (hW k)]; have := hc.hpos k; nlinarith [hW k]

/-- **A committed call** has `2‖W‖₁ ≤ 3H` (a flip leaves `|h| ≤ H/2`; §11). -/
lemma QC.two_sum_le {c : Ctx n} (hc : CtxOK c) {W : Vec n} {ε : ℤ} (hq : QC c W ε) :
    2 * ∑ k, |W k| ≤ 3 * c.H := by
  obtain ⟨hW0, -, hcase⟩ := hq
  have h1 := sum_abs_le_dot hc hW0
  have hht : c.ht W = c.H - c.h ⬝ᵥ W := rfl
  have hH := hc.Hpos
  have : -c.H ≤ 2 * c.ht W := by
    rcases hcase with ⟨-, h2, h3⟩ | ⟨-, h2, -⟩ | ⟨-, h2, -, -⟩ <;> omega
  omega

lemma QC.eps {c : Ctx n} {W : Vec n} {ε : ℤ} (hq : QC c W ε) : |ε| ≤ 1 := by
  obtain ⟨-, -, hcase⟩ := hq
  rcases hcase with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

/-! ### One outer iteration -/

section Step

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- **Column norms of a frame write** are `≤ 2^(Z+1)` (§11; SDESC-PROOF §10). -/
theorem stepPh_colN {F : Fuel} {Z : ℕ} (hF : PhaseFuelOK F n Z) {E : Mat n} {h : Vec n} {Mt : Mat n}
    (hFi : FInv U h₀ E h Mt) (hZ : ∀ j, h j < 2 ^ Z) {M : Mat n} (hs : stepPh F E h = .next M) (a : Fin n) :
    colN M a ≤ 2 ^ (Z + 1) := by
  have hpos := hFi.pos
  have h2 : (2 : ℤ) ^ (Z + 1) = 2 * 2 ^ Z := by rw [pow_succ]; ring
  have hP1 : (1 : ℤ) ≤ 2 ^ Z := one_le_pow₀ (by norm_num)
  unfold stepPh at hs
  rcases hc : choosePair E h with _ | ⟨x, y⟩ <;> rw [hc] at hs
  · simp at hs
  have hxy := choosePair_ne hc
  have hle : h x ≤ h y := by rcases (choosePair_spec hc).2.1 with h1 | h1 <;> omega
  simp only at hs
  split_ifs at hs with heq hclose h1 h2'
  · -- reflection at pairing 1
    simp only [SO.next.injEq] at hs; subst hs
    rw [colN_colOp]
    split_ifs
    · have : ∑ k, |(ev y - ev x) k| ≤ 2 := by
        calc ∑ k, |(ev y - ev x) k| ≤ ∑ k, (|ev y k| + |ev x k|) :=
              sum_le_sum fun k _ => by rw [Pi.sub_apply]; exact abs_sub _ _
          _ = 2 := by rw [sum_add_distrib, sum_abs_ev, sum_abs_ev]; norm_num
      omega
    · omega
  · -- pair division
    simp only [SO.next.injEq] at hs; subst hs
    have ht : 0 < h y - h x := by omega
    have hj0 : 0 ≤ h x / (h y - h x) := Int.ediv_nonneg (hpos x).le ht.le
    have hjle : h x / (h y - h x) ≤ h x := Int.ediv_le_self _ (hpos x).le
    have := colN_pdiv hxy hj0 a
    have := hZ y
    omega
  · -- a call
    split at hs
    · rename_i W ε hcl
      simp only [SO.next.injEq] at hs; subst hs
      set c : Ctx n := ⟨E, h, y⟩ with hcdef
      have hcO : CtxOK c := ctxOK_of_frame hU (c := c) hFi hc
      have hE := elemT_tp hU (c := c) hFi hc hF.corr
      push Not at hclose
      obtain ⟨j₀, hj₀S, hj₀p⟩ := hclose
      have hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j := ⟨j₀, hj₀S, by simpa [Ctx.p, Ctx.G] using hj₀p⟩
      have hq := callLoop_qc hcO hE hF.fuel F.phases 0 W ε (tp_start hcO hcall) hcl
      have hsum := hq.two_sum_le hcO
      have hcall' := sum_abs_call y W hq.eps
      have hH : c.H = h y := rfl
      have := hZ y
      rw [colN_colOp]
      split_ifs
      · omega
      · omega
    · exact absurd hs (by simp)
    · exact absurd hs (by simp)

/-- **One frame write**: entries of `M`, `Mᵀ E` and `Mᵀ E M`, and the new heights. -/
theorem stepPh_bounds {F : Fuel} {Z : ℕ} (hF : PhaseFuelOK F n Z) {E : Mat n} {h : Vec n} {Mt : Mat n}
    (hFi : FInv U h₀ E h Mt) (hZ : ∀ j, h j < 2 ^ Z) {B : ℤ} (hB : ∀ a b, |E a b| ≤ B) {M : Mat n}
    (hs : stepPh F E h = .next M) :
    (∀ k a, |M k a| ≤ 2 ^ (Z + 1)) ∧ (∀ a b, |(Mᵀ * E) a b| ≤ 2 ^ (Z + 1) * B) ∧
      (∀ a b, |(Mᵀ * E * M) a b| ≤ 4 ^ (Z + 1) * B) ∧ (∀ j, 0 < (h ᵥ* M) j ∧ (h ᵥ* M) j ≤ h j) := by
  have hK := stepPh_colN hU hF hFi hZ hs
  refine ⟨fun k a => le_trans (abs_entry_le_colN M k a) (hK a), abs_mulT_le hB hK, fun a b => ?_, fun j => ?_⟩
  · have := abs_congr_le hB hK a b
    have e : (2 : ℤ) ^ (Z + 1) * 2 ^ (Z + 1) = 4 ^ (Z + 1) := by rw [← mul_pow]; norm_num
    rwa [e] at this
  · exact ⟨(stepPh_frame hU hFi hs).pos j, (Phi_step hU hF.corr hF.fuel hFi hs).2 j⟩

end Step

/-! ### Reachable states of the outer loop -/

/-- The states of the outer loop of `descendPh F U h₀` after `τ` frame writes. -/
inductive ReachPh (F : Fuel) (U : Mat n) (h₀ : Vec n) : ℕ → Mat n → Vec n → Prop
  | start : (∀ j, h₀ j ≠ 0) → ReachPh F U h₀ 0 ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)
  | step {τ : ℕ} {E : Mat n} {h : Vec n} {M : Mat n} : ReachPh F U h₀ τ E h → stepPh F E h = .next M →
      ReachPh F U h₀ (τ + 1) (Mᵀ * E * M) (h ᵥ* M)

lemma signMat_heights (h₀ : Vec n) (j : Fin n) : (h₀ ᵥ* signMat h₀) j = |h₀ j| := by
  simp only [signMat, vecMul_diagonal]
  split_ifs with hj
  · rw [abs_of_neg hj]; ring
  · rw [abs_of_nonneg (not_lt.1 hj)]; ring

/-- The loop only visits reachable states: a returned state is reachable. -/
lemma loopPh_reach {F : Fuel} {U : Mat n} {h₀ : Vec n} :
    ∀ (fuel τ : ℕ) (E : Mat n) (h : Vec n) {E' : Mat n} {h' : Vec n}, ReachPh F U h₀ τ E h →
      loopPh F fuel E h = .ok E' h' → ∃ τ', ReachPh F U h₀ τ' E' h' ∧ stepPh F E' h' = .done
  | 0, _, _, _, _, _, _, hl => by simp [loopPh] at hl
  | f + 1, τ, E, h, E', h', hR, hl => by
    simp only [loopPh] at hl
    rcases hs : stepPh F E h with _ | _ | M | _ <;> rw [hs] at hl
    · simp only [Res.ok.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl; exact ⟨τ, hR, hs⟩
    · simp at hl
    · exact loopPh_reach f (τ + 1) _ _ (hR.step hs) hl
    · simp at hl

/-- A returned output of `descendPh` is a reachable state. -/
lemma descendPh_reach {F : Fuel} {U : Mat n} {h₀ : Vec n} {fuel : ℕ} {E : Mat n} {h : Vec n}
    (hd : descendPh F U h₀ fuel = .ok E h) : ∃ τ, ReachPh F U h₀ τ E h ∧ stepPh F E h = .done := by
  unfold descendPh at hd
  split_ifs at hd with hz
  have h0 : ∀ j, h₀ j ≠ 0 := by
    intro j hj
    apply hz
    simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
    exact ⟨j, hj⟩
  exact loopPh_reach fuel 0 _ _ (ReachPh.start h0) hd

section Reach

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n}
include hU

/-- The initial potential is at most `22·n·(n+1)·Z + n`. -/
lemma Phi_start_le (h0 : ∀ j, h₀ j ≠ 0) {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) :
    Phi ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀) ≤ 22 * n * (n + 1) * Z + n := by
  have hFi := finv_init hU h0
  have hb : ∀ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ 22 * Z := fun j => by
    have := bin22_lt_Z (hFi.pos j) (by rw [signMat_heights]; exact hZ j)
    omega
  have hsum : ∑ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ n * (22 * Z) := by
    calc ∑ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ ∑ _j : Fin n, 22 * Z := sum_le_sum fun j _ => hb j
      _ = n * (22 * Z) := by simp
  have hpsi := psi_le ((signMat h₀)ᵀ * U * signMat h₀) (h₀ ᵥ* signMat h₀)
  unfold Phi
  have : (n + 1) * ∑ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ (n + 1) * (n * (22 * Z)) :=
    Nat.mul_le_mul_left _ hsum
  nlinarith

/-- **Invariants of the reachable outer states** (§11): a frame, heights in `[1, 2^Z)`, entries
`|E a b| ≤ s·4^((Z+1)τ)`, and `τ + Phi E h ≤ 22·n·(n+1)·Z + n`. -/
theorem ReachPh.bounds {F : Fuel} {Z : ℕ} (hF : PhaseFuelOK F n Z) (hZ : ∀ j, |h₀ j| < 2 ^ Z) {s : ℤ}
    (hs : ∀ i j, |U i j| ≤ s) {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh F U h₀ τ E h) :
    (∃ Mt, FInv U h₀ E h Mt) ∧ (∀ j, 0 < h j ∧ h j < 2 ^ Z) ∧ (∀ a b, |E a b| ≤ s * 4 ^ ((Z + 1) * τ)) ∧
      τ + Phi E h ≤ 22 * n * (n + 1) * Z + n := by
  induction hR with
  | start h0 =>
    have hFi := finv_init hU h0
    refine ⟨⟨_, hFi⟩, fun j => ⟨hFi.pos j, by rw [signMat_heights]; exact hZ j⟩, fun a b => ?_, ?_⟩
    · have := abs_congr_le (M := signMat h₀) hs (fun a => le_of_eq (colN_signMat h₀ a)) a b
      simpa using this
    · have := Phi_start_le hU h0 hZ; omega
  | step hR' hst ih =>
    rename_i τ E h M
    obtain ⟨⟨Mt, hFi⟩, hh, hE, hPhi⟩ := ih
    obtain ⟨-, -, hE', hh'⟩ := stepPh_bounds hU hF hFi (fun j => (hh j).2) hE hst
    have hlt := (Phi_step hU hF.corr hF.fuel hFi hst).1
    refine ⟨⟨_, stepPh_frame hU hFi hst⟩, fun j => ⟨(hh' j).1, lt_of_le_of_lt (hh' j).2 (hh j).2⟩,
      fun a b => ?_, by omega⟩
    have := hE' a b
    calc |(Mᵀ * E * M) a b| ≤ 4 ^ (Z + 1) * (s * 4 ^ ((Z + 1) * τ)) := this
      _ = s * 4 ^ ((Z + 1) * (τ + 1)) := by rw [mul_add, mul_one, pow_add]; ring

/-- **The number of frame writes** before any reachable state is `≤ 22·n·(n+1)·Z + n`. -/
theorem ReachPh.tau_le {F : Fuel} {Z : ℕ} (hF : PhaseFuelOK F n Z) (hZ : ∀ j, |h₀ j| < 2 ^ Z)
    {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh F U h₀ τ E h) : τ ≤ 22 * n * (n + 1) * Z + n := by
  have := (hR.bounds hU hF hZ (s := ∑ i, ∑ j, |U i j|) (fun i j => le_trans
    (single_le_sum (f := fun j => |U i j|) (fun _ _ => abs_nonneg _) (mem_univ j))
    (single_le_sum (f := fun i => ∑ j, |U i j|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (mem_univ i)))).2.2.2
  omega

/-- **Entries of the reachable Euler matrices**: `|E a b| ≤ s·4^((Z+1)(22n(n+1)Z + n))`. -/
theorem ReachPh.E_le {F : Fuel} {Z : ℕ} (hF : PhaseFuelOK F n Z) (hZ : ∀ j, |h₀ j| < 2 ^ Z) {s : ℤ}
    (hs : ∀ i j, |U i j| ≤ s) {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachPh F U h₀ τ E h) (a b : Fin n) :
    |E a b| ≤ s * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n)) := by
  have h1 := (hR.bounds hU hF hZ hs).2.2.1 a b
  have hs0 : 0 ≤ s := le_trans (abs_nonneg _) (hs a b)
  have := hR.tau_le hU hF hZ
  calc |E a b| ≤ s * 4 ^ ((Z + 1) * τ) := h1
    _ ≤ s * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ this)) hs0

end Reach

end QuiverMutation.SimpleDesc.Phase

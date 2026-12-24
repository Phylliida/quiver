import QuiverMutation.SimpleDesc.EvictBitsCall
import QuiverMutation.SimpleDesc.EvictBitsLam

/-!
# LEVICT bit sizes: headline (`LEVICT-PROOF.md` §8.2 "Bit lengths", §8.3; `PHASE-PROOF.md` §11 "Bits")

For `U` with unit diagonal, `|U i j| ≤ s`, `|h₀ j| < 2^Z` and **every** inner fuel record `F` (in particular the
worklist rule `descendEvW F = descendEv F.work`, and the budgeted rule `descendEvWK`, whose outer states are
`ReachEv F.work` states, `descendEvWK_reach`/`stepEvL3_next`, and whose calls evaluate `sel` at the same selection
states, `evLoopL3_ok`), every integer and every numerator and denominator of a rational met by a run has absolute
value at most PBITS' `bitV s n Z = 2^(2000·(size s + n²Z²))`, i.e. `O(log s + n²Z²)` bits. Only the corrections of
the rounded fold need a fuel bound, `F.corr ≤ 96n² + 1` (the standard `evFuel n Z`, also with `.work`). Split along
the rule:

* `evBits_outer`: reachable outer states (`ReachEv`, `τ ≤ 22n(n+1)Z + n` writes): heights in `[1, 2^Z)`, `E`,
  `E + Eᵀ`; for a frame write `M`: `M`, `Mᵀ E`, `Mᵀ E M`;
* `evBits_pdiv`: the close-pair scalars; `evBits_callEnd`: the total returned by a call (written column
  `ε(e_y − W)`);
* `evBits_state`: every **state** of a call (`StP`: `W ≥ 0`, last height check passed — `LEVICT-PROOF.md` §8.2
  "`U_call ≥ 0`, `Σ U_call h < 3H₀/2` up to the last operation"): entries, pairings (all `p_j`, as tested by
  exhaustion, the snapshot, the entrant choice, the replay), signed height, and for every firing from it (the
  entrant's firing, a replay firing; also a final failing one) the amount, the new total, its pairings and height;
* `evBits_esq`: the selection states `c.esq F α` (`α ≤ c.nadm F`) are states; residence totals `0 ≤ R ≤ W`,
  `k = α ≤ F.adm`; `sel_sit` (EvictBitsCall): the entrant's checked firing (start of step 5) is a state, and the
  pruned occupied set carries a stabilized growth vector;
* `evBits_grow`: the values `(G b)_l` tested by every growth vector (pruning tests, witness sets, step-5 type test);
* `evBits_fold`, `evBits_solve`, `evBits_fallback`: the affine operation of step 5 from a state (PBITS'
  `phaseBits_fold/solve/fallback` with `StP` in place of PHASE's `TP`): level, `det G_FF`, `w` and its rounding
  data, `f`, the sums, `cc`, `t⁰`, `W + t⁰`, every correction state and the corrections' result; every rational
  inside `gsolve`; the fallback reflection;
* `evBits_pdBulk`: the PD bulk evaluation (the positive play without checks; `≤ 4n²` firings): every state and the
  result of `corrLoop` (entries, pairings, signed height);
* `evBits_replay`: every total of the worklist replay and its firings, and the replay's result.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase Affine

variable {n : ℕ}

section Headline

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel}
include hU hs hZ

lemma reachEv_pos {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h) (a : Fin n) :
    1 ≤ n ∧ 1 ≤ Z := by
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt, ?_⟩
  have := (hR.bounds hU hZ hs).2.1 a
  rcases Nat.eq_zero_or_pos Z with h0 | h0
  · subst h0; simp at this; omega
  · exact h0

/-- The facts used for every call context of a reachable state. -/
lemma reachEv_ctx {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h) {x y : Fin n}
    (hc : choosePair E h = some (x, y)) :
    CtxK ⟨E, h, y⟩ (ctxKval s n Z) ∧ 1 ≤ n ∧ 1 ≤ Z ∧ 0 ≤ ctxKval s n Z ∧
      ctxKval s n Z ≤ lamE s n Z ^ 183 ∧ 2 ≤ lamE s n Z ∧ (n : ℤ) ≤ lamE s n Z := by
  obtain ⟨hn, hZ1⟩ := reachEv_pos hU hs hZ hR y
  exact ⟨hR.ctxK hU hZ hs hc, hn, hZ1, ctxKval_nonneg s n Z, ctxKval_le hn hZ1, lam_two hn hZ1, n_le_lam hZ1⟩

/-- **Bits of the outer loop** (any fuels). At every reachable state (`τ ≤ 22n(n+1)Z + n` writes): heights in
`[1, 2^Z)`, entries of `E` and `E + Eᵀ`, and for the next frame write `M` the entries of `M`, `Mᵀ E` and
`Mᵀ E M`, all `≤ 2^(2000(size s + n²Z²))`. -/
theorem evBits_outer {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h) :
    τ ≤ 22 * n * (n + 1) * Z + n ∧ (∀ j, 0 < h j ∧ h j < 2 ^ Z) ∧
    (∀ a b, |E a b| ≤ bitV s n Z ∧ |symA E a b| ≤ bitV s n Z) ∧
    ∀ M, stepEv F E h = .next M → ∀ a b,
      |M a b| ≤ bitV s n Z ∧ |(Mᵀ * E) a b| ≤ bitV s n Z ∧ |(Mᵀ * E * M) a b| ≤ bitV s n Z := by
  obtain ⟨⟨Mt, hFi⟩, hh, -, -⟩ := hR.bounds hU hZ hs
  have hE := hR.E_le hU hZ hs
  set B : ℤ := (s : ℤ) * 4 ^ ((Z + 1) * (22 * n * (n + 1) * Z + n)) with hB
  have hKB : ctxKval s n Z = 2 ^ (Z + 1) * B := ctxKval_eq s n Z
  refine ⟨hR.tau_le hU hZ, hh, fun a b => ?_, fun M hM a b => ?_⟩
  · obtain ⟨hn, hZ1⟩ := reachEv_pos hU hs hZ hR a
    have hKl := ctxKval_le (s := s) hn hZ1
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hE a b)
    have h2B : 2 * B ≤ ctxKval s n Z := by
      rw [hKB, pow_succ]
      have : (1 : ℤ) ≤ 2 ^ Z := one_le_pow₀ (by norm_num)
      nlinarith
    have h1 : |E a b| ≤ lamE s n Z ^ 183 := by linarith [hE a b]
    have h2 : |symA E a b| ≤ lamE s n Z ^ 183 := by
      simp only [symA, Matrix.add_apply, transpose_apply]
      have := abs_add_le (E a b) (E b a)
      linarith [hE a b, hE b a]
    exact ⟨le_bitV hn hZ1 (by norm_num) h1, le_bitV hn hZ1 (by norm_num) h2⟩
  · obtain ⟨hn, hZ1⟩ := reachEv_pos hU hs hZ hR a
    have hKl := ctxKval_le (s := s) hn hZ1
    have h2Z := pow_Z1_le (s := s) hn hZ1
    obtain ⟨hM1, hM2, hM3, -⟩ := stepEv_bounds hU F hFi (fun j => (hh j).2) (B := B) hE hM
    have hK0 := ctxKval_nonneg s n Z
    refine ⟨le_bitV hn hZ1 (k := 2) (by norm_num) (le_trans (hM1 a b) h2Z),
      le_bitV hn hZ1 (k := 183) (by norm_num) (by rw [← hKB] at hM2; exact le_trans (hM2 a b) hKl), ?_⟩
    have e4 : (4 : ℤ) ^ (Z + 1) = 2 ^ (Z + 1) * 2 ^ (Z + 1) := by rw [← mul_pow]; norm_num
    have e : (4 : ℤ) ^ (Z + 1) * B = 2 ^ (Z + 1) * ctxKval s n Z := by
      rw [hKB, e4]; ring
    have h3 : |(Mᵀ * E * M) a b| ≤ lamE s n Z ^ 2 * lamE s n Z ^ 183 := by
      calc |(Mᵀ * E * M) a b| ≤ 4 ^ (Z + 1) * B := hM3 a b
        _ = 2 ^ (Z + 1) * ctxKval s n Z := e
        _ ≤ lamE s n Z ^ 2 * lamE s n Z ^ 183 := by gcongr
    exact le_bitV hn hZ1 (k := 185) (by norm_num) (by rw [← pow_add] at h3; exact h3)

/-- **Bits of the close-pair arithmetic**: `h_y − h_x`, `j = ⌊h_x/(h_y − h_x)⌋`, `j·(h_y − h_x)` and
`h_x − j·(h_y − h_x)` (all `< 2^(Z+1)` in absolute value). -/
theorem evBits_pdiv {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h) (x y : Fin n) :
    |h y - h x| ≤ bitV s n Z ∧ |h x / (h y - h x)| ≤ bitV s n Z ∧
      |h x / (h y - h x) * (h y - h x)| ≤ bitV s n Z ∧ |h x - h x / (h y - h x) * (h y - h x)| ≤ bitV s n Z := by
  obtain ⟨-, hh, -, -⟩ := hR.bounds hU hZ hs
  obtain ⟨hn, hZ1⟩ := reachEv_pos hU hs hZ hR x
  have h2Z := pow_Z1_le (s := s) hn hZ1
  have hP : (2 : ℤ) ^ (Z + 1) = 2 * 2 ^ Z := by rw [pow_succ]; ring
  have hx := hh x
  have hy := hh y
  set t := h y - h x with ht
  have hV : ∀ v : ℤ, v ≤ 2 ^ (Z + 1) → v ≤ bitV s n Z := fun v hv =>
    le_bitV hn hZ1 (k := 2) (by norm_num) (le_trans hv h2Z)
  have ht1 : |t| < 2 ^ Z := by rw [abs_lt]; constructor <;> linarith
  have hq : |h x / t| ≤ |h x| := Int.abs_ediv_le_abs _ _
  have hhx : |h x| < 2 ^ Z := by rw [abs_of_pos hx.1]; exact hx.2
  rcases eq_or_ne t 0 with h0 | h0
  · rw [h0]; simp only [Int.ediv_zero, zero_mul, sub_zero, abs_zero]
    refine ⟨hV _ (by positivity), hV _ (by positivity), hV _ (by positivity), hV _ (by linarith)⟩
  have hr : |h x - h x / t * t| ≤ |t| := by
    have e := Int.ediv_add_emod (h x) t
    have h1 := Int.emod_nonneg (h x) h0
    have h2 := Int.emod_lt (h x) h0
    rw [Int.natCast_natAbs] at h2
    have e2 : h x - h x / t * t = h x % t := by linarith
    rw [e2, abs_of_nonneg h1]; exact h2.le
  have hprod : |h x / t * t| ≤ |h x| + |t| := by
    have : h x / t * t = h x - (h x - h x / t * t) := by ring
    rw [this]
    exact le_trans (abs_sub _ _) (by linarith)
  refine ⟨hV _ (by linarith), hV _ (by linarith), hV _ (by linarith), hV _ (by linarith)⟩

/-- **Bits of a finished call**: the total `W` returned by `evCall` (the frame write is `ε(e_y − W)`). -/
theorem evBits_callEnd {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h)
    {x y : Fin n} (hc : choosePair E h = some (x, y))
    (hcall : ∃ j, (⟨E, h, y⟩ : Ctx n).inS j ∧ 0 < (⟨E, h, y⟩ : Ctx n).p 0 j) {W : Vec n} {ε : ℤ}
    (hcl : evCall (⟨E, h, y⟩ : Ctx n) F = .ok W ε) :
    |ε| ≤ 1 ∧ ∀ l, |W l| ≤ bitV s n Z := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL, hnL⟩ := reachEv_ctx hU hs hZ hR hc
  obtain ⟨⟨Mt, hFi⟩, -, -, -⟩ := hR.bounds hU hZ hs
  have hq := ((evCall_spec hU (c := ⟨E, h, y⟩) hFi hc F hcall).1 W ε hcl).2
  have h2 := hq.two_sum_le hK.ok
  have hH : (⟨E, h, y⟩ : Ctx n).H ≤ ctxKval s n Z := hK.h y
  refine ⟨hq.eps, fun l => ?_⟩
  have := abs_le_nrm W l
  have h3 : nrm W ≤ 3 * ctxKval s n Z := by unfold nrm; linarith
  have h4 : 3 * ctxKval s n Z ≤ lamE s n Z ^ 185 := by
    have : (3 : ℤ) ≤ lamE s n Z ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hL 2; norm_num at this; linarith
    calc 3 * ctxKval s n Z ≤ lamE s n Z ^ 2 * lamE s n Z ^ 183 := by gcongr
      _ = lamE s n Z ^ 185 := by ring
  exact le_bitV hn hZ1 (k := 185) (by norm_num) (by linarith)

/-- **Bits of the states of a call and of every firing from them** (`StP`: `W ≥ 0`, last height check passed). -/
theorem evBits_state {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h)
    {x y : Fin n} (hc : choosePair E h = some (x, y)) {W₀ W : Vec n} {A : Finset (Fin n)}
    (hP : StP ⟨E, h, y⟩ W₀ A W) :
    (∀ l, |W l| ≤ bitV s n Z) ∧ (∀ j, |(⟨E, h, y⟩ : Ctx n).p W j| ≤ bitV s n Z) ∧
      |(⟨E, h, y⟩ : Ctx n).ht W| ≤ bitV s n Z ∧
      ∀ i, (∀ l, |(⟨E, h, y⟩ : Ctx n).fire W i l| ≤ bitV s n Z) ∧
        (∀ j, |(⟨E, h, y⟩ : Ctx n).p ((⟨E, h, y⟩ : Ctx n).fire W i) j| ≤ bitV s n Z) ∧
        |(⟨E, h, y⟩ : Ctx n).ht ((⟨E, h, y⟩ : Ctx n).fire W i)| ≤ bitV s n Z := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL, hnL⟩ := reachEv_ctx hU hs hZ hR hc
  set c : Ctx n := ⟨E, h, y⟩
  obtain ⟨-, -, hn1, hp, hht0, hhtK⟩ := hK.stp hP
  have hKp : ∀ k : ℕ, ctxKval s n Z ^ k ≤ lamE s n Z ^ (183 * k) := fun k => by
    rw [pow_mul]; exact pow_le_pow_left₀ hK0 hKl k
  have hV : ∀ k : ℕ, k ≤ 10 → ∀ v : ℤ, v ≤ ctxKval s n Z ^ k → v ≤ bitV s n Z := fun k hk v hv =>
    le_bitV hn hZ1 (k := 183 * k) (by omega) (le_trans hv (hKp k))
  refine ⟨fun l => hV 1 (by norm_num) _ ?_, fun j => hV 2 (by norm_num) _ (hp j),
    hV 1 (by norm_num) _ (by rw [abs_of_pos hht0]; simpa using hhtK), fun i => ?_⟩
  · have := abs_le_nrm W l; have := nrm_nonneg W; simp; linarith
  obtain ⟨-, hf1, hf2, hf3⟩ := hK.fire_stp hP i
  refine ⟨fun l => hV 3 (by norm_num) _ ?_, fun j => hV 4 (by norm_num) _ (hf2 j), hV 4 (by norm_num) _ hf3⟩
  have := abs_le_nrm (c.fire W i) l; linarith

/-- **Bits of the selection states** of a call: `c.esq F α` (`α ≤ c.nadm F`) is a state (so `evBits_state`
applies to it and to the entrant's firing), its entries and residence totals are `≤ bitV` (`0 ≤ R ≤ W`), and its
admission counter is `α ≤ F.adm`. -/
theorem evBits_esq {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h)
    {x y : Fin n} (hc : choosePair E h = some (x, y))
    (hcall : ∃ j, (⟨E, h, y⟩ : Ctx n).inS j ∧ 0 < (⟨E, h, y⟩ : Ctx n).p 0 j) {α : ℕ}
    (hα : α ≤ (⟨E, h, y⟩ : Ctx n).nadm F) :
    (∀ (V : Vec n) (B : Finset (Fin n)), StP ⟨E, h, y⟩ V B ((⟨E, h, y⟩ : Ctx n).esq F α).W) ∧
      (∀ l, |((⟨E, h, y⟩ : Ctx n).esq F α).W l| ≤ bitV s n Z ∧ 0 ≤ ((⟨E, h, y⟩ : Ctx n).esq F α).R l ∧
        ((⟨E, h, y⟩ : Ctx n).esq F α).R l ≤ ((⟨E, h, y⟩ : Ctx n).esq F α).W l ∧
        |((⟨E, h, y⟩ : Ctx n).esq F α).R l| ≤ bitV s n Z) ∧
      ((⟨E, h, y⟩ : Ctx n).esq F α).k = α ∧ α ≤ F.adm := by
  obtain ⟨⟨Mt, hFi⟩, -, -, -⟩ := hR.bounds hU hZ hs
  have hI := ci_esq hU (c := ⟨E, h, y⟩) hFi hc hcall α hα
  have hst : ∀ (V : Vec n) (B : Finset (Fin n)), StP ⟨E, h, y⟩ V B ((⟨E, h, y⟩ : Ctx n).esq F α).W :=
    fun V B => hI.stp V B
  have hW := (evBits_state hU hs hZ hR hc (hst 0 ∅)).1
  refine ⟨hst, fun l => ?_, esq_k hU (c := ⟨E, h, y⟩) hFi hc hcall α hα,
    le_trans hα (nadm_le _ F)⟩
  obtain ⟨r0, r1⟩ := esq_R_le hU (c := ⟨E, h, y⟩) hFi hc hcall α hα l
  refine ⟨hW l, r0, r1, ?_⟩
  rw [abs_of_nonneg r0]
  exact le_trans r1 (le_trans (le_abs_self _) (hW l))

/-- **Bits of the growth loop**: for every growth vector with entries in `[0, 6]` the tested values `(G b)_l`. -/
theorem evBits_grow {τ : ℕ} {E : Mat n} {h : Vec n} (hR : ReachEv F U h₀ τ E h)
    {x y : Fin n} (hc : choosePair E h = some (x, y)) {b : Vec n} (hb : Range6 b) (l : Fin n) :
    |gb (⟨E, h, y⟩ : Ctx n).G b l| ≤ bitV s n Z := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL, hnL⟩ := reachEv_ctx hU hs hZ hR hc
  have h1 := hK.gb_le hb l
  have h6 : (6 : ℤ) ≤ lamE s n Z ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hL 3; norm_num at this; linarith
  have h2 : 6 * (n : ℤ) * ctxKval s n Z ≤ lamE s n Z ^ 3 * lamE s n Z * lamE s n Z ^ 183 := by gcongr
  exact le_bitV hn hZ1 (k := 187) (by norm_num) (by
    have e : lamE s n Z ^ 3 * lamE s n Z * lamE s n Z ^ 183 = lamE s n Z ^ 187 := by ring
    linarith)

end Headline

end QuiverMutation.SimpleDesc.Evict

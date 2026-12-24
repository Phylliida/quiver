import QuiverMutation.SimpleDesc.EvictBits

/-!
# LEVICT bit sizes: step 5 (`LEVICT-PROOF.md` §8.2 "Bit lengths", §2; `PHASE-PROOF.md` §4, §11)

The sort of the new component `C = comp G A x` (step 5) starts from the entrant's checked firing, a state `StP`
(`sel_sit`), with the stabilized growth vector `b` of the occupied set (`GI`). Hypotheses as in `EvictBits.lean`
(`hU`, `hs`, `hZ`, a reachable outer state, any fuels; the corrections of the fold need `F.corr ≤ 96n² + 1`):

* `evBits_fold` (affine, `L > 0`): the values of `phaseBits_fold` — level, `det G_FF`, `w = G_FF⁻¹p_F` (value,
  numerator, denominator), `w/L`, `w/L + 1/2`, the rounding `f`, `pᵀf`, `fᵀGf`, `fᵀGf/2`, `L·(fᵀGf/2)`, `cc`, `t⁰`,
  `W + t⁰` and its pairings, every correction state (`i ≤ F.corr`) and the corrections' result;
* `evBits_solve`: every rational computed inside `gsolve` for `G_FF w = p_F` (PBITS2's `gsolve_bits`);
* `evBits_fallback` (affine, `L ≤ 0`): `g`, `h(Y) − 2h_i`, `k`, `β`, `a`, `W + aβ`, its pairings and height;
* `evBits_pdBulk` (positive definite): every state of the bulk positive play (`≤ 4n²` firings) and the result of
  `corrLoop` (`TotB`: entries, all pairings, signed height);
* `evBits_replay`: every total of the worklist replay `pdRepW` (`RepR`) is a state, with the bounds of
  `evBits_state` for it and for every firing from it; the replay's `cont`/`stop` results satisfy `TotB`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase Affine

variable {n : ℕ}

/-- **A bounded total**: entries, all pairings and the signed height of `W` are `≤ B` in absolute value. -/
def TotB (c : Ctx n) (B : ℤ) (W : Vec n) : Prop :=
  (∀ l, |W l| ≤ B) ∧ (∀ m, |c.p W m| ≤ B) ∧ |c.ht W| ≤ B

/-- `13^i ≤ lamE^16` for `i ≤ 4n²` (the PD play length). -/
lemma c13_pd {s Z : ℕ} (hZ : 1 ≤ Z) {i : ℕ} (hi : i ≤ 4 * n ^ 2) : (13 : ℤ) ^ i ≤ lamE s n Z ^ 16 := by
  have h1 : (13 : ℤ) ^ i ≤ 16 ^ (4 * n ^ 2) :=
    le_trans (pow_le_pow_right₀ (by norm_num) hi) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have e : (16 : ℤ) ^ (4 * n ^ 2) = ((2 : ℤ) ^ (n ^ 2)) ^ 16 := by
    rw [← pow_mul, show (16 : ℤ) = 2 ^ 4 by norm_num, ← pow_mul]; congr 1; ring
  rw [e] at h1
  exact le_trans h1 (pow_le_pow_left₀ (by positivity) (pow_n2_le hZ) 16)

section Headline

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel}
include hU hs hZ

/-- **Bits of a rounded fold** (`L > 0`) of step 5 and of its corrections, from a state `StP` (PBITS'
`phaseBits_fold`, `PHASE-PROOF.md` §4, §11), with correction fuel `F.corr ≤ 96n² + 1`. -/
theorem evBits_fold (hFc : F.corr ≤ 96 * n ^ 2 + 1) {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h)
    {x : Fin n} (hc : choosePair c.E c.h = some (x, c.y)) {W₀ W : Vec n} {A₀ A : Finset (Fin n)} {b : Vec n}
    {j : Fin n} (hP : StP c W₀ A₀ W) (hgi : GI c A b) (hj : j ∈ A) (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0)
    {J : Finset (Fin n)} (hJ : J = Phase.comp c.G A j) {d : Vec n} (hd : d = Ctx.marks J b)
    (hL : 0 < c.lev J d W) :
    |c.lev J d W| ≤ bitV s n Z ∧ |(c.foldN J d).det| ≤ bitV s n Z ∧
    (∀ a, |c.foldW J d W a| ≤ bitV s n Z ∧ ((c.foldW J d W a).den : ℤ) ≤ bitV s n Z ∧
      |(c.foldW J d W a).num| ≤ bitV s n Z ∧
      ((c.foldW J d W a / c.lev J d W).den : ℤ) ≤ bitV s n Z ∧
      |(c.foldW J d W a / c.lev J d W).num| ≤ bitV s n Z ∧
      ((c.foldW J d W a / c.lev J d W + 1 / 2).den : ℤ) ≤ bitV s n Z ∧
      |(c.foldW J d W a / c.lev J d W + 1 / 2).num| ≤ bitV s n Z) ∧
    (∀ l, |c.fvec J d W l| ≤ bitV s n Z) ∧
    |∑ l ∈ J, c.p W l * c.fvec J d W l| ≤ bitV s n Z ∧
    |∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m| ≤ bitV s n Z ∧
    |(∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2| ≤ bitV s n Z ∧
    |c.lev J d W * ((∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2)| ≤ bitV s n Z ∧
    |(∑ l ∈ J, c.p W l * c.fvec J d W l) -
      c.lev J d W * ((∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2)| ≤ bitV s n Z ∧
    (∀ l, |c.foldT J d W l| ≤ bitV s n Z ∧ |(W + c.foldT J d W) l| ≤ bitV s n Z) ∧
    (∀ m, |c.p (W + c.foldT J d W) m| ≤ bitV s n Z) ∧
    (∀ (i : ℕ) (W' : Vec n), i ≤ F.corr → CorrReach c J (W + c.foldT J d W) i W' →
      (∀ l, |W' l| ≤ bitV s n Z) ∧ (∀ m, |c.p W' m| ≤ bitV s n Z) ∧ |c.ht W'| ≤ bitV s n Z) ∧
    (∀ W' : Vec n, c.corrLoop J F.corr (W + c.foldT J d W) = some W' →
      (∀ l, |W' l| ≤ bitV s n Z) ∧ (∀ m, |c.p W' m| ≤ bitV s n Z) ∧ |c.ht W'| ≤ bitV s n Z) := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL2, hnL⟩ := reachEv_ctx hU hs hZ hR hc
  have hAS : AffSitE c (ctxKval s n Z) W J d := by subst hJ hd; exact AffSitE.of hK (W₀ := W₀) (A := A) hP hgi hj haff
  have hV : ∀ k : ℕ, k ≤ 2000 → ∀ v : ℤ, v ≤ lamE s n Z ^ k → v ≤ bitV s n Z := fun k hk v hv =>
    le_bitV hn hZ1 hk hv
  have hlev := hAS.lev_le
  obtain ⟨-, hdet, hw⟩ := hAS.fold_w hL
  obtain ⟨bL, bW, bDL, b2DL, bnum⟩ := bud_solve hL2 hnL hK0 hKl (detB_le hZ1) (dn_le hn hZ1)
    (abs_nonneg (c.lev J d W)) hlev
  obtain ⟨hf, hS1, hS2, hS2h, hLS, hcc, hT, hWT, hq⟩ := hAS.fold_t hL
  have hfB := fB_le hn hZ1 hK0 hKl
  obtain ⟨bS1, bS2, bcc, bT, bWT⟩ := bud_t hL2 hnL hK0 hKl hfB
  have hmB := mB_le hn hZ1 hK0 hKl
  have hcorrB : ∀ (i : ℕ) (W' : Vec n), i ≤ F.corr → CorrReach c J (W + c.foldT J d W) i W' →
      (∀ l, |W' l| ≤ bitV s n Z) ∧ (∀ m, |c.p W' m| ≤ bitV s n Z) ∧ |c.ht W'| ≤ bitV s n Z := by
    intro i W' hi hRc
    obtain ⟨-, c1, c2, c3⟩ := hAS.fold_corr hL hRc
    have h13i : (13 : ℤ) ^ i ≤ lamE s n Z ^ 388 :=
      le_trans (pow_le_pow_right₀ (by norm_num) (le_trans hi hFc)) (c13_le hn hZ1)
    obtain ⟨b1, b2⟩ := bud_corr hL2 hK0 hKl (mB_nonneg n hK0) hmB (by positivity) h13i
    refine ⟨fun l => hV 1697 (by norm_num) _ ?_, fun m => hV 1880 (by norm_num) _ (le_trans (c2 m) b2),
      hV 1880 (by norm_num) _ (le_trans c3 b2)⟩
    have := abs_le_nrm W' l; linarith
  have hLS' : |c.lev J d W * ((∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2)| ≤
      73 * (n : ℤ) ^ 3 * ctxKval s n Z ^ 2 * fB n (ctxKval s n Z) ^ 2 := by
    have : (0 : ℤ) ≤ (n : ℤ) ^ 3 * ctxKval s n Z ^ 2 * fB n (ctxKval s n Z) ^ 2 := by positivity
    linarith
  refine ⟨hV 370 (by norm_num) _ (le_trans hlev bL), hV 5 (by norm_num) _ (le_trans hdet (detB_le hZ1)),
    fun a => ?_, fun l => hV 373 (by norm_num) _ (le_trans (hf l) hfB), hV 740 (by norm_num) _ (le_trans hS1 bS1),
    hV 752 (by norm_num) _ (le_trans hS2 bS2), hV 752 (by norm_num) _ (le_trans hS2h bS2),
    hV 1122 (by norm_num) _ (le_trans hLS' bcc), hV 1122 (by norm_num) _ (le_trans hcc bcc),
    fun l => ⟨hV 1124 (by norm_num) _ (le_trans (hT l) bT), hV 1125 (by norm_num) _ ?_⟩,
    fun m => hV 1308 (by norm_num) _ (le_trans (hq m) hmB), hcorrB, fun W' hcl => ?_⟩
  · obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := hw a
    have bW' : ((dn n * ctxKval s n Z ^ 2 : ℤ) : ℚ) ≤ ((lamE s n Z ^ 372 : ℤ) : ℚ) := by exact_mod_cast bW
    refine ⟨?_, hV 5 (by norm_num) _ (le_trans w2 (detB_le hZ1)), hV 372 (by norm_num) _ (le_trans w3 bW),
      hV 375 (by norm_num) _ (le_trans w4 bDL), hV 372 (by norm_num) _ (le_trans w5 bW),
      hV 376 (by norm_num) _ (le_trans w6 b2DL), hV 376 (by norm_num) _ (le_trans w7 bnum)⟩
    have hb : ((lamE s n Z ^ 372 : ℤ) : ℚ) ≤ ((bitV s n Z : ℤ) : ℚ) := by
      exact_mod_cast hV 372 (by norm_num) _ le_rfl
    push_cast at bW' hb ⊢
    linarith
  · have := abs_le_nrm (W + c.foldT J d W) l; linarith
  · obtain ⟨i, hi, hRc⟩ := corrLoop_reach c J _ _ 0 _ W' CorrReach.zero hcl
    exact hcorrB i W' (by omega) hRc

/-- **Bits inside the fold's linear solve** (PBITS2's `phaseBits_solve` from a LEVICT state): at every level
`(M, r)` of the recursion of `Affine.gsolve` on `G_FF w = p_F`, the pivot search succeeds and every value computed
at that level (`StepB`) has denominator and absolute numerator `≤ bitV s n Z`. -/
theorem evBits_solve {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x : Fin n}
    (hc : choosePair c.E c.h = some (x, c.y)) {W₀ W : Vec n} {A₀ A : Finset (Fin n)} {b : Vec n} {j : Fin n}
    (hP : StP c W₀ A₀ W) (hgi : GI c A b) (hj : j ∈ A) (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0)
    {J : Finset (Fin n)} (hJ : J = Phase.comp c.G A j) {d : Vec n} (hd : d = Ctx.marks J b)
    {k' : ℕ} {M : Fin (k' + 1) → Fin (k' + 1) → ℚ} {r : Fin (k' + 1) → ℚ}
    (hl : GLevel (fun a a' => (c.G ((c.delList J d).get a) ((c.delList J d).get a') : ℚ))
      (fun a => (c.p W ((c.delList J d).get a) : ℚ)) (k' + 1) M r) :
    (∃ i, (List.finRange (k' + 1)).find? (fun i => M i 0 ≠ 0) = some i) ∧
    ∀ i, (List.finRange (k' + 1)).find? (fun i => M i 0 ≠ 0) = some i → StepB M r i (bitV s n Z) := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL2, hnL⟩ := reachEv_ctx hU hs hZ hR hc
  have hAS : AffSitE c (ctxKval s n Z) W J d := by subst hJ hd; exact AffSitE.of hK (W₀ := W₀) (A := A) hP hgi hj haff
  obtain ⟨-, -, -, hp, -, -⟩ := hAS.tp
  have hinj := hAS.inj
  refine ⟨GLevel.find_some hinj hl, fun i hf => ?_⟩
  have h1 := gsolve_bits (c.foldN J d) (fun a => c.p W ((c.delList J d).get a)) (a := 12)
    (b := ctxKval s n Z ^ 2) (by norm_num) hAS.foldN_le (fun a => hp _) hinj hl hf
  refine h1.mono (le_bitV hn hZ1 (k := 743) (by norm_num) ?_)
  exact solve_gB_le hn hZ1 (delList_length_le c J d) hK0 hKl

/-- **Bits of the affine fallback** (`L ≤ 0`) of step 5 from a state: `g = h(d)`, `h(Y) − 2h_i`, `k`,
`β = e_i + k d`, `a = (Y, β)`, the new total `W + aβ`, its pairings and its tested signed height. -/
theorem evBits_fallback {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x : Fin n}
    (hc : choosePair c.E c.h = some (x, c.y)) {W₀ W : Vec n} {A : Finset (Fin n)} (hP : StP c W₀ A W)
    {J : Finset (Fin n)} {d : Vec n} (hd : Range6 d) (i : Fin n) {g k a : ℤ} {β : Vec n}
    (hg : g = ∑ l ∈ J, d l * c.h l) (hk : k = (c.ht W - 2 * c.h i) / (2 * g)) (hβ : β = ev i + k • d)
    (ha : a = ∑ l, β l * c.p W l) :
    |g| ≤ bitV s n Z ∧ |c.ht W - 2 * c.h i| ≤ bitV s n Z ∧ |k| ≤ bitV s n Z ∧ (∀ l, |β l| ≤ bitV s n Z) ∧
      |a| ≤ bitV s n Z ∧ (∀ l, |(W + a • β) l| ≤ bitV s n Z) ∧ (∀ m, |c.p (W + a • β) m| ≤ bitV s n Z) ∧
      |c.ht (W + a • β)| ≤ bitV s n Z := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL2, hnL⟩ := reachEv_ctx hU hs hZ hR hc
  have hV : ∀ k : ℕ, k ≤ 2000 → ∀ v : ℤ, v ≤ lamE s n Z ^ k → v ≤ bitV s n Z := fun k hk v hv =>
    le_bitV hn hZ1 hk hv
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hK.fallbackS hP hd i hg hk hβ ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bud_fallback hL2 hnL hK0 hKl
  refine ⟨hV 187 (by norm_num) _ (le_trans f1 b1), hV 185 (by norm_num) _ (le_trans f2 b2),
    hV 185 (by norm_num) _ (le_trans f3 b2), fun l => hV 189 (by norm_num) _ ?_,
    hV 555 (by norm_num) _ (le_trans f5 b4), fun l => hV 743 (by norm_num) _ ?_,
    fun m => hV 926 (by norm_num) _ (le_trans (f7 m) b6), hV 926 (by norm_num) _ (le_trans f8 b6)⟩
  · exact le_trans (abs_le_nrm β l) (le_trans f4 b3)
  · have := abs_le_nrm (W + a • β) l; have := nrm_nonneg (W + a • β); linarith

/-- **Bits of the PD bulk evaluation** of step 5 (`pdEvR`: the positive play on the positive definite component
without checks, `LEVICT-PROOF.md` Lemma 2.3) from a state: every state reached after `i` firings has `i ≤ 4n²` and
is a bounded total (entries, all pairings, signed height `≤ bitV`); so is the result of `corrLoop` (any fuel). -/
theorem evBits_pdBulk {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x : Fin n}
    (hc : choosePair c.E c.h = some (x, c.y)) {W₀ W : Vec n} {A₀ A : Finset (Fin n)} {b : Vec n} {j : Fin n}
    (hP : StP c W₀ A₀ W) (hgi : GI c A b) (hj : j ∈ A) (hpd : ¬ ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) :
    (∀ (i : ℕ) (W' : Vec n), CorrReach c (Phase.comp c.G A j) W i W' → i ≤ 4 * n ^ 2 ∧ TotB c (bitV s n Z) W') ∧
    (∀ (fuel : ℕ) (W' : Vec n), c.corrLoop (Phase.comp c.G A j) fuel W = some W' → TotB c (bitV s n Z) W') := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL2, hnL⟩ := reachEv_ctx hU hs hZ hR hc
  have hcO := hK.ok
  have hCA := Phase.comp_subset c.G A hj
  have hCS : ∀ l ∈ Phase.comp c.G A j, c.inS l := fun l hl => hgi.ok.inS l (hCA hl)
  have hG := hcO.gcmJ hCS
  have hpd' := pd_of_GI hcO hgi hj hpd
  have hV : ∀ k : ℕ, k ≤ 2000 → ∀ v : ℤ, v ≤ lamE s n Z ^ k → v ≤ bitV s n Z := fun k hk v hv =>
    le_bitV hn hZ1 hk hv
  have hcard : (Phase.comp c.G A j).card ≤ n := (card_le_univ _).trans (by simp)
  have key : ∀ (i : ℕ) (W' : Vec n), CorrReach c (Phase.comp c.G A j) W i W' → i ≤ 4 * n ^ 2 ∧
      TotB c (bitV s n Z) W' := by
    intro i W' hRc
    obtain ⟨hi, -, hn1, hp, hht⟩ := CtxK.pdBulk hK hP hG hpd' hRc
    have hi' : i ≤ 4 * n ^ 2 := le_trans hi (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard 2))
    have h13 := c13_pd (s := s) hZ1 hi'
    have hL0 : 0 ≤ lamE s n Z := by linarith
    have hK2 : ctxKval s n Z ^ 2 ≤ lamE s n Z ^ 366 := by
      calc ctxKval s n Z ^ 2 ≤ (lamE s n Z ^ 183) ^ 2 := by gcongr
        _ = lamE s n Z ^ 366 := by ring
    have h13' : (0 : ℤ) ≤ 13 ^ i := by positivity
    have b1 : 2 * 13 ^ i * ctxKval s n Z ^ 2 ≤ lamE s n Z ^ 383 := by
      calc 2 * 13 ^ i * ctxKval s n Z ^ 2 ≤ lamE s n Z * lamE s n Z ^ 16 * lamE s n Z ^ 366 := by gcongr
        _ = lamE s n Z ^ 383 := by ring
    have b2 : 2 * ctxKval s n Z * 13 ^ i * ctxKval s n Z ^ 2 ≤ lamE s n Z ^ 566 := by
      calc 2 * ctxKval s n Z * 13 ^ i * ctxKval s n Z ^ 2 ≤
            lamE s n Z * lamE s n Z ^ 183 * lamE s n Z ^ 16 * lamE s n Z ^ 366 := by gcongr
        _ = lamE s n Z ^ 566 := by ring
    refine ⟨hi', fun l => hV 383 (by norm_num) _ ?_, fun m => hV 566 (by norm_num) _ (le_trans (hp m) b2),
      hV 566 (by norm_num) _ (le_trans hht b2)⟩
    have := abs_le_nrm W' l; linarith
  refine ⟨key, fun fuel W' hcl => ?_⟩
  obtain ⟨i, -, hRc⟩ := corrLoop_reach c (Phase.comp c.G A j) W fuel 0 W W' CorrReach.zero hcl
  exact (key i W' hRc).2

/-- **Bits of the worklist replay** `pdRepW` (`LEVICT-PROOF.md` Lemma 2.3, "any `i`") from a state: every total of
the replay (`RepR`: reached by positive firings on `C` whose height check continued) is a state, and it and every
firing from it are bounded as in `evBits_state`; the replay's `cont` and `stop` results are bounded totals. -/
theorem evBits_replay {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x : Fin n}
    (hc : choosePair c.E c.h = some (x, c.y)) {W₀ W : Vec n} {A : Finset (Fin n)} (hP : StP c W₀ A W)
    (C : Finset (Fin n)) :
    (∀ W', RepR c C W W' → StP c W₀ A W' ∧ TotB c (bitV s n Z) W' ∧ ∀ i, TotB c (bitV s n Z) (c.fire W' i)) ∧
    ∀ (fuel : ℕ) (W' : Vec n), (pdRepW c C fuel W = .cont W' ∨ ∃ ε, pdRepW c C fuel W = .stop W' ε) →
      TotB c (bitV s n Z) W' := by
  have hst : ∀ W', RepR c C W W' → StP c W₀ A W' ∧ TotB c (bitV s n Z) W' ∧
      ∀ i, TotB c (bitV s n Z) (c.fire W' i) := by
    intro W' hW'
    have hP' := hW'.stp hP
    obtain ⟨b1, b2, b3, b4⟩ := evBits_state hU hs hZ hR hc hP'
    exact ⟨hP', ⟨b1, b2, b3⟩, fun i => b4 i⟩
  refine ⟨hst, fun fuel W' h => ?_⟩
  obtain ⟨hcont, hstop⟩ := repLoop_reach c C W (n * fuel) W (toL C) RepR.zero
  rcases h with h | ⟨ε, h⟩
  · exact (hst W' (hcont W' h)).2.1
  · obtain ⟨W1, l, hW1, -, -, rfl⟩ := hstop W' ε h
    exact (hst W1 hW1).2.2 l

end Headline

end QuiverMutation.SimpleDesc.Evict

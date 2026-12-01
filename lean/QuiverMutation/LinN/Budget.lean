import QuiverMutation.Lin28.LocalWired

/-!
# Theorem N, Lemmas 4.1–4.3: the discounted future-amplitude budget

`docs/lean-ug/LINN-BLUEPRINT.md` §4 (reduce-n-power §4; unchanged in the n⁵ part, its (2.3)). For a pattern `K`
(`Lin28.PatOK`) and the tracked root `y` seen through its pairings, `U_K(y) = 6930 − P_K(y)`.

* 4.1 `UK_ge` (`P_K < 2310 ⇒ U_K ≥ 4621`; wired: `UK_ge_wired` via `Lin28.PK_lt_wired`), `UK_step` (along a
  `Lin28.KRun`, `U_K` drops by at least the amplitude of every firing at `K`).
* 4.2 `UK_sign_reversal` (`P ≤ μP'`, `μ ≥ 1`, `P < 2310` ⇒ `U' ≤ 2U`; wired: `UK_sign_reversal_wired`),
  `UK_compression_short` (wired: `UK_compression_short_wired`), `UK_compression_tall` (`P_K(x) ≤ 0` ⇒
  `U(b) ≤ (k+1)U(y)`); `disc_step`, `disc_telescope`: `U/Q` is nonincreasing and pays `a/Q` per firing.
* 4.3 `UK_end_le`: if every node of `K` fired in the phase and `j` maximizes the phase amplitudes `T_i`, then
  `U_K(y_end) ≤ 9240·T_j`; `future_budget`: the discounted future amplitude at `j` is at most `9240·T_j/Q(R)`.
-/

namespace QuiverMutation.LinN

open Lin28 Finset Matrix

set_option linter.unusedSectionVars false

/-- `U_K = 6930 − P_K`. -/
def UK (P : ℤ) : ℤ := 6930 - P

/-! ### Lemma 4.1 -/

lemma UK_ge {P : ℤ} (h : P < 2310) : 4621 ≤ UK P := by unfold UK; omega

section KRunFacts

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ}
  {p : ℕ → κ → ℤ} {jj : ℕ → Option κ} {aa : ℕ → ℤ} {s e : ℕ}

/-- **Lemma 4.1 (monotonicity).** Along a run seen from `K`, `U_K` drops by at least the amplitude of each firing
at a node of `K`, and never increases. -/
lemma UK_step (hP : PatOK G K v) (hr : KRun G K p jj aa s e) {t : ℕ} (h1 : s ≤ t) (h2 : t < e) :
    UK (PK K v (p (t + 1))) + (if (jj t).isSome then aa t else 0) ≤ UK (PK K v (p t)) := by
  have := PK_step hP hr h1 h2
  unfold UK; omega

/-- The total amplitude of the firings at `i` on `[s, e)` (the `T_i` of a phase). -/
def Tamp (jj : ℕ → Option κ) (aa : ℕ → ℤ) (i : κ) (s e : ℕ) : ℤ :=
  ∑ t ∈ Ico s e, if jj t = some i then aa t else 0

/-- **Lemma 4.3 (end of a reset phase).** If every node of `K` fires on `[s, e)` and `j ∈ K` has the largest
total amplitude, then `U_K(y_end) ≤ 9240 T_j`. -/
theorem UK_end_le (hP : PatOK G K v) (hr : KRun G K p jj aa s e)
    (hfire : ∀ i ∈ K, ∃ t, s ≤ t ∧ t < e ∧ jj t = some i) {j : κ} (hj : j ∈ K)
    (hmax : ∀ i ∈ K, Tamp jj aa i s e ≤ Tamp jj aa j s e) : UK (PK K v (p e)) ≤ 9240 * Tamp jj aa j s e := by
  have hle : ∀ i, ∀ t, s ≤ t → t < e → jj t = some i → aa t ≤ Tamp jj aa i s e := by
    intro i t h1 h2 h3
    have := single_le_sum (f := fun t => if jj t = some i then aa t else 0) (fun t ht => by
      simp only; split_ifs
      · exact (hr.pos t (mem_Ico.1 ht).1 (mem_Ico.1 ht).2).le
      · exact le_rfl) (mem_Ico.2 ⟨h1, h2⟩)
    simpa [h3] using this
  have hT1 : 1 ≤ Tamp jj aa j s e := by
    obtain ⟨t, h1, h2, h3⟩ := hfire j hj
    have := hle j t h1 h2 h3; have := hr.pos t h1 h2; omega
  have hpe : ∀ i ∈ K, -Tamp jj aa j s e ≤ p e i := by
    intro i hi
    obtain ⟨t, h1, h2, h3, h4⟩ := exists_last (P := fun t => jj t = some i) (hfire i hi)
    have := pair_ge_last hP hr hi h1 h2 le_rfl h3 h4
    have := hle i t h1 h2 h3
    have := hmax i hi
    omega
  have hv : ∑ i ∈ K, v i ≤ 2310 := by
    calc ∑ i ∈ K, v i ≤ ∑ _i ∈ K, (231 : ℤ) := sum_le_sum fun i hi => hP.wit.le i hi
      _ = 231 * K.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 2310 := by have := hP.card; omega
  have hPK : -(2310 * Tamp jj aa j s e) ≤ PK K v (p e) := by
    have h1 : ∑ i ∈ K, v i * (-Tamp jj aa j s e) ≤ PK K v (p e) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpe i hi) (by linarith [hP.wit.pos i hi])
    have h2 : ∑ i ∈ K, v i * (-Tamp jj aa j s e) = -(Tamp jj aa j s e) * ∑ i ∈ K, v i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [h2] at h1
    nlinarith
  unfold UK
  omega

end KRunFacts

/-! ### Lemma 4.2: exceptional operations -/

/-- **Sign reversal**: `P ≤ μ P'` with `μ ≥ 1` and `P < 2310` give `U(y') ≤ 2 U(y)`. -/
theorem UK_sign_reversal {P P' : ℤ} {μ : ℝ} (hμ : 1 ≤ μ) (h : (P : ℝ) ≤ μ * P') (hP : P < 2310) :
    UK P' ≤ 2 * UK P := by
  unfold UK
  rcases le_or_gt P 0 with hP0 | hP0
  · have hPP : P ≤ P' := by
      rcases le_or_gt 0 P' with h0 | h0
      · omega
      · have : (P' : ℝ) < 0 := by exact_mod_cast h0
        have : (P : ℝ) ≤ P' := by nlinarith
        exact_mod_cast this
    omega
  · have : 0 < P' := by
      by_contra hc; push Not at hc
      have : (P' : ℝ) ≤ 0 := by exact_mod_cast hc
      have : (0 : ℝ) < P := by exact_mod_cast hP0
      nlinarith
    omega

/-- **Compression, the short position**: `P_K(δ) ≤ 0` gives `U(x − kδ) ≤ U(x)`. -/
theorem UK_compression_short {Px Pd k : ℤ} (hk : 0 ≤ k) (hd : Pd ≤ 0) : UK (Px - k * Pd) ≤ UK Px := by
  unfold UK; nlinarith

/-- **Compression, the tall position**: with the pivot obtuse to `K` (`P_K(x) ≤ 0`),
`U(b) = U((k+1)y − (k+2)x) ≤ (k+1) U(y)`. -/
theorem UK_compression_tall {Px Py k : ℤ} (hk : 0 ≤ k) (hx : Px ≤ 0) :
    UK ((k + 1) * Py - (k + 2) * Px) ≤ (k + 1) * UK Py := by
  unfold UK; nlinarith

/-- **The discount step**: if `U' + a ≤ c U` and `Q' = c Q` with `c ≥ 1`, then `U'/Q' + a/Q' ≤ U/Q`. -/
theorem disc_step {U U' a c Q Q' : ℝ} (hQ : 0 < Q) (hc : 1 ≤ c) (hU : U' + a ≤ c * U) (hQ' : Q' = c * Q) :
    U' / Q' + a / Q' ≤ U / Q := by
  have hc0 : 0 < c := by linarith
  rw [hQ', ← add_div, div_le_div_iff₀ (by positivity) hQ]
  have : (U' + a) * Q ≤ c * U * Q := mul_le_mul_of_nonneg_right hU hQ.le
  nlinarith

/-- **Telescoping the discounted budget**: if `U/Q` pays `a_t/Q_{t+1}` at each step of `[s, e)` and `U_e ≥ 0`, the
total discounted payment is at most `U_s/Q_s`. -/
theorem disc_telescope {U Q a : ℕ → ℝ} {s e : ℕ} (hse : s ≤ e)
    (hstep : ∀ t, s ≤ t → t < e → U (t + 1) / Q (t + 1) + a t / Q (t + 1) ≤ U t / Q t)
    (hUe : 0 ≤ U e / Q e) : ∑ t ∈ Ico s e, a t / Q (t + 1) ≤ U s / Q s := by
  have key : ∀ t, s ≤ t → t ≤ e → ∑ x ∈ Ico s t, a x / Q (x + 1) + U t / Q t ≤ U s / Q s := by
    intro t hst hte
    induction t, hst using Nat.le_induction with
    | base => simp
    | succ t hst ih =>
      rw [Finset.sum_Ico_succ_top hst]
      have := hstep t hst (by omega)
      have := ih (by omega)
      linarith
  have := key e hse le_rfl
  linarith

/-- **Lemma 4.3 (future budget).** Combining `UK_end_le` with the telescoped discount: the discounted amplitude
paid on a later valid interval is at most `9240 T_j / Q(R)`. -/
theorem future_budget {U Q a : ℕ → ℝ} {s e : ℕ} (hse : s ≤ e) {Tj QR : ℝ} (hQR : 0 < QR) (hQs : Q s = QR)
    (hUs : U s ≤ 9240 * Tj)
    (hstep : ∀ t, s ≤ t → t < e → U (t + 1) / Q (t + 1) + a t / Q (t + 1) ≤ U t / Q t)
    (hUe : 0 ≤ U e / Q e) : ∑ t ∈ Ico s e, a t / Q (t + 1) ≤ 9240 * Tj / QR := by
  have := disc_telescope hse hstep hUe
  rw [hQs] at this
  exact this.trans (div_le_div_of_nonneg_right hUs hQR.le)

/-! ### Wired versions (the geometric inputs discharged by the Lin28 local layer) -/

section Wired

variable {n : ℕ} {κ : Type*} {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} {w0 : Mat n}
  (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0)

include hB hw0 hP in
/-- **Lemma 4.1, wired**: on a valid interval (`y ∈ P` at least as tall as the pattern), `U_K(y) ≥ 4621`. -/
theorem UK_ge_wired {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ} (hPat : PatOK G K v)
    (hR : PatRoots B φ σ G K) (hK : K.Nonempty) {p : κ → ℤ} {y : Vec n} (hy : y ∈ PosSys B φ)
    (htall : ∀ i ∈ K, ev φ (σ i) ≤ ev φ y) (hp : ∀ i ∈ K, p i = bil (cartan B) y (σ i)) :
    4621 ≤ UK (PK K v p) :=
  UK_ge (PK_lt_wired hB hw0 hP hPat hR hK hy htall hp)

include hB hw0 hP in
/-- **Lemma 4.2, sign reversal, wired**: for `y' = px − y` (`p = ⟨y, x⟩ ≥ 3`, `h(x) < h(y)`, `y' ∈ P`) with `y`
valid for `K`, `U_K(y') ≤ 2 U_K(y)`. -/
theorem UK_sign_reversal_wired {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ}
    (hPat : PatOK G K v) (hR : PatRoots B φ σ G K) (hK : K.Nonempty) {x y : Vec n} (hx : x ∈ PosSys B φ)
    (hy : y ∈ PosSys B φ) (hne : x ≠ y) (hp : 3 ≤ bil (cartan B) y x) (hxy : ev φ x < ev φ y)
    (hy' : 0 < ev φ (bil (cartan B) y x • x - y)) (htall : ∀ i ∈ K, ev φ (σ i) ≤ ev φ y) :
    UK (PK K v (pairs B σ (bil (cartan B) y x • x - y))) ≤ 2 * UK (PK K v (pairs B σ y)) := by
  have hS := isCartanLike_cartan hB
  have hroot : IsRealRoot (cartan B) (bil (cartan B) y x • x - y) := by
    have h1 := ((hx.1.reflMat_isW hS).isRealRoot hy.1).neg hS
    rwa [reflMat_mulVec, bil_comm hS x y, neg_sub] at h1
  have hy'P : bil (cartan B) y x • x - y ∈ PosSys B φ := ⟨hroot, hy'⟩
  have hev : ev φ (bil (cartan B) y x • x - y) = bil (cartan B) y x * ev φ x - ev φ y := by
    rw [sub_eq_add_neg, ev_add, ev_neg, ev_smul]; ring
  have hsr := sign_reversal_height_wired hB hw0 hP hx hy hne hp hxy
  have hlt : ev φ (bil (cartan B) y x • x - y) < ev φ y := by
    rw [hev]; have := hy.2; linarith
  have hne' : bil (cartan B) y x • x - y ≠ y := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hq : bil (cartan B) y (bil (cartan B) y x • x - y) =
      bil (cartan B) y x * bil (cartan B) y x - 2 := by
    have h2 := hy.1.bil_self hS
    unfold bil at h2 ⊢
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [h2]
  have hq2 : 2 ≤ bil (cartan B) y (bil (cartan B) y x • x - y) := by rw [hq]; nlinarith
  have hid := imaginary_direction_wired hB hw0 hP hR hPat.off hPat.wit hK hy'P hy hne' hq2 hlt
  have hPy : PK K v (pairs B σ y) < 2310 :=
    PK_lt_wired hB hw0 hP hPat hR hK hy htall fun i _ => rfl
  exact UK_sign_reversal (one_le_muP (by exact_mod_cast hq2)) hid hPy

include hB hw0 hP in
/-- **Lemma 4.2, compression (short position), wired**: for `⟨y, x⟩ = 2`, `h(x) < h(y)`, `k ≥ 0`:
`U_K(x − k(y − x)) ≤ U_K(x)`. -/
theorem UK_compression_short_wired {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ}
    (hPat : PatOK G K v) (hR : PatRoots B φ σ G K) (hK : K.Nonempty) {x y : Vec n} (hx : x ∈ PosSys B φ)
    (hy : y ∈ PosSys B φ) (hne : x ≠ y) (h2 : bil (cartan B) y x = 2) (hxy : ev φ x < ev φ y) {k : ℤ}
    (hk : 0 ≤ k) : UK (PK K v (pairs B σ (x - k • (y - x)))) ≤ UK (PK K v (pairs B σ x)) := by
  have hid := imaginary_direction_wired hB hw0 hP hR hPat.off hPat.wit hK hx hy hne (by omega) hxy
  rw [h2, muP_two, one_mul, PK_pairs, PK_pairs] at hid
  have hd : bil (cartan B) (y - x) (zK K v σ) ≤ 0 := by
    rw [bil_sub_left]
    have : (bil (cartan B) y (zK K v σ) : ℝ) ≤ bil (cartan B) x (zK K v σ) := hid
    have : bil (cartan B) y (zK K v σ) ≤ bil (cartan B) x (zK K v σ) := by exact_mod_cast this
    omega
  rw [PK_pairs, PK_pairs, bil_sub_smul_left]
  exact UK_compression_short hk hd

end Wired

end QuiverMutation.LinN

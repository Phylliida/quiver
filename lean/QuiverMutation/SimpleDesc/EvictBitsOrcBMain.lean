import QuiverMutation.SimpleDesc.EvictBitsOrcBFold2
import QuiverMutation.SimpleDesc.EvictSort5Final

/-!
# LEVICT bit costs: the instrumented step-5 oracle and "large" decision record `≤ 2^(10000·bitE)`

**`mx_sortBlockC2B`**, **`mx_largeCB`**: at a step-5 call of a reachable state (hypotheses as at the call sites of
the costed rule), every operand bound recorded by `sortBlockC2B` / `largeCB` is `≤ 2^(10000·(size s + n²Z²))`.
With `toC_sortBlockC2B`, `toC_largeCB` (`EvictBitsOrcBVal.lean`) these are the costed oracle's runs.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

lemma lamE_pow_cast (s n Z k : ℕ) : ((2 ^ (k * bitE s n Z) : ℕ) : ℤ) = lamE s n Z ^ k := by
  unfold lamE; push_cast; rw [← pow_mul, mul_comm]

lemma toV {s Z m k : ℕ} (hL2 : 2 ≤ lamE s n Z) (hk : k ≤ 10000) (h : (m : ℤ) ≤ lamE s n Z ^ k) :
    m ≤ 2 ^ (10000 * bitE s n Z) := by
  have h1 : lamE s n Z ^ k ≤ lamE s n Z ^ 10000 := pow_le_pow_right₀ (by linarith) hk
  have h2 : (m : ℤ) ≤ ((2 ^ (10000 * bitE s n Z) : ℕ) : ℤ) := by rw [lamE_pow_cast]; linarith
  exact_mod_cast h2

lemma opX_le_V {s Z b k : ℕ} (hL2 : 2 ≤ lamE s n Z) (hk : 4 * k + 10 ≤ 10000) (hb : (b : ℤ) ≤ lamE s n Z ^ k) :
    opX b ≤ 2 ^ (10000 * bitE s n Z) := toV hL2 (k := 4 * k + 10) hk (opX_le_pow hL2 hb)

lemma n_le_cmag (c : Ctx n) : n ≤ c.cmag := by unfold Ctx.cmag; omega

lemma model_h0 {Λ : ℤ} (hΛ : 2 ≤ Λ) (hnL : (n : ℤ) ≤ Λ) {cm : ℕ} (hcm : (cm : ℤ) ≤ Λ ^ 380) {J : Type}
    [Fintype J] {r : ℕ} {αZ : J → Fin r → ℤ} (hα : ∀ i t, |αZ i t| ≤ 2) (hJ : Fintype.card J ≤ n + 3)
    (hr : r ≤ n + 3) {len ex : ℕ} (hlen : len ≤ n + 4) (hex : ex ≤ 6 * n + 2) :
    (opX (cm + len + nrmJ (gramZ αZ) + ex) : ℤ) ≤ Λ ^ 1600 := by
  have hG := nrmJ_gramZ_le hα
  have hJ' : (Fintype.card J : ℤ) ≤ 4 * Λ := by
    have : (Fintype.card J : ℤ) ≤ n + 3 := by exact_mod_cast hJ
    linarith
  have hr' : (r : ℤ) ≤ 4 * Λ := by
    have : (r : ℤ) ≤ n + 3 := by exact_mod_cast hr
    linarith
  have hJ0 : (0 : ℤ) ≤ Fintype.card J := by positivity
  have hG' : (nrmJ (gramZ αZ) : ℤ) ≤ (4 * Λ) * ((4 * Λ) * (4 * (4 * Λ))) :=
    le_trans hG (mul_le_mul hJ' (mul_le_mul hJ' (by linarith) (by positivity) (by linarith)) (by positivity)
      (by linarith))
  have h256 : (256 : ℤ) ≤ Λ ^ 8 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΛ 8)
  have e1 : (4 * Λ) * ((4 * Λ) * (4 * (4 * Λ))) = 256 * Λ ^ 3 := by ring
  have hL3 : (0 : ℤ) ≤ Λ ^ 3 := by positivity
  have h11 : 256 * Λ ^ 3 ≤ Λ ^ 11 := by
    calc 256 * Λ ^ 3 ≤ Λ ^ 8 * Λ ^ 3 := mul_le_mul_of_nonneg_right h256 hL3
      _ = Λ ^ 11 := by ring
  have h11' : Λ ^ 11 ≤ Λ ^ 380 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hlen' : (len : ℤ) ≤ n + 4 := by exact_mod_cast hlen
  have hex' : (ex : ℤ) ≤ 6 * n + 2 := by exact_mod_cast hex
  have h1 : (1 : ℤ) ≤ Λ ^ 380 := one_le_pow₀ (by linarith)
  have hnn : (n : ℤ) ≤ Λ ^ 380 := le_trans hnL (le_self_pow₀ (by linarith) (by norm_num))
  have hb : ((cm + len + nrmJ (gramZ αZ) + ex : ℕ) : ℤ) ≤ Λ ^ 390 := by
    have e : Λ ^ 390 = Λ ^ 10 * Λ ^ 380 := by ring
    have h1024 : (1024 : ℤ) ≤ Λ ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΛ 10)
    have : (16 : ℤ) * Λ ^ 380 ≤ Λ ^ 10 * Λ ^ 380 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    push_cast; linarith
  exact le_trans (opX_le_pow hΛ hb) (pow_le_pow_right₀ (by linarith) (by norm_num))

section Call

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel}
include hU hs hZ

variable {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x : Fin n}
  (hc : choosePair c.E c.h = some (x, c.y)) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j : Fin n}
  (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
  (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv) (hP : ∀ V B, StP c V B W) {hY : ℤ} (hhY : hY = c.ht W)
include hR hc hgi hj hB hP hhY

/-- The model totals at the block's pairings, after a passing check. -/
lemma tot_le {J : Type} [Fintype J] (π : J → Fin n) (hJ : Fintype.card J = (Phase.comp c.G A j).card)
    (hπ : ∀ i, π i ∈ Phase.comp c.G A j) {m : ℕ} (hm : m ≤ n + 3) :
    (totAX m (fun i => pv (π i)) : ℤ) ≤ lamE s n Z ^ 6100 ∧ (totDX m (fun i => pv (π i)) : ℤ) ≤ lamE s n Z ^ 6100 ∧
    (totAtX m (fun i => pv (π i)) : ℤ) ≤ lamE s n Z ^ 6100 ∧ (totDtX m (fun i => pv (π i)) : ℤ) ≤ lamE s n Z ^ 6100 ∧
    (largeQX m (fun i => pv (π i)) : ℤ) ≤ lamE s n Z ^ 6100 := by
  obtain ⟨-, hpvK, -, hL2, -, -, hK0, hKl, hnL, -⟩ := call_mag hU hs hZ hR hc hgi hB hP hhY
  have hcard : Fintype.card J ≤ n + 3 := by
    rw [hJ]; exact le_trans (card_le_univ _) (by simp)
  exact totX_le hL2 hK0 hKl hnL _ hcard (fun i => hpvK _ (hπ i)) hm

/-- **The PD models** record `≤ 2^(10000·bitE)`. -/
lemma mx_pdModelsB (d₀ : Fin n) : (pdModelsB c (Phase.comp c.G A j) nb Cl d₀ pv).mx ≤ 2 ^ (10000 * bitE s n Z) := by
  obtain ⟨hmag, -, hlen, hL2, hn, -, -, -, hnL, -⟩ := call_mag hU hs hZ hR hc hgi hB hP hhY
  have hcm : ((c.cmag : ℕ) : ℤ) ≤ lamE s n Z ^ 380 := le_trans (Nat.cast_le.2 (by omega)) hmag
  have hT : opX (n + Cl.length) ≤ 2 ^ (10000 * bitE s n Z) := by
    have := n_le_cmag c
    exact opX_le_V hL2 (k := 380) (by norm_num) (le_trans (Nat.cast_le.2 (by omega)) hmag)
  unfold pdModelsB
  simp only [BC.mx_bind, mx_btick]
  refine max_le hT (max_le ?_ ?_)
  · refine mx_tryModelB_le _ _ _ _ _ _ _ _ _ _ _ pv
      (toV hL2 (by norm_num) (model_h0 hL2 hnL hcm (aZ_le _) (by simp; omega) (by omega)
        (le_trans (walkA_length _ _ _) (by omega)) (by omega))) fun π hJ hπ => ?_
    exact toV hL2 (k := 6100) (by norm_num) (le_trans (Nat.cast_le.2 (mx_totAB _ _))
      (tot_le hU hs hZ hR hc hgi hj hB hP hhY π hJ hπ (m := Cl.length) (by omega)).1)
  · split
    · simp
    · simp only [BC.mx_bind, mx_btick]
      refine max_le hT ?_
      refine mx_tryModelB_le _ _ _ _ _ _ _ _ _ _ _ pv
        (toV hL2 (by norm_num) (model_h0 hL2 hnL hcm (dZ_le _) (by simp; omega) (by omega)
          (le_trans (walkD_length _ _ _) (by omega)) (by omega))) fun π hJ hπ => ?_
      exact toV hL2 (k := 6100) (by norm_num) (le_trans (Nat.cast_le.2 (mx_totDB _ _))
        (tot_le hU hs hZ hR hc hgi hj hB hP hhY π hJ hπ (m := Cl.length - 2) (by omega)).2.1)

/-- **The affine models** record `≤ 2^(10000·bitE)`. -/
lemma mx_affModelsB2 (d₀ : Fin n) :
    (affModelsB2 c (Phase.comp c.G A j) nb Cl d₀ b pv).mx ≤ 2 ^ (10000 * bitE s n Z) := by
  obtain ⟨hmag, -, hlen, hL2, hn, -, -, -, hnL, -⟩ := call_mag hU hs hZ hR hc hgi hB hP hhY
  have hcm : ((c.cmag : ℕ) : ℤ) ≤ lamE s n Z ^ 380 := le_trans (Nat.cast_le.2 (by omega)) hmag
  have hT : opX (n + Cl.length) ≤ 2 ^ (10000 * bitE s n Z) := by
    have := n_le_cmag c
    exact opX_le_V hL2 (k := 380) (by norm_num) (le_trans (Nat.cast_le.2 (by omega)) hmag)
  have hb6 : nrmZ b + 2 ≤ 6 * n + 2 := by
    have := nrmZ_le (v := b) (B := 6) fun i => by rw [abs_of_nonneg (hgi.range i).1]; exact (hgi.range i).2
    have : nrmZ b ≤ n * 6 := by exact_mod_cast this
    omega
  unfold affModelsB2
  simp only [BC.mx_bind, mx_btick]
  refine max_le hT (max_le ?_ ?_)
  · refine mx_tryModelB_le _ _ _ _ _ _ _ _ _ _ _ pv
      (toV hL2 (by norm_num) (model_h0 hL2 hnL hcm (atZ_le _) (by simp; omega) (by omega)
        (le_trans (walkAt_length _ _ _) (by omega)) hb6)) fun π hJ hπ => ?_
    exact le_trans (mx_totAtB2 _ _) (toV hL2 (k := 6100) (by norm_num)
      (tot_le hU hs hZ hR hc hgi hj hB hP hhY π hJ hπ (m := Cl.length - 1) (by omega)).2.2.1)
  · split
    · simp
    · simp only [BC.mx_bind, mx_btick]
      refine max_le hT ?_
      refine mx_tryModelB_le _ _ _ _ _ _ _ _ _ _ _ pv
        (toV hL2 (by norm_num) (model_h0 hL2 hnL hcm (dtZ_le _) (by simp; omega) (by omega)
          (le_trans (walkDt_length _ _ _) (by omega)) hb6)) fun π hJ hπ => ?_
      exact le_trans (mx_totDtB2 _ _) (toV hL2 (k := 6100) (by norm_num)
        (tot_le hU hs hZ hR hc hgi hj hB hP hhY π hJ hπ (m := Cl.length - 3) (by omega)).2.2.2.1)

end Call

end QuiverMutation.SimpleDesc.EvictSort5

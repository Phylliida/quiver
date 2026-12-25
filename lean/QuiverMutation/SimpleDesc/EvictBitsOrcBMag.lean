import QuiverMutation.SimpleDesc.EvictBitsOrcBSolve

/-!
# LEVICT bit costs: magnitudes at a step-5 call, the models

* `opX_le_pow`: `opX b ≤ Λ^(4k+10)` if `b ≤ Λ^k`.
* `call_mag`: at a step-5 call of a reachable state (`StP` state `W`, block data `BlkOK`), the ℓ¹ magnitudes read by
  the integer ticks of the oracle sum to `≤ lamE^380`, and `|pv l| ≤ K²` on the block.
* `totX_le`: the a-priori bounds of the model totals at model pairings `|q_i| ≤ K²` are `≤ lamE^6100`.
* `mx_tryModelB_le`: `tryModelB` records its own bound and, only after the check `VChk` (so `π i ∈ C`), the total's.
* `nrmJ_gramZ_le` with `aZ_le`, `dZ_le`, `atZ_le`, `dtZ_le`: the model matrices are small.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

lemma opX_mono {a b : ℕ} (h : a ≤ b) : opX a ≤ opX b := by unfold opX; gcongr

lemma opX_le_pow {Λ : ℤ} (hΛ : 2 ≤ Λ) {b k : ℕ} (hb : (b : ℤ) ≤ Λ ^ k) : (opX b : ℤ) ≤ Λ ^ (4 * k + 10) := by
  unfold opX; push_cast
  have h0 : (1 : ℤ) ≤ Λ ^ k := one_le_pow₀ (by linarith)
  have h1 : (b : ℤ) + 1 ≤ 2 * Λ ^ k := by linarith
  have h2 : ((b : ℤ) + 1) ^ 4 ≤ (2 * Λ ^ k) ^ 4 := by gcongr
  have h3 : (1024 : ℤ) ≤ Λ ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΛ 10)
  have h4 : (0 : ℤ) ≤ Λ ^ (4 * k) := by positivity
  calc 64 * ((b : ℤ) + 1) ^ 4 ≤ 64 * (2 * Λ ^ k) ^ 4 := by linarith
    _ = 1024 * Λ ^ (4 * k) := by ring
    _ ≤ Λ ^ 10 * Λ ^ (4 * k) := by nlinarith
    _ = Λ ^ (4 * k + 10) := by ring

lemma nrmL_le {l : List (Fin n)} {v : Vec n} {B : ℤ} (h : ∀ m ∈ l, |v m| ≤ B) :
    (nrmL l v : ℤ) ≤ l.length * B := by
  induction l with
  | nil => simp [nrmL]
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun m hm => h m (List.mem_cons_of_mem a hm)
    have e : (nrmL (a :: l) v : ℤ) = |v a| + (nrmL l v : ℤ) := by
      simp only [nrmL, List.map_cons, List.sum_cons, Nat.cast_add, Int.natCast_natAbs]
    rw [e]; simp only [List.length_cons, Nat.cast_succ]; linarith

lemma nrmZ_le {v : Vec n} {B : ℤ} (h : ∀ i, |v i| ≤ B) : (nrmZ v : ℤ) ≤ n * B := by
  simp only [nrmZ, Nat.cast_sum, Int.natCast_natAbs]
  calc ∑ i, |v i| ≤ ∑ _i : Fin n, B := sum_le_sum fun i _ => h i
    _ = n * B := by simp

lemma nrmM_le {M : Mat n} {B : ℤ} (h : ∀ i j, |M i j| ≤ B) : (nrmM M : ℤ) ≤ n * (n * B) := by
  simp only [nrmM, Nat.cast_sum, Int.natCast_natAbs]
  calc ∑ i, ∑ j, |M i j| ≤ ∑ _i : Fin n, ∑ _j : Fin n, B := sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = n * (n * B) := by simp

lemma nrmO_le {J : Type} [Fintype J] {q : J → ℤ} {B : ℤ} (h : ∀ i, |q i| ≤ B) :
    (nrmO q : ℤ) ≤ Fintype.card J * B := by
  simp only [nrmO, Nat.cast_sum, Int.natCast_natAbs]
  calc ∑ i, |q i| ≤ ∑ _i : J, B := sum_le_sum fun i _ => h i
    _ = Fintype.card J * B := by simp

lemma call_mag_arith {K Λ : ℤ} {n : ℕ} (hn : 1 ≤ n) (hK2 : 2 ≤ K) (hKl : K ≤ Λ ^ 183) (hnL : (n : ℤ) ≤ Λ)
    (hL2 : 2 ≤ Λ) {len g h b l w y : ℤ} (hlen : len ≤ n) (hG : g ≤ n * (n * K)) (hh : h ≤ n * K) (hb : b ≤ n * 6)
    (hl : l ≤ len * K ^ 2) (hw : w ≤ K) (hy : y ≤ K) :
    n + g + h + b + l + w + y + len ≤ Λ ^ 380 := by
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℤ) ≤ n := by linarith
  have hK1 : (1 : ℤ) ≤ K := by linarith
  have hKK : K ≤ K ^ 2 := by nlinarith
  have hK20 : (0 : ℤ) ≤ K ^ 2 := sq_nonneg K
  have a1 : len * K ^ 2 ≤ n * K ^ 2 := mul_le_mul_of_nonneg_right hlen hK20
  have a2 : (n : ℤ) * K ^ 2 ≤ n * (n * K ^ 2) := le_mul_of_one_le_left (by positivity) hn1
  have a3 : (n : ℤ) ≤ n * K ^ 2 := le_mul_of_one_le_right hn0 (by nlinarith)
  have a4 : K ≤ n * K ^ 2 := le_trans hKK (le_mul_of_one_le_left hK20 hn1)
  have hnK : (n : ℤ) * K ≤ n * K ^ 2 := mul_le_mul_of_nonneg_left hKK hn0
  have hnnK : (n : ℤ) * (n * K) ≤ n * (n * K ^ 2) := mul_le_mul_of_nonneg_left hnK hn0
  have hsum : n + g + h + b + l + w + y + len ≤ 16 * ((n : ℤ) * (n * K ^ 2)) := by linarith
  have hΛ2 : (16 : ℤ) ≤ Λ ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL2 4)
  have hKK' : K ^ 2 ≤ Λ ^ 366 := by
    calc K ^ 2 ≤ (Λ ^ 183) ^ 2 := by gcongr
      _ = Λ ^ 366 := by ring
  have hnn : (n : ℤ) * n ≤ Λ * Λ := mul_le_mul hnL hnL hn0 (by linarith)
  have h1 : (n : ℤ) * (n * K ^ 2) ≤ Λ * Λ * Λ ^ 366 := by
    rw [← mul_assoc]; exact mul_le_mul hnn hKK' hK20 (by positivity)
  have h2 : 16 * ((n : ℤ) * (n * K ^ 2)) ≤ Λ ^ 4 * (Λ * Λ * Λ ^ 366) :=
    mul_le_mul hΛ2 h1 (by positivity) (by positivity)
  have e2 : Λ ^ 4 * (Λ * Λ * Λ ^ 366) = Λ ^ 372 := by ring
  have h3 : Λ ^ 372 ≤ Λ ^ 380 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

/-! ### Magnitudes at a call -/

section Mag

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel}
include hU hs hZ

/-- **Magnitudes at a step-5 call.** -/
lemma call_mag {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x : Fin n}
    (hc : choosePair c.E c.h = some (x, c.y)) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b)
    {C : Finset (Fin n)} {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
    (hB : BlkOK c C W Cl nb pv) (hP : ∀ V B, StP c V B W) {hY : ℤ} (hhY : hY = c.ht W) :
    ((c.cmag + nrmZ b + nrmL Cl pv + nrmZ W + hY.natAbs + Cl.length : ℕ) : ℤ) ≤ lamE s n Z ^ 380 ∧
    (∀ l ∈ C, |pv l| ≤ ctxKval s n Z ^ 2) ∧ Cl.length ≤ n ∧ 2 ≤ lamE s n Z ∧ 1 ≤ n ∧ 1 ≤ Z ∧
    0 ≤ ctxKval s n Z ∧ ctxKval s n Z ≤ lamE s n Z ^ 183 ∧ (n : ℤ) ≤ lamE s n Z ∧ CtxK c (ctxKval s n Z) := by
  obtain ⟨hK, hn, hZ1, hK0, hKl, hL2, hnL⟩ := reachEv_ctx hU hs hZ hR hc
  have hK' : CtxK c (ctxKval s n Z) := hK
  obtain ⟨hW0, -, hnW, hpW, hht0, hhtK⟩ := hK'.stp (hP W ∅)
  have hpv : ∀ l ∈ C, |pv l| ≤ ctxKval s n Z ^ 2 := fun l hl => by rw [hB.pv l hl]; exact hpW l
  have hlen : Cl.length ≤ n := by simpa using hB.nodup.length_le_card
  have hK2 : 2 ≤ ctxKval s n Z := hK'.two
  refine ⟨?_, hpv, hlen, hL2, hn, hZ1, hK0, hKl, hnL, hK'⟩
  have e1 : (c.cmag : ℤ) = n + nrmM c.G + nrmZ c.h := by simp [Ctx.cmag]
  have hG := nrmM_le (M := c.G) hK'.G
  have hh := nrmZ_le (v := c.h) hK'.abs_h
  have hb := nrmZ_le (v := b) (B := 6) fun i => by
    rw [abs_of_nonneg (hgi.range i).1]; exact (hgi.range i).2
  have hl := nrmL_le (l := Cl) (v := pv) fun m hm => hpv m ((hB.mem m).1 hm)
  have hWn : (nrmZ W : ℤ) ≤ ctxKval s n Z := by
    have : (nrmZ W : ℤ) = nrm W := by simp [nrmZ, nrm, Nat.cast_sum, Int.natCast_natAbs]
    rw [this]; linarith
  have hY' : ((hY.natAbs : ℕ) : ℤ) ≤ ctxKval s n Z := by
    rw [Int.natCast_natAbs, hhY, abs_of_pos hht0]; exact hhtK
  have hlen' : (Cl.length : ℤ) ≤ n := by exact_mod_cast hlen
  have hfin := call_mag_arith hn hK2 hKl hnL hL2 hlen' hG hh hb hl hWn hY'
  push_cast; rw [e1]; push_cast at hfin; linarith

end Mag

/-! ### The models -/

lemma abs_single_le {r : ℕ} (i t : Fin r) : |(Pi.single i (1 : ℤ) : Fin r → ℤ) t| ≤ 1 := by
  rw [Pi.single_apply]; split_ifs <;> simp

lemma abs_pm_le {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a - b| ≤ 2 ∧ |a + b| ≤ 2 ∧ |-(a + b)| ≤ 2 := by
  have := abs_le.1 ha; have := abs_le.1 hb
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

lemma aZ_le (m : ℕ) (i : Fin m) (t : Fin (m + 1)) : |aZ m i t| ≤ 2 := by
  simp only [aZ, Pi.sub_apply]; exact (abs_pm_le (abs_single_le _ _) (abs_single_le _ _)).1

lemma atZ_le (m : ℕ) (i : Option (Fin m)) (t : Fin (m + 1)) : |atZ m i t| ≤ 2 := by
  rcases i with _ | i
  · simp only [atZ, Pi.sub_apply]; exact (abs_pm_le (abs_single_le _ _) (abs_single_le _ _)).1
  · exact aZ_le m i t

lemma dZ_le (k : ℕ) (i t : Fin (k + 2)) : |dZ k i t| ≤ 2 := by
  rw [dZ_apply]; split_ifs <;> norm_num

lemma dtZ_le (k : ℕ) (i : Option (Fin (k + 2))) (t : Fin (k + 2)) : |dtZ k i t| ≤ 2 := by
  rcases i with _ | i
  · simp only [dtZ, Pi.neg_apply, Pi.add_apply]
    exact (abs_pm_le (abs_single_le _ _) (abs_single_le _ _)).2.2
  · exact dZ_le k i t

lemma nrmJ_gramZ_le {J : Type} [Fintype J] {r : ℕ} {αZ : J → Fin r → ℤ} (h : ∀ i t, |αZ i t| ≤ 2) :
    (nrmJ (gramZ αZ) : ℤ) ≤ Fintype.card J * (Fintype.card J * (4 * r)) := by
  have hg : ∀ i j, |gramZ αZ i j| ≤ 4 * r := fun i j => by
    unfold gramZ
    calc |∑ k, αZ i k * αZ j k| ≤ ∑ k, |αZ i k * αZ j k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin r, (4 : ℤ) := sum_le_sum fun k _ => by
          rw [abs_mul]; nlinarith [h i k, h j k, abs_nonneg (αZ i k), abs_nonneg (αZ j k)]
      _ = 4 * r := by simp; ring
  simp only [nrmJ, Nat.cast_sum, Int.natCast_natAbs]
  calc ∑ i, ∑ j, |gramZ αZ i j| ≤ ∑ _i : J, ∑ _j : J, 4 * (r : ℤ) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hg i j
    _ = Fintype.card J * (Fintype.card J * (4 * r)) := by simp

/-- `tryModelB` records its bound and, after a passing check (`π i ∈ C`), the total's. -/
lemma mx_tryModelB_le {J : Type} [Fintype J] [DecidableEq J] (c : Ctx n) (C : Finset (Fin n))
    (nb : Fin n → List (Fin n)) (Gm : Matrix J J ℤ) (mnb : J → List J) (idx : J → ℕ) (unidx : ℕ → Option J)
    (L : List (Fin n)) (d₀ : Fin n) (ok : (J → Fin n) → Prop) [DecidablePred ok] (ex : ℕ)
    {totB : (J → ℤ) → BC (J → ℤ)} (pv : Vec n) {V : ℕ} (h0 : opX (c.cmag + L.length + nrmJ Gm + ex) ≤ V)
    (h1 : ∀ π : J → Fin n, Fintype.card J = C.card → (∀ i, π i ∈ C) → (totB (fun i => pv (π i))).mx ≤ V) :
    (tryModelB c C nb Gm mnb idx unidx L d₀ ok ex totB pv).mx ≤ V := by
  unfold tryModelB
  simp only [BC.mx_bind, mx_btick]
  refine max_le h0 ?_
  split_ifs with h
  · simp only [BC.mx_bind, BC.mx_pure]
    exact max_le (h1 _ h.1.1 fun i => (h.1.2 i).2.1) (Nat.zero_le _)
  · simp

/-- **The a-priori bounds of the model totals** at pairings `|q_i| ≤ K²` (`|J| ≤ n + 3`, `m ≤ n + 3`). -/
lemma totX_le {Λ K : ℤ} (hΛ : 2 ≤ Λ) (hK0 : 0 ≤ K) (hKl : K ≤ Λ ^ 183) (hnL : (n : ℤ) ≤ Λ) {J : Type}
    [Fintype J] (q : J → ℤ) (hJ : Fintype.card J ≤ n + 3) (hq : ∀ i, |q i| ≤ K ^ 2) {m : ℕ} (hm : m ≤ n + 3) :
    (totAX m q : ℤ) ≤ Λ ^ 6100 ∧ (totDX m q : ℤ) ≤ Λ ^ 6100 ∧ (totAtX m q : ℤ) ≤ Λ ^ 6100 ∧
      (totDtX m q : ℤ) ≤ Λ ^ 6100 ∧ (largeQX m q : ℤ) ≤ Λ ^ 6100 := by
  have hP := nrmO_le hq
  have hJ' : (Fintype.card J : ℤ) ≤ n + 3 := by exact_mod_cast hJ
  have hm' : (m : ℤ) ≤ n + 3 := by exact_mod_cast hm
  have hP0 : (0 : ℤ) ≤ nrmO q := by positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  have hn0 : (0 : ℤ) ≤ n := by positivity
  obtain ⟨Bq, hBq⟩ : ∃ Bq : ℤ, Bq = 8 * ((m : ℤ) + 3) ^ 2 * ((nrmO q : ℤ) + 1) := ⟨_, rfl⟩
  have hB1 : 1 ≤ Bq := by
    rw [hBq]; have : (1 : ℤ) ≤ ((m : ℤ) + 3) ^ 2 * ((nrmO q : ℤ) + 1) :=
      one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    linarith
  have hKK : K ^ 2 ≤ Λ ^ 366 := by
    calc K ^ 2 ≤ (Λ ^ 183) ^ 2 := by gcongr
      _ = Λ ^ 366 := by ring
  have hL1 : (1 : ℤ) ≤ Λ ^ 366 := one_le_pow₀ (by linarith)
  have hm3 : (m : ℤ) + 3 ≤ Λ ^ 3 := by
    have h4 : (4 : ℤ) ≤ Λ ^ 2 := by nlinarith
    have : (4 : ℤ) * Λ ≤ Λ ^ 3 := by
      calc (4 : ℤ) * Λ ≤ Λ ^ 2 * Λ := mul_le_mul_of_nonneg_right h4 (by linarith)
        _ = Λ ^ 3 := by ring
    linarith
  have hPq : (nrmO q : ℤ) + 1 ≤ Λ ^ 370 := by
    have h1 : (nrmO q : ℤ) ≤ ((n : ℤ) + 3) * K ^ 2 :=
      le_trans hP (mul_le_mul_of_nonneg_right hJ' (by positivity))
    have h2 : ((n : ℤ) + 3) * K ^ 2 ≤ (4 * Λ) * Λ ^ 366 := mul_le_mul (by linarith) hKK (by positivity) (by positivity)
    have h8' : (8 : ℤ) ≤ Λ ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΛ 3)
    have hX : (1 : ℤ) ≤ Λ * Λ ^ 366 := by nlinarith
    have h3 : (4 * Λ) * Λ ^ 366 + 1 ≤ Λ ^ 3 * (Λ * Λ ^ 366) := by
      have : (8 : ℤ) * (Λ * Λ ^ 366) ≤ Λ ^ 3 * (Λ * Λ ^ 366) := mul_le_mul_of_nonneg_right h8' (by linarith)
      nlinarith
    have e : Λ ^ 3 * (Λ * Λ ^ 366) = Λ ^ 370 := by ring
    linarith
  have h8 : (8 : ℤ) ≤ Λ ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΛ 3)
  have hBqL : Bq ≤ Λ ^ 379 := by
    have h1 : ((m : ℤ) + 3) ^ 2 ≤ (Λ ^ 3) ^ 2 := by gcongr
    have : Bq ≤ Λ ^ 3 * (Λ ^ 3) ^ 2 * Λ ^ 370 := by
      rw [hBq]; exact mul_le_mul (mul_le_mul h8 h1 (by positivity) (by positivity)) hPq (by positivity)
        (by positivity)
    have e : Λ ^ 3 * (Λ ^ 3) ^ 2 * Λ ^ 370 = Λ ^ 379 := by ring
    linarith
  have hB16 : 2 * Bq ^ 16 ≤ Λ ^ 6100 := by
    have : Bq ^ 16 ≤ (Λ ^ 379) ^ 16 := by gcongr
    have e : (Λ ^ 379) ^ 16 = Λ ^ 6064 := by ring
    have h2 : 2 * Λ ^ 6064 ≤ Λ * Λ ^ 6064 := by gcongr
    have h3 : Λ * Λ ^ 6064 ≤ Λ ^ 6100 := by
      rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hpow : ∀ x : ℤ, 0 ≤ x → x ≤ Bq → ∀ e : ℕ, e ≤ 16 → 2 * x ^ e ≤ Λ ^ 6100 := fun x hx0 hx e he => by
    have : x ^ e ≤ Bq ^ 16 := le_trans (pow_le_pow_left₀ hx0 hx e) (pow_le_pow_right₀ hB1 he)
    linarith
  have hA : 4 * ((m : ℤ) + 1) ^ 2 * ((nrmO q : ℤ) + 1) ≤ Bq := by rw [hBq]; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [totAX_cast]; exact hpow _ (by positivity) hA 4 (by norm_num)
  · rw [totDX_cast]; exact hpow _ (by positivity) (by rw [hBq]) 4 (by norm_num)
  · rw [totAtX_cast]; exact hpow _ (by positivity) hA 16 le_rfl
  · rw [totDtX_cast]; exact hpow _ (by positivity) (by rw [hBq]) 12 (by norm_num)
  · have : ((largeQX m q : ℕ) : ℤ) = 2 * (8 * ((m : ℤ) + 3) ^ 2 * ((nrmO q : ℤ) + 1)) ^ 4 := by
      unfold largeQX; push_cast; ring
    rw [this]; exact hpow _ (by positivity) (by rw [hBq]) 4 (by norm_num)

end QuiverMutation.SimpleDesc.EvictSort5

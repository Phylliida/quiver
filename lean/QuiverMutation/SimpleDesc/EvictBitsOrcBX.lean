import QuiverMutation.SimpleDesc.EvictBitsOrcBTot

/-!
# LEVICT bit costs: the a-priori operand bounds `totAX`, `totDX`, `largeQX` bound what they cover

In the instrumented oracle (`EvictBitsOrcB.lean`) three ticks carry an a-priori operand bound computed from the model
pairings `p` (`P = nrmO p = Σ |p_j|`) instead of the actual values:
* `totAB m p` (`A_m`): `btick (m + 1) (totAX m p)` (running sums `λ = suffix p`) and `btick (3m + 3) (totAX m p)`
  (`λ − λ'` for the sorted `λ'`, its prefix sums `ω_j · (λ − λ')`, their floors);
* `totDB k p` (`D_{k+2}`): `btick (k + 4) (totDX k p)` (running differences: `p_k ± p_{k+1}`, their halves, the
  suffix sums), `btick (k + 2) (totDX k p)` in the merge-sort branch (`−|λ_t|`), `btick (5k + 10) (totDX k p)` (the
  parity count, the sign of the last sorted entry, `λ − μ`, its weighted prefix sums, the floors);
* `largeCXB` (`Ã`, `D̃` identification): `btick (6m + 6) (largeQX m q + largeLX …)` (the coordinates, their squares
  and the partial sums of `Σ λ²`; `largeLX` holds the actual `256 m L²`).

Here every value read or produced by those operations is shown to have size `hq v ≤ X` (`hq = |num| + den`, for
integers `|z| + 1`); partial sums are covered for **every** subset `S` of the indices, so the bound does not
depend on the order in which the sums are formed. Headlines: **`totA_bits`**, **`totD_bits`**, **`largeQ_bitsAt`**,
**`largeQ_bitsDt`** (at the exact arguments of the `largeCXB` sites; general forms `largeQ_at_gen`,
`largeQ_dt_gen`). All values satisfy `hq v ≤ B` or `≤ 2B³` with `B = 4(m+1)²(P+1)`, resp. `8(k+3)²(P+1)`,
`8(m+3)²(P+1)`, so the a-priori bounds `2B⁴` hold with room to spare (no bound had to be enlarged).
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

/-! ### Helpers -/

lemma hq_le_X {x : ℚ} {D M : ℤ} {X : ℕ} (h : DenB x D M) (hX : D + M ≤ (X : ℤ)) : hq x ≤ X := by
  have := hq_le_of_denB h
  exact_mod_cast this.trans hX

lemma denB_sq {x : ℚ} {D M : ℤ} (h : DenB x D M) : DenB (x ^ 2) (D * D) (M * M) := by
  rw [sq]; exact h.mul h

lemma card_le_fin {r : ℕ} (S : Finset (Fin r)) : (S.card : ℤ) ≤ r := by
  have := card_le_univ S
  rw [Fintype.card_fin] at this
  exact_mod_cast this

lemma arith_le_pow4 {B V : ℤ} (hB : 1 ≤ B) (hV : V ≤ B) : V ≤ 2 * B ^ 4 := by
  have : B ≤ B ^ 4 := le_self_pow₀ hB (by norm_num)
  have : 0 ≤ B ^ 4 := by positivity
  linarith

lemma arith_sq4 {B D M c : ℤ} (hB : 1 ≤ B) (hD0 : 0 ≤ D) (hD : D ≤ B) (hM0 : 0 ≤ M) (hM : M ≤ B)
    (hc : c ≤ B) : D * D + c * (M * M) ≤ 2 * B ^ 4 := by
  have h1 : D * D ≤ B * B := mul_le_mul hD hD hD0 (by linarith)
  have h2 : M * M ≤ B * B := mul_le_mul hM hM hM0 (by linarith)
  have h3 : c * (M * M) ≤ B * (B * B) := mul_le_mul hc h2 (by positivity) (by linarith)
  have e1 : B * B ≤ B ^ 4 := by
    calc B * B = B ^ 2 := by ring
      _ ≤ B ^ 4 := pow_le_pow_right₀ hB (by norm_num)
  have e2 : B * (B * B) ≤ B ^ 4 := by
    calc B * (B * B) = B ^ 3 := by ring
      _ ≤ B ^ 4 := pow_le_pow_right₀ hB (by norm_num)
  linarith

lemma arith_totA {m P : ℤ} (hm : 0 ≤ m) (hP : 0 ≤ P) :
    1 + (((m + 1) * (2 * (m * P)) + 1) + P + 1) ≤ 4 * (m + 1) ^ 2 * (P + 1) := by
  have h1 : 0 ≤ m * P := mul_nonneg hm hP
  have h2 : (m + 1) * (2 * (m * P)) ≤ 2 * (m + 1) ^ 2 * P := by nlinarith
  have h3 : P ≤ (m + 1) ^ 2 * P := by nlinarith
  have h4 : 1 ≤ (m + 1) ^ 2 := by nlinarith
  nlinarith

lemma arith_totD {k P : ℤ} (hk : 0 ≤ k) (hP : 0 ≤ P) :
    4 + (8 * (k + 2) ^ 2 * P + 2 * P + 1) ≤ 8 * (k + 3) ^ 2 * (P + 1) := by
  have h1 : (k + 2) ^ 2 ≤ (k + 3) ^ 2 := by nlinarith
  have h2 : 8 * (k + 2) ^ 2 * P + 2 * P ≤ 8 * (k + 3) ^ 2 * P := by nlinarith
  have h4 : 9 ≤ (k + 3) ^ 2 := by nlinarith
  nlinarith

lemma arith_lq {n r P : ℤ} (hn : 0 ≤ n) (hnr : n + 1 ≤ r) (hP : 0 ≤ P) :
    (n + 1) + 2 * ((n + 1) * (n * P)) + P + 1 ≤ 8 * r ^ 2 * (P + 1) := by
  have h1 : n * P ≤ r * P := mul_le_mul_of_nonneg_right (by linarith) hP
  have h2 : (n + 1) * (n * P) ≤ r * (r * P) := mul_le_mul hnr h1 (by positivity) (by linarith)
  have h3 : 1 ≤ r := by linarith
  have h4 : r ≤ r ^ 2 := by nlinarith
  have h5 : P ≤ r ^ 2 * P := by nlinarith
  have h6 : 1 ≤ r ^ 2 := by nlinarith
  nlinarith

/-! ### `A_m` -/

/-- **Faithfulness of `totAX`**: every value read or produced in the two `totAX`-ticks of `totAB m p` (the pairings,
the running sums `λ` = entries of `suffix p`, the sorted list `μ`, the differences `λ_t − μ_t`, every partial sum
of `ω_j(t)·(λ_t − μ_t)` and of `λ_t − μ_t`, the totals and their floors) has size `hq ≤ totAX m p`. -/
theorem totA_bits (m : ℕ) (p : Fin m → ℤ) :
    let X := totAX m p
    let lam := suffix (List.ofFn fun j => (p j : ℚ))
    let μ := (sortSelB lam).val
    let d := listF lam (m + 1) - listF μ (m + 1)
    (∀ j, hq (p j : ℚ) ≤ X) ∧ (∀ y ∈ lam, hq y ≤ X) ∧ (∀ y ∈ μ, hq y ≤ X) ∧
    (∀ t, hq (listF lam (m + 1) t) ≤ X ∧ hq (listF μ (m + 1) t) ≤ X ∧ hq (d t) ≤ X) ∧
    (∀ (j : Fin m) (S : Finset (Fin (m + 1))), hq (∑ t ∈ S, ωA m j t * d t) ≤ X) ∧
    (∀ S : Finset (Fin (m + 1)), hq (∑ t ∈ S, d t) ≤ X) ∧
    ∀ j, hq (dot (ωA m j) d) ≤ X ∧ hq (⌊dot (ωA m j) d⌋ : ℚ) ≤ X := by
  intro X lam μ d
  have hXdef : X = totAX m p := rfl
  have hlamdef : lam = suffix (List.ofFn fun j => (p j : ℚ)) := rfl
  have hμdef : μ = (sortSelB lam).val := rfl
  have hddef : d = listF lam (m + 1) - listF μ (m + 1) := rfl
  clear_value X lam μ d
  have hp := abs_le_nrmO p
  obtain ⟨P, hPdef⟩ : ∃ P : ℤ, P = nrmO p := ⟨_, rfl⟩
  rw [← hPdef] at hp
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  obtain ⟨B, hBdef⟩ : ∃ B : ℤ, B = 4 * ((m : ℤ) + 1) ^ 2 * (P + 1) := ⟨_, rfl⟩
  have hX : ((X : ℕ) : ℤ) = 2 * B ^ 4 := by rw [hXdef, totAX_cast, hBdef, hPdef]
  have hB1 : 1 ≤ B := by rw [hBdef]; nlinarith
  obtain ⟨Mc, hMc⟩ : ∃ z : ℤ, z = ((m : ℤ) + 1) * (2 * (m * P)) + 1 + P + 1 := ⟨_, rfl⟩
  have hMcB : 1 + Mc ≤ B := by rw [hMc, hBdef]; exact arith_totA hm0 hP0
  have fin : ∀ {x : ℚ} {M : ℤ}, DenB x 1 M → M ≤ Mc → hq x ≤ X := fun h hM =>
    hq_le_X h (by rw [hX]; exact arith_le_pow4 hB1 (by linarith))
  have hmP : 0 ≤ (m : ℤ) * P := mul_nonneg hm0 hP0
  have hA1 : (m : ℤ) * P + m * P ≤ ((m : ℤ) + 1) * (2 * (m * P)) := by nlinarith
  -- coordinates, sorted coordinates, differences
  have hl : ∀ t, DenB (lamOf (ωA m) p t) 1 (m * P) := fun t => by
    have := lamOf_denB (ωA_den m) one_pos hp t
    simpa using this
  have hlamE : lam = List.ofFn (lamOf (ωA m) p) := by rw [hlamdef, suffix_lamA]
  have hlam : ∀ y ∈ lam, DenB y 1 (m * P) := by
    rw [hlamE]; intro y hy; obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hy; exact hl t
  have hμv : μ = (sortSelC lam).val := by rw [hμdef]; exact congrArg Costed.val (toC_sortSelB lam)
  have hμE : μ = List.ofFn (lamOf (ωA m) p ∘ Tuple.sort (lamOf (ωA m) p)) := by
    rw [hμv, hlamE, sortSelC_ofFn]
  have hμ : ∀ y ∈ μ, DenB y 1 (m * P) := by rw [hμE]; exact ofFn_comp_denB hl _
  have hL : ∀ t, DenB (listF lam (m + 1) t) 1 (m * P) := fun t => listF_denB hlam one_pos hmP (m + 1) t
  have hM : ∀ t, DenB (listF μ (m + 1) t) 1 (m * P) := fun t => listF_denB hμ one_pos hmP (m + 1) t
  have hd : ∀ t, DenB (d t) 1 (m * P + m * P) := fun t => by
    rw [hddef]; exact (hL t).sub (hM t)
  have hwd : ∀ j t, DenB (ωA m j t * d t) 1 (m * P + m * P) := fun j t => by
    have := (ωA_den m j t).mul (hd t); simpa using this
  have hcard : ∀ S : Finset (Fin (m + 1)), (S.card : ℤ) * (m * P + m * P) ≤ ((m : ℤ) + 1) * (2 * (m * P)) :=
    fun S => by
      have hc : (S.card : ℤ) ≤ (m : ℤ) + 1 := by have := card_le_fin S; push_cast at this; exact this
      calc (S.card : ℤ) * (m * P + m * P) ≤ ((m : ℤ) + 1) * (m * P + m * P) :=
            mul_le_mul_of_nonneg_right hc (by linarith)
        _ = ((m : ℤ) + 1) * (2 * (m * P)) := by ring
  have hS : ∀ j (S : Finset (Fin (m + 1))),
      DenB (∑ t ∈ S, ωA m j t * d t) 1 (((m : ℤ) + 1) * (2 * (m * P))) := fun j S =>
    (DenB.sum_const S (fun t _ => hwd j t) one_pos).mono (hcard S)
  have hS' : ∀ S : Finset (Fin (m + 1)), DenB (∑ t ∈ S, d t) 1 (((m : ℤ) + 1) * (2 * (m * P))) := fun S =>
    (DenB.sum_const S (fun t _ => hd t) one_pos).mono (hcard S)
  have hdot : ∀ j, dot (ωA m j) d = ∑ t ∈ univ, ωA m j t * d t := fun j => rfl
  refine ⟨fun j => fin (DenB.int (p j) (hp j)) (by rw [hMc]; linarith),
    fun y hy => fin (hlam y hy) (by rw [hMc]; linarith), fun y hy => fin (hμ y hy) (by rw [hMc]; linarith),
    fun t => ⟨fin (hL t) (by rw [hMc]; linarith), fin (hM t) (by rw [hMc]; linarith),
      fin (hd t) (by rw [hMc]; linarith)⟩,
    fun j S => fin (hS j S) (by rw [hMc]; linarith), fun S => fin (hS' S) (by rw [hMc]; linarith),
    fun j => ⟨?_, ?_⟩⟩
  · rw [hdot]; exact fin (hS j univ) (by rw [hMc]; linarith)
  · rw [hdot]; exact fin (hS j univ).floor (by rw [hMc]; linarith)

/-! ### `D_{k+2}` -/

/-- The intermediate values of the running differences (`lamD_list`) and the `D_{k+2}` coordinates. -/
lemma lamD_denB (k : ℕ) {p : Fin (k + 2) → ℤ} {P : ℤ} (hp : ∀ j, |p j| ≤ P) :
    DenB ((p ⟨k, by omega⟩ : ℚ) + p (Fin.last (k + 1))) 1 (P + P) ∧
    DenB (((p ⟨k, by omega⟩ : ℚ) + p (Fin.last (k + 1))) / 2) 2 (P + P) ∧
    DenB ((p (Fin.last (k + 1)) : ℚ) - p ⟨k, by omega⟩) 1 (P + P) ∧
    DenB (((p (Fin.last (k + 1)) : ℚ) - p ⟨k, by omega⟩) / 2) 2 (P + P) ∧
    (∀ t, DenB (lamOf (ωD k) p t) 2 (((k : ℤ) + 2) * (P * 2))) ∧
    ∀ y ∈ lamD_list k p, DenB y 2 (((k : ℤ) + 2) * (P * 2)) := by
  have h1 : DenB (p ⟨k, by omega⟩ : ℚ) 1 P := DenB.int _ (hp _)
  have h2 : DenB (p (Fin.last (k + 1)) : ℚ) 1 P := DenB.int _ (hp _)
  have hl : ∀ t, DenB (lamOf (ωD k) p t) 2 (((k : ℤ) + 2) * (P * 2)) := fun t => by
    have := lamOf_denB (ωD_den k) two_pos hp t
    simp only [Fintype.card_fin] at this; push_cast at this; exact this
  have ha := h1.add h2
  have hs := h2.sub h1
  refine ⟨ha, ?_, hs, ?_, hl, ?_⟩
  · have := ha.div_int (L := 2) (by norm_num); simpa using this
  · have := hs.div_int (L := 2) (by norm_num); simpa using this
  · rw [lamD_list_eq]; intro y hy; obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hy; exact hl t

/-- The sorted list of the `D` total: entries `−|λ_t|`. -/
lemma dSortB_denB (k : ℕ) (p : Fin (k + 2) → ℤ) {D M : ℤ} (hl : ∀ t, DenB (lamOf (ωD k) p t) D M) :
    ∀ y ∈ (dSortB k p (lamD_list k p)).val, DenB y D M := by
  rw [lamD_list_eq]
  unfold dSortB
  by_cases h : desc (List.ofFn (lamOf (ωD k) p)) ≤ 4
  · rw [if_pos h, show (stepDB (List.ofFn (lamOf (ωD k) p))).val = (stepDC (List.ofFn (lamOf (ωD k) p))).val from
      congrArg Costed.val (toC_stepDB _), stepDC_val]
    intro y hy; obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hy; exact (hl _).abs.neg
  · rw [if_neg h]
    simp only [BC.val_bind]
    rw [show (msortB (List.map negAbs (List.ofFn (lamOf (ωD k) p)))).val =
      (msortC (List.map negAbs (List.ofFn (lamOf (ωD k) p)))).val from congrArg Costed.val (toC_msortB' _),
      List.map_ofFn, msortC_ofFn]
    intro y hy; obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hy; exact DenB.negAbs' (hl _)

/-- **Faithfulness of `totDX`**: every value read or produced in the three `totDX`-ticks of `totDB k p` (the
pairings, `p_k ± p_{k+1}` and their halves, the coordinates `λ` = entries of `lamD_list`, `−|λ_t|`, the sorted list
`s`, the parity count, `±s_t`, `μ_t`, `λ_t − μ_t`, every partial sum of `ω_j(t)·(λ_t − μ_t)`, every signed partial sum
`Σ_S (λ_t − μ_t) − Σ_{S'} (λ_t − μ_t)` and its half (the spin-node totals), the totals and their floors) has size `hq ≤ totDX k p`. -/
theorem totD_bits (k : ℕ) (p : Fin (k + 2) → ℤ) :
    let X := totDX k p
    let pk : ℚ := p ⟨k, by omega⟩
    let pl : ℚ := p (Fin.last (k + 1))
    let lam := lamD_list k p
    let s := (dSortB k p lam).val
    let l := listF lam (k + 2)
    let sF := listF s (k + 2)
    let μ := if Even (univ.filter fun t => 0 < l t).card then sF
      else Function.update sF (Fin.last (k + 1)) (-(sF (Fin.last (k + 1))))
    let d := l - μ
    (∀ j, hq (p j : ℚ) ≤ X) ∧ hq (pk + pl) ≤ X ∧ hq ((pk + pl) / 2) ≤ X ∧ hq (pl - pk) ≤ X ∧
    hq ((pl - pk) / 2) ≤ X ∧ (∀ y ∈ lam, hq y ≤ X ∧ hq (negAbs y) ≤ X) ∧ (∀ y ∈ s, hq y ≤ X) ∧
    (univ.filter fun t => 0 < l t).card ≤ X ∧
    (∀ t, hq (l t) ≤ X ∧ hq (sF t) ≤ X ∧ hq (-sF t) ≤ X ∧ hq (μ t) ≤ X ∧ hq (d t) ≤ X) ∧
    (∀ (j : Fin (k + 2)) (S : Finset (Fin (k + 2))), hq (∑ t ∈ S, ωD k j t * d t) ≤ X) ∧
    (∀ S : Finset (Fin (k + 2)), hq (∑ t ∈ S, d t) ≤ X ∧ hq ((∑ t ∈ S, d t) / 2) ≤ X) ∧
    (∀ S S' : Finset (Fin (k + 2)), hq ((∑ t ∈ S, d t) - ∑ t ∈ S', d t) ≤ X ∧
      hq (((∑ t ∈ S, d t) - ∑ t ∈ S', d t) / 2) ≤ X) ∧
    ∀ j, hq (dot (ωD k j) d) ≤ X ∧ hq (⌊dot (ωD k j) d⌋ : ℚ) ≤ X := by
  intro X pk pl lam s l sF μ d
  have hXdef : X = totDX k p := rfl
  have hpkdef : pk = (p ⟨k, by omega⟩ : ℚ) := rfl
  have hpldef : pl = (p (Fin.last (k + 1)) : ℚ) := rfl
  have hlamdef : lam = lamD_list k p := rfl
  have hsdef : s = (dSortB k p lam).val := rfl
  have hldef : l = listF lam (k + 2) := rfl
  have hsFdef : sF = listF s (k + 2) := rfl
  have hμdef : μ = if Even (univ.filter fun t => 0 < l t).card then sF
      else Function.update sF (Fin.last (k + 1)) (-(sF (Fin.last (k + 1)))) := rfl
  have hddef : d = l - μ := rfl
  clear_value X pk pl lam s l sF μ d
  subst hpkdef hpldef
  have hp := abs_le_nrmO p
  obtain ⟨P, hPdef⟩ : ∃ P : ℤ, P = nrmO p := ⟨_, rfl⟩
  rw [← hPdef] at hp
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  have hk0 : (0 : ℤ) ≤ k := by positivity
  obtain ⟨B, hBdef⟩ : ∃ B : ℤ, B = 8 * ((k : ℤ) + 3) ^ 2 * (P + 1) := ⟨_, rfl⟩
  have hX : ((X : ℕ) : ℤ) = 2 * B ^ 4 := by rw [hXdef, totDX_cast, hBdef, hPdef]
  have hB1 : 1 ≤ B := by rw [hBdef]; nlinarith
  have hkB : (k : ℤ) + 2 ≤ B := by rw [hBdef]; nlinarith
  obtain ⟨Ml, hMl⟩ : ∃ z : ℤ, z = ((k : ℤ) + 2) * (P * 2) := ⟨_, rfl⟩
  have hMl0 : 0 ≤ Ml := by rw [hMl]; positivity
  obtain ⟨T, hT⟩ : ∃ z : ℤ, z = ((k : ℤ) + 2) * (2 * (Ml + Ml)) := ⟨_, rfl⟩
  have hTe : T = 8 * ((k : ℤ) + 2) ^ 2 * P := by rw [hT, hMl]; ring
  obtain ⟨Mc, hMc⟩ : ∃ z : ℤ, z = T + 2 * P + 1 := ⟨_, rfl⟩
  have hMcB : 4 + Mc ≤ B := by rw [hMc, hTe, hBdef]; exact arith_totD hk0 hP0
  have fin : ∀ {x : ℚ} {D M : ℤ}, DenB x D M → D ≤ 4 → M ≤ Mc → hq x ≤ X := fun h hD hM =>
    hq_le_X h (by rw [hX]; exact arith_le_pow4 hB1 (by linarith))
  have hK1 : Ml + Ml ≤ T := by rw [hT]; nlinarith
  have hK2 : 2 * (Ml + Ml) ≤ T := by rw [hT]; nlinarith
  have hK3 : ((k : ℤ) + 2) * (Ml + Ml) ≤ T := by rw [hT]; nlinarith
  have hT0 : 0 ≤ T := by linarith
  have hMcT : T + 1 ≤ Mc := by rw [hMc]; linarith
  have hMcP : P + P ≤ Mc := by rw [hMc]; linarith
  -- coordinates, the sort, μ, differences
  obtain ⟨h1, h2, h3, h4, hl0, hlam0⟩ := lamD_denB k hp
  rw [← hMl] at hl0 hlam0
  have hlam : ∀ y ∈ lam, DenB y 2 Ml := by rw [hlamdef]; exact hlam0
  have hl : ∀ t, DenB (l t) 2 Ml := fun t => by rw [hldef]; exact listF_denB hlam two_pos hMl0 (k + 2) t
  have hs : ∀ y ∈ s, DenB y 2 Ml := by rw [hsdef, hlamdef]; exact dSortB_denB k p hl0
  have hsF : ∀ t, DenB (sF t) 2 Ml := fun t => by rw [hsFdef]; exact listF_denB hs two_pos hMl0 (k + 2) t
  have hμ : ∀ t, DenB (μ t) 2 Ml := fun t => by
    rw [hμdef]
    by_cases he : Even (univ.filter fun t => 0 < l t).card
    · rw [if_pos he]; exact hsF t
    · rw [if_neg he, Function.update_apply]
      split_ifs
      · exact (hsF _).neg
      · exact hsF t
  have hd : ∀ t, DenB (d t) 2 (Ml + Ml) := fun t => by rw [hddef]; exact (hl t).sub (hμ t)
  have hwd : ∀ j t, DenB (ωD k j t * d t) (2 * 2) (2 * (Ml + Ml)) := fun j t => (ωD_den k j t).mul (hd t)
  have hcS : ∀ S : Finset (Fin (k + 2)), (S.card : ℤ) ≤ (k : ℤ) + 2 := fun S => by
    have := card_le_fin S; push_cast at this; exact this
  have hS : ∀ j (S : Finset (Fin (k + 2))), DenB (∑ t ∈ S, ωD k j t * d t) (2 * 2) T := fun j S => by
    refine (DenB.sum_const S (fun t _ => hwd j t) (by norm_num)).mono ?_
    rw [hT]; exact mul_le_mul_of_nonneg_right (hcS S) (by linarith)
  have hS' : ∀ S : Finset (Fin (k + 2)), DenB (∑ t ∈ S, d t) 2 (((k : ℤ) + 2) * (Ml + Ml)) := fun S => by
    refine (DenB.sum_const S (fun t _ => hd t) two_pos).mono ?_
    exact mul_le_mul_of_nonneg_right (hcS S) (by linarith)
  have hS2 : ∀ S : Finset (Fin (k + 2)), DenB ((∑ t ∈ S, d t) / 2) (2 * 2) (((k : ℤ) + 2) * (Ml + Ml)) :=
    fun S => by have := (hS' S).div_int (L := 2) (by norm_num); simpa using this
  have hS3 : ∀ S S' : Finset (Fin (k + 2)), DenB ((∑ t ∈ S, d t) - ∑ t ∈ S', d t) 2 T := fun S S' => by
    refine ((hS' S).sub (hS' S')).mono ?_
    rw [hT]; linarith
  have hS4 : ∀ S S' : Finset (Fin (k + 2)), DenB (((∑ t ∈ S, d t) - ∑ t ∈ S', d t) / 2) (2 * 2) T :=
    fun S S' => by have := (hS3 S S').div_int (L := 2) (by norm_num); simpa using this
  have hdot : ∀ j, dot (ωD k j) d = ∑ t ∈ univ, ωD k j t * d t := fun j => rfl
  have hcard : ((univ.filter fun t => 0 < l t).card : ℤ) ≤ (k : ℤ) + 2 := hcS _
  have hMlc : Ml ≤ Mc := by linarith
  refine ⟨fun j => fin (DenB.int (p j) (hp j)) (by norm_num) (by linarith), fin h1 (by norm_num) hMcP,
    fin h2 (by norm_num) hMcP, fin h3 (by norm_num) hMcP, fin h4 (by norm_num) hMcP,
    fun y hy => ⟨fin (hlam y hy) (by norm_num) hMlc, fin (DenB.negAbs' (hlam y hy)) (by norm_num) hMlc⟩,
    fun y hy => fin (hs y hy) (by norm_num) hMlc, ?_,
    fun t => ⟨fin (hl t) (by norm_num) hMlc, fin (hsF t) (by norm_num) hMlc, fin (hsF t).neg (by norm_num) hMlc,
      fin (hμ t) (by norm_num) hMlc, fin (hd t) (by norm_num) (by linarith)⟩,
    fun j S => fin (hS j S) (by norm_num) (by linarith),
    fun S => ⟨fin (hS' S) (by norm_num) (by linarith), fin (hS2 S) (by norm_num) (by linarith)⟩,
    fun S S' => ⟨fin (hS3 S S') (by norm_num) (by linarith), fin (hS4 S S') (by norm_num) (by linarith)⟩,
    fun j => ⟨?_, ?_⟩⟩
  · have h5 : ((k : ℤ) + 2) ≤ (X : ℤ) := by rw [hX]; exact arith_le_pow4 hB1 hkB
    exact_mod_cast hcard.trans h5
  · rw [hdot]; exact fin (hS j univ) (by norm_num) (by linarith)
  · rw [hdot]; exact fin (hS j univ).floor (by norm_num) (by linarith)

/-! ### `Σ λ²` in `largeC` -/

lemma arith_dtq {k r P : ℤ} (hk : 0 ≤ k) (hkr : k + 2 ≤ r) (hP : 0 ≤ P) :
    2 + (k + 2) * (P * 2) + P + P + 1 ≤ 8 * r ^ 2 * (P + 1) := by
  have h1 : (k + 2) * (P * 2) ≤ r * (P * 2) := mul_le_mul_of_nonneg_right hkr (by positivity)
  have h0 : 2 ≤ r := by linarith
  have h2 : r ≤ r ^ 2 := by nlinarith
  have h3 : r * P ≤ r ^ 2 * P := by nlinarith
  have h4 : 1 ≤ r ^ 2 := by nlinarith
  have h5 : P ≤ r ^ 2 * P := by nlinarith
  nlinarith

/-- **Faithfulness of `largeQX`, `Ã` branch** (general form, `n ≤ m`): the pairings, the uncentred coordinates
`λ⁰ = lamOf (ωA n) q` (running sums), every partial sum of `λ⁰`, the mean `Σλ⁰/(n+1)`, the centred coordinates
`λ = lamAt n q`, their squares and every partial sum of `Σ λ_t²` have size `hq ≤ largeQX m q`. -/
theorem largeQ_at_gen (m n : ℕ) (hnm : n ≤ m) (q : Option (Fin n) → ℤ) :
    let X := largeQX m q
    let l0 := lamOf (ωA n) (fun j => q (some j))
    let l := lamAt n q
    (∀ j, hq (q j : ℚ) ≤ X) ∧ (∀ t, hq (l0 t) ≤ X) ∧
    (∀ S : Finset (Fin (n + 1)), hq (∑ u ∈ S, l0 u) ≤ X) ∧
    hq ((∑ u, l0 u) / ((n : ℚ) + 1)) ≤ X ∧
    (∀ t, hq (l t) ≤ X ∧ hq (l t ^ 2) ≤ X) ∧
    ∀ S : Finset (Fin (n + 1)), hq (∑ t ∈ S, l t ^ 2) ≤ X := by
  intro X l0 l
  have hXdef : X = largeQX m q := rfl
  have hl0def : l0 = lamOf (ωA n) (fun j => q (some j)) := rfl
  have hldef : l = lamAt n q := rfl
  clear_value X l0 l
  have hp := abs_le_nrmO q
  obtain ⟨P, hPdef⟩ : ∃ P : ℤ, P = nrmO q := ⟨_, rfl⟩
  rw [← hPdef] at hp
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hnr : (n : ℤ) + 1 ≤ (m : ℤ) + 3 := by
    have : (n : ℤ) ≤ m := by exact_mod_cast hnm
    linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℤ, B = 8 * ((m : ℤ) + 3) ^ 2 * (P + 1) := ⟨_, rfl⟩
  have hX : ((X : ℕ) : ℤ) = 2 * B ^ 4 := by
    rw [hXdef, hBdef, hPdef]; unfold largeQX; push_cast; ring
  have hB1 : 1 ≤ B := by rw [hBdef]; nlinarith
  have hcap : (n : ℤ) + 1 + 2 * (((n : ℤ) + 1) * (n * P)) + P + 1 ≤ B := by
    rw [hBdef]; exact arith_lq hn0 hnr hP0
  have fin : ∀ {x : ℚ} {D M : ℤ}, DenB x D M → D + M ≤ B → hq x ≤ X := fun h hDM =>
    hq_le_X h (by rw [hX]; exact arith_le_pow4 hB1 hDM)
  have hnP : 0 ≤ (n : ℤ) * P := mul_nonneg hn0 hP0
  have hA : 0 ≤ ((n : ℤ) + 1) * (n * P) := by positivity
  have hA2 : (n : ℤ) * P ≤ ((n : ℤ) + 1) * (n * P) := by nlinarith
  have hl0 : ∀ t, DenB (l0 t) 1 (n * P) := fun t => by
    have := lamOf_denB (ωA_den n) one_pos (p := fun j => q (some j)) (fun j => hp _) t
    rw [hl0def]; simpa using this
  have hcS : ∀ S : Finset (Fin (n + 1)), (S.card : ℤ) ≤ (n : ℤ) + 1 := fun S => by
    have := card_le_fin S; push_cast at this; exact this
  have hS0 : ∀ S : Finset (Fin (n + 1)), DenB (∑ u ∈ S, l0 u) 1 (((n : ℤ) + 1) * (n * P)) := fun S =>
    (DenB.sum_const S (fun u _ => hl0 u) one_pos).mono (mul_le_mul_of_nonneg_right (hcS S) hnP)
  have hquot : DenB ((∑ u, l0 u) / ((n : ℚ) + 1)) ((n : ℤ) + 1) (((n : ℤ) + 1) * (n * P)) := by
    have h := (hS0 univ).div_int (L := (n : ℤ) + 1) (by positivity)
    rw [abs_of_pos (by positivity : (0 : ℤ) < (n : ℤ) + 1), one_mul] at h
    have e : (((n : ℤ) + 1 : ℤ) : ℚ) = (n : ℚ) + 1 := by push_cast; ring
    rw [e] at h; exact h
  have hl : ∀ t, DenB (l t) ((n : ℤ) + 1) (2 * ((n : ℤ) + 1) * (n * P)) := fun t => by
    rw [hldef]; exact lamAt_denB n hp t
  have hMe : 2 * ((n : ℤ) + 1) * (n * P) = 2 * (((n : ℤ) + 1) * (n * P)) := by ring
  have hlB : ((n : ℤ) + 1) + 2 * ((n : ℤ) + 1) * (n * P) ≤ B := by rw [hMe]; linarith
  have hD0 : (0 : ℤ) ≤ (n : ℤ) + 1 := by positivity
  have hM0 : (0 : ℤ) ≤ 2 * ((n : ℤ) + 1) * (n * P) := by positivity
  have hDB : (n : ℤ) + 1 ≤ B := by linarith
  have hMB : 2 * ((n : ℤ) + 1) * (n * P) ≤ B := by linarith
  have hsq : ∀ t, DenB (l t ^ 2) (((n : ℤ) + 1) * ((n : ℤ) + 1))
      ((2 * ((n : ℤ) + 1) * (n * P)) * (2 * ((n : ℤ) + 1) * (n * P))) := fun t => denB_sq (hl t)
  refine ⟨fun j => fin (DenB.int (q j) (hp j)) (by linarith), fun t => fin (hl0 t) (by linarith),
    fun S => fin (hS0 S) (by linarith), fin hquot (by linarith), fun t => ⟨fin (hl t) hlB, ?_⟩, fun S => ?_⟩
  · refine hq_le_X (hsq t) ?_
    rw [hX]
    have := arith_sq4 (c := 1) hB1 hD0 hDB hM0 hMB hB1
    linarith
  · have h := DenB.sum_const S (fun t _ => hsq t) (by positivity)
    refine hq_le_X h ?_
    rw [hX]
    exact arith_sq4 hB1 hD0 hDB hM0 hMB (le_trans (hcS S) hDB)

/-- **Faithfulness of `largeQX`, `D̃` branch** (general form, `k ≤ m + 1`): the pairings, the intermediate values
of the running differences (`p_k ± p_{k+1}`, their halves, the entries of `lamD_list`), the coordinates
`λ = lamOf (ωD k) (q ∘ some)`, their squares and every partial sum of `Σ λ_t²` have size `hq ≤ largeQX m q`. -/
theorem largeQ_dt_gen (m k : ℕ) (hkm : k ≤ m + 1) (q : Option (Fin (k + 2)) → ℤ) :
    let X := largeQX m q
    let p : Fin (k + 2) → ℤ := fun j => q (some j)
    let l := lamOf (ωD k) p
    (∀ j, hq (q j : ℚ) ≤ X) ∧ hq ((p ⟨k, by omega⟩ : ℚ) + p (Fin.last (k + 1))) ≤ X ∧
    hq (((p ⟨k, by omega⟩ : ℚ) + p (Fin.last (k + 1))) / 2) ≤ X ∧
    hq ((p (Fin.last (k + 1)) : ℚ) - p ⟨k, by omega⟩) ≤ X ∧
    hq (((p (Fin.last (k + 1)) : ℚ) - p ⟨k, by omega⟩) / 2) ≤ X ∧
    (∀ y ∈ lamD_list k p, hq y ≤ X) ∧
    (∀ t, hq (l t) ≤ X ∧ hq (l t ^ 2) ≤ X) ∧
    ∀ S : Finset (Fin (k + 2)), hq (∑ t ∈ S, l t ^ 2) ≤ X := by
  intro X p l
  have hXdef : X = largeQX m q := rfl
  have hpdef : p = fun j => q (some j) := rfl
  have hldef : l = lamOf (ωD k) p := rfl
  clear_value X p l
  have hq' := abs_le_nrmO q
  obtain ⟨P, hPdef⟩ : ∃ P : ℤ, P = nrmO q := ⟨_, rfl⟩
  rw [← hPdef] at hq'
  have hp : ∀ j, |p j| ≤ P := fun j => by rw [hpdef]; exact hq' _
  have hP0 : 0 ≤ P := by rw [hPdef]; positivity
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hkr : (k : ℤ) + 2 ≤ (m : ℤ) + 3 := by
    have : (k : ℤ) ≤ m + 1 := by exact_mod_cast hkm
    linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℤ, B = 8 * ((m : ℤ) + 3) ^ 2 * (P + 1) := ⟨_, rfl⟩
  have hX : ((X : ℕ) : ℤ) = 2 * B ^ 4 := by
    rw [hXdef, hBdef, hPdef]; unfold largeQX; push_cast; ring
  have hB1 : 1 ≤ B := by rw [hBdef]; nlinarith
  obtain ⟨Ml, hMl⟩ : ∃ z : ℤ, z = ((k : ℤ) + 2) * (P * 2) := ⟨_, rfl⟩
  have hcap : 2 + Ml + P + P + 1 ≤ B := by rw [hBdef, hMl]; exact arith_dtq hk0 hkr hP0
  have hMl0 : 0 ≤ Ml := by rw [hMl]; positivity
  have fin : ∀ {x : ℚ} {D M : ℤ}, DenB x D M → D + M ≤ B → hq x ≤ X := fun h hDM =>
    hq_le_X h (by rw [hX]; exact arith_le_pow4 hB1 hDM)
  obtain ⟨h1, h2, h3, h4, hl0, hlam0⟩ := lamD_denB k hp
  rw [← hMl] at hl0 hlam0
  have hl : ∀ t, DenB (l t) 2 Ml := fun t => by rw [hldef]; exact hl0 t
  have hcS : ∀ S : Finset (Fin (k + 2)), (S.card : ℤ) ≤ (k : ℤ) + 2 := fun S => by
    have := card_le_fin S; push_cast at this; exact this
  have hsq : ∀ t, DenB (l t ^ 2) (2 * 2) (Ml * Ml) := fun t => denB_sq (hl t)
  have hDB : (2 : ℤ) ≤ B := by linarith
  have hMB : Ml ≤ B := by linarith
  have hkB : (k : ℤ) + 2 ≤ B := by
    have : (m : ℤ) + 3 ≤ B := by rw [hBdef]; nlinarith
    linarith
  refine ⟨fun j => fin (DenB.int (q j) (hq' j)) (by linarith), fin h1 (by linarith), fin h2 (by linarith),
    fin h3 (by linarith), fin h4 (by linarith), fun y hy => fin (hlam0 y hy) (by linarith),
    fun t => ⟨fin (hl t) (by linarith), ?_⟩, fun S => ?_⟩
  · refine hq_le_X (hsq t) ?_
    rw [hX]
    have := arith_sq4 (c := 1) hB1 (by norm_num) hDB hMl0 hMB hB1
    linarith
  · have h := DenB.sum_const S (fun t _ => hsq t) (by norm_num)
    refine hq_le_X h ?_
    rw [hX]
    exact arith_sq4 hB1 (by norm_num) hDB hMl0 hMB (le_trans (hcS S) hkB)

/-- **Faithfulness of `largeQX` at the `Ã` site of `largeCXB`** (`m = Cl.length`, `q = pv ∘ candAt …`): every
value read or produced by the `6m + 6` operations computing the coordinates `lamAt (m − 1) q`, their squares and
the partial sums of `Σ λ_t²` has size `hq ≤ largeQX m q`. -/
theorem largeQ_bitsAt (m : ℕ) (q : Option (Fin (m - 1)) → ℤ) :
    let X := largeQX m q
    let l0 := lamOf (ωA (m - 1)) (fun j => q (some j))
    let l := lamAt (m - 1) q
    (∀ j, hq (q j : ℚ) ≤ X) ∧ (∀ t, hq (l0 t) ≤ X) ∧
    (∀ S : Finset (Fin (m - 1 + 1)), hq (∑ u ∈ S, l0 u) ≤ X) ∧
    hq ((∑ u, l0 u) / (((m - 1 : ℕ) : ℚ) + 1)) ≤ X ∧
    (∀ t, hq (l t) ≤ X ∧ hq (l t ^ 2) ≤ X) ∧
    ∀ S : Finset (Fin (m - 1 + 1)), hq (∑ t ∈ S, l t ^ 2) ≤ X :=
  largeQ_at_gen m (m - 1) (Nat.sub_le m 1) q

/-- **Faithfulness of `largeQX` at the `D̃` site of `largeCXB`** (`m = Cl.length`, `k = m − 3`,
`q = pv ∘ candDt …`): every value read or produced by the `6m + 6` operations computing the coordinates
`lamOf (ωD k) (q ∘ some)` (running differences), their squares and the partial sums of `Σ λ_t²` has size
`hq ≤ largeQX m q`. -/
theorem largeQ_bitsDt (m : ℕ) (q : Option (Fin (m - 3 + 2)) → ℤ) :
    let X := largeQX m q
    let p : Fin (m - 3 + 2) → ℤ := fun j => q (some j)
    let l := lamOf (ωD (m - 3)) p
    (∀ j, hq (q j : ℚ) ≤ X) ∧ hq ((p ⟨m - 3, by omega⟩ : ℚ) + p (Fin.last (m - 3 + 1))) ≤ X ∧
    hq (((p ⟨m - 3, by omega⟩ : ℚ) + p (Fin.last (m - 3 + 1))) / 2) ≤ X ∧
    hq ((p (Fin.last (m - 3 + 1)) : ℚ) - p ⟨m - 3, by omega⟩) ≤ X ∧
    hq (((p (Fin.last (m - 3 + 1)) : ℚ) - p ⟨m - 3, by omega⟩) / 2) ≤ X ∧
    (∀ y ∈ lamD_list (m - 3) p, hq y ≤ X) ∧
    (∀ t, hq (l t) ≤ X ∧ hq (l t ^ 2) ≤ X) ∧
    ∀ S : Finset (Fin (m - 3 + 2)), hq (∑ t ∈ S, l t ^ 2) ≤ X :=
  largeQ_dt_gen m (m - 3) (by omega) q

end QuiverMutation.SimpleDesc.EvictSort5

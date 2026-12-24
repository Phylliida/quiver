import QuiverMutation.SimpleDesc.EvictSmallOracle

/-!
# LEVICT step 5: step counts of the refined oracle (generic part)

* `tryModelC_cost_cand`: a model attempt costs `12|L| + 12` plus the total of the actual candidate if it passes;
* `affModelsC2_cost` (`O(m log m)`), `affModelsC2_cost_small` (`O(m)` when the passing candidates pass the
  small-fold test);
* `sortBlockCX_cost_branch`: as `sortBlockC_cost_branch` (only the branch taken is charged);
* `sortBlockCX_cost_of`: `≤ sort5K2 · (m (⌊log₂ m⌋ + 1) + 1)` under `IdOK`;
* `sortBlockCX_cost_lin`: `≤ sort5K2 · (m + 1)` under `IdOK`, at most four positive pairings, and the small-fold
  bound for affine folds with `m ≥ 10`.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- `tryModelC` charging the total of the actual candidate only. -/
lemma tryModelC_cost_cand {J : Type} [Fintype J] [DecidableEq J] (c : Ctx n) (C : Finset (Fin n))
    (nb : Fin n → List (Fin n)) (Gm : Matrix J J ℤ) (mnb : J → List J) (idx : J → ℕ) (unidx : ℕ → Option J)
    (L : List (Fin n)) (d₀ : Fin n) (ok : (J → Fin n) → Prop) [DecidablePred ok]
    (totC : (J → ℤ) → Costed (J → ℤ)) (pv : Vec n) {T : ℕ}
    (hT : VChk c C nb Gm mnb (fun i => L.getD (idx i) d₀) (fun l => (L.idxOf? l).bind unidx) →
      ok (fun i => L.getD (idx i) d₀) → (totC fun i => pv (L.getD (idx i) d₀)).cost ≤ T) :
    (tryModelC c C nb Gm mnb idx unidx L d₀ ok totC pv).cost ≤ 12 * L.length + 12 + T := by
  unfold tryModelC
  simp only [cost_bind, cost_tick, val_tick]
  split_ifs with h
  · simp only [cost_bind, cost_pure]; have := hT h.1 h.2; omega
  · simp

section Models

variable (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Cl : List (Fin n)) (d₀ : Fin n)
  (b pv : Vec n)

lemma affModelsC2_cost : (affModelsC2 c C nb Cl d₀ b pv).cost ≤ 36 * Cl.length + 132 + 2 * TB2 Cl.length := by
  unfold affModelsC2
  simp only [cost_bind, cost_tick]
  have h1 := tryModelC_cost c C nb (gramZ (atZ (Cl.length - 1))) (mnbAt (Cl.length - 1)) idxO
    (unO (Cl.length - 1)) (walkAt Cl nb d₀) d₀ (fun π => 1 ≤ Cl.length - 1 ∧ ∀ i, b (π i) = dAt (Cl.length - 1) i)
    (totAtC2 (Cl.length - 1)) pv (fun p => totAtC2_le _ p)
  have h2 := tryModelC_cost c C nb (gramZ (dtZ (Cl.length - 3))) (mnbDt (Cl.length - 3)) idxO
    (unO (Cl.length - 3 + 2)) (walkDt Cl nb d₀) d₀
    (fun π => 1 ≤ Cl.length - 3 ∧ ∀ i, b (π i) = dDt (Cl.length - 3) i) (totDtC2 (Cl.length - 3)) pv
    (fun p => totDtC2_le _ p)
  have l1 := walkAt_length Cl nb d₀
  have l2 := walkDt_length Cl nb d₀
  split <;> simp only [cost_pure, cost_bind, cost_tick] <;> omega

/-- The `Ã` candidate of the walk. -/
abbrev candAt : Option (Fin (Cl.length - 1)) → Fin n := fun i => (walkAt Cl nb d₀).getD (idxO i) d₀

/-- The `D̃` candidate of the walk. -/
abbrev candDt : Option (Fin (Cl.length - 3 + 2)) → Fin n := fun i => (walkDt Cl nb d₀).getD (idxO i) d₀

/-- **Small affine models**: if every passing candidate passes the small-fold test, `O(m)`. -/
lemma affModelsC2_cost_small
    (hA : VChk c C nb (gramZ (atZ (Cl.length - 1))) (mnbAt (Cl.length - 1)) (candAt nb Cl d₀)
        (fun l => ((walkAt Cl nb d₀).idxOf? l).bind (unO (Cl.length - 1))) →
      (1 ≤ Cl.length - 1 ∧ ∀ i, b (candAt nb Cl d₀ i) = dAt (Cl.length - 1) i) →
      smallT (levAt (Cl.length - 1) fun i => pv (candAt nb Cl d₀ i))
        (lamAt (Cl.length - 1) fun i => pv (candAt nb Cl d₀ i)) (Cl.length - 1 + 1))
    (hD : VChk c C nb (gramZ (dtZ (Cl.length - 3))) (mnbDt (Cl.length - 3)) (candDt nb Cl d₀)
        (fun l => ((walkDt Cl nb d₀).idxOf? l).bind (unO (Cl.length - 3 + 2))) →
      (1 ≤ Cl.length - 3 ∧ ∀ i, b (candDt nb Cl d₀ i) = dDt (Cl.length - 3) i) →
      smallT (levDt (Cl.length - 3) fun i => pv (candDt nb Cl d₀ i))
        (lamOf (ωD (Cl.length - 3)) fun j => pv (candDt nb Cl d₀ (some j))) (Cl.length - 3 + 3)) :
    (affModelsC2 c C nb Cl d₀ b pv).cost ≤ 836 * Cl.length + 1732 := by
  unfold affModelsC2
  simp only [cost_bind, cost_tick]
  have h1 := tryModelC_cost_cand c C nb (gramZ (atZ (Cl.length - 1))) (mnbAt (Cl.length - 1)) idxO
    (unO (Cl.length - 1)) (walkAt Cl nb d₀) d₀ (fun π => 1 ≤ Cl.length - 1 ∧ ∀ i, b (π i) = dAt (Cl.length - 1) i)
    (totAtC2 (Cl.length - 1)) pv (T := 400 * (Cl.length + 2))
    (fun hv hok => totAtC2_small _ _ (hA hv hok))
  have h2 := tryModelC_cost_cand c C nb (gramZ (dtZ (Cl.length - 3))) (mnbDt (Cl.length - 3)) idxO
    (unO (Cl.length - 3 + 2)) (walkDt Cl nb d₀) d₀
    (fun π => 1 ≤ Cl.length - 3 ∧ ∀ i, b (π i) = dDt (Cl.length - 3) i) (totDtC2 (Cl.length - 3)) pv
    (T := 400 * (Cl.length + 2)) (fun hv hok => totDtC2_small _ _ (hD hv hok))
  have l1 := walkAt_length Cl nb d₀
  have l2 := walkDt_length Cl nb d₀
  split <;> simp only [cost_pure, cost_bind, cost_tick] <;> omega

end Models

/-! ### The branch-aware bound -/

/-- The affine fold branch condition of the oracle (on the list). -/
def AffBr (c : Ctx n) (C : Finset (Fin n)) (b : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
    (pv : Vec n) : Prop :=
  (Cl.all fun l => decide (gbL c nb b l = 0)) = true ∧ (Cl.all fun l => decide (pv l ≤ 0)) = false ∧
    0 < -((Cl.map fun l => Ctx.marks C b l * pv l).sum)

instance (c : Ctx n) (C : Finset (Fin n)) (b : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
    (pv : Vec n) : Decidable (AffBr c C b Cl nb pv) := by
  unfold AffBr; infer_instance

theorem sortBlockCX_cost_branch (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (d₀ : Fin n)
    (rest : List (Fin n)) (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ)
    (hdeg : ∀ l ∈ d₀ :: rest, (nb l).length ≤ 4) :
    (sortBlockCX c F C b W (d₀ :: rest) nb pv hY).cost ≤ 40 * (rest.length + 1) + 20 +
      (if ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = false then
        (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost +
          (if (pdModelsC c C nb (d₀ :: rest) d₀ pv).val = none then GP (rest.length + 1) else 0)
      else 0) +
      (if AffBr c C b (d₀ :: rest) nb pv then
        (affModelsC2 c C nb (d₀ :: rest) d₀ b pv).cost +
          (if (affModelsC c C nb (d₀ :: rest) d₀ b pv).val = none then GA (rest.length + 1) else 0)
      else 0) := by
  have hD := sum_nb_le hdeg
  simp only [List.length_cons] at hD
  have hcL := fun k W' pv' => corrL_cost (c := c) hdeg k W' pv'
  simp only [List.length_cons] at hcL
  have hmin4 : min F.pd (4 * (rest.length + 1) ^ 2 + 1) ≤ 4 * (rest.length + 1) ^ 2 + 1 := min_le_right _ _
  have hmin96 : min F.corr (96 * (rest.length + 1) ^ 2 + 1) ≤ 96 * (rest.length + 1) ^ 2 + 1 :=
    min_le_right _ _
  unfold sortBlockCX
  simp only [cost_bind, cost_tick, val_tick, List.length_cons]
  generalize hX : (if ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = false then
        (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost +
          (if (pdModelsC c C nb (d₀ :: rest) d₀ pv).val = none then GP (rest.length + 1) else 0)
      else 0) = X
  generalize hY' : (if AffBr c C b (d₀ :: rest) nb pv then
        (affModelsC2 c C nb (d₀ :: rest) d₀ b pv).cost +
          (if (affModelsC c C nb (d₀ :: rest) d₀ b pv).val = none then GA (rest.length + 1) else 0)
      else 0) = Y
  split_ifs at ⊢ with h1 h2 h3
  · simp only [cost_bind, cost_tick, cost_pure]; omega
  · rw [if_pos (show AffBr c C b (d₀ :: rest) nb pv from ⟨h1, by simpa using h2, h3⟩)] at hY'
    simp only [cost_bind, cost_tick, val_tick, val_bind]
    split
    · next hr => simp only [cost_pure]; omega
    · next hr =>
      rw [affModelsC2_val] at hr
      rw [if_pos hr] at hY'
      simp only [cost_bind, cost_tick, val_tick]
      have hf : (foldTLC c (d₀ :: rest) (Ctx.marks C b) pv).cost ≤
          3 * (rest.length + 1) ^ 3 + 4 * (rest.length + 1) ^ 2 + 13 * (rest.length + 1) + 13 :=
        foldTLC_cost c (d₀ :: rest) (Ctx.marks C b) pv
      have hc : (corrL c (d₀ :: rest) nb (min F.corr (96 * (rest.length + 1) ^ 2 + 1))
          (W + (foldTLC c (d₀ :: rest) (Ctx.marks C b) pv).val)
          (addP c nb pv (foldTLC c (d₀ :: rest) (Ctx.marks C b) pv).val)).cost ≤
          min F.corr (96 * (rest.length + 1) ^ 2 + 1) * ((rest.length + 1) + 13) :=
        hcL _ _ _
      have hc' : min F.corr (96 * (rest.length + 1) ^ 2 + 1) * ((rest.length + 1) + 13) ≤
          (96 * (rest.length + 1) ^ 2 + 1) * ((rest.length + 1) + 13) := Nat.mul_le_mul_right _ hmin96
      unfold GA at hY'; omega
  · simp only [cost_bind, cost_tick, cost_pure]; omega
  · rw [if_pos (by simpa using h1)] at hX
    simp only [cost_bind]
    split
    · next hr => simp only [cost_pure]; omega
    · next hr =>
      rw [if_pos hr] at hX
      have hc : (corrL c (d₀ :: rest) nb (min F.pd (4 * (rest.length + 1) ^ 2 + 1)) W pv).cost ≤
          min F.pd (4 * (rest.length + 1) ^ 2 + 1) * ((rest.length + 1) + 13) := hcL _ _ _
      have hc' : min F.pd (4 * (rest.length + 1) ^ 2 + 1) * ((rest.length + 1) + 13) ≤
          (4 * (rest.length + 1) ^ 2 + 1) * ((rest.length + 1) + 13) := Nat.mul_le_mul_right _ hmin4
      unfold GP at hX; omega

/-! ### Final generic bounds -/

/-- The constant of the refined step-5 bounds. -/
def sort5K2 : ℕ := 1000000

lemma TB2_le_nine {m : ℕ} (hm : m ≤ 9) : TB2 m ≤ 4488 := by
  have h1 := nlg_mono (show m + 2 ≤ 11 by omega)
  have h2 : nlg 11 = 44 := by
    unfold nlg; rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 3) (by norm_num) (by norm_num)]
  unfold TB2; omega

/-- **Step count of `sortBlockCX`** (degrees `≤ 4`, identification hypothesis): `O(m log m)`. -/
theorem sortBlockCX_cost_of (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) (hdeg : ∀ l ∈ Cl, (nb l).length ≤ 4)
    (hid : IdOK c C b Cl nb pv) :
    (sortBlockCX c F C b W Cl nb pv hY).cost ≤ 900000 * (Cl.length * (Nat.log 2 Cl.length + 1) + 1) := by
  rcases Cl with _ | ⟨d₀, rest⟩
  · simp [sortBlockCX]
  have hB := sortBlockCX_cost_branch c F C b W d₀ rest nb pv hY hdeg
  have hP := pdModelsC_cost c C nb (d₀ :: rest) d₀ pv
  have hA := affModelsC2_cost c C nb (d₀ :: rest) d₀ b pv
  simp only [List.length_cons] at hP hA ⊢
  have hlog : rest.length + 1 ≤ (rest.length + 1) * (Nat.log 2 (rest.length + 1) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rcases hid with h9 | hid
  · simp only [List.length_cons] at h9
    have t1 := TB_le_nine h9
    have t1' := TB2_le_nine h9
    have t2 := GP_le_nine h9
    have t3 := GA_le_nine h9
    have e1 : (if ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = false then
        (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost +
          (if (pdModelsC c C nb (d₀ :: rest) d₀ pv).val = none then GP (rest.length + 1) else 0)
      else 0) ≤ (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost + GP (rest.length + 1) := by
      split_ifs <;> omega
    have e2 : (if AffBr c C b (d₀ :: rest) nb pv then
        (affModelsC2 c C nb (d₀ :: rest) d₀ b pv).cost +
          (if (affModelsC c C nb (d₀ :: rest) d₀ b pv).val = none then GA (rest.length + 1) else 0)
      else 0) ≤ (affModelsC2 c C nb (d₀ :: rest) d₀ b pv).cost + GA (rest.length + 1) := by
      split_ifs <;> omega
    omega
  · obtain ⟨hpd, haf⟩ := hid d₀ rest rfl
    have e1 : (if ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = false then
        (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost +
          (if (pdModelsC c C nb (d₀ :: rest) d₀ pv).val = none then GP (rest.length + 1) else 0)
      else 0) ≤ (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost := by
      split_ifs with g1 g2
      · exact absurd g2 (hpd g1)
      · omega
      · omega
    have e2 : (if AffBr c C b (d₀ :: rest) nb pv then
        (affModelsC2 c C nb (d₀ :: rest) d₀ b pv).cost +
          (if (affModelsC c C nb (d₀ :: rest) d₀ b pv).val = none then GA (rest.length + 1) else 0)
      else 0) ≤ (affModelsC2 c C nb (d₀ :: rest) d₀ b pv).cost := by
      split_ifs with g1 g2
      · exact absurd g2 (haf g1.1 g1.2.1 g1.2.2)
      · omega
      · omega
    by_cases h2 : 2 ≤ rest.length + 1
    · have t := nlg_two_le h2
      unfold TB at hP; unfold TB2 at hA
      nlinarith
    · have hr : rest.length = 0 := by omega
      have t1 := TB_le_nine (show rest.length + 1 ≤ 9 by omega)
      have t2 := TB2_le_nine (show rest.length + 1 ≤ 9 by omega)
      omega

/-- **Linear step count of `sortBlockCX`**: identification hypothesis, at most four positive pairings, and the
small-fold bound of the affine model attempt for affine folds with at least ten nodes. -/
theorem sortBlockCX_cost_lin (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) (hdeg : ∀ l ∈ Cl, (nb l).length ≤ 4)
    (hnb : NbOK c C nb) (hid : IdOK c C b Cl nb pv) (hpos : (C.filter fun l => 0 < pv l).card ≤ 4)
    (hsm : ∀ d₀ rest, Cl = d₀ :: rest → 10 ≤ Cl.length → AffBr c C b Cl nb pv →
      (affModelsC2 c C nb Cl d₀ b pv).cost ≤ 836 * Cl.length + 1732) :
    (sortBlockCX c F C b W Cl nb pv hY).cost ≤ 200000 * (Cl.length + 1) := by
  rcases Cl with _ | ⟨d₀, rest⟩
  · simp [sortBlockCX]
  have hB := sortBlockCX_cost_branch c F C b W d₀ rest nb pv hY hdeg
  have hP := pdModelsC_cost_small c C nb (d₀ :: rest) d₀ pv hnb hpos
  have hA := affModelsC2_cost c C nb (d₀ :: rest) d₀ b pv
  simp only [List.length_cons] at hP hA hsm ⊢
  have e1 : (if ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = false then
      (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost +
        (if (pdModelsC c C nb (d₀ :: rest) d₀ pv).val = none then GP (rest.length + 1) else 0)
    else 0) ≤ 76 * (rest.length + 1) + 212 + 7150 := by
    split_ifs with g1 g2
    · rcases hid with h9 | hid
      · simp only [List.length_cons] at h9; have := GP_le_nine h9; omega
      · exact absurd g2 ((hid d₀ rest rfl).1 g1)
    · omega
    · omega
  have e2 : (if AffBr c C b (d₀ :: rest) nb pv then
      (affModelsC2 c C nb (d₀ :: rest) d₀ b pv).cost +
        (if (affModelsC c C nb (d₀ :: rest) d₀ b pv).val = none then GA (rest.length + 1) else 0)
    else 0) ≤ 836 * (rest.length + 1) + 1732 + 9432 + 173847 := by
    split_ifs with g1 g2
    · rcases hid with h9 | hid
      · simp only [List.length_cons] at h9
        have := GA_le_nine h9; have := TB2_le_nine h9; omega
      · exact absurd g2 ((hid d₀ rest rfl).2 g1.1 g1.2.1 g1.2.2)
    · by_cases h10 : 10 ≤ rest.length + 1
      · have := hsm d₀ rest rfl h10 g1; omega
      · have := TB2_le_nine (show rest.length + 1 ≤ 9 by omega); omega
    · omega
  omega

end QuiverMutation.SimpleDesc.EvictSort5

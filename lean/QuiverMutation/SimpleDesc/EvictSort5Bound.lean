import QuiverMutation.SimpleDesc.EvictSort5Cost

/-!
# LEVICT step 5: the step count of the oracle

* `sortBlockC_cost_master`: the steps of `sortBlockC` are at most a linear base, the two model attempts, and the
  bounded-type fallbacks (`GP`, `GA`, cubic) **only when the corresponding model attempt returned nothing**.
* `pdModelsC_cost`, `affModelsC_cost` (`O(m log 2m)`), `pdModelsC_cost_small` (`O(m)` with at most four positive
  pairings, Lemma 6.5).
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

/-- `x (⌊log₂ x⌋ + 1)`. -/
def nlg (x : ℕ) : ℕ := x * (Nat.log 2 x + 1)

lemma nlg_mono {x y : ℕ} (h : x ≤ y) : nlg x ≤ nlg y :=
  Nat.mul_le_mul h (Nat.add_le_add_right (Nat.log_mono_right h) 1)

/-- Common bound of the model totals on a block of size `m`. -/
def TB (m : ℕ) : ℕ := 20 * (m + 2) + 2 * nlg (m + 2)

lemma totAC_le (m : ℕ) (p : Fin m → ℤ) : (totAC m p).cost ≤ TB m := by
  have := totAC_cost m p
  have h := nlg_mono (show m + 1 ≤ m + 2 by omega)
  unfold nlg at h; unfold TB nlg; nlinarith

lemma totDC_le (m : ℕ) (p : Fin (m - 2 + 2) → ℤ) : (totDC (m - 2) p).cost ≤ TB m := by
  have := totDC_cost (m - 2) p
  have e : m - 2 ≤ m := Nat.sub_le m 2
  have h := nlg_mono (show m - 2 + 2 ≤ m + 2 by omega)
  unfold nlg at h; unfold TB nlg; nlinarith

lemma totAtC_le (m : ℕ) (p : Option (Fin (m - 1)) → ℤ) : (totAtC (m - 1) p).cost ≤ TB m := by
  have := totAtC_cost (m - 1) p
  have e : m - 1 ≤ m := Nat.sub_le m 1
  have h := nlg_mono (show m - 1 + 1 ≤ m + 2 by omega)
  unfold nlg at h; unfold TB nlg; nlinarith

lemma totDtC_le (m : ℕ) (p : Option (Fin (m - 3 + 2)) → ℤ) : (totDtC (m - 3) p).cost ≤ TB m := by
  have := totDtC_cost (m - 3) p
  have e : m - 3 ≤ m := Nat.sub_le m 3
  have h := nlg_mono (show m - 3 + 2 ≤ m + 2 by omega)
  unfold nlg at h; unfold TB nlg; nlinarith

/-- `tryModelC` with a bound on the totals of passing candidates only. -/
lemma tryModelC_cost' {J : Type} [Fintype J] [DecidableEq J] (c : Ctx n) (C : Finset (Fin n))
    (nb : Fin n → List (Fin n)) (Gm : Matrix J J ℤ) (mnb : J → List J) (idx : J → ℕ) (unidx : ℕ → Option J)
    (L : List (Fin n)) (d₀ : Fin n) (ok : (J → Fin n) → Prop) [DecidablePred ok]
    (totC : (J → ℤ) → Costed (J → ℤ)) (pv : Vec n) {T : ℕ}
    (hT : ∀ (π : J → Fin n) (pos : Fin n → Option J), VChk c C nb Gm mnb π pos → ok π →
      (totC fun i => pv (π i)).cost ≤ T) :
    (tryModelC c C nb Gm mnb idx unidx L d₀ ok totC pv).cost ≤ 12 * L.length + 12 + T := by
  unfold tryModelC
  simp only [cost_bind, cost_tick, val_tick]
  split_ifs with h
  · simp only [cost_bind, cost_pure]; have := hT _ _ h.1 h.2; omega
  · simp

section Models

variable (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Cl : List (Fin n)) (d₀ : Fin n)
  (b pv : Vec n)

lemma pdModelsC_cost : (pdModelsC c C nb Cl d₀ pv).cost ≤ 36 * Cl.length + 132 + 2 * TB Cl.length := by
  unfold pdModelsC
  simp only [cost_bind, cost_tick]
  have h1 := tryModelC_cost c C nb (gramZ (aZ Cl.length)) (mnbA Cl.length) (fun i => i.val) (unFin Cl.length)
    (walkA Cl nb d₀) d₀ (fun _ => True) (totAC Cl.length) pv (fun p => totAC_le _ p)
  have h2 := tryModelC_cost c C nb (gramZ (dZ (Cl.length - 2))) (mnbD (Cl.length - 2)) (fun i => i.val)
    (unFin (Cl.length - 2 + 2)) (walkD Cl nb d₀) d₀ (fun _ => 1 ≤ Cl.length - 2) (totDC (Cl.length - 2)) pv
    (fun p => totDC_le _ p)
  have l1 := walkA_length Cl nb d₀
  have l2 := walkD_length Cl nb d₀
  split <;> simp only [cost_pure, cost_bind, cost_tick] <;> omega

lemma affModelsC_cost : (affModelsC c C nb Cl d₀ b pv).cost ≤ 36 * Cl.length + 132 + 2 * TB Cl.length := by
  unfold affModelsC
  simp only [cost_bind, cost_tick]
  have h1 := tryModelC_cost c C nb (gramZ (atZ (Cl.length - 1))) (mnbAt (Cl.length - 1)) idxO
    (unO (Cl.length - 1)) (walkAt Cl nb d₀) d₀ (fun π => 1 ≤ Cl.length - 1 ∧ ∀ i, b (π i) = dAt (Cl.length - 1) i)
    (totAtC (Cl.length - 1)) pv (fun p => totAtC_le _ p)
  have h2 := tryModelC_cost c C nb (gramZ (dtZ (Cl.length - 3))) (mnbDt (Cl.length - 3)) idxO
    (unO (Cl.length - 3 + 2)) (walkDt Cl nb d₀) d₀
    (fun π => 1 ≤ Cl.length - 3 ∧ ∀ i, b (π i) = dDt (Cl.length - 3) i) (totDtC (Cl.length - 3)) pv
    (fun p => totDtC_le _ p)
  have l1 := walkAt_length Cl nb d₀
  have l2 := walkDt_length Cl nb d₀
  split <;> simp only [cost_pure, cost_bind, cost_tick] <;> omega

/-- Positive pairings of a passing candidate are positive pairings of the block. -/
lemma pos_comp_le {J : Type} [Fintype J] [DecidableEq J] {Gm : Matrix J J ℤ} {mnb : J → List J}
    {π : J → Fin n} {pos : Fin n → Option J} (hnb : NbOK c C nb) (hm : MnbOK Gm mnb)
    (h : VChk c C nb Gm mnb π pos) {N : ℕ} (hpos : (C.filter fun l => 0 < pv l).card ≤ N) :
    (univ.filter fun i => 0 < pv (π i)).card ≤ N := by
  obtain ⟨hinj, hC, -, -⟩ := vchk_sound hnb hm h
  refine le_trans (card_le_card_of_injOn π (fun i hi => ?_) (fun a _ b _ hab => hinj hab)) hpos
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi
  simp only [coe_filter, Set.mem_setOf_eq]
  exact ⟨hC i, hi⟩

lemma pdModelsC_cost_small (hnb : NbOK c C nb) (hpos : (C.filter fun l => 0 < pv l).card ≤ 4) :
    (pdModelsC c C nb Cl d₀ pv).cost ≤ 76 * Cl.length + 212 := by
  unfold pdModelsC
  simp only [cost_bind, cost_tick]
  have h1 := tryModelC_cost' c C nb (gramZ (aZ Cl.length)) (mnbA Cl.length) (fun i => i.val) (unFin Cl.length)
    (walkA Cl nb d₀) d₀ (fun _ => True) (totAC Cl.length) pv (T := 20 * (Cl.length + 2))
    (fun π pos hv _ => by
      have := totAC_cost_small Cl.length _ (pos_comp_le c C nb pv hnb (mnbA_ok _) hv hpos); omega)
  have h2 := tryModelC_cost' c C nb (gramZ (dZ (Cl.length - 2))) (mnbD (Cl.length - 2)) (fun i => i.val)
    (unFin (Cl.length - 2 + 2)) (walkD Cl nb d₀) d₀ (fun _ => 1 ≤ Cl.length - 2) (totDC (Cl.length - 2)) pv
    (T := 20 * (Cl.length + 2))
    (fun π pos hv _ => by
      have := totDC_cost_small (Cl.length - 2) _ (pos_comp_le c C nb pv hnb (mnbD_ok _) hv hpos); omega)
  have l1 := walkA_length Cl nb d₀
  have l2 := walkD_length Cl nb d₀
  split <;> simp only [cost_pure, cost_bind, cost_tick] <;> omega

end Models

/-! ### The master bound -/

/-- Bounded-type fallback on a PD block (local positive play, at most `4m² + 1` rounds). -/
def GP (m : ℕ) : ℕ := (4 * m ^ 2 + 1) * (m + 13)

/-- Bounded-type fallback at a fold (local translation and at most `96m² + 1` corrections). -/
def GA (m : ℕ) : ℕ := 3 * m ^ 3 + 4 * m ^ 2 + 25 * m + 17 + (96 * m ^ 2 + 1) * (m + 13)

lemma sum_nb_le {nb : Fin n → List (Fin n)} {Cl : List (Fin n)} (hdeg : ∀ l ∈ Cl, (nb l).length ≤ 4) :
    (Cl.map fun l => (nb l).length).sum ≤ 4 * Cl.length := by
  induction Cl with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := hdeg a List.mem_cons_self
    have h2 := ih fun x hx => hdeg x (List.mem_cons_of_mem _ hx)
    omega

/-- **The master bound** (any input with neighbour lists of length `≤ 4` on the block list). -/
theorem sortBlockC_cost_master (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (d₀ : Fin n)
    (rest : List (Fin n)) (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ)
    (hdeg : ∀ l ∈ d₀ :: rest, (nb l).length ≤ 4) :
    (sortBlockC c F C b W (d₀ :: rest) nb pv hY).cost ≤ 40 * (rest.length + 1) + 20 +
      (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost + (affModelsC c C nb (d₀ :: rest) d₀ b pv).cost +
      (if (pdModelsC c C nb (d₀ :: rest) d₀ pv).val = none then GP (rest.length + 1) else 0) +
      (if (affModelsC c C nb (d₀ :: rest) d₀ b pv).val = none then GA (rest.length + 1) else 0) := by
  have hD := sum_nb_le hdeg
  simp only [List.length_cons] at hD
  have hcL := fun k W' pv' => corrL_cost (c := c) hdeg k W' pv'
  simp only [List.length_cons] at hcL
  have hmin4 : min F.pd (4 * (rest.length + 1) ^ 2 + 1) ≤ 4 * (rest.length + 1) ^ 2 + 1 := min_le_right _ _
  have hmin96 : min F.corr (96 * (rest.length + 1) ^ 2 + 1) ≤ 96 * (rest.length + 1) ^ 2 + 1 := min_le_right _ _
  unfold sortBlockC
  simp only [cost_bind, cost_tick, val_tick, List.length_cons]
  generalize hGP : (if (pdModelsC c C nb (d₀ :: rest) d₀ pv).val = none then GP (rest.length + 1) else 0) = gp
  generalize hGA : (if (affModelsC c C nb (d₀ :: rest) d₀ b pv).val = none then GA (rest.length + 1) else 0) = ga
  split_ifs with h1 h2 h3
  · simp only [cost_bind, cost_tick, cost_pure]; omega
  · simp only [cost_bind, cost_tick, val_tick, val_bind]
    split
    · next hr => simp only [cost_pure]; omega
    · next hr =>
      rw [if_pos hr] at hGA
      simp only [cost_bind, cost_tick, val_tick]
      have hf : (foldTLC c (d₀ :: rest) (Ctx.marks C b) pv).cost ≤ 3 * (rest.length + 1) ^ 3 + 4 * (rest.length + 1) ^ 2 + 13 * (rest.length + 1) + 13 :=
        foldTLC_cost c (d₀ :: rest) (Ctx.marks C b) pv
      have hc : (corrL c (d₀ :: rest) nb (min F.corr (96 * (rest.length + 1) ^ 2 + 1))
          (W + (foldTLC c (d₀ :: rest) (Ctx.marks C b) pv).val)
          (addP c nb pv (foldTLC c (d₀ :: rest) (Ctx.marks C b) pv).val)).cost ≤
          min F.corr (96 * (rest.length + 1) ^ 2 + 1) * ((rest.length + 1) + 13) :=
        hcL (min F.corr (96 * (rest.length + 1) ^ 2 + 1)) (W + (foldTLC c (d₀ :: rest) (Ctx.marks C b) pv).val)
          (addP c nb pv (foldTLC c (d₀ :: rest) (Ctx.marks C b) pv).val)
      have hc' : min F.corr (96 * (rest.length + 1) ^ 2 + 1) * ((rest.length + 1) + 13) ≤ (96 * (rest.length + 1) ^ 2 + 1) * ((rest.length + 1) + 13) :=
        Nat.mul_le_mul_right _ hmin96
      unfold GA at hGA; omega
  · simp only [cost_bind, cost_tick, cost_pure]; omega
  · simp only [cost_bind]
    split
    · next hr => simp only [cost_pure]; omega
    · next hr =>
      rw [if_pos hr] at hGP
      have hc : (corrL c (d₀ :: rest) nb (min F.pd (4 * (rest.length + 1) ^ 2 + 1)) W pv).cost ≤
          min F.pd (4 * (rest.length + 1) ^ 2 + 1) * ((rest.length + 1) + 13) := hcL (min F.pd (4 * (rest.length + 1) ^ 2 + 1)) W pv
      have hc' : min F.pd (4 * (rest.length + 1) ^ 2 + 1) * ((rest.length + 1) + 13) ≤ (4 * (rest.length + 1) ^ 2 + 1) * ((rest.length + 1) + 13) :=
        Nat.mul_le_mul_right _ hmin4
      unfold GP at hGP; omega

/-- **The branch-aware bound**: only the model attempt and fallback of the branch actually taken are charged. -/
theorem sortBlockC_cost_branch (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (d₀ : Fin n)
    (rest : List (Fin n)) (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ)
    (hdeg : ∀ l ∈ d₀ :: rest, (nb l).length ≤ 4) :
    (sortBlockC c F C b W (d₀ :: rest) nb pv hY).cost ≤ 40 * (rest.length + 1) + 20 +
      (if ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = false then
        (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost +
          (if (pdModelsC c C nb (d₀ :: rest) d₀ pv).val = none then GP (rest.length + 1) else 0)
      else 0) +
      (if ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = true ∧
          ((d₀ :: rest).all fun l => decide (pv l ≤ 0)) = false ∧
          0 < -(((d₀ :: rest).map fun l => Ctx.marks C b l * pv l).sum) then
        (affModelsC c C nb (d₀ :: rest) d₀ b pv).cost +
          (if (affModelsC c C nb (d₀ :: rest) d₀ b pv).val = none then GA (rest.length + 1) else 0)
      else 0) := by
  have hD := sum_nb_le hdeg
  simp only [List.length_cons] at hD
  have hcL := fun k W' pv' => corrL_cost (c := c) hdeg k W' pv'
  simp only [List.length_cons] at hcL
  have hmin4 : min F.pd (4 * (rest.length + 1) ^ 2 + 1) ≤ 4 * (rest.length + 1) ^ 2 + 1 := min_le_right _ _
  have hmin96 : min F.corr (96 * (rest.length + 1) ^ 2 + 1) ≤ 96 * (rest.length + 1) ^ 2 + 1 :=
    min_le_right _ _
  unfold sortBlockC
  simp only [cost_bind, cost_tick, val_tick, List.length_cons]
  generalize hX : (if ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = false then
        (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost +
          (if (pdModelsC c C nb (d₀ :: rest) d₀ pv).val = none then GP (rest.length + 1) else 0)
      else 0) = X
  generalize hY' : (if ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = true ∧
          ((d₀ :: rest).all fun l => decide (pv l ≤ 0)) = false ∧
          0 < -(((d₀ :: rest).map fun l => Ctx.marks C b l * pv l).sum) then
        (affModelsC c C nb (d₀ :: rest) d₀ b pv).cost +
          (if (affModelsC c C nb (d₀ :: rest) d₀ b pv).val = none then GA (rest.length + 1) else 0)
      else 0) = Y
  split_ifs at ⊢ with h1 h2 h3
  · simp only [cost_bind, cost_tick, cost_pure]; omega
  · rw [if_pos ⟨h1, by simpa using h2, h3⟩] at hY'
    simp only [cost_bind, cost_tick, val_tick, val_bind]
    split
    · next hr => simp only [cost_pure]; omega
    · next hr =>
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

/-! ### Final bounds -/

/-- **The identification hypothesis**: a block with more than nine nodes is identified with a model by the walks
(PD: `A_m` or `D_m`; affine fold: `Ã_{m−1}` or `D̃_{m−1}`). By the classification of connected PD / affine
diagrams (AffClass) this holds for every block of a run (`idOK_of_block`, `EvictSort5IdFinal.lean`). -/
def IdOK (c : Ctx n) (C : Finset (Fin n)) (b : Vec n) (Cl : List (Fin n)) (nb : Fin n → List (Fin n))
    (pv : Vec n) : Prop :=
  Cl.length ≤ 9 ∨ ∀ d₀ rest, Cl = d₀ :: rest →
    ((Cl.all fun l => decide (gbL c nb b l = 0)) = false → (pdModelsC c C nb Cl d₀ pv).val ≠ none) ∧
    ((Cl.all fun l => decide (gbL c nb b l = 0)) = true → (Cl.all fun l => decide (pv l ≤ 0)) = false →
      0 < -((Cl.map fun l => Ctx.marks C b l * pv l).sum) → (affModelsC c C nb Cl d₀ b pv).val ≠ none)

/-- The constant of the step-5 bounds. -/
def sort5K : ℕ := 400000

lemma TB_le_nine {m : ℕ} (hm : m ≤ 9) : TB m ≤ 308 := by
  have h1 := nlg_mono (show m + 2 ≤ 11 by omega)
  have h2 : nlg 11 = 44 := by
    unfold nlg; rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 3) (by norm_num) (by norm_num)]
  unfold TB; omega

lemma GP_le_nine {m : ℕ} (hm : m ≤ 9) : GP m ≤ 7150 := by
  unfold GP
  have h1 : m ^ 2 ≤ 81 := by nlinarith
  calc (4 * m ^ 2 + 1) * (m + 13) ≤ (4 * 81 + 1) * (9 + 13) := Nat.mul_le_mul (by omega) (by omega)
    _ = 7150 := by norm_num

lemma GA_le_nine {m : ℕ} (hm : m ≤ 9) : GA m ≤ 173847 := by
  unfold GA
  have h1 : m ^ 2 ≤ 81 := by nlinarith
  have h2 : m ^ 3 ≤ 729 := by nlinarith
  have h3 : (96 * m ^ 2 + 1) * (m + 13) ≤ (96 * 81 + 1) * (9 + 13) := Nat.mul_le_mul (by omega) (by omega)
  omega

lemma nlg_two_le {m : ℕ} (hm : 2 ≤ m) : nlg (m + 2) ≤ 4 * (m * (Nat.log 2 m + 1)) := by
  have h1 := nlg_mono (show m + 2 ≤ m * 2 by omega)
  have h2 : nlg (m * 2) = m * 2 * (Nat.log 2 m + 2) := by
    unfold nlg; rw [Nat.log_mul_base (by norm_num) (by omega)]
  have h3 : m * 2 * (Nat.log 2 m + 2) ≤ 4 * (m * (Nat.log 2 m + 1)) := by nlinarith
  omega

/-- **Step count of the oracle** (degrees `≤ 4` on the block list, identification hypothesis):
`≤ sort5K · (m (⌊log₂ m⌋ + 1) + 1)`, `m` the length of the block list. -/
theorem sortBlockC_cost_of (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) (hdeg : ∀ l ∈ Cl, (nb l).length ≤ 4)
    (hid : IdOK c C b Cl nb pv) :
    (sortBlockC c F C b W Cl nb pv hY).cost ≤ sort5K * (Cl.length * (Nat.log 2 Cl.length + 1) + 1) := by
  rcases Cl with _ | ⟨d₀, rest⟩
  · simp [sortBlockC, sort5K]
  have hB := sortBlockC_cost_branch c F C b W d₀ rest nb pv hY hdeg
  have hP := pdModelsC_cost c C nb (d₀ :: rest) d₀ pv
  have hA := affModelsC_cost c C nb (d₀ :: rest) d₀ b pv
  simp only [List.length_cons] at hP hA ⊢
  have hlog : rest.length + 1 ≤ (rest.length + 1) * (Nat.log 2 (rest.length + 1) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rcases hid with h9 | hid
  · simp only [List.length_cons] at h9
    have t1 := TB_le_nine h9
    have t2 := GP_le_nine h9
    have t3 := GA_le_nine h9
    have e1 : (if ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = false then
        (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost +
          (if (pdModelsC c C nb (d₀ :: rest) d₀ pv).val = none then GP (rest.length + 1) else 0)
      else 0) ≤ (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost + GP (rest.length + 1) := by
      split_ifs <;> omega
    have e2 : (if ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = true ∧
          ((d₀ :: rest).all fun l => decide (pv l ≤ 0)) = false ∧
          0 < -(((d₀ :: rest).map fun l => Ctx.marks C b l * pv l).sum) then
        (affModelsC c C nb (d₀ :: rest) d₀ b pv).cost +
          (if (affModelsC c C nb (d₀ :: rest) d₀ b pv).val = none then GA (rest.length + 1) else 0)
      else 0) ≤ (affModelsC c C nb (d₀ :: rest) d₀ b pv).cost + GA (rest.length + 1) := by
      split_ifs <;> omega
    unfold sort5K; omega
  · obtain ⟨hpd, haf⟩ := hid d₀ rest rfl
    have e1 : (if ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = false then
        (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost +
          (if (pdModelsC c C nb (d₀ :: rest) d₀ pv).val = none then GP (rest.length + 1) else 0)
      else 0) ≤ (pdModelsC c C nb (d₀ :: rest) d₀ pv).cost := by
      split_ifs with g1 g2
      · exact absurd g2 (hpd g1)
      · omega
      · omega
    have e2 : (if ((d₀ :: rest).all fun l => decide (gbL c nb b l = 0)) = true ∧
          ((d₀ :: rest).all fun l => decide (pv l ≤ 0)) = false ∧
          0 < -(((d₀ :: rest).map fun l => Ctx.marks C b l * pv l).sum) then
        (affModelsC c C nb (d₀ :: rest) d₀ b pv).cost +
          (if (affModelsC c C nb (d₀ :: rest) d₀ b pv).val = none then GA (rest.length + 1) else 0)
      else 0) ≤ (affModelsC c C nb (d₀ :: rest) d₀ b pv).cost := by
      split_ifs with g1 g2
      · exact absurd g2 (haf g1.1 g1.2.1 g1.2.2)
      · omega
      · omega
    by_cases h2 : 2 ≤ rest.length + 1
    · have t := nlg_two_le h2
      unfold TB at hP hA
      unfold sort5K; nlinarith
    · have hr : rest.length = 0 := by omega
      have t1 := TB_le_nine (show rest.length + 1 ≤ 9 by omega)
      unfold sort5K; omega

/-- **Step count of the oracle on a PD block with at most four positive pairings** (Lemma 6.5):
`≤ sort5K · (m + 1)`. -/
theorem sortBlockC_cost_pd_of (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W : Vec n) (Cl : List (Fin n))
    (nb : Fin n → List (Fin n)) (pv : Vec n) (hY : ℤ) (hdeg : ∀ l ∈ Cl, (nb l).length ≤ 4)
    (hnb : NbOK c C nb) (hid : IdOK c C b Cl nb pv)
    (hpd : (Cl.all fun l => decide (gbL c nb b l = 0)) = false)
    (hpos : (C.filter fun l => 0 < pv l).card ≤ 4) :
    (sortBlockC c F C b W Cl nb pv hY).cost ≤ sort5K * (Cl.length + 1) := by
  rcases Cl with _ | ⟨d₀, rest⟩
  · simp [sortBlockC, sort5K]
  have hB := sortBlockC_cost_branch c F C b W d₀ rest nb pv hY hdeg
  have hP := pdModelsC_cost_small c C nb (d₀ :: rest) d₀ pv hnb hpos
  simp only [List.length_cons] at hP ⊢
  simp only [hpd, Bool.false_eq_true, false_and, if_false, if_true, add_zero] at hB
  have e1 : (if (pdModelsC c C nb (d₀ :: rest) d₀ pv).val = none then GP (rest.length + 1) else 0) ≤ 7150 := by
    split_ifs with g
    · rcases hid with h9 | hid
      · simp only [List.length_cons] at h9; exact GP_le_nine h9
      · exact absurd g ((hid d₀ rest rfl).1 hpd)
    · omega
  unfold sort5K; omega

end QuiverMutation.SimpleDesc.EvictSort5

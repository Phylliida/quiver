import QuiverMutation.SimpleDesc.EvictSort5Deg
import QuiverMutation.SimpleDesc.PhaseCostBound

/-!
# LEVICT step 5: step counts of the pieces of the oracle

Bounds on the steps of the walks, the model attempts, the costed totals, the local positive play, and the local
fold (`LEVICT-PROOF.md` §8.1 "step 5"): the model totals take `O(m)` steps with at most four descents (Lemma 6.5)
and `O(m log 2m)` steps otherwise; the bounded-type fallbacks take `O(m³)` steps.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

/-! ### Walks and model attempts -/

lemma pathW_length (nb : Fin n → List (Fin n)) : ∀ (k : ℕ) (a b : Fin n), (pathW nb k a b).length ≤ k
  | 0, _, _ => by simp [pathW]
  | k + 1, a, b => by
    unfold pathW
    split
    · simp
    · next nx _ => simp only [List.length_cons]; have := pathW_length nb k b nx; omega

lemma finishFork_length (nb : Fin n → List (Fin n)) (m : ℕ) (d₀ : Fin n) (L : List (Fin n)) :
    (finishFork nb m d₀ L).length = L.length + 1 := by
  simp [finishFork]

lemma walkA_length (Cl : List (Fin n)) (nb : Fin n → List (Fin n)) (d₀ : Fin n) :
    (walkA Cl nb d₀).length ≤ Cl.length + 4 := by
  unfold walkA; exact (pathW_length _ _ _ _).trans (by omega)

lemma walkAt_length (Cl : List (Fin n)) (nb : Fin n → List (Fin n)) (d₀ : Fin n) :
    (walkAt Cl nb d₀).length ≤ Cl.length + 4 := by
  unfold walkAt; exact (pathW_length _ _ _ _).trans (by omega)

lemma walkD_length (Cl : List (Fin n)) (nb : Fin n → List (Fin n)) (d₀ : Fin n) :
    (walkD Cl nb d₀).length ≤ Cl.length + 4 := by
  unfold walkD; rw [finishFork_length]
  exact (Nat.add_le_add_right (pathW_length _ _ _ _) 1).trans (by omega)

lemma walkDt_length (Cl : List (Fin n)) (nb : Fin n → List (Fin n)) (d₀ : Fin n) :
    (walkDt Cl nb d₀).length ≤ Cl.length + 4 := by
  unfold walkDt; rw [finishFork_length, List.length_append]
  exact (Nat.add_le_add_right (Nat.add_le_add_left (pathW_length _ _ _ _) _) 1).trans (by simp; omega)

lemma tryModelC_cost {J : Type} [Fintype J] [DecidableEq J] (c : Ctx n) (C : Finset (Fin n))
    (nb : Fin n → List (Fin n)) (Gm : Matrix J J ℤ) (mnb : J → List J) (idx : J → ℕ) (unidx : ℕ → Option J)
    (L : List (Fin n)) (d₀ : Fin n) (ok : (J → Fin n) → Prop) [DecidablePred ok]
    (totC : (J → ℤ) → Costed (J → ℤ)) (pv : Vec n) {T : ℕ} (hT : ∀ p, (totC p).cost ≤ T) :
    (tryModelC c C nb Gm mnb idx unidx L d₀ ok totC pv).cost ≤ 12 * L.length + 12 + T := by
  unfold tryModelC
  simp only [cost_bind, cost_tick, val_tick]
  split_ifs
  · simp only [cost_bind, cost_pure]; have := hT (fun i => pv (L.getD (idx i) d₀)); omega
  · simp

/-! ### Sorting and the totals -/

lemma sortSelC_cost (l : List ℚ) : (sortSelC l).cost ≤ 7 * l.length + 2 * l.length * (Nat.log 2 l.length + 1) := by
  simp only [sortSelC, cost_bind, cost_tick, val_tick]
  split_ifs with h
  · have := sortRunsC_cost l
    have : (2 + desc l) * l.length ≤ 6 * l.length := Nat.mul_le_mul_right _ (by omega)
    omega
  · have := msortC_cost l; omega

lemma sortSelC_cost_small (l : List ℚ) (h : desc l ≤ 4) : (sortSelC l).cost ≤ 7 * l.length := by
  simp only [sortSelC, cost_bind, cost_tick, val_tick, if_pos h]
  have := sortRunsC_cost l
  have : (2 + desc l) * l.length ≤ 6 * l.length := Nat.mul_le_mul_right _ (by omega)
  omega

lemma suffix_length : ∀ l : List ℚ, (suffix l).length = l.length + 1
  | [] => rfl
  | a :: l => by simp [suffix, suffix_length l]

lemma totAC_cost (m : ℕ) (p : Fin m → ℤ) :
    (totAC m p).cost ≤ 11 * (m + 1) + 2 * (m + 1) * (Nat.log 2 (m + 1) + 1) := by
  simp only [totAC, cost_bind, cost_tick, val_tick, cost_pure]
  have := sortSelC_cost (suffix (List.ofFn fun j => (p j : ℚ)))
  rw [suffix_length, List.length_ofFn] at this
  omega

lemma totAC_cost_small (m : ℕ) (p : Fin m → ℤ) (hp : (univ.filter fun i => 0 < p i).card ≤ 4) :
    (totAC m p).cost ≤ 11 * (m + 1) := by
  simp only [totAC, cost_bind, cost_tick, val_tick, cost_pure]
  have hd : desc (suffix (List.ofFn fun j => (p j : ℚ))) ≤ 4 := by rw [suffix_lamA, desc_lamA]; exact hp
  have := sortSelC_cost_small _ hd
  rw [suffix_length, List.length_ofFn] at this
  omega

lemma lamD_list_length (k : ℕ) (p : Fin (k + 2) → ℤ) : (lamD_list k p).length = k + 2 := by
  rw [lamD_list_eq, List.length_ofFn]

lemma totDC_cost (k : ℕ) (p : Fin (k + 2) → ℤ) :
    (totDC k p).cost ≤ 20 * (k + 2) + 2 * (k + 2) * (Nat.log 2 (k + 2) + 1) := by
  unfold totDC
  by_cases h : desc (lamD_list k p) ≤ 4
  · rw [if_pos h]
    simp only [cost_bind, cost_tick, val_tick, cost_pure]
    have h1 := stepDC_cost (lamD_list k p)
    rw [lamD_list_length] at h1
    have : (4 + 2 * desc (lamD_list k p)) * (k + 2) ≤ 12 * (k + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [if_neg h]
    simp only [cost_bind, cost_tick, val_tick, cost_pure, val_bind]
    have h1 := msortC_cost ((lamD_list k p).map negAbs)
    rw [List.length_map, lamD_list_length] at h1
    omega

lemma totDC_cost_small (k : ℕ) (p : Fin (k + 2) → ℤ) (hp : (univ.filter fun i => 0 < p i).card ≤ 4) :
    (totDC k p).cost ≤ 20 * (k + 2) := by
  unfold totDC
  have h : desc (lamD_list k p) ≤ 4 := by rw [lamD_list_eq]; exact (desc_lamD k p).trans hp
  rw [if_pos h]
  simp only [cost_bind, cost_tick, val_tick, cost_pure]
  have h1 := stepDC_cost (lamD_list k p)
  rw [lamD_list_length] at h1
  have : (4 + 2 * desc (lamD_list k p)) * (k + 2) ≤ 12 * (k + 2) := Nat.mul_le_mul_right _ (by omega)
  omega

lemma totAtC_cost (k : ℕ) (p : Option (Fin k) → ℤ) :
    (totAtC k p).cost ≤ 13 * (k + 1) + 7 + 2 * (k + 1) * (Nat.log 2 (k + 1) + 1) := by
  simp only [totAtC, cost_bind, cost_tick, val_tick, cost_pure]
  have := msortC_cost (List.ofFn fun t => frac (lamAt k p t / levAt k p))
  rw [List.length_ofFn] at this
  omega

lemma totDtC_cost (k : ℕ) (p : Option (Fin (k + 2)) → ℤ) :
    (totDtC k p).cost ≤ 16 * (k + 2) + 8 + 2 * (k + 2) * (Nat.log 2 (k + 2) + 1) := by
  simp only [totDtC, cost_bind, cost_tick, val_tick, cost_pure]
  have := msortC_cost (List.ofFn fun t => -|lamOf (ωD k) (fun j => p (some j)) t -
    levDt k p * dtShift k (levDt k p) (lamOf (ωD k) (fun j => p (some j))) t|)
  rw [List.length_ofFn] at this
  omega

/-! ### The local positive play and the local fold -/

lemma corrL_cost {c : Ctx n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
    (hdeg : ∀ l ∈ Cl, (nb l).length ≤ 4) :
    ∀ (k : ℕ) (W pv : Vec n), (corrL c Cl nb k W pv).cost ≤ k * (Cl.length + 13)
  | 0, _, _ => by simp [corrL]
  | k + 1, W, pv => by
    unfold corrL
    simp only [cost_bind, cost_tick, val_tick]
    rcases h : leastPos (fun l => 0 < pv l) Cl with _ | l
    · simp only [cost_pure]; nlinarith
    · simp only [cost_bind, cost_tick, val_tick]
      have hl := hdeg l (leastPos_some _ Cl l h).1
      have := corrL_cost (c := c) hdeg k (W + pv l • ev l) (updP c nb pv l)
      nlinarith

lemma delL_length (c : Ctx n) (Cl : List (Fin n)) (d : Vec n) : (delL c Cl d).length ≤ Cl.length := by
  unfold delL
  exact (List.length_filter_le _ _).trans (List.length_insertionSort _ _).le

lemma foldTLC_cost (c : Ctx n) (Cl : List (Fin n)) (d pv : Vec n) :
    (foldTLC c Cl d pv).cost ≤ 3 * Cl.length ^ 3 + 4 * Cl.length ^ 2 + 13 * Cl.length + 13 := by
  simp only [foldTLC, cost_bind, cost_tick, val_tick, cost_pure, val_bind]
  have h1 := cost_gsolveC_le (delL c Cl d).length (fun a b => (c.G ((delL c Cl d).get a) ((delL c Cl d).get b) : ℚ))
    (fun a => (pv ((delL c Cl d).get a) : ℚ))
  have h2 := delL_length c Cl d
  have h3 : (delL c Cl d).length ^ 3 ≤ Cl.length ^ 3 := Nat.pow_le_pow_left h2 3
  have h4 : (delL c Cl d).length * (delL c Cl d).length ≤ Cl.length ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul h2 h2
  omega

end QuiverMutation.SimpleDesc.EvictSort5

import QuiverMutation.SimpleDesc.EvictRepW
import QuiverMutation.SimpleDesc.PhaseTGen
import QuiverMutation.DecideCost

/-!
# LEVB3 costs: the worklist PD replay

`repC` computes LEVB1's worklist replay `repLoop c C k W Q` (`EvictRepW.lean`) from maintained data: the pairings
`pv` on the block, the signed height `hY = h(Y)` and the sorted neighbour lists `nb l` inside the block (`= nbL c C l`;
in the rule they are the resident-neighbour lists sorted by insertion, `≤ 4` entries, Lemma 2.6).
Cost model (as LEVICT4d, `EvictCostReplay.lean`): a pop `1`; a firing with its height check, the sort of the neighbour
list, the pairing updates and the pushes `|nb|² + 3|nb| + 8`; Finset membership is a flag lookup.
* `repC_val`: the value is `repLoop c C k W Q`.
* `repC_cost`: if every positive play on `C` from `W` has `≤ T` firings, the cost is `≤ |Q| + 40 T`.
* `repC_cost_settled`: with no positive label on `C`, the cost is `≤ |Q|` (only drops).
* `playLt_pd`: on a positive definite block every positive play has `≤ 4|C|²` firings (Lemma 2.1, `play_length_sq`).
* `rp_cont`: a continuing checked play ends settled, and either made no firing or ended where the height check passes.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- The pairings after a firing at `l` with amount `a`: changed on `l` and on the listed neighbours. -/
def pvW (G : Mat n) (nb : List (Fin n)) (l : Fin n) (a : ℤ) (pv : Vec n) : Vec n :=
  fun u => if u = l ∨ u ∈ nb then pv u - a * G u l else pv u

/-- **The costed worklist replay**: pop (`1`); a positive label of `C` is fired with its height check, its neighbour
list is sorted, the pairings updated and the neighbours pushed (`|nb|² + 3|nb| + 8`); otherwise it is dropped. -/
def repC (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) :
    ℕ → Vec n → Vec n → ℤ → List (Fin n) → Costed (PO n)
  | _, W, _, _, [] => pure (.cont W)
  | 0, _, _, _, _ :: _ => pure .oof
  | k + 1, W, pv, hY, l :: Q => do
    tick 1
    if l ∈ C ∧ 0 < pv l then do
      tick ((nb l).length * (nb l).length + 3 * (nb l).length + 8)
      match hcheck c.H (hY - pv l * c.h l) with
      | .cont => repC c C nb k (W + pv l • ev l) (pvW c.G (nb l) l (pv l) pv) (hY - pv l * c.h l) (nb l ++ Q)
      | .stop ε => pure (.stop (W + pv l • ev l) ε)
      | .rej => pure .rej
    else repC c C nb k W pv hY Q

lemma nbL_nodupW (c : Ctx n) (C : Finset (Fin n)) (l : Fin n) : (nbL c C l).Nodup := (List.nodup_finRange n).filter _

lemma ht_fireW (c : Ctx n) (W : Vec n) (a : ℤ) (l : Fin n) : c.ht (W + a • ev l) = c.ht W - a * c.h l := by
  simp only [Ctx.ht, dotProduct_add, dotProduct_smul, ev, dotProduct_single, smul_eq_mul, mul_one]; ring

lemma p_fireW (c : Ctx n) (W : Vec n) (a : ℤ) (l u : Fin n) : c.p (W + a • ev l) u = c.p W u - a * c.G l u := by
  simp only [Ctx.p, Pi.add_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib, ev, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The maintained pairings stay correct on `C` after a firing at `l ∈ C`. -/
lemma pvW_inv {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} (hnb : ∀ l ∈ C, nb l = nbL c C l)
    {W pv : Vec n} (hpv : ∀ u ∈ C, pv u = c.p W u) {l : Fin n} (hl : l ∈ C) :
    ∀ u ∈ C, pvW c.G (nb l) l (pv l) pv u = c.p (W + pv l • ev l) u := fun u hu => by
  rw [p_fireW, ← hpv u hu]
  unfold pvW
  split_ifs with h
  · rw [c.gsym]
  · have hul : u ≠ l := fun e => h (Or.inl e)
    have : c.G l u = 0 := by
      by_contra hG; exact h (Or.inr (by rw [hnb l hl]; exact mem_nbL.2 ⟨hu, hul, hG⟩))
    rw [this, mul_zero, sub_zero]

/-- **The costed replay computes the worklist replay.** -/
theorem repC_val {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} (hnb : ∀ l ∈ C, nb l = nbL c C l) :
    ∀ (k : ℕ) (W pv : Vec n) (hY : ℤ) (Q : List (Fin n)), (∀ u ∈ C, pv u = c.p W u) → hY = c.ht W →
      (repC c C nb k W pv hY Q).val = repLoop c C k W Q
  | _, W, pv, hY, [], _, _ => by simp [repC, repLoop]
  | 0, W, pv, hY, l :: Q, _, _ => by simp [repC, repLoop]
  | k + 1, W, pv, hY, l :: Q, hpv, hhY => by
    simp only [repC, repLoop, val_bind, val_tick]
    by_cases hl : l ∈ C
    · have hpl := hpv l hl
      by_cases hp : 0 < pv l
      · have hp' : 0 < c.p W l := hpl ▸ hp
        rw [if_pos ⟨hl, hp⟩, if_pos ⟨hl, hp'⟩]
        have hfire : c.fire W l = W + pv l • ev l := by rw [Ctx.fire, hpl]
        simp only [val_bind, val_tick]
        rw [hfire, Ctx.chk, ht_fireW, ← hhY]
        rcases hcheck c.H (hY - pv l * c.h l) with _ | ε | _
        · simp only [PO.bind]
          rw [← hnb l hl]
          exact repC_val hnb k _ _ _ _ (pvW_inv hnb hpv hl) (by rw [ht_fireW, hhY])
        · rfl
        · rfl
      · have hp' : ¬ 0 < c.p W l := hpl ▸ hp
        rw [if_neg (fun h => hp h.2), if_neg (fun h => hp' h.2)]
        exact repC_val hnb k W pv hY Q hpv hhY
    · rw [if_neg (fun h => hl h.1), if_neg (fun h => hl h.1)]
      exact repC_val hnb k W pv hY Q hpv hhY

/-- **Cost of the replay**: `≤ |Q| + 40 T` when every positive play on `C` from `W` has `≤ T` firings
(neighbour lists of length `≤ 4` on `C`). -/
theorem repC_cost {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} (hnb : ∀ l ∈ C, nb l = nbL c C l)
    (h4 : ∀ l ∈ C, (nb l).length ≤ 4) :
    ∀ (k : ℕ) (W pv : Vec n) (hY : ℤ) (Q : List (Fin n)) (T : ℕ), (∀ u ∈ C, pv u = c.p W u) →
      PlayLt c C W (T + 1) → (repC c C nb k W pv hY Q).cost ≤ Q.length + 40 * T
  | _, W, pv, hY, [], T, _, _ => by simp [repC]
  | 0, W, pv, hY, l :: Q, T, _, _ => by simp [repC]
  | k + 1, W, pv, hY, l :: Q, T, hpv, hT => by
    simp only [repC, cost_bind, cost_tick, val_bind, val_tick, List.length_cons]
    by_cases hlp : l ∈ C ∧ 0 < pv l
    · rw [if_pos hlp]
      obtain ⟨hl, hp⟩ := hlp
      have hp' : 0 < c.p W l := hpv l hl ▸ hp
      have hfire : c.fire W l = W + pv l • ev l := by rw [Ctx.fire, hpv l hl]
      obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := by
        have := hT [l] (c.fire W l) ⟨hl, hp', rfl⟩
        simp only [List.length_cons, List.length_nil] at this
        exact ⟨T - 1, by omega⟩
      have hT' : PlayLt c C (W + pv l • ev l) (T' + 1) := hfire ▸ hT.fire hl hp'
      have h4l := h4 l hl
      have hsq : (nb l).length * (nb l).length ≤ 16 := Nat.mul_le_mul h4l h4l |>.trans (by norm_num)
      simp only [cost_bind, cost_tick, val_bind, val_tick]
      rcases hcheck c.H (hY - pv l * c.h l) with _ | ε | _
      · dsimp only
        have ih := repC_cost hnb h4 k _ _ (hY - pv l * c.h l) (nb l ++ Q) T' (pvW_inv hnb hpv hl) hT'
        simp only [List.length_append] at ih
        omega
      · simp only [cost_pure]; omega
      · simp only [cost_pure]; omega
    · rw [if_neg hlp]
      have ih := repC_cost hnb h4 k W pv hY Q T hpv hT
      omega

/-- With no positive label on `C` the replay only drops: cost `≤ |Q|`. -/
theorem repC_cost_settled {c : Ctx n} {C : Finset (Fin n)} (nb : Fin n → List (Fin n)) {W pv : Vec n}
    (hpv : ∀ u ∈ C, pv u = c.p W u) (hle : ∀ u ∈ C, c.p W u ≤ 0) :
    ∀ (k : ℕ) (hY : ℤ) (Q : List (Fin n)), (repC c C nb k W pv hY Q).cost ≤ Q.length
  | _, hY, [] => by simp [repC]
  | 0, hY, l :: Q => by simp [repC]
  | k + 1, hY, l :: Q => by
    simp only [repC, cost_bind, cost_tick, val_bind, val_tick, List.length_cons]
    have hn : ¬ (l ∈ C ∧ 0 < pv l) := fun h => by
      have := hle l h.1; rw [← hpv l h.1] at this; omega
    rw [if_neg hn]
    have := repC_cost_settled nb hpv hle k hY Q
    omega

/-! ### Plays on positive definite blocks -/

/-- The root-count potential drops by one per positive firing of a play. -/
lemma pplay_N {c : Ctx n} {C : Finset (Fin n)} (hG : UGFinite.GCM (GJ c C)) (hpd : UGFinite.PosDefZ (GJ c C)) :
    ∀ (ks : List (Fin n)) (W W' : Vec n), PPlay c C W ks W' →
      UGFinite.N hG hpd (qW c C W') + ks.length = UGFinite.N hG hpd (qW c C W)
  | [], W, W', h => by
    have e : W' = W := h
    subst e; rfl
  | l :: ks, W, W', ⟨hl, hp, h⟩ => by
    have h1 := pplay_N hG hpd ks _ W' h
    have h2 := UGFinite.N_fire hG hpd (qW c C W) (i := ⟨l, hl⟩) hp
    rw [← qW_fire' c C W hl] at h2
    simp only [List.length_cons]
    omega

/-- **Lemma 2.1 (firing bound)**: on a positive definite block every positive play has `≤ 4|C|²` firings. -/
theorem playLt_pd {c : Ctx n} {C : Finset (Fin n)} (hG : UGFinite.GCM (GJ c C)) (hpd : UGFinite.PosDefZ (GJ c C))
    (W : Vec n) : PlayLt c C W (4 * C.card ^ 2 + 1) := fun ks W' h => by
  have h1 := pplay_N hG hpd ks W W' h
  have h2 := LinN.N_le_sq hG hpd (qW c C W)
  rw [Fintype.card_coe] at h2
  omega

/-! ### Continuing checked plays -/

/-- A continuing checked play ends settled, and either made no firing or ended where the height check passes. -/
lemma rp_cont {c : Ctx n} {C : Finset (Fin n)} {W : Vec n} {o : PO n} (h : RP c C W o) :
    ∀ W'', o = .cont W'' → Settled c C W'' ∧ (W'' = W ∨ c.chk W'' = .cont W'') := by
  induction h with
  | done hs => intro W'' e; cases e; exact ⟨hs, Or.inl rfl⟩
  | step hl hp hc _ ih =>
    intro W'' e
    obtain ⟨hs, h | h⟩ := ih W'' e
    · subst h; exact ⟨hs, Or.inr hc⟩
    · exact ⟨hs, Or.inr h⟩
  | halt hl hp hc => intro W'' e; exact absurd e (hc W'')
  | oof => intro W'' e; cases e

end QuiverMutation.SimpleDesc.Evict

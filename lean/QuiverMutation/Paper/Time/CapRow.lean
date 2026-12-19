import QuiverMutation.Paper.Time.CostMain
import QuiverMutation.Paper.TimeD.Rem84Cost

/-!
# Remark 8.4, capped variant: one row of step 6

Step 6 of the capped variant runs PAPG's abandoning descent `descentCapC U w K` with the cap `K = 2^{2Z}`,
`Z = Z63 n β` (the bit bound of Theorem 6.3, as in `rem_8_4_cost`), where `β = betaB U` (`= betaB B` for the
companion of `B`, `betaB_companionAt`), then the check of step 6 on `V = WᵀUW`.

* `rowCapC U w`: the row procedure (computing `β` and the cap is charged);
* `rowCapC_sound`: a yes means an output `W` of Algorithm 5.2 with `V` connected and `G_V` indefinite;
* `rowCapC_of_cap`: if the capped descent gives the uncapped output, which passes the check, the row says yes;
* `rowCapC_cost`: the cost, `≤ capRowBound`.
-/

namespace QuiverMutation.Paper

open Matrix DState

variable {n : ℕ}

/-! ### `β` of a companion -/

lemma betaB_relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) : betaB (relabel σ B) = betaB B := by
  have key : ∀ (σ : Equiv.Perm (Fin n)) (B : Mat n), betaB (relabel σ B) ≤ betaB B := by
    intro σ B
    unfold betaB
    refine max_le_max le_rfl (Finset.sup_le fun p _ => ?_)
    exact Finset.le_sup (f := fun p : Fin n × Fin n => (B p.1 p.2).natAbs) (Finset.mem_univ (σ p.1, σ p.2))
  refine le_antisymm (key σ B) ?_
  have : relabel σ⁻¹ (relabel σ B) = B := by ext i j; simp [relabel]
  calc betaB B = betaB (relabel σ⁻¹ (relabel σ B)) := by rw [this]
    _ ≤ betaB (relabel σ B) := key _ _

lemma betaB_companion {Q : Mat n} (hQ : IsSkew Q) : betaB (companion Q) = betaB Q := by
  unfold betaB
  apply le_antisymm
  · refine max_le (le_max_left _ _) (Finset.sup_le fun p _ => ?_)
    simp only [companion]
    split_ifs
    · exact le_max_left _ _
    · rw [Int.natAbs_neg]
      exact le_max_of_le_right (Finset.le_sup (f := fun p : Fin n × Fin n => (Q p.1 p.2).natAbs)
        (Finset.mem_univ p))
    · exact Nat.zero_le _
  · refine max_le (le_max_left _ _) (Finset.sup_le fun p _ => ?_)
    obtain ⟨a, b⟩ := p
    have hsk := hQ a b
    rcases lt_trichotomy a b with hab | hab | hab
    · refine le_max_of_le_right (le_of_eq_of_le ?_ (Finset.le_sup (f := fun p : Fin n × Fin n =>
        (companion Q p.1 p.2).natAbs) (Finset.mem_univ (a, b))))
      simp [companion, hab.ne, hab]
    · subst hab; have : Q a a = 0 := by omega
      simp [this]
    · refine le_max_of_le_right (le_of_eq_of_le ?_ (Finset.le_sup (f := fun p : Fin n × Fin n =>
        (companion Q p.1 p.2).natAbs) (Finset.mem_univ (b, a))))
      simp only [companion, if_neg hab.ne, if_pos hab, Int.natAbs_neg]
      omega

/-- **`β` of the companion is `β` of the quiver.** -/
theorem betaB_companionAt {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) :
    betaB (companionAt B o) = betaB B := by
  have hs : IsSkew (relabel o B) := fun i j => hB (o i) (o j)
  rw [companionAt, betaB_companion hs, betaB_relabel]

/-! ### The row procedure -/

/-- The cap of Remark 8.4 for the companion `U`: `2^{2·Z63 n β}`, `β = betaB U`. -/
def capK (U : Mat n) : ℕ := 2 ^ (2 * Z63 n (betaB U))

/-- The abandoning descent, returning `W` and `V = WᵀUW` (read off the contacts, as in `descentVC`). -/
def descentCapVC (U : Mat n) (w : Vec n) (K : ℕ) : Costed (Option (Mat n × Mat n)) := do
  let r ← descentG mulBill (some K) U w
  pure (r.map fun T => (outW T.st, vOfT T))

/-- The bill for computing `β` and the cap: `n²` comparisons of `size β`-bit numbers, then `2Z + 1` bits. -/
def capSetupBill (n β : ℕ) : ℕ := n ^ 2 * (Nat.size β + 1) + 2 * Z63 n β + 1

/-- **Step 6 for one trial row, capped variant (Remark 8.4)**: the abandoning descent with the cap `capK U`, then
the check on `V = WᵀUW`. -/
def rowCapC (U : Mat n) (w : Vec n) : Costed Bool := do
  tick (capSetupBill n (betaB U))
  let r ← descentCapVC U w (capK U)
  match r with
  | none => pure false
  | some p => checkC p.2

variable {U : Mat n} {w : Vec n}

lemma descentCapVC_val (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) (K : ℕ) :
    (descentCapVC U w K).val = (descentCapC U w K).val.map (fun W => (W, Wᵀ * U * W)) ∧
      (descentCapVC U w K).cost = (descentCapC U w K).cost := by
  refine ⟨?_, by simp [descentCapVC, descentCapC, descentCapCB]⟩
  simp only [descentCapVC, descentCapC, descentCapCB, Costed.val_bind, Costed.val_pure]
  rcases descentG_sim hU hw mulBill (some K) with ⟨st', hv, hr, -⟩ | ⟨hv, -⟩
  · rw [hv]
    simp only [Option.map_some]
    rw [vOfT_eq hU hw hr]
    rfl
  · rw [hv]; rfl

lemma rowCapC_val (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) :
    (rowCapC U w).val = match (descentCapC U w (capK U)).val with
      | none => false
      | some W => (checkC (Wᵀ * U * W)).val := by
  simp only [rowCapC, Costed.val_bind, (descentCapVC_val hU hw _).1]
  rcases (descentCapC U w (capK U)).val with _ | W <;> rfl

/-- **Soundness of a capped row**: a yes means an output `W` of Algorithm 5.2 with `GoodV (WᵀUW)`. -/
theorem rowCapC_sound (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) (h : (rowCapC U w).val = true) :
    ∃ W, Outputs U w W ∧ GoodV (Wᵀ * U * W) := by
  rw [rowCapC_val hU hw] at h
  rcases hd : (descentCapC U w (capK U)).val with _ | W
  · rw [hd] at h; exact absurd h (by simp)
  · rw [hd] at h
    have hW := descentCapC_sound hU hw _ hd
    exact ⟨W, hW, (checkC_val_output hU hw hW).1 h⟩

/-- **A capped row says yes** when the capped descent gives the output of Algorithm 5.2 and it passes the
check. -/
theorem rowCapC_of_cap (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0)
    (hcap : (descentCapC U w (capK U)).val = (descentC U w).val) {W : Mat n} (hW : Outputs U w W)
    (hgood : GoodV (Wᵀ * U * W)) : (rowCapC U w).val = true := by
  rw [rowCapC_val hU hw, hcap, ((descentC_val hU hw).1 W).2 hW]
  exact (checkC_val_output hU hw hW).2 hgood

/-- The bound of one capped row: the setup, PAPG's `capBound` of the abandoning descent, and the check. -/
def capRowBound (n β : ℕ) : ℕ :=
  capSetupBill n β + capBound n (Zrow n β) (2 * Z63 n β + 1) (Nat.size β) +
    checkBound n (Nat.size β + 1 + 40 * n ^ 4 * Zrow n β ^ 2)

lemma capBound_mono {n Z Z' k k' s s' : ℕ} (h : Z ≤ Z') (hk : k ≤ k') (hs : s ≤ s') :
    capBound n Z k s ≤ capBound n Z' k' s' := by
  unfold capBound
  gcongr

lemma Z63_mono {n β β' : ℕ} (h : β ≤ β') : Z63 n β ≤ Z63 n β' := by
  unfold Z63
  have := Nat.size_le_size h
  gcongr

lemma capSetupBill_mono {n β β' : ℕ} (h : β ≤ β') : capSetupBill n β ≤ capSetupBill n β' := by
  unfold capSetupBill
  have := Nat.size_le_size h
  have := Z63_mono (n := n) h
  gcongr

lemma size_two_pow (k : ℕ) : Nat.size (2 ^ k) = k + 1 := by
  rw [show (2 : ℕ) ^ k = 1 <<< k by simp [Nat.shiftLeft_eq], Nat.size_shiftLeft (by norm_num), Nat.size_one]
  omega

/-- **Cost of one capped row** (on every input with `|w| ≤ 2𝓗^{4n+6}`, `𝓗` for any `β ≥ betaB U`):
`≤ capRowBound n β`. -/
theorem rowCapC_cost (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {β : ℕ} (hβ : betaB U ≤ β)
    (hwb : ∀ ℓ, (w ℓ).natAbs ≤ 2 * Hn n β ^ (4 * n + 6)) :
    (rowCapC U w).cost ≤ capRowBound n β := by
  have hsβ := Nat.size_le_size hβ
  have hset := capSetupBill_mono (n := n) hβ
  have hUb : ∀ i j, |U i j| ≤ (betaB U : ℤ) := fun i j => abs_le_betaB U i j
  have hd := descentCapC_cost hU hw (capK U) hUb
  have hT := thm_5_8 hU hw (betaB U) hUb
  have hZ : Nat.size (hbar w) ≤ Zrow n β := Nat.size_le_size (hbar_le_of hwb)
  have hsz : Nat.size (capK U) = 2 * Z63 n (betaB U) + 1 := size_two_pow _
  rw [hsz] at hd
  have hd' := hd.trans (capBound_mono (n := n) hZ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Z63_mono hβ)) 1) hsβ)
  simp only [rowCapC, Costed.cost_bind, cost_tick, (descentCapVC_val hU hw _).2]
  have hVC : (descentCapVC U w (capK U)).val =
      (descentG mulBill (some (capK U)) U w).val.map fun T => (outW T.st, vOfT T) := by
    simp [descentCapVC]
  rw [hVC]
  have hchk : ∀ (V : Mat n), (∀ a b, Nat.size (V a b).natAbs ≤ Nat.size (betaB U) + 1 +
      40 * n ^ 4 * Nat.size (hbar w) ^ 2) →
      (checkC V).cost ≤ checkBound n (Nat.size β + 1 + 40 * n ^ 4 * Zrow n β ^ 2) := by
    intro V hV
    refine (checkC_cost _ hV).trans (checkBound_mono n ?_)
    have := Nat.mul_le_mul_left (40 * n ^ 4) (Nat.pow_le_pow_left hZ 2)
    omega
  unfold capRowBound
  rcases descentG_sim hU hw mulBill (some (capK U)) with ⟨st', hv, hr, -⟩ | ⟨hv, -⟩
  · rw [hv]
    simp only [Option.map_some]
    rcases Nat.eq_zero_or_pos n with hn0 | hn
    · subst hn0
      have := hchk (vOfT (liftT U w st')) (fun i => i.elim0)
      omega
    have hK : ∀ a b, Nat.size ((vOfT (liftT U w st')) a b).natAbs ≤
        Nat.size (betaB U) + 1 + 40 * n ^ 4 * Nat.size (hbar w) ^ 2 := by
      intro a b
      have hb := contactBits_le hU hw hUb hn
      simp only [vOfT, liftT, Matrix.of_apply]
      split_ifs
      · exact (hT.2.2.2.2.2.2 _ hr st' rfl _ _).trans hb
      · simp only [Int.natAbs_one, Nat.size_one]; omega
      · simp only [Int.natAbs_zero, Nat.size_zero]; omega
    have := hchk _ hK
    omega
  · rw [hv]
    simp only [Option.map_none, Costed.cost_pure]
    omega

end QuiverMutation.Paper

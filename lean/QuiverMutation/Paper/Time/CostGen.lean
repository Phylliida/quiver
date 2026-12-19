import QuiverMutation.Paper.Time.CostRun2

/-!
# Theorem 8.3: step 2, the leaf runs and the component split, for every multiplication bill

PAPH's requirement: the cost of Algorithm 8.1 on a connected quiver and of the component split, for every
monotone multiplication bill `mb`, as explicit expressions in `mb` at explicit bit sizes.

* `abs_le_two_of_psd`: if `S` is positive semidefinite then `|b_ij| ≤ 2` (principal `2 × 2` minors `4 - b_ij²`);
* `betaB_leaf`: then the leaf quivers `B̂_v` of step 2 have `β = 3`;
* `algCB_cost`: Algorithm 8.1 costs at most `psdBill + max (ndBill + (n + 1)R) (n·(ndBill' + (n + 2)R'))`;
  `algCB_cost_indef`: at most `psdBill + ndBill + (n + 1)R` when `S` is indefinite;
* `ndBill_mono_bill`, `psdBill_mono_bill`: the bills are pointwise monotone in `mb`;
* `componentsCB_cost`: on each connected component, at most `g n + n·splitBill n (size β)` for every
  superadditive bound `g` of the connected case.
-/

namespace QuiverMutation.Paper

open Matrix

variable {m : ℕ}

/-! ### Step 2: semidefinite `S` has entries at most `2` -/

/-- The quadratic form at `e_i + c e_j`. -/
lemma quad_single_add {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) (c : ℝ) :
    (Pi.single i 1 + Pi.single j c) ⬝ᵥ (A *ᵥ (Pi.single i 1 + Pi.single j c)) =
      A i i + c * A i j + c * A j i + c * c * A j j := by
  simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_single, single_dotProduct]
  simp only [Pi.smul_apply, col_apply, op_smul_eq_mul, mul_one, one_mul]
  ring

/-- **Step 2**: if `S` is positive semidefinite then `|b_ij| ≤ 2` (its principal `2 × 2` minors are
`4 - b_ij²`; paper, proof of Theorem 8.3). -/
theorem abs_le_two_of_psd {B : Mat (m + 1)} (hB : IsSkew B) (hpsd : PSD.psdQ (m + 1) (smatQ B) = true)
    (i j : Fin (m + 1)) : |B i j| ≤ 2 := by
  by_cases hij : i = j
  · subst hij; rw [show B i i = 0 by have := hB i i; omega]; norm_num
  obtain ⟨-, hsym, hdiag, habs⟩ := text_4_S hB
  have hR : (toReal (Smat B))ᵀ = toReal (Smat B) := by rw [← toReal_transpose, hsym]
  have hq : PSD.QPSD (toReal (Smat B)) := (PSD.qpsd_iff_posSemidef hR).2 ((psd_iff hB).1 hpsd)
  have hs' : Smat B j i = Smat B i j := by simpa [transpose_apply] using congrFun (congrFun hsym i) j
  have e := fun c => quad_single_add (toReal (Smat B)) i j c
  have h1 := hq (Pi.single i 1 + Pi.single j 1)
  have h2 := hq (Pi.single i 1 + Pi.single j (-1))
  rw [e] at h1 h2
  simp only [toReal, map_apply, Int.coe_castRingHom, hdiag, hs'] at h1 h2
  have k1 : -2 ≤ Smat B i j := by
    have : (-2 : ℝ) ≤ (Smat B i j : ℝ) := by push_cast at h1; linarith
    exact_mod_cast this
  have k2 : Smat B i j ≤ 2 := by
    have : (Smat B i j : ℝ) ≤ 2 := by push_cast at h2; linarith
    exact_mod_cast this
  rw [← habs i j hij, abs_le]; exact ⟨k1, k2⟩

/-- `psdQ` fails when `S` is indefinite. -/
lemma psdQ_false_of_indef {B : Mat (m + 1)} (hB : IsSkew B) (h : Indefinite (Smat B)) :
    PSD.psdQ (m + 1) (smatQ B) = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨-, hsym, -, -⟩ := text_4_S hB
  have hR : (toReal (Smat B))ᵀ = toReal (Smat B) := by rw [← toReal_transpose, hsym]
  have hq : PSD.QPSD (toReal (Smat B)) := (PSD.qpsd_iff_posSemidef hR).2 ((psd_iff hB).1 hc)
  obtain ⟨⟨x, hx⟩, -⟩ := h
  exact absurd (hq x) (not_le.2 hx)

/-- **The leaf quivers of step 2 have `β = 3`** when `|b_ij| ≤ 2`. -/
theorem betaB_leaf {n : ℕ} {B : Mat n} (h : ∀ i j, |B i j| ≤ 2) (v : Fin n) : betaB (leaf B v) = 3 := by
  have hle : ∀ i j, (leaf B v i j).natAbs ≤ 3 := by
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [leaf, leafExt]
    · simp only [leaf, leafExt, Fin.cases_zero, Fin.cases_succ]; split_ifs <;> simp
    · simp only [leaf, leafExt, Fin.cases_zero, Fin.cases_succ]; split_ifs <;> simp
    · simp only [leaf, leafExt, Fin.cases_succ]; have := h a b; rw [abs_le] at this; omega
  have hge : 3 ≤ (leaf B v 0 v.succ).natAbs := by simp [leaf, leafExt]
  unfold betaB
  have hs : (Finset.univ.sup fun p : Fin (n + 1) × Fin (n + 1) => (leaf B v p.1 p.2).natAbs) = 3 :=
    le_antisymm (Finset.sup_le fun p _ => hle p.1 p.2)
      (hge.trans (Finset.le_sup (f := fun p : Fin (n + 1) × Fin (n + 1) => (leaf B v p.1 p.2).natAbs)
        (Finset.mem_univ (0, v.succ))))
  rw [hs]; rfl

/-- A block of a quiver has no larger `β`. -/
lemma betaB_subM_le {n : ℕ} (B : Mat n) (C : Finset (Fin n)) : betaB (Comp.subM B C) ≤ betaB B := by
  unfold betaB
  refine max_le_max le_rfl (Finset.sup_le fun p _ => ?_)
  exact Finset.le_sup (f := fun p : Fin n × Fin n => (B p.1 p.2).natAbs)
    (Finset.mem_univ (Comp.emb C p.1, Comp.emb C p.2))

/-! ### Algorithm 8.1 on a connected quiver, every bill -/

/-- **Cost of Algorithm 8.1 on a connected quiver, every monotone bill `mb`** (leaf driver): the semidefiniteness
test, then either the `n` leaf runs (each on `n + 1` vertices with `β = 3`, rows costing `≤ R'`) or one run on `B`
(rows costing `≤ R`). -/
theorem algCB_cost {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) (row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool)
    {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m) {R R' : ℕ}
    (hrow : ∀ (U : Mat (m + 1)) (w : Vec (m + 1)), IsUnitri U → (∀ i j, i ≠ j → |U i j| ≤ betaB B) →
      (∀ ℓ, w ℓ ≠ 0) → (∀ ℓ, (w ℓ).natAbs ≤ 2 * Hn (m + 1) (betaB B) ^ (4 * (m + 1) + 6)) → (row U w).cost ≤ R)
    (hrow' : ∀ (U : Mat (m + 2)) (w : Vec (m + 2)), IsUnitri U → (∀ i j, i ≠ j → |U i j| ≤ 3) →
      (∀ ℓ, w ℓ ≠ 0) → (∀ ℓ, (w ℓ).natAbs ≤ 2 * Hn (m + 2) 3 ^ (4 * (m + 2) + 6)) → (row U w).cost ≤ R') :
    (algCB mb row B).cost ≤ psdBill mb (m + 1) (sB' B) +
      max (ndBill mb (m + 1) (betaB B) + (m + 2) * R) ((m + 1) * (ndBill mb (m + 2) 3 + (m + 3) * R')) := by
  unfold algCB
  simp only [Costed.cost_bind, cost_tick]
  split_ifs with hp
  · refine Nat.add_le_add_left (le_trans ?_ (le_max_right _ _)) _
    rw [anyCo_cost]
    have hv : ∀ v : Fin (m + 1), (runCB mb row (leaf B v)).cost ≤ ndBill mb (m + 2) 3 + (m + 3) * R' := by
      intro v
      have h3 := betaB_leaf (abs_le_two_of_psd hb hp) v
      have hc := runCB_cost (B := leaf B v) hmb row (Leaf.isSkew_leafExt hb _) ((lemma_7_1_c hb v).2 co) (by omega : 1 ≤ m + 1)
        (R := R') (fun U w hU hUβ hw hwb => hrow' U w hU
          (fun i j hij => by have := hUβ i j hij; rw [h3] at this; exact_mod_cast this) hw
          (fun ℓ => by have := hwb ℓ; rw [h3] at this; exact this))
      rw [h3] at hc; exact hc
    have := List.sum_le_card_nsmul ((List.finRange (m + 1)).map fun v => (runCB mb row (leaf B v)).cost)
      (ndBill mb (m + 2) 3 + (m + 3) * R') (fun x hx => by
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx; exact hv v)
    simpa using this
  · exact Nat.add_le_add_left ((runCB_cost hmb row hb co hm hrow).trans (le_max_left _ _)) _

/-- **Cost of Algorithm 8.1 when `S` is indefinite, every monotone bill**: the test and one run. -/
theorem algCB_cost_indef {mb : ℕ → ℕ → ℕ} (hmb : MonoBill mb) (row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool)
    {B : Mat (m + 1)} (hb : IsSkew B) (co : IsConnected B) (hm : 1 ≤ m) (hS : Indefinite (Smat B)) {R : ℕ}
    (hrow : ∀ (U : Mat (m + 1)) (w : Vec (m + 1)), IsUnitri U → (∀ i j, i ≠ j → |U i j| ≤ betaB B) →
      (∀ ℓ, w ℓ ≠ 0) → (∀ ℓ, (w ℓ).natAbs ≤ 2 * Hn (m + 1) (betaB B) ^ (4 * (m + 1) + 6)) → (row U w).cost ≤ R) :
    (algCB mb row B).cost ≤ psdBill mb (m + 1) (sB' B) + (ndBill mb (m + 1) (betaB B) + (m + 2) * R) := by
  unfold algCB
  simp only [Costed.cost_bind, cost_tick, psdQ_false_of_indef hb hS, Bool.false_eq_true, if_false]
  exact Nat.add_le_add_left (runCB_cost hmb row hb co hm hrow) _

/-- **The bills are pointwise monotone in the multiplication bill** (for transferring the schoolbook bounds to
other bills): steps 1 and 3–5. -/
theorem ndBill_mono_bill {mb mb' : ℕ → ℕ → ℕ} (h : ∀ a b, mb a b ≤ mb' a b) (n β : ℕ) :
    ndBill mb n β ≤ ndBill mb' n β := by
  unfold ndBill fBill precBill rootBill adjBill orderBill detCheckBill step5Bill trialBill sturmBill vatBill
    hvalBill hvalStep derivBill nextRemBill elimBill opB
  gcongr <;> apply h

/-- Step 2's test, pointwise monotone in the bill. -/
theorem psdBill_mono_bill {mb mb' : ℕ → ℕ → ℕ} (h : ∀ a b, mb a b ≤ mb' a b) (n s : ℕ) :
    psdBill mb n s ≤ psdBill mb' n s := by
  unfold psdBill elimBill opB
  gcongr; apply h

/-! ### The component split, every bill -/

lemma splitBill_mono {a a' s s' : ℕ} (ha : a ≤ a') (hs : s ≤ s') : splitBill a s ≤ splitBill a' s' := by
  unfold splitBill
  have := Nat.pow_le_pow_left ha 3
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ha 2)) (Nat.add_le_add_right hs 1)
  omega

/-- The connected case on `k` vertices (`k ≤ 1`: free), for a bound `g` of the case `k ≥ 2`. -/
lemma algConnCB_cost {mb : ℕ → ℕ → ℕ} (row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool) {N β : ℕ} {g : ℕ → ℕ}
    (hconn : ∀ (k : ℕ) (B' : Mat (k + 2)), k + 2 ≤ N → IsSkew B' → IsConnected B' → betaB B' ≤ β →
      (algCB mb row B').cost ≤ g (k + 2)) :
    ∀ {k : ℕ} (B' : Mat k), k ≤ N → IsSkew B' → IsConnected B' → betaB B' ≤ β → (algConnCB mb row B').cost ≤ g k
  | 0, _, _, _, _, _ => Nat.zero_le _
  | 1, _, _, _, _, _ => Nat.zero_le _
  | k + 2, B', hk, hs, hc, hβ => hconn k B' hk hs hc hβ

/-- **Cost of the component split, every bill**: if Algorithm 8.1 costs at most `g k` on connected quivers with
`2 ≤ k ≤ N` vertices and `β` bounded by `β`, with `g` superadditive, then deciding every component of a quiver on
`n ≤ N` vertices costs at most `g n + n·splitBill n (size β)`. -/
theorem componentsCB_cost {mb : ℕ → ℕ → ℕ} (row : ∀ {k : ℕ}, Mat k → Vec k → Costed Bool) {N β : ℕ}
    {g : ℕ → ℕ} (hg : ∀ a b, g a + g b ≤ g (a + b))
    (hconn : ∀ (k : ℕ) (B' : Mat (k + 2)), k + 2 ≤ N → IsSkew B' → IsConnected B' → betaB B' ≤ β →
      (algCB mb row B').cost ≤ g (k + 2)) :
    ∀ (n : ℕ) (B : Mat n), n ≤ N → IsSkew B → betaB B ≤ β →
      (componentsCB mb row n B).cost ≤ g n + n * splitBill n (Nat.size β) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hN hB hβ
  cases n with
  | zero => rw [componentsCB]; exact Nat.zero_le _
  | succ n =>
    rw [componentsCB]
    simp only [Costed.cost_bind, cost_tick]
    set C := Comp.closure B 0
    have hlen : (Comp.vlist C).length + (Comp.vlist Cᶜ).length = n + 1 := by
      rw [Comp.length_vlist, Comp.length_vlist, Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_univ C; simp only [Fintype.card_fin] at this; omega
    have hlt : (Comp.vlist Cᶜ).length < n + 1 := Comp.length_compl_lt B
    have h1 : (algConnCB mb row (Comp.subM B C)).cost ≤ g (Comp.vlist C).length :=
      algConnCB_cost row hconn _ (by omega) (Comp.subM_skew hB _) (Comp.isConnected_subM_closure hB 0)
        ((betaB_subM_le B C).trans hβ)
    have h2 : (if (algConnCB mb row (Comp.subM B C)).val = true then
        componentsCB mb row _ (Comp.subM B Cᶜ) else pure false).cost ≤
        g (Comp.vlist Cᶜ).length + (Comp.vlist Cᶜ).length * splitBill (Comp.vlist Cᶜ).length (Nat.size β) := by
      split_ifs
      · exact ih _ hlt _ (by omega) (Comp.subM_skew hB _) ((betaB_subM_le B Cᶜ).trans hβ)
      · exact Nat.zero_le _
    have h3 := hg (Comp.vlist C).length (Comp.vlist Cᶜ).length
    rw [hlen] at h3
    have h4 : splitBill (n + 1) (sB' B) ≤ splitBill (n + 1) (Nat.size β) :=
      splitBill_mono le_rfl (Nat.size_le_size hβ)
    have h5 : (Comp.vlist Cᶜ).length * splitBill (Comp.vlist Cᶜ).length (Nat.size β) ≤
        n * splitBill (n + 1) (Nat.size β) :=
      Nat.mul_le_mul (by omega) (splitBill_mono (by omega) le_rfl)
    have h6 : (n + 1) * splitBill (n + 1) (Nat.size β) = n * splitBill (n + 1) (Nat.size β) +
        splitBill (n + 1) (Nat.size β) := by ring
    omega

end QuiverMutation.Paper

import QuiverMutation.SkewUG.MComplete4S
import QuiverMutation.Affine.CostF

/-!
# The cost of the symmetrizable fueled affine macro: the pieces (SKEWAFF2)

Template: `Affine/Cost.lean`, `Affine/CostF.lean`. Unit-cost model as in `RootTestCostS.lean`; oracle calls on
vectors with entries `≤ V` cost `≤ Co` (`hO`). Within the budget (`Affine.WB`: the vectors other than `y` are the
input's, the `y`-vector has entries `≤ E (1 + (2^X − bud))`) every queried vector has entries `≤ VwS n a W`,
`W = E (2^X + 1)`.

* `abs_copG_le`: `|⟨u^∨, x⟩| ≤ 2 |(u, x)|`;
* `cost_tposCS_small`, `cost_flagCS_small`; `WB.fireS`, `WB.stateOfS`;
* `cost_simPBS_le`, `cost_flagXS_le`, `cost_bisectS_le`, `cost_blockBS_le`.
-/

namespace QuiverMutation

namespace SkewUG

open Matrix Accel UGFinite Affine

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-- The cost of the T-test. -/
def cTpS (n Co : ℕ) : ℕ := 4 * n * n * n + n * (Co + 2 * n)

/-- The cost of the flag test. -/
def cFlS (n Co : ℕ) : ℕ := cTpS n Co + Co

/-- The bound on queried vectors from states with entries `≤ W`. -/
def VwS (n a W : ℕ) : ℕ := 2 * (n * n * a * W * W) * W + W

lemma abs_ediv_le (x z : ℤ) : |x / z| ≤ |x| := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast Int.natAbs_ediv_le_natAbs x z

lemma abs_copG_le {G : Mat n} {a : ℕ} (hG : ∀ i j, |G i j| ≤ (a : ℤ)) {W : ℕ} {u x : Vec n}
    (hu : SmallV W u) (hx : SmallV W x) : |copG G u x| ≤ ((2 * (n * n * a * W * W) : ℕ) : ℤ) := by
  unfold copG
  refine (abs_ediv_le _ _).trans ?_
  rw [abs_mul, abs_two]
  have := bil_abs_le' hG hu hx
  push_cast at this ⊢
  linarith

section Oracle

variable (G : Mat n) (O : RawO n) (S : Finset (Fin n)) (y : Fin n) {Co V a : ℕ}
  (hO : ∀ v : Vec n, SmallV V v → (O.lin v).cost ≤ Co) (hG : ∀ i j, |G i j| ≤ (a : ℤ))

include hO hG

lemma cost_tposCS_small {W : ℕ} {Γ : Fin n → Vec n} (hW : ∀ i, SmallV W (Γ i)) (hV : VwS n a W ≤ V) :
    (tposCS G O S y Γ).cost ≤ cTpS n Co := by
  unfold tposCS cTpS
  simp only [Costed.cost_bind, cost_tick]
  split_ifs
  · simp
  · have hlen : ((List.finRange n).filter fun σ => decide (σ ∈ S ∧ 0 < posS G Γ y σ)).length ≤ n :=
      (List.length_filter_le _ _).trans (by simp)
    have := anyC_cost_le ((List.finRange n).filter fun σ => decide (σ ∈ S ∧ 0 < posS G Γ y σ))
      (fun σ => do
        let s ← O.lin (posS G Γ y σ • Γ σ - Γ y)
        tick (2 * n)
        pure (decide (s ≠ SignType.neg))) (c := Co + 2 * n) (fun σ => by
      simp only [Costed.cost_bind, Costed.cost_pure, cost_tick]
      have hq : SmallV V (posS G Γ y σ • Γ σ - Γ y) := by
        intro j
        have hb := abs_copG_le hG (hW σ) (hW y)
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : |posS G Γ y σ * Γ σ j| ≤ ((2 * (n * n * a * W * W) : ℕ) : ℤ) * W := by
          rw [abs_mul]; exact mul_le_mul hb (hW σ j) (abs_nonneg _) (by positivity)
        have h2 := hW y j
        have h3 : ((2 * (n * n * a * W * W) : ℕ) : ℤ) * W + W ≤ (V : ℤ) := by
          have : (VwS n a W : ℤ) ≤ V := by exact_mod_cast hV
          unfold VwS at this; push_cast at this ⊢; linarith
        calc |posS G Γ y σ * Γ σ j - Γ y j| ≤ |posS G Γ y σ * Γ σ j| + |Γ y j| := abs_sub _ _
          _ ≤ _ := by linarith
      have := hO _ hq; omega)
    have h2 := Nat.mul_le_mul_right (Co + 2 * n) hlen
    omega

lemma cost_flagCS_small {W : ℕ} {Γ : Fin n → Vec n} (hW : ∀ i, SmallV W (Γ i)) (hV : VwS n a W ≤ V) :
    (flagCS G O S y Γ).cost ≤ cFlS n Co := by
  unfold flagCS cFlS
  simp only [Costed.cost_bind, Costed.cost_pure]
  have h1 := cost_tposCS_small G O S y hO hG hW hV
  have h2 := hO (Γ y) (fun j => (hW y j).trans (by
    have : W ≤ VwS n a W := Nat.le_add_left _ _
    exact_mod_cast this.trans hV))
  omega

end Oracle

/-! ### The budget invariant for symmetrizable firings -/

section WBS

variable {G : Mat n} {y : Fin n} {Γin : Fin n → Vec n} {E X : ℕ} (hin : ∀ i, SmallV E (Γin i))
include hin

lemma WB.fireS {Γ : Fin n → Vec n} {bud : ℕ} (h : WB y Γin E X Γ bud) {σ : Fin n} (hσ : σ ≠ y)
    (hpos : 0 < posS G Γ y σ) (hp : (posS G Γ y σ).toNat ≤ bud) :
    WB y Γin E X (fireAtS G Γ y σ) (bud - (posS G Γ y σ).toNat) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi => by rw [fireAtS_ne hi]; exact h1 i hi, by omega, fun j => ?_⟩
  rw [fireAtS_self]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hσE := hin σ j
  rw [← h1 σ hσ] at hσE
  set k := (posS G Γ y σ).toNat with hk
  have hkz : (k : ℤ) = posS G Γ y σ := Int.toNat_of_nonneg hpos.le
  have hnat : E * (1 + (2 ^ X - bud)) + k * E = E * (1 + (2 ^ X - (bud - k))) := by
    have e : 2 ^ X - (bud - k) = (2 ^ X - bud) + k := by omega
    rw [e]; ring
  calc |Γ y j - posS G Γ y σ * Γ σ j| ≤ |Γ y j| + |posS G Γ y σ * Γ σ j| := abs_sub _ _
    _ ≤ ((E * (1 + (2 ^ X - bud)) : ℕ) : ℤ) + k * E := by
        rw [abs_mul, ← hkz, abs_of_nonneg (by positivity : (0 : ℤ) ≤ k)]
        exact add_le_add (h3 j) (mul_le_mul_of_nonneg_left hσE (by positivity))
    _ = ((E * (1 + (2 ^ X - (bud - k))) : ℕ) : ℤ) := by rw [← hnat]; push_cast; ring

lemma WB.stateOfS {Γ : Fin n → Vec n} {bud : ℕ} (h : WB y Γin E X Γ bud) {cs : List (Fin n)}
    (hcs : ∀ a, cs.get a ≠ y) {T : Fin cs.length → ℤ} (hT : firedSumS T ≤ bud) :
    WB y Γin E X (stateOfS Γ y cs T) (bud - firedSumS T) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi => by unfold SkewUG.stateOfS; rw [Function.update_of_ne hi]; exact h1 i hi, by omega,
    fun j => ?_⟩
  unfold SkewUG.stateOfS
  rw [Function.update_self]
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : |∑ a, T a * Γ (cs.get a) j| ≤ (firedSumS T : ℤ) * E := by
    calc |∑ a, T a * Γ (cs.get a) j| ≤ ∑ a, |T a * Γ (cs.get a) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, |T a| * E := Finset.sum_le_sum fun a _ => by
          rw [abs_mul, h1 _ (hcs a)]; exact mul_le_mul_of_nonneg_left (hin _ j) (abs_nonneg _)
      _ = (firedSumS T : ℤ) * E := by
          rw [← Finset.sum_mul]; unfold firedSumS; push_cast; rfl
  have hnat : E * (1 + (2 ^ X - bud)) + firedSumS T * E = E * (1 + (2 ^ X - (bud - firedSumS T))) := by
    have e : 2 ^ X - (bud - firedSumS T) = (2 ^ X - bud) + firedSumS T := by omega
    rw [e]; ring
  calc |Γ y j - ∑ a, T a * Γ (cs.get a) j| ≤ |Γ y j| + |∑ a, T a * Γ (cs.get a) j| := abs_sub _ _
    _ ≤ ((E * (1 + (2 ^ X - bud)) : ℕ) : ℤ) + (firedSumS T : ℤ) * E := add_le_add (h3 j) hsum
    _ = ((E * (1 + (2 ^ X - (bud - firedSumS T))) : ℕ) : ℤ) := by rw [← hnat]; push_cast; ring

end WBS


/-! ### The pieces -/

lemma cost_bisectS_le {α : Type} (ra : ℚ → Option α) (rc : ℕ) (fl : α → Costed Bool) {cf : ℕ}
    (hfl : ∀ X, (fl X).cost ≤ cf) : ∀ k tL XL tR, (bisectS ra rc fl k tL XL tR).cost ≤ k * (rc + 4 + cf) := by
  intro k
  induction k with
  | zero => intros; simp [bisectS]
  | succ k ih =>
    intro tL XL tR
    simp only [bisectS, Costed.cost_bind, cost_tick]
    rcases hra : ra ((tL + tR) / 2) with _ | Xm
    · simp only [Costed.cost_pure]; nlinarith
    · simp only [Costed.cost_bind]
      have h1 := hfl Xm
      split_ifs
      · have := ih tL XL ((tL + tR) / 2); nlinarith
      · have := ih ((tL + tR) / 2) Xm tR; nlinarith

section Costs

variable (G : Mat n) (O : RawO n) (S : Finset (Fin n)) (y : Fin n) {Co a : ℕ} {Γin : Fin n → Vec n} {E X : ℕ}
  (hO : ∀ v : Vec n, SmallV (VwS n a (E * (2 ^ X + 1))) v → (O.lin v).cost ≤ Co)
  (hG : ∀ i j, |G i j| ≤ (a : ℤ)) (hin : ∀ i, SmallV E (Γin i))

include hO hG hin

lemma cost_flagCS_WB {Γ : Fin n → Vec n} {bud : ℕ} (hW : WB y Γin E X Γ bud) :
    (flagCS G O S y Γ).cost ≤ cFlS n Co :=
  cost_flagCS_small G O S y hO hG (WB.small y hin hW) le_rfl

lemma cost_simPBS_le (P : Finset (Fin n)) (hPy : ∀ σ ∈ P, σ ≠ y) :
    ∀ (F b : ℕ) (Γ : Fin n → Vec n), WB y Γin E X Γ b →
      (simPBS G O S y P F b Γ).cost ≤ F * (cTpS n Co + 4 * n * n * n + 4) := by
  intro F
  induction F with
  | zero => intros; simp [simPBS]
  | succ F ih =>
    intro b Γ hW
    have h1 := cost_tposCS_small G O S y hO hG (WB.small y hin hW) le_rfl
    simp only [simPBS, Costed.cost_bind]
    rw [show (F + 1) * (cTpS n Co + 4 * n * n * n + 4) = F * (cTpS n Co + 4 * n * n * n + 4) +
      (cTpS n Co + 4 * n * n * n + 4) by ring]
    rcases ht : (tposCS G O S y Γ).val with _ | _
    · simp only [Bool.false_eq_true, if_false]
      rcases hs : selCS G y P Γ with _ | σ
      · simp only [Costed.cost_pure]; omega
      · obtain ⟨hσ, hp⟩ := selCS_some hs
        simp only [Costed.cost_bind, cost_tick]
        by_cases hb : (posS G Γ y σ).toNat ≤ b
        · rw [if_pos hb]
          have := ih _ _ (WB.fireS hin hW (hPy σ hσ) hp hb)
          omega
        · rw [if_neg hb]; simp only [Costed.cost_pure]; omega
    · simp only [if_true, Costed.cost_pure]; omega

lemma cost_flagXS_le {Γ : Fin n → Vec n} {bud : ℕ} (hW : WB y Γin E X Γ bud) {cs : List (Fin n)}
    (hcs : ∀ a, cs.get a ≠ y) (T : Fin cs.length → ℤ) :
    (flagXS G O S y bud Γ cs T).cost ≤ 2 * cs.length + 2 + cFlS n Co := by
  unfold flagXS
  simp only [Costed.cost_bind, cost_tick]
  split_ifs with hT
  · have := cost_flagCS_WB G O S y hO hG hin (WB.stateOfS hin hW hcs hT); omega
  · simp

lemma cost_blockBS_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin n) (hc : ∀ a, c a ≠ y) :
    ∀ (f : ℕ) (ph βh : Fin m → ℤ) (Γc : Fin n → Vec n) (rem used : ℕ), (WB y Γin E X Γc rem ∨ rem = 0) →
      (blockBS G O S y M c ph βh Γc rem used f).cost ≤ f * (4 * n * n + 8 * m + 8 + cFlS n Co) := by
  intro f
  induction f with
  | zero => intros; simp [blockBS]
  | succ f ih =>
    intro ph βh Γc rem used hW
    simp only [blockBS]
    rw [show (f + 1) * (4 * n * n + 8 * m + 8 + cFlS n Co) = f * (4 * n * n + 8 * m + 8 + cFlS n Co) +
      (4 * n * n + 8 * m + 8 + cFlS n Co) by ring]
    split
    · simp
    · rename_i a _
      simp only [Costed.cost_bind, cost_tick]
      by_cases hv : 0 < posS G Γc y (c a) ∧ (posS G Γc y (c a)).toNat ≤ rem
      · rw [if_pos hv]
        have hW' : WB y Γin E X Γc rem := by
          rcases hW with h | h
          · exact h
          · exfalso; have := hv.1; have := hv.2; omega
        have hW2 := WB.fireS hin hW' (hc a) hv.1 hv.2
        have h1 := cost_flagCS_WB G O S y hO hG hin hW2
        simp only [Costed.cost_bind]
        split_ifs
        · simp only [Costed.cost_pure]; omega
        · have := ih (fireG M ph a) (fireG M βh a) (fireAtS G Γc y (c a)) (rem - (posS G Γc y (c a)).toNat)
            (used + (posS G Γc y (c a)).toNat) (Or.inl hW2)
          omega
      · rw [if_neg hv]; simp only [Costed.cost_pure]; omega

omit hO hG hin in
/-- The flag test of a compressed word (the local function of `fastCore`). -/
def flOfS (bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n) (W : Fin (cs.length - 1) → List (Fin cs.length))
    (p : Fin cs.length → ℤ) : CW cs.length → Costed Bool := fun Xc =>
  match pushW (compRS G Γ cs) W Xc p with
  | none => pure true
  | some r => flagXS G O S y bud Γ cs r.1

omit hO hG hin in
/-- The final block of `fastCore` from the left end `XL` of the bisection. -/
def tailOfS (bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n) (W : Fin (cs.length - 1) → List (Fin cs.length))
    (b p δ : Fin cs.length → ℤ) (XL : CW cs.length) (tR : ℚ) : Costed (Option ((Fin n → Vec n) × ℕ)) :=
  match pushW (compRS G Γ cs) W XL p, pushW (compRS G Γ cs) W XL (famP p b δ tR),
      pushW (compRS G Γ cs) W XL (fun j => -b j) with
  | some rL, some rP, some rB =>
    blockBS G O S y (compRS G Γ cs).transpose cs.get rP.2 rB.2 (stateOfS Γ y cs rL.1)
      (bud - firedSumS rL.1) (firedSumS rL.1) ((cs.length + 1) ^ 10 + 1)
  | _, _, _ => pure none

omit hO hG hin in
lemma fastCore_eq (bud : ℕ) (cs : List (Fin n)) (Γ : Fin n → Vec n)
    (W : Fin (cs.length - 1) → List (Fin cs.length)) (kk : Fin (cs.length - 1) → ℤ) (b p δ : Fin cs.length → ℤ)
    (cvS : Fin (cs.length - 1) → ℚ) (fuel : ℕ) (U : ℚ) :
    fastCore G O S y bud cs Γ W kk b p δ cvS fuel U =
      (do
        tick (rcS n)
        match raWS (compRS G Γ cs) W kk cvS b p δ fuel U with
        | none => pure none
        | some XU => do
          let fU ← flOfS G O S y bud cs Γ W p XU
          if !fU then
            pure (match pushW (compRS G Γ cs) W XU p with
              | some r => if decide (lev p δ < 0 ∧ ∀ a, r.2 a ≤ 0) then some (stateOfS Γ y cs r.1, firedSumS r.1)
                else none
              | none => none)
          else do
            let r ← bisectS (raWS (compRS G Γ cs) W kk cvS b p δ fuel) (rcS n) (flOfS G O S y bud cs Γ W p)
              (bisectLenS U (sepBoundS p b δ)) 0 CW.one U
            match r with
            | none => pure none
            | some (_, XL, tR) => tailOfS G O S y bud cs Γ W b p δ XL tR) := by
  unfold fastCore flOfS tailOfS
  rfl

/-- The cost bound of the core of the fast path, given a bound `k` on the bisection length. -/
def cCoreS (n m k Co : ℕ) : ℕ :=
  rcS n + (2 * m + 2 + cFlS n Co) + k * (rcS n + 4 + (2 * m + 2 + cFlS n Co)) +
    ((m + 1) ^ 10 + 1) * (4 * n * n + 8 * m + 8 + cFlS n Co)

lemma cost_fastCore_le {bud : ℕ} {cs : List (Fin n)} {Γ : Fin n → Vec n} (hW : WB y Γin E X Γ bud)
    (hcs : ∀ a, cs.get a ≠ y) (W : Fin (cs.length - 1) → List (Fin cs.length)) (kk : Fin (cs.length - 1) → ℤ)
    (b p δ : Fin cs.length → ℤ) (cvS : Fin (cs.length - 1) → ℚ) (fuel : ℕ) (U : ℚ) {k : ℕ}
    (hk : bisectLenS U (sepBoundS p b δ) ≤ k) :
    (fastCore G O S y bud cs Γ W kk b p δ cvS fuel U).cost ≤ cCoreS n cs.length k Co := by
  have hfl : ∀ Xc, (flOfS G O S y bud cs Γ W p Xc).cost ≤ 2 * cs.length + 2 + cFlS n Co := by
    intro Xc
    unfold flOfS
    split
    · simp
    · exact cost_flagXS_le G O S y hO hG hin hW hcs _
  have htail : ∀ XL tR, (tailOfS G O S y bud cs Γ W b p δ XL tR).cost ≤
      ((cs.length + 1) ^ 10 + 1) * (4 * n * n + 8 * cs.length + 8 + cFlS n Co) := by
    intro XL tR
    unfold tailOfS
    split
    · rename_i rL rP rB _ _ _
      exact cost_blockBS_le G O S y hO hG hin (compRS G Γ cs).transpose cs.get hcs
        ((cs.length + 1) ^ 10 + 1) _ _ _ _ _ (by
          by_cases hT : firedSumS rL.1 ≤ bud
          · exact Or.inl (WB.stateOfS hin hW hcs hT)
          · right; omega)
    · simp
  rw [fastCore_eq]
  unfold cCoreS
  simp only [Costed.cost_bind, cost_tick]
  rcases hU : raWS (compRS G Γ cs) W kk cvS b p δ fuel U with _ | XU
  · simp only [Costed.cost_pure]; omega
  simp only [Costed.cost_bind]
  have h1 := hfl XU
  split_ifs
  · simp only [Costed.cost_pure]; omega
  simp only [Costed.cost_bind]
  have h2 := cost_bisectS_le (raWS (compRS G Γ cs) W kk cvS b p δ fuel) (rcS n) _ hfl
    (bisectLenS U (sepBoundS p b δ)) 0 CW.one U
  have h2' : bisectLenS U (sepBoundS p b δ) * (rcS n + 4 + (2 * cs.length + 2 + cFlS n Co)) ≤
      k * (rcS n + 4 + (2 * cs.length + 2 + cFlS n Co)) := Nat.mul_le_mul_right _ hk
  generalize (bisectS (raWS (compRS G Γ cs) W kk cvS b p δ fuel) (rcS n) (flOfS G O S y bud cs Γ W p)
    (bisectLenS U (sepBoundS p b δ)) 0 CW.one U).val = rb
  rcases rb with _ | ⟨tL, XL, tR⟩
  · simp only [Costed.cost_pure]; omega
  · have := htail XL tR
    simp only
    omega

end Costs

end SkewUG

end QuiverMutation

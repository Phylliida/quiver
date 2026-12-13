import QuiverMutation.SimpleDesc.Basic

/-!
# SDESC: invariants of one step

`SDESC-PROOF.md` §1 (Lemma 1.1) and the search facts used everywhere:

* `stepZ_some`, `searchLoop_induct`: one addition of the search, and invariants of the loop;
* `search_spec`: a successful search returns a nonnegative `z` of norm `2`, supported on eligible labels, with
  `(z, e_x) = −2` and `(e_x + z, e_j) ≤ 0` for eligible `j`;
* `pr_beta_self`: `(β, β) = 2`; `diag_step`: the unit diagonal of `E` is preserved.
-/

namespace QuiverMutation.SimpleDesc

open Matrix

variable {n : ℕ} {κ : Cfg}

/-- Unit diagonal of the Euler matrix. -/
def UnitDiag (E : Mat n) : Prop := ∀ j, E j j = 1

lemma symA_diag {E : Mat n} (hE : UnitDiag E) (j : Fin n) : symA E j j = 2 := by
  simp [symA, hE j]

lemma vecMul_symA (E : Mat n) (z : Vec n) (j : Fin n) : (z ᵥ* symA E) j = pr E z (ev j) :=
  (pr_ev_right E z j).symm

lemma pr_ev_self {E : Mat n} (hE : UnitDiag E) (j : Fin n) : pr E (ev j) (ev j) = 2 := by
  rw [pr_ev_ev, symA_diag hE]

/-! ### The search -/

lemma stepZ_some {A : Mat n} {V : Fin n → Bool} {i : Fin n} {z z' : Vec n}
    (hs : stepZ A V i z = some z') :
    ∃ j, V j = true ∧ (z ᵥ* A) j = -1 ∧ z' = z + ev j ∧ ∀ j', V j' = true → -1 ≤ (z ᵥ* A) j' := by
  unfold stepZ at hs
  simp only at hs
  split_ifs at hs with hc
  simp only [Option.some.injEq] at hs
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, forall_const, List.any_eq_true, true_and] at hc
  obtain ⟨hall, j₁, hj₁V, hj₁⟩ := hc
  have hmin : ∀ j', V j' = true → -1 ≤ (z ᵥ* A) j' := fun j' hj' => by
    rcases hall j' with h | h
    · rw [hj'] at h; exact absurd h (by simp)
    · exact h
  rcases hf : (List.finRange n).find? (fun j => V j && decide (j ≠ i) && decide ((z ᵥ* A) j = -1)) with
    _ | j
  · rw [hf] at hs
    simp only [Option.getD_none] at hs
    have hj₁i : j₁ = i := by
      by_contra hne
      have := List.find?_eq_none.1 hf j₁ (List.mem_finRange _)
      simp [hj₁V, hne, hj₁] at this
    subst hj₁i
    exact ⟨j₁, hj₁V, hj₁, hs.symm, hmin⟩
  · rw [hf] at hs
    simp only [Option.getD_some] at hs
    have := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨j, this.1.1, this.2, hs.symm, hmin⟩

lemma searchLoop_induct (A : Mat n) (V : Fin n → Bool) (i : Fin n) (P : Vec n → Prop)
    (hstep : ∀ z z', P z → stepZ A V i z = some z' → P z') :
    ∀ k z, P z → P (searchLoop A V i k z)
  | 0, z, hz => hz
  | k + 1, z, hz => by
    simp only [searchLoop]
    rcases hs : stepZ A V i z with _ | z'
    · exact hz
    · exact searchLoop_induct A V i P hstep k z' (hstep z z' hz hs)

/-- The loop invariant: norm `2`, nonnegative, supported on `V`. -/
def ZInv (E : Mat n) (V : Fin n → Bool) (z : Vec n) : Prop :=
  pr E z z = 2 ∧ (∀ c, 0 ≤ z c) ∧ ∀ c, V c = false → z c = 0

lemma zinv_ev {E : Mat n} (hE : UnitDiag E) {V : Fin n → Bool} {j : Fin n} (hj : V j = true) :
    ZInv E V (ev j) := by
  refine ⟨pr_ev_self hE j, fun c => ?_, fun c hc => ?_⟩
  · by_cases h : c = j <;> simp [ev, Pi.single_apply, h]
  · have : c ≠ j := by rintro rfl; rw [hj] at hc; exact absurd hc (by simp)
    simp [ev, Pi.single_apply, this]

lemma zinv_step {E : Mat n} (hE : UnitDiag E) {V : Fin n → Bool} {i : Fin n} {z z' : Vec n}
    (hz : ZInv E V z) (hs : stepZ (symA E) V i z = some z') : ZInv E V z' := by
  obtain ⟨j, hjV, hj, rfl, -⟩ := stepZ_some hs
  rw [vecMul_symA] at hj
  obtain ⟨hn, hnn, hsupp⟩ := hz
  refine ⟨?_, fun c => ?_, fun c hc => ?_⟩
  · rw [pr_add_left, pr_add_right, pr_add_right, pr_symm E (ev j) z, hn, hj, pr_ev_self hE]; norm_num
  · have := hnn c
    have : 0 ≤ ev j c := by by_cases h : c = j <;> simp [ev, Pi.single_apply, h]
    simp only [Pi.add_apply]; omega
  · have hcj : c ≠ j := by rintro rfl; rw [hjV] at hc; exact absurd hc (by simp)
    simp [ev, Pi.single_apply, hcj, hsupp c hc]

/-- **The search** (successful case). -/
lemma search_spec {E : Mat n} (hE : UnitDiag E) {h : Vec n} {x y : Fin n} {z : Vec n}
    (hs : search κ E h x y = some z) :
    elig κ E h x y x = true ∧ ZInv E (elig κ E h x y) z ∧ pr E z (ev x) = -2 ∧
      ∀ j, elig κ E h x y j = true → pr E (ev x + z) (ev j) ≤ 0 := by
  unfold search at hs
  simp only at hs
  split_ifs at hs with hx
  rcases hf : (List.finRange n).find?
      (fun j => elig κ E h x y j && decide (j ≠ x) && decide (symA E x j < 0)) with _ | j₀
  · rw [hf] at hs; simp at hs
  · rw [hf] at hs
    simp only at hs
    split_ifs at hs with hc
    simp only [Option.some.injEq] at hs
    subst hs
    have h0 := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      Bool.or_eq_true, Bool.not_eq_true', forall_const] at hc
    refine ⟨hx, searchLoop_induct _ _ _ (ZInv E (elig κ E h x y))
      (fun z z' hz hz' => zinv_step hE hz hz') _ _ (zinv_ev hE h0.1.1), ?_, fun j hj => ?_⟩
    · rw [← vecMul_symA]; exact hc.1
    · rcases hc.2 j with h1 | h1
      · rw [hj] at h1; exact absurd h1 (by simp)
      · rw [← vecMul_symA, add_comm]; exact h1

/-! ### The pivot root -/

lemma betaOf_none {E : Mat n} {h : Vec n} {x y : Fin n} (hs : search κ E h x y = none) :
    betaOf κ E h x y = ev x := by
  simp [betaOf, kOf, hs]

lemma betaOf_some {E : Mat n} {h : Vec n} {x y : Fin n} {z : Vec n} (hs : search κ E h x y = some z) :
    betaOf κ E h x y = (kOf κ E h x y + 1) • ev x + kOf κ E h x y • z := by
  simp [betaOf, hs]

/-- `(β, β) = 2`. -/
lemma pr_beta_self {E : Mat n} (hE : UnitDiag E) (h : Vec n) (x y : Fin n) :
    pr E (betaOf κ E h x y) (betaOf κ E h x y) = 2 := by
  rcases hs : search κ E h x y with _ | z
  · rw [betaOf_none hs, pr_ev_self hE]
  · obtain ⟨-, ⟨hzz, -, -⟩, hzx, -⟩ := search_spec hE hs
    rw [betaOf_some hs]
    set k := kOf κ E h x y
    simp only [pr_add_left, pr_add_right, pr_smul_left, pr_smul_right, pr_ev_self hE, hzz, hzx,
      pr_symm E (ev x) z]
    ring

/-! ### Step matrices -/

lemma col_colOp (y : Fin n) (c : Vec n) (j : Fin n) : col (colOp y c) j = if j = y then c else ev j := by
  funext r
  by_cases hj : j = y
  · subst hj; simp [col, colOp, updateCol_apply]
  · simp [col, colOp, updateCol_apply, hj, ev, Pi.single_apply, Matrix.one_apply, eq_comm]

lemma col_pdiv (x y : Fin n) (hxy : x ≠ y) (j : ℤ) (s : Fin n) :
    col (pdivMat x y j) s =
      if s = x then (1 + j) • ev x - j • ev y
      else if s = y then (-(j + 2)) • ev x + (j + 1) • ev y else ev s := by
  funext r
  by_cases hx : s = x
  · subst hx; simp [col, pdivMat]
  · by_cases hy : s = y
    · subst hy; simp [col, pdivMat, hx]
    · simp [col, pdivMat, hx, hy, ev, Pi.single_apply, Matrix.one_apply, eq_comm]

lemma unitDiag_congr {E M : Mat n} (hM : ∀ j, pr E (col M j) (col M j) = 2) : UnitDiag (Mᵀ * E * M) := by
  intro j
  have := two_bilE_self E (col M j)
  rw [hM j] at this
  rw [congr_apply]; omega

lemma pr_aOf (E : Mat n) (h : Vec n) (x y : Fin n) : pr E (ev y) (betaOf κ E h x y) = aOf κ E h x y := by
  rw [pr_ev_left]; rfl

/-- The reflected column `e_y − aβ` has norm `2`. -/
lemma pr_refl_self {E : Mat n} (hE : UnitDiag E) (h : Vec n) (x y : Fin n) :
    pr E (ev y - aOf κ E h x y • betaOf κ E h x y) (ev y - aOf κ E h x y • betaOf κ E h x y) = 2 := by
  simp only [pr_sub_left, pr_sub_right, pr_smul_left, pr_smul_right, pr_ev_self hE, pr_beta_self hE,
    pr_aOf, pr_symm E (betaOf κ E h x y) (ev y)]
  ring

lemma choosePair_ne {E : Mat n} {h : Vec n} {x y : Fin n} (hc : choosePair E h = some (x, y)) : x ≠ y := by
  rintro rfl
  rcases (choosePair_spec hc).2.1 with h1 | h1 <;> [exact lt_irrefl _ h1; exact lt_irrefl _ h1.2]

/-- **Lemma 1.1 (unit diagonal).** -/
lemma diag_step {E : Mat n} {h : Vec n} {M : Mat n} (hE : UnitDiag E) (hs : step κ E h = .next M) :
    UnitDiag (Mᵀ * E * M) := by
  unfold step at hs
  rcases hc : choosePair E h with _ | ⟨x, y⟩ <;> rw [hc] at hs
  · exact absurd hs (by simp)
  have hxy := choosePair_ne hc
  simp only at hs
  unfold stepPair at hs
  split_ifs at hs with h1 h2 h3 h4 h5 h6 <;> simp only [Out.next.injEq, reduceCtorEq] at hs <;> subst hs <;>
    apply unitDiag_congr <;> intro s
  · rw [col_pdiv x y hxy]
    have hR : pr E (ev x) (ev y) = 2 := by rw [pr_ev_ev]; exact h1.2
    split_ifs with hx hy
    · simp only [pr_sub_left, pr_sub_right, pr_smul_left, pr_smul_right, pr_ev_self hE, hR,
        pr_symm E (ev y) (ev x)]; ring
    · simp only [pr_add_left, pr_add_right, pr_smul_left, pr_smul_right, pr_ev_self hE, hR,
        pr_symm E (ev y) (ev x)]; ring
    · exact pr_ev_self hE s
  · rw [col_colOp]; split_ifs
    · exact pr_refl_self hE h x y
    · exact pr_ev_self hE s
  · rw [col_colOp]; split_ifs
    · rw [pr_neg_left, pr_neg_right, neg_neg]; exact pr_refl_self hE h x y
    · exact pr_ev_self hE s

/-! ### Heights -/

lemma vecMul_col (h : Vec n) (M : Mat n) (j : Fin n) : (h ᵥ* M) j = h ⬝ᵥ col M j := rfl

lemma dot_ev (h : Vec n) (j : Fin n) : h ⬝ᵥ ev j = h j := by simp [ev]

/-- **Lemma 1.2 (positivity).** After a step all heights are positive. -/
lemma heights_step {E : Mat n} {h : Vec n} {M : Mat n} (hpos : ∀ j, 0 < h j) (hs : step κ E h = .next M) :
    ∀ s, 0 < (h ᵥ* M) s := by
  unfold step at hs
  rcases hc : choosePair E h with _ | ⟨x, y⟩ <;> rw [hc] at hs
  · exact absurd hs (by simp)
  have hxy := choosePair_ne hc
  have hle : h x ≤ h y := by rcases (choosePair_spec hc).2.1 with h1 | h1 <;> omega
  simp only at hs
  unfold stepPair at hs
  intro s
  rw [vecMul_col]
  split_ifs at hs with h1 h2 h3 h4 h5 h6 <;> simp only [Out.next.injEq, reduceCtorEq] at hs <;> subst hs
  · have ht : 0 < h y - h x := by omega
    have hm := Int.emod_def (h x) (h y - h x)
    have hm0 := Int.emod_nonneg (h x) (ne_of_gt ht)
    have hm1 := Int.emod_lt_of_pos (h x) ht
    rw [col_pdiv x y hxy]
    split_ifs with hx hy
    · simp only [dotProduct_sub, dotProduct_smul, dot_ev, smul_eq_mul]
      have key : (1 + h x / (h y - h x)) * h x - h x / (h y - h x) * h y = h x % (h y - h x) := by
        rw [hm]; ring
      have : h x % (h y - h x) ≠ 0 := by rw [hm]; intro h0; apply h3; linarith
      omega
    · simp only [dotProduct_add, dotProduct_smul, dot_ev, smul_eq_mul]
      have key : -(h x / (h y - h x) + 2) * h x + (h x / (h y - h x) + 1) * h y =
          (h y - h x) - h x % (h y - h x) := by rw [hm]; ring
      omega
    · rw [dot_ev]; exact hpos s
  · rw [col_colOp]; split_ifs with hy
    · simp only [dotProduct_sub, dotProduct_smul, dot_ev, smul_eq_mul]
      unfold hNew at h5; linarith
    · rw [dot_ev]; exact hpos s
  · rw [col_colOp]; split_ifs with hy
    · simp only [dotProduct_neg, dotProduct_sub, dotProduct_smul, dot_ev, smul_eq_mul]
      unfold hNew at h4 h5; omega
    · rw [dot_ev]; exact hpos s

end QuiverMutation.SimpleDesc

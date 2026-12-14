import QuiverMutation.DyadicDescent.Ghost

/-!
# The ghost invariant (`DESCENT-PROOF.md` §3, Invariant I)

`GInv U w st T`: the ghost vectors `T ℓ` (input coordinates) of the labels explain the state:
`G = Tᵀ (U + Uᵀ) T`, `h = w · T`, `0 ≤ e < h`, the slot family `slotF st T` has upper unitriangular Euler
Gram matrix, and the input basis vectors have real-root coordinates in the slot basis (`frame`).

Steps: `ginv_init`, `ginv_swap0` (slot exchange at contact `0`), `ginv_cross` (slot exchange followed by
`crossCore`). Destructuring lemmas: `shorterD_ok`, `crossCore_ok`.
-/

namespace QuiverMutation.DyadicDescent

open Matrix QuiverMutation.ST

variable {n : ℕ}

/-- The slot family: slot `a` holds the vector of the label `order a`. -/
def slotF (st : FState n) (T : Fin n → Vec n) : Fin n → Vec n := fun a => T (st.order a)

/-- **Invariant I** (plus `0 ≤ e < h`). -/
structure GInv (U : Mat n) (w : Fin n → ℤ) (st : FState n) (T : Fin n → Vec n) : Prop where
  G : ∀ i j, st.G i j = bil (U + Uᵀ) (T i) (T j)
  h : ∀ i, st.h i = w ⬝ᵥ T i
  e : ∀ i, 0 ≤ st.e i ∧ st.e i < st.h i
  tri : IsUnitri (gramM U (slotF st T))
  frame : ∃ Lm : Mat n, colMat (slotF st T) * Lm = 1 ∧
    ∀ k, IsRealRoot ((colMat (slotF st T))ᵀ * (U + Uᵀ) * colMat (slotF st T)) (Lm *ᵥ simple k)

/-! ### Generic helpers -/

lemma bilS_comm (U : Mat n) (u v : Vec n) : bil (U + Uᵀ) u v = bil (U + Uᵀ) v u := by
  rw [bil_add_symm, bil_add_symm, add_comm]

lemma cartanLike_slot {U : Mat n} {F : Fin n → Vec n} (h : IsUnitri (gramM U F)) :
    IsCartanLike ((colMat F)ᵀ * (U + Uᵀ) * colMat F) := by
  have e : (colMat F)ᵀ * (U + Uᵀ) * colMat F = gramM U F + (gramM U F)ᵀ := by
    rw [gramM_eq, Matrix.mul_add, Matrix.add_mul, transpose_mul, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, Matrix.mul_assoc]
  rw [e]; exact isCartanLike_symm_of_unitri h

lemma mat_eq_of_cols {M M' : Mat n} (h : ∀ a, M *ᵥ simple a = M' *ᵥ simple a) : M = M' := by
  ext i a
  have := congrFun (h a) i
  simpa [mulVec, dotProduct, simple, Pi.single_apply] using this

lemma colMat_mulVec_comb (F : Fin n → Vec n) (i j : Fin n) (α β : ℤ) :
    colMat F *ᵥ (α • simple i + β • simple j) = α • F i + β • F j := by
  rw [mulVec_add, mulVec_smul, mulVec_smul, colMat_mulVec_simple, colMat_mulVec_simple]

lemma GInv.chi_self {U : Mat n} {w : Fin n → ℤ} {st : FState n} {T : Fin n → Vec n}
    (hI : GInv U w st T) (l : Fin n) : bil U (T l) (T l) = 1 := by
  have := hI.tri.diag (st.order.symm l)
  simpa [gramM, slotF] using this

lemma GInv.S_self {U : Mat n} {w : Fin n → ℤ} {st : FState n} {T : Fin n → Vec n}
    (hI : GInv U w st T) (l : Fin n) : bil (U + Uᵀ) (T l) (T l) = 2 := by
  rw [bil_add_symm, hI.chi_self]; rfl

/-- The Euler form on two combinations of a triangular unit pair `(α, β)` with `χ(α, β) = c`. -/
lemma chi_pair {U : Mat n} {α β : Vec n} {c : ℤ} (h1 : bil U α α = 1) (h2 : bil U β β = 1)
    (h3 : bil U β α = 0) (h4 : bil U α β = c) (m1 m2 m3 m4 : ℤ) :
    bil U (m1 • α + m2 • β) (m3 • α + m4 • β) = m1 * m3 + m1 * m4 * c + m2 * m4 := by
  rw [bil_lin2l, bil_lin2r, bil_lin2r, h1, h2, h3, h4]; ring

/-! ### A two-slot step -/

/-- A two-slot step keeps `tri` and `frame`, given the new pair and the old pair's coordinates. -/
theorem slot_pair_step {U : Mat n} {F F' : Fin n → Vec n} {lo hi : Fin n} (hlh : hi.val = lo.val + 1)
    (htri : IsUnitri (gramM U F))
    (hframe : ∃ Lm : Mat n, colMat F * Lm = 1 ∧
      ∀ k, IsRealRoot ((colMat F)ᵀ * (U + Uᵀ) * colMat F) (Lm *ᵥ simple k))
    (hout : ∀ a, a ≠ lo → a ≠ hi → F' a = F a)
    {m1 m2 m3 m4 : ℤ} (hlo : F' lo = m1 • F lo + m2 • F hi) (hhi : F' hi = m3 • F lo + m4 • F hi)
    (h11 : bil U (F' lo) (F' lo) = 1) (h22 : bil U (F' hi) (F' hi) = 1)
    (h21 : bil U (F' hi) (F' lo) = 0)
    {nlo nhi : Vec n} (hnlo : colMat F' *ᵥ nlo = F lo) (hnhi : colMat F' *ᵥ nhi = F hi)
    (hrlo : IsRealRoot ((colMat F')ᵀ * (U + Uᵀ) * colMat F') nlo)
    (hrhi : IsRealRoot ((colMat F')ᵀ * (U + Uᵀ) * colMat F') nhi) :
    IsUnitri (gramM U F') ∧ ∃ Lm : Mat n, colMat F' * Lm = 1 ∧
      ∀ k, IsRealRoot ((colMat F')ᵀ * (U + Uᵀ) * colMat F') (Lm *ᵥ simple k) := by
  have htri' := pair_update_unitri hlh htri hout hlo hhi h11 h22 h21
  refine ⟨htri', ?_⟩
  obtain ⟨Lm, hLm, hroot⟩ := hframe
  set N : Mat n := colMat fun a => if a = lo then nlo else if a = hi then nhi else simple a with hN
  have hNcol : ∀ a, N *ᵥ simple a = if a = lo then nlo else if a = hi then nhi else simple a :=
    fun a => colMat_mulVec_simple _ a
  have hPN : colMat F' * N = colMat F := by
    apply mat_eq_of_cols
    intro a
    rw [← mulVec_mulVec, hNcol, colMat_mulVec_simple]
    by_cases ha : a = lo
    · subst ha; rw [if_pos rfl, hnlo]
    by_cases hb : a = hi
    · subst hb; rw [if_neg ha, if_pos rfl, hnhi]
    rw [if_neg ha, if_neg hb, colMat_mulVec_simple, hout a ha hb]
  have hS' := cartanLike_slot htri'
  have hNr : ∀ i, IsRealRoot ((colMat F')ᵀ * (U + Uᵀ) * colMat F') (N *ᵥ simple i) := by
    intro i
    rw [hNcol]
    split_ifs
    · exact hrlo
    · exact hrhi
    · exact .simple i
  refine ⟨N * Lm, by rw [← Matrix.mul_assoc, hPN, hLm], fun k => ?_⟩
  rw [← mulVec_mulVec]
  exact realRoot_transport hPN hS' hNr (hroot k)

/-! ### Initial state -/

lemma bil_smul_simple (S : Mat n) (α β : ℤ) (i j : Fin n) :
    bil S (α • simple i) (β • simple j) = α * β * S i j := by
  simp only [bil, simple, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  simp [mulVec, dotProduct, Pi.single_apply]; ring

lemma sgnW_sq (x : ℤ) : sgnW x * sgnW x = 1 := by unfold sgnW; split_ifs <;> norm_num

lemma initD_ok {U : Mat n} {w : Fin n → ℤ} {err : ℕ} {st : FState n} (h : initD U w err = .ok st) :
    st.order = 1 ∧ st.h = (fun i => |w i|) ∧ st.e = (fun _ => (err : ℤ)) ∧
      st.G = (fun i j => sgnW (w i) * sgnW (w j) * (U i j + U j i)) ∧ ∀ i, (err : ℤ) < |w i| := by
  unfold initD at h
  by_cases hn : n = 0
  · simp only [if_pos hn] at h
    split_ifs at h
    simp only [Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl, fun i => absurd i.2 (by omega)⟩
  · simp only [if_neg hn] at h
    split_ifs at h with hb
    simp only [Except.ok.injEq] at h
    subst h
    push Not at hb
    exact ⟨rfl, rfl, rfl, rfl, hb⟩

theorem ginv_init {U : Mat n} (hU : IsUnitri U) {w : Fin n → ℤ} {err : ℕ} {st : FState n}
    (h : initD U w err = .ok st) : GInv U w st (fun i => sgnW (w i) • simple i) := by
  obtain ⟨ho, hh, he, hG, hpos⟩ := initD_ok h
  have hT : slotF st (fun i => sgnW (w i) • simple i) = fun i => sgnW (w i) • simple i := by
    funext a; simp [slotF, ho]
  have hgram : ∀ a b, gramM U (fun i => sgnW (w i) • simple i) a b = sgnW (w a) * sgnW (w b) * U a b :=
    fun a b => by simp only [gramM, Matrix.of_apply, bil_smul_simple]
  have htri : IsUnitri (gramM U (fun i => sgnW (w i) • simple i)) :=
    ⟨fun a => by rw [hgram, hU.diag, sgnW_sq, mul_one],
     fun a b hab => by rw [hgram, hU.lower a b hab, mul_zero]⟩
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rw [hG, bil_smul_simple]; simp [Matrix.add_apply, transpose_apply]
  · rw [hh]
    simp only [simple, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_single, mul_one]
    unfold sgnW; split_ifs with hw
    · rw [abs_of_pos hw]; ring
    · rw [abs_of_nonpos (not_lt.1 hw)]; ring
  · rw [he, hh]; exact ⟨by positivity, hpos i⟩
  · rw [hT]; exact htri
  · rw [hT]
    refine ⟨colMat fun i => sgnW (w i) • simple i, ?_, fun k => ?_⟩
    · apply mat_eq_of_cols; intro a
      rw [← mulVec_mulVec, colMat_mulVec_simple, mulVec_smul, colMat_mulVec_simple, smul_smul,
        sgnW_sq, one_smul, Matrix.one_mulVec]
    · rw [colMat_mulVec_simple]
      have hS := cartanLike_slot htri
      unfold sgnW; split_ifs
      · rw [one_smul]; exact .simple k
      · rw [neg_one_smul]; exact (IsRealRoot.simple k).neg hS

/-! ### Destructuring `shorterD` and `crossCore` -/

lemma shorterD_ok {st : FState n} {i j x y : Fin n} (h : shorterD st i j = .ok (x, y)) :
    ((x = i ∧ y = j) ∨ (x = j ∧ y = i)) ∧ st.e x + st.e y < st.h y - st.h x ∧
      st.G x y * st.h x * st.h y < st.h x * st.h x + st.h y * st.h y := by
  unfold shorterD at h
  by_cases hji : st.h j < st.h i
  · simp only [hji, if_true] at h
    split_ifs at h with h1 h2 h3 h4
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Or.inr ⟨rfl, rfl⟩, by omega, by push Not at h3; linarith⟩
  · simp only [hji, if_false] at h
    split_ifs at h with h1 h2 h3 h4
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Or.inl ⟨rfl, rfl⟩, by omega, by push Not at h3; linarith⟩

lemma crossCore_ok {st : FState n} {x y : Fin n} {b : Bool} {st2 : FState n}
    (h : crossCore st x y = .ok (b, st2)) :
    ∃ p q r s ct, crossCoeffs (st.h x) (st.h y) (st.G x y) = (p, q, r, s, ct) ∧
      |p| * st.e x + |q| * st.e y < p * st.h x + q * st.h y ∧
      |r| * st.e x + |s| * st.e y < r * st.h x + s * st.h y ∧
      b = decide (bitLen (p * st.h x + q * st.h y) < bitLen (st.h x) ∨
        bitLen (r * st.h x + s * st.h y) < bitLen (st.h y)) ∧
      st2.order = st.order ∧
      st2.h = Function.update (Function.update st.h x (p * st.h x + q * st.h y)) y
        (r * st.h x + s * st.h y) ∧
      st2.e = Function.update (Function.update st.e x (abs p * st.e x + abs q * st.e y)) y
        (abs r * st.e x + abs s * st.e y) ∧
      st2.G = crossG st.G x y p q r s ct := by
  unfold crossCore at h
  generalize hco : crossCoeffs (st.h x) (st.h y) (st.G x y) = tup at h
  obtain ⟨p, q, r, s, ct⟩ := tup
  simp only at h
  split_ifs at h with hm
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  push Not at hm
  exact ⟨p, q, r, s, ct, rfl, hm.1, hm.2, rfl, rfl, rfl, rfl, rfl⟩

lemma crossD_ok {st : FState n} {i j : Fin n} {b : Bool} {st2 : FState n}
    (h : crossD st i j = .ok (b, st2)) :
    ∃ x y, shorterD st i j = .ok (x, y) ∧ crossCore st x y = .ok (b, st2) := by
  unfold crossD at h
  cases hs : shorterD st i j with
  | error ex => rw [hs] at h; cases h
  | ok xy => obtain ⟨x, y⟩ := xy; rw [hs] at h; exact ⟨x, y, rfl, h⟩

end QuiverMutation.DyadicDescent

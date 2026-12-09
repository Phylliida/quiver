import QuiverMutation.SkewP.UnitAdmS
import QuiverMutation.UnitPivot

/-!
# Blocking, block cycles, uniqueness of admissible companions: skew-symmetrizable (SKEWP, M3)

Symmetrizable versions of `UnitBlock.lean`, `UnitBlockCycle.lean` and `UnitUnique.lean`.

* `blocking_vectorS`: on a symmetric `AdmissibleS d S B`, a non-oriented chordless cycle `w` supports the signed
  vector `x = Σ s_i e_{w_i}` with `xᵀSx = Σ 2 d_{w_i} − 2 Σ_edges |S_e| ≤ 0` (each edge has
  `|S_e| = d_{w_i} |b_e| ≥ d_{w_i}`); `blocking_radicalS`: on a PSD companion it is isotropic.
* `ancestor_cycleS`, `block_cycleS`: the library's statements are about the sign pattern of `B` only; they are
  transferred from the skew-symmetric `Om d B = D B` (same sign pattern).
* `admissible_uniqueS` (Seven's uniqueness up to simultaneous sign changes): transferred from the library's
  `admissible_unique` for `D B`, with the diagonal normalized to `2` (`nrm`).
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ}

/-- **The blocking lemma.** -/
theorem blocking_vectorS {d : Fin n → ℤ} {S B : Mat n} (hadm : AdmissibleS d S B)
    (hsym : ∀ i j, S i j = S j i) (hB : IsSymz d B) {ℓ : ℕ} {w : Fin ℓ → Fin n} (hw : IsChordlessCycle B w)
    (hno : ¬ (IsFwd B w ∨ IsBwd B w)) :
    ∃ x : Vec n, x ≠ 0 ∧ bil S x x ≤ 0 ∧ ∀ j, x j ≠ 0 ↔ ∃ i, w i = j := by
  obtain ⟨hdiag, habs, hcyc⟩ := hadm
  have hprod : ∏ j, edgeSgn S w j = 1 := by
    rw [prod_edgeSgn]
    have heven : Even (Finset.univ.filter fun i => 0 < S (w i) (w (finRotate ℓ i))).card := by
      rw [← Nat.not_odd_iff_even]; exact fun h => hno ((hcyc ℓ w hw).1 h)
    exact heven.neg_one_pow
  have hℓ := hw.three
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  set s := cycSgn S w
  have hstep : ∀ i, s (finRotate (m + 1) i) = s i * edgeSgn S w i := fun i => by
    by_cases hi : i.val + 1 < m + 1
    · exact cycSgn_succ hm S w i hi
    · exact cycSgn_last hm S w i (by have := i.isLt; omega) hprod
  have hne : ∀ i, w i ≠ w (finRotate (m + 1) i) := fun i h => hw.adj i (by
    rw [h]; exact hB.diag _)
  have hSe : ∀ i, S (w i) (w (finRotate (m + 1) i)) ≠ 0 := fun i h => by
    have := habs _ _ (hne i); rw [h, abs_zero] at this
    exact hw.adj i ((mul_eq_zero.1 (abs_eq_zero.1 this.symm)).resolve_left (hB.pos _).ne')
  have hedge : ∀ i, s i * s (finRotate (m + 1) i) * S (w i) (w (finRotate (m + 1) i)) =
      -|S (w i) (w (finRotate (m + 1) i))| := fun i => by
    rw [hstep, ← mul_assoc, cycSgn_sq, one_mul]
    unfold edgeSgn
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) (hSe i))]; ring
  -- distinct neighbours on the cycle
  have hrot_ne : ∀ i : Fin (m + 1), finRotate (m + 1) i ≠ i := fun i h => by
    have := congrArg Fin.val h; rw [rot_val' hm] at this
    split_ifs at this <;> omega
  have hrot2 : ∀ i : Fin (m + 1), finRotate (m + 1) (finRotate (m + 1) i) ≠ i := fun i h => by
    have := congrArg Fin.val h; rw [rot_val' hm, rot_val' hm] at this
    have hi := i.isLt
    split_ifs at this <;> omega
  have hSw : ∀ i j : Fin (m + 1), S (w i) (w j) =
      (if j = i then 2 * d (w i) else 0) + (if j = finRotate (m + 1) i then S (w i) (w j) else 0) +
        (if i = finRotate (m + 1) j then S (w i) (w j) else 0) := fun i j => by
    by_cases h1 : j = i
    · rw [h1, if_pos rfl, if_neg (hrot_ne i).symm, hdiag]; ring
    by_cases h2 : j = finRotate (m + 1) i
    · have h3 : i ≠ finRotate (m + 1) j := fun h => by rw [h2] at h; exact hrot2 i h.symm
      rw [if_neg h1, if_pos h2, if_neg h3]; ring
    by_cases h3 : i = finRotate (m + 1) j
    · rw [if_neg h1, if_neg h2, if_pos h3]; ring
    rw [if_neg h1, if_neg h2, if_neg h3]
    have hB : B (w i) (w j) = 0 := hw.chordless i j (Ne.symm h1) h2 h3
    have hij : w i ≠ w j := fun h => h1 (hw.inj h).symm
    have := habs _ _ hij; rw [hB, mul_zero, abs_zero] at this
    rw [abs_eq_zero.1 this]; ring
  -- the vector
  set x : Vec n := ∑ i, s i • simple (w i)
  have hlin : ∀ (a : Fin (m + 1) → ℤ) (y : Vec n),
      bil S (∑ i, a i • simple (w i)) y = ∑ i, a i * bil S (simple (w i)) y := by
    intro a y; simp only [bil, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  have hlin' : ∀ (a : Fin (m + 1) → ℤ) (v : Vec n),
      bil S v (∑ i, a i • simple (w i)) = ∑ i, a i * bil S v (simple (w i)) := by
    intro a v; simp only [bil, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  have hbil : bil S x x = ∑ i, ∑ j, s i * s j * S (w i) (w j) := by
    rw [hlin]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlin', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bil_simple_simple']; ring
  have hx0 : x (w 0) = s 0 := by
    simp [x, simple, Pi.single_apply, hw.inj.eq_iff]
  refine ⟨x, fun h0 => ?_, ?_, fun j => ⟨fun hj => ?_, ?_⟩⟩
  rotate_left 2
  · by_contra hnot
    push Not at hnot
    apply hj
    simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, simple]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.single_apply, if_neg (Ne.symm (hnot i)), mul_zero]
  · rintro ⟨i, rfl⟩
    have hxi : x (w i) = s i := by simp [x, simple, Pi.single_apply, hw.inj.eq_iff]
    rw [hxi]; intro h0
    have h1 : s i * s i = 1 := cycSgn_sq S w i
    rw [h0] at h1; simp at h1
  · have h1 : s 0 * s 0 = 1 := cycSgn_sq S w 0
    rw [show s 0 = 0 by rw [← hx0, h0]; rfl] at h1; simp at h1
  · rw [hbil]
    have hinner : ∀ i, ∑ j, s i * s j * S (w i) (w j) =
        2 * d (w i) + s i * s (finRotate (m + 1) i) * S (w i) (w (finRotate (m + 1) i)) +
          ∑ j, (if i = finRotate (m + 1) j then s i * s j * S (w i) (w j) else 0) := fun i => by
      have hs2 := cycSgn_sq S w i
      have e : ∀ j, s i * s j * S (w i) (w j) = (if j = i then s i * s j * (2 * d (w i)) else 0) +
          (if j = finRotate (m + 1) i then s i * s j * S (w i) (w j) else 0) +
          (if i = finRotate (m + 1) j then s i * s j * S (w i) (w j) else 0) := fun j => by
        conv_lhs => rw [hSw i j]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun j _ => e j)]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [show s i * s i * (2 * d (w i)) = 2 * d (w i) by rw [hs2]; ring]
    simp only [hinner, Finset.sum_add_distrib]
    have hswap : ∑ i, ∑ j, (if i = finRotate (m + 1) j then s i * s j * S (w i) (w j) else 0) =
        ∑ j, s j * s (finRotate (m + 1) j) * S (w j) (w (finRotate (m + 1) j)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      rw [hsym]; ring
    rw [hswap]
    simp only [hedge, Finset.sum_neg_distrib]
    have hsum : ∑ i, d (w i) ≤ ∑ i, |S (w i) (w (finRotate (m + 1) i))| := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [habs _ _ (hne i), abs_mul, abs_of_pos (hB.pos _)]
      have h1 : B (w i) (w (finRotate (m + 1) i)) ≠ 0 := hw.adj i
      have := Int.one_le_abs h1
      have := hB.pos (w i)
      nlinarith
    rw [← Finset.mul_sum]
    linarith


/-- On a positive semidefinite admissible companion, a non-oriented chordless cycle supports a radical vector. -/
theorem blocking_radicalS {d : Fin n → ℤ} {S B : Mat n} (hadm : AdmissibleS d S B) (hsym : ∀ i j, S i j = S j i)
    (hB : IsSymz d B) (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) {ℓ : ℕ} {w : Fin ℓ → Fin n}
    (hw : IsChordlessCycle B w) (hno : ¬ (IsFwd B w ∨ IsBwd B w)) :
    ∃ x : Vec n, x ≠ 0 ∧ bil S x x = 0 ∧ ∀ j, x j ≠ 0 ↔ ∃ i, w i = j := by
  obtain ⟨x, hx, hle, hsupp⟩ := blocking_vectorS hadm hsym hB hw hno
  exact ⟨x, hx, le_antisymm hle (hpsd x), hsupp⟩

/-! ### Transfer from `D B` -/

section Transfer

variable {d : Fin n → ℤ} {B : Mat n}

lemma Om_pos_iff (hB : IsSymz d B) (a b : Fin n) : 0 < Om d B a b ↔ 0 < B a b := by
  have := hB.pos a; rw [Om_apply]; constructor <;> intro hh <;> nlinarith

lemma Om_neg_iff (hB : IsSymz d B) (a b : Fin n) : Om d B a b < 0 ↔ B a b < 0 := by
  have := hB.pos a; rw [Om_apply]; constructor <;> intro hh <;> nlinarith

lemma Om_zero_iff (hB : IsSymz d B) (a b : Fin n) : Om d B a b = 0 ↔ B a b = 0 := by
  have := hB.pos a; rw [Om_apply]; constructor <;> intro hh
  · exact (mul_eq_zero.1 hh).resolve_left this.ne'
  · rw [hh, mul_zero]

lemma Om_nonpos_iff (hB : IsSymz d B) (a b : Fin n) : Om d B a b ≤ 0 ↔ B a b ≤ 0 := by
  rw [← not_lt, ← not_lt, Om_pos_iff hB]

lemma isPathIn_Om_iff (hB : IsSymz d B) {H : Fin n → Prop} {f : ℕ → Fin n} {k : ℕ} :
    IsPathIn (Om d B) H f k ↔ IsPathIn B H f k := by
  simp only [IsPathIn, Om_pos_iff hB]

lemma isChordlessCycle_Om_iff (hB : IsSymz d B) {ℓ : ℕ} {w : Fin ℓ → Fin n} :
    IsChordlessCycle (Om d B) w ↔ IsChordlessCycle B w := by
  constructor
  · intro hw
    exact ⟨hw.three, hw.inj, fun i e => hw.adj i ((Om_zero_iff hB _ _).2 e),
      fun i j h1 h2 h3 => (Om_zero_iff hB _ _).1 (hw.chordless i j h1 h2 h3)⟩
  · intro hw
    exact ⟨hw.three, hw.inj, fun i e => hw.adj i ((Om_zero_iff hB _ _).1 e),
      fun i j h1 h2 h3 => (Om_zero_iff hB _ _).2 (hw.chordless i j h1 h2 h3)⟩

lemma isFwd_Om_iff (hB : IsSymz d B) {ℓ : ℕ} {w : Fin ℓ → Fin n} : IsFwd (Om d B) w ↔ IsFwd B w := by
  simp only [IsFwd, Om_pos_iff hB]

lemma isBwd_Om_iff (hB : IsSymz d B) {ℓ : ℕ} {w : Fin ℓ → Fin n} : IsBwd (Om d B) w ↔ IsBwd B w := by
  simp only [IsBwd, Om_neg_iff hB]

end Transfer

/-- **The ancestor cycle** (skew-symmetrizable). -/
theorem ancestor_cycleS {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) {H : Fin n → Prop} {v p : Fin n}
    (hv : ¬ H v) (r : Fin n → ℕ) (hr : ∀ a b, H a → H b → 0 < B a b → r a < r b) (hzp : 0 < B v p)
    (hblk : ∃ k f, IsPathIn B H f k ∧ 0 < k ∧ f k = p ∧ B v (f 0) ≠ 0) :
    ∃ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w ∧ ¬ (IsFwd B w ∨ IsBwd B w) ∧
      (∀ i, w i = v ∨ H (w i)) ∧ (∃ i, w i = v) ∧ (∃ i, w i = p) ∧ (∀ i, B p (w i) ≤ 0) ∧
      ∃ k f, IsPathIn B H f k ∧ 0 < k ∧ f k = p ∧ ∀ i, B v (w i) ≠ 0 → w i = p ∨ w i = f 0 := by
  obtain ⟨k, f, hf, hk, hfk, hf0⟩ := hblk
  obtain ⟨ℓ, w, hw, hno, hmem, hv', hp', hsink, k', f', hf', hk', hfk', hz⟩ :=
    ancestor_cycle hB.skew hv r (fun a b ha hb h => hr a b ha hb ((Om_pos_iff hB a b).1 h))
      ((Om_pos_iff hB v p).2 hzp)
      ⟨k, f, (isPathIn_Om_iff hB).2 hf, hk, hfk, fun e => hf0 ((Om_zero_iff hB _ _).1 e)⟩
  refine ⟨ℓ, w, (isChordlessCycle_Om_iff hB).1 hw, by rwa [isFwd_Om_iff hB, isBwd_Om_iff hB] at hno, hmem,
    hv', hp', fun i => (Om_nonpos_iff hB _ _).1 (hsink i), k', f', (isPathIn_Om_iff hB).1 hf', hk', hfk',
    fun i hi => hz i fun e => hi ((Om_zero_iff hB _ _).1 e)⟩

/-- **A blocked source game closes a non-oriented chordless cycle** (skew-symmetrizable). -/
theorem block_cycleS {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) {H : Fin n → Prop} {v p : Fin n}
    (hv : ¬ H v) (r : Fin n → ℕ) (hr : ∀ a b, H a → H b → 0 < B a b → r a < r b) (hzp : 0 < B v p)
    (hanc : ∀ k f, IsPathIn B H f k → 0 < k → f k = p → B v (f 0) ≤ 0)
    (hblk : ∃ k f, IsPathIn B H f k ∧ f k = p ∧ B v (f 0) < 0) :
    ∃ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w ∧ ¬ (IsFwd B w ∨ IsBwd B w) ∧
      (∀ i, w i = v ∨ H (w i)) ∧ (∃ i, w i = v) ∧ (∃ i, w i = p) ∧ (∀ i, B p (w i) ≤ 0) ∧
      ∀ i, 0 < B v (w i) → w i = p := by
  obtain ⟨k, f, hf, hfk, hf0⟩ := hblk
  have hk : 0 < k := by
    by_contra h0
    rw [show k = 0 by omega] at hfk; rw [hfk] at hf0; exact absurd hf0 (not_lt.2 hzp.le)
  obtain ⟨ℓ, w, hw, hno, hmem, hv', hp', hsink, k', f', hf', hk', hfk', hz⟩ :=
    ancestor_cycleS hB hv r hr hzp ⟨k, f, hf, hk, hfk, hf0.ne⟩
  refine ⟨ℓ, w, hw, hno, hmem, hv', hp', hsink, fun i hi => ?_⟩
  rcases hz i hi.ne' with h | h
  · exact h
  · rw [h] at hi; exact absurd (hanc k' f' hf' hk' hfk') (not_le.2 hi)

/-- **A block in a positive semidefinite admissible companion** (skew-symmetrizable). -/
theorem block_radicalS {d : Fin n → ℤ} {S B : Mat n} (hadm : AdmissibleS d S B) (hsym : ∀ i j, S i j = S j i)
    (hB : IsSymz d B) (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) {H : Fin n → Prop} {v p : Fin n} (hv : ¬ H v)
    (r : Fin n → ℕ) (hr : ∀ a b, H a → H b → 0 < B a b → r a < r b) (hzp : 0 < B v p)
    (hanc : ∀ k f, IsPathIn B H f k → 0 < k → f k = p → B v (f 0) ≤ 0)
    (hblk : ∃ k f, IsPathIn B H f k ∧ f k = p ∧ B v (f 0) < 0) :
    ∃ x : Vec n, x ≠ 0 ∧ bil S x x = 0 ∧ x v ≠ 0 ∧ x p ≠ 0 ∧ (∀ j, x j ≠ 0 → j = v ∨ H j) ∧
      (∀ j, x j ≠ 0 → B p j ≤ 0) ∧ ∀ j, x j ≠ 0 → 0 < B v j → j = p := by
  obtain ⟨ℓ, w, hw, hno, hmem, ⟨iv, hiv⟩, ⟨ip, hip⟩, hsink, hpos⟩ := block_cycleS hB hv r hr hzp hanc hblk
  obtain ⟨x, hx, hq, hsupp⟩ := blocking_radicalS hadm hsym hB hpsd hw hno
  refine ⟨x, hx, hq, (hsupp v).2 ⟨iv, hiv⟩, (hsupp p).2 ⟨ip, hip⟩, fun j hj => ?_, fun j hj => ?_,
    fun j hj hz => ?_⟩
  · obtain ⟨i, hi⟩ := (hsupp j).1 hj; rw [← hi]; exact hmem i
  · obtain ⟨i, hi⟩ := (hsupp j).1 hj; rw [← hi]; exact hsink i
  · obtain ⟨i, hi⟩ := (hsupp j).1 hj; rw [← hi] at hz ⊢; exact hpos i hz

/-- **The ancestor radical** (skew-symmetrizable). -/
theorem ancestor_radicalS {d : Fin n → ℤ} {S B : Mat n} (hadm : AdmissibleS d S B)
    (hsym : ∀ i j, S i j = S j i) (hB : IsSymz d B)
    (hpsd : ∀ x : Vec n, 0 ≤ bil S x x) {H : Fin n → Prop} {v p : Fin n} (hv : ¬ H v)
    (r : Fin n → ℕ) (hr : ∀ a b, H a → H b → 0 < B a b → r a < r b) (hzp : 0 < B v p)
    (hblk : ∃ k f, IsPathIn B H f k ∧ 0 < k ∧ f k = p ∧ B v (f 0) ≠ 0) :
    ∃ x : Vec n, x ≠ 0 ∧ bil S x x = 0 ∧ x v ≠ 0 ∧ x p ≠ 0 ∧ ∀ j, x j ≠ 0 → j = v ∨ H j := by
  obtain ⟨ℓ, w, hw, hno, hmem, ⟨iv, hiv⟩, ⟨ip, hip⟩, -, -⟩ := ancestor_cycleS hB hv r hr hzp hblk
  obtain ⟨x, hx, hq, hsupp⟩ := blocking_radicalS hadm hsym hB hpsd hw hno
  refine ⟨x, hx, hq, (hsupp v).2 ⟨iv, hiv⟩, (hsupp p).2 ⟨ip, hip⟩, fun j hj => ?_⟩
  obtain ⟨i, hi⟩ := (hsupp j).1 hj; rw [← hi]; exact hmem i

/-! ### Uniqueness up to signs -/

/-- The diagonal normalized to `2`. -/
def nrm (S : Mat n) : Mat n := fun i j => if i = j then 2 else S i j

lemma AdmissibleS.nrm {d : Fin n → ℤ} {S B : Mat n} (hB : IsSymz d B) (h : AdmissibleS d S B) :
    Admissible (nrm S) (Om d B) := by
  obtain ⟨-, habs, hcyc⟩ := h
  refine ⟨fun i => by simp [SkewP.nrm], fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · simp only [SkewP.nrm, if_neg hij, Om_apply]; exact habs i j hij
  · have hw' := (isChordlessCycle_Om_iff hB).1 hw
    rw [isFwd_Om_iff hB, isBwd_Om_iff hB, ← hcyc ℓ w hw']
    have hne : ∀ i, w i ≠ w (finRotate ℓ i) := fun i e => hw'.adj i (by rw [e]; exact hB.diag _)
    have : (Finset.univ.filter fun i => 0 < SkewP.nrm S (w i) (w (finRotate ℓ i))) =
        Finset.univ.filter fun i => 0 < S (w i) (w (finRotate ℓ i)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, SkewP.nrm, if_neg (hne i)]
    rw [this]

/-- **Admissible companions are unique up to simultaneous sign changes** (skew-symmetrizable). -/
theorem admissible_uniqueS {d : Fin n → ℤ} {S S' B : Mat n} (hB : IsSymz d B)
    (hS : AdmissibleS d S B) (hS' : AdmissibleS d S' B) (hsym : ∀ i j, S i j = S j i)
    (hsym' : ∀ i j, S' i j = S' j i) :
    ∃ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, S' i j = ε i * ε j * S i j := by
  obtain ⟨ε, hε, h⟩ := admissible_unique hB.skew (hS.nrm hB) (hS'.nrm hB)
    (fun i j => by simp only [SkewP.nrm, eq_comm (a := i), hsym i j])
    (fun i j => by simp only [SkewP.nrm, eq_comm (a := i), hsym' i j])
  refine ⟨ε, hε, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [hS.1, hS'.1]
    rcases hε i with e | e <;> rw [e] <;> ring
  · have := h i j; simpa [SkewP.nrm, if_neg hij] using this

end QuiverMutation.SkewP

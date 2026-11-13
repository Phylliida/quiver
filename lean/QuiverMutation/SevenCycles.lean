import QuiverMutation.Wiggle
import QuiverMutation.SmallSeed

/-!
# Seed orders lie in `Λ` (formerly the axiom `neville_fn`)

For a seed `t` of an acyclic `Q₀` let `A_t = C_tᵀ A₀ C_t` (`aT`, Seven's quasi-Cartan companion;
`A₀ = cartan Q₀`). In a seed order `σ` (`seedOrder`: `U_t = C_tᵀ U₀ C_t` is the companion of `σ`),
`a_vw = -b_vw` if `v` precedes `w` and `b_vw` otherwise. So an arrow has `a > 0` exactly when it
points backwards in `σ`, and the winding number of a cycle is the signed count of its edges with
`a > 0` (`cntA`). The red/green rule ([Seven, Thm 1.3]): `a_vw > 0` on an arrow `v → w` forces `v`
red and `w` green (from `StOk`).

**Theorem** (`cntA_chordless`): on every chordless cycle the signed count is `1`, `-1` or `0`
according as the cycle is forward oriented, backward oriented or neither. This is Seven's argument
([Seven, Lemmas 3.2, 3.3], Proc. AMS 143 (2015), arXiv:1201.4270) with signs kept:
* mutating at a vertex `k` with `p → k → q` on the cycle (length `≥ 4`) removes `k` and joins
  `p → q`, and `[a'_pq > 0] = [a_pk > 0] + [a_kq > 0]` (`reduce_core`); other edges keep `a`;
* a cycle without such a vertex alternates; mutating at a source keeps the count (`source_core`);
* triangles: two positive edges would share a vertex (red/green), an oriented triangle has a
  backward edge, and a non-oriented triangle is settled by `|a'_pq| = |b'_pq|` after mutating at the
  middle vertex (`triangle_core`).

Hence every seed order lies in `Λ(B^t)` (`neville_fn`, now a theorem). The inputs are `seedOrder`
(from `speyerThomas`, `igusaSchiffler`) only; Neville's total properness and [FN, Cor 14.10] are
not needed.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Bilinear helpers -/

lemma bil_add_left' (S : Mat n) (x y z : Vec n) : bil S (x + y) z = bil S x z + bil S y z := by
  simp [bil, add_dotProduct]

lemma bil_add_right' (S : Mat n) (x y z : Vec n) : bil S x (y + z) = bil S x y + bil S x z := by
  simp [bil, mulVec_add, dotProduct_add]

lemma bil_smul_left' (S : Mat n) (c : ℤ) (x y : Vec n) : bil S (c • x) y = c * bil S x y := by
  simp only [bil, smul_dotProduct, smul_eq_mul]

lemma bil_smul_right' (S : Mat n) (c : ℤ) (x y : Vec n) : bil S x (c • y) = c * bil S x y := by
  simp only [bil, mulVec_smul, dotProduct_smul, smul_eq_mul]

lemma bil_neg_left' (S : Mat n) (x y : Vec n) : bil S (-x) y = -bil S x y := by
  simp [bil, neg_dotProduct]

lemma bil_neg_right' (S : Mat n) (x y : Vec n) : bil S x (-y) = -bil S x y := by
  simp [bil, mulVec_neg, dotProduct_neg]

/-! ### Seven's matrix `A_t` -/

/-- `a_vw = c_vᵀ A₀ c_w`. -/
def aT (Q0 : Mat n) (ks : List (Fin n)) (v w : Fin n) : ℤ :=
  bil (cartan Q0) ((seedOf Q0 ks).cvec v) ((seedOf Q0 ks).cvec w)

/-- The mutation coefficient: `c'_p = c_p + m_p c_k` with `m_p = [sgn(c_k) b_kp]₊`. -/
def mcoef (t : Seed n) (k p : Fin n) : ℤ :=
  if Nonneg (t.cvec k) then pos (t.B k p) else pos (-t.B k p)

lemma cvec_mutate (t : Seed n) (k : Fin n) (hsc : Nonneg (t.cvec k) ∨ Nonpos (t.cvec k))
    {p : Fin n} (hp : p ≠ k) : (t.mutate k).cvec p = t.cvec p + mcoef t k p • t.cvec k := by
  ext i
  simp only [Seed.cvec, Seed.mutate, if_neg hp, mcoef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · have hi : 0 ≤ t.C i k := h i
    rw [show pos (t.C i k) = t.C i k from max_eq_left hi,
      show pos (-t.C i k) = 0 from max_eq_right (by linarith)]
    ring
  · have hi : t.C i k ≤ 0 := hsc.resolve_left h i
    rw [show pos (t.C i k) = 0 from max_eq_right hi,
      show pos (-t.C i k) = -t.C i k from max_eq_left (by linarith)]
    ring

lemma cvec_mutate_k' (t : Seed n) (k : Fin n) : (t.mutate k).cvec k = -t.cvec k := by
  ext i; simp [Seed.cvec, Seed.mutate]

section Seven

variable {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
include hskew hup

lemma seedB_skew (ks : List (Fin n)) : IsSkew (seedOf Q0 ks).B := by
  rw [seedOf_B]; exact mutateSeq_isSkew ks hskew

lemma aT_symm (ks : List (Fin n)) (v w : Fin n) : aT Q0 ks v w = aT Q0 ks w v :=
  bil_comm (isCartanLike_cartan hskew) _ _

lemma aT_self (ks : List (Fin n)) (v : Fin n) : aT Q0 ks v v = 2 := by
  obtain ⟨σ, -, -, -, -, hroot⟩ := seedOrder hskew hup ks
  have := (hroot (σ.symm v)).bil_self (isCartanLike_cartan hskew)
  rwa [Equiv.apply_symm_apply] at this

/-- **Seed orders and the red/green rule.** -/
theorem aT_order (ks : List (Fin n)) : ∃ σ : Equiv.Perm (Fin n),
    (∀ a b, bil (companion Q0) ((seedOf Q0 ks).cvec (σ a)) ((seedOf Q0 ks).cvec (σ b)) =
      companionAt (seedOf Q0 ks).B σ a b) ∧
    (∀ v w, v ≠ w → aT Q0 ks v w =
      if opos σ v < opos σ w then -(seedOf Q0 ks).B v w else (seedOf Q0 ks).B v w) ∧
    (∀ v w, 0 < (seedOf Q0 ks).B v w → 0 < aT Q0 ks v w →
      ¬ Nonneg ((seedOf Q0 ks).cvec v) ∧ Nonneg ((seedOf Q0 ks).cvec w)) := by
  obtain ⟨σ, hgram, hst, -, -, -⟩ := seedOrder hskew hup ks
  set B := (seedOf Q0 ks).B with hBdef
  set c := (seedOf Q0 ks).cvec with hcdef
  have hBskew : IsSkew B := seedB_skew hskew hup ks
  have hsplit : ∀ v w, aT Q0 ks v w = bil (companion Q0) (c v) (c w) + bil (companion Q0) (c w) (c v) := by
    intro v w
    unfold aT
    rw [cartan_eq_companion_add hskew hup, bil, add_mulVec, dotProduct_add]
    congr 1
    show c v ⬝ᵥ ((companion Q0)ᵀ *ᵥ c w) = c w ⬝ᵥ (companion Q0 *ᵥ c v)
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  have key : ∀ v w, v ≠ w → aT Q0 ks v w = if opos σ v < opos σ w then -B v w else B v w := by
    intro v w hvw
    have hab : σ.symm v ≠ σ.symm w := fun h => hvw (σ.symm.injective h)
    rw [hsplit, ← Equiv.apply_symm_apply σ v, ← Equiv.apply_symm_apply σ w, hgram, hgram]
    simp only [companionAt, companion, relabel_apply, opos, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply, if_neg hab, if_neg (Ne.symm hab)]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), if_pos (Fin.lt_def.1 h)]; ring
    · rw [if_neg (not_lt.2 h.le), if_pos h, if_neg (not_lt.2 (Fin.le_def.1 h.le)), hBskew]; ring
  refine ⟨σ, hgram, key, fun v w hB hpos => ?_⟩
  have hvw : v ≠ w := fun h => by subst h; have := hBskew v v; omega
  rw [key v w hvw] at hpos
  split_ifs at hpos with hlt
  · linarith
  have hab : σ.symm w < σ.symm v := by
    have hne : σ.symm w ≠ σ.symm v := fun h => hvw (σ.symm.injective h).symm
    simp only [opos] at hlt
    exact lt_of_le_of_ne (Fin.le_def.2 (not_lt.1 hlt)) hne
  obtain ⟨h1, h2⟩ := hst _ _ hab
  have hU : companionAt B σ (σ.symm w) (σ.symm v) = B v w := by
    simp only [companionAt, companion, relabel_apply, Equiv.apply_symm_apply, if_neg hab.ne,
      if_pos hab]
    rw [hBskew]; ring
  rw [hU] at h1 h2
  simp only [Equiv.apply_symm_apply] at h1 h2
  by_cases hw : Nonneg (c w) <;> by_cases hv : Nonneg (c v)
  · exact absurd (h1 (by simp [hw, hv])) (not_le.2 hB)
  · exact ⟨hv, hw⟩
  · exact absurd (h2 (by simp [hw]) (by simp [hv])) hB.ne'
  · exact absurd (h1 (by simp [hw, hv])) (not_le.2 hB)

lemma aT_zero (ks : List (Fin n)) {v w : Fin n} (hvw : v ≠ w) (h0 : (seedOf Q0 ks).B v w = 0) :
    aT Q0 ks v w = 0 := by
  obtain ⟨σ, -, key, -⟩ := aT_order hskew hup ks
  rw [key v w hvw, h0]; simp

lemma aT_abs (ks : List (Fin n)) {v w : Fin n} (hvw : v ≠ w) :
    |aT Q0 ks v w| = |(seedOf Q0 ks).B v w| := by
  obtain ⟨σ, -, key, -⟩ := aT_order hskew hup ks
  rw [key v w hvw]; split_ifs <;> simp [abs_neg]

lemma ne_of_B_pos {ks : List (Fin n)} {v w : Fin n} (h : 0 < (seedOf Q0 ks).B v w) : v ≠ w := by
  rintro rfl; have := seedB_skew hskew hup ks v v; omega

/-- A green vertex has `a < 0` on its outgoing arrows. -/
lemma green_out (ks : List (Fin n)) {k w : Fin n} (hg : Nonneg ((seedOf Q0 ks).cvec k))
    (hB : 0 < (seedOf Q0 ks).B k w) : aT Q0 ks k w < 0 := by
  obtain ⟨σ, -, -, hrg⟩ := aT_order hskew hup ks
  have hne : aT Q0 ks k w ≠ 0 := fun h => by
    have h1 := aT_abs hskew hup ks (ne_of_B_pos hskew hup hB)
    rw [h, abs_zero] at h1; have := abs_pos.2 hB.ne'; linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact h
  · exact absurd hg (hrg k w hB h).1

/-- A red vertex has `a < 0` on its incoming arrows. -/
lemma red_in (ks : List (Fin n)) {u k : Fin n} (hr : ¬ Nonneg ((seedOf Q0 ks).cvec k))
    (hB : 0 < (seedOf Q0 ks).B u k) : aT Q0 ks u k < 0 := by
  obtain ⟨σ, -, -, hrg⟩ := aT_order hskew hup ks
  have hne : aT Q0 ks u k ≠ 0 := fun h => by
    have h1 := aT_abs hskew hup ks (ne_of_B_pos hskew hup hB)
    rw [h, abs_zero] at h1; have := abs_pos.2 hB.ne'; linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact h
  · exact absurd (hrg u k hB h).2 hr

/-! ### One mutation -/

lemma seedB_mutate (ks : List (Fin n)) (k : Fin n) :
    (seedOf Q0 (ks ++ [k])).B = mutate k (seedOf Q0 ks).B := by
  rw [seedOf_append_singleton]; rfl

lemma aT_mutate (ks : List (Fin n)) (k : Fin n) {p q : Fin n} (hp : p ≠ k) (hq : q ≠ k) :
    aT Q0 (ks ++ [k]) p q = aT Q0 ks p q + mcoef (seedOf Q0 ks) k q * aT Q0 ks p k +
      mcoef (seedOf Q0 ks) k p * aT Q0 ks k q +
        mcoef (seedOf Q0 ks) k p * mcoef (seedOf Q0 ks) k q * 2 := by
  have hsc := cvec_signCoherent hskew hup ks k
  have hkk := aT_self hskew hup ks k
  have hsym := aT_symm hskew hup ks k p
  unfold aT at hkk hsym ⊢
  rw [seedOf_append_singleton, cvec_mutate _ _ hsc hp, cvec_mutate _ _ hsc hq]
  simp only [bil_add_left', bil_add_right', bil_smul_left', bil_smul_right']
  rw [hkk, ← hsym]
  ring

lemma aT_mutate_k (ks : List (Fin n)) (k : Fin n) {q : Fin n} (hq : q ≠ k) :
    aT Q0 (ks ++ [k]) k q = -(aT Q0 ks k q + mcoef (seedOf Q0 ks) k q * 2) := by
  have hsc := cvec_signCoherent hskew hup ks k
  have hkk := aT_self hskew hup ks k
  unfold aT at hkk ⊢
  rw [seedOf_append_singleton, cvec_mutate _ _ hsc hq, cvec_mutate_k']
  simp only [bil_add_right', bil_smul_right', bil_neg_left']
  rw [hkk]
  ring

/-- Pairs with an endpoint not joined to `k` keep `b` and `a`. -/
lemma edge_unchanged (ks : List (Fin n)) (k : Fin n) {x y : Fin n} (hx : x ≠ k) (hy : y ≠ k)
    (h0 : (seedOf Q0 ks).B k x = 0 ∨ (seedOf Q0 ks).B k y = 0) :
    (seedOf Q0 (ks ++ [k])).B x y = (seedOf Q0 ks).B x y ∧
      aT Q0 (ks ++ [k]) x y = aT Q0 ks x y := by
  have hBskew := seedB_skew hskew hup ks
  refine ⟨?_, ?_⟩
  · rw [seedB_mutate hskew hup]
    simp only [mutate, hx, hy, or_self, if_false]
    rcases h0 with h | h
    · have h' : (seedOf Q0 ks).B x k = 0 := by rw [hBskew, h]; simp
      simp [h', pos]
    · simp [h, pos]
  · rw [aT_mutate hskew hup ks k hx hy]
    rcases h0 with h | h
    · have hm : mcoef (seedOf Q0 ks) k x = 0 := by unfold mcoef; split_ifs <;> simp [h, pos]
      have ha : aT Q0 ks x k = 0 := aT_zero hskew hup ks hx (by rw [hBskew, h]; simp)
      rw [hm, ha]; ring
    · have hm : mcoef (seedOf Q0 ks) k y = 0 := by unfold mcoef; split_ifs <;> simp [h, pos]
      have ha : aT Q0 ks k y = 0 := aT_zero hskew hup ks (Ne.symm hy) h
      rw [hm, ha]; ring

/-- **Seven's reduction** with signs: mutating at `k` with `p → k → q`, `p, q` unjoined. -/
lemma reduce_core (ks : List (Fin n)) (k : Fin n) {p q : Fin n}
    (hpk : 0 < (seedOf Q0 ks).B p k) (hkq : 0 < (seedOf Q0 ks).B k q)
    (hpq : (seedOf Q0 ks).B p q = 0) (hpq' : p ≠ q) :
    (seedOf Q0 (ks ++ [k])).B p q = (seedOf Q0 ks).B p k * (seedOf Q0 ks).B k q ∧
    (if 0 < aT Q0 (ks ++ [k]) p q then (1 : ℤ) else 0) =
      (if 0 < aT Q0 ks p k then 1 else 0) + (if 0 < aT Q0 ks k q then 1 else 0) := by
  have hBskew := seedB_skew hskew hup ks
  have hp : p ≠ k := ne_of_B_pos hskew hup hpk
  have hq : q ≠ k := (ne_of_B_pos hskew hup hkq).symm
  have hkp : (seedOf Q0 ks).B k p < 0 := by rw [hBskew]; linarith
  refine ⟨?_, ?_⟩
  · rw [seedB_mutate hskew hup]
    simp only [mutate, hp, hq, or_self, if_false, hpq]
    rw [show pos ((seedOf Q0 ks).B p k) = (seedOf Q0 ks).B p k from max_eq_left hpk.le,
      show pos ((seedOf Q0 ks).B k q) = (seedOf Q0 ks).B k q from max_eq_left hkq.le,
      show pos (-(seedOf Q0 ks).B p k) = 0 from max_eq_right (by linarith)]
    ring
  rw [aT_mutate hskew hup ks k hp hq, aT_zero hskew hup ks hpq' hpq]
  by_cases hg : Nonneg ((seedOf Q0 ks).cvec k)
  · have hmp : mcoef (seedOf Q0 ks) k p = 0 := by
      simp only [mcoef, if_pos hg]; exact max_eq_right hkp.le
    have hmq : mcoef (seedOf Q0 ks) k q = (seedOf Q0 ks).B k q := by
      simp only [mcoef, if_pos hg]; exact max_eq_left hkq.le
    have hneg := green_out hskew hup ks hg hkq
    rw [hmp, hmq, if_neg (not_lt.2 hneg.le)]
    by_cases ha : 0 < aT Q0 ks p k
    · rw [if_pos ha, if_pos (by nlinarith)]; norm_num
    · rw [if_neg ha, if_neg (by nlinarith)]; norm_num
  · have hmp : mcoef (seedOf Q0 ks) k p = (seedOf Q0 ks).B p k := by
      simp only [mcoef, if_neg hg]; rw [hBskew, neg_neg]; exact max_eq_left hpk.le
    have hmq : mcoef (seedOf Q0 ks) k q = 0 := by
      simp only [mcoef, if_neg hg]; exact max_eq_right (by linarith)
    have hneg := red_in hskew hup ks hg hpk
    rw [hmp, hmq, if_neg (not_lt.2 hneg.le)]
    by_cases ha : 0 < aT Q0 ks k q
    · rw [if_pos ha, if_pos (by nlinarith)]; norm_num
    · rw [if_neg ha, if_neg (by nlinarith)]; norm_num

/-- **Non-oriented triangles**: `p → k → q` and `p → q`. -/
lemma triangle_core (ks : List (Fin n)) (k : Fin n) {p q : Fin n}
    (hpk : 0 < (seedOf Q0 ks).B p k) (hkq : 0 < (seedOf Q0 ks).B k q)
    (hpq : 0 < (seedOf Q0 ks).B p q) :
    (if 0 < aT Q0 ks p q then (1 : ℤ) else 0) =
      (if 0 < aT Q0 ks p k then 1 else 0) + (if 0 < aT Q0 ks k q then 1 else 0) := by
  have hBskew := seedB_skew hskew hup ks
  have hp : p ≠ k := ne_of_B_pos hskew hup hpk
  have hq : q ≠ k := (ne_of_B_pos hskew hup hkq).symm
  have hpq' : p ≠ q := ne_of_B_pos hskew hup hpq
  have hkp : (seedOf Q0 ks).B k p < 0 := by rw [hBskew]; linarith
  set b1 := (seedOf Q0 ks).B p k
  set b2 := (seedOf Q0 ks).B k q
  set b3 := (seedOf Q0 ks).B p q
  -- `b'_pq = b_pq + b_pk b_kq` and `|a'_pq| = |b'_pq|`
  have hB' : (seedOf Q0 (ks ++ [k])).B p q = b3 + b1 * b2 := by
    rw [seedB_mutate hskew hup]
    simp only [mutate, hp, hq, or_self, if_false]
    rw [show pos b1 = b1 from max_eq_left hpk.le, show pos b2 = b2 from max_eq_left hkq.le,
      show pos (-b1) = 0 from max_eq_right (by linarith)]
    ring
  have habs' := aT_abs hskew hup (ks ++ [k]) hpq'
  rw [hB', aT_mutate hskew hup ks k hp hq] at habs'
  have h3 : aT Q0 ks p q = b3 ∨ aT Q0 ks p q = -b3 := by
    have := aT_abs hskew hup ks hpq'; rw [abs_of_pos hpq] at this
    exact abs_eq hpq.le |>.1 this
  have hb12 : 0 < b1 * b2 := mul_pos hpk hkq
  have habs'' : |aT Q0 ks p q + mcoef (seedOf Q0 ks) k q * aT Q0 ks p k +
      mcoef (seedOf Q0 ks) k p * aT Q0 ks k q +
        mcoef (seedOf Q0 ks) k p * mcoef (seedOf Q0 ks) k q * 2| = b3 + b1 * b2 := by
    rw [habs', abs_of_pos (by linarith)]
  by_cases hg : Nonneg ((seedOf Q0 ks).cvec k)
  · have hmp : mcoef (seedOf Q0 ks) k p = 0 := by
      simp only [mcoef, if_pos hg]; exact max_eq_right hkp.le
    have hmq : mcoef (seedOf Q0 ks) k q = b2 := by
      simp only [mcoef, if_pos hg]; exact max_eq_left hkq.le
    have hneg := green_out hskew hup ks hg hkq
    rw [hmp, hmq] at habs''
    have h1 : aT Q0 ks p k = b1 ∨ aT Q0 ks p k = -b1 := by
      have := aT_abs hskew hup ks hp; rw [abs_of_pos hpk] at this
      exact abs_eq hpk.le |>.1 this
    rw [if_neg (not_lt.2 hneg.le), add_zero]
    rcases h3 with h3 | h3 <;> rcases h1 with h1 | h1 <;> rw [h3, h1] at habs'' <;>
      rw [h3, h1]
    · rw [if_pos hpq, if_pos hpk]
    · exfalso
      rcases abs_cases (b3 + b2 * -b1 + 0 * aT Q0 ks k q + 0 * b2 * 2) with ⟨h, -⟩ | ⟨h, -⟩ <;>
        nlinarith
    · exfalso
      rcases abs_cases (-b3 + b2 * b1 + 0 * aT Q0 ks k q + 0 * b2 * 2) with ⟨h, -⟩ | ⟨h, -⟩ <;>
        nlinarith
    · rw [if_neg (by linarith), if_neg (by linarith)]
  · have hmp : mcoef (seedOf Q0 ks) k p = b1 := by
      simp only [mcoef, if_neg hg]; rw [hBskew, neg_neg]; exact max_eq_left hpk.le
    have hmq : mcoef (seedOf Q0 ks) k q = 0 := by
      simp only [mcoef, if_neg hg]; exact max_eq_right (by linarith)
    have hneg := red_in hskew hup ks hg hpk
    rw [hmp, hmq] at habs''
    have h2 : aT Q0 ks k q = b2 ∨ aT Q0 ks k q = -b2 := by
      have := aT_abs hskew hup ks (Ne.symm hq); rw [abs_of_pos hkq] at this
      exact abs_eq hkq.le |>.1 this
    rw [if_neg (not_lt.2 hneg.le), zero_add]
    rcases h3 with h3 | h3 <;> rcases h2 with h2 | h2 <;> rw [h3, h2] at habs'' <;>
      rw [h3, h2]
    · rw [if_pos hpq, if_pos hkq]
    · exfalso
      rcases abs_cases (b3 + 0 * aT Q0 ks p k + b1 * -b2 + b1 * 0 * 2) with ⟨h, -⟩ | ⟨h, -⟩ <;>
        nlinarith
    · exfalso
      rcases abs_cases (-b3 + 0 * aT Q0 ks p k + b1 * b2 + b1 * 0 * 2) with ⟨h, -⟩ | ⟨h, -⟩ <;>
        nlinarith
    · rw [if_neg (by linarith), if_neg (by linarith)]

/-- **Sources**: mutating at `k` with `k → p`, `k → q` keeps the signed count of the two edges. -/
lemma source_core (ks : List (Fin n)) (k : Fin n) {p q : Fin n}
    (hkp : 0 < (seedOf Q0 ks).B k p) (hkq : 0 < (seedOf Q0 ks).B k q) :
    ((if 0 < (seedOf Q0 (ks ++ [k])).B p k ∧ 0 < aT Q0 (ks ++ [k]) p k then (1 : ℤ) else 0) -
        (if (seedOf Q0 (ks ++ [k])).B p k < 0 ∧ 0 < aT Q0 (ks ++ [k]) p k then 1 else 0)) +
      ((if 0 < (seedOf Q0 (ks ++ [k])).B k q ∧ 0 < aT Q0 (ks ++ [k]) k q then 1 else 0) -
        (if (seedOf Q0 (ks ++ [k])).B k q < 0 ∧ 0 < aT Q0 (ks ++ [k]) k q then 1 else 0)) =
    ((if 0 < (seedOf Q0 ks).B p k ∧ 0 < aT Q0 ks p k then 1 else 0) -
        (if (seedOf Q0 ks).B p k < 0 ∧ 0 < aT Q0 ks p k then 1 else 0)) +
      ((if 0 < (seedOf Q0 ks).B k q ∧ 0 < aT Q0 ks k q then 1 else 0) -
        (if (seedOf Q0 ks).B k q < 0 ∧ 0 < aT Q0 ks k q then 1 else 0)) := by
  have hBskew := seedB_skew hskew hup ks
  have hp : p ≠ k := (ne_of_B_pos hskew hup hkp).symm
  have hq : q ≠ k := (ne_of_B_pos hskew hup hkq).symm
  have hpk : (seedOf Q0 ks).B p k < 0 := by rw [hBskew]; linarith
  have hB1 : (seedOf Q0 (ks ++ [k])).B p k = (seedOf Q0 ks).B k p := by
    rw [seedB_mutate hskew hup]; simp only [mutate, or_true, if_true]; rw [hBskew, neg_neg]
  have hB2 : (seedOf Q0 (ks ++ [k])).B k q = -(seedOf Q0 ks).B k q := by
    rw [seedB_mutate hskew hup]; simp only [mutate, true_or, if_true]
  have ha1 : aT Q0 (ks ++ [k]) p k = -(aT Q0 ks k p + mcoef (seedOf Q0 ks) k p * 2) := by
    rw [aT_symm hskew hup, aT_mutate_k hskew hup ks k hp]
  have ha2 := aT_mutate_k hskew hup ks k hq
  rw [hB1, hB2, ha1, ha2, aT_symm hskew hup ks p k]
  have hkq' : ¬ (-(seedOf Q0 ks).B k q) > 0 := by linarith
  simp only [hkp, hpk, hkq, true_and, not_lt.2 hpk.le, not_lt.2 hkp.le, not_lt.2 hkq.le, false_and,
    if_false, neg_neg_iff_pos, neg_pos.not, show ¬ (0 < -(seedOf Q0 ks).B k q) by linarith,
    show -(seedOf Q0 ks).B k q < 0 by linarith]
  by_cases hg : Nonneg ((seedOf Q0 ks).cvec k)
  · have hmp : mcoef (seedOf Q0 ks) k p = (seedOf Q0 ks).B k p := by
      simp only [mcoef, if_pos hg]; exact max_eq_left hkp.le
    have hmq : mcoef (seedOf Q0 ks) k q = (seedOf Q0 ks).B k q := by
      simp only [mcoef, if_pos hg]; exact max_eq_left hkq.le
    have e1 := green_out hskew hup ks hg hkp
    have e2 := green_out hskew hup ks hg hkq
    have f1 := aT_abs hskew hup ks (Ne.symm hp)
    have f2 := aT_abs hskew hup ks (Ne.symm hq)
    rw [abs_of_neg e1, abs_of_pos hkp] at f1
    rw [abs_of_neg e2, abs_of_pos hkq] at f2
    rw [hmp, hmq, if_neg (not_lt.2 e1.le), if_neg (not_lt.2 e2.le),
      if_neg (by linarith), if_neg (by linarith)]
  · have hmp : mcoef (seedOf Q0 ks) k p = 0 := by
      simp only [mcoef, if_neg hg]; exact max_eq_right (by linarith)
    have hmq : mcoef (seedOf Q0 ks) k q = 0 := by
      simp only [mcoef, if_neg hg]; exact max_eq_right (by linarith)
    have n1 : aT Q0 ks k p ≠ 0 := fun h => by
      have := aT_abs hskew hup ks (Ne.symm hp); rw [h, abs_zero] at this
      have := abs_pos.2 hkp.ne'; linarith
    have n2 : aT Q0 ks k q ≠ 0 := fun h => by
      have := aT_abs hskew hup ks (Ne.symm hq); rw [h, abs_zero] at this
      have := abs_pos.2 hkq.ne'; linarith
    rw [hmp, hmq]
    simp only [zero_mul, add_zero]
    rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2 <;>
      simp [h1, h2, not_lt.2 h1.le, not_lt.2 h2.le]

end Seven

/-! ### Signed counts on cycles -/

/-- An edge `x – y` traversed from `x` to `y`: `+1` for an arrow `x → y` with `a > 0`, `-1` for an
arrow `y → x` with `a > 0`. -/
def edgeT (B : Mat n) (a : Fin n → Fin n → ℤ) (x y : Fin n) : ℤ :=
  (if 0 < B x y ∧ 0 < a x y then 1 else 0) - (if B x y < 0 ∧ 0 < a x y then 1 else 0)

/-- The signed count of edges with `a > 0` along a cycle. -/
def cntA (B : Mat n) (a : Fin n → Fin n → ℤ) {ℓ : ℕ} (w : Fin ℓ → Fin n) : ℤ :=
  ∑ i, edgeT B a (w i) (w (finRotate ℓ i))

/-- The value required by `Λ`. -/
def expV (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : ℤ :=
  if IsFwd B w then 1 else if IsBwd B w then -1 else 0

lemma edgeT_pos {B : Mat n} {a : Fin n → Fin n → ℤ} {x y : Fin n} (h : 0 < B x y) :
    edgeT B a x y = if 0 < a x y then 1 else 0 := by
  unfold edgeT; by_cases ha : 0 < a x y <;> simp [h, ha, not_lt.2 h.le]

lemma edgeT_neg {B : Mat n} {a : Fin n → Fin n → ℤ} {x y : Fin n} (h : B x y < 0) :
    edgeT B a x y = -(if 0 < a x y then 1 else 0) := by
  unfold edgeT; by_cases ha : 0 < a x y <;> simp [h, ha, not_lt.2 h.le]

lemma edgeT_congr {B B' : Mat n} {a a' : Fin n → Fin n → ℤ} {x y : Fin n} (hB : B' x y = B x y)
    (ha : a' x y = a x y) : edgeT B' a' x y = edgeT B a x y := by
  unfold edgeT; rw [hB, ha]

/-- Rotating a cycle. -/
def shiftW {m : ℕ} (s : Fin (m + 1)) (w : Fin (m + 1) → Fin n) : Fin (m + 1) → Fin n :=
  fun i => w (i + s)

/-- An arrow in and an arrow out at `w i` along the cycle. -/
def interiorAt (B : Mat n) {m : ℕ} (w : Fin (m + 1) → Fin n) (i : Fin (m + 1)) : Prop :=
  (0 < B (w (i - 1)) (w i) ∧ 0 < B (w i) (w (i + 1))) ∨
    (B (w (i - 1)) (w i) < 0 ∧ B (w i) (w (i + 1)) < 0)

/-- `w i` is a source of the cycle. -/
def sourceAt (B : Mat n) {m : ℕ} (w : Fin (m + 1) → Fin n) (i : Fin (m + 1)) : Prop :=
  0 < B (w i) (w (i - 1)) ∧ 0 < B (w i) (w (i + 1))

section Shift

variable {B : Mat n} {m : ℕ} (s : Fin (m + 1)) {w : Fin (m + 1) → Fin n}

lemma shiftW_chordless (h : IsChordlessCycle B w) : IsChordlessCycle B (shiftW s w) where
  three := h.three
  inj := h.inj.comp (add_left_injective s)
  adj i := by
    have := h.adj (i + s)
    rw [finRotate_succ_apply] at this ⊢
    simpa only [shiftW, add_right_comm i 1 s] using this
  chordless i j hij h1 h2 := by
    rw [finRotate_succ_apply] at h1 h2
    have := h.chordless (i + s) (j + s) (fun e => hij (add_right_cancel e))
      (by rw [finRotate_succ_apply]; intro e; apply h1; rw [add_right_comm] at e
          exact add_right_cancel e)
      (by rw [finRotate_succ_apply]; intro e; apply h2; rw [add_right_comm] at e
          exact add_right_cancel e)
    simpa only [shiftW] using this

lemma shiftW_cnt (a : Fin n → Fin n → ℤ) : cntA B a (shiftW s w) = cntA B a w := by
  unfold cntA shiftW
  simp only [finRotate_succ_apply]
  simp_rw [add_right_comm _ (1 : Fin (m + 1)) s]
  exact Equiv.sum_comp (Equiv.addRight s) (fun i => edgeT B a (w i) (w (i + 1)))

lemma shiftW_fwd : IsFwd B (shiftW s w) ↔ IsFwd B w := by
  unfold IsFwd shiftW
  simp only [finRotate_succ_apply]
  constructor
  · intro h i
    have := h (i - s)
    rwa [add_right_comm (i - s) 1 s, sub_add_cancel] at this
  · intro h i
    rw [add_right_comm i 1 s]; exact h (i + s)

lemma shiftW_bwd : IsBwd B (shiftW s w) ↔ IsBwd B w := by
  unfold IsBwd shiftW
  simp only [finRotate_succ_apply]
  constructor
  · intro h i
    have := h (i - s)
    rwa [add_right_comm (i - s) 1 s, sub_add_cancel] at this
  · intro h i
    rw [add_right_comm i 1 s]; exact h (i + s)

lemma shiftW_expV : expV B (shiftW s w) = expV B w := by
  unfold expV; simp only [shiftW_fwd, shiftW_bwd]

lemma interiorAt_shift (j : Fin (m + 1)) :
    interiorAt B (shiftW s w) j ↔ interiorAt B w (j + s) := by
  unfold interiorAt shiftW
  rw [show j - 1 + s = j + s - 1 by abel, show j + 1 + s = j + s + 1 by abel]

lemma sourceAt_shift (j : Fin (m + 1)) : sourceAt B (shiftW s w) j ↔ sourceAt B w (j + s) := by
  unfold sourceAt shiftW
  rw [show j - 1 + s = j + s - 1 by abel, show j + 1 + s = j + s + 1 by abel]

end Shift

/-! ### Index bookkeeping for `Fin (m + 2)` -/

section Index

variable {m : ℕ}

lemma last_sub_one : (Fin.last (m + 1) - 1 : Fin (m + 1 + 1)) = Fin.castSucc (Fin.last m) := by
  rw [sub_eq_iff_eq_add, Fin.coeSucc_eq_succ, Fin.succ_last]

lemma zero_sub_one' : (0 - 1 : Fin (m + 1 + 1)) = Fin.last (m + 1) := by
  rw [sub_eq_iff_eq_add, Fin.last_add_one]

lemma rot_castSucc_last :
    finRotate (m + 1 + 1) (Fin.castSucc (Fin.last m)) = Fin.last (m + 1) := by
  rw [finRotate_succ_apply, Fin.coeSucc_eq_succ, Fin.succ_last]

lemma rot_castSucc {j : Fin (m + 1)} (hj : j ≠ Fin.last m) :
    finRotate (m + 1 + 1) (Fin.castSucc j) = Fin.castSucc (finRotate (m + 1) j) := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last j).ne, Fin.val_castSucc, Fin.val_castSucc,
    coe_finRotate_of_ne_last hj]

lemma fin_cases3 (i : Fin (m + 1 + 1)) : i = Fin.last (m + 1) ∨ i = Fin.castSucc (Fin.last m) ∨
    ∃ j : Fin (m + 1), j ≠ Fin.last m ∧ i = Fin.castSucc j := by
  by_cases h : i = Fin.last (m + 1)
  · exact Or.inl h
  by_cases h2 : i = Fin.castSucc (Fin.last m)
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ⟨i.castPred h, fun e => h2 ?_, (Fin.castSucc_castPred i h).symm⟩)
  rw [← e, Fin.castSucc_castPred]

end Index


/-- Vertices of the cycle joined to `w last` are its two neighbours. -/
lemma nonadj_last {m : ℕ} {B : Mat n} {w : Fin (m + 1 + 1) → Fin n} (hw : IsChordlessCycle B w)
    {i : Fin (m + 1 + 1)} (h1 : i ≠ Fin.last (m + 1)) (h2 : i ≠ 0)
    (h3 : i ≠ Fin.castSucc (Fin.last m)) : B (w (Fin.last (m + 1))) (w i) = 0 :=
  hw.chordless _ _ (Ne.symm h1) (by rw [finRotate_last]; exact h2)
    (fun e => h3 ((finRotate _).injective (rot_castSucc_last.trans e)).symm)

lemma sum3_eq_one {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : P ∨ Q ∨ R)
    (hPQ : ¬ (P ∧ Q)) (hQR : ¬ (Q ∧ R)) (hRP : ¬ (R ∧ P)) :
    (if P then (1 : ℤ) else 0) + (if Q then 1 else 0) + (if R then 1 else 0) = 1 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp_all

section Cycles

variable {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
include hskew hup

/-- Edges of the cycle away from `k = w last` keep `b` and `a`. -/
lemma away_edge {m : ℕ} (hm : 2 ≤ m) (ks : List (Fin n)) {w : Fin (m + 1 + 1) → Fin n}
    (hw : IsChordlessCycle (seedOf Q0 ks).B w) {j : Fin (m + 1)} (hj : j ≠ Fin.last m) :
    (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (w (Fin.castSucc j))
        (w (Fin.castSucc (finRotate (m + 1) j))) =
      (seedOf Q0 ks).B (w (Fin.castSucc j)) (w (Fin.castSucc (finRotate (m + 1) j))) ∧
    aT Q0 (ks ++ [w (Fin.last (m + 1))]) (w (Fin.castSucc j))
        (w (Fin.castSucc (finRotate (m + 1) j))) =
      aT Q0 ks (w (Fin.castSucc j)) (w (Fin.castSucc (finRotate (m + 1) j))) := by
  have hjv := Fin.val_lt_last hj
  have hrv : ((finRotate (m + 1) j : Fin (m + 1)) : ℕ) = j + 1 := coe_finRotate_of_ne_last hj
  apply edge_unchanged hskew hup ks
  · exact fun e => (Fin.castSucc_lt_last j).ne (hw.inj e)
  · exact fun e => (Fin.castSucc_lt_last _).ne (hw.inj e)
  · by_cases hj0 : (j : ℕ) = 0
    · right
      apply nonadj_last hw <;> simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
        Fin.val_zero, hrv] <;> omega
    · left
      apply nonadj_last hw <;> simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last,
        Fin.val_zero] <;> omega

/-- **Reduction**: removing an interior vertex `(w (Fin.last (m + 1))) = w last` by mutating at it. -/
theorem reduce_last {m : ℕ} (hm : 2 ≤ m) (ks : List (Fin n)) {w : Fin (m + 1 + 1) → Fin n}
    (hw : IsChordlessCycle (seedOf Q0 ks).B w)
    (hint : interiorAt (seedOf Q0 ks).B w (Fin.last (m + 1))) :
    IsChordlessCycle (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (fun j => w (Fin.castSucc j)) ∧
    expV (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (fun j => w (Fin.castSucc j)) =
      expV (seedOf Q0 ks).B w ∧
    cntA (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (aT Q0 (ks ++ [w (Fin.last (m + 1))]))
      (fun j => w (Fin.castSucc j)) = cntA (seedOf Q0 ks).B (aT Q0 ks) w := by
  have hBskew : IsSkew (seedOf Q0 ks).B := seedB_skew hskew hup ks
  have hB'skew : IsSkew (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B := seedB_skew hskew hup (ks ++ [(w (Fin.last (m + 1)))])
  unfold interiorAt at hint
  rw [last_sub_one, Fin.last_add_one] at hint
  have hP0 : (Fin.castSucc (Fin.last m)) ≠ 0 := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_zero]; omega
  have hwP0 : w (Fin.castSucc (Fin.last m)) ≠ w 0 := fun e => hP0 (hw.inj e)
  have hPq : (seedOf Q0 ks).B (w (Fin.castSucc (Fin.last m))) (w 0) = 0 := by
    refine hw.chordless (Fin.castSucc (Fin.last m)) 0 hP0 ?_ ?_
    · rw [rot_castSucc_last]; simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.val_zero]; omega
    · rw [finRotate_succ_apply, zero_add]
      simp only [ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_last, Fin.val_one]; omega
  have hcore : (0 < (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (w (Fin.castSucc (Fin.last m))) (w 0) ↔ 0 < (seedOf Q0 ks).B (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1)))) ∧ ((seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (w (Fin.castSucc (Fin.last m))) (w 0) < 0 ↔ (seedOf Q0 ks).B (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))) < 0) ∧
      edgeT (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (aT Q0 (ks ++ [(w (Fin.last (m + 1)))])) (w (Fin.castSucc (Fin.last m))) (w 0) =
        edgeT (seedOf Q0 ks).B (aT Q0 ks) (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))) + edgeT (seedOf Q0 ks).B (aT Q0 ks) (w (Fin.last (m + 1))) (w 0) := by
    rcases hint with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨hb, hi⟩ := reduce_core hskew hup ks (w (Fin.last (m + 1))) h1 h2 hPq hwP0
      have hpos : 0 < (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (w (Fin.castSucc (Fin.last m))) (w 0) := by rw [hb]; exact mul_pos h1 h2
      refine ⟨⟨fun _ => h1, fun _ => hpos⟩,
        ⟨fun h => absurd h (not_lt.2 hpos.le), fun h => absurd h (not_lt.2 h1.le)⟩, ?_⟩
      rw [edgeT_pos hpos, edgeT_pos h1, edgeT_pos h2]; exact hi
    · have h1' : 0 < (seedOf Q0 ks).B (w (Fin.last (m + 1))) (w (Fin.castSucc (Fin.last m))) := by rw [hBskew]; linarith
      have h2' : 0 < (seedOf Q0 ks).B (w 0) (w (Fin.last (m + 1))) := by rw [hBskew]; linarith
      have hqp : (seedOf Q0 ks).B (w 0) (w (Fin.castSucc (Fin.last m))) = 0 := by rw [hBskew, hPq]; simp
      obtain ⟨hb, hi⟩ := reduce_core hskew hup ks (w (Fin.last (m + 1))) h2' h1' hqp hwP0.symm
      have hneg : (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (w (Fin.castSucc (Fin.last m))) (w 0) < 0 := by
        rw [hB'skew, hb]; exact neg_neg_of_pos (mul_pos h2' h1')
      refine ⟨⟨fun h => absurd h (not_lt.2 hneg.le), fun h => absurd h (not_lt.2 h1.le)⟩,
        ⟨fun _ => h1, fun _ => hneg⟩, ?_⟩
      rw [edgeT_neg hneg, edgeT_neg h1, edgeT_neg h2, aT_symm hskew hup (ks ++ [(w (Fin.last (m + 1)))]) (w (Fin.castSucc (Fin.last m))) (w 0),
        aT_symm hskew hup ks (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))), aT_symm hskew hup ks (w (Fin.last (m + 1))) (w 0), hi]
      ring
  have hadjP : (seedOf Q0 ks).B (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))) ≠ 0 := by have := hw.adj (Fin.castSucc (Fin.last m)); rwa [rot_castSucc_last] at this
  refine ⟨⟨by omega, hw.inj.comp (Fin.castSucc_injective _), fun j => ?_,
    fun i j hij h1 h2 => ?_⟩, ?_, ?_⟩
  · -- adjacency
    by_cases hj : j = Fin.last m
    · subst hj
      simp only [finRotate_last, Fin.castSucc_zero]
      rcases lt_or_gt_of_ne hadjP with h | h
      · exact (hcore.2.1.2 h).ne
      · exact (hcore.1.2 h).ne'
    · try dsimp only
      rw [(away_edge hskew hup hm ks hw hj).1]
      have := hw.adj (Fin.castSucc j); rwa [rot_castSucc hj] at this
  · -- chords
    try dsimp only
    have hc2 : ∀ i j : Fin (m + 1), j ≠ finRotate (m + 1) i →
        Fin.castSucc j ≠ finRotate (m + 1 + 1) (Fin.castSucc i) := by
      intro i j h
      by_cases hi : i = Fin.last m
      · subst hi; rw [rot_castSucc_last]; exact (Fin.castSucc_lt_last j).ne
      · rw [rot_castSucc hi]; exact fun e => h (Fin.castSucc_injective _ e)
    have hBij : (seedOf Q0 ks).B (w (Fin.castSucc i)) (w (Fin.castSucc j)) = 0 :=
      hw.chordless _ _ (fun e => hij (Fin.castSucc_injective _ e)) (hc2 i j h1)
        (hc2 j i h2)
    have hiL : w (Fin.castSucc i) ≠ (w (Fin.last (m + 1))) := fun e => (Fin.castSucc_lt_last i).ne (hw.inj e)
    have hjL : w (Fin.castSucc j) ≠ (w (Fin.last (m + 1))) := fun e => (Fin.castSucc_lt_last j).ne (hw.inj e)
    by_cases hA : (seedOf Q0 ks).B (w (Fin.last (m + 1))) (w (Fin.castSucc i)) = 0
    · rw [(edge_unchanged hskew hup ks (w (Fin.last (m + 1))) hiL hjL (Or.inl hA)).1, hBij]
    by_cases hA' : (seedOf Q0 ks).B (w (Fin.last (m + 1))) (w (Fin.castSucc j)) = 0
    · rw [(edge_unchanged hskew hup ks (w (Fin.last (m + 1))) hiL hjL (Or.inr hA')).1, hBij]
    exfalso
    have hi' : Fin.castSucc i = 0 ∨ Fin.castSucc i = (Fin.castSucc (Fin.last m)) := by
      by_contra hc; push Not at hc
      exact hA (nonadj_last hw (Fin.castSucc_lt_last i).ne hc.1 hc.2)
    have hj' : Fin.castSucc j = 0 ∨ Fin.castSucc j = (Fin.castSucc (Fin.last m)) := by
      by_contra hc; push Not at hc
      exact hA' (nonadj_last hw (Fin.castSucc_lt_last j).ne hc.1 hc.2)
    have hz : ∀ x : Fin (m + 1), Fin.castSucc x = 0 → x = 0 := fun x hx =>
      Fin.castSucc_injective _ (by rw [hx, Fin.castSucc_zero])
    have hl : ∀ x : Fin (m + 1), Fin.castSucc x = (Fin.castSucc (Fin.last m)) → x = Fin.last m := fun x hx =>
      Fin.castSucc_injective _ hx
    rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
    · exact hij (Fin.castSucc_injective _ (hi'.trans hj'.symm))
    · rw [hz i hi', hl j hj', finRotate_last] at h2; exact h2 rfl
    · rw [hl i hi', hz j hj', finRotate_last] at h1; exact h1 rfl
    · exact hij (Fin.castSucc_injective _ (hi'.trans hj'.symm))
  · -- orientation
    have hfwd : IsFwd (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (fun j => w (Fin.castSucc j)) ↔ IsFwd (seedOf Q0 ks).B w := by
      unfold IsFwd
      constructor
      · intro h i
        have hl := h (Fin.last m)
        simp only [finRotate_last, Fin.castSucc_zero] at hl
        rcases fin_cases3 i with rfl | rfl | ⟨j, hj, rfl⟩
        · rw [finRotate_last]
          rcases hint with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact h2
          · exact absurd (hcore.1.1 hl) (not_lt.2 h1.le)
        · rw [rot_castSucc_last]; exact hcore.1.1 hl
        · rw [rot_castSucc hj, ← (away_edge hskew hup hm ks hw hj).1]; exact h j
      · intro h j
        by_cases hj : j = Fin.last m
        · subst hj
          simp only [finRotate_last, Fin.castSucc_zero]
          have := h (Fin.castSucc (Fin.last m)); rw [rot_castSucc_last] at this; exact hcore.1.2 this
        · try dsimp only
          rw [(away_edge hskew hup hm ks hw hj).1, ← rot_castSucc hj]; exact h _
    have hbwd : IsBwd (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (fun j => w (Fin.castSucc j)) ↔ IsBwd (seedOf Q0 ks).B w := by
      unfold IsBwd
      constructor
      · intro h i
        have hl := h (Fin.last m)
        simp only [finRotate_last, Fin.castSucc_zero] at hl
        rcases fin_cases3 i with rfl | rfl | ⟨j, hj, rfl⟩
        · rw [finRotate_last]
          rcases hint with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd (hcore.2.1.1 hl) (not_lt.2 h1.le)
          · exact h2
        · rw [rot_castSucc_last]; exact hcore.2.1.1 hl
        · rw [rot_castSucc hj, ← (away_edge hskew hup hm ks hw hj).1]; exact h j
      · intro h j
        by_cases hj : j = Fin.last m
        · subst hj
          simp only [finRotate_last, Fin.castSucc_zero]
          have := h (Fin.castSucc (Fin.last m)); rw [rot_castSucc_last] at this; exact hcore.2.1.2 this
        · try dsimp only
          rw [(away_edge hskew hup hm ks hw hj).1, ← rot_castSucc hj]; exact h _
    unfold expV; simp only [hfwd, hbwd]
  · -- the count
    unfold cntA
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum : ∑ j : Fin m, edgeT (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (aT Q0 (ks ++ [(w (Fin.last (m + 1)))])) (w (Fin.castSucc (Fin.castSucc j)))
        (w (Fin.castSucc (finRotate (m + 1) (Fin.castSucc j)))) =
        ∑ j : Fin m, edgeT (seedOf Q0 ks).B (aT Q0 ks) (w (Fin.castSucc (Fin.castSucc j)))
          (w (finRotate (m + 1 + 1) (Fin.castSucc (Fin.castSucc j)))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (Fin.castSucc j : Fin (m + 1)) ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
      obtain ⟨e1, e2⟩ := away_edge hskew hup hm ks hw hj
      rw [rot_castSucc hj]; exact edgeT_congr e1 e2
    rw [hsum]
    simp only [finRotate_last, Fin.castSucc_zero, rot_castSucc_last]
    rw [hcore.2.2]
    ring

/-- **Sources**: mutating at a source `(w (Fin.last (m + 1))) = w last` keeps the cycle and its count, and makes `w 0`
interior. -/
theorem source_last {m : ℕ} (hm : 2 ≤ m) (ks : List (Fin n)) {w : Fin (m + 1 + 1) → Fin n}
    (hw : IsChordlessCycle (seedOf Q0 ks).B w)
    (hsrc : sourceAt (seedOf Q0 ks).B w (Fin.last (m + 1)))
    (hno : ¬ interiorAt (seedOf Q0 ks).B w 0) :
    IsChordlessCycle (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B w ∧
    expV (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B w = expV (seedOf Q0 ks).B w ∧
    cntA (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (aT Q0 (ks ++ [w (Fin.last (m + 1))])) w =
      cntA (seedOf Q0 ks).B (aT Q0 ks) w ∧
    interiorAt (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B w 0 := by
  have hBskew : IsSkew (seedOf Q0 ks).B := seedB_skew hskew hup ks
  unfold sourceAt at hsrc
  rw [last_sub_one, Fin.last_add_one] at hsrc
  obtain ⟨hkP, hk0⟩ := hsrc
  have hPk : (seedOf Q0 ks).B (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))) < 0 := by rw [hBskew]; linarith
  have hB'kx : ∀ x, (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (w (Fin.last (m + 1))) x = -(seedOf Q0 ks).B (w (Fin.last (m + 1))) x := fun x => by
    rw [seedB_mutate hskew hup]; simp [mutate]
  have hB'xk : ∀ x, (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B x (w (Fin.last (m + 1))) = -(seedOf Q0 ks).B x (w (Fin.last (m + 1))) := fun x => by
    rw [seedB_mutate hskew hup]; simp [mutate]
  have h1L : (1 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_last]; omega
  have h10 : (1 : Fin (m + 1 + 1)) ≠ 0 := by simp only [ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_zero]; omega
  have h1P : (1 : Fin (m + 1 + 1)) ≠ (Fin.castSucc (Fin.last m)) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_one, Fin.val_castSucc, Fin.val_last]; omega
  have h0L : (0 : Fin (m + 1 + 1)) ≠ Fin.last (m + 1) := by
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]; omega
  have hn1 : (seedOf Q0 ks).B (w (Fin.last (m + 1))) (w 1) = 0 := nonadj_last hw h1L h10 h1P
  have hw0k : w 0 ≠ (w (Fin.last (m + 1))) := fun e => h0L (hw.inj e)
  have hw1k : w 1 ≠ (w (Fin.last (m + 1))) := fun e => h1L (hw.inj e)
  have h01 : (seedOf Q0 ks).B (w 0) (w 1) < 0 := by
    unfold interiorAt at hno
    rw [zero_sub_one', zero_add] at hno
    have hne : (seedOf Q0 ks).B (w 0) (w 1) ≠ 0 := by
      have := hw.adj 0; rwa [finRotate_succ_apply, zero_add] at this
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · exact absurd (Or.inl ⟨hk0, h⟩) hno
  have hnf : ¬ IsFwd (seedOf Q0 ks).B w := fun h => by have := h (Fin.castSucc (Fin.last m)); rw [rot_castSucc_last] at this; linarith
  have hnb : ¬ IsBwd (seedOf Q0 ks).B w := fun h => by
    have := h (Fin.last (m + 1)); rw [finRotate_last] at this; linarith
  refine ⟨⟨hw.three, hw.inj, fun i => ?_, fun i j hij h1 h2 => ?_⟩, ?_, ?_, ?_⟩
  · rcases fin_cases3 i with rfl | rfl | ⟨j, hj, rfl⟩
    · rw [finRotate_last, hB'kx]; exact neg_ne_zero.2 hk0.ne'
    · rw [rot_castSucc_last, hB'xk]; exact neg_ne_zero.2 hPk.ne
    · rw [rot_castSucc hj, (away_edge hskew hup hm ks hw hj).1]
      have := hw.adj (Fin.castSucc j); rwa [rot_castSucc hj] at this
  · have hB0 := hw.chordless i j hij h1 h2
    by_cases hiL : i = Fin.last (m + 1)
    · subst hiL; rw [hB'kx, hB0, neg_zero]
    by_cases hjL : j = Fin.last (m + 1)
    · subst hjL; rw [hB'xk, hB0, neg_zero]
    have hik : w i ≠ (w (Fin.last (m + 1))) := fun e => hiL (hw.inj e)
    have hjk : w j ≠ (w (Fin.last (m + 1))) := fun e => hjL (hw.inj e)
    by_cases hA : (seedOf Q0 ks).B (w (Fin.last (m + 1))) (w i) = 0
    · rw [(edge_unchanged hskew hup ks (w (Fin.last (m + 1))) hik hjk (Or.inl hA)).1, hB0]
    by_cases hA' : (seedOf Q0 ks).B (w (Fin.last (m + 1))) (w j) = 0
    · rw [(edge_unchanged hskew hup ks (w (Fin.last (m + 1))) hik hjk (Or.inr hA')).1, hB0]
    have hi' : i = 0 ∨ i = (Fin.castSucc (Fin.last m)) := by
      by_contra hc; push Not at hc; exact hA (nonadj_last hw hiL hc.1 hc.2)
    have hj' : j = 0 ∨ j = (Fin.castSucc (Fin.last m)) := by
      by_contra hc; push Not at hc; exact hA' (nonadj_last hw hjL hc.1 hc.2)
    have hki : 0 < (seedOf Q0 ks).B (w (Fin.last (m + 1))) (w i) := by rcases hi' with rfl | rfl <;> assumption
    have hkj : 0 < (seedOf Q0 ks).B (w (Fin.last (m + 1))) (w j) := by rcases hj' with rfl | rfl <;> assumption
    rw [seedB_mutate hskew hup]
    simp only [mutate, hik, hjk, or_self, if_false]
    rw [hB0, show pos ((seedOf Q0 ks).B (w i) (w (Fin.last (m + 1)))) = 0 from max_eq_right (by rw [hBskew]; linarith),
      show pos (-(seedOf Q0 ks).B (w (Fin.last (m + 1))) (w j)) = 0 from max_eq_right (by linarith)]
    ring
  · have hnf' : ¬ IsFwd (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B w := fun h => by
      have := h (Fin.last (m + 1)); rw [finRotate_last, hB'kx] at this; linarith
    have hnb' : ¬ IsBwd (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B w := fun h => by
      have := h (Fin.castSucc (Fin.last m)); rw [rot_castSucc_last, hB'xk] at this; linarith
    unfold expV; simp only [hnf, hnb, hnf', hnb', if_false]
  · unfold cntA
    conv_lhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum : ∑ j : Fin m, edgeT (seedOf Q0 (ks ++ [w (Fin.last (m + 1))])).B (aT Q0 (ks ++ [(w (Fin.last (m + 1)))])) (w (Fin.castSucc (Fin.castSucc j)))
        (w (finRotate (m + 1 + 1) (Fin.castSucc (Fin.castSucc j)))) =
        ∑ j : Fin m, edgeT (seedOf Q0 ks).B (aT Q0 ks) (w (Fin.castSucc (Fin.castSucc j)))
          (w (finRotate (m + 1 + 1) (Fin.castSucc (Fin.castSucc j)))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (Fin.castSucc j : Fin (m + 1)) ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
      obtain ⟨e1, e2⟩ := away_edge hskew hup hm ks hw hj
      rw [rot_castSucc hj]; exact edgeT_congr e1 e2
    rw [hsum]
    simp only [finRotate_last, rot_castSucc_last]
    have hs := source_core hskew hup ks (w (Fin.last (m + 1))) hkP hk0
    simp only [edgeT]
    linarith
  · unfold interiorAt
    rw [zero_sub_one', zero_add]
    right
    refine ⟨by rw [hB'kx]; linarith, ?_⟩
    rw [(edge_unchanged hskew hup ks (w (Fin.last (m + 1))) hw0k hw1k (Or.inr hn1)).1]; exact h01

/-- An oriented triangle has exactly one edge with `a > 0`. -/
lemma tri_oriented (ks : List (Fin n)) {x y z : Fin n} (hxy : 0 < (seedOf Q0 ks).B x y)
    (hyz : 0 < (seedOf Q0 ks).B y z) (hzx : 0 < (seedOf Q0 ks).B z x) :
    (if 0 < aT Q0 ks x y then (1 : ℤ) else 0) + (if 0 < aT Q0 ks y z then 1 else 0) +
      (if 0 < aT Q0 ks z x then 1 else 0) = 1 := by
  obtain ⟨σ, -, key, hrg⟩ := aT_order hskew hup ks
  have hp : ∀ {u v : Fin n}, 0 < (seedOf Q0 ks).B u v → (0 < aT Q0 ks u v ↔ ¬ opos σ u < opos σ v) :=
    fun {u v} h => by
      rw [key u v (ne_of_B_pos hskew hup h)]
      split_ifs with ho
      · exact ⟨fun h' => by linarith, fun h' => absurd ho h'⟩
      · exact ⟨fun _ => ho, fun _ => h⟩
  refine sum3_eq_one ?_ ?_ ?_ ?_
  · by_contra hc
    push Not at hc
    obtain ⟨c1, c2, c3⟩ := hc
    have d1 : opos σ x < opos σ y := by
      by_contra h; exact absurd ((hp hxy).2 h) (not_lt.2 c1)
    have d2 : opos σ y < opos σ z := by
      by_contra h; exact absurd ((hp hyz).2 h) (not_lt.2 c2)
    have d3 : opos σ z < opos σ x := by
      by_contra h; exact absurd ((hp hzx).2 h) (not_lt.2 c3)
    omega
  · rintro ⟨h1, h2⟩; exact (hrg y z hyz h2).1 (hrg x y hxy h1).2
  · rintro ⟨h1, h2⟩; exact (hrg z x hzx h2).1 (hrg y z hyz h1).2
  · rintro ⟨h1, h2⟩; exact (hrg x y hxy h2).1 (hrg z x hzx h1).2

/-- **Triangles.** -/
theorem cnt_triangle (ks : List (Fin n)) {w : Fin 3 → Fin n}
    (hw : IsChordlessCycle (seedOf Q0 ks).B w) :
    cntA (seedOf Q0 ks).B (aT Q0 ks) w = expV (seedOf Q0 ks).B w := by
  set B := (seedOf Q0 ks).B with hB
  have hBskew : IsSkew B := seedB_skew hskew hup ks
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have hsum : cntA B (aT Q0 ks) w = edgeT B (aT Q0 ks) (w 0) (w 1) +
      edgeT B (aT Q0 ks) (w 1) (w 2) + edgeT B (aT Q0 ks) (w 2) (w 0) := by
    unfold cntA; rw [Fin.sum_univ_three, r0, r1, r2]
  have hfwd : IsFwd B w ↔ 0 < B (w 0) (w 1) ∧ 0 < B (w 1) (w 2) ∧ 0 < B (w 2) (w 0) := by
    unfold IsFwd
    constructor
    · intro h
      exact ⟨by simpa [r0] using h 0, by simpa [r1] using h 1, by simpa [r2] using h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · simpa [r0] using h0
      · simpa [r1] using h1
      · simpa [r2] using h2
  have hbwd : IsBwd B w ↔ B (w 0) (w 1) < 0 ∧ B (w 1) (w 2) < 0 ∧ B (w 2) (w 0) < 0 := by
    unfold IsBwd
    constructor
    · intro h
      exact ⟨by simpa [r0] using h 0, by simpa [r1] using h 1, by simpa [r2] using h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · simpa [r0] using h0
      · simpa [r1] using h1
      · simpa [r2] using h2
  have e0 : B (w 0) (w 1) ≠ 0 := by simpa [r0] using hw.adj 0
  have e1 : B (w 1) (w 2) ≠ 0 := by simpa [r1] using hw.adj 1
  have e2 : B (w 2) (w 0) ≠ 0 := by simpa [r2] using hw.adj 2
  have sk : ∀ x y, B x y < 0 → 0 < B y x := fun x y h => by rw [hBskew]; linarith
  have hsy := aT_symm hskew hup ks
  rw [hsum]
  unfold expV
  simp only [hfwd, hbwd]
  rcases lt_or_gt_of_ne e0 with h0 | h0 <;> rcases lt_or_gt_of_ne e1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne e2 with h2 | h2
  · -- backward oriented
    rw [if_neg (fun h => absurd h.1 (not_lt.2 h0.le)), if_pos ⟨h0, h1, h2⟩,
      edgeT_neg h0, edgeT_neg h1, edgeT_neg h2]
    have := tri_oriented hskew hup ks (sk _ _ h2) (sk _ _ h1) (sk _ _ h0)
    rw [hsy (w 0) (w 2), hsy (w 2) (w 1), hsy (w 1) (w 0)] at this
    linear_combination -this
  · -- (−,−,+): middle `w 1`
    rw [if_neg (fun h => absurd h.1 (not_lt.2 h0.le)),
      if_neg (fun h => absurd h.2.2 (not_lt.2 h2.le)), edgeT_neg h0, edgeT_neg h1, edgeT_pos h2]
    have := triangle_core hskew hup ks (w 1) (sk _ _ h1) (sk _ _ h0) h2
    rw [hsy (w 2) (w 1), hsy (w 1) (w 0)] at this
    linear_combination this
  · -- (−,+,−): middle `w 0`
    rw [if_neg (fun h => absurd h.1 (not_lt.2 h0.le)),
      if_neg (fun h => absurd h.2.1 (not_lt.2 h1.le)), edgeT_neg h0, edgeT_pos h1, edgeT_neg h2]
    have := triangle_core hskew hup ks (w 0) (sk _ _ h0) (sk _ _ h2) h1
    rw [hsy (w 1) (w 0), hsy (w 0) (w 2)] at this
    linear_combination this
  · -- (−,+,+): middle `w 2`
    rw [if_neg (fun h => absurd h.1 (not_lt.2 h0.le)),
      if_neg (fun h => absurd h.2.1 (not_lt.2 h1.le)), edgeT_neg h0, edgeT_pos h1, edgeT_pos h2]
    have := triangle_core hskew hup ks (w 2) h1 h2 (sk _ _ h0)
    rw [hsy (w 1) (w 0)] at this
    linear_combination -this
  · -- (+,−,−): middle `w 2`
    rw [if_neg (fun h => absurd h.2.1 (not_lt.2 h1.le)),
      if_neg (fun h => absurd h.1 (not_lt.2 h0.le)), edgeT_pos h0, edgeT_neg h1, edgeT_neg h2]
    have := triangle_core hskew hup ks (w 2) (sk _ _ h2) (sk _ _ h1) h0
    rw [hsy (w 0) (w 2), hsy (w 2) (w 1)] at this
    linear_combination this
  · -- (+,−,+): middle `w 0`
    rw [if_neg (fun h => absurd h.2.1 (not_lt.2 h1.le)),
      if_neg (fun h => absurd h.1 (not_lt.2 h0.le)), edgeT_pos h0, edgeT_neg h1, edgeT_pos h2]
    have := triangle_core hskew hup ks (w 0) h2 h0 (sk _ _ h1)
    rw [hsy (w 2) (w 1)] at this
    linear_combination -this
  · -- (+,+,−): middle `w 1`
    rw [if_neg (fun h => absurd h.2.2 (not_lt.2 h2.le)),
      if_neg (fun h => absurd h.1 (not_lt.2 h0.le)), edgeT_pos h0, edgeT_pos h1, edgeT_neg h2]
    have := triangle_core hskew hup ks (w 1) h0 h1 (sk _ _ h2)
    rw [hsy (w 0) (w 2)] at this
    linear_combination -this
  · -- forward oriented
    rw [if_pos ⟨h0, h1, h2⟩, edgeT_pos h0, edgeT_pos h1, edgeT_pos h2]
    exact tri_oriented hskew hup ks h0 h1 h2

/-- **The signed count on chordless cycles** (Seven's argument with signs). -/
theorem cntA_chordless : ∀ (ℓ : ℕ) (ks : List (Fin n)) (w : Fin ℓ → Fin n),
    IsChordlessCycle (seedOf Q0 ks).B w →
      cntA (seedOf Q0 ks).B (aT Q0 ks) w = expV (seedOf Q0 ks).B w := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
  intro ks w hw
  have h3 := hw.three
  rcases Nat.lt_or_ge ℓ 4 with hl | hl
  · obtain rfl : ℓ = 3 := by omega
    exact cnt_triangle hskew hup ks hw
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 + 1 := ⟨ℓ - 2, by omega⟩
  have hm : 2 ≤ m := by omega
  have hred : ∀ (ks' : List (Fin n)) (v : Fin (m + 1 + 1) → Fin n),
      IsChordlessCycle (seedOf Q0 ks').B v → interiorAt (seedOf Q0 ks').B v (Fin.last (m + 1)) →
        cntA (seedOf Q0 ks').B (aT Q0 ks') v = expV (seedOf Q0 ks').B v := by
    intro ks' v hv hint
    obtain ⟨hc, he, hcnt⟩ := reduce_last hskew hup hm ks' hv hint
    rw [← hcnt, ← he]
    exact ih (m + 1) (by omega) _ _ hc
  have hBskew := seedB_skew hskew hup ks
  by_cases hint : ∃ i, interiorAt (seedOf Q0 ks).B w i
  · obtain ⟨i, hi⟩ := hint
    have hs : interiorAt (seedOf Q0 ks).B (shiftW (i - Fin.last (m + 1)) w) (Fin.last (m + 1)) := by
      rw [interiorAt_shift, add_sub_cancel]; exact hi
    rw [← shiftW_cnt (i - Fin.last (m + 1)), ← shiftW_expV (i - Fin.last (m + 1))]
    exact hred ks _ (shiftW_chordless _ hw) hs
  push Not at hint
  have hsrc : ∃ i, sourceAt (seedOf Q0 ks).B w i := by
    have hL := hint (Fin.last (m + 1))
    unfold interiorAt at hL
    rw [last_sub_one, Fin.last_add_one] at hL
    have e1 : (seedOf Q0 ks).B (w (Fin.castSucc (Fin.last m))) (w (Fin.last (m + 1))) ≠ 0 := by
      have := hw.adj (Fin.castSucc (Fin.last m)); rwa [rot_castSucc_last] at this
    have e2 : (seedOf Q0 ks).B (w (Fin.last (m + 1))) (w 0) ≠ 0 := by
      have := hw.adj (Fin.last (m + 1)); rwa [finRotate_last] at this
    rcases lt_or_gt_of_ne e1 with h1 | h1
    · have h2 : 0 < (seedOf Q0 ks).B (w (Fin.last (m + 1))) (w 0) := by
        rcases lt_or_gt_of_ne e2 with h | h
        · exact absurd (Or.inr ⟨h1, h⟩) hL
        · exact h
      refine ⟨Fin.last (m + 1), ?_⟩
      unfold sourceAt; rw [last_sub_one, Fin.last_add_one]
      exact ⟨by rw [hBskew]; linarith, h2⟩
    · have h2 : (seedOf Q0 ks).B (w (Fin.last (m + 1))) (w 0) < 0 := by
        rcases lt_or_gt_of_ne e2 with h | h
        · exact h
        · exact absurd (Or.inl ⟨h1, h⟩) hL
      have h0 := hint 0
      unfold interiorAt at h0
      rw [zero_sub_one', zero_add] at h0
      have e3 : (seedOf Q0 ks).B (w 0) (w 1) ≠ 0 := by
        have := hw.adj 0; rwa [finRotate_succ_apply, zero_add] at this
      have h3 : 0 < (seedOf Q0 ks).B (w 0) (w 1) := by
        rcases lt_or_gt_of_ne e3 with h | h
        · exact absurd (Or.inr ⟨h2, h⟩) h0
        · exact h
      refine ⟨0, ?_⟩
      unfold sourceAt; rw [zero_sub_one', zero_add]
      exact ⟨by rw [hBskew]; linarith, h3⟩
  obtain ⟨i, hi⟩ := hsrc
  set s := i - Fin.last (m + 1)
  have hv := shiftW_chordless s hw
  have hvs : sourceAt (seedOf Q0 ks).B (shiftW s w) (Fin.last (m + 1)) := by
    rw [sourceAt_shift, add_sub_cancel]; exact hi
  have hv0 : ¬ interiorAt (seedOf Q0 ks).B (shiftW s w) 0 := by
    rw [interiorAt_shift]; exact hint _
  obtain ⟨hc, he, hcnt, hint'⟩ := source_last hskew hup hm ks hv hvs hv0
  rw [← shiftW_cnt s, ← shiftW_expV s, ← hcnt, ← he]
  have hu : interiorAt (seedOf Q0 (ks ++ [shiftW s w (Fin.last (m + 1))])).B
      (shiftW 1 (shiftW s w)) (Fin.last (m + 1)) := by
    rw [interiorAt_shift, Fin.last_add_one]; exact hint'
  rw [← shiftW_cnt 1, ← shiftW_expV 1]
  exact hred _ _ (shiftW_chordless 1 hc) hu

end Cycles

/-- **Seed orders lie in `Λ`** ([Ne, Thm 1.1] + [FN, Cor 14.10], formerly the axiom `neville_fn`):
for a seed of an acyclic quiver, some order making `U_t = C_tᵀ U₀ C_t` unitriangular lies in
`Λ(B^t)`. -/
theorem neville_fn {n : ℕ} (Q0 : Mat n) (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
    (ks : List (Fin n)) : ∃ o : Equiv.Perm (Fin n),
      (∀ a b, bil (companion Q0) ((seedOf Q0 ks).cvec (o a)) ((seedOf Q0 ks).cvec (o b)) =
        companionAt (seedOf Q0 ks).B o a b) ∧ InLambda (seedOf Q0 ks).B o := by
  obtain ⟨σ, hgram, key, -⟩ := aT_order hskew hup ks
  refine ⟨σ, hgram, fun ℓ w hw => ?_⟩
  have h := cntA_chordless hskew hup ℓ ks w hw
  unfold expV at h
  rw [← h]
  unfold wind cntA
  refine Finset.sum_congr rfl fun i _ => ?_
  have hBskew := seedB_skew hskew hup ks
  have hxy : w i ≠ w (finRotate ℓ i) := fun e => by
    have := hw.adj i; rw [← e] at this; have := hBskew (w i) (w i); omega
  have ho : opos σ (w i) ≠ opos σ (w (finRotate ℓ i)) := fun e =>
    hxy (σ.symm.injective (Fin.val_injective e))
  unfold edgeT
  rw [key _ _ hxy]
  split_ifs <;> omega

end QuiverMutation

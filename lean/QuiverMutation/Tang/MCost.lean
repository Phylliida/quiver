import QuiverMutation.Tang.Discrepancy

/-!
# M-cost: words in the generators of `M` and reflection words (upper-bound milestone U2)

`docs/collatz/DISTANCE-BLUEPRINT.md`, §6, step 2. For a letter representation `ρ` and a list of words `TL`
containing the generators (`HasGens TL`):

* `mval TL mw`: the value in `F × F` of a word `mw` in the generators `(gᵢ, gᵢ⁻¹)^{±1}` of `M`
  (`gᵢ = gw TL i`, the normals);
* **`refl_of_mval`**: `Λ̂ (mval mw)` is a product of `2 |mw|` reflections (two per generator, `Lhat_gen'`,
  `Lhat_gen_inv`, with `Smat` the reflection in the normal `1`);
* `MC TL p c` (`p` has M-cost `≤ c`) with `MC.one`, `MC.mul`, `MC.inv`, `MC.mono`, `MC_gen`, the diagonals
  `MC_diag : MC (w, θ w) |w|` and `MC_diag'`;
* the N-cost `NC TL x c := MC TL (x, 1) c` with `NC.mul`, `NC.inv`, `NC.conj` (conjugation by a word `d` costs
  `2 |d|`), `NC_gen` (`θ(g) g` costs `|g| + 1` for `g ∈ TL`);
* **`refl_len_of_NC`**: `NC TL (mk w) c` gives a reflection word of length `≤ 2c` with product `Λ(w, 1)`.
-/

namespace Tang

open Matrix

namespace LetterRep

variable {k : ℕ} (TL : List (GWord k))

/-- The value of a word in the generators of `M`. -/
def mval (mw : List (Fin ([] :: TL).length × Bool)) : FreeGroup (Gen k) × FreeGroup (Gen k) :=
  (mw.map fun q => if q.2 then (gw TL q.1, (gw TL q.1)⁻¹) else (gw TL q.1, (gw TL q.1)⁻¹)⁻¹).prod

/-- `p` has M-cost at most `c`. -/
def MC (p : FreeGroup (Gen k) × FreeGroup (Gen k)) (c : ℕ) : Prop :=
  ∃ mw : List (Fin ([] :: TL).length × Bool), mw.length ≤ c ∧ mval TL mw = p

variable {TL}

theorem MC.one (c : ℕ) : MC TL 1 c := ⟨[], by simp, rfl⟩

theorem MC.mono {p : FreeGroup (Gen k) × FreeGroup (Gen k)} {c c' : ℕ} (h : MC TL p c) (hc : c ≤ c') :
    MC TL p c' := by
  obtain ⟨mw, hl, hv⟩ := h; exact ⟨mw, hl.trans hc, hv⟩

theorem MC.mul {p q : FreeGroup (Gen k) × FreeGroup (Gen k)} {a b : ℕ} (hp : MC TL p a) (hq : MC TL q b) :
    MC TL (p * q) (a + b) := by
  obtain ⟨mw, hl, rfl⟩ := hp
  obtain ⟨mw', hl', rfl⟩ := hq
  exact ⟨mw ++ mw', by simp; omega, by simp [mval, List.map_append, List.prod_append]⟩

theorem mval_inv (mw : List (Fin ([] :: TL).length × Bool)) :
    mval TL ((mw.map fun q => (q.1, !q.2)).reverse) = (mval TL mw)⁻¹ := by
  induction mw with
  | nil => simp [mval]
  | cons q mw ih =>
    simp only [List.map_cons, List.reverse_cons]
    rw [mval, List.map_append, List.prod_append, ← mval, ih]
    simp only [mval, List.map_cons, List.prod_cons, _root_.mul_inv_rev, List.map_nil, List.prod_nil, mul_one]
    congr 1
    cases q.2 <;> simp

theorem MC.inv {p : FreeGroup (Gen k) × FreeGroup (Gen k)} {c : ℕ} (hp : MC TL p c) : MC TL p⁻¹ c := by
  obtain ⟨mw, hl, rfl⟩ := hp
  exact ⟨(mw.map fun q => (q.1, !q.2)).reverse, by simpa using hl, mval_inv mw⟩

theorem MC_gen (i : Fin ([] :: TL).length) : MC TL (gw TL i, (gw TL i)⁻¹) 1 :=
  ⟨[(i, true)], le_rfl, by simp [mval]⟩

theorem MC_word_gen {w : GWord k} (hw : w ∈ TL) :
    MC TL (FreeGroup.mk w, (FreeGroup.mk w)⁻¹) 1 := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 (List.mem_cons_of_mem [] hw : w ∈ ([] :: TL))
  have : gw TL i = FreeGroup.mk w := by show FreeGroup.mk (([] :: TL).get i) = _; rw [hi]
  rw [← this]; exact MC_gen i

theorem mk_single_false (q : Gen k) : FreeGroup.mk [(q, false)] = (FreeGroup.of q)⁻¹ := by
  rw [FreeGroup.of, FreeGroup.inv_mk]; rfl

/-- The diagonal `(w, θ w)` costs `|w|`. -/
theorem MC_diag (hg : HasGens TL) : ∀ w : GWord k, MC TL (FreeGroup.mk w, theta (FreeGroup.mk w)) w.length
  | [] => by simpa using MC.one (TL := TL) 0
  | (q, b) :: w => by
    have hq : MC TL (FreeGroup.of q, (FreeGroup.of q)⁻¹) 1 := MC_word_gen (hg q)
    have e : (FreeGroup.mk ((q, b) :: w), theta (FreeGroup.mk ((q, b) :: w))) =
        (if b then (FreeGroup.of q, (FreeGroup.of q)⁻¹) else (FreeGroup.of q, (FreeGroup.of q)⁻¹)⁻¹) *
          (FreeGroup.mk w, theta (FreeGroup.mk w)) := by
      rw [show FreeGroup.mk ((q, b) :: w) = FreeGroup.mk [(q, b)] * FreeGroup.mk w by
        rw [FreeGroup.mul_mk]; rfl]
      cases b
      · simp [mk_single_false, theta_of]
      · simp [show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, theta_of]
    rw [e, List.length_cons, add_comm]
    refine MC.mul ?_ (MC_diag hg w)
    split_ifs
    · exact hq
    · exact hq.inv

theorem theta_inv_pair (p : FreeGroup (Gen k) × FreeGroup (Gen k)) :
    (theta p.2, theta p.1) = (theta p.1, theta p.2).swap := rfl

/-- The diagonal `(θ w, w)` costs `|w|`. -/
theorem MC_diag' (hg : HasGens TL) : ∀ w : GWord k, MC TL (theta (FreeGroup.mk w), FreeGroup.mk w) w.length
  | [] => by simpa using MC.one (TL := TL) 0
  | (q, b) :: w => by
    have hq : MC TL (FreeGroup.of q, (FreeGroup.of q)⁻¹) 1 := MC_word_gen (hg q)
    have e : (theta (FreeGroup.mk ((q, b) :: w)), FreeGroup.mk ((q, b) :: w)) =
        (if b then (FreeGroup.of q, (FreeGroup.of q)⁻¹)⁻¹ else (FreeGroup.of q, (FreeGroup.of q)⁻¹)) *
          (theta (FreeGroup.mk w), FreeGroup.mk w) := by
      rw [show FreeGroup.mk ((q, b) :: w) = FreeGroup.mk [(q, b)] * FreeGroup.mk w by
        rw [FreeGroup.mul_mk]; rfl]
      cases b
      · simp [mk_single_false, theta_of]
      · simp [show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, theta_of]
    rw [e, List.length_cons, add_comm]
    refine MC.mul ?_ (MC_diag' hg w)
    split_ifs
    · exact hq.inv
    · exact hq

/-! ### N-cost -/

/-- `x ∈ N` with cost at most `c` (the M-cost of `(x, 1)`). -/
def NC (TL : List (GWord k)) (x : FreeGroup (Gen k)) (c : ℕ) : Prop := MC TL (x, 1) c

theorem NC.one (c : ℕ) : NC TL 1 c := MC.one c

theorem NC.mono {x : FreeGroup (Gen k)} {c c' : ℕ} (h : NC TL x c) (hc : c ≤ c') : NC TL x c' :=
  MC.mono h hc

theorem NC.mul {x y : FreeGroup (Gen k)} {a b : ℕ} (hx : NC TL x a) (hy : NC TL y b) : NC TL (x * y) (a + b) := by
  have := MC.mul hx hy
  simpa [NC] using this

theorem NC.inv {x : FreeGroup (Gen k)} {c : ℕ} (hx : NC TL x c) : NC TL x⁻¹ c := by
  have := MC.inv hx
  simpa [NC] using this

theorem NC.of_eq {x y : FreeGroup (Gen k)} {c : ℕ} (hx : NC TL x c) (h : x = y) : NC TL y c := h ▸ hx

/-- Conjugation by a word `d` costs `2 |d|`. -/
theorem NC.conj (hg : HasGens TL) {x : FreeGroup (Gen k)} {c : ℕ} (hx : NC TL x c) (d : GWord k) :
    NC TL (FreeGroup.mk d * x * (FreeGroup.mk d)⁻¹) (c + 2 * d.length) := by
  have h1 := MC_diag hg d
  have h := (h1.mul hx).mul h1.inv
  have e : (FreeGroup.mk d, theta (FreeGroup.mk d)) * (x, 1) * (FreeGroup.mk d, theta (FreeGroup.mk d))⁻¹ =
      (FreeGroup.mk d * x * (FreeGroup.mk d)⁻¹, 1) := by
    ext <;> simp
  rw [e] at h
  exact MC.mono h (by omega)

/-- `θ(g) g` costs `|g| + 1` for a normal word `g ∈ TL`. -/
theorem NC_gen (hg : HasGens TL) {w : GWord k} (hw : w ∈ TL) :
    NC TL (theta (FreeGroup.mk w) * FreeGroup.mk w) (w.length + 1) := by
  have h := (MC_diag' hg w).mul (MC_word_gen hw)
  have e : (theta (FreeGroup.mk w), FreeGroup.mk w) * (FreeGroup.mk w, (FreeGroup.mk w)⁻¹) =
      (theta (FreeGroup.mk w) * FreeGroup.mk w, 1) :=
    Prod.ext rfl (mul_inv_cancel _)
  rw [e] at h
  exact h

/-! ### Reflection words -/

variable (ρ : LetterRep k)

theorem refl_zero_eq : refl (ρ.vL ([] :: TL) ⟨0, by simp⟩) = Smat := by
  show refl (vec2 (ρ.wmat [])) = Smat
  rw [wmat_nil]; rfl

theorem Lhat_gw (i : Fin ([] :: TL).length) :
    ρ.Lhat (gw TL i, (gw TL i)⁻¹) = refl (ρ.vL ([] :: TL) i) * refl (ρ.vL ([] :: TL) ⟨0, by simp⟩) := by
  rw [refl_zero_eq, refl_vL_eq', mul_assoc, Smat_mul_self, mul_one]

theorem Lhat_gw_inv (i : Fin ([] :: TL).length) :
    ρ.Lhat ((gw TL i, (gw TL i)⁻¹)⁻¹) =
      refl (ρ.vL ([] :: TL) ⟨0, by simp⟩) * refl (ρ.vL ([] :: TL) i) := by
  rw [refl_zero_eq, Prod.inv_mk, inv_inv, Lhat_gen_inv, refl_vL_eq', Lhat_gen]

/-- **Two reflections per generator of `M`.** -/
theorem refl_of_mval : ∀ mw : List (Fin ([] :: TL).length × Bool),
    ∃ l : List (Fin ([] :: TL).length), l.length = 2 * mw.length ∧
      (l.map fun i => refl (ρ.vL ([] :: TL) i)).prod = ρ.Lhat (mval TL mw)
  | [] => ⟨[], rfl, by simp [mval, Lhat_one]⟩
  | (i, b) :: mw => by
    obtain ⟨l, hl, hprod⟩ := refl_of_mval mw
    have hmv : mval TL ((i, b) :: mw) =
        (if b then (gw TL i, (gw TL i)⁻¹) else (gw TL i, (gw TL i)⁻¹)⁻¹) * mval TL mw := by
      simp [mval]
    cases b
    · refine ⟨⟨0, by simp⟩ :: i :: l, by simp [hl]; ring, ?_⟩
      rw [hmv, if_neg (by simp), Lhat_mul, Lhat_gw_inv, ← hprod]
      simp only [List.map_cons, List.prod_cons, mul_assoc]
    · refine ⟨i :: ⟨0, by simp⟩ :: l, by simp [hl]; ring, ?_⟩
      rw [hmv, if_pos rfl, Lhat_mul, Lhat_gw, ← hprod]
      simp only [List.map_cons, List.prod_cons, mul_assoc]

/-- **N-cost to reflections**: `NC TL (mk w) c` gives `≤ 2c` reflections with product `Λ(w, 1)`. -/
theorem refl_len_of_NC (w : GWord k) {c : ℕ} (h : NC TL (FreeGroup.mk w) c) :
    ∃ l : List (Fin ([] :: TL).length), l.length ≤ 2 * c ∧
      (l.map fun i => refl (ρ.vL ([] :: TL) i)).prod = Lam (ρ.wmat w) 1 := by
  obtain ⟨mw, hlen, hv⟩ := h
  obtain ⟨l, hl, hprod⟩ := refl_of_mval ρ mw
  refine ⟨l, by omega, ?_⟩
  rw [hprod, hv, wmat_eq_phi]
  simp [Lhat]

end LetterRep

end Tang

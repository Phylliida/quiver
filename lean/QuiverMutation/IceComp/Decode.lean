import QuiverMutation.IceComp.ExtComp

/-!
# Decoding block data (`ICEC-PROOF.md` §7, Lemma 7.1 inverse, Lemma 7.3 search bound)

* `Zof4` / `ZofP_ev`: an explicit left inverse of `Z ↦ ev(Z)` (from the coordinates `0..3`; exact divisions).
* `len_le_snd`: ping-pong length bound `|w| ≤ |(φ(w) d)₁|` for reduced `w`.
* `inW_iff`: the data `x'` is reachable by whole-block moves iff some pair `(a, b)` of words of length
  `≤ ‖Z‖₁` (`Z = Zof x'`) with `φ(a) X φ(b)⁻¹ = Z`, `ev Z = x'` has `a θ(b)⁻¹ ∈ N`.
-/

namespace IceComp

open QuiverMutation Tang Matrix

/-! ### Exact division and the left inverse of `ev` -/

/-- Truncating division (exact on multiples). -/
def eDiv (x : ℤ) (c : ℕ) : ℤ := if 0 ≤ x then ((x.toNat / c : ℕ) : ℤ) else -(((-x).toNat / c : ℕ) : ℤ)

lemma eDiv_mul (c : ℕ) (hc : 0 < c) (q : ℤ) : eDiv ((c : ℤ) * q) c = q := by
  unfold eDiv
  rcases le_or_gt 0 q with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [if_pos (by positivity), show ((c : ℤ) * (n : ℤ)) = ((c * n : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast, Nat.mul_div_cancel_left n hc]
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat h.le
    have hn : (0 : ℤ) < (c : ℤ) * n := by
      have : (0 : ℤ) < n := by omega
      positivity
    rw [if_neg (by nlinarith), show -((c : ℤ) * -(n : ℤ)) = ((c * n : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast, Nat.mul_div_cancel_left n hc]

/-- The explicit left inverse of `ev` (coordinates `0..3`: `g₀ = 1, γ₁, γ₂, γ₃`). -/
def Zof4 (x0 x1 x2 x3 : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  let g1 := x1 - x0
  let g2 := x2 - x0
  let g3 := x3 - x0
  let z10 := eDiv (g3 - 2 * g2 + g1) 128
  let t := eDiv (g2 - g1 - 192 * z10) 16
  !![eDiv (x0 - t) 2, eDiv (16 * t + 64 * z10 - g1) 4; z10, eDiv (x0 + t) 2]

/-- `β(Z, γ_j)` explicitly. -/
lemma bil_gmat (Z : Matrix (Fin 2) (Fin 2) ℤ) (j : ℤ) :
    Tang.bil (vec2 Z) (vec2 (gmat j)) = Z 0 0 * (1 - 16 * j) - 4 * Z 0 1 + 64 * j ^ 2 * Z 1 0 + Z 1 1 * (1 + 16 * j) := by
  simp [Tang.bil, vec2, gmat]; ring

lemma Zof4_spec (Z : Matrix (Fin 2) (Fin 2) ℤ) :
    Zof4 (Tang.bil (vec2 Z) (vec2 1)) (Tang.bil (vec2 Z) (vec2 (gmat 1))) (Tang.bil (vec2 Z) (vec2 (gmat 2)))
      (Tang.bil (vec2 Z) (vec2 (gmat 3))) = Z := by
  rw [bil_gmat, bil_gmat, bil_gmat]
  have h0 : Tang.bil (vec2 Z) (vec2 1) = Z 0 0 + Z 1 1 := by simp [Tang.bil, vec2]
  rw [h0]
  set a := Z 0 0; set b := Z 0 1; set c := Z 1 0; set d := Z 1 1
  have e1 : ((a * (1 - 16 * 3) - 4 * b + 64 * 3 ^ 2 * c + d * (1 + 16 * 3)) - (a + d)) -
      2 * ((a * (1 - 16 * 2) - 4 * b + 64 * 2 ^ 2 * c + d * (1 + 16 * 2)) - (a + d)) +
      ((a * (1 - 16 * 1) - 4 * b + 64 * 1 ^ 2 * c + d * (1 + 16 * 1)) - (a + d)) = ((128 : ℕ) : ℤ) * c := by
    push_cast; ring
  have hz : eDiv (((128 : ℕ) : ℤ) * c) 128 = c := eDiv_mul 128 (by norm_num) c
  simp only [Zof4]
  rw [e1, hz]
  have e2 : ((a * (1 - 16 * 2) - 4 * b + 64 * 2 ^ 2 * c + d * (1 + 16 * 2)) - (a + d)) -
      ((a * (1 - 16 * 1) - 4 * b + 64 * 1 ^ 2 * c + d * (1 + 16 * 1)) - (a + d)) - 192 * c =
      ((16 : ℕ) : ℤ) * (d - a) := by push_cast; ring
  rw [e2, eDiv_mul 16 (by norm_num)]
  have e3 : 16 * (d - a) + 64 * c - ((a * (1 - 16 * 1) - 4 * b + 64 * 1 ^ 2 * c + d * (1 + 16 * 1)) - (a + d)) =
      ((4 : ℕ) : ℤ) * b := by push_cast; ring
  have e4 : a + d - (d - a) = ((2 : ℕ) : ℤ) * a := by push_cast; ring
  have e5 : a + d + (d - a) = ((2 : ℕ) : ℤ) * d := by push_cast; ring
  rw [e3, e4, e5, eDiv_mul 4 (by norm_num), eDiv_mul 2 (by norm_num), eDiv_mul 2 (by norm_num)]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ### Ping-pong length bound (Lemma 7.3) -/

section Len

variable {A : Type} {idx : A → ℤ}

lemma snd_step (hinj : Function.Injective idx) (hpos : ∀ q, 1 ≤ idx q) (q : A × Bool) (L : List (A × Bool))
    (h : FreeGroup.IsReduced (q :: L)) : |(lw idx L *ᵥ dv) 1| + 1 ≤ |(lw idx (q :: L) *ᵥ dv) 1| := by
  rw [lw_cons, ← mulVec_mulVec, lm_snd]
  set v := lw idx L *ᵥ dv
  set p := pc (idx q.1) v
  have hs := abs_bs q.2
  -- the far case: `|p| ≥ |v₁| ≥ 1`
  have far : ¬ |p| < |v 1| → 1 ≤ |v 1| → |v 1| + 1 ≤ |v 1 + 4 * (bs q.2 * p)| := by
    intro hf h1
    have h2 : |4 * (bs q.2 * p)| = 4 * |p| := by rw [abs_mul, abs_mul, hs]; norm_num
    have h3 := abs_sub_abs_le_abs_sub (4 * (bs q.2 * p)) (-(v 1))
    rw [sub_neg_eq_add, add_comm, abs_neg, h2] at h3
    push Not at hf
    linarith
  cases L with
  | nil =>
    have hv : v = dv := by simp only [v, lw, List.map_nil, List.prod_nil, Matrix.one_mulVec]
    have hd1 : |v 1| = 1 := by rw [hv]; simp [dv]
    exact far (by rw [hv]; exact dv_far (hpos q.1)) (by rw [hd1])
  | cons q' L' =>
    have hred := (FreeGroup.isReduced_cons_cons.1 h)
    have hP := py_word hinj hpos q' L' hred.2
    obtain ⟨hp0, hsgn, h3⟩ := hP
    have hv1 : 1 ≤ |v 1| := by have := abs_pos.2 hp0; linarith
    by_cases hq : q.1 = q'.1
    · have hb := hred.1 hq
      have hpp : p = pc (idx q'.1) v := by simp only [p, hq]
      rw [hpp, hb]
      set p' := pc (idx q'.1) v
      have hpos' : 0 < bs q'.2 * p' * v 1 := hsgn
      rcases lt_or_gt_of_ne (show v 1 ≠ 0 by intro e; rw [e] at hv1; simp at hv1) with hn | hn
      · have : bs q'.2 * p' < 0 := by nlinarith
        rw [abs_of_neg hn, abs_of_neg (by linarith)]; linarith
      · have : 0 < bs q'.2 * p' := by nlinarith
        rw [abs_of_pos hn, abs_of_pos (by linarith)]; linarith
    · refine far (fun hnear => hq (hinj (near_unique hnear (py_near ⟨hp0, hsgn, h3⟩)))) hv1

/-- **Ping-pong length bound**: `|w| ≤ |(φ(w) d)₁|` for a reduced word `w`. -/
theorem len_le_snd (hinj : Function.Injective idx) (hpos : ∀ q, 1 ≤ idx q) :
    ∀ L : List (A × Bool), FreeGroup.IsReduced L → (L.length : ℤ) ≤ |(lw idx L *ᵥ dv) 1|
  | [], _ => by simp [lw, dv]
  | q :: L, h => by
    have ih := len_le_snd hinj hpos L (h.infix (List.suffix_cons q L).isInfix)
    have := snd_step hinj hpos q L h
    push_cast [List.length_cons]; linarith

end Len

/-- `Z = φ(a) X adj φ(b)` controls `(φ(a)d)₁` and `(φ(b)d)₁`. -/
lemma entry_bound (P Q : Matrix (Fin 2) (Fin 2) ℤ) (hP : P.det = 1) (hQ : Q.det = 1) :
    |(P *ᵥ dv) 1| ≤ |(P * Xm * adj2 Q) 0 0| + |(P * Xm * adj2 Q) 0 1| + |(P * Xm * adj2 Q) 1 0| +
        |(P * Xm * adj2 Q) 1 1| ∧
      |(Q *ᵥ dv) 1| ≤ |(P * Xm * adj2 Q) 0 0| + |(P * Xm * adj2 Q) 0 1| + |(P * Xm * adj2 Q) 1 0| +
        |(P * Xm * adj2 Q) 1 1| := by
  rw [Matrix.det_fin_two] at hP hQ
  set p0 := P 0 0 + P 0 1; set p1 := P 1 0 + P 1 1
  set q0 := Q 0 0 + Q 0 1; set q1 := Q 1 0 + Q 1 1
  have hZ : ∀ i j, (P * Xm * adj2 Q) i j = (if i = 0 then p0 else p1) * (if j = 0 then -q1 else q0) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Xm, adj2, p0, p1, q0, q1] <;> ring
  rw [hZ 0 0, hZ 0 1, hZ 1 0, hZ 1 1]
  simp only [if_true, show (1 : Fin 2) ≠ 0 from by decide, if_false, abs_mul, abs_neg]
  have hPd : (P *ᵥ dv) 1 = p1 := by simp [mulVec, dotProduct, Fin.sum_univ_two, dv, p1]
  have hQd : (Q *ᵥ dv) 1 = q1 := by simp [mulVec, dotProduct, Fin.sum_univ_two, dv, q1]
  rw [hPd, hQd]
  have hp : p0 ≠ 0 ∨ p1 ≠ 0 := by
    by_contra hc; push Not at hc
    have : P 0 1 = -P 0 0 := by linarith [hc.1]
    have : P 1 1 = -P 1 0 := by linarith [hc.2]
    rw [‹P 0 1 = _›, ‹P 1 1 = _›] at hP; linarith
  have hq : q0 ≠ 0 ∨ q1 ≠ 0 := by
    by_contra hc; push Not at hc
    have : Q 0 1 = -Q 0 0 := by linarith [hc.1]
    have : Q 1 1 = -Q 1 0 := by linarith [hc.2]
    rw [‹Q 0 1 = _›, ‹Q 1 1 = _›] at hQ; linarith
  have a0 := abs_nonneg p0; have a1 := abs_nonneg p1; have b0 := abs_nonneg q0; have b1 := abs_nonneg q1
  constructor
  · rcases hq with h | h
    · have := Int.one_le_abs h; nlinarith
    · have := Int.one_le_abs h; nlinarith
  · rcases hp with h | h
    · have := Int.one_le_abs h; nlinarith
    · have := Int.one_le_abs h; nlinarith

/-! ### Words of bounded length -/

/-- One more letter in front. -/
def wstep {γ : Type*} (al : List γ) (L : List (List γ)) : List (List γ) := [] :: al.flatMap fun a => L.map (a :: ·)

/-- All words of length `≤ n` over the alphabet `al`. -/
def allW {γ : Type*} (al : List γ) (n : ℕ) : List (List γ) := (wstep al)^[n] [[]]

lemma mem_allW {γ : Type*} (al : List γ) : ∀ (n : ℕ) (l : List γ), l.length ≤ n → (∀ x ∈ l, x ∈ al) →
    l ∈ allW al n
  | 0, l, h, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [allW]
  | n + 1, [], _, _ => by rw [allW, Function.iterate_succ_apply']; simp [wstep]
  | n + 1, a :: l, h, hal => by
    rw [allW, Function.iterate_succ_apply']
    simp only [wstep, List.mem_cons, List.mem_flatMap, List.mem_map]
    right
    exact ⟨a, hal a List.mem_cons_self, l, mem_allW al n l (by simp at h; omega)
      (fun x hx => hal x (List.mem_cons_of_mem _ hx)), rfl⟩

variable {k : ℕ} (R : List (WordProblem.Word k))

/-- All signed letters. -/
def alphA (k : ℕ) : List (Ltr k × Bool) := (allL k).flatMap fun q => [(q, true), (q, false)]

lemma mem_alphA (x : Ltr k × Bool) : x ∈ alphA k :=
  List.mem_flatMap.2 ⟨x.1, mem_allL x.1, by rcases x with ⟨q, _ | _⟩ <;> simp⟩

/-- `θ` on words. -/
def thW (b : LW k) : LW k := b.map fun q => (q.1, !q.2)

lemma mk_thW (b : LW k) : FreeGroup.mk (thW b) = thetaA (FreeGroup.mk b) := by
  induction b with
  | nil => show (1 : FreeGroup (Ltr k)) = thetaA 1; rw [map_one]
  | cons q b ih =>
    rw [thW, List.map_cons, mk_cons, ← thW, ih, mk_cons q, map_mul]
    congr 1
    rcases q with ⟨x, _ | _⟩
    · simp only [Bool.not_false]
      rw [mk_false, map_inv, thetaA_of, inv_inv]; rfl
    · simp only [Bool.not_true]
      rw [mk_false, show FreeGroup.mk [(x, true)] = FreeGroup.of x from rfl, thetaA_of]

/-- `(a, b) ∈ M ⟺ a θ(b)⁻¹ ∈ N` (Lemma 8.4 (d)). -/
lemma M_iff (a b : FreeGroup (Ltr k)) : (a, b) ∈ MsubJ (TL R) ↔ a * (thetaA b)⁻¹ ∈ NsubJ (TL R) := by
  rw [mem_NJ_iff_mem_MJ (hasGens R)]
  have hd : ((thetaA b)⁻¹, b⁻¹) ∈ MsubJ (TL R) := by
    have := diag_mem_MsubJ (hasGens R) (thetaA b)⁻¹
    rwa [map_inv, thetaA_thetaA] at this
  constructor
  · intro h; have := mul_mem h hd; simpa using this
  · intro h; have := mul_mem h (inv_mem hd); simpa using this

/-- `M ⊆` the monoid generated by the reflections (`Λ̂`-image). -/
lemma Lhat_mem_closure {y : FreeGroup (Ltr k) × FreeGroup (Ltr k)} (hy : y ∈ MsubJ (TL R)) :
    (Rk k).Lhat y ∈ Submonoid.closure (Set.range fun i => refl ((Rk k).vJ ([] :: TL R) i)) := by
  induction hy using Subgroup.closure_induction_left with
  | one => rw [RepJ.Lhat_one]; exact one_mem _
  | mul_left x hx y _ ih =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [RepJ.Lhat_mul, RepJ.Lhat_gen']
    exact mul_mem (mul_mem (Submonoid.subset_closure ((Rk k).refl_mem_of_TsetJ (TL R) hg))
      (Submonoid.subset_closure ((Rk k).Smat_memJ (TL R)))) ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [RepJ.Lhat_mul, Prod.inv_mk, inv_inv, RepJ.Lhat_gen_inv]
    exact mul_mem (mul_mem (Submonoid.subset_closure ((Rk k).Smat_memJ (TL R)))
      (Submonoid.subset_closure ((Rk k).refl_mem_of_TsetJ (TL R) hg))) ih

/-! ### Decoding the data -/

lemma i0P : 0 < mP R := by simp [mP]
lemma i1P : 1 < mP R := one_lt_mP R
lemma i2P : 2 < mP R := by have := two_le_TL R; simp [mP]; omega
lemma i3P : 3 < mP R := by have := two_le_TL R; simp [mP]; omega

/-- The candidate `Z` with `ev Z = x'`. -/
def ZofP (x' : Fin (mP R) → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Zof4 (x' ⟨0, i0P R⟩) (x' ⟨1, i1P R⟩) (x' ⟨2, i2P R⟩) (x' ⟨3, i3P R⟩)

lemma ZofP_ev (Z : Matrix (Fin 2) (Fin 2) ℤ) : ZofP R (evP R (vec2 Z)) = Z := by
  have e0 : nv R ⟨0, i0P R⟩ = vec2 1 := nv_zero R
  have e1 : nv R ⟨1, i1P R⟩ = vec2 (gmat 1) := nv_one R
  have e2 : nv R ⟨2, i2P R⟩ = vec2 (gmat 2) := nv_two R
  have e3 : nv R ⟨3, i3P R⟩ = vec2 (gmat 3) := nv_three R
  simp only [ZofP, evP, e0, e1, e2, e3]
  exact Zof4_spec Z

/-- The size bound `‖Z‖₁`. -/
def nZ (Z : Matrix (Fin 2) (Fin 2) ℤ) : ℕ := (|Z 0 0| + |Z 0 1| + |Z 1 0| + |Z 1 1|).toNat

/-- The `N`-queries for the data `x'`. -/
def candW (x' : Fin (mP R) → ℤ) : List (LW k) :=
  if evP R (vec2 (ZofP R x')) = x' then
    (allW (alphA k) (nZ (ZofP R x'))).flatMap fun a => (allW (alphA k) (nZ (ZofP R x'))).flatMap fun b =>
      if wmatF a * Xm * adj2 (wmatF b) = ZofP R x' then [a ++ invA (thW b)] else []
  else []

/-- Block-reachable data. -/
def InWD (x' : Fin (mP R) → ℤ) : Prop := ∃ β : List (Fin (mP R)), (bst (AP R) (oP (mP R), xP R) β).2 = x'

lemma wmatF_phi (a : FreeGroup (Ltr k)) :
    wmatF a.toWord = (((Rk k).phi a : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [wmatF_eq, (Rk k).wmat_eq_phi, FreeGroup.mk_toWord]

lemma len_toWord (a : FreeGroup (Ltr k)) :
    (a.toWord.length : ℤ) ≤ |((((Rk k).phi a : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) *ᵥ dv) 1| := by
  have := len_le_snd lidx_injective lidx_pos a.toWord FreeGroup.isReduced_toWord
  rwa [← prep_wmat lidx_injective lidx_pos, show prep lidx_injective lidx_pos = Rk k from rfl,
    (Rk k).wmat_eq_phi, FreeGroup.mk_toWord] at this

/-- **Decoding**: reachable data ⟺ one of finitely many `N`-queries succeeds. -/
theorem inW_iff (x' : Fin (mP R) → ℤ) : InWD R x' ↔ ∃ v ∈ candW R x', FreeGroup.mk v ∈ NsubJ (TL R) := by
  constructor
  · rintro ⟨β, hβ⟩
    have h1 := ev_prod R (oP (mP R)) (vec2 Xm) β.reverse
    rw [List.reverse_reverse] at h1
    have hx : x' = evP R ((β.reverse.map fun i => refl (nv R i)).prod *ᵥ vec2 Xm) := by
      rw [← hβ]; exact h1
    obtain ⟨m, hm, hcase⟩ := (Rk k).prod_mem_OmegaJ (TL R) (β.reverse.map fun i => refl (nv R i))
      (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy; exact ⟨i, rfl⟩)
    set P : Matrix (Fin 2) (Fin 2) ℤ := ((Rk k).phi m.1 : Matrix (Fin 2) (Fin 2) ℤ)
    set Q : Matrix (Fin 2) (Fin 2) ℤ := ((Rk k).phi m.2 : Matrix (Fin 2) (Fin 2) ℤ)
    have hPX : (β.reverse.map fun i => refl (nv R i)).prod *ᵥ vec2 Xm = vec2 (P * Xm * adj2 Q) := by
      rw [← Lam_mulVec]
      rcases hcase with hc | hc
      · rw [hc]; rfl
      · rw [hc, ← mulVec_mulVec, Smat_X]; rfl
    rw [hPX] at hx
    have hZ : ZofP R x' = P * Xm * adj2 Q := by rw [hx, ZofP_ev]
    have hb := entry_bound P Q (Matrix.SpecialLinearGroup.det_coe _) (Matrix.SpecialLinearGroup.det_coe _)
    refine ⟨m.1.toWord ++ invA (thW m.2.toWord), ?_, ?_⟩
    · rw [candW, if_pos (by rw [hZ, ← hx])]
      refine List.mem_flatMap.2 ⟨m.1.toWord, mem_allW _ _ _ ?_ fun x _ => mem_alphA x,
        List.mem_flatMap.2 ⟨m.2.toWord, mem_allW _ _ _ ?_ fun x _ => mem_alphA x, ?_⟩⟩
      · have := len_toWord m.1
        change _ ≤ |(P *ᵥ dv) 1| at this
        rw [hZ, nZ]; omega
      · have := len_toWord m.2
        change _ ≤ |(Q *ᵥ dv) 1| at this
        rw [hZ, nZ]; omega
      · rw [if_pos (by rw [wmatF_phi, wmatF_phi, hZ])]; exact List.mem_singleton_self _
    · rw [mk_append, mk_invA, mk_thW, FreeGroup.mk_toWord, FreeGroup.mk_toWord, ← M_iff]
      exact hm
  · rintro ⟨v, hv, hN⟩
    rw [candW] at hv
    split_ifs at hv with hev
    · obtain ⟨a, -, hv⟩ := List.mem_flatMap.1 hv
      obtain ⟨b, -, hv⟩ := List.mem_flatMap.1 hv
      split_ifs at hv with hab
      · rw [List.mem_singleton] at hv
        subst hv
        rw [mk_append, mk_invA, mk_thW, ← M_iff] at hN
        obtain ⟨l, hl⟩ := (mem_closure_range_iff _ _).1 (Lhat_mem_closure R hN)
        refine ⟨l.reverse, (ev_prod R (oP (mP R)) (vec2 Xm) l).trans ?_⟩
        have : (l.map fun i => refl (nv R i)).prod = (Rk k).Lhat (FreeGroup.mk a, FreeGroup.mk b) := hl
        rw [this, RepJ.Lhat, Lam_mulVec, ← (Rk k).wmat_eq_phi, ← (Rk k).wmat_eq_phi, ← wmatF_eq, ← wmatF_eq,
          hab, hev]
      · simp at hv
    · simp at hv

end IceComp

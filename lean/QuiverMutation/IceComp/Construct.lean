import QuiverMutation.IceComp.Ping
import QuiverMutation.IceComp.Compress
import QuiverMutation.WordProblem.Defs

/-!
# The construction `P ↦ B_P` (`ICEC-PROOF.md` §2)

For a finite presentation `P = (k, R)`:

* the cyclic list `D` is indexed by `DI k = Fin (k+2) ⊕ Fin k`: `inl ω` is `d_ω = (1, e_ω)` (`ω = 0, 0', 1..k`
  are `0, 1, 2..k+1`), `inr i` is `d'_{i+1} = (a_i, e_{i+2})`; the letters are `Ltr k = DI k × Bool`
  (`(d, false) = σ_d`, `(d, true) = σ'_d = s_d d`), sent to `γ_{lidx q}` (`lidx` injective, first three letters
  `σ_{d_0}, σ'_{d_0}, σ_{d_{0'}}` get `1, 2, 3`);
* `RJ R` is the relator list `R_J` of `J` (all `σ²`, the commutators `[d_ω, d]`, the substituted relators
  `r(α)`, `α_i = d'_i d_i⁻¹`), `TL R = letters ++ R_J ++ [q·r]` is the list `T`;
* the normals are `[] :: TL R` (`g_0 = 1`, `g_l = φ(T_l)`), `mP R` their number, `AP R` the pairing matrix
  `A_ij = β(g_i, g_j)` (`β = Tang.bil`), `LP R = 2·10¹⁸(VP R + 1)` with `VP R = Σ|A_ij|`, `oP` the orientation
  `o⁰_ij = 1` for `i < j`, `xP R = ev(X)`, `X = !![-1,1;-1,1]`;
* `BI R = Base(o⁰, x⁰)` on `Idx (mP R)`, and `BP R : Mat (8 mP + 1)` its reindexing (frozen index last).

Proved here: `pairHyp`, `isOrient_oP`, `big`, `one_lt_mP` (the hypotheses of the dynamics headlines),
`span` (Lemma 7.1: `ev` is injective), `ev_refl` (`R_i(ev Z) = ev(r_{g_i} Z)`), `ev_prod`, `bst_oπ`.
-/

namespace IceComp

open Matrix Tang QuiverMutation

/-! ### Letters -/

/-- Indices of the cyclic list `D`. -/
abbrev DI (k : ℕ) := Fin (k + 2) ⊕ Fin k

/-- Letters `σ_d = (d, false)`, `σ'_d = (d, true)`. -/
abbrev Ltr (k : ℕ) := DI k × Bool

variable {k : ℕ}

/-- The index `j` of the matrix `γ_j` of a letter. -/
def lidx : Ltr k → ℤ
  | (Sum.inl ω, b) => 2 * ((ω : ℕ) : ℤ) + (if b then 1 else 0) + 1
  | (Sum.inr i, b) => 2 * ((k : ℤ) + 2) + 2 * ((i : ℕ) : ℤ) + (if b then 1 else 0) + 1

lemma lidx_injective : Function.Injective (lidx (k := k)) := by
  rintro ⟨d, b⟩ ⟨d', b'⟩ h
  rcases d with ⟨ω, hω⟩ | ⟨i, hi⟩ <;> rcases d' with ⟨ω', hω'⟩ | ⟨i', hi'⟩ <;> cases b <;> cases b' <;>
    simp [lidx] at h ⊢ <;> omega

lemma lidx_pos (q : Ltr k) : 1 ≤ lidx q := by
  rcases q with ⟨⟨ω, hω⟩ | ⟨i, hi⟩, b⟩ <;> cases b <;> simp [lidx] <;> omega

/-- The letter representation `q ↦ γ_{lidx q}`. -/
def Rk (k : ℕ) : RepJ (Ltr k) := prep lidx_injective lidx_pos

/-- Words over the letters. -/
abbrev LW (k : ℕ) := AWord (Ltr k)

/-- The two-letter word `σ_d σ'_d` of `d`. -/
def dw (d : DI k) : LW k := [((d, false), true), ((d, true), true)]

/-- The commutator word `a b a⁻¹ b⁻¹`. -/
def commA (a b : LW k) : LW k := a ++ b ++ invA a ++ invA b

/-- `α_i = d'_i d_i⁻¹`. -/
def alw (i : Fin k) : LW k := dw (Sum.inr i) ++ invA (dw (Sum.inl (i.addNat 2)))

/-- `ι(u)`: substitute `a_i ↦ α_i`. -/
def subst (u : WordProblem.Word k) : LW k := u.flatMap fun p => if p.2 then alw p.1 else invA (alw p.1)

/-- `x = σ_{d_0} σ_{d_{0'}}`. -/
def xw (k : ℕ) : LW k := [((Sum.inl 0, false), true), ((Sum.inl 1, false), true)]

/-- The list `D` (first `d_0`, `d_{0'}`). -/
def allD (k : ℕ) : List (DI k) :=
  Sum.inl 0 :: Sum.inl 1 :: (((List.finRange k).map fun i => Sum.inl (i.addNat 2)) ++
    (List.finRange k).map Sum.inr)

/-- All letters (first `σ_{d_0}, σ'_{d_0}, σ_{d_{0'}}`). -/
def allL (k : ℕ) : List (Ltr k) := (allD k).flatMap fun d => [(d, false), (d, true)]

lemma mem_allD (d : DI k) : d ∈ allD k := by
  rcases d with ⟨ω, hω⟩ | i
  · rcases ω with _ | _ | ω
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2
        ⟨⟨ω, by omega⟩, List.mem_finRange _, ?_⟩)))
      simp [Fin.addNat]
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)))

lemma mem_allL (q : Ltr k) : q ∈ allL k := by
  rcases q with ⟨d, b⟩
  refine List.mem_flatMap.2 ⟨d, mem_allD d, ?_⟩
  cases b <;> simp

variable (R : List (WordProblem.Word k))

/-- The relator list `R_J`. -/
def RJ : List (LW k) :=
  (allL k).map (fun q => [(q, true), (q, true)]) ++
    ((List.finRange (k + 2)).flatMap fun ω => (allD k).map fun d => commA (dw (Sum.inl ω)) (dw d)) ++
    R.map subst

/-- The list `T = letters ++ R_J ++ [q·r : q letter, r ∈ R_J]`. -/
def TL : List (LW k) :=
  (allL k).map (fun q => [(q, true)]) ++ RJ R ++ (allL k).flatMap fun q => (RJ R).map fun r => (q, true) :: r

lemma hasGens : HasGensJ (TL R) := fun q =>
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨q, mem_allL q, rfl⟩))

/-! ### Normals, pairing matrix, base matrix -/

/-- The number `m = 1 + |T|` of blocks. -/
def mP : ℕ := ([] :: TL R).length

/-- The normals `vec(g_i)`. -/
def nv (i : Fin (mP R)) : V4 → ℤ := (Rk k).vJ ([] :: TL R) i

/-- The pairing matrix `A_ij = β(g_i, g_j)`. -/
def AP : Matrix (Fin (mP R)) (Fin (mP R)) ℤ := fun i j => bil (nv R i) (nv R j)

/-- `V = Σ |A_ij|`. -/
def VP : ℤ := ∑ i, ∑ j, |AP R i j|

/-- The scale `L = 2·10¹⁸ (V + 1)`. -/
def LP : ℤ := 2 * 10 ^ 18 * (VP R + 1)

/-- The orientation `o⁰` (`+1` above the diagonal). -/
def oP (m : ℕ) : Fin m → Fin m → ℤ := fun i j => if i < j then 1 else if j < i then -1 else 0

/-- `X = d ρ = !![-1, 1; -1, 1]`. -/
def Xm : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; -1, 1]

/-- `ev(z) = (β(z, g_i))_i`. -/
def evP (z : V4 → ℤ) : Fin (mP R) → ℤ := fun i => bil z (nv R i)

/-- The initial data `x⁰ = ev(X)`. -/
def xP : Fin (mP R) → ℤ := evP R (vec2 Xm)

/-- `B_P` on the index type `Idx m`. -/
def BI : Matrix (Idx (mP R)) (Idx (mP R)) ℤ := baseM (AP R) (LP R) (oP (mP R)) (xP R)

/-- `Idx m ≃ Fin (8m+1)`, the frozen index going to the last place. -/
def eqv (m : ℕ) : Idx m ≃ Fin (8 * m + 1) :=
  (Equiv.optionCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 8)))).trans finSuccEquivLast.symm

lemma eqv_none (m : ℕ) : eqv m none = Fin.last (8 * m) := by
  simp [eqv]

/-- **`B_P`** (`ICEC-PROOF.md` §2.3), an `(8m+1)`-square integer matrix, frozen index `8m` (last). -/
def BP : Mat (8 * mP R + 1) := Matrix.reindex (eqv _) (eqv _) (BI R)

/-! ### The hypotheses of the dynamics -/

lemma four_le_allL : 4 ≤ (allL k).length := by
  simp only [allL, allD, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
  omega

lemma two_le_TL : 4 ≤ (TL R).length := by
  have := four_le_allL (k := k)
  simp only [TL, List.length_append, List.length_map]
  omega

lemma one_lt_mP : 1 < mP R := by
  have := two_le_TL R
  simp only [mP, List.length_cons]
  omega

lemma nv_zero : nv R ⟨0, by simp [mP]⟩ = vec2 1 := rfl

lemma nv_one : nv R ⟨1, by have := one_lt_mP R; simpa [mP] using this⟩ = vec2 (gmat 1) := by
  simp [nv, RepJ.vJ, TL, allL, allD, Rk, prep_wmat, lw, lm, lidx]

lemma nv_two : nv R ⟨2, by have := two_le_TL R; simp [mP]; omega⟩ = vec2 (gmat 2) := by
  simp [nv, RepJ.vJ, TL, allL, allD, Rk, prep_wmat, lw, lm, lidx]

lemma nv_three : nv R ⟨3, by have := two_le_TL R; simp [mP]; omega⟩ = vec2 (gmat 3) := by
  simp [nv, RepJ.vJ, TL, allL, allD, Rk, prep_wmat, lw, lm, lidx]

/-- **Lemma 7.1** (span): `β(z, g_i) = 0` for all `i` forces `z = 0` (already `i ≤ 3`). -/
theorem span (z : V4 → ℤ) (h : ∀ i, bil z (nv R i) = 0) : z = 0 := by
  have e0 := h ⟨0, by simp [mP]⟩
  have e1 := h ⟨1, by have := one_lt_mP R; simpa [mP] using this⟩
  have e2 := h ⟨2, by have := two_le_TL R; simp [mP]; omega⟩
  have e3 := h ⟨3, by have := two_le_TL R; simp [mP]; omega⟩
  rw [nv_zero] at e0
  rw [nv_one] at e1
  rw [nv_two] at e2
  rw [nv_three] at e3
  simp [Tang.bil, gmat, vec2] at e0 e1 e2 e3
  funext q
  rcases q with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp <;> omega

/-- `FrameHyp` for the normals of `B_P`. -/
theorem frame : FrameHyp (mP R) (nv R) :=
  (Rk k).frameHyp_vJ (by have := one_lt_mP R; simp only [mP] at this; omega) (span R)

lemma AP_mod4 (i j : Fin (mP R)) : AP R i j % 4 = 2 := (frame R).mod4 i j

lemma abs_AP_le (i j : Fin (mP R)) : |AP R i j| ≤ VP R :=
  le_trans (Finset.single_le_sum (f := fun j => |AP R i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
    (Finset.single_le_sum (f := fun i => ∑ j, |AP R i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i))

lemma VP_nonneg : 0 ≤ VP R := le_trans (abs_nonneg _) (abs_AP_le R ⟨0, by simp [mP]⟩ ⟨0, by simp [mP]⟩)

lemma one_le_hh (a : Fin 8) : 1 ≤ hh a := by fin_cases a <;> decide

/-- **`PairHyp`** for `B_P`. -/
theorem pairHyp : PairHyp (AP R) (LP R) where
  symm i j := Tang.bil_comm _ _
  diag i := (frame R).norm i
  mod4 i j _ := AP_mod4 R i j
  pos i j _ a b := by
    have hA := abs_AP_le R i j
    have hV := VP_nonneg R
    have hu : |AP R i j * uu a * uu b| = |AP R i j| := by rw [abs_mul, abs_mul, abs_uu, abs_uu]; ring
    have h1 := one_le_hh a
    have h2 := one_le_hh b
    have hL : 0 ≤ LP R := by unfold LP; positivity
    have hle : AP R i j * uu a * uu b ≤ VP R := le_trans (le_abs_self _) (hu ▸ hA)
    have hhh : 1 ≤ hh a * hh b := by nlinarith
    have hLV : VP R < 4 * LP R + 2 := by unfold LP; nlinarith
    unfold M4
    nlinarith

/-- **`Big`** for `B_P`. -/
theorem big : Big (AP R) (LP R) (VP R) := ⟨abs_AP_le R, le_rfl⟩

/-- **`IsOrient`** for `o⁰`. -/
theorem isOrient_oP (m : ℕ) : IsOrient (oP m) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · simp [oP, h, not_lt.2 h.le]
  · simp [oP, h, not_lt.2 h.le]

lemma oP_diag (m : ℕ) (i : Fin m) : oP m i i = 0 := by simp [oP]

/-- Base matrices are skew-symmetric. -/
theorem baseM_skew {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} {L : ℤ} {o : Fin m → Fin m → ℤ}
    (hA : ∀ i j, A j i = A i j) (ho : IsOrient o) (x : Fin m → ℤ) (p q : Idx m) :
    baseM A L o x q p = -baseM A L o x p q := by
  rcases p with _ | ⟨i, a⟩ <;> rcases q with _ | ⟨j, b⟩
  · simp [baseM]
  · simp [baseM]
  · simp [baseM]
  · by_cases hij : i = j
    · subst hij; simp [baseM]
    · simp only [baseM, if_neg hij, if_neg (Ne.symm hij), (ho i j hij).1, hA, Mv_symm L (A i j) b a]
      ring

/-- **`B_P` is skew-symmetric.** -/
theorem isSkew_BP : IsSkew (BP R) := fun i j =>
  baseM_skew (pairHyp R).symm (isOrient_oP _) (xP R) _ _

/-! ### Reflections on `M₂(ℤ)` and block words -/

/-- `R_i(ev z) = ev(r_{g_i} z)`. -/
theorem ev_refl (i : Fin (mP R)) (z : V4 → ℤ) : evP R (refl (nv R i) *ᵥ z) = rx (AP R) (evP R z) i := by
  funext j
  rw [refl_mulVec]
  simp only [evP, rx, AP, Tang.bil_comm z (nv R i)]
  simp only [Tang.bil, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma bst_append {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) :
    ∀ (β γ : List (Fin m)) (ox : (Fin m → Fin m → ℤ) × (Fin m → ℤ)), bst A ox (β ++ γ) = bst A (bst A ox β) γ
  | [], _, _ => rfl
  | _ :: β, γ, _ => bst_append A β γ _

/-- A product of reflections, read as a block word (in reverse order). -/
theorem ev_prod (o : Fin (mP R) → Fin (mP R) → ℤ) (z : V4 → ℤ) :
    ∀ l : List (Fin (mP R)),
      (bst (AP R) (o, evP R z) l.reverse).2 = evP R ((l.map fun i => refl (nv R i)).prod *ᵥ z)
  | [] => by simp [bst]
  | i :: l => by
    rw [List.reverse_cons, bst_append, List.map_cons, List.prod_cons, ← mulVec_mulVec, ev_refl,
      ← ev_prod o z l]
    rfl

/-- `ev` is injective (Lemma 7.1). -/
theorem evP_injective : Function.Injective (evP R) := by
  intro z z' h
  have := span R (z - z') fun i => by
    have hi := congrFun h i
    simp only [evP] at hi
    rw [Tang.bil_comm, bil_sub_right, Tang.bil_comm (nv R i), Tang.bil_comm (nv R i), hi, sub_self]
  exact sub_eq_zero.1 this

/-! ### Orientations after block words -/

/-- The orientation `o ⊙ τ(π)`. -/
def oπ {m : ℕ} (o : Fin m → Fin m → ℤ) (π : Fin m → Bool) : Fin m → Fin m → ℤ :=
  fun j l => if xor (π j) (π l) then -o j l else o j l

lemma togg_oπ {m : ℕ} {o : Fin m → Fin m → ℤ} (ho : ∀ i, o i i = 0) (π : Fin m → Bool) (i : Fin m) :
    togg (oπ o π) i = oπ o fun j => xor (π j) (decide (j = i)) := by
  funext j l
  simp only [togg, oπ]
  by_cases hj : j = i <;> by_cases hl : l = i
  · subst hj; subst hl; simp [ho]
  · subst hj; simp [hl]; cases π j <;> cases π l <;> simp
  · subst hl; simp [hj]; cases π j <;> cases π l <;> simp
  · simp [hj, hl]

lemma oπ_false {m : ℕ} (o : Fin m → Fin m → ℤ) : oπ o (fun _ => false) = o := by
  funext j l; simp [oπ]

/-- Block words change the orientation by some `τ(π)`. -/
theorem bst_oπ {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) {o : Fin m → Fin m → ℤ} (ho : ∀ i, o i i = 0) :
    ∀ (β : List (Fin m)) (π : Fin m → Bool) (x : Fin m → ℤ), ∃ π', (bst A (oπ o π, x) β).1 = oπ o π'
  | [], π, _ => ⟨π, rfl⟩
  | i :: β, π, x => by
    show ∃ π', (bst A (togg (oπ o π) i, rx A x i) β).1 = oπ o π'
    rw [togg_oπ ho]
    exact bst_oπ A ho β _ _

end IceComp

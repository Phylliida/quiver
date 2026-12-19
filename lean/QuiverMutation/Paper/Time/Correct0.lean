import QuiverMutation.Paper.Time.Sep
import QuiverMutation.Paper.Main.Thm82
import QuiverMutation.Paper.Main.Sound

/-!
# Correctness of the computable run: the individual steps

* `KQ_cast`, `adjMQ_cast`, `rhoHat_cast`: the rational computations are the real quantities at `ρ̂`;
* `sgnQ_exact`: a margin `𝓗^{1-n}` and an error below `𝓗^{1-n}/2` give the exact sign;
* `topoOrd_some`, `topoOrd_isSome`: Kahn's algorithm finds a linear extension iff the relation is acyclic;
* `detCheck_iff`: the check at `t = 0, …, n` is the polynomial identity `f_U = f`;
* `step5Q_iff`: with exact signs, `step5Q` is the check `Step5` of step 5.
-/

namespace QuiverMutation.Paper

open Matrix Polynomial LPoly

variable {n m : ℕ}

/-! ### Casts -/

lemma toQ_cast (U : Mat n) : (Rat.castHom ℝ).mapMatrix (toQ U) = toReal U := by
  ext i j; simp [toQ, toReal]

lemma KQ_cast (U : Mat n) (q : ℚ) : (Rat.castHom ℝ).mapMatrix (KQ U q) = KU U (q : ℝ) := by
  unfold KQ KU pen
  rw [map_mul, map_mul, map_neg, RingHom.map_adjugate, map_add, toQ_cast]
  have e1 : (Rat.castHom ℝ).mapMatrix (toQ U)ᵀ = (toReal U)ᵀ := by ext i j; simp [toQ, toReal]
  have e2 : (Rat.castHom ℝ).mapMatrix (q • (toQ U)ᵀ) = (q : ℝ) • (toReal U)ᵀ := by ext i j; simp [toQ, toReal]
  rw [e1, e2]

lemma KQ_cast_apply (U : Mat n) (q : ℚ) (i j : Fin n) : ((KQ U q i j : ℚ) : ℝ) = KU U (q : ℝ) i j := by
  rw [← KQ_cast]; rfl

lemma pencilQ_cast (B : Mat n) (k : Fin n → Fin n → ℤ) (q : ℚ) :
    (Rat.castHom ℝ).mapMatrix (pencilQ B k q) = pencilM B k (q : ℝ) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, pencilQ, pencilM]
  split_ifs <;> simp

lemma adjMQ_cast (B : Mat (m + 1)) (q : ℚ) (i j : Fin (m + 1)) :
    ((adjMQ B q i j : ℚ) : ℝ) = adjM B (q : ℝ) i j := by
  have := congrArg (fun M => M i j) (RingHom.map_adjugate (Rat.castHom ℝ) (pencilQ B (Plane.Laurent.coeff B) q))
  simp only [RingHom.mapMatrix_apply, map_apply] at this
  rw [adjMQ, adjM, ← pencilQ_cast]
  exact this

lemma rhoHat_cast (P lo : ℕ) : ((rhoHat P lo : ℚ) : ℝ) = gridX P lo := by
  simp [rhoHat, gridX, gridN]

/-! ### Exact signs -/

lemma theta_cast (n β : ℕ) (hn : 1 ≤ n) : ((theta n β : ℚ) : ℝ) = (Hn n β : ℝ) ^ (1 - (n : ℤ)) / 2 := by
  have e : (Hn n β : ℝ) ^ (1 - (n : ℤ)) = ((Hn n β : ℝ) ^ (n - 1))⁻¹ := by
    rw [show (1 : ℤ) - n = -((n - 1 : ℕ) : ℤ) by push_cast [Nat.cast_sub hn]; ring, _root_.zpow_neg,
      zpow_natCast]
  rw [e, theta]; push_cast; field_simp

/-- **Exact sign decision** from an approximation within half the margin. -/
theorem sgnQ_exact {n β : ℕ} (hn : 1 ≤ n) {γ : ℝ} {a : ℚ}
    (hmarg : γ ≠ 0 → (Hn n β : ℝ) ^ (1 - (n : ℤ)) ≤ |γ|)
    (herr : |(a : ℝ) - γ| < (Hn n β : ℝ) ^ (1 - (n : ℤ)) / 2) : sgnQ (theta n β) a = SignType.sign γ := by
  have hθ := theta_cast n β hn
  set h := (Hn n β : ℝ) ^ (1 - (n : ℤ))
  have hle : ∀ x y : ℚ, (x ≤ y ↔ (x : ℝ) ≤ (y : ℝ)) := fun x y => Rat.cast_le.symm
  have hlt : ∀ x : ℚ, ((0 : ℚ) < x ↔ (0 : ℝ) < (x : ℝ)) := fun x => Rat.cast_pos.symm
  have hpos : 0 < h := zpow_pos (by have := one_le_Hn n β; exact_mod_cast (show 0 < Hn n β by omega)) _
  unfold sgnQ
  rcases eq_or_ne γ 0 with hγ | hγ
  · rw [hγ, sign_zero, if_neg]
    rw [hle, hθ, Rat.cast_abs]
    rw [hγ, sub_zero] at herr
    exact not_le.2 herr
  · have hm := hmarg hγ
    have habs : |γ| - |(a : ℝ) - γ| ≤ |(a : ℝ)| := by
      have := abs_sub_abs_le_abs_sub γ (a : ℝ); rw [abs_sub_comm] at this; linarith
    rw [if_pos (by rw [hle, hθ, Rat.cast_abs]; linarith)]
    rcases lt_or_gt_of_ne hγ with hneg | hpos
    · rw [sign_neg hneg, if_neg]
      rw [hlt]
      have := (abs_lt.1 herr).2
      rw [abs_of_neg hneg] at hm
      linarith
    · rw [sign_pos hpos, if_pos]
      rw [hlt]
      have := (abs_lt.1 herr).1
      rw [abs_of_pos hpos] at hm
      linarith

lemma sZ_sign {x : ℝ} (hx : x ≠ 0) : sZ (SignType.sign x) = sgnZ x := by
  unfold sZ sgnZ
  rcases lt_or_gt_of_ne hx with h | h
  · rw [sign_neg h, if_neg (by decide), if_neg (not_lt.2 h.le)]
  · rw [sign_pos h, if_pos rfl, if_pos h]

/-! ### Kahn's algorithm -/

lemma kinv_init (E : Fin n → Fin n → Prop) : Dyadic.KInv E Finset.univ 0 (fun _ => 0) :=
  ⟨fun v hv => absurd (Finset.mem_univ v) hv, fun u _ hu => absurd (Finset.mem_univ u) hu,
    fun _ y _ hy => absurd (Finset.mem_univ y) hy⟩

theorem topoOrd_some {E : Fin n → Fin n → Prop} [DecidableRel E] {o : Equiv.Perm (Fin n)}
    (h : topoOrd E = some o) : ∀ i j, E i j → opos o i < opos o j := by
  unfold topoOrd at h
  split at h
  · exact absurd h (by simp)
  · rename_i key hkey
    simp only [Option.some.injEq] at h
    subst h
    have hinv := Dyadic.kahnK_inv E n Finset.univ 0 (fun _ => 0) key (kinv_init E) hkey
    have hlt : ∀ x y, E x y → key x < key y := by
      intro x y hxy
      rcases hinv with hI | ⟨t', hI⟩
      · exact (hI.2.2 x y hxy (Finset.notMem_empty y)).2
      · exact (hI.2.2 x y hxy (Finset.notMem_empty y)).2
    intro i j hij
    exact Sel.opos_sortBy_lt (by exact_mod_cast hlt i j hij)

theorem topoOrd_isSome {E : Fin n → Fin n → Prop} [DecidableRel E] (h : ∀ i, ¬ Relation.TransGen E i i) :
    ∃ o, topoOrd E = some o := by
  obtain ⟨o, ho⟩ := exists_linExt E h
  have hs := Dyadic.kahnK_some E ho n Finset.univ 0 (fun _ => 0) (by simp)
  obtain ⟨key, hkey⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨_, by unfold topoOrd; rw [hkey]⟩

theorem topoOrd_none {E : Fin n → Fin n → Prop} [DecidableRel E] (h : topoOrd E = none) :
    ∃ i, Relation.TransGen E i i := by
  by_contra hc
  push Not at hc
  obtain ⟨o, ho⟩ := topoOrd_isSome hc
  rw [h] at ho; exact absurd ho (by simp)

/-! ### The check `det(U + tUᵀ) = f(t)` -/

lemma lpEval_int_cast (t : ℤ) (F : List ℤ) : ((LP.eval t F : ℤ) : ℝ) = (rP F).eval (t : ℝ) := by
  rw [← lpEval_eq]
  induction F with
  | nil => simp [LP.eval]
  | cons a l ih => simp [LP.eval, ih]

lemma det_int_cast (U : Mat n) (t : ℤ) : (((U + t • Uᵀ).det : ℤ) : ℝ) = (pen U (t : ℝ)).det := by
  rw [← toReal_det]
  congr 1
  ext i j
  simp only [toReal, pen, map_apply, add_apply, smul_apply, transpose_apply, smul_eq_mul, Int.coe_castRingHom,
    Int.cast_add, Int.cast_mul]

/-- **The check of step 4** at the points `t = 0, …, n`. -/
theorem detCheck_iff {U : Mat n} (hU : IsUnitri U) {β : ℕ} (hβ1 : 1 ≤ β) (hβ : ∀ i j, i ≠ j → |U i j| ≤ β)
    {F : List ℤ} (hF : (rP F).natDegree ≤ n) : detCheck U F = true ↔ fU U = LP.toPoly F := by
  have hfU := natDegree_fU_le hU hβ1 hβ
  have hdeg : (realP (fU U)).natDegree ≤ n :=
    (natDegree_map_le).trans hfU
  constructor
  · intro h
    simp only [detCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    have heq : realP (fU U) = rP F := by
      apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq ((Finset.range (n + 1)).image (fun t : ℕ => (t : ℝ)))
      · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        refine (degree_sub_le _ _).trans_lt ?_
        refine max_lt ((degree_le_natDegree).trans_lt ?_) ((degree_le_natDegree).trans_lt ?_)
        · exact_mod_cast Nat.lt_succ_of_le hdeg
        · exact_mod_cast Nat.lt_succ_of_le hF
      · intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
        have := congrArg (fun z : ℤ => (z : ℝ)) (h t (Finset.mem_range.1 ht))
        simp only at this
        rw [det_int_cast, lpEval_int_cast] at this
        rw [← det_pen]
        push_cast at this
        exact this
    exact Polynomial.map_injective (Int.castRingHom ℝ) (Int.castRingHom ℝ).injective_int heq
  · intro h
    simp only [detCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro t _
    have e1 := det_int_cast U t
    have e2 := lpEval_int_cast t F
    have : (((U + (t : ℤ) • Uᵀ).det : ℤ) : ℝ) = ((LP.eval (t : ℤ) F : ℤ) : ℝ) := by
      rw [e1, e2, det_pen, h]; rfl
    exact_mod_cast this

/-! ### Step 5 -/

/-- **With exact signs, `step5Q` is the check of step 5.** -/
theorem step5Q_iff {U : Mat (m + 1)} {θ t : ℚ} {ρ : ℝ}
    (hs : ∀ i j, sgnQ θ (KQ U t i j) = SignType.sign (KU U ρ i j)) : step5Q U θ t = true ↔ Step5 U ρ := by
  simp only [step5Q, Step5, xRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies, hs, ne_eq, sign_eq_zero_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨h0, h1, ?_⟩
    have e : ∀ i, sZ (SignType.sign (KU U ρ i 0)) = sgnZ (KU U ρ i 0) := fun i => sZ_sign (h1 i)
    simp only [e] at h2
    rcases h2 with h2 | h2
    · exact ⟨1, Or.inl rfl, by simpa using h2⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h2⟩
  · rintro ⟨h0, h1, η, hη, h2⟩
    refine ⟨⟨h0, h1⟩, ?_⟩
    have e : ∀ i, sZ (SignType.sign (KU U ρ i 0)) = sgnZ (KU U ρ i 0) := fun i => sZ_sign (h1 i)
    simp only [e]
    rcases hη with rfl | rfl
    · left; simpa using h2
    · right; simpa using h2

end QuiverMutation.Paper
